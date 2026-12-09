import QuantumQueryProblems.StockTrading.Ledger

/-!
# The pre-opened traversal ledger

The initial public level is already cached. A local traversal calls the raw
initializer only at an uninitialized tile without update endpoints, and
does not call it at the spent endpoint leaves. At positive height it splits
a tile just when at least one endpoint descends into it.
-/

namespace QuantumQueryProblems.StockTrading

namespace Preopened

/-- The materialized shape; a tile has a cached summary but no cached children. -/
inductive Shape where
  | tile : Shape
  | fork : Shape → Shape → Shape

/-- Route endpoint paths by their next bit. Even an empty or malformed path
is assigned to exactly one child, so the ledger holds on every transcript. -/
def route (side : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | p :: ps => if p.headD false = side then p.tail :: route side ps else route side ps

theorem route_lengths (paths : List (List Bool)) :
    (route false paths).length + (route true paths).length = paths.length := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    simp only [route, List.length_cons]
    cases p.headD false <;> simp <;> omega

def child (side : Bool) : Option Shape → Option Shape
  | some (.fork l r) => some (if side then r else l)
  | _ => none

/-- Heights of actual raw calls for one refinement. The state `none` means
that no summary for the current tile is available yet. -/
def rawCalls : ℕ → Option Shape → List (List Bool) → List ℕ
  | h, sh, [] => if sh.isSome then [] else [h]
  | 0, _, _ :: _ => []
  | h + 1, sh, p :: ps =>
    rawCalls h (child false sh) (route false (p :: ps)) ++
      rawCalls h (child true sh) (route true (p :: ps))

def shallowSum (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => shallowSum w h + w h

theorem shallowSum_nonneg (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ℕ) :
    0 ≤ shallowSum w h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact add_nonneg ih (hw h)

/-- Each nonempty local refinement pays for at most one exposed sibling per
endpoint at every depth. Only an uncached endpoint-free root can pay at
its own height. -/
theorem rawCalls_cost (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ℕ) (sh : Option Shape) (paths : List (List Bool)) :
    ((rawCalls h sh paths).map w).sum ≤
      (paths.length : ℝ) * shallowSum w h + if paths.isEmpty then w h else 0 := by
  induction h generalizing sh paths with
  | zero =>
    cases paths with
    | nil => cases sh <;> simp [rawCalls, shallowSum, hw]
    | cons p ps => simp [rawCalls, shallowSum]
  | succ h ih =>
    cases paths with
    | nil => cases sh <;> simp [rawCalls, hw]
    | cons p ps =>
      let l := route false (p :: ps)
      let r := route true (p :: ps)
      have hlen : l.length + r.length = (p :: ps).length := route_lengths _
      have hlen' : (l.length : ℝ) + r.length = ((p :: ps).length : ℝ) := by
        exact_mod_cast hlen
      have hcnt :
          (if l.isEmpty then (1 : ℝ) else 0) + (if r.isEmpty then 1 else 0) ≤
            ((p :: ps).length : ℝ) := by
        have hp : (1 : ℝ) ≤ ((p :: ps).length : ℝ) := by simp
        by_cases hl : l.isEmpty = true <;> by_cases hr : r.isEmpty = true
        · have el : l = [] := by simpa using hl
          have er : r = [] := by simpa using hr
          simp [el, er] at hlen
        · simpa only [hl, hr, Bool.false_eq_true, ite_true, ite_false, add_zero, zero_add] using hp
        · simpa only [hl, hr, Bool.false_eq_true, ite_true, ite_false, add_zero, zero_add] using hp
        · simp only [hl, hr, Bool.false_eq_true, ite_false, add_zero]
          positivity
      have hl := ih (child false sh) l
      have hr := ih (child true sh) r
      have hw' := mul_le_mul_of_nonneg_right hcnt (hw h)
      have he (a : List (List Bool)) :
          (if a.isEmpty then w h else 0) =
            (if a.isEmpty then (1 : ℝ) else 0) * w h := by
        split <;> simp
      rw [he l] at hl
      rw [he r] at hr
      simp only [rawCalls, List.map_append, List.sum_append, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, add_zero, shallowSum]
      change ((rawCalls h (child false sh) l).map w).sum +
          ((rawCalls h (child true sh) r).map w).sum ≤ _
      nlinarith only [hlen', hl, hr, hw', congrArg (fun x : ℝ => x * shallowSum w h) hlen']

private theorem geometric_shallowSum (h : ℕ) :
    shallowSum (fun i => Real.sqrt 2 ^ i) h ≤ 3 * Real.sqrt 2 ^ h := by
  have hh : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  induction h with
  | zero => norm_num [shallowSum]
  | succ h ih =>
    rw [shallowSum, pow_succ]
    have hn : 0 ≤ Real.sqrt 2 ^ h := by positivity
    have hm := mul_le_mul_of_nonneg_right hh hn
    linarith

/-- One augmentation in a single pre-opened block costs at most a constant
times its square-root length, up to a common multiplier on the raw calls. -/
theorem two_endpoint_cost (h : ℕ) (sh : Option Shape) (paths : List (List Bool))
    (hp : paths ≠ []) (htwo : paths.length ≤ 2)
    (q : ℕ → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hq : ∀ k, q k ≤ G * Real.sqrt 2 ^ k) :
    ((rawCalls h sh paths).map q).sum ≤ 6 * G * Real.sqrt 2 ^ h := by
  have hsum : ((rawCalls h sh paths).map q).sum ≤
      G * ((rawCalls h sh paths).map fun k => Real.sqrt 2 ^ k).sum := by
    generalize rawCalls h sh paths = xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (hq a) ih
  have hraw := rawCalls_cost (fun k => Real.sqrt 2 ^ k) (by intro i; positivity) h sh paths
  have he : paths.isEmpty = false := by cases paths <;> simp_all
  simp only [he, Bool.false_eq_true, ite_false, add_zero] at hraw
  have hlen : (paths.length : ℝ) ≤ 2 := by exact_mod_cast htwo
  have hgeom := geometric_shallowSum h
  have hb : (paths.length : ℝ) * shallowSum (fun k => Real.sqrt 2 ^ k) h ≤
      6 * Real.sqrt 2 ^ h := by
    have hn := shallowSum_nonneg (fun k => Real.sqrt 2 ^ k) (by intro i; positivity) h
    have hm := mul_le_mul hlen hgeom hn (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hm]
  exact hsum.trans ((mul_le_mul_of_nonneg_left (hraw.trans hb) hG).trans (by ring_nf; exact le_rfl))

/-- Initialize m blocks, where t ≤ m ≤ 2t, and update at most two blocks per
flip. The cost stays proportional to sqrt(P*t), where P=m*L is the padded
input size. Point reads and any common overhead can be charged separately. -/
theorem total_budget {m t L G : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hm : t ≤ m) (hm' : m ≤ 2 * t) :
    (m + 12 * t) * G * Real.sqrt L ≤ 26 * G * Real.sqrt (m * L * t) := by
  have hm0 : 0 ≤ m := ht.trans hm
  have hs : Real.sqrt m ≤ 2 * Real.sqrt t := by
    have hh := Real.sqrt_le_sqrt (show m ≤ 4 * t by linarith)
    simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num] using hh
  have he : m * Real.sqrt L = Real.sqrt m * Real.sqrt (m * L) := by
    rw [Real.sqrt_mul hm0]
    rw [← mul_assoc, Real.mul_self_sqrt hm0]
  calc
    _ ≤ 13 * m * G * Real.sqrt L := by
      gcongr
      linarith
    _ = 13 * G * (Real.sqrt m * Real.sqrt (m * L)) := by rw [← he]; ring
    _ ≤ 13 * G * ((2 * Real.sqrt t) * Real.sqrt (m * L)) := by gcongr
    _ = 26 * G * Real.sqrt (m * L * t) := by
      rw [Real.sqrt_mul (mul_nonneg hm0 hL)]
      ring

end Preopened

end QuantumQueryProblems.StockTrading
