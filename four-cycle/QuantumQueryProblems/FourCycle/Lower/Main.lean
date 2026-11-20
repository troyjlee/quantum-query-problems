import QuantumQueryProblems.FourCycle.Lower.Finding
import QuantumQueryProblems.FourCycle.Lower.MaskedFinder
import QuantumQueryComplexity.Quantum.JointState.Restrict
import Mathlib.Combinatorics.SimpleGraph.Maps

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1: an `Ω(N^{19/18})` lower bound for four-cycle detection

**Theorem 1** of *A superlinear quantum query lower bound for four-cycle detection* (draft of
19 November 2026), with explicit constants `C = 10⁴⁸` and `N₀ = 10⁴⁵`. Both endpoints are
two-sided bounded-error **decision** bounds: the algorithm outputs a bit, which must be
`fourCycleAnswer G` (`true` iff `G` contains a four-cycle, `fourCycleAnswer_eq_true_iff`) with
probability at least `2/3` on every input of the domain (the library's `XorComputesWithErrorOn`,
or `ComputesWithErrorOn` for the value oracle, at error `1/3`).

* `unique_bipartite_detection_lower`: the input is the cross-edge bits `x : Fin a × Fin b → Bool`
  of a graph on two publicly known parts of sizes `a = N / 2` and `b = N - N / 2` (the graph
  `bipGraph x`), promised to contain at most one four-cycle (`PromisedBip a b`). Every XOR decider
  makes `t ≥ N^{19/18}/10⁴⁸` queries for `N ≥ 10⁴⁵`.
* `detection_lower`: the input is an arbitrary graph `G : SimpleGraph (Fin N)`, read in the
  unordered adjacency model (`adjRead`: the bit at `s(u, v)` is `1` iff `uv` is an edge; diagonal
  pairs read `0`), with the same convention as the triangle endpoint. Every XOR decider correct
  on every graph makes `t ≥ N^{19/18}/10⁴⁸` queries for `N ≥ 10⁴⁵`.
* The value-oracle versions (`_std`) give `N^{19/18}/(2·10⁴⁸) ≤ t`, via `QAlg.simToXor`.

A four-cycle is four distinct vertices with the four cyclic edges present; chords are allowed
(`HasFourCycle`). The distributions, the hidden rectangle label and the analytic hypotheses of
milestones 2–5 do not appear in the statements.

**Proof.**
1. *The promised square instance* (`promised_square_bound`). Let `A` decide `hasRect` on
   `Promised n` (inputs `Fin n × Fin n → Bool` with at most one rectangle) with `t` XOR queries.
   Milestone 6 turns it into a finder with `672t` value queries that outputs the rectangle with
   probability at least `49/4096` on every input with exactly one rectangle
   (`maskedFinder_successProbOn`). Every input in the support of the planted mixture `posMix` has
   exactly one rectangle, so the finder's average success is at least `49/4096`. The planted
   finding bound of milestone 5 for value-oracle algorithms (`finding_bound_params_std`), applied
   to the finder at `q = 672t` value queries, has the factor `2q + 4 = 1344t + 4` (XOR simulation
   of the value oracle, plus the four verifier queries), so `7/64 ≤ (1344t + 4)√K n^{-19/18}` for
   `n ≥ 10⁶`, with `K = finalConst qbK₁ qbK₂` and `√K ≤ 5·10⁴²` (`sqrt_finalConst_le`).
2. *The public bipartition.* With `n = N / 2 ≤ m = N - N / 2`, a square input is embedded as the
   cross-edge bits on `Fin n × Fin m` whose columns `j ≥ n` are known zeros (`padIdx`); for odd
   `N` this leaves one isolated vertex. The rectangles of the padded input are the widened
   rectangles of the square input (`widen`, `present_widen_iff`, `exists_widen_of_present`), so
   the promise is kept and the answer is unchanged. Restricting a decider for
   `PromisedBip n m` along `padIdx` (the library's `QAlg.restrictIdx`, with the same query count)
   gives a decider for `Promised n` (`promised_of_bip`). Step 1 with `n ≥ 5·10⁴⁴`, `N ≤ 3n` and
   `3^{19/18} ≤ 4` absorbs the verifier cost `4` and gives `N^{19/18}/10⁴⁸ ≤ t`.
3. *Arbitrary graphs.* A bipartite input `x` is the `N`-vertex graph `liftBip h x`, the image of
   `bipGraph x` under `Fin n ⊕ Fin m ≃ Fin N` (rows first). Its adjacency read is `x` padded with
   known zeros along `crossIdx` (`adjRead_liftBip`), and it has a four-cycle iff `bipGraph x`
   does (`hasFourCycle_map_iff`). So a decider correct on every `N`-vertex graph restricts to a
   decider for `PromisedBip n m` with the same query count, and step 2 applies.

The constants are far from optimal: `K ≈ 2·10⁸⁵` comes from the explicit constants of the
comparison bound (`qbK₁ = qbK₂ = 10¹²`) and from the degree tail (`tailConst = 2·24!·10⁴⁸`).
-/

namespace QuantumQueryProblems.FourCycle.Lower

open QuantumQueryComplexity Finset

/-! ## Transferring deciders -/

/-- **Restricting a decider**: if every input `y` of `g`, read through `φ` with known zeros, is
an input `x` of `f` with the same answer, then `A.restrictIdx φ` decides `g` with the error and
query count of `A`. -/
private lemma xorComputes_restrictIdx {ι κ O X Y W : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [DecidableEq O] [Fintype X]
    [Fintype Y] (A : QAlg ι Bool O W) (φ : ι → Option κ) (t : ℕ) {read : X → ι → Bool}
    {f : X → O} {read' : Y → κ → Bool} {g : Y → O} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t read f ε)
    (hmap : ∀ y, ∃ x, read x = padRead φ (read' y) ∧ f x = g y) :
    XorComputesWithErrorOn (A.restrictIdx φ) t read' g ε := by
  intro y
  obtain ⟨x, hx, hfx⟩ := hmap y
  have h := xorSuccessProbOn_restrictIdx A φ t read' (fun y o => o = g y) y
  rw [xorSuccessProbOn, xorSuccessProbOn, goodProb_eq, goodProb_eq, ← hx] at h
  rw [h, ← hfx]
  exact hA x

/-- **Value oracle to XOR oracle** for deciders: `2t` XOR queries simulate `t` value queries. -/
private lemma xorComputes_simToXor {ι O X W : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] [DecidableEq O] [Fintype X] {A : QAlg ι Bool O W} {t : ℕ}
    {read : X → ι → Bool} {f : X → O} {ε : ℝ} (hA : ComputesWithErrorOn A t read f ε) :
    XorComputesWithErrorOn (A.simToXor t) (2 * t) read f ε := by
  intro x
  have h := xorSuccessProbOn_simToXor A t read (fun x o => o = f x) x
  rw [xorSuccessProbOn, successProbOn, goodProb_eq, goodProb_eq] at h
  rw [h]
  exact hA x

/-! ## The promised square instance -/

/-- `√K ≤ 5·10⁴²` for the constant `K = finalConst qbK₁ qbK₂` of the planted finding bound
(`K = 320·10¹² + 32·24!·10⁶⁰ ≈ 1.99·10⁸⁵`). -/
theorem sqrt_finalConst_le : Real.sqrt (finalConst qbK₁ qbK₂) ≤ 5 * 10 ^ 42 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  unfold finalConst qbK₁ qbK₂ tailConst
  norm_num [Nat.factorial]

/-- **The promised square instance.** For `n ≥ 10⁶`, an algorithm that decides whether an
`n × n` bipartite input contains a rectangle, with `t` XOR queries and error at most `1/3` on every
input with at most one rectangle, satisfies `7/64 ≤ (1344t + 4)√K n^{-19/18}`, where
`K = finalConst qbK₁ qbK₂`. -/
theorem promised_square_bound {n : ℕ} (hn : 10 ^ 6 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂)
      * (n : ℝ) ^ (-(19 / 18 : ℝ)) := by
  have h := finding_bound_params_std hn (maskedFinder A t) (672 * t)
  have : Nonempty (Rect (Fin n) (Fin n)) :=
    nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have havg : (49 / 4096 : ℝ) ≤ (posMix n (qOf n)).avgSuccessProb (maskedFinder A t) (672 * t)
      (fun ty => ty.2) (fun ty o => RectOut n ty.2 o) := by
    apply FinDist.le_avgSuccessProb_of_forall
    rintro ⟨C, y⟩ hmass
    have hu := (mass_pos_posDist_iff n (qOf n) C y).mp
      ((FinDist.mass_pos_mixture_iff _ _ C y).mp hmass).2
    have hcard : #(presentRects y) = 1 := by
      rw [card_eq_one]
      exact ⟨C, by ext C'; simp [presentRects, hu C']⟩
    exact maskedFinder_successProbOn A t hA hcard
  have hsq : (7 / 64 : ℝ) ≤ Real.sqrt ((posMix n (qOf n)).avgSuccessProb (maskedFinder A t)
      (672 * t) (fun ty => ty.2) (fun ty o => RectOut n ty.2 o)) := by
    have h764 : Real.sqrt (49 / 4096) = 7 / 64 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [← h764]
    exact Real.sqrt_le_sqrt havg
  refine hsq.trans (h.trans (le_of_eq ?_))
  push_cast
  ring

/-! ## The public bipartition -/

/-- **The detection answer**: `true` iff `G` contains a four-cycle. -/
noncomputable def fourCycleAnswer {V : Type} (G : SimpleGraph V) : Bool := by
  classical exact decide (HasFourCycle G)

theorem fourCycleAnswer_eq_true_iff {V : Type} (G : SimpleGraph V) :
    fourCycleAnswer G = true ↔ HasFourCycle G := by
  unfold fourCycleAnswer
  simp

/-- **The promised bipartite inputs**: the cross-edge bits `x` of a graph on the public parts
`Fin a` and `Fin b` (the graph `bipGraph x`), with at most one four-cycle. -/
abbrev PromisedBip (a b : ℕ) : Type :=
  {x : Fin a × Fin b → Bool // #(fourCycles (bipGraph x)) ≤ 1}

variable {n m : ℕ}

/-- **Padding the square instance**: the coordinate `(i, j)` of `Fin n × Fin m` is the square's
coordinate `(i, j)` if `j < n`, and a known zero otherwise. -/
def padIdx : Fin n × Fin m → Option (Fin n × Fin n) := fun e =>
  if hj : (e.2 : ℕ) < n then some (e.1, ⟨e.2, hj⟩) else none

private lemma padRead_padIdx_castLE (h : n ≤ m) (x : Fin n × Fin n → Bool) (i j : Fin n) :
    padRead (padIdx (m := m)) x (i, Fin.castLE h j) = x (i, j) := by
  simp [padRead, padIdx]

private lemma lt_of_padRead_padIdx {x : Fin n × Fin n → Bool} {e : Fin n × Fin m}
    (he : padRead padIdx x e = true) : (e.2 : ℕ) < n := by
  by_contra hj
  simp [padRead, padIdx, hj] at he

/-- A square rectangle as a rectangle of `Fin n × Fin m` (`n ≤ m`). -/
def widen (h : n ≤ m) (C : Rect (Fin n) (Fin n)) : Rect (Fin n) (Fin m) :=
  (C.1, ⟨C.2.1.map (Fin.castLEEmb h), by rw [card_map]; exact C.2.2⟩)

theorem widen_injective (h : n ≤ m) : Function.Injective (widen h) := by
  rintro ⟨R, S⟩ ⟨R', S'⟩ hC
  simp only [widen, Prod.mk.injEq, Subtype.mk.injEq, map_inj] at hC
  obtain ⟨rfl, hS⟩ := hC
  exact Prod.ext rfl (Subtype.ext hS)

/-- The widened rectangle is present in the padded input iff the rectangle is present. -/
theorem present_widen_iff (h : n ≤ m) (C : Rect (Fin n) (Fin n)) (x : Fin n × Fin n → Bool) :
    (widen h C).Present (padRead padIdx x) ↔ C.Present x := by
  constructor
  · rintro hC ⟨i, j⟩ he
    obtain ⟨hi, hj⟩ := Rect.mem_edges.mp he
    rw [← padRead_padIdx_castLE h x i j]
    exact hC (i, Fin.castLE h j) (Rect.mem_edges.mpr ⟨hi, mem_map_of_mem (Fin.castLEEmb h) hj⟩)
  · rintro hC ⟨i, j'⟩ he
    obtain ⟨hi, hj'⟩ := Rect.mem_edges.mp he
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hj'
    change padRead padIdx x (i, Fin.castLE h j) = true
    rw [padRead_padIdx_castLE h]
    exact hC (i, j) (Rect.mem_edges.mpr ⟨hi, hj⟩)

/-- Every rectangle present in the padded input is a widened rectangle. -/
theorem exists_widen_of_present (h : n ≤ m) {x : Fin n × Fin n → Bool}
    {C' : Rect (Fin n) (Fin m)} (hC' : C'.Present (padRead padIdx x)) :
    ∃ C, widen h C = C' := by
  obtain ⟨⟨R, hR⟩, ⟨S, hS⟩⟩ := C'
  obtain ⟨i, hi⟩ : R.Nonempty := card_pos.mp (by omega)
  have hlt : ∀ j ∈ S, (j : ℕ) < n := fun j hj =>
    lt_of_padRead_padIdx (hC' (i, j) (Rect.mem_edges.mpr ⟨hi, hj⟩))
  have hmap : (univ.filter fun j : Fin n => Fin.castLE h j ∈ S).map (Fin.castLEEmb h) = S := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.coe_castLEEmb]
    constructor
    · rintro ⟨j', hj', rfl⟩
      exact hj'
    · intro hj
      exact ⟨⟨j, hlt j hj⟩, by simpa using hj, Fin.ext rfl⟩
  refine ⟨(⟨R, hR⟩, ⟨univ.filter fun j : Fin n => Fin.castLE h j ∈ S, ?_⟩), ?_⟩
  · rw [← card_map (Fin.castLEEmb h), hmap, hS]
  · simp only [widen, hmap]

/-- The padded input has at most as many rectangles as the square input. -/
theorem card_present_padRead_le (h : n ≤ m) (x : Fin n × Fin n → Bool) :
    #(univ.filter fun C' : Rect (Fin n) (Fin m) => C'.Present (padRead padIdx x))
      ≤ #(presentRects x) := by
  calc #(univ.filter fun C' : Rect (Fin n) (Fin m) => C'.Present (padRead padIdx x))
      ≤ #((presentRects x).map ⟨widen h, widen_injective h⟩) := by
        refine card_le_card fun C' hC' => ?_
        have hC'p := (mem_filter.mp hC').2
        obtain ⟨C, rfl⟩ := exists_widen_of_present h hC'p
        exact mem_map.mpr ⟨C, by simpa [presentRects] using (present_widen_iff h C x).mp hC'p,
          rfl⟩
    _ = #(presentRects x) := card_map _

/-- The padded input contains a four-cycle iff the square input contains a rectangle. -/
theorem hasFourCycle_padRead_iff (h : n ≤ m) (x : Fin n × Fin n → Bool) :
    HasFourCycle (bipGraph (padRead (padIdx (m := m)) x)) ↔
      ∃ C : Rect (Fin n) (Fin n), C.Present x := by
  rw [hasFourCycle_bipGraph_iff]
  constructor
  · rintro ⟨C', hC'⟩
    obtain ⟨C, rfl⟩ := exists_widen_of_present h hC'
    exact ⟨C, (present_widen_iff h C x).mp hC'⟩
  · rintro ⟨C, hC⟩
    exact ⟨widen h C, (present_widen_iff h C x).mpr hC⟩

/-- **From the public bipartition to the square instance**: restricting a decider for
`PromisedBip n m` along `padIdx` gives a decider for `Promised n` with the same query count. -/
theorem promised_of_bip (h : n ≤ m) {W : Type} [Fintype W] [DecidableEq W]
    {A : QAlg (Fin n × Fin m) Bool Bool W} {t : ℕ}
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip n m => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    XorComputesWithErrorOn (A.restrictIdx padIdx) t (fun x : Promised n => x.1)
      (fun x => hasRect x.1) (1 / 3) := by
  refine xorComputes_restrictIdx A padIdx t hA fun y => ?_
  refine ⟨⟨padRead padIdx y.1, ?_⟩, rfl, ?_⟩
  · rw [card_fourCycles_bipGraph]
    exact (card_present_padRead_le h y.1).trans y.2
  · rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, hasFourCycle_padRead_iff h,
      hasRect_eq_true_iff, hasFourCycle_bipGraph_iff]

/-- `3^{19/18} ≤ 4`. -/
private lemma three_rpow_le : (3 : ℝ) ^ ((19 : ℝ) / 18) ≤ 4 := by
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ ((19 : ℝ) / 18) := Real.rpow_nonneg (by norm_num) _
  have h18 : ((3 : ℝ) ^ ((19 : ℝ) / 18)) ^ (18 : ℕ) = 3 ^ (19 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (18 : ℕ) ≠ 0), h18]
  norm_num

/-- **Theorem 1, public bipartition and at most one four-cycle (XOR oracle).** For
`N ≥ 10⁴⁵`, an algorithm that decides whether a graph on the public parts `Fin (N / 2)` and
`Fin (N - N / 2)` contains a four-cycle, with `t` XOR queries to the cross-edge bits and error at
most `1/3` on every such graph with at most one four-cycle, satisfies `N^{19/18}/10⁴⁸ ≤ t`. -/
theorem unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t := by
  have hN' : 1000000000000000000000000000000000000000000000 ≤ N := by norm_num at hN; exact hN
  have hnm : N / 2 ≤ N - N / 2 := by omega
  have hn5 : 500000000000000000000000000000000000000000000 ≤ N / 2 := by omega
  have h3 : N ≤ 3 * (N / 2) := by omega
  have key := promised_square_bound (by omega) (A.restrictIdx padIdx) t (promised_of_bip hnm hA)
  set n := N / 2 with hn_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn5' : (5 * 10 ^ 44 : ℝ) ≤ n := by
    have : ((500000000000000000000000000000000000000000000 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn5
    norm_num at this ⊢
    exact this
  set Y := (n : ℝ) ^ ((19 : ℝ) / 18) with hY_def
  have hY : 0 < Y := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, ← hY_def, ← div_eq_mul_inv, le_div_iff₀ hY] at key
  have hS0 : 0 ≤ Real.sqrt (finalConst qbK₁ qbK₂) := Real.sqrt_nonneg _
  have hS : (1344 * (t : ℝ) + 4) * Real.sqrt (finalConst qbK₁ qbK₂)
      ≤ (1344 * (t : ℝ) + 4) * (5 * 10 ^ 42) :=
    mul_le_mul_of_nonneg_left sqrt_finalConst_le (by positivity)
  have hYn : (n : ℝ) ≤ Y := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hX : (N : ℝ) ^ ((19 : ℝ) / 18) ≤ 4 * Y := by
    calc (N : ℝ) ^ ((19 : ℝ) / 18) ≤ (3 * (n : ℝ)) ^ ((19 : ℝ) / 18) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3) (by norm_num)
      _ = (3 : ℝ) ^ ((19 : ℝ) / 18) * Y := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 4 * Y := mul_le_mul_of_nonneg_right three_rpow_le hY.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 1, public bipartition and at most one four-cycle (value oracle)**:
`N^{19/18}/(2·10⁴⁸) ≤ t`. -/
theorem unique_bipartite_detection_lower_std {N : ℕ} (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / (2 * 10 ^ 48) ≤ t := by
  have h := unique_bipartite_detection_lower hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-! ## Arbitrary graphs -/

/-- **The unordered adjacency read** of an `N`-vertex graph: the bit at `s(u, v)` is `1` iff `uv`
is an edge. Diagonal pairs read `0`. -/
noncomputable def adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : Sym2 (Fin N) → Bool := fun e => by
  classical exact decide (e ∈ G.edgeSet)

variable {N : ℕ}

/-- The vertices of the public bipartition inside `Fin N` (`n + m = N`): rows first, then
columns. -/
def bipEmb (h : n + m = N) : Fin n ⊕ Fin m ↪ Fin N :=
  (finSumFinEquiv.trans (finCongr h)).toEmbedding

/-- **The `N`-vertex graph of a bipartite input** `x`: the image of `bipGraph x` in `Fin N`. -/
def liftBip (h : n + m = N) (x : Fin n × Fin m → Bool) : SimpleGraph (Fin N) :=
  (bipGraph x).map (bipEmb h)

/-- **The coordinate map** `Sym2 (Fin N) → Option (Fin n × Fin m)`: the cross edge whose image is
the pair, if there is one. -/
noncomputable def crossIdx (h : n + m = N) : Sym2 (Fin N) → Option (Fin n × Fin m) := fun e => by
  classical exact
    if he : ∃ c : Fin n × Fin m, Sym2.map (bipEmb h) (crossEdge c) = e then some he.choose
    else none

/-- **Four-cycles under an injective vertex map**: `G.map f` has a four-cycle iff `G` does. -/
theorem hasFourCycle_map_iff {V V' : Type} (f : V ↪ V') (G : SimpleGraph V) :
    HasFourCycle (G.map f) ↔ HasFourCycle G := by
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    obtain ⟨a', b', -, rfl, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp h1
    obtain ⟨-, c', -, -, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp h2
    obtain ⟨-, d', -, -, rfl⟩ := (SimpleGraph.map_adj f G _ _).mp h3
    rw [SimpleGraph.map_adj_apply] at h1 h2 h3 h4
    exact ⟨a', b', c', d', fun h => hab (congrArg f h), fun h => hac (congrArg f h),
      fun h => had (congrArg f h), fun h => hbc (congrArg f h), fun h => hbd (congrArg f h),
      fun h => hcd (congrArg f h), h1, h2, h3, h4⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    exact ⟨f a, f b, f c, f d, f.injective.ne hab, f.injective.ne hac, f.injective.ne had,
      f.injective.ne hbc, f.injective.ne hbd, f.injective.ne hcd,
      SimpleGraph.map_adj_apply.mpr h1, SimpleGraph.map_adj_apply.mpr h2,
      SimpleGraph.map_adj_apply.mpr h3, SimpleGraph.map_adj_apply.mpr h4⟩

/-- Adjacency in the lifted graph, through the cross edges. -/
private lemma liftBip_adj_iff (h : n + m = N) (x : Fin n × Fin m → Bool) (u v : Fin N) :
    (liftBip h x).Adj u v ↔
      ∃ c : Fin n × Fin m, Sym2.map (bipEmb h) (crossEdge c) = s(u, v) ∧ x c = true := by
  constructor
  · intro huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
    rcases a with i | j <;> rcases b with i' | j'
    · exact absurd hab (bipGraph_not_adj_inl_inl x i i')
    · exact ⟨(i, j'), by simp [crossEdge], hab⟩
    · exact ⟨(i', j), by simp [crossEdge, Sym2.eq_swap], hab⟩
    · exact absurd hab (bipGraph_not_adj_inr_inr x j j')
  · rintro ⟨⟨i, j⟩, hmap, hx⟩
    rw [crossEdge, Sym2.map_mk, Sym2.eq_iff] at hmap
    have hadj : (bipGraph x).Adj (.inl i) (.inr j) := hx
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SimpleGraph.map_adj_apply.mpr hadj
    · exact (SimpleGraph.map_adj_apply.mpr hadj).symm

private lemma crossIdx_eq_some (h : n + m = N) {c : Fin n × Fin m} {e : Sym2 (Fin N)}
    (hc : Sym2.map (bipEmb h) (crossEdge c) = e) : crossIdx h e = some c := by
  have he : ∃ c : Fin n × Fin m, Sym2.map (bipEmb h) (crossEdge c) = e := ⟨c, hc⟩
  unfold crossIdx
  rw [dite_eq_left he]
  exact congrArg some (crossEdge_injective
    (Sym2.map.injective (bipEmb h).injective (he.choose_spec.trans hc.symm)))

private lemma crossIdx_eq_none (h : n + m = N) {e : Sym2 (Fin N)}
    (he : ¬ ∃ c : Fin n × Fin m, Sym2.map (bipEmb h) (crossEdge c) = e) :
    crossIdx h e = none := by
  unfold crossIdx
  exact dite_eq_right he

/-- **Restriction and padding**: the adjacency read of the lifted graph is the bipartite input
padded with known zeros along `crossIdx`. -/
theorem adjRead_liftBip (h : n + m = N) (x : Fin n × Fin m → Bool) :
    adjRead (liftBip h x) = padRead (crossIdx h) x := by
  funext e
  induction e using Sym2.ind with
  | h u v =>
    have key : adjRead (liftBip h x) s(u, v) = true ↔ (liftBip h x).Adj u v := by
      unfold adjRead
      simp
    rw [Bool.eq_iff_iff, key, liftBip_adj_iff]
    by_cases hc : ∃ c : Fin n × Fin m, Sym2.map (bipEmb h) (crossEdge c) = s(u, v)
    · obtain ⟨c, hc⟩ := hc
      simp only [padRead, crossIdx_eq_some h hc]
      constructor
      · rintro ⟨c', hc', hx⟩
        have : c' = c := crossEdge_injective
          (Sym2.map.injective (bipEmb h).injective (hc'.trans hc.symm))
        exact this ▸ hx
      · exact fun hx => ⟨c, hc, hx⟩
    · simp only [padRead, crossIdx_eq_none h hc, Bool.false_eq_true, iff_false, not_exists,
        not_and]
      exact fun c hc' _ => hc ⟨c, hc'⟩

/-- A decider for all `N`-vertex graphs restricts to a decider for the public bipartition. -/
private lemma bip_of_graph {W : Type} [Fintype W] [DecidableEq W]
    {A : QAlg (Sym2 (Fin N)) Bool Bool W} {t : ℕ}
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    XorComputesWithErrorOn (A.restrictIdx (crossIdx (show N / 2 + (N - N / 2) = N by omega))) t
      (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) := by
  refine xorComputes_restrictIdx A _ t hA fun y =>
    ⟨liftBip (show N / 2 + (N - N / 2) = N by omega) y.1, adjRead_liftBip _ y.1, ?_⟩
  rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
    hasFourCycle_map_iff]

/-- **Theorem 1, four-cycle detection (XOR oracle on `Sym2 (Fin N)`).** For `N ≥ 10⁴⁵`, an
algorithm that decides whether an `N`-vertex graph contains a four-cycle, with `t` XOR queries in
the unordered adjacency model and error at most `1/3` on every `N`-vertex graph, satisfies
`N^{19/18}/10⁴⁸ ≤ t`. -/
theorem detection_lower (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ t :=
  unique_bipartite_detection_lower hN _ t (bip_of_graph hA)

/-- **Theorem 1, four-cycle detection (value oracle)**: `N^{19/18}/(2·10⁴⁸) ≤ t`. -/
theorem detection_lower_std (hN : 10 ^ 45 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / (2 * 10 ^ 48) ≤ t := by
  have h := detection_lower hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

end QuantumQueryProblems.FourCycle.Lower
