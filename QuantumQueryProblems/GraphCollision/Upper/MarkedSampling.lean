import QuantumQueryComplexity.Quantum.Amplitude.LabelSearch
import QuantumQueryComplexity.Quantum.Program
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Marked-neighbourhood sampling

[CGKLPZ26, Lemma 4.1 and Algorithm 5]. The known graph `G` on `n` vertices, a known source set
`S` of size `a`, a threshold `θ > 0` and a **declared count bound** `R`. The routine either
reports a collision (`none`) or returns a vertex set `D`, and the residual graph is
`isolate G D`: `G` with every edge at `D` deleted (`exists_sampleNbr`). Using

    sampleNbrBudget n a R θ ε = ⌈10⁵ (√n + √(aR)/θ) (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries on every execution:
* a reported collision is always real;
* on a positive input, a collision is reported or survives in the residual graph, except with
  probability `ε`;
* if `|M ∩ S| ≤ R`, then, except with probability `ε`, a collision is reported or every vertex has
  at most `θ` marked neighbours in `S` in the residual graph (`NbrBounded`).

Construction (for `ε < 1`, each step with error `ε/3`):
1. estimate `r = |M ∩ S|` by `r̂` (`exists_count`);
2. if `r̂ = 0` or `r̂ > 2R`, return `D = ∅`;
3. take `s = ⌈(2r̂/θ) ln(3n/ε)⌉` independent uniform marked samples `Z` from `S`
   (`exists_sample`); if sampling fails, return `D = ∅`;
4. search `N_G(Z)` for a marked vertex (`exists_count` on `N_G(Z)`); report a collision if the
   estimate is nonzero;
5. otherwise return `D = N_G(Z)`.

A vertex with more than `θ` marked neighbours in `S` is missed by every sample with probability
at most `(1 − θ/(2r̂))^s ≤ ε/(3n)` when `r ≤ 2r̂`; a union bound over the vertices gives the
neighbour bound. A deleted collision has a marked endpoint in `N_G(Z)`, so the search reports it.
A reported collision is real: the samples are marked, and the search estimate is surely `0`
when `N_G(Z)` has no marked vertex.

**Change from the paper.** The paper's cost bound `Õ(√n + √(ar)/θ)` holds conditionally on a good
count estimate, and its callers enforce a global cutoff. Here the caller declares a bound `R`
on `r` (both callers have one: Algorithm 6's invariant, and the count bound of Lemma 4.4), and
an estimate above `2R` returns `D = ∅`. A good estimate is at most `2r ≤ 2R`, so this changes
nothing on a good execution, and the budget is a worst-case bound on **every** execution.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Isolating a vertex set**: `G` with every edge that has an endpoint in `D` deleted. The
vertex labels and the marks are unchanged. -/
def isolate (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ D ∧ v ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    DecidableRel (isolate G D).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ D ∧ v ∉ D))

/-- **The marked neighbours in `S`** of `u`: `N_G(u) ∩ S ∩ M`. -/
def markedNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) (u : V) :
    Finset V :=
  G.neighborFinset u ∩ (S ∩ marked x)

/-- **Every vertex has at most `θ` marked neighbours in `S`.** -/
def NbrBounded (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) (θ : ℝ) :
    Prop :=
  ∀ u, ((markedNbrs G S x u).card : ℝ) ≤ θ

/-- **The sampling budget** for `n` vertices, a source of size `a`, a declared count bound `R`,
threshold `θ` and error `ε`: `⌈10⁵ (√n + √(aR)/θ) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def sampleNbrBudget (n a : ℕ) (R θ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt n + Real.sqrt (a * R) / θ) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-! ## Algorithm 5: the sample count, the budget, the miss bound and the program -/

/-- The number of samples for the estimate `r̂`: `⌈(2r̂/θ) ln(3n/ε)⌉`. -/
private noncomputable def snSamples (n : ℕ) (θ ε : ℝ) (rh : ℕ) : ℕ :=
  ⌈2 * rh / θ * Real.log (3 * n / ε)⌉₊

open Classical in
/-- The budget of Algorithm 5 for `ε < 1`, each step with error `ε/3`: the count
on `S`, the largest sampling budget over the estimates `1 ≤ r̂ ≤ min(a, 2R)`, and the search on
at most `n` labels. -/
private noncomputable def snCore (n a : ℕ) (R θ ε : ℝ) : ℕ :=
  labelCountBudget a (ε / 3) +
    ((range (a + 1)).filter fun rh : ℕ => 1 ≤ rh ∧ (rh : ℝ) ≤ 2 * R).sup
      (fun rh => sampleBudget a rh (snSamples n θ ε rh) (ε / 3)) +
    labelCountBudget n (ε / 3)

/-- The marked neighbours of `u` in `S` are the labels of `markedIn S x` adjacent to `u`. -/
private lemma mi_markedNbrs_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : V → Bool) (u : V) :
    markedNbrs G S x u = (markedIn S x).filter (fun v => v ∈ G.neighborFinset u) := by
  ext v
  simp only [markedNbrs, markedIn, marked, mem_inter, mem_filter, mem_univ, true_and]
  tauto

/-- The one-sample miss mass of `u`: the uniform marked sample avoids `N(u)` with probability
`1 - c_u / r`. -/
private lemma mi_sum_miss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : V → Bool) (u : V) (hA : (markedIn S x).card ≠ 0) :
    ∑ v, (if v ∉ G.neighborFinset u then
        (if v ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) else 0) =
      1 - ((markedNbrs G S x u).card : ℝ) / (markedIn S x).card := by
  have hsplit := card_filter_add_card_filter_not (s := markedIn S x)
    (fun v => v ∈ G.neighborFinset u)
  rw [← mi_markedNbrs_eq] at hsplit
  have hsum : ∑ v, (if v ∉ G.neighborFinset u then
      (if v ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) else 0) =
      ((markedIn S x).filter fun v => v ∉ G.neighborFinset u).card *
        (1 / ((markedIn S x).card : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_ite_mem_eq (markedIn S x)]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  rw [hsum]
  have hA' : ((markedIn S x).card : ℝ) ≠ 0 := by exact_mod_cast hA
  have hc : (((markedIn S x).filter fun v => v ∉ G.neighborFinset u).card : ℝ) =
      (markedIn S x).card - (markedNbrs G S x u).card := by
    rw [← hsplit]; push_cast; ring
  rw [hc]
  field_simp

open Classical in
/-- **The miss bound.** -/
private theorem mi_sn_miss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) {rh : ℕ}
    (hr : (markedIn S x).card ≤ 2 * rh) :
    ∑ y : Fin (snSamples (Fintype.card V) θ ε rh) → V,
      (if ∃ u, θ < ((markedNbrs G S x u).card : ℝ) ∧ ∀ j, y j ∉ G.neighborFinset u then
        ∏ j, (if y j ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) else 0) ≤
      ε / 3 := by
  set s := snSamples (Fintype.card V) θ ε rh
  set n := Fintype.card V
  set A := markedIn S x
  set H := univ.filter (fun u => θ < ((markedNbrs G S x u).card : ℝ)) with hH
  set f : V → ℝ := fun v => if v ∈ A then 1 / (A.card : ℝ) else 0 with hf
  have hf0 : ∀ v, 0 ≤ f v := by
    intro v
    simp only [hf]
    split_ifs <;> positivity
  have h1 : ∀ y : Fin s → V,
      (if ∃ u, θ < ((markedNbrs G S x u).card : ℝ) ∧ ∀ j, y j ∉ G.neighborFinset u then
        ∏ j, f (y j) else 0) ≤
      ∑ u ∈ H, ∏ j, (if y j ∉ G.neighborFinset u then f (y j) else 0) := by
    intro y
    by_cases h : ∃ u, θ < ((markedNbrs G S x u).card : ℝ) ∧ ∀ j, y j ∉ G.neighborFinset u
    · obtain ⟨u, hu, hy⟩ := h
      have hu' : u ∈ H := by simp [hH, hu]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨u, hu, hy⟩)]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun u =>
        ∏ j, (if y j ∉ G.neighborFinset u then f (y j) else 0)) ?_ hu')
      · exact prod_congr rfl fun j _ => by simp [hy j]
      · intro w _
        exact prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact sum_nonneg fun w _ => prod_nonneg fun j _ => by split_ifs <;> simp [hf0]
  have h2 : ∀ u ∈ H,
      ∑ y : Fin s → V, ∏ j, (if y j ∉ G.neighborFinset u then f (y j) else 0) ≤
        ε / (3 * n) := by
    intro u hu
    have hu' : θ < ((markedNbrs G S x u).card : ℝ) := (mem_filter.1 hu).2
    set c := (markedNbrs G S x u).card
    have hcA : c ≤ A.card :=
      card_le_card (by rw [mi_markedNbrs_eq]; exact filter_subset _ _)
    have hc1 : (0 : ℝ) < c := hθ.trans hu'
    have hApos : 0 < A.card := by
      have : 0 < c := by exact_mod_cast hc1
      omega
    have hrh : 0 < rh := by omega
    have hn0 : 0 < n := Fintype.card_pos_iff.2 ⟨u⟩
    have key : (∑ v, (if v ∉ G.neighborFinset u then f v else 0)) =
        1 - (c : ℝ) / A.card := mi_sum_miss G S x u hApos.ne'
    rw [← Fintype.sum_pow (fun v => if v ∉ G.neighborFinset u then f v else 0), key]
    have hAr : (0 : ℝ) < A.card := by exact_mod_cast hApos
    have hcAr : (c : ℝ) ≤ A.card := by exact_mod_cast hcA
    have hrhr : (A.card : ℝ) ≤ 2 * rh := by exact_mod_cast hr
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hL : 0 ≤ Real.log (3 * n / ε) :=
      Real.log_nonneg ((one_le_div hε0).2 (by linarith))
    have hsL : 2 * (rh : ℝ) / θ * Real.log (3 * n / ε) ≤ s := Nat.le_ceil _
    have hrh' : (0 : ℝ) < rh := by exact_mod_cast hrh
    have hcr : θ / (2 * rh) ≤ (c : ℝ) / A.card := by
      rw [div_le_div_iff₀ (by positivity) hAr]
      nlinarith
    have hexp : Real.log (3 * n / ε) ≤ s * ((c : ℝ) / A.card) := by
      calc Real.log (3 * n / ε)
          = 2 * (rh : ℝ) / θ * Real.log (3 * n / ε) * (θ / (2 * rh)) := by field_simp
        _ ≤ s * ((c : ℝ) / A.card) := mul_le_mul hsL hcr (by positivity) (by positivity)
    calc (1 - (c : ℝ) / A.card) ^ s ≤ Real.exp (-((c : ℝ) / A.card)) ^ s :=
          pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hAr]; exact hcAr)
            (Real.one_sub_le_exp_neg _) s
      _ = Real.exp (s * (-((c : ℝ) / A.card))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (3 * n / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / (3 * n) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc _ ≤ ∑ y : Fin s → V, ∑ u ∈ H,
          ∏ j, (if y j ∉ G.neighborFinset u then f (y j) else 0) := sum_le_sum fun y _ => h1 y
    _ = ∑ u ∈ H, ∑ y : Fin s → V,
          ∏ j, (if y j ∉ G.neighborFinset u then f (y j) else 0) := sum_comm
    _ ≤ ∑ _u ∈ H, ε / (3 * n) := sum_le_sum h2
    _ ≤ ε / 3 := by
      rw [sum_const, nsmul_eq_mul]
      have hHn : (H.card : ℝ) ≤ n := by exact_mod_cast card_le_univ H
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, mul_zero, div_zero]
        positivity
      · have h0' : (0 : ℝ) < n := by exact_mod_cast h0
        calc (H.card : ℝ) * (ε / (3 * n)) ≤ n * (ε / (3 * n)) :=
              mul_le_mul_of_nonneg_right hHn (by positivity)
          _ = ε / 3 := by field_simp

open Classical in
/-- **The miss bound.** For `snSamples n θ ε r̂` independent uniform marked samples
of `S` with `r ≤ 2r̂`, the probability that some vertex with more than `θ` marked neighbours in
`S` has no sample among its neighbours is at most `ε/3`. -/
private theorem sn_miss (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) {rh : ℕ}
    (hr : (markedIn S x).card ≤ 2 * rh) :
    ∑ y : Fin (snSamples (Fintype.card V) θ ε rh) → V,
      (if ∃ u, θ < ((markedNbrs G S x u).card : ℝ) ∧ ∀ j, y j ∉ G.neighborFinset u then
        ∏ j, (if y j ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) else 0) ≤
      ε / 3 := by
  exact mi_sn_miss G S x hθ hε0 hε1 hr

/-- `0 ≤ ln 3 < 2`. -/
private lemma sb_log_three : 0 ≤ Real.log 3 ∧ Real.log 3 < 2 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  linarith

/-- `ln(1/(ε/3)) = ln 3 + ln(1/ε)`. -/
private lemma sb_log_div_three {ε : ℝ} (hε0 : 0 < ε) :
    Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
  rw [← Real.log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp

/-- `1 ≤ √n` for `1 ≤ n`. -/
private lemma sb_one_le_sqrt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.sqrt n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'

/-- **The counting budget** on `b ≤ n` labels with error `ε/3` is at most `18000 √n (1 + L)`. -/
private lemma sb_count_le {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (labelCountBudget b (ε / 3) : ℝ) ≤ 18000 * Real.sqrt n * (1 + Real.log (1 / ε)) := by
  have h := labelCountBudget_le b (by linarith : 0 < ε / 3) (by linarith)
  rw [sb_log_div_three hε0] at h
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have h3 := sb_log_three
  have hsn := sb_one_le_sqrt hn
  have hsb : Real.sqrt b ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hb)
  have hsb0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  calc (labelCountBudget b (ε / 3) : ℝ)
      ≤ 3000 * (Real.sqrt b + 1) * (1 + (Real.log 3 + Real.log (1 / ε))) := h
    _ ≤ 3000 * (2 * Real.sqrt n) * (3 * (1 + Real.log (1 / ε))) := by
        gcongr 3000 * ?_ * ?_
        · linarith
        · linarith
    _ = 18000 * Real.sqrt n * (1 + Real.log (1 / ε)) := by ring

/-- A real bound on every element bounds the supremum of natural numbers. -/
private lemma sb_sup_le {s : Finset ℕ} {f : ℕ → ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, (f i : ℝ) ≤ B) : ((s.sup f : ℕ) : ℝ) ≤ B := by
  have h1 : s.sup f ≤ ⌊B⌋₊ := Finset.sup_le fun i hi => Nat.le_floor (h i hi)
  calc ((s.sup f : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ B := Nat.floor_le hB

/-- `r̂ √(a/r̂) ≤ 2 √(aR)` when `1 ≤ r̂ ≤ 2R`. -/
private lemma sb_rh_sqrt_le {a rh : ℕ} (hr1 : 1 ≤ rh) {R : ℝ} (hrR : (rh : ℝ) ≤ 2 * R) :
    (rh : ℝ) * Real.sqrt (a / rh) ≤ 2 * Real.sqrt (a * R) := by
  have hr' : (0 : ℝ) < rh := by exact_mod_cast hr1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have e : (rh : ℝ) * Real.sqrt (a / rh) = Real.sqrt (a * rh) := by
    rw [show (a : ℝ) * rh = rh ^ 2 * (a / rh) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hr'.le]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [e]
  calc Real.sqrt (a * rh) ≤ Real.sqrt (2 * (a * R)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt 2 * Real.sqrt (a * R) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (a * R) := by gcongr

/-- **One sampling budget** of Algorithm 5, for `1 ≤ r̂ ≤ a ≤ n` and `r̂ ≤ 2R`. -/
private lemma sb_sample_le {n a rh : ℕ} (hn : 1 ≤ n) (han : a ≤ n) (hr1 : 1 ≤ rh)
    (hra : rh ≤ a) {R θ ε : ℝ} (hrR : (rh : ℝ) ≤ 2 * R) (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (sampleBudget a rh (snSamples n θ ε rh) (ε / 3) : ℝ) ≤
      640 * (Real.sqrt (a * R) / θ) * (1 + Real.log (n + 1)) * (1 + Real.log (1 / ε)) +
        320 * Real.sqrt n * (1 + Real.log (1 / ε)) := by
  have h1 := sampleBudget_le (snSamples n θ ε rh) hr1 hra (by linarith : 0 < ε / 3)
    (by linarith)
  rw [sb_log_div_three hε0] at h1
  set L := Real.log (1 / ε) with hL_def
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr1
  have h3 := sb_log_three
  have hlogn : Real.log (3 * n / ε) = Real.log 3 + Real.log n + L := by
    rw [hL_def, ← Real.log_mul (by norm_num) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hln : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  set Λ := Real.log (3 * n / ε) with hΛ_def
  have hΛ0 : 0 ≤ Λ := by rw [hlogn]; linarith
  have hs : (snSamples n θ ε rh : ℝ) ≤ 2 * rh / θ * Λ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  set u := Real.sqrt (a / rh) with hu_def
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hun : u ≤ Real.sqrt n := by
    refine Real.sqrt_le_sqrt ?_
    calc (a : ℝ) / rh ≤ a := div_le_self (Nat.cast_nonneg _) hr'
      _ ≤ n := by exact_mod_cast han
  have hru := sb_rh_sqrt_le (a := a) hr1 hrR
  set Q := Real.sqrt (a * R) / θ with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  have hℓ0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  calc (sampleBudget a rh (snSamples n θ ε rh) (ε / 3) : ℝ)
      ≤ 80 * (snSamples n θ ε rh + 1 + (Real.log 3 + L)) * u := h1
    _ ≤ 80 * (2 * rh / θ * Λ + 2 + Real.log 3 + L) * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu0
    _ = 160 * Λ / θ * (rh * u) + 80 * (2 + Real.log 3 + L) * u := by ring
    _ ≤ 160 * Λ / θ * (2 * Real.sqrt (a * R)) + 80 * (4 + L) * Real.sqrt n := by
        gcongr
        linarith
    _ = 320 * Λ * Q + 80 * (4 + L) * Real.sqrt n := by rw [hQ_def]; ring
    _ ≤ 320 * (2 * (1 + Real.log (n + 1)) * (1 + L)) * Q + 80 * (4 * (1 + L)) * Real.sqrt n := by
        gcongr
        · rw [hlogn]; nlinarith
        · linarith
    _ = 640 * Q * (1 + Real.log (n + 1)) * (1 + L) + 320 * Real.sqrt n * (1 + L) := by ring

/-- **The budget of Algorithm 5** is at most `sampleNbrBudget`. -/
private theorem sb_sn_budget_le {n a : ℕ} (han : a ≤ n) (R : ℝ) {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    snCore n a R θ ε ≤ sampleNbrBudget n a R θ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : a = 0 := Nat.le_zero.mp han
    have h0 : snCore 0 0 R θ ε = 0 := by
      simp [snCore, labelCountBudget, labelCountClock]
    rw [h0]
    exact Nat.zero_le _
  set L := Real.log (1 / ε) with hL_def
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hsn := sb_one_le_sqrt hn
  set Q := Real.sqrt (a * R) / θ with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set B := 640 * Q * (1 + Real.log (n + 1)) * (1 + L) + 320 * Real.sqrt n * (1 + L) with hB_def
  have hB : 0 ≤ B := by positivity
  have key : (snCore n a R θ ε : ℝ) ≤
      10 ^ 5 * (Real.sqrt n + Q) * (1 + Real.log (n + 1)) * (1 + L) := by
    rw [snCore, Nat.cast_add, Nat.cast_add]
    refine (add_le_add (add_le_add (sb_count_le hn han hε0 hε1) (sb_sup_le hB fun rh hrh => ?_))
      (sb_count_le hn le_rfl hε0 hε1)).trans ?_
    · simp only [mem_filter, mem_range] at hrh
      exact sb_sample_le hn han hrh.2.1 (by omega) hrh.2.2 hθ hε0 hε1
    · rw [hB_def]
      have h1 : 0 ≤ Real.sqrt n * (1 + L) * Real.log (n + 1) := by positivity
      nlinarith
  unfold sampleNbrBudget
  exact_mod_cast key.trans (Nat.le_ceil _)

/-- **The budget of Algorithm 5** is at most `sampleNbrBudget`. -/
private theorem sn_budget_le {n a : ℕ} (han : a ≤ n) (R : ℝ) {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    snCore n a R θ ε ≤ sampleNbrBudget n a R θ ε := by
  exact sb_sn_budget_le han R hθ hε0 hε1

/-! ## Generic facts about realized laws -/

/-- Padding a realization to a larger budget (a copy of the library's private padding lemma). -/
private lemma sc_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A realized law has total mass one. -/
private lemma sc_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-- A sum of the complementary part. -/
private lemma sc_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-! ## Graph facts -/

/-- Adjacency in `isolate G D`. -/
private lemma sc_isolate_adj (G : SimpleGraph V) (D : Finset V) (u v : V) :
    (isolate G D).Adj u v ↔ G.Adj u v ∧ u ∉ D ∧ v ∉ D :=
  Iff.rfl

/-- Isolating nothing changes nothing. -/
private lemma sc_isolate_empty (G : SimpleGraph V) : isolate G ∅ = G := by
  ext u v
  simp [sc_isolate_adj]

/-- The marked labels of `S` are `S ∩ M`. -/
private lemma sc_markedIn_eq (S : Finset V) (x : V → Bool) : markedIn S x = S ∩ marked x := by
  ext v
  simp [markedIn, marked]

/-- A collision avoiding the unmarked set `N` survives the isolation of `N`. -/
private lemma sc_keep (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → Bool}
    (hx : HasCollision G x) {N : Finset V} (hN : (markedIn N x).card = 0) :
    HasCollision (isolate G N) x := by
  obtain ⟨u, v, huv, hu, hv⟩ := hx
  rw [Finset.card_eq_zero, sc_markedIn_eq, Finset.eq_empty_iff_forall_notMem] at hN
  have hu' : u ∉ N := fun h => hN u (by simp [marked, h, hu])
  have hv' : v ∉ N := fun h => hN v (by simp [marked, h, hv])
  exact ⟨u, v, (sc_isolate_adj G N u v).2 ⟨huv, hu', hv'⟩, hu, hv⟩

/-- With no marked label in `S`, every graph is neighbour-bounded. -/
private lemma sc_nbr_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : V → Bool) {θ : ℝ} (hθ : 0 < θ) (D : Finset V) (h : (markedIn S x).card = 0) :
    NbrBounded (isolate G D) S x θ := by
  intro u
  rw [Finset.card_eq_zero, sc_markedIn_eq] at h
  have : markedNbrs (isolate G D) S x u = ∅ := by simp [markedNbrs, h]
  simp [this, hθ.le]

/-- The neighbourhood `N_G(Z)` of the samples `y`. -/
private def sc_nbhd (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (y : Fin s → V) :
    Finset V :=
  univ.filter fun u => ∃ j, G.Adj (y j) u

/-- If every heavy vertex has a sample among its neighbours, isolating the neighbourhood of
the samples leaves every vertex with at most `θ` marked neighbours in `S`. -/
private lemma sc_nbr_bounded (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : V → Bool) {θ : ℝ} (hθ : 0 < θ) {s : ℕ} (y : Fin s → V)
    (hy : ∀ u, θ < ((markedNbrs G S x u).card : ℝ) → ∃ j, y j ∈ G.neighborFinset u) :
    NbrBounded (isolate G (sc_nbhd G y)) S x θ := by
  intro u
  by_cases hu : u ∈ sc_nbhd G y
  · have : markedNbrs (isolate G (sc_nbhd G y)) S x u = ∅ := by
      ext v
      simp [markedNbrs, sc_isolate_adj, hu]
    simp [this, hθ.le]
  · have h1 : ¬ θ < ((markedNbrs G S x u).card : ℝ) := by
      intro h
      obtain ⟨j, hj⟩ := hy u h
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact hu (by simp only [sc_nbhd, mem_filter, mem_univ, true_and]; exact ⟨j, hj.symm⟩)
    push Not at h1
    refine le_trans ?_ h1
    have hsub : markedNbrs (isolate G (sc_nbhd G y)) S x u ⊆ markedNbrs G S x u := by
      intro v hv
      simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset, sc_isolate_adj] at hv ⊢
      exact ⟨hv.1.1, hv.2⟩
    exact_mod_cast Finset.card_le_card hsub

/-! ## The subroutines -/

open Classical in
/-- The counting law of `exists_count` on a known set `T`, with error `δ`. -/
private noncomputable def sc_cnt (T : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    (V → Bool) → Fin (T.card + 1) → ℝ :=
  Classical.choose (exists_count T hδ)

open Classical in
/-- The properties of the counting law `sc_cnt`. -/
private lemma sc_cnt_spec (T : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    Realizes (id : (V → Bool) → V → Bool) (labelCountBudget T.card δ) (sc_cnt T hδ) ∧
      (∀ x, (markedIn T x).card = 0 → sc_cnt T hδ x 0 = 1) ∧
      ∀ x, 1 - δ ≤ ∑ rh : Fin (T.card + 1),
        if CountGood (markedIn T x).card rh then sc_cnt T hδ x rh else 0 :=
  Classical.choose_spec (exists_count T hδ)

/-- The sampling law of `exists_sample` on a known set `S`, with error `δ`. -/
private noncomputable def sc_smp (S : Finset V) (rh s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (V → Bool) → Option (Fin s → V) → ℝ :=
  Classical.choose (exists_sample S rh s hδ)

/-- The properties of the sampling law `sc_smp`. -/
private lemma sc_smp_spec (S : Finset V) (rh s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Realizes (id : (V → Bool) → V → Bool) (sampleBudget S.card rh s δ) (sc_smp S rh s hδ) ∧
      (∀ x y, sc_smp S rh s hδ x (some y) = (1 - sc_smp S rh s hδ x none) *
        ∏ j, if y j ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) ∧
      ∀ x, 0 < rh → rh ≤ 2 * (markedIn S x).card → sc_smp S rh s hδ x none ≤ δ :=
  Classical.choose_spec (exists_sample S rh s hδ)

open Classical in
/-- The bad mass of a count is at most its error. -/
private lemma sc_cnt_bad_le (T : Finset V) {δ : ℝ} (hδ : 0 < δ) (x : V → Bool) :
    ∑ c : Fin (T.card + 1),
      (if CountGood (markedIn T x).card c then 0 else sc_cnt T hδ x c) ≤ δ := by
  rw [sc_sum_ite_compl, sc_sum_eq_one (sc_cnt_spec T hδ).1 x]
  linarith [(sc_cnt_spec T hδ).2.2 x]

open Classical in
/-- A count of a set with a marked label is `0` with probability at most its error. -/
private lemma sc_cnt_zero_le (T : Finset V) {δ : ℝ} (hδ : 0 < δ) (x : V → Bool)
    (h : (markedIn T x).card ≠ 0) : sc_cnt T hδ x 0 ≤ δ := by
  refine le_trans ?_ (sc_cnt_bad_le T hδ x)
  have h0 : ¬ CountGood (markedIn T x).card ((0 : Fin (T.card + 1)) : ℕ) :=
    fun hc => h (hc.1.mp rfl)
  calc sc_cnt T hδ x 0
      = if CountGood (markedIn T x).card ((0 : Fin (T.card + 1)) : ℕ) then 0
          else sc_cnt T hδ x 0 := by simp only [h0, ↓reduceIte]
    _ ≤ _ := Finset.single_le_sum (f := fun c : Fin (T.card + 1) =>
          if CountGood (markedIn T x).card c then 0 else sc_cnt T hδ x c)
        (fun c _ => by
          split_ifs
          · exact le_rfl
          · exact (sc_cnt_spec T hδ).1.nonneg x c) (mem_univ _)

/-! ## The program -/

/-- The search step on `N`: return `N` if the count estimate is `0`, else report a
collision. -/
private noncomputable def sc_search (N : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    Prog V Bool (Option (Finset V)) :=
  .call (Fin (N.card + 1)) (labelCountBudget N.card δ) (sc_cnt N hδ) (sc_cnt_spec N hδ).1
    fun c => if (c : ℕ) = 0 then .ret (some N) else .ret none

/-- The sampling step for the estimate `rh`: sample, then search the neighbourhood of the
samples; return `∅` if sampling fails. -/
private noncomputable def sc_sample (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (θ ε : ℝ) (hδ : 0 < ε / 3) (rh : ℕ) : Prog V Bool (Option (Finset V)) :=
  .call (Option (Fin (snSamples (Fintype.card V) θ ε rh) → V))
    (sampleBudget S.card rh (snSamples (Fintype.card V) θ ε rh) (ε / 3))
    (sc_smp S rh _ hδ) (sc_smp_spec S rh _ hδ).1
    fun o => o.elim (.ret (some ∅)) fun y => sc_search (sc_nbhd G y) hδ

/-- **Algorithm 5**: count, then (unless the estimate is `0` or above `2R`) sample and
search. -/
private noncomputable def sc_prog (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R θ ε : ℝ) (hδ : 0 < ε / 3) : Prog V Bool (Option (Finset V)) :=
  .call (Fin (S.card + 1)) (labelCountBudget S.card (ε / 3)) (sc_cnt S hδ) (sc_cnt_spec S hδ).1
    fun rh => if (rh : ℕ) = 0 ∨ 2 * R < ((rh : ℕ) : ℝ) then .ret (some ∅)
      else sc_sample G S θ ε hδ rh

/-! ## Budget -/

/-- The counting budget is monotone in the number of labels. -/
private lemma sc_labelCountBudget_mono {a b : ℕ} (hab : a ≤ b) (δ : ℝ) :
    labelCountBudget a δ ≤ labelCountBudget b δ := by
  unfold labelCountBudget labelCountClock
  have : ⌈80 * Real.pi * Real.sqrt a⌉₊ ≤ ⌈80 * Real.pi * Real.sqrt b⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hab))
      (by positivity))
  exact Nat.mul_le_mul_left _ (by omega)

/-- The budget of the search step. -/
private lemma sc_search_budget (N : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    (sc_search N hδ).budget ≤ labelCountBudget (Fintype.card V) δ := by
  rw [sc_search, Prog.budget_call]
  have : (univ.sup fun c : Fin (N.card + 1) =>
      (if (c : ℕ) = 0 then Prog.ret (some N) else Prog.ret none :
        Prog V Bool (Option (Finset V))).budget) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun c _ => by split_ifs <;> simp [Prog.budget])
  rw [this, add_zero]
  exact sc_labelCountBudget_mono (card_le_univ N) δ

/-- The budget of the sampling step. -/
private lemma sc_sample_budget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (θ ε : ℝ) (hδ : 0 < ε / 3) (rh : ℕ) :
    (sc_sample G S θ ε hδ rh).budget ≤
      sampleBudget S.card rh (snSamples (Fintype.card V) θ ε rh) (ε / 3) +
        labelCountBudget (Fintype.card V) (ε / 3) := by
  rw [sc_sample, Prog.budget_call]
  refine Nat.add_le_add_left (Finset.sup_le fun o _ => ?_) _
  cases o with
  | none => simp [Prog.budget]
  | some y => exact sc_search_budget _ _

/-- **The budget of Algorithm 5** is at most `snCore`. -/
private lemma sc_prog_budget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R θ ε : ℝ) (hδ : 0 < ε / 3) :
    (sc_prog G S R θ ε hδ).budget ≤ snCore (Fintype.card V) S.card R θ ε := by
  rw [sc_prog, Prog.budget_call, snCore, add_assoc]
  refine Nat.add_le_add_left (Finset.sup_le fun rh _ => ?_) _
  split_ifs with h
  · simp [Prog.budget]
  · push Not at h
    refine (sc_sample_budget G S θ ε hδ rh).trans (Nat.add_le_add_right ?_ _)
    refine Finset.le_sup (f := fun rh => sampleBudget S.card rh
      (snSamples (Fintype.card V) θ ε rh) (ε / 3)) ?_
    simp only [mem_filter, mem_range]
    exact ⟨rh.isLt, Nat.one_le_iff_ne_zero.mpr h.1, h.2⟩

/-! ## Laws -/

/-- The law of the search step at `some D`: `N` with the probability of the estimate `0`. -/
private lemma sc_search_some (N D : Finset V) {δ : ℝ} (hδ : 0 < δ) (x : V → Bool) :
    (sc_search N hδ).law x (some D) = if D = N then sc_cnt N hδ x 0 else 0 := by
  rw [sc_search, Prog.law_call, Fin.sum_univ_succ]
  simp [Prog.law]

/-- The law of the search step at `none`: a nonzero estimate. -/
private lemma sc_search_none (N : Finset V) {δ : ℝ} (hδ : 0 < δ) (x : V → Bool) :
    (sc_search N hδ).law x none = 1 - sc_cnt N hδ x 0 := by
  have h1 := sc_sum_eq_one (sc_cnt_spec N hδ).1 x
  rw [Fin.sum_univ_succ] at h1
  rw [sc_search, Prog.law_call, Fin.sum_univ_succ]
  simp [Prog.law]
  linarith

/-- The error of a return. -/
private lemma sc_ret_err (o₀ : Option (Finset V)) (x : V → Bool)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (h : Corr o₀) :
    ∑ o, (if Corr o then 0 else (Prog.ret o₀ : Prog V Bool (Option (Finset V))).law x o) = 0 := by
  refine Finset.sum_eq_zero fun o _ => ?_
  simp only [Prog.law]
  split_ifs with h1 h2
  · rfl
  · subst h2
    exact absurd h h1
  · rfl

/-- The error of the search step, when a report is always correct. -/
private lemma sc_search_err (N : Finset V) {δ : ℝ} (hδ : 0 < δ) (x : V → Bool)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none) :
    ∑ o, (if Corr o then 0 else (sc_search N hδ).law x o) =
      if Corr (some N) then 0 else sc_cnt N hδ x 0 := by
  rw [Fintype.sum_option]
  simp only [hnone, ↓reduceIte, zero_add, sc_search_some]
  rw [Finset.sum_eq_single N]
  · simp
  · intro D _ hD
    simp [hD]
  · simp

/-- From an error bound to the form of the clauses. -/
private lemma sc_clause (p : Prog V Bool (Option (Finset V))) (x : V → Bool)
    (C : Finset V → Prop) [DecidablePred C] (Corr : Option (Finset V) → Prop)
    [DecidablePred Corr] (hnone : Corr none) (hsome : ∀ D, Corr (some D) ↔ C D) {δ : ℝ}
    (h : ∑ o, (if Corr o then 0 else p.law x o) ≤ δ) :
    1 - δ ≤ p.law x none + ∑ D, if C D then p.law x (some D) else 0 := by
  rw [sc_sum_ite_compl, Prog.sum_law, Fintype.sum_option] at h
  simp only [hnone, ↓reduceIte] at h
  have hc : ∀ D, (if Corr (some D) then p.law x (some D) else 0) =
      if C D then p.law x (some D) else 0 := fun D => by
    by_cases hC : C D
    · simp [hC, (hsome D).2 hC]
    · simp [hC, mt (hsome D).1 hC]
  simp only [hc] at h
  linarith

/-! ## Sound reports -/

/-- **Sound reports** of the sampling step: on a negative input it never reports. -/
private lemma sc_sample_none_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (θ ε : ℝ) (hδ : 0 < ε / 3) (rh : ℕ) {x : V → Bool} (hneg : ¬ HasCollision G x) :
    (sc_sample G S θ ε hδ rh).law x none = 0 := by
  rw [sc_sample, Prog.law_call]
  refine Finset.sum_eq_zero fun o _ => ?_
  cases o with
  | none => simp [Prog.law]
  | some y =>
    simp only [Option.elim_some]
    rw [sc_search_none]
    by_cases hy : ∀ j, y j ∈ markedIn S x
    · have hN : (markedIn (sc_nbhd G y) x).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [markedIn, sc_nbhd, mem_filter, mem_univ, true_and] at hu
        obtain ⟨⟨j, hj⟩, hxu⟩ := hu
        have hyj := hy j
        simp only [markedIn, mem_filter] at hyj
        exact hneg ⟨y j, u, hj, hyj.2, hxu⟩
      rw [(sc_cnt_spec _ hδ).2.1 x hN]
      ring
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      rw [(sc_smp_spec S rh _ hδ).2.1 x y, Finset.prod_eq_zero (mem_univ j) (by simp [hj])]
      ring

/-! ## Preservation -/

/-- **Preservation** in the search step: a lost collision makes the estimate nonzero, except
with probability `δ`. -/
private lemma sc_search_err_keep (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {δ : ℝ} (hδ : 0 < δ) {x : V → Bool} (hx : HasCollision G x)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (hsome : ∀ D, HasCollision (isolate G D) x → Corr (some D)) :
    ∑ o, (if Corr o then 0 else (sc_search N hδ).law x o) ≤ δ := by
  rw [sc_search_err N hδ x Corr hnone]
  by_cases hN : (markedIn N x).card = 0
  · simp only [hsome _ (sc_keep G hx hN), ↓reduceIte]
    exact hδ.le
  · split_ifs
    · exact hδ.le
    · exact sc_cnt_zero_le N hδ x hN

/-- **Preservation** in the sampling step. -/
private lemma sc_sample_err_keep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (θ ε : ℝ) (hδ : 0 < ε / 3) (rh : ℕ) {x : V → Bool} (hx : HasCollision G x)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (hsome : ∀ D, HasCollision (isolate G D) x → Corr (some D)) :
    ∑ o, (if Corr o then 0 else (sc_sample G S θ ε hδ rh).law x o) ≤ 0 + ε / 3 := by
  rw [sc_sample]
  refine Prog.bad_call_le x (fun _ => True) Corr hδ.le (by simp) fun o _ => ?_
  cases o with
  | none =>
    simp only [Option.elim_none]
    rw [sc_ret_err _ x Corr (hsome _ (by rwa [sc_isolate_empty]))]
    exact hδ.le
  | some y =>
    simp only [Option.elim_some]
    exact sc_search_err_keep G _ hδ hx Corr hnone hsome

/-! ## Neighbour bound -/

open Classical in
/-- **Neighbour bound** in the sampling step: for an estimate with `0 < rh`, `rh ≤ 2r` and
`r ≤ 2 rh`, sampling fails with probability at most `ε/3`, the samples miss a heavy vertex
with probability at most `ε/3`, and otherwise the output is correct. -/
private lemma sc_sample_err_nbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < ε / 3) {rh : ℕ}
    {x : V → Bool} (hrh0 : 0 < rh) (hr1 : rh ≤ 2 * (markedIn S x).card)
    (hr2 : (markedIn S x).card ≤ 2 * rh)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (hsome : ∀ D, NbrBounded (isolate G D) S x θ → Corr (some D)) :
    ∑ o, (if Corr o then 0 else (sc_sample G S θ ε hδ rh).law x o) ≤ ε / 3 + ε / 3 + 0 := by
  rw [sc_sample]
  refine Prog.bad_call_le x
    (fun o : Option (Fin (snSamples (Fintype.card V) θ ε rh) → V) => o.elim False fun y =>
      ∀ u, θ < ((markedNbrs G S x u).card : ℝ) → ∃ j, y j ∈ G.neighborFinset u)
    Corr le_rfl ?_ ?_
  · rw [Fintype.sum_option]
    refine add_le_add ?_
      (le_trans (Finset.sum_le_sum fun y _ => ?_) (sn_miss G S x hθ hε0 hε1 hr2))
    · split_ifs with h
      · exact (show False from h).elim
      · exact (sc_smp_spec S rh _ hδ).2.2 x hrh0 hr1
    have hprod : 0 ≤ ∏ j, (if y j ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
    split_ifs with h1 h2 h2
    · exact hprod
    · exact le_rfl
    · rw [(sc_smp_spec S rh _ hδ).2.1 x y]
      have := (sc_smp_spec S rh (snSamples (Fintype.card V) θ ε rh) hδ).1.nonneg x none
      nlinarith
    · exfalso
      simp only [Option.elim_some] at h1
      push Not at h1
      exact h2 h1
  · intro o ho
    cases o with
    | none => exact ho.elim
    | some y =>
      simp only [Option.elim_some]
      rw [sc_search_err _ hδ x Corr hnone]
      simp only [Option.elim_some] at ho
      simp only [hsome _ (sc_nbr_bounded G S x hθ y ho), ↓reduceIte, le_refl]

/-! ## The three clauses -/

/-- **Sound reports**: on a negative input Algorithm 5 never reports. -/
private lemma sc_prog_none (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R θ ε : ℝ) (hδ : 0 < ε / 3) {x : V → Bool} (hx : ¬ HasCollision G x) :
    (sc_prog G S R θ ε hδ).law x none = 0 := by
  rw [sc_prog, Prog.law_call]
  refine Finset.sum_eq_zero fun rh _ => ?_
  split_ifs
  · simp [Prog.law]
  · rw [sc_sample_none_eq G S θ ε hδ rh hx, mul_zero]

/-- **Preservation**: on a positive input a collision is reported or survives, except with
probability `ε/3`. -/
private lemma sc_prog_err_keep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R θ ε : ℝ) (hδ : 0 < ε / 3) {x : V → Bool} (hx : HasCollision G x)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (hsome : ∀ D, HasCollision (isolate G D) x → Corr (some D)) :
    ∑ o, (if Corr o then 0 else (sc_prog G S R θ ε hδ).law x o) ≤ ε := by
  rw [sc_prog]
  refine (Prog.bad_call_le x (fun _ => True) Corr (ε := 0) (ε' := 0 + ε / 3) (by positivity)
    (by simp) fun rh _ => ?_).trans (by linarith)
  split_ifs
  · rw [sc_ret_err _ x Corr (hsome _ (by rwa [sc_isolate_empty]))]
    positivity
  · exact sc_sample_err_keep G S θ ε hδ rh hx Corr hnone hsome

open Classical in
/-- **Neighbour bound**: if `|S ∩ M| ≤ R`, a collision is reported or the residual graph is
neighbour-bounded, except with probability `ε`. -/
private lemma sc_prog_err_nbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R : ℝ) {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < ε / 3)
    {x : V → Bool} (hR : ((markedIn S x).card : ℝ) ≤ R)
    (Corr : Option (Finset V) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (hsome : ∀ D, NbrBounded (isolate G D) S x θ → Corr (some D)) :
    ∑ o, (if Corr o then 0 else (sc_prog G S R θ ε hδ).law x o) ≤ ε := by
  by_cases hr0 : (markedIn S x).card = 0
  · have hall : ∀ o, Corr o := fun o => by
      cases o with
      | none => exact hnone
      | some D => exact hsome D (sc_nbr_zero G S x hθ D hr0)
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun o _ => ?_)) hε0.le
    simp [hall o]
  · rw [sc_prog]
    refine (Prog.bad_call_le x (fun rh : Fin (S.card + 1) => CountGood (markedIn S x).card rh)
      Corr (ε := ε / 3) (ε' := ε / 3 + ε / 3 + 0) (by positivity) (sc_cnt_bad_le S hδ x)
      fun rh hrh => ?_).trans (by linarith)
    have hrh0 : (rh : ℕ) ≠ 0 := fun h => hr0 (hrh.1.mp h)
    have hrh1 : (rh : ℕ) ≤ 2 * (markedIn S x).card := hrh.2.2.1
    have hne : ¬ ((rh : ℕ) = 0 ∨ 2 * R < ((rh : ℕ) : ℝ)) := by
      push Not
      refine ⟨hrh0, ?_⟩
      have : ((rh : ℕ) : ℝ) ≤ 2 * ((markedIn S x).card : ℝ) := by exact_mod_cast hrh1
      linarith
    simp only [hne, ↓reduceIte]
    exact sc_sample_err_nbr G S hθ hε0 hε1 hδ (Nat.pos_of_ne_zero hrh0) hrh1 hrh.2.1 Corr
      hnone hsome

open Classical in
/-- **Algorithm 5 for `ε < 1`**, with the budget `snCore`. -/
private theorem sc_sn_core (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (R : ℝ) {θ ε : ℝ}
    (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (snCore (Fintype.card V) S.card R θ ε) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((S ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) S x θ then P x (some D) else 0 := by
  have hδ : 0 < ε / 3 := by positivity
  refine ⟨fun x o => (sc_prog G S R θ ε hδ).law x o,
    sc_realizes_mono (sc_prog G S R θ ε hδ).realizes (sc_prog_budget G S R θ ε hδ),
    fun x hx => sc_prog_none G S R θ ε hδ hx, fun x hx => ?_, fun x hR => ?_⟩
  · exact sc_clause _ x (fun D => HasCollision (isolate G D) x)
      (fun o => ∀ D, o = some D → HasCollision (isolate G D) x) (by simp) (by simp)
      (sc_prog_err_keep G S R θ ε hδ hx _ (by simp)
        fun D hD D' h => by obtain rfl := Option.some.inj h; exact hD)
  · have hS : ((markedIn S x).card : ℝ) ≤ R := by rwa [sc_markedIn_eq]
    exact sc_clause _ x (fun D => NbrBounded (isolate G D) S x θ)
      (fun o => ∀ D, o = some D → NbrBounded (isolate G D) S x θ) (by simp) (by simp)
      (sc_prog_err_nbr G S R hθ hε0 hε1 hδ hS _ (by simp)
        fun D hD D' h => by obtain rfl := Option.some.inj h; exact hD)

open Classical in
/-- **Algorithm 5 for `ε < 1`**, with the budget `snCore`. -/
private theorem sn_core (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (R : ℝ) {θ ε : ℝ}
    (hθ : 0 < θ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (snCore (Fintype.card V) S.card R θ ε) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((S ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) S x θ then P x (some D) else 0 := by
  exact sc_sn_core G S R hθ hε0 hε1

/-- A constant law on `Option (Finset V)` needs no queries. -/
private lemma as_realizes_const (c : Option (Finset V)) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- The constant law `some D₀`, padded to any budget, with its `none` mass `0` and a nonnegative
filtered sum. -/
private lemma as_const_facts (D₀ : Finset V) (q : ℕ) :
    Realizes (id : (V → Bool) → V → Bool) q
        (fun _ o => if o = some D₀ then (1 : ℝ) else 0) ∧
      ∀ p : Finset V → Prop, [DecidablePred p] →
        0 ≤ ∑ D, if p D then (if (some D : Option (Finset V)) = some D₀ then (1 : ℝ) else 0)
          else 0 := by
  refine ⟨sc_realizes_mono (as_realizes_const (some D₀)) (Nat.zero_le q), fun p _ => ?_⟩
  exact Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num

open Classical in
/-- **Marked-neighbourhood sampling** (assembly of `exists_sampleNbr`). -/
private theorem as_exists_sampleNbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (R : ℝ)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (sampleNbrBudget (Fintype.card V) S.card R θ ε) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((S ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) S x θ then P x (some D) else 0 := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨P, hP, h1, h2, h3⟩ := sn_core G S R hθ hε0 hε1
    exact ⟨P, sc_realizes_mono hP (sn_budget_le (Finset.card_le_univ S) R hθ hε0 hε1),
      h1, h2, h3⟩
  · obtain ⟨hR, hs⟩ := as_const_facts (∅ : Finset V) (sampleNbrBudget (Fintype.card V) S.card R θ ε)
    refine ⟨_, hR, fun x _ => by simp, fun x _ => ?_, fun x _ => ?_⟩
    · have := hs (fun D => HasCollision (isolate G D) x)
      simp only [reduceCtorEq, ite_false, zero_add]
      linarith
    · have := hs (fun D => NbrBounded (isolate G D) S x θ)
      simp only [reduceCtorEq, ite_false, zero_add]
      linarith

open Classical in
/-- **Marked-neighbourhood sampling** [CGKLPZ26, Lemma 4.1 and Algorithm 5]: `none` reports a
collision, `some D` returns the residual graph `isolate G D`. With the fixed budget
`sampleNbrBudget n |S| R θ ε`: a reported collision is real; on a positive input a collision is
reported or survives, except with probability `ε`; and if `|M ∩ S| ≤ R`, then, except with
probability `ε`, a collision is reported or every vertex has at most `θ` marked neighbours in `S`
in the residual graph. -/
theorem exists_sampleNbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (R : ℝ)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (sampleNbrBudget (Fintype.card V) S.card R θ ε) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((S ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) S x θ then P x (some D) else 0 := by
  exact as_exists_sampleNbr G S R hθ hε0

end QuantumQueryProblems.GraphCollision.Upper
