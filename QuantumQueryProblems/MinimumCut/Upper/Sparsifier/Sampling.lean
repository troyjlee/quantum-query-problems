import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Packing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One sampling round of the cut sparsifier: milestone 2 of the sparsifier plan

The probabilistic step of the half-sampling sparsifier (`docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`,
milestone 2; the note `quantum-cut-sparsification.tex`, Lemma "One forest describes the random part
of a cut"). In one round the algorithm sets aside the canonical packing `B` of `k` forests of the
active graph and tosses a fair coin for every other slot: tails deletes the slot, heads doubles its
weight (`roundMult`). With `k ≥ 4 η⁻² ln(4 n N² / ρ)` (`n` vertices, `N` slots), every cut weight
(`slotCut`) is preserved within a factor `1 ± η` with probability at least `1 − ρ`
(`halfSample_allCuts_packing`).

## Probability

A coin table `c : ι → Bool` is uniform: `coinProb p` is the fraction of the `2 ^ N` tables
satisfying `p`, the probability for independent fair coins indexed by slot. Hoeffding's inequality
for fair signs (`coinProb_sign_tail_le`) is proved from the finite moment generating function:
`Σ_c exp(λ Σ_{i∈P} ±1) ≤ 2 ^ N exp(|P| λ² / 2)` by `cosh λ ≤ exp(λ² / 2)`, then Markov's inequality.
(The plan proposed Mathlib's subgaussian bounds on a product measure; the finite proof needs no
measure theory and gives the same bound.)

## The proof

* Unit weights (`coinProb_round_unit_le`). The change of a cut is the sum of the signs of its
  crossing residual slots, so it depends only on the projection `P` of the cut on the residual
  slots. Cuts crossing fewer than `k` slots have `P = ∅`. In the shell `jk ≤ d < (j + 1) k` there
  are at most `k nʲ` projections (milestone 1), each with `|P| < 2jk`, and Hoeffding with
  `t = ηjk ≤ ηd` bounds each failure by `2 exp(−η² j k / 4)`. The union bound gives the note's
  tail `2k Σ_{j ≥ 1} (n e^{−η²k/4})ʲ`.
* Weights (`halfSample_allCuts_shell`). At a positive threshold `a`, keep the slots of weight at
  least `a` and count each once. The threshold property (every positive residual slot is joined in
  each forest through slots at least as heavy) gives the unit-weight bound at each of at most `N`
  thresholds, with the same coins. The layer-cake identity `sum_mul_eq_sum_gap`,
  `Σ_e x_e w_e = Σ_ℓ (a_ℓ − a_{ℓ−1}) Σ_{w_e ≥ a_ℓ} x_e`, turns simultaneous accuracy of the
  threshold counts into accuracy of the weighted cut, since all gaps are positive.
* The choice of `k` (`halfSample_allCuts`). If `k > N`, no cut crosses a residual slot. Otherwise
  `x = n e^{−η²k/4} ≤ ρ / (4N²) ≤ 1/4` and `N · 2k x / (1 − x) ≤ ρ`.
* The packing (`halfSample_allCuts_packing`). For a priority list sorted by decreasing weight, the
  threshold property is `packing_threshold_reachable` (milestone 3).

Weights are nonnegative reals; a slot of weight `0` is absent. A loop never crosses a cut.
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable (ends : ι → Sym2 V)

/-- The sign `+1` (heads) or `-1` (tails) of a fair coin. -/
def coinSign (b : Bool) : ℝ := if b then 1 else -1

open Classical in
/-- The probability of an event `p` for a uniformly random **coin table** `c : ι → Bool`, one
independent fair coin per slot: the fraction of the `2 ^ |ι|` tables satisfying `p`. -/
noncomputable def coinProb (p : (ι → Bool) → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card (ι → Bool)

section Coins

omit [DecidableEq V] [Fintype V] in
private lemma card_coins : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

private lemma coinProb_mono {p q : (ι → Bool) → Prop} (h : ∀ c, p c → q c) :
    coinProb p ≤ coinProb q := by
  classical
  unfold coinProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun c hc => by
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, h c hc.2⟩

private lemma coinProb_eq_zero {p : (ι → Bool) → Prop} (h : ∀ c, ¬ p c) : coinProb p = 0 := by
  classical
  unfold coinProb
  rw [filter_false_of_mem fun c _ => h c, card_empty, Nat.cast_zero, zero_div]

private lemma coinProb_le_sum {κ : Type} (s : Finset κ) (q : κ → (ι → Bool) → Prop)
    {p : (ι → Bool) → Prop} (h : ∀ c, p c → ∃ x ∈ s, q x c) :
    coinProb p ≤ ∑ x ∈ s, coinProb (q x) := by
  classical
  unfold coinProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : univ.filter p ⊆ s.biUnion fun x => univ.filter (q x) := by
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨x, hx, hq⟩ := h c hc.2
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hq⟩⟩
  calc ((univ.filter p).card : ℝ)
      ≤ ((s.biUnion fun x => univ.filter (q x)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ x ∈ s, ((univ.filter (q x)).card : ℝ) := by exact_mod_cast card_biUnion_le

private lemma coinProb_le_add {p q r : (ι → Bool) → Prop} (h : ∀ c, r c → p c ∨ q c) :
    coinProb r ≤ coinProb p + coinProb q := by
  have := coinProb_le_sum (ι := ι) (univ : Finset Bool) (fun b => if b then p else q)
    (p := r) fun c hc => by
      rcases h c hc with h' | h'
      · exact ⟨true, mem_univ _, by simpa using h'⟩
      · exact ⟨false, mem_univ _, by simpa using h'⟩
  simpa [add_comm] using this

/-- The moment generating function of a sum of fair signs. -/
private lemma sum_exp_le (P : Finset ι) (l : ℝ) :
    ∑ c : ι → Bool, Real.exp (l * ∑ i ∈ P, coinSign (c i)) ≤
      2 ^ Fintype.card ι * Real.exp (P.card * l ^ 2 / 2) := by
  have h1 : ∀ c : ι → Bool, Real.exp (l * ∑ i ∈ P, coinSign (c i)) =
      ∏ i, (if i ∈ P then Real.exp (l * coinSign (c i)) else 1) := by
    intro c
    rw [mul_sum, Real.exp_sum, prod_ite_mem, univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ P then Real.exp (l * coinSign b) else 1)]
  calc ∏ i, ∑ b : Bool, (if i ∈ P then Real.exp (l * coinSign b) else 1)
      ≤ ∏ i, (2 * if i ∈ P then Real.exp (l ^ 2 / 2) else 1) := by
        apply prod_le_prod₀
        · intro i _
          exact sum_nonneg fun b _ => by split_ifs <;> positivity
        · intro i _
          rw [Fintype.sum_bool]
          split_ifs with h
          · have hc := Real.cosh_le_exp_half_sq l
            rw [Real.cosh_eq] at hc
            simp only [coinSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
            linarith
          · norm_num
    _ = 2 ^ Fintype.card ι * Real.exp (P.card * l ^ 2 / 2) := by
        rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const,
          ← Real.exp_nat_mul]
        ring_nf

/-- Markov's inequality for the moment generating function. -/
private lemma coinProb_le_exp (P : Finset ι) (l s : ℝ) :
    coinProb (fun c : ι → Bool => s ≤ l * ∑ i ∈ P, coinSign (c i)) ≤
      Real.exp (P.card * l ^ 2 / 2 - s) := by
  classical
  unfold coinProb
  rw [card_coins, Nat.cast_pow, Nat.cast_two, div_le_iff₀ (by positivity)]
  set F := univ.filter fun c : ι → Bool => s ≤ l * ∑ i ∈ P, coinSign (c i)
  have key : (F.card : ℝ) * Real.exp s ≤ 2 ^ Fintype.card ι * Real.exp (P.card * l ^ 2 / 2) :=
    calc (F.card : ℝ) * Real.exp s = ∑ c ∈ F, Real.exp s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ F, Real.exp (l * ∑ i ∈ P, coinSign (c i)) :=
          sum_le_sum fun c hc => Real.exp_le_exp.2 (mem_filter.1 hc).2
      _ ≤ ∑ c : ι → Bool, Real.exp (l * ∑ i ∈ P, coinSign (c i)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ _ := sum_exp_le P l
  have hpos := Real.exp_pos s
  rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

end Coins

/-- **Hoeffding's inequality for fair signs.** For `t ≥ 0` and `m > 0` with `|P| ≤ m`, the sum of
the signs of the coins of `P` has absolute value at least `t` with probability at most
`2 exp(−t² / (2m))`. -/
theorem coinProb_sign_tail_le (P : Finset ι) {m t : ℝ} (hm : 0 < m) (hP : (P.card : ℝ) ≤ m)
    (ht : 0 ≤ t) :
    coinProb (fun c : ι → Bool => t ≤ |∑ i ∈ P, coinSign (c i)|) ≤
      2 * Real.exp (-(t ^ 2) / (2 * m)) := by
  have hl : 0 ≤ t / m := div_nonneg ht hm.le
  have hexp : ∀ l : ℝ, l ^ 2 = (t / m) ^ 2 →
      Real.exp (P.card * l ^ 2 / 2 - t ^ 2 / m) ≤ Real.exp (-(t ^ 2) / (2 * m)) := by
    intro l hl2
    apply Real.exp_le_exp.2
    rw [hl2]
    have h1 : (P.card : ℝ) * (t / m) ^ 2 / 2 ≤ m * (t / m) ^ 2 / 2 := by gcongr
    have h2 : m * (t / m) ^ 2 / 2 - t ^ 2 / m = -(t ^ 2) / (2 * m) := by field_simp; ring
    linarith
  calc coinProb (fun c : ι → Bool => t ≤ |∑ i ∈ P, coinSign (c i)|)
      ≤ coinProb (fun c : ι → Bool => t ^ 2 / m ≤ t / m * ∑ i ∈ P, coinSign (c i)) +
        coinProb (fun c : ι → Bool => t ^ 2 / m ≤ -(t / m) * ∑ i ∈ P, coinSign (c i)) := by
        apply coinProb_le_add
        intro c hc
        rcases le_abs.1 hc with h | h
        · left
          calc t ^ 2 / m = t / m * t := by ring
            _ ≤ t / m * ∑ i ∈ P, coinSign (c i) := mul_le_mul_of_nonneg_left h hl
        · right
          calc t ^ 2 / m = t / m * t := by ring
            _ ≤ t / m * -∑ i ∈ P, coinSign (c i) := mul_le_mul_of_nonneg_left h hl
            _ = _ := by ring
    _ ≤ Real.exp (-(t ^ 2) / (2 * m)) + Real.exp (-(t ^ 2) / (2 * m)) := by
        gcongr
        · exact (coinProb_le_exp P _ _).trans (hexp _ rfl)
        · exact (coinProb_le_exp P _ _).trans (hexp _ (neg_sq _))
    _ = 2 * Real.exp (-(t ^ 2) / (2 * m)) := by ring


/-! ## One round with unit weights -/

omit [Fintype ι] in
private lemma crossing_mono {S : Finset V} {R E : Finset ι} (h : R ⊆ E) :
    crossing ends S R ⊆ crossing ends S E := by
  intro i hi
  rw [mem_crossing] at hi ⊢
  exact ⟨h hi.1, hi.2⟩

/-- **One round with unit weights.** Let `k > 0` pairwise disjoint sets `F_i ⊆ E` of at most
`n − 1` slots each join the endpoints of every slot of `R ⊆ E`. A cut of `S` crossing `d` slots
of `E` changes by the sum of the signs of its crossing slots of `R` when every slot of `R` is
deleted on tails and doubled on heads. With probability at least `1 − Σ_{1 ≤ j ≤ |E|/k}
2 k nʲ exp(−η² j k / 4)`, every cut changes by at most `η d`. -/
theorem coinProb_round_unit_le {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hRE : R ⊆ E) (hR : ∀ e ∈ R, ∀ i, Spans ends (Fs i) (ends e)) {η : ℝ} (hη : 0 ≤ η) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S E).card < |∑ i ∈ crossing ends S R, coinSign (c i)|) ≤
      ∑ j ∈ Icc 1 (E.card / k),
        2 * k * (Fintype.card V : ℝ) ^ j * Real.exp (-(η ^ 2 * j * k / 4)) := by
  classical
  set Pr : ℕ → Finset (Finset ι) := fun j =>
    (univ.filter fun S : Finset V =>
        j * k ≤ (crossing ends S E).card ∧ (crossing ends S E).card < (j + 1) * k).image
      fun S => crossing ends S R with hPr
  have hPrcard : ∀ j, (Pr j).card ≤ k * Fintype.card V ^ j := fun j =>
    card_cutProjections_le (ends := ends) hk Fs hdisj hcard hFE hR j
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have step1 : coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S E).card < |∑ i ∈ crossing ends S R, coinSign (c i)|) ≤
      ∑ j ∈ Icc 1 (E.card / k), ∑ P ∈ Pr j,
        coinProb (fun c : ι → Bool => η * j * k ≤ |∑ i ∈ P, coinSign (c i)|) := by
    refine (coinProb_le_sum (Icc 1 (E.card / k))
      (fun j c => ∃ P ∈ Pr j, η * j * k ≤ |∑ i ∈ P, coinSign (c i)|) ?_).trans
      (sum_le_sum fun j _ => coinProb_le_sum (Pr j) _ fun c h => h)
    rintro c ⟨S, hS⟩
    set d := (crossing ends S E).card with hd
    have hlt : d < d / k * k + k := Nat.lt_div_mul_add hk
    have hj1 : 1 ≤ d / k := by
      by_contra h0
      have h0' : d / k = 0 := Nat.lt_one_iff.1 (not_le.1 h0)
      have hdk : d < k := by rw [h0', zero_mul, zero_add] at hlt; exact hlt
      have hP := crossing_eq_empty_of_card_lt (ends := ends) Fs hdisj hFE hR hdk
      rw [hP, sum_empty, abs_zero] at hS
      exact absurd hS (not_lt.2 (mul_nonneg hη (Nat.cast_nonneg _)))
    have hdE : d ≤ E.card := card_le_card fun i hi => by
      rw [mem_crossing] at hi
      exact hi.1
    refine ⟨d / k, mem_Icc.2 ⟨hj1, Nat.div_le_div_right hdE⟩, crossing ends S R, ?_, ?_⟩
    · refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, Nat.div_mul_le_self d k, ?_⟩)
      rw [add_one_mul]
      exact hlt
    · have hjk : ((d / k : ℕ) : ℝ) * k ≤ d := by exact_mod_cast Nat.div_mul_le_self d k
      have : η * ((d / k : ℕ) : ℝ) * k ≤ η * d := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hjk hη
      linarith
  refine step1.trans ?_
  calc ∑ j ∈ Icc 1 (E.card / k), ∑ P ∈ Pr j,
        coinProb (fun c : ι → Bool => η * j * k ≤ |∑ i ∈ P, coinSign (c i)|)
      ≤ ∑ j ∈ Icc 1 (E.card / k), ∑ P ∈ Pr j, 2 * Real.exp (-(η ^ 2 * j * k / 4)) := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro P hP
        have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
        have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hP
        rw [mem_filter] at hS
        have hPcard : ((crossing ends S R).card : ℝ) ≤ 2 * j * k := by
          have h1 : (crossing ends S R).card ≤ (crossing ends S E).card :=
            card_le_card (crossing_mono ends hRE)
          have h3 : (j + 1) * k ≤ 2 * j * k := by nlinarith
          exact_mod_cast (h1.trans hS.2.2.le).trans h3
        have hm : (0 : ℝ) < 2 * j * k := mul_pos (mul_pos two_pos hjr) hkr
        refine (coinProb_sign_tail_le (crossing ends S R) hm hPcard
          (mul_nonneg (mul_nonneg hη hjr.le) hkr.le)).trans (le_of_eq ?_)
        congr 2
        field_simp
        ring
    _ = ∑ j ∈ Icc 1 (E.card / k), ((Pr j).card : ℝ) * (2 * Real.exp (-(η ^ 2 * j * k / 4))) := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Icc 1 (E.card / k),
          ((k * Fintype.card V ^ j : ℕ) : ℝ) * (2 * Real.exp (-(η ^ 2 * j * k / 4))) := by
        gcongr with j hj
        exact hPrcard j
    _ = _ := by
        apply sum_congr rfl
        intro j _
        push_cast
        ring

/-! ## Weights by thresholds -/

/-- The predecessor of `a` among `0` and the elements of `A` below `a`. -/
noncomputable def predIn (A : Finset ℝ) (a : ℝ) : ℝ :=
  (insert 0 (A.filter (· < a))).max' (insert_nonempty _ _)

private lemma predIn_lt {A : Finset ℝ} {a : ℝ} (ha : 0 < a) : predIn A a < a := by
  unfold predIn
  rw [max'_lt_iff]
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · exact ha
  · exact (mem_filter.1 hy).2

private lemma predIn_mem (A : Finset ℝ) (a : ℝ) : predIn A a = 0 ∨ predIn A a ∈ A := by
  unfold predIn
  rcases mem_insert.1 (max'_mem (insert 0 (A.filter (· < a))) (insert_nonempty _ _)) with h | h
  · exact Or.inl h
  · exact Or.inr (mem_filter.1 h).1

private lemma le_predIn_iff {A : Finset ℝ} {a b : ℝ} (hb : b ∈ A) (ha : 0 < a) :
    b ≤ predIn A a ↔ b < a := by
  constructor
  · intro h
    exact h.trans_lt (predIn_lt ha)
  · intro h
    exact le_max' _ _ (mem_insert_of_mem (mem_filter.2 ⟨hb, h⟩))

private lemma sum_gap_eq (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) :
    ∀ N v, (A.filter (· ≤ v)).card = N → (v = 0 ∨ v ∈ A) →
      ∑ a ∈ A.filter (· ≤ v), (a - predIn A a) = v := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hc hv
    rcases hv with rfl | hv
    · rw [filter_false_of_mem fun a ha => not_le.2 (hA a ha), sum_empty]
    · have hv0 := hA v hv
      have hsplit : A.filter (· ≤ v) = insert v (A.filter (· ≤ predIn A v)) := by
        ext b
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hb, hbv⟩
          rcases hbv.lt_or_eq with h | h
          · exact Or.inr ⟨hb, (le_predIn_iff hb hv0).2 h⟩
          · exact Or.inl h
        · rintro (rfl | ⟨hb, hbp⟩)
          · exact ⟨hv, le_rfl⟩
          · exact ⟨hb, ((le_predIn_iff hb hv0).1 hbp).le⟩
      have hnot : v ∉ A.filter (· ≤ predIn A v) := fun h =>
        (not_le.2 (predIn_lt hv0)) (mem_filter.1 h).2
      have hlt : (A.filter (· ≤ predIn A v)).card < N := by
        rw [← hc, hsplit, card_insert_of_notMem hnot]
        omega
      rw [hsplit, sum_insert hnot, ih _ hlt (predIn A v) rfl (predIn_mem A v)]
      ring

/-- **Weights by thresholds.** List the positive weights `A` as `a₁ < ⋯ < a_s` and put `a₀ = 0`
(`predIn A a_ℓ = a_{ℓ−1}`). If every weight on `D` is `0` or in `A`, then for all coefficients
`x`, `Σ_{i∈D} x_i w_i = Σ_ℓ (a_ℓ − a_{ℓ−1}) Σ_{i∈D, w_i ≥ a_ℓ} x_i`. -/
theorem sum_mul_eq_sum_gap (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (D : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ D, w i = 0 ∨ w i ∈ A) :
    ∑ i ∈ D, x i * w i = ∑ a ∈ A, (a - predIn A a) * ∑ i ∈ D.filter (fun i => a ≤ w i), x i := by
  symm
  calc ∑ a ∈ A, (a - predIn A a) * ∑ i ∈ D.filter (fun i => a ≤ w i), x i
      = ∑ a ∈ A, ∑ i ∈ D, if a ≤ w i then (a - predIn A a) * x i else 0 := by
        apply sum_congr rfl
        intro a _
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro i _
        split_ifs <;> simp
    _ = ∑ i ∈ D, ∑ a ∈ A, if a ≤ w i then (a - predIn A a) * x i else 0 := sum_comm
    _ = ∑ i ∈ D, x i * ∑ a ∈ A.filter (· ≤ w i), (a - predIn A a) := by
        apply sum_congr rfl
        intro i _
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro a _
        split_ifs <;> simp [mul_comm]
    _ = ∑ i ∈ D, x i * w i := by
        apply sum_congr rfl
        intro i hi
        rw [sum_gap_eq A hA _ (w i) rfl (hw i hi)]

/-! ## One weighted round -/

/-- The multiplier of slot `i` in a round that sets `B` aside: `1` on `B`; off `B`, `2` on heads
(the slot survives with doubled weight) and `0` on tails (the slot is deleted). -/
def roundMult (B : Finset ι) (c : ι → Bool) (i : ι) : ℝ :=
  if i ∈ B then 1 else if c i then 2 else 0

/-- The weight of the cut of `S` in the slot graph with weights `w`. -/
def slotCut (w : ι → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ crossing ends S univ, w i

omit [Fintype ι] [DecidableEq ι] in
private lemma slotGraph_mono_of_subset {F G : Finset ι} (h : F ⊆ G) :
    slotGraph ends F ≤ slotGraph ends G :=
  SimpleGraph.fromEdgeSet_mono fun _ ⟨i, hi, he⟩ => ⟨i, h hi, he⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma spans_mono_of_subset {F G : Finset ι} {e : Sym2 V} (h : F ⊆ G)
    (hF : Spans ends F e) : Spans ends G e :=
  fun u v huv => (hF u v huv).mono (slotGraph_mono_of_subset ends h)

omit [Fintype ι] in
private lemma roundMult_sub_one (B : Finset ι) (c : ι → Bool) (i : ι) :
    roundMult B c i - 1 = if i ∈ B then 0 else coinSign (c i) := by
  unfold roundMult coinSign
  split_ifs <;> norm_num

/-- If at every positive threshold the signs of the crossing residual slots sum to at most `η`
times the number of crossing slots, then the weighted cut error is at most `η` times the cut. -/
private lemma round_err_le (B : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {η : ℝ}
    (c : ι → Bool) (S : Finset V)
    (hgood : ∀ a ∈ (univ.image w).filter (0 < ·),
      |∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i)| ≤
        η * (crossing ends S (univ.filter fun i => a ≤ w i)).card) :
    |slotCut ends (fun i => roundMult B c i * w i) S - slotCut ends w S| ≤
      η * slotCut ends w S := by
  set A := (univ.image w).filter (0 < ·) with hA
  set D := crossing ends S univ with hD
  have hApos : ∀ a ∈ A, 0 < a := fun a ha => (mem_filter.1 ha).2
  have hwA : ∀ i ∈ D, w i = 0 ∨ w i ∈ A := by
    intro i _
    rcases (hw i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), h⟩)
  have hgap0 : ∀ a ∈ A, 0 ≤ a - predIn A a := fun a ha =>
    sub_nonneg.2 (predIn_lt (hApos a ha)).le
  have herr : slotCut ends (fun i => roundMult B c i * w i) S - slotCut ends w S =
      ∑ a ∈ A, (a - predIn A a) *
        ∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i) := by
    unfold slotCut
    rw [← sum_sub_distrib]
    have : ∀ i ∈ D, roundMult B c i * w i - w i = (roundMult B c i - 1) * w i := fun i _ => by
      ring
    rw [sum_congr rfl this, sum_mul_eq_sum_gap A hApos D w _ hwA]
    apply sum_congr rfl
    intro a _
    congr 1
    simp_rw [roundMult_sub_one]
    rw [sum_ite, sum_const_zero, zero_add]
    apply sum_congr _ fun _ _ => rfl
    ext i
    simp only [hD, mem_filter, mem_crossing, mem_univ, true_and]
    tauto
  have hcut : slotCut ends w S =
      ∑ a ∈ A, (a - predIn A a) * ((crossing ends S (univ.filter fun i => a ≤ w i)).card : ℝ) := by
    unfold slotCut
    have h1 := sum_mul_eq_sum_gap A hApos D w (fun _ => 1) hwA
    simp only [one_mul] at h1
    rw [h1]
    apply sum_congr rfl
    intro a _
    rw [sum_const, nsmul_one]
    congr 3
    ext i
    simp only [hD, mem_filter, mem_crossing, mem_univ, true_and]
    tauto
  rw [herr, hcut, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [abs_mul, abs_of_nonneg (hgap0 a ha)]
  calc (a - predIn A a) *
        |∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i)|
      ≤ (a - predIn A a) * (η * (crossing ends S (univ.filter fun i => a ≤ w i)).card) :=
        mul_le_mul_of_nonneg_left (hgood a ha) (hgap0 a ha)
    _ = η * ((a - predIn A a) * (crossing ends S (univ.filter fun i => a ≤ w i)).card) := by
        ring

/-- **One weighted round, shell form.** Weights `w ≥ 0`; `B` is set aside and every other slot is
deleted on tails and doubled on heads, with one coin table for all slots. Let `k > 0` pairwise
disjoint sets `F_j` of at most `n − 1` slots join the endpoints of every positive slot `i ∉ B`
through slots of weight at least `w i`. Then with probability at least
`1 − N Σ_{1 ≤ j ≤ N/k} 2 k nʲ exp(−η² j k / 4)`, `N = |ι|`, every cut weight changes by at most
`η` times itself. -/
theorem halfSample_allCuts_shell {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) (B : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hspan : ∀ i ∉ B, 0 < w i → ∀ j, Spans ends ((Fs j).filter fun f => w i ≤ w f) (ends i))
    {η : ℝ} (hη : 0 ≤ η) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V, η * slotCut ends w S <
        |slotCut ends (fun i => roundMult B c i * w i) S - slotCut ends w S|) ≤
      Fintype.card ι * ∑ j ∈ Icc 1 (Fintype.card ι / k),
        2 * k * (Fintype.card V : ℝ) ^ j * Real.exp (-(η ^ 2 * j * k / 4)) := by
  classical
  set A := (univ.image w).filter (0 < ·) with hA
  set T : ℝ := ∑ j ∈ Icc 1 (Fintype.card ι / k),
    2 * k * (Fintype.card V : ℝ) ^ j * Real.exp (-(η ^ 2 * j * k / 4)) with hT
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => by positivity
  have step : coinProb (fun c : ι → Bool => ∃ S : Finset V, η * slotCut ends w S <
        |slotCut ends (fun i => roundMult B c i * w i) S - slotCut ends w S|) ≤
      ∑ a ∈ A, coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S (univ.filter fun i => a ≤ w i)).card <
          |∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i)|) := by
    apply coinProb_le_sum
    rintro c ⟨S, hS⟩
    by_contra hcon
    push Not at hcon
    exact absurd (round_err_le ends B w hw c S fun a ha => hcon a ha S) (not_le.2 hS)
  refine step.trans ?_
  have hper : ∀ a ∈ A, coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S (univ.filter fun i => a ≤ w i)).card <
          |∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i)|) ≤
      T := by
    intro a ha
    have ha0 : 0 < a := (mem_filter.1 ha).2
    refine (coinProb_round_unit_le ends hk (fun j => (Fs j).filter fun f => a ≤ w f) ?_ ?_ ?_ ?_
      ?_ hη).trans ?_
    · intro j j' hjj
      exact (hdisj hjj).mono (filter_subset _ _) (filter_subset _ _)
    · intro j
      exact (card_filter_le _ _).trans (hcard j)
    · intro j f hf
      rw [mem_filter] at hf ⊢
      exact ⟨mem_univ _, hf.2⟩
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, hi.2.2⟩
    · intro e he j
      rw [mem_filter] at he
      refine spans_mono_of_subset ends (fun f hf => ?_) (hspan e he.2.1 (ha0.trans_le he.2.2) j)
      rw [mem_filter] at hf ⊢
      exact ⟨hf.1, he.2.2.trans hf.2⟩
    · apply sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.div_le_div_right (card_le_univ _)))
      intro j _ _
      positivity
  calc ∑ a ∈ A, coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S (univ.filter fun i => a ≤ w i)).card <
          |∑ i ∈ crossing ends S (univ.filter fun i => i ∉ B ∧ a ≤ w i), coinSign (c i)|)
      ≤ ∑ a ∈ A, T := sum_le_sum hper
    _ = A.card * T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card ι * T := by
        gcongr
        exact (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)

/-- **One weighted round** (the note's lemma "One forest describes the random part of a cut"):
with `k ≥ 4 η⁻² ln(4 n N² / ρ)`, `n = |V|`, `N = |ι|`, `0 < η`, `0 < ρ ≤ 1`, every cut weight is
preserved within a factor `1 ± η` with probability at least `1 − ρ`. -/
theorem halfSample_allCuts {k : ℕ} (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) (B : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hspan : ∀ i ∉ B, 0 < w i → ∀ j, Spans ends ((Fs j).filter fun f => w i ≤ w f) (ends i))
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hkρ : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V, η * slotCut ends w S <
        |slotCut ends (fun i => roundMult B c i * w i) S - slotCut ends w S|) ≤ ρ := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hN0 | hNpos
  · -- no slots: every cut weight is zero
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hN0
    rw [coinProb_eq_zero]
    · exact hρ.le
    · rintro c ⟨S, hS⟩
      simp [slotCut, crossing, univ_eq_empty] at hS
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 hNpos
  have hnpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨(ends i₀).out.1⟩
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hNpos
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hN2 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have harg : 4 ≤ 4 * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) ^ 2 / ρ := by
    rw [le_div_iff₀ hρ]
    nlinarith
  have hlog : 0 < Real.log (4 * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) ^ 2 / ρ) :=
    Real.log_pos (by linarith)
  have hkr : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkρ
  have hk : 0 < k := by exact_mod_cast hkr
  refine (halfSample_allCuts_shell ends hk Fs hdisj hcard B w hw hspan hη.le).trans ?_
  rcases lt_or_ge (Fintype.card ι) k with hNk | hkN
  · rw [Nat.div_eq_of_lt hNk, Icc_eq_empty (by omega), sum_empty, mul_zero]
    exact hρ.le
  have hkN' : (k : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hkN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set x : ℝ := n * Real.exp (-(η ^ 2 * k / 4)) with hx
  have hterm : ∀ j : ℕ, 2 * k * n ^ j * Real.exp (-(η ^ 2 * j * k / 4)) = 2 * k * x ^ j := by
    intro j
    rw [hx, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hexp : Real.exp (-(η ^ 2 * k / 4)) ≤ ρ / (4 * n * N ^ 2) := by
    have h1 : Real.log (4 * n * N ^ 2 / ρ) ≤ η ^ 2 * k / 4 := by
      have h2 := hkρ
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      linarith
    calc Real.exp (-(η ^ 2 * k / 4)) ≤ Real.exp (-Real.log (4 * n * N ^ 2 / ρ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = ρ / (4 * n * N ^ 2) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hx0 : 0 ≤ x := by positivity
  have hxN : x * (4 * N ^ 2) ≤ ρ := by
    calc x * (4 * N ^ 2) ≤ n * (ρ / (4 * n * N ^ 2)) * (4 * N ^ 2) := by
          rw [hx]
          gcongr
      _ = ρ := by field_simp
  have hx4 : x ≤ 1 / 4 := by nlinarith
  have hgeom : ∑ j ∈ Icc 1 (Fintype.card ι / k), x ^ j ≤ x / (1 - x) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := Fintype.card ι / k + 1) hx0
      (by linarith)
  have hfrac : x / (1 - x) ≤ 4 / 3 * x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hG0 : 0 ≤ ∑ j ∈ Icc 1 (Fintype.card ι / k), x ^ j := sum_nonneg fun j _ => pow_nonneg hx0 j
  simp_rw [hterm]
  rw [← mul_sum]
  calc N * (2 * k * ∑ j ∈ Icc 1 (Fintype.card ι / k), x ^ j) ≤ N * (2 * N * (4 / 3 * x)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul (by linarith) (hgeom.trans hfrac) hG0 (by linarith)
    _ = 2 / 3 * (x * (4 * N ^ 2)) := by ring
    _ ≤ ρ := by linarith

/-- **One round of the algorithm.** The active slots are listed in decreasing weight order `l`
(every positive slot appears; ties in any order) and the round sets aside the canonical packing
of `k` forests; with `k ≥ 4 η⁻² ln(4 n N² / ρ)`, every cut weight is preserved within a factor
`1 ± η` with probability at least `1 − ρ`. -/
theorem halfSample_allCuts_packing (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (l : List ι) (hnd : l.Nodup)
    (hsort : l.Pairwise fun i i' => w i' ≤ w i) (hl : ∀ i, 0 < w i → i ∈ l) {k : ℕ}
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hkρ : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V, η * slotCut ends w S <
        |slotCut ends (fun i => roundMult (packing ends l k) c i * w i) S - slotCut ends w S|) ≤
      ρ := by
  refine halfSample_allCuts ends (fun j : Fin k => forest ends l j) ?_
    (fun j => card_forest_le ends l j) (packing ends l k) w hw ?_ hη hρ hρ1 hkρ
  · intro j j' h
    exact disjoint_forest ends l (Fin.val_injective.ne h)
  · intro i hiP hi j
    obtain ⟨s, t, hst⟩ := List.append_of_mem (hl i hi)
    have htake : l.take (s.length + 1) = s ++ [i] := by
      rw [hst, List.take_length_add_append]
      simp
    have hiT : i ∈ l.take (s.length + 1) := by
      rw [htake]
      simp
    refine spans_mono_of_subset ends (fun f hf => ?_)
      (packing_threshold_reachable ends hnd (s.length + 1) hiT hiP j.isLt)
    rw [mem_inter, htake, List.mem_toFinset] at hf
    rw [mem_filter]
    refine ⟨hf.1, ?_⟩
    rcases List.mem_append.1 hf.2 with hfs | hfi
    · rw [hst] at hsort
      exact (List.pairwise_append.1 hsort).2.2 f hfs i List.mem_cons_self
    · rw [List.mem_singleton.1 hfi]

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
