import QuantumQueryProblems.GraphCollision.Upper.Extraction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Simultaneous estimates of the common-neighbour sums

`exists_weightedEstimates` also handles nonnegative real coefficients. Its program
does not depend on the row scales used to prove accuracy. The five-eighths algorithm
uses this flexibility to estimate truncated second moments. Taking unit scales and
common-neighbor counts recovers `exists_estimateSums_sharp`.

[CGKLPZ26, Section 4.2 Part 4: Lemma 4.6 and Algorithm 8]. For a source set `A` of size `a`, rows
`u ∈ A` and `f_u = ∑_{w ∈ A ∩ M} c_uw = coefSum G u (A ∩ M)`, one algorithm, chosen before the
input together with a map `z` from its outcomes to estimate vectors, uses

    estimateBudget n a R v δ ε = ⌈10⁵ (√a + √(a R v/δ²)) (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries on every execution, and, for `0 < v ≤ δ²`, on every input with at most `R` marked
vertices in `A` whose rows all split (`RowSplit G A x δ v u`, the conclusion (4.2) of Lemma 4.5),
returns estimates with `|z_u − f_u| ≤ 26 δ` for **every** `u ∈ A` simultaneously, except with
probability `ε` (`exists_estimateSums`). The exceptional sets of `RowSplit` are used only in the
proof; the algorithm does not know them.

Construction (for `ε < 1` and `A` nonempty; each of the three steps with error `ε/3`):
1. estimate `r = |A ∩ M|` by `r̂` (`exists_count`); if `r̂ = 0` or `r̂ > 2R`, return `z = 0`;
2. with `h = ⌈24 r̂ v/δ²⌉ + 1` and `2j + 1` batches, `j = ⌈ln(n/ε)/ln(3/2)⌉`, take `(2j + 1) h`
   independent uniform marked samples from `A` (`exists_sample`); if sampling fails, return `z = 0`;
3. for every row `u`, return the median over the batches of the batch averages
   `(r̂/h) ∑_{i ≤ h} c_{u w_i}`.

Proof. On a good count estimate (`r/2 ≤ r̂ ≤ 2r`, `|r̂ − r| ≤ √r/2`) and for one row `u`, split a
batch average along `E_u`. The part outside `E_u` has variance at most
`r̂² v/(h r) ≤ 2 r̂ v/h ≤ δ²/12`, so it is within `δ` of its mean except with probability `1/12`
(Chebyshev); its mean is within `|r̂ − r| √(r v)/r ≤ √v/2 ≤ δ/2` of `∑_{w ∈ (A \ E_u) ∩ M} c_uw`.
The part on `E_u` is nonnegative with mean at most `2δ`, so it is below `24δ` except with
probability `1/12` (Markov), and its true value is at most `δ`. So a batch average is within
`25.5 δ` of `f_u` with probability at least `5/6`, and the median of `2j + 1` independent batches
fails with probability at most `(2/3)^j/3 ≤ ε/(3n)`; a union bound over the rows gives the
simultaneous bound. If `r = 0`, a good estimate is `0` and `z = 0 = f`.

Cost: counting `3000 (√a + 1)(1 + ln(3/ε))`, and, for `0 < r̂ ≤ min(a, 2R)`, sampling
`80 ((2j + 1) h + 1 + ln(3/ε)) √(a/r̂)` with `h √(a/r̂) ≤ 24 √(2aR) v/δ² + 2 √a` and `v/δ² ≤ 1`.

**Change from the paper.** As in Lemma 4.1, the caller declares a bound `R` on `r = |A ∩ M|` and an
estimate above `2R` returns `z = 0`; the paper's cost `Õ(√a + √(a r v/δ²))` holds conditionally on
a good count estimate, while here the budget, in terms of `R`, holds on every execution. The
caller of Algorithm 8 has such a bound (`|A ∩ M| ≤ a p`, Lemma C.1).

**The sharp budget** (U6). The rendered (4.3) reads `Õ(√a + √(a|M ∩ A|)·v/δ²)`: the radical ends
before `v`. `estimateBudget` above has the weaker `√(a R v/δ²)` (valid, since `v ≤ δ²`, but too
weak for Lemma 4.8). `exists_estimateSums_sharp` is the same program with the budget
`sharpEstimateBudget n a R v δ ε = ⌈10⁵ (√a + √(a R)·v/δ²) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`: the
batch bound is kept in the form `h √(a/r̂) ≤ 34 √(a R)·v/δ² + 2 √a` (from `r̂ ≤ 2R`), and the rest
of the budget chain is unchanged. Lemma 4.7 uses the sharp form.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The estimation budget** for `n` vertices, a source of size `a`, a declared count bound `R`,
`v`, `δ` and error `ε`: `⌈10⁵ (√a + √(a R v/δ²)) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def estimateBudget (n a : ℕ) (R v δ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R * v / δ ^ 2)) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **The sharp estimation budget** [CGKLPZ26, (4.3) as used in Lemmas 4.7–4.8]:
`⌈10⁵ (√a + √(a R) v/δ²) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. Since `v ≤ δ²`,
`√(a R) v/δ² ≤ √(a R v/δ²)`, so it is at most `estimateBudget`; Lemma 4.8 needs the sharp form. -/
noncomputable def sharpEstimateBudget (n a : ℕ) (R v δ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R) * v / δ ^ 2) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **The batch size** `h = ⌈24 r̂ v/δ²⌉ + 1`. -/
private noncomputable def estBatch (rh : ℕ) (v δ : ℝ) : ℕ := ⌈24 * rh * v / δ ^ 2⌉₊ + 1

/-- **The median parameter** `j = ⌈ln(n/ε)/ln(3/2)⌉` (`2j + 1` batches). -/
private noncomputable def estBatches (n : ℕ) (ε : ℝ) : ℕ := ⌈Real.log (n / ε) / Real.log (3 / 2)⌉₊

/-- The product formula: a sum over `Fin h → V` of a product of coordinatewise factors. -/
private lemma sb_sum_prod {h : ℕ} (p : V → ℝ) (G : Fin h → V → ℝ) :
    ∑ w : Fin h → V, ∏ i, (p (w i) * G i (w i)) = ∏ i, ∑ y, p y * G i y := by
  rw [Finset.prod_univ_sum]
  simp

/-- The product weights sum to `1`. -/
private lemma sb_sum_weight {h : ℕ} (p : V → ℝ) (hp : ∑ y, p y = 1) :
    ∑ w : Fin h → V, ∏ i, p (w i) = 1 := by
  have := sb_sum_prod (h := h) p (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this, hp]
  simp

/-- The mean of one coordinate under the product law. -/
private lemma sb_sum_one {h : ℕ} (p : V → ℝ) (hp : ∑ y, p y = 1) (g : V → ℝ) (j : Fin h) :
    ∑ w : Fin h → V, (∏ i, p (w i)) * g (w j) = ∑ y, p y * g y := by
  have key := sb_sum_prod p (fun i y => if i = j then g y else 1)
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at key
  rw [key, Fintype.prod_eq_single j (fun i hi => by simp [hi, hp])]
  simp

/-- The mixed moment of two distinct coordinates under the product law factorizes. -/
private lemma sb_sum_two {h : ℕ} (p : V → ℝ) (hp : ∑ y, p y = 1) (g g' : V → ℝ) {j k : Fin h}
    (hjk : j ≠ k) :
    ∑ w : Fin h → V, (∏ i, p (w i)) * (g (w j) * g' (w k)) =
      (∑ y, p y * g y) * ∑ y, p y * g' y := by
  have key := sb_sum_prod p (fun i y => (if i = j then g y else 1) * (if i = k then g' y else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at key
  rw [key, Fintype.prod_eq_mul j k hjk (fun i hi => by simp [hi.1, hi.2, hp])]
  simp [hjk, hjk.symm]

/-- The mean of a sum over the coordinates under the product law. -/
private lemma sb_mean {h : ℕ} (p : V → ℝ) (hp : ∑ y, p y = 1) (g : V → ℝ) :
    ∑ w : Fin h → V, (∏ i, p (w i)) * ∑ i, g (w i) = h * ∑ y, p y * g y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sb_sum_one p hp g]
  simp [Finset.mul_sum]

/-- The second moment of a centered sum over the coordinates under the product law: the cross
terms vanish. -/
private lemma sb_second {h : ℕ} (p : V → ℝ) (hp : ∑ y, p y = 1) (g : V → ℝ)
    (hg : ∑ y, p y * g y = 0) :
    ∑ w : Fin h → V, (∏ i, p (w i)) * (∑ i, g (w i)) ^ 2 = h * ∑ y, p y * g y ^ 2 := by
  have hsq : ∀ w : Fin h → V, (∑ i, g (w i)) ^ 2 = ∑ i, ∑ j, g (w i) * g (w j) := by
    intro w
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin h, ∑ w : Fin h → V, ∑ j, (∏ k, p (w k)) * (g (w i) * g (w j)) =
      ∑ y, p y * g y ^ 2 := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact sb_sum_one p hp (fun y => g y ^ 2) i
    · intro j _ hj
      rw [sb_sum_two p hp g g (Ne.symm hj), hg, zero_mul]
    · simp
  simp only [hi]
  simp [Finset.mul_sum]

/-- Chebyshev's inequality as a finite weighted sum. -/
private lemma sb_cheb {ι : Type} [Fintype ι] (W D : ι → ℝ) (hW : ∀ i, 0 ≤ W i) {δ : ℝ}
    (hδ : 0 < δ) :
    ∑ i, W i * (if δ ≤ |D i| then 1 else 0) ≤ (∑ i, W i * D i ^ 2) / δ ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hW i)
  split_ifs with hi
  · rw [one_le_div (by positivity), ← sq_abs (D i)]
    exact pow_le_pow_left₀ hδ.le hi 2
  · positivity

/-- Markov's inequality as a finite weighted sum. -/
private lemma sb_markov {ι : Type} [Fintype ι] (W X : ι → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hX : ∀ i, 0 ≤ X i) {t : ℝ} (ht : 0 < t) :
    ∑ i, W i * (if t ≤ X i then 1 else 0) ≤ (∑ i, W i * X i) / t := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hW i)
  split_ifs with hi
  · rwa [one_le_div ht]
  · exact div_nonneg (hX i) ht.le

/-- The uniform weight on a nonempty finset sums to `1`. -/
private lemma sb_unif_sum (M : Finset V) (hM : M.card ≠ 0) :
    ∑ y, (if y ∈ M then 1 / (M.card : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The expectation under the uniform weight is the average. -/
private lemma sb_unif_exp (M : Finset V) (g : V → ℝ) :
    ∑ y, (if y ∈ M then 1 / (M.card : ℝ) else 0) * g y = (∑ y ∈ M, g y) / M.card := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The pointwise indicator bound: off the two bad events, the estimate is within `25.5 δ`. -/
private lemma sb_ind {X f D XE e fE δ : ℝ} (hX : X - f = D + e + (XE - fE)) (he : |e| ≤ δ / 2)
    (hfE0 : 0 ≤ fE) (hfE : fE ≤ δ) (hXE0 : 0 ≤ XE) :
    1 - (if δ ≤ |D| then 1 else 0) - (if 24 * δ ≤ XE then 1 else 0) ≤
      (if |X - f| < 51 / 2 * δ then (1 : ℝ) else 0) := by
  by_cases h1 : δ ≤ |D|
  · simp only [h1, ite_true]
    split_ifs <;> norm_num
  by_cases h2 : 24 * δ ≤ XE
  · simp only [h2, ite_true]
    split_ifs <;> norm_num
  have h3 : |X - f| < 51 / 2 * δ := by
    rw [hX]
    have := abs_lt.mp (not_le.mp h1)
    have := abs_le.mp he
    rw [abs_lt]
    constructor <;> linarith
  simp [h1, h2, h3]

/-- Rescaling a row is only part of the analysis of the estimator. The scale may depend
on the marks. A row of scale one recovers the usual split into small mass and small
second moment. -/
def WeightedRowSplit (G : V → V → ℝ) (A : Finset V) (x : V → Bool)
    (δ v : ℝ) (u : V) (r : ℝ) : Prop :=
  0 < r ∧ (∀ y, 0 ≤ G u y) ∧ ∃ E ⊆ A,
    (∑ w ∈ E ∩ marked x, G u w / r) ≤ δ ∧
    (∑ w ∈ (A \ E) ∩ marked x, (G u w / r) ^ 2) ≤ v

/-- **One batch, one row** [CGKLPZ26, proof of Lemma 4.6]: on a good count estimate
`r̂` of `r = |A ∩ M| > 0`, for a row that splits, the average `(r̂/h) ∑_{i < h} c_{u w_i}` of `h`
independent uniform marked samples of `A` is within `25.5 δ` of `f_u` with probability at least
`5/6`. Here the coefficients and their sum are normalized by the row scale. -/
private theorem sb_est_batch (G : V → V → ℝ) (A : Finset V) (x : V → Bool)
    {v δ : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) {u : V} {r' : ℝ}
    (hu : WeightedRowSplit G A x δ v u r')
    {rh : ℕ} (hgood : CountGood (markedIn A x).card rh) (hr : (markedIn A x).card ≠ 0) :
    5 / 6 ≤ ∑ w : Fin (estBatch rh v δ) → V,
      (∏ i, if w i ∈ markedIn A x then 1 / ((markedIn A x).card : ℝ) else 0) *
        (if |(rh : ℝ) / estBatch rh v δ * ∑ i, (G u (w i) / r') -
            (∑ w ∈ A ∩ marked x, G u w / r')| < 51 / 2 * δ then 1 else 0) := by
  obtain ⟨hr', hGn, E, hEA, hE1, hE2⟩ := hu
  obtain ⟨-, -, h2r, hdiff⟩ := hgood
  set M := markedIn A x with hMdef
  set h := estBatch rh v δ with hhdef
  set r : ℝ := (M.card : ℝ) with hrdef
  have hr0 : 0 < r := by
    rw [hrdef]
    exact_mod_cast Nat.pos_of_ne_zero hr
  set p : V → ℝ := fun y => if y ∈ M then 1 / r else 0 with hpdef
  set c : V → ℝ := fun y => (G u y / r') with hcdef
  set a : V → ℝ := fun y => if y ∉ E then c y else 0 with hadef
  set b : V → ℝ := fun y => if y ∈ E then c y else 0 with hbdef
  set fN := ∑ y ∈ M, a y with hfNdef
  set fE := ∑ y ∈ M, b y with hfEdef
  have hp0 : ∀ y, 0 ≤ p y := fun y => by
    simp only [hpdef]
    split_ifs <;> positivity
  have hp1 : ∑ y, p y = 1 := sb_unif_sum M hr
  have hpexp : ∀ g : V → ℝ, ∑ y, p y * g y = (∑ y ∈ M, g y) / r := sb_unif_exp M
  have hc0 : ∀ y, 0 ≤ c y := fun y => div_nonneg (hGn _) hr'.le
  have hMA : A ∩ marked x = M := by
    ext y
    simp [hMdef, markedIn, marked]
  have hf : ((∑ w ∈ A ∩ marked x, G u w / r') : ℝ) = fN + fE := by
    rw [hMA, hfNdef, hfEdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ E <;> simp [hadef, hbdef, hcdef, hy]
  have hfE : fE ≤ δ := by
    have e : fE = ∑ w ∈ E ∩ marked x, (G u w / r') := by
      rw [hfEdef, hbdef]
      simp only
      rw [Finset.sum_ite_mem]
      congr 1
      ext y
      have := @hEA y
      simp only [hMdef, markedIn, marked, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    rw [e]
    exact hE1
  have hb0 : ∀ y, 0 ≤ b y := fun y => by
    simp only [hbdef]
    split_ifs
    · exact hc0 y
    · exact le_rfl
  have hfE0 : 0 ≤ fE := Finset.sum_nonneg fun y _ => hb0 y
  have ha2 : ∑ y ∈ M, a y ^ 2 ≤ v := by
    have e : ∀ y, a y ^ 2 = if y ∉ E then c y ^ 2 else 0 := fun y => by
      by_cases hy : y ∈ E <;> simp [hadef, hy]
    simp_rw [e]
    rw [← Finset.sum_filter]
    calc ∑ y ∈ M.filter (· ∉ E), c y ^ 2
        = ∑ y ∈ (A \ E) ∩ marked x, (G u y / r') ^ 2 := by
          congr 1
          ext y
          simp only [hMdef, markedIn, marked, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_sdiff]
          tauto
      _ ≤ v := hE2
  have hfN2 : fN ^ 2 ≤ r * v := by
    have := Finset.sum_mul_sq_le_sq_mul_sq M (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    calc fN ^ 2 ≤ M.card * ∑ y ∈ M, a y ^ 2 := this
      _ ≤ r * v := mul_le_mul_of_nonneg_left ha2 hr0.le
  have hbias : |rh * (fN / r) - fN| ≤ δ / 2 := by
    have hA : ((rh : ℝ) - r) ^ 2 ≤ r / 4 := by
      rw [← sq_abs]
      calc |(rh : ℝ) - r| ^ 2 ≤ (Real.sqrt r / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = r / 4 := by rw [div_pow, Real.sq_sqrt hr0.le]; ring
    have ht : (rh : ℝ) * (fN / r) - fN = ((rh : ℝ) - r) * fN / r := by
      field_simp
    rw [ht]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul hA hfN2 (sq_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hvδ (sq_nonneg r)]
  have hh0 : (0 : ℝ) < h := by
    have : 0 < h := Nat.succ_pos _
    exact_mod_cast this
  have hhv : 24 * rh * v ≤ δ ^ 2 * h := by
    have h1 : 24 * rh * v / δ ^ 2 ≤ (h : ℝ) := by
      have := Nat.le_ceil (24 * (rh : ℝ) * v / δ ^ 2)
      have h2 : (⌈24 * (rh : ℝ) * v / δ ^ 2⌉₊ : ℝ) ≤ h := by
        rw [hhdef, estBatch]
        push_cast
        linarith
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h2r' : (rh : ℝ) ≤ 2 * r := by
    rw [hrdef]
    exact_mod_cast h2r
  have hrh0 : (0 : ℝ) ≤ rh := Nat.cast_nonneg _
  -- the centered non-exceptional part
  set m := fN / r with hmdef
  set Z : V → ℝ := fun y => a y - m with hZdef
  have hpa : ∑ y, p y * a y = m := hpexp a
  have hZ0 : ∑ y, p y * Z y = 0 := by
    simp only [hZdef, mul_sub, Finset.sum_sub_distrib, hpa, ← Finset.sum_mul, hp1, one_mul,
      sub_self]
  have hZ2 : ∑ y, p y * Z y ^ 2 ≤ v / r := by
    have e : ∀ y, p y * Z y ^ 2 = p y * a y ^ 2 - 2 * m * (p y * a y) + m ^ 2 * p y :=
      fun y => by simp only [hZdef]; ring
    have hpa2 : ∑ y, p y * a y ^ 2 = (∑ y ∈ M, a y ^ 2) / r := hpexp (fun y => a y ^ 2)
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpa,
      hp1, hpa2]
    have : (∑ y ∈ M, a y ^ 2) / r ≤ v / r := div_le_div_of_nonneg_right ha2 hr0.le
    linarith [sq_nonneg m]
  have hW0 : ∀ w : Fin h → V, 0 ≤ ∏ i, p (w i) := fun w =>
    Finset.prod_nonneg fun i _ => hp0 (w i)
  have hW1 : ∑ w : Fin h → V, ∏ i, p (w i) = 1 := sb_sum_weight p hp1
  -- Chebyshev on the non-exceptional part
  have hD2 : ∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, Z (w i)) ^ 2 ≤
      δ ^ 2 / 12 := by
    have e : ∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, Z (w i)) ^ 2 =
        ((rh : ℝ) / h) ^ 2 * (h * ∑ y, p y * Z y ^ 2) := by
      rw [← sb_second p hp1 Z hZ0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [e]
    calc ((rh : ℝ) / h) ^ 2 * (h * ∑ y, p y * Z y ^ 2) ≤ ((rh : ℝ) / h) ^ 2 * (h * (v / r)) := by
          gcongr
      _ = rh ^ 2 * v / (h * r) := by field_simp
      _ ≤ δ ^ 2 / 12 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2r') hrh0) hv.le,
            mul_le_mul_of_nonneg_left hhv hr0.le]
  have hbad1 : ∑ w : Fin h → V, (∏ i, p (w i)) *
      (if δ ≤ |(rh : ℝ) / h * ∑ i, Z (w i)| then 1 else 0) ≤ 1 / 12 := by
    refine (sb_cheb _ _ hW0 hδ).trans ?_
    calc (∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, Z (w i)) ^ 2) / δ ^ 2
        ≤ (δ ^ 2 / 12) / δ ^ 2 := by gcongr
      _ = 1 / 12 := by field_simp
  -- Markov on the exceptional part
  have hXE0 : ∀ w : Fin h → V, 0 ≤ (rh : ℝ) / h * ∑ i, b (w i) := fun w =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hb0 _)
  have hXE : ∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, b (w i)) ≤ 2 * δ := by
    have e : ∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, b (w i)) =
        (rh : ℝ) / h * ∑ w : Fin h → V, (∏ i, p (w i)) * ∑ i, b (w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [e, sb_mean p hp1 b, hpexp b, ← hfEdef]
    have e2 : (rh : ℝ) / h * (h * (fE / r)) = rh * fE / r := by field_simp
    rw [e2, div_le_iff₀ hr0]
    linarith [mul_le_mul h2r' hfE hfE0 (by positivity)]
  have hbad2 : ∑ w : Fin h → V, (∏ i, p (w i)) *
      (if 24 * δ ≤ (rh : ℝ) / h * ∑ i, b (w i) then 1 else 0) ≤ 1 / 12 := by
    refine (sb_markov _ _ hW0 hXE0 (by positivity)).trans ?_
    calc (∑ w : Fin h → V, (∏ i, p (w i)) * ((rh : ℝ) / h * ∑ i, b (w i))) / (24 * δ)
        ≤ (2 * δ) / (24 * δ) := by gcongr
      _ = 1 / 12 := by field_simp; norm_num
  -- the pointwise bound
  have hcy : ∀ y, c y = Z y + m + b y := fun y => by
    by_cases hy : y ∈ E <;> simp [hZdef, hadef, hbdef, hy]
  have key : ∀ w : Fin h → V,
      1 - (if δ ≤ |(rh : ℝ) / h * ∑ i, Z (w i)| then 1 else 0) -
        (if 24 * δ ≤ (rh : ℝ) / h * ∑ i, b (w i) then 1 else 0) ≤
      (if |(rh : ℝ) / h * ∑ i, c (w i) - (∑ w ∈ A ∩ marked x, G u w / r')| < 51 / 2 * δ then
        (1 : ℝ) else 0) := by
    intro w
    refine sb_ind ?_ hbias hfE0 hfE (hXE0 w)
    rw [hf]
    simp only [hcy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  change 5 / 6 ≤ ∑ w : Fin h → V, (∏ i, p (w i)) *
    (if |(rh : ℝ) / h * ∑ i, c (w i) - (∑ w ∈ A ∩ marked x, G u w / r')| < 51 / 2 * δ then 1 else 0)
  calc (5 : ℝ) / 6 ≤ ∑ w : Fin h → V, (∏ i, p (w i)) -
        ∑ w : Fin h → V, (∏ i, p (w i)) *
          (if δ ≤ |(rh : ℝ) / h * ∑ i, Z (w i)| then 1 else 0) -
        ∑ w : Fin h → V, (∏ i, p (w i)) *
          (if 24 * δ ≤ (rh : ℝ) / h * ∑ i, b (w i) then 1 else 0) := by
        rw [hW1]
        linarith
    _ = ∑ w : Fin h → V, ((∏ i, p (w i)) -
          (∏ i, p (w i)) * (if δ ≤ |(rh : ℝ) / h * ∑ i, Z (w i)| then 1 else 0) -
          (∏ i, p (w i)) * (if 24 * δ ≤ (rh : ℝ) / h * ∑ i, b (w i) then 1 else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun w _ => by
        have := mul_le_mul_of_nonneg_left (key w) (hW0 w)
        linarith

/-- The numeric endpoint of the median tail:
`(5/3)^(2j+1) / 5^(j+1) = (5/9)^j / 3 ≤ (2/3)^j / 3` (copied from the library's `med_pow_le`). -/
private lemma sm_pow_le (j : ℕ) : (5 / 3 : ℝ) ^ (2 * j + 1) / 5 ^ (j + 1) ≤ (2 / 3) ^ j / 3 := by
  have h1 : (5 / 3 : ℝ) ^ (2 * j + 1) = (25 / 9) ^ j * (5 / 3) := by
    rw [pow_succ, pow_mul]
    norm_num
  have hval : (5 / 3 : ℝ) ^ (2 * j + 1) / 5 ^ (j + 1) = (5 / 9) ^ j / 3 := by
    rw [h1, pow_succ, mul_div_mul_comm, ← div_pow]
    norm_num
    ring
  rw [hval]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    (by norm_num)

/-- **The median tail** (copied from the library's `med_tail`): if a draw from `p` falls outside
`J` with probability at most `1/6`, then `2j + 1` independent draws have at least `j + 1` values
outside `J` with probability at most `(2/3)^j / 3`. -/
private lemma sm_tail {O : Type} [Fintype O] (J : O → Prop) [DecidablePred J] (p : O → ℝ)
    (hp0 : ∀ o, 0 ≤ p o) (hp1 : ∑ o, p o = 1) (hpJ : 5 / 6 ≤ ∑ o, if J o then p o else 0)
    (j : ℕ) :
    ∑ y : Fin (2 * j + 1) → O,
      (if j + 1 ≤ (Finset.univ.filter fun i => ¬ J (y i)).card then ∏ i, p (y i) else 0)
      ≤ (2 / 3 : ℝ) ^ j / 3 := by
  set m : O → ℝ := fun o => if J o then 1 else 5 with hm
  have hm0 : ∀ o, 0 ≤ m o := fun o => by
    simp only [hm]
    split_ifs <;> norm_num
  have hfac : ∑ o, p o * m o ≤ 5 / 3 := by
    have hsplit : ∀ o, p o * m o = 5 * p o - 4 * (if J o then p o else 0) := fun o => by
      simp only [hm]
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
    linarith
  have hstep : ∀ y : Fin (2 * j + 1) → O,
      (if j + 1 ≤ (Finset.univ.filter fun i => ¬ J (y i)).card then ∏ i, p (y i) else 0)
        * 5 ^ (j + 1) ≤ ∏ i, (p (y i) * m (y i)) := by
    intro y
    have hprod : ∏ i, m (y i) = 5 ^ (Finset.univ.filter fun i => ¬ J (y i)).card := by
      simp only [hm]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hp : 0 ≤ ∏ i, p (y i) := Finset.prod_nonneg fun i _ => hp0 _
    rw [Finset.prod_mul_distrib, hprod]
    split_ifs with hy
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hy) hp
    · rw [zero_mul]
      positivity
  have h5 : (0 : ℝ) < 5 ^ (j + 1) := by positivity
  calc ∑ y : Fin (2 * j + 1) → O,
        (if j + 1 ≤ (Finset.univ.filter fun i => ¬ J (y i)).card then ∏ i, p (y i) else 0)
      = (∑ y : Fin (2 * j + 1) → O,
          (if j + 1 ≤ (Finset.univ.filter fun i => ¬ J (y i)).card then ∏ i, p (y i) else 0)
            * 5 ^ (j + 1)) / 5 ^ (j + 1) := by
        rw [← Finset.sum_mul, mul_div_cancel_right₀ _ h5.ne']
    _ ≤ (∑ y : Fin (2 * j + 1) → O, ∏ i, (p (y i) * m (y i))) / 5 ^ (j + 1) := by
        gcongr with y
        exact hstep y
    _ = (∏ _i : Fin (2 * j + 1), ∑ o, p o * m o) / 5 ^ (j + 1) := by
        rw [Fintype.prod_sum (fun (_ : Fin (2 * j + 1)) o => p o * m o)]
    _ ≤ (5 / 3) ^ (2 * j + 1) / 5 ^ (j + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        exact Finset.sum_nonneg fun o _ => mul_nonneg (hp0 o) (hm0 o)
    _ ≤ (2 / 3) ^ j / 3 := sm_pow_le j

/-- **The majority tail** [CGKLPZ26, proof of Lemma 4.6]: among `2j + 1`
independent draws from a law `p` under which an event has probability at least `5/6`, more than
`j` draws are in the event except with probability `(2/3)^j/3`. -/
private theorem sm_est_median_tail {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (S : Ω → Prop) [DecidablePred S]
    (hS : 5 / 6 ≤ ∑ ω, if S ω then p ω else 0) (j : ℕ) :
    1 - (2 / 3 : ℝ) ^ j / 3 ≤ ∑ ω : Fin (2 * j + 1) → Ω,
      (∏ k, p (ω k)) * (if j < (univ.filter fun k => S (ω k)).card then 1 else 0) := by
  set w : (Fin (2 * j + 1) → Ω) → ℝ := fun y => ∏ i, p (y i) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => Finset.prod_nonneg fun i _ => hp0 _
  have hw1 : ∑ y, w y = 1 := by
    rw [hw, ← Fintype.prod_sum (fun (_ : Fin (2 * j + 1)) o => p o), hp1,
      Finset.prod_const_one]
  have hpoint : ∀ y, w y - (if j + 1 ≤ (univ.filter fun i => ¬ S (y i)).card
      then w y else 0) ≤ w y * (if j < (univ.filter fun k => S (y k)).card then 1 else 0) := by
    intro y
    have hsplit := Finset.card_filter_add_card_filter_not (s := univ)
      (fun i : Fin (2 * j + 1) => S (y i))
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have := hw0 y
    split_ifs with h1 h2 h2
    · linarith
    · linarith
    · linarith
    · omega
  have htail := sm_tail S p hp0 hp1 hS j
  calc 1 - (2 / 3 : ℝ) ^ j / 3
      ≤ ∑ y, w y - ∑ y, (if j + 1 ≤ (univ.filter fun i => ¬ S (y i)).card
          then w y else 0) := by
        rw [hw1]
        linarith
    _ = ∑ y, (w y - (if j + 1 ≤ (univ.filter fun i => ¬ S (y i)).card
          then w y else 0)) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun y _ => hpoint y

/-- **The majority tail** [CGKLPZ26, proof of Lemma 4.6]: among `2j + 1`
independent draws from a law `p` under which an event has probability at least `5/6`, more than
`j` draws are in the event except with probability `(2/3)^j/3`. -/
private theorem est_median_tail {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (S : Ω → Prop) [DecidablePred S]
    (hS : 5 / 6 ≤ ∑ ω, if S ω then p ω else 0) (j : ℕ) :
    1 - (2 / 3 : ℝ) ^ j / 3 ≤ ∑ ω : Fin (2 * j + 1) → Ω,
      (∏ k, p (ω k)) * (if j < (univ.filter fun k => S (ω k)).card then 1 else 0) := by
  exact sm_est_median_tail p hp0 hp1 S hS j

/-- `0 ≤ ln 3 < 2`. -/
private lemma sg_log_three : 0 ≤ Real.log 3 ∧ Real.log 3 < 2 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  linarith

/-- `ln(1/(ε/3)) = ln 3 + ln(1/ε)`. -/
private lemma sg_log_div_three {ε : ℝ} (hε0 : 0 < ε) :
    Real.log (1 / (ε / 3)) = Real.log 3 + Real.log (1 / ε) := by
  rw [← Real.log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp

/-- `1 + ln(1/(ε/3)) ≤ 3 (1 + ln(1/ε))` for `0 < ε < 1`. -/
private lemma sg_log_err_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 + Real.log (1 / (ε / 3)) ≤ 3 * (1 + Real.log (1 / ε)) := by
  rw [sg_log_div_three hε0]
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have h3 := sg_log_three
  linarith

/-- `1/3 ≤ ln(3/2)`. -/
private lemma sg_log_three_halves : 1 / 3 ≤ Real.log (3 / 2) := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at this ⊢
  linarith

/-- **The counting budget** on `a ≥ 1` labels with error `ε/3` is at most
`18000 √a (1 + ln(1/ε))`. -/
private lemma sg_count_le {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (labelCountBudget a (ε / 3) : ℝ) ≤ 18000 * Real.sqrt a * (1 + Real.log (1 / ε)) := by
  have h := labelCountBudget_le a (by linarith : 0 < ε / 3) (by linarith)
  have hl := sg_log_err_le hε0 hε1
  have hsa : 1 ≤ Real.sqrt a := by
    rw [Real.one_le_sqrt]
    exact_mod_cast ha
  have hl0 : 0 ≤ 1 + Real.log (1 / (ε / 3)) := by
    rw [sg_log_div_three hε0]
    have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    linarith [sg_log_three.1]
  calc (labelCountBudget a (ε / 3) : ℝ)
      ≤ 3000 * (Real.sqrt a + 1) * (1 + Real.log (1 / (ε / 3))) := h
    _ ≤ 3000 * (2 * Real.sqrt a) * (3 * (1 + Real.log (1 / ε))) := by
        have := mul_le_mul (by linarith : Real.sqrt a + 1 ≤ 2 * Real.sqrt a) hl hl0
          (by positivity)
        linarith
    _ = 18000 * Real.sqrt a * (1 + Real.log (1 / ε)) := by ring

/-- **The number of batches**: `2j + 1 ≤ 6 (1 + ln(n + 1)) (1 + ln(1/ε))`. -/
private lemma sg_batches_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * (estBatches n ε : ℝ) + 1 ≤ 6 * (1 + Real.log (n + 1)) * (1 + Real.log (1 / ε)) := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hln : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  have h32 := sg_log_three_halves
  have hy0 : 0 ≤ Real.log (n / ε) / Real.log (3 / 2) :=
    div_nonneg (by rw [hlogn]; linarith) (by linarith)
  have hj : (estBatches n ε : ℝ) ≤ Real.log (n / ε) / Real.log (3 / 2) + 1 :=
    (Nat.ceil_lt_add_one hy0).le
  have hy : Real.log (n / ε) / Real.log (3 / 2) ≤ 3 * Real.log (n / ε) := by
    rw [div_le_iff₀ (by linarith), hlogn]
    nlinarith
  rw [hlogn] at hy hj
  nlinarith [mul_nonneg hL (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1))]

/-- **One batch, rescaled**: `h √(a/r̂) ≤ 34 √(a R v/δ²) + 2 √a` for `1 ≤ r̂ ≤ 2R` and
`0 < v ≤ δ²`. -/
private lemma sg_batch_le {a rh : ℕ} (hr1 : 1 ≤ rh) {R v δ : ℝ} (hrR : (rh : ℝ) ≤ 2 * R)
    (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) :
    (estBatch rh v δ : ℝ) * Real.sqrt (a / rh) ≤
      34 * Real.sqrt (a * R * v / δ ^ 2) + 2 * Real.sqrt a := by
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hR : 0 < R := by linarith
  have hh : (estBatch rh v δ : ℝ) ≤ 24 * rh * (v / δ ^ 2) + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 * rh * v / δ ^ 2 by positivity)
    have e : 24 * (rh : ℝ) * v / δ ^ 2 = 24 * rh * (v / δ ^ 2) := by ring
    simp only [estBatch, Nat.cast_add, Nat.cast_one]
    linarith
  have e1 : (a : ℝ) * R * v / δ ^ 2 = a * R * (v / δ ^ 2) := by ring
  rw [e1]
  have hw0 : 0 < v / δ ^ 2 := div_pos hv hδ2
  have hw1 : v / δ ^ 2 ≤ 1 := (div_le_one hδ2).mpr hvδ
  set w := v / δ ^ 2 with hw_def
  set q := Real.sqrt (a / rh) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = a / rh := Real.sq_sqrt (div_nonneg ha0 (by linarith))
  have hqa : q ≤ Real.sqrt a := Real.sqrt_le_sqrt (div_le_self ha0 hr')
  set Y := Real.sqrt (a * R * w) with hY_def
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = a * R * w := Real.sq_sqrt (by positivity)
  have hkey : 24 * rh * w * q ≤ 34 * Y := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have hsq : (24 * rh * w * q) ^ 2 = 576 * rh * w ^ 2 * a := by
      calc (24 * rh * w * q) ^ 2 = 576 * rh ^ 2 * w ^ 2 * q ^ 2 := by ring
        _ = 576 * rh * w ^ 2 * a := by
          rw [hq2]
          field_simp
    have hrw : (rh : ℝ) * w ≤ 2 * R := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hrw (mul_nonneg hw0.le ha0)
    rw [hsq, mul_pow, hY2]
    nlinarith
  calc (estBatch rh v δ : ℝ) * q ≤ (24 * rh * w + 2) * q := mul_le_mul_of_nonneg_right hh hq0
    _ = 24 * rh * w * q + 2 * q := by ring
    _ ≤ 34 * Y + 2 * Real.sqrt a := by linarith

/-- **The sampling budget** of Algorithm 8 for `1 ≤ r̂ ≤ a`, `1 ≤ n` and `r̂ ≤ 2R`. -/
private lemma sg_sample_le {n a rh : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ rh) (hra : rh ≤ a)
    {R v δ ε : ℝ} (hrR : (rh : ℝ) ≤ 2 * R) (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) : ℝ) ≤
      (16320 * Real.sqrt (a * R * v / δ ^ 2) + 1200 * Real.sqrt a) *
        (1 + Real.log (n + 1)) * (1 + Real.log (1 / ε)) := by
  have h1 := sampleBudget_le ((2 * estBatches n ε + 1) * estBatch rh v δ) hr1 hra
    (by linarith : 0 < ε / 3) (by linarith)
  have hl := sg_log_err_le hε0 hε1
  have hJ := sg_batches_le hn hε0 hε1
  have hH := sg_batch_le (a := a) hr1 hrR hδ hv hvδ
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hqa : Real.sqrt (a / rh) ≤ Real.sqrt a := Real.sqrt_le_sqrt (div_le_self ha0 hr')
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hLn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  push_cast at h1
  set q := Real.sqrt (a / rh) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set Y := Real.sqrt (a * R * v / δ ^ 2) with hY_def
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  set Z := Real.sqrt a with hZ_def
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set Ln := 1 + Real.log (n + 1) with hLn_def
  set Le := 1 + Real.log (1 / ε) with hLe_def
  set J := 2 * (estBatches n ε : ℝ) + 1 with hJ_def
  set H := (estBatch rh v δ : ℝ) with hH_def
  have hA : J * (H * q) ≤ (6 * Ln * Le) * (34 * Y + 2 * Z) :=
    mul_le_mul hJ hH (mul_nonneg (Nat.cast_nonneg _) hq0) (by positivity)
  have hB : (1 + Real.log (1 / (ε / 3))) * q ≤ (3 * Le) * Z := mul_le_mul hl hqa hq0 (by positivity)
  calc (sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) : ℝ)
      ≤ 80 * (J * H + 1 + Real.log (1 / (ε / 3))) * q := h1
    _ = 80 * (J * (H * q) + (1 + Real.log (1 / (ε / 3))) * q) := by ring
    _ ≤ 80 * ((6 * Ln * Le) * (34 * Y + 2 * Z) + (3 * Le) * Z) := by linarith
    _ ≤ (16320 * Y + 1200 * Z) * Ln * Le := by
        nlinarith [mul_nonneg (mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Le)) hLn]

/-- **The budget of Algorithm 8** [CGKLPZ26, (4.3)]: counting with error `ε/3`,
and for `0 < r̂ ≤ min(a, 2R)` sampling `(2j + 1) h` samples with error `ε/3`, fit in
`estimateBudget`; so does counting alone. -/
private theorem sg_est_budget_le {n a rh : ℕ} {R v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hvδ : v ≤ δ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 1 ≤ a) (han : a ≤ n) :
    labelCountBudget a (ε / 3) ≤ estimateBudget n a R v δ ε ∧
      (0 < rh → rh ≤ a → (rh : ℝ) ≤ 2 * R →
        labelCountBudget a (ε / 3) +
            sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) ≤
          estimateBudget n a R v δ ε) := by
  have hn : 1 ≤ n := ha.trans han
  have hC := sg_count_le ha hε0 hε1
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hLn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hE : 10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R * v / δ ^ 2)) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε)) ≤ (estimateBudget n a R v δ ε : ℝ) := Nat.le_ceil _
  set Y := Real.sqrt (a * R * v / δ ^ 2) with hY_def
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  set Z := Real.sqrt a with hZ_def
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set Ln := 1 + Real.log (n + 1) with hLn_def
  set Le := 1 + Real.log (1 / ε) with hLe_def
  have hP : 1 ≤ Ln * Le := by nlinarith
  have hCle : (labelCountBudget a (ε / 3) : ℝ) ≤ 18000 * Z * (Ln * Le) := by
    nlinarith [mul_nonneg (mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Le)) hLn]
  refine ⟨?_, fun hr0 hra hrR => ?_⟩
  · have h : (labelCountBudget a (ε / 3) : ℝ) ≤ estimateBudget n a R v δ ε := by
      nlinarith [mul_nonneg hY0 (by positivity : (0 : ℝ) ≤ Ln * Le)]
    exact_mod_cast h
  · have hS := sg_sample_le hn hr0 hra hrR hδ hv hvδ hε0 hε1
    have h : (labelCountBudget a (ε / 3) : ℝ) +
        sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) ≤
          estimateBudget n a R v δ ε := by
      nlinarith [mul_nonneg hY0 (by positivity : (0 : ℝ) ≤ Ln * Le),
        mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Ln * Le)]
    exact_mod_cast h

/-- **The budget of Algorithm 8** [CGKLPZ26, (4.3)]: counting with error `ε/3`, and
for `0 < r̂ ≤ min(a, 2R)` sampling `(2j + 1) h` samples with error `ε/3`, fit in `estimateBudget`;
so does counting alone. -/
private theorem est_budget_le {n a rh : ℕ} {R v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 1 ≤ a) (han : a ≤ n) :
    labelCountBudget a (ε / 3) ≤ estimateBudget n a R v δ ε ∧
      (0 < rh → rh ≤ a → (rh : ℝ) ≤ 2 * R →
        labelCountBudget a (ε / 3) +
            sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) ≤
          estimateBudget n a R v δ ε) := by
  exact sg_est_budget_le hδ hv hvδ hε0 hε1 ha han

/-! ## The sharp budget [CGKLPZ26, (4.3) as used in Lemmas 4.7–4.8] -/

/-- **One batch, rescaled, sharp**: `h √(a/r̂) ≤ 34 √(a R) (v/δ²) + 2 √a` for `1 ≤ r̂ ≤ 2R`
and `0 < v`. -/
private lemma sh_batch_le {a rh : ℕ} (hr1 : 1 ≤ rh) {R v δ : ℝ} (hrR : (rh : ℝ) ≤ 2 * R)
    (hδ : 0 < δ) (hv : 0 < v) :
    (estBatch rh v δ : ℝ) * Real.sqrt (a / rh) ≤
      34 * (Real.sqrt (a * R) * (v / δ ^ 2)) + 2 * Real.sqrt a := by
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hR : 0 < R := by linarith
  have hh : (estBatch rh v δ : ℝ) ≤ 24 * rh * (v / δ ^ 2) + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 * rh * v / δ ^ 2 by positivity)
    have e : 24 * (rh : ℝ) * v / δ ^ 2 = 24 * rh * (v / δ ^ 2) := by ring
    simp only [estBatch, Nat.cast_add, Nat.cast_one]
    linarith
  have hw0 : 0 < v / δ ^ 2 := div_pos hv hδ2
  set w := v / δ ^ 2 with hw_def
  set q := Real.sqrt (a / rh) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = a / rh := Real.sq_sqrt (div_nonneg ha0 (by linarith))
  have hqa : q ≤ Real.sqrt a := Real.sqrt_le_sqrt (div_le_self ha0 hr')
  set Y := Real.sqrt (a * R) with hY_def
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = a * R := Real.sq_sqrt (by positivity)
  have hkey : 24 * rh * w * q ≤ 34 * (Y * w) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have hsq : (24 * rh * w * q) ^ 2 = 576 * rh * w ^ 2 * a := by
      calc (24 * rh * w * q) ^ 2 = 576 * rh ^ 2 * w ^ 2 * q ^ 2 := by ring
        _ = 576 * rh * w ^ 2 * a := by
          rw [hq2]
          field_simp
    have hm := mul_le_mul_of_nonneg_right hrR (mul_nonneg (sq_nonneg w) ha0)
    rw [hsq, mul_pow, mul_pow, hY2]
    nlinarith
  calc (estBatch rh v δ : ℝ) * q ≤ (24 * rh * w + 2) * q := mul_le_mul_of_nonneg_right hh hq0
    _ = 24 * rh * w * q + 2 * q := by ring
    _ ≤ 34 * (Y * w) + 2 * Real.sqrt a := by linarith

/-- **The sampling budget** of Algorithm 8, sharp, for `1 ≤ r̂ ≤ a`, `1 ≤ n` and `r̂ ≤ 2R`. -/
private lemma sh_sample_le {n a rh : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ rh) (hra : rh ≤ a)
    {R v δ ε : ℝ} (hrR : (rh : ℝ) ≤ 2 * R) (hδ : 0 < δ) (hv : 0 < v)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) : ℝ) ≤
      (16320 * (Real.sqrt (a * R) * v / δ ^ 2) + 1200 * Real.sqrt a) *
        (1 + Real.log (n + 1)) * (1 + Real.log (1 / ε)) := by
  have h1 := sampleBudget_le ((2 * estBatches n ε + 1) * estBatch rh v δ) hr1 hra
    (by linarith : 0 < ε / 3) (by linarith)
  have hl := sg_log_err_le hε0 hε1
  have hJ := sg_batches_le hn hε0 hε1
  have hH := sh_batch_le (a := a) hr1 hrR hδ hv
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hqa : Real.sqrt (a / rh) ≤ Real.sqrt a := Real.sqrt_le_sqrt (div_le_self ha0 hr')
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hLn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hYe : Real.sqrt (a * R) * (v / δ ^ 2) = Real.sqrt (a * R) * v / δ ^ 2 := by ring
  rw [hYe] at hH
  push_cast at h1
  set q := Real.sqrt (a / rh) with hq_def
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set Y := Real.sqrt (a * R) * v / δ ^ 2 with hY_def
  have hY0 : 0 ≤ Y := by positivity
  set Z := Real.sqrt a with hZ_def
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set Ln := 1 + Real.log (n + 1) with hLn_def
  set Le := 1 + Real.log (1 / ε) with hLe_def
  set J := 2 * (estBatches n ε : ℝ) + 1 with hJ_def
  set H := (estBatch rh v δ : ℝ) with hH_def
  have hA : J * (H * q) ≤ (6 * Ln * Le) * (34 * Y + 2 * Z) :=
    mul_le_mul hJ hH (mul_nonneg (Nat.cast_nonneg _) hq0) (by positivity)
  have hB : (1 + Real.log (1 / (ε / 3))) * q ≤ (3 * Le) * Z := mul_le_mul hl hqa hq0 (by positivity)
  calc (sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) : ℝ)
      ≤ 80 * (J * H + 1 + Real.log (1 / (ε / 3))) * q := h1
    _ = 80 * (J * (H * q) + (1 + Real.log (1 / (ε / 3))) * q) := by ring
    _ ≤ 80 * ((6 * Ln * Le) * (34 * Y + 2 * Z) + (3 * Le) * Z) := by linarith
    _ ≤ (16320 * Y + 1200 * Z) * Ln * Le := by
        nlinarith [mul_nonneg (mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Le)) hLn]

/-- **The sharp budget of Algorithm 8**: counting with error `ε/3`, and for `0 < r̂ ≤ min(a, 2R)`
sampling `(2j + 1) h` samples with error `ε/3`, fit in `sharpEstimateBudget`; so does counting
alone. -/
private theorem sh_est_budget_le {n a rh : ℕ} {R v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 1 ≤ a) (han : a ≤ n) :
    labelCountBudget a (ε / 3) ≤ sharpEstimateBudget n a R v δ ε ∧
      (0 < rh → rh ≤ a → (rh : ℝ) ≤ 2 * R →
        labelCountBudget a (ε / 3) +
            sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) ≤
          sharpEstimateBudget n a R v δ ε) := by
  have hn : 1 ≤ n := ha.trans han
  have hC := sg_count_le ha hε0 hε1
  have hLe : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hLn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hE : 10 ^ 5 * (Real.sqrt a + Real.sqrt (a * R) * v / δ ^ 2) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε)) ≤ (sharpEstimateBudget n a R v δ ε : ℝ) := Nat.le_ceil _
  set Y := Real.sqrt (a * R) * v / δ ^ 2 with hY_def
  have hY0 : 0 ≤ Y := by positivity
  set Z := Real.sqrt a with hZ_def
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set Ln := 1 + Real.log (n + 1) with hLn_def
  set Le := 1 + Real.log (1 / ε) with hLe_def
  have hP : 1 ≤ Ln * Le := by nlinarith
  have hCle : (labelCountBudget a (ε / 3) : ℝ) ≤ 18000 * Z * (Ln * Le) := by
    nlinarith [mul_nonneg (mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Le)) hLn]
  refine ⟨?_, fun hr0 hra hrR => ?_⟩
  · have h : (labelCountBudget a (ε / 3) : ℝ) ≤ sharpEstimateBudget n a R v δ ε := by
      nlinarith [mul_nonneg hY0 (by positivity : (0 : ℝ) ≤ Ln * Le)]
    exact_mod_cast h
  · have hS := sh_sample_le hn hr0 hra hrR hδ hv hε0 hε1
    have h : (labelCountBudget a (ε / 3) : ℝ) +
        sampleBudget a rh ((2 * estBatches n ε + 1) * estBatch rh v δ) (ε / 3) ≤
          sharpEstimateBudget n a R v δ ε := by
      nlinarith [mul_nonneg hY0 (by positivity : (0 : ℝ) ≤ Ln * Le),
        mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ Ln * Le)]
    exact_mod_cast h

/-! ## Generic facts about realized laws -/

/-- Padding a realization to a larger budget (a copy of the library's private padding lemma). -/
private lemma sa_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A constant law needs no queries. -/
private lemma sa_realizes_const {O : Type} [DecidableEq O] (c : O) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- A realized law has total mass one. -/
private lemma sa_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-- A sum of the complementary part. -/
private lemma sa_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The marked labels of `S` are `S ∩ M`. -/
private lemma sa_markedIn_eq (S : Finset V) (x : V → Bool) : markedIn S x = S ∩ marked x := by
  ext v
  simp [markedIn, marked]

/-! ## The subroutines -/

open Classical in
/-- The counting law of `exists_count` on a known set `T`, with error `η`. -/
private noncomputable def sa_cnt (T : Finset V) {η : ℝ} (hη : 0 < η) :
    (V → Bool) → Fin (T.card + 1) → ℝ :=
  Classical.choose (exists_count T hη)

open Classical in
/-- The properties of the counting law `sa_cnt`. -/
private lemma sa_cnt_spec (T : Finset V) {η : ℝ} (hη : 0 < η) :
    Realizes (id : (V → Bool) → V → Bool) (labelCountBudget T.card η) (sa_cnt T hη) ∧
      (∀ x, (markedIn T x).card = 0 → sa_cnt T hη x 0 = 1) ∧
      ∀ x, 1 - η ≤ ∑ rh : Fin (T.card + 1),
        if CountGood (markedIn T x).card rh then sa_cnt T hη x rh else 0 :=
  Classical.choose_spec (exists_count T hη)

/-- The sampling law of `exists_sample` on a known set `S`, with error `η`. -/
private noncomputable def sa_smp (S : Finset V) (rh s : ℕ) {η : ℝ} (hη : 0 < η) :
    (V → Bool) → Option (Fin s → V) → ℝ :=
  Classical.choose (exists_sample S rh s hη)

/-- The properties of the sampling law `sa_smp`. -/
private lemma sa_smp_spec (S : Finset V) (rh s : ℕ) {η : ℝ} (hη : 0 < η) :
    Realizes (id : (V → Bool) → V → Bool) (sampleBudget S.card rh s η) (sa_smp S rh s hη) ∧
      (∀ x y, sa_smp S rh s hη x (some y) = (1 - sa_smp S rh s hη x none) *
        ∏ j, if y j ∈ markedIn S x then 1 / ((markedIn S x).card : ℝ) else 0) ∧
      ∀ x, 0 < rh → rh ≤ 2 * (markedIn S x).card → sa_smp S rh s hη x none ≤ η :=
  Classical.choose_spec (exists_sample S rh s hη)

/-! ## The outcome type, the estimates and the program -/

/-- The outcome type of Algorithm 8: nothing (`z = 0`), or a count estimate `r̂` together with
its `(2j + 1) h` samples. -/
private abbrev sa_Out (A : Finset V) (v δ ε : ℝ) : Type :=
  Option (Σ rh : Fin (A.card + 1),
    Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V)

/-- The batch average `(r̂/h) ∑_{i < h} c_{u w_i}`. -/
private noncomputable def sa_avg (G : V → V → ℝ) (u : V) (rh h : ℕ)
    (w : Fin h → V) : ℝ :=
  (rh : ℝ) / h * ∑ i, (G u (w i))

/-- The batch `k` of a list of `m h` samples. -/
private def sa_batch {m h : ℕ} (y : Fin (m * h) → V) (k : Fin m) : Fin h → V :=
  fun i => y (finProdFinEquiv (k, i))

/-- The estimate map: `0`, or for every row the median of the batch averages. -/
private noncomputable def sa_z (G : V → V → ℝ) (A : Finset V)
    (v δ ε : ℝ) : sa_Out A v δ ε → V → ℝ
  | none => fun _ => 0
  | some ⟨rh, y⟩ => fun u => median (j := estBatches (Fintype.card V) ε) fun k =>
      sa_avg G u rh (estBatch rh v δ) (sa_batch y k)

/-- The branch after the count estimate `r̂`: return nothing if `r̂ = 0` or `r̂ > 2R`, else
sample. -/
private noncomputable def sa_branch (A : Finset V) (R v δ ε : ℝ) (hη : 0 < ε / 3)
    (rh : Fin (A.card + 1)) : Prog V Bool (sa_Out A v δ ε) :=
  if (rh : ℕ) = 0 ∨ 2 * R < ((rh : ℕ) : ℝ) then .ret none
  else .call (Option (Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V))
    (sampleBudget A.card rh ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) (ε / 3))
    (sa_smp A rh _ hη) (sa_smp_spec A rh _ hη).1 fun o => .ret (o.map fun y => ⟨rh, y⟩)

/-- **Algorithm 8**: count, then sample (unless the estimate is `0` or above `2R`). -/
private noncomputable def sa_prog (A : Finset V) (R v δ ε : ℝ) (hη : 0 < ε / 3) :
    Prog V Bool (sa_Out A v δ ε) :=
  .call (Fin (A.card + 1)) (labelCountBudget A.card (ε / 3)) (sa_cnt A hη) (sa_cnt_spec A hη).1
    (sa_branch A R v δ ε hη)

/-! ## Budget -/

/-- **The budget of Algorithm 8** fits in `estimateBudget`. -/
private lemma sa_prog_budget (A : Finset V) (R : ℝ) {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < ε / 3) (hA : A.Nonempty) :
    (sa_prog A R v δ ε hη).budget ≤ estimateBudget (Fintype.card V) A.card R v δ ε := by
  have ha : 1 ≤ A.card := Finset.card_pos.mpr hA
  have han : A.card ≤ Fintype.card V := Finset.card_le_univ A
  rw [sa_prog, Prog.budget_call]
  obtain ⟨rh, -, hrh⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin (A.card + 1)))
    univ_nonempty fun rh => (sa_branch A R v δ ε hη rh).budget
  rw [hrh]
  have hb := est_budget_le (rh := rh) (R := R) hδ hv hvδ hε0 hε1 ha han
  unfold sa_branch
  split_ifs with hc
  · simpa [Prog.budget] using hb.1
  · push Not at hc
    rw [Prog.budget_call]
    have h0 : (univ.sup fun o : Option (Fin ((2 * estBatches (Fintype.card V) ε + 1) *
        estBatch rh v δ) → V) => (Prog.ret (o.map fun y => (⟨rh, y⟩ : (Σ rh : Fin (A.card + 1),
          Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V))) :
            Prog V Bool (sa_Out A v δ ε)).budget) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun o _ => by simp [Prog.budget])
    rw [h0, add_zero]
    exact hb.2 (Nat.pos_of_ne_zero hc.1) (Nat.lt_succ_iff.mp rh.isLt) hc.2

/-- **The budget of Algorithm 8** fits in `sharpEstimateBudget`. -/
private lemma sh_prog_budget (A : Finset V) (R : ℝ) {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < ε / 3) (hA : A.Nonempty) :
    (sa_prog A R v δ ε hη).budget ≤ sharpEstimateBudget (Fintype.card V) A.card R v δ ε := by
  have ha : 1 ≤ A.card := Finset.card_pos.mpr hA
  have han : A.card ≤ Fintype.card V := Finset.card_le_univ A
  rw [sa_prog, Prog.budget_call]
  obtain ⟨rh, -, hrh⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin (A.card + 1)))
    univ_nonempty fun rh => (sa_branch A R v δ ε hη rh).budget
  rw [hrh]
  have hb := sh_est_budget_le (rh := rh) (R := R) hδ hv hε0 hε1 ha han
  unfold sa_branch
  split_ifs with hc
  · simpa [Prog.budget] using hb.1
  · push Not at hc
    rw [Prog.budget_call]
    have h0 : (univ.sup fun o : Option (Fin ((2 * estBatches (Fintype.card V) ε + 1) *
        estBatch rh v δ) → V) => (Prog.ret (o.map fun y => (⟨rh, y⟩ : (Σ rh : Fin (A.card + 1),
          Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V))) :
            Prog V Bool (sa_Out A v δ ε)).budget) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun o _ => by simp [Prog.budget])
    rw [h0, add_zero]
    exact hb.2 (Nat.pos_of_ne_zero hc.1) (Nat.lt_succ_iff.mp rh.isLt) hc.2

/-! ## Laws -/

/-- The uniform weight on the marked labels of `A`: `1[w ∈ A ∩ M]/r`. -/
private noncomputable def sa_mu (A : Finset V) (x : V → Bool) (w : V) : ℝ :=
  if w ∈ markedIn A x then 1 / ((markedIn A x).card : ℝ) else 0

/-- The marked uniform weight is nonnegative. -/
private lemma sa_mu_nonneg (A : Finset V) (x : V → Bool) (w : V) : 0 ≤ sa_mu A x w := by
  unfold sa_mu
  split_ifs <;> positivity

/-- The marked uniform weight is a probability law when some label is marked. -/
private lemma sa_mu_sum (A : Finset V) (x : V → Bool) (hr : (markedIn A x).card ≠ 0) :
    ∑ w, sa_mu A x w = 1 := by
  unfold sa_mu
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The product of `m` marked uniform weights is a probability law. -/
private lemma sa_prod_sum (A : Finset V) (x : V → Bool) (hr : (markedIn A x).card ≠ 0)
    (m : ℕ) : ∑ w : Fin m → V, ∏ i, sa_mu A x (w i) = 1 := by
  rw [← Fintype.sum_pow, sa_mu_sum A x hr, one_pow]

/-- **One row**: the median of the batch averages misses `f_u` by more than `26 δ` with
probability at most `(2/3)^j/3` (E1, E2 and `median_mem`). -/
private lemma sa_row_bad (G : V → V → ℝ) (r : V → ℝ) (A : Finset V) (x : V → Bool)
    {v δ : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) {u : V}
    (hu : WeightedRowSplit G A x δ v u (r u))
    {rh : ℕ} (hgood : CountGood (markedIn A x).card rh) (hr : (markedIn A x).card ≠ 0)
    (j : ℕ) :
    ∑ y : Fin ((2 * j + 1) * estBatch rh v δ) → V,
      (if |median (j := j) (fun k => sa_avg G u rh (estBatch rh v δ) (sa_batch y k)) -
          (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then 0 else ∏ t, sa_mu A x (y t)) ≤
      (2 / 3) ^ j / 3 := by
  have hru := hu.1
  have hdru := mul_pos hδ hru
  set h := estBatch rh v δ with hh
  set f : ℝ := ((∑ w ∈ A ∩ marked x, G u w) : ℝ) with hf
  have hS : 5 / 6 ≤ ∑ w : Fin h → V,
      if |sa_avg G u rh h w - f| < 51 / 2 * δ * r u then ∏ i, sa_mu A x (w i) else 0 := by
    refine (sb_est_batch G A x hδ hv hvδ hu hgood hr).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [sa_avg, sa_mu, mul_ite, mul_one, mul_zero, ← Finset.sum_div, ← mul_div_assoc,
      ← sub_div, abs_div, abs_of_pos hu.1, div_lt_iff₀ hu.1]
    rfl
  have hE2 := est_median_tail (fun w : Fin h → V => ∏ i, sa_mu A x (w i))
    (fun w => prod_nonneg fun i _ => sa_mu_nonneg A x (w i)) (sa_prod_sum A x hr h)
    (fun w => |sa_avg G u rh h w - f| < 51 / 2 * δ * r u) hS j
  let E : (Fin (2 * j + 1) → Fin h → V) ≃ (Fin ((2 * j + 1) * h) → V) :=
    (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl V))
  have hbatch : ∀ ω k, sa_batch (E ω) k = ω k := by
    intro ω k
    funext i
    simp [E, sa_batch]
  have hprod : ∀ ω, ∏ t, sa_mu A x (E ω t) = ∏ k, ∏ i, sa_mu A x (ω k i) := by
    intro ω
    rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
    simp [E]
  have htr : ∑ ω : Fin (2 * j + 1) → Fin h → V, (∏ k, ∏ i, sa_mu A x (ω k i)) *
        (if j < (univ.filter fun k => |sa_avg G u rh h (ω k) - f| < 51 / 2 * δ * r u).card then 1
          else 0) =
      ∑ y : Fin ((2 * j + 1) * h) → V, (∏ t, sa_mu A x (y t)) *
        (if j < (univ.filter fun k => |sa_avg G u rh h (sa_batch y k) - f| < 51 / 2 * δ * r u).card
          then 1 else 0) :=
    Fintype.sum_equiv E _ _ fun ω => by rw [hprod ω]; simp only [hbatch]
  have hpt : ∑ y : Fin ((2 * j + 1) * h) → V, (∏ t, sa_mu A x (y t)) *
        (if j < (univ.filter fun k => |sa_avg G u rh h (sa_batch y k) - f| < 51 / 2 * δ * r u).card
          then 1 else 0) ≤
      ∑ y : Fin ((2 * j + 1) * h) → V,
        (if |median (j := j) (fun k => sa_avg G u rh h (sa_batch y k)) - f| ≤ 26 * δ * r u then
          ∏ t, sa_mu A x (y t) else 0) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hp : 0 ≤ ∏ t, sa_mu A x (y t) := prod_nonneg fun t _ => sa_mu_nonneg A x (y t)
    split_ifs with h1 h2 h2
    · simp
    · exfalso
      refine h2 (median_mem (fun t => |t - f| ≤ 26 * δ * r u) (fun a b c ha hc hab hbc => ?_) _ ?_)
      · rw [abs_le] at ha hc ⊢
        constructor <;> linarith
      · refine h1.trans_le (Finset.card_le_card fun k hk => ?_)
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        linarith
    · simpa using hp
    · simp
  rw [sa_sum_ite_compl, sa_prod_sum A x hr]
  linarith

/-- The median parameter makes `n (2/3)^j ≤ ε`. -/
private lemma sa_pow_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    (n : ℝ) * (2 / 3) ^ estBatches n ε ≤ ε := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n / ε) ≤ estBatches n ε * Real.log (3 / 2) :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h2 : (n : ℝ) / ε ≤ (3 / 2) ^ estBatches n ε := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact h1
  have h3 : (2 / 3 : ℝ) ^ estBatches n ε * (3 / 2) ^ estBatches n ε = 1 := by
    rw [← mul_pow]
    norm_num
  rw [div_le_iff₀ hε0] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos (by norm_num : (0 : ℝ) < 2 / 3)
    (estBatches n ε)).le
  nlinarith

/-- The union bound for bad masses. -/
private lemma sa_union {α ι : Type} [Fintype α] (s : Finset ι) (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (C : ι → α → Prop) [∀ i, DecidablePred (C i)] (D : α → Prop)
    {_ : DecidablePred D} (hD : ∀ a, D a ↔ ∀ i ∈ s, C i a) :
    ∑ a, (if D a then 0 else p a) ≤ ∑ i ∈ s, ∑ a, (if C i a then 0 else p a) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with hall
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact le_rfl; exact hp a]
  · rw [hD] at hall
    push Not at hall
    obtain ⟨i, hi, hbad⟩ := hall
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => if C i a then 0 else p a)
      (fun i _ => by split_ifs <;> [exact le_rfl; exact hp a]) hi)
    simp [hbad]

/-- **All rows** (union bound over `A`): some row's median misses by more than `26 δ` with
probability at most `ε/3`. -/
private lemma sa_rows_bad (G : V → V → ℝ) (r : V → ℝ) (A : Finset V) (x : V → Bool)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) (hA : A.Nonempty)
    (hsplit : ∀ u ∈ A, WeightedRowSplit G A x δ v u (r u)) (rh : Fin (A.card + 1))
    (hgood : CountGood (markedIn A x).card rh) (hr : (markedIn A x).card ≠ 0) :
    ∑ y : Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V,
      (if ∀ u ∈ A, |sa_z G A v δ ε (some ⟨rh, y⟩) u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u
        then 0 else ∏ t, sa_mu A x (y t)) ≤ ε / 3 := by
  have hn : 1 ≤ Fintype.card V := hA.card_pos.trans_le (card_le_univ A)
  have hpow := sa_pow_le hn hε0
  have hAn : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  refine (sa_union A (fun y : Fin ((2 * estBatches (Fintype.card V) ε + 1) *
    estBatch rh v δ) → V => ∏ t, sa_mu A x (y t))
    (fun y => prod_nonneg fun t _ => sa_mu_nonneg A x (y t))
    (fun u y => |sa_z G A v δ ε (some ⟨rh, y⟩) u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u) _
    fun _ => Iff.rfl).trans ?_
  refine (Finset.sum_le_sum fun u hu =>
    sa_row_bad G r A x hδ hv hvδ (hsplit u hu) hgood hr (estBatches (Fintype.card V) ε)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ (2 / 3 : ℝ) ^ estBatches (Fintype.card V) ε := by positivity
  nlinarith

/-- The bad mass of a call followed by a return. -/
private lemma sa_bad_ret {O O' : Type} [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']
    {q : ℕ} {P : (V → Bool) → O' → ℝ} (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (g : O' → O) (C : O → Prop) [DecidablePred C] (x : V → Bool) :
    ∑ o, (if C o then 0 else (Prog.call O' q P hP fun o' => Prog.ret (g o')).law x o) =
      ∑ o', (if C (g o') then 0 else P x o') := by
  simp only [Prog.law]
  rw [show (∑ o, if C o then 0 else ∑ o', P x o' * if o = g o' then (1 : ℝ) else 0) =
      ∑ o, ∑ o', (if C o then 0 else P x o' * if o = g o' then (1 : ℝ) else 0) from
    Finset.sum_congr rfl fun o _ => by split_ifs <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [Finset.sum_eq_single (g o')]
  · simp
  · intro o _ ho
    simp [ho]
  · intro h
    exact absurd (mem_univ _) h

/-- **After a good count estimate**, the branch fails with probability at most `2ε/3`: a zero
estimate means no marked label (`z = 0 = f`); otherwise sampling fails with probability at most
`ε/3` and, given success, the rows fail with probability at most `ε/3`. -/
private lemma sa_branch_bad (G : V → V → ℝ) (r : V → ℝ) (A : Finset V) (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) (hη : 0 < ε / 3)
    (hA : A.Nonempty) (x : V → Bool) (hR : ((A ∩ marked x).card : ℝ) ≤ R)
    (hsplit : ∀ u ∈ A, WeightedRowSplit G A x δ v u (r u)) (rh : Fin (A.card + 1))
    (hgood : CountGood (markedIn A x).card rh) :
    ∑ o, (if ∀ u ∈ A, |sa_z G A v δ ε o u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then 0
      else (sa_branch A R v δ ε hη rh).law x o) ≤ ε / 3 + ε / 3 := by
  by_cases hr : (markedIn A x).card = 0
  · have hc : (rh : ℕ) = 0 ∨ 2 * R < ((rh : ℕ) : ℝ) := Or.inl (hgood.1.mpr hr)
    rw [sa_branch, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hnone : ∀ u ∈ A, |sa_z G A v δ ε none u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u := by
      intro u hu
      have hdru := mul_pos hδ (hsplit u hu).1
      have hempty : A ∩ marked x = ∅ := by
        rw [← sa_markedIn_eq]
        exact Finset.card_eq_zero.mp hr
      simp only [sa_z, hempty, sum_empty, sub_zero, abs_zero]
      linarith
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun o _ => ?_)) (by linarith)
    simp only [Prog.law]
    split_ifs with h1 h2
    · rfl
    · subst h2
      exact absurd hnone h1
    · rfl
  · have hrh0 : (rh : ℕ) ≠ 0 := fun h => hr (hgood.1.mp h)
    have hrr : (rh : ℕ) ≤ 2 * (markedIn A x).card := hgood.2.2.1
    have hc : ¬ ((rh : ℕ) = 0 ∨ 2 * R < ((rh : ℕ) : ℝ)) := by
      rintro (h | h)
      · exact hrh0 h
      · have h2 : ((rh : ℕ) : ℝ) ≤ 2 * ((A ∩ marked x).card : ℝ) := by
          rw [← sa_markedIn_eq]
          exact_mod_cast hrr
        linarith
    rw [sa_branch, ite_eq_right_of_eq_false _ _ (eq_false hc), sa_bad_ret, Fintype.sum_option]
    simp only [Option.map_none, Option.map_some]
    obtain ⟨hreal, hsome, hnone⟩ := sa_smp_spec A rh
      ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) hη
    have hs0 := hnone x (Nat.pos_of_ne_zero hrh0) hrr
    have hs0' := hreal.nonneg x none
    have hrows := sa_rows_bad G r A x hδ hv hvδ hε0 hA hsplit rh hgood hr
    have hX : 0 ≤ ∑ y : Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V,
        (if ∀ u ∈ A, |sa_z G A v δ ε (some ⟨rh, y⟩) u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u
          then 0 else ∏ t, sa_mu A x (y t)) :=
      Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact le_rfl
        · exact prod_nonneg fun t _ => sa_mu_nonneg A x (y t)
    have h1 : (if ∀ u ∈ A, |sa_z G A v δ ε none u -
        (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then 0 else
          sa_smp A rh ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) hη x none) ≤
        sa_smp A rh ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) hη x none := by
      split_ifs
      · exact hs0'
      · exact le_rfl
    have h2 : ∑ y : Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V,
        (if ∀ u ∈ A, |sa_z G A v δ ε (some ⟨rh, y⟩) u -
        (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then 0 else
          sa_smp A rh ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) hη x (some y)) =
        (1 - sa_smp A rh ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) hη x none) *
          ∑ y : Fin ((2 * estBatches (Fintype.card V) ε + 1) * estBatch rh v δ) → V,
            (if ∀ u ∈ A, |sa_z G A v δ ε (some ⟨rh, y⟩) u - (∑ w ∈ A ∩ marked x, G u w)| ≤
              26 * δ * r u then 0 else ∏ t, sa_mu A x (y t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hsome, mul_ite, mul_zero]
      rfl
    rw [h2]
    nlinarith

open Classical in
/-- **The bad mass of Algorithm 8** is at most `ε`. -/
private lemma sa_prog_bad (G : V → V → ℝ) (r : V → ℝ) (A : Finset V) (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) (hη : 0 < ε / 3)
    (hA : A.Nonempty) (x : V → Bool) (hR : ((A ∩ marked x).card : ℝ) ≤ R)
    (hsplit : ∀ u ∈ A, WeightedRowSplit G A x δ v u (r u)) :
    ∑ o, (if ∀ u ∈ A, |sa_z G A v δ ε o u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then 0
      else (sa_prog A R v δ ε hη).law x o) ≤ ε := by
  have hcnt := sa_cnt_spec A hη
  refine (Prog.bad_call_le (ε := ε / 3) x
    (fun rh : Fin (A.card + 1) => CountGood (markedIn A x).card rh) _
    (by positivity : (0 : ℝ) ≤ ε / 3 + ε / 3) ?_ fun rh hg =>
      sa_branch_bad G r A R hδ hv hvδ hε0 hη hA x hR hsplit rh hg).trans (by linarith)
  rw [sa_sum_ite_compl, sa_sum_eq_one hcnt.1 x]
  linarith [hcnt.2.2 x]


private theorem sa_graph_bad (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) (hη : 0 < ε / 3)
    (hA : A.Nonempty) (x : V → Bool) (hR : ((A ∩ marked x).card : ℝ) ≤ R)
    (hsplit : ∀ u ∈ A, RowSplit G A x δ v u) :
    ∑ o, (if ∀ u ∈ A, |sa_z (fun i j => (commonNeighbors G i j).card) A v δ ε o u -
        coefSum G u (A ∩ marked x)| ≤ 26 * δ then 0
      else (sa_prog A R v δ ε hη).law x o) ≤ ε := by
  have hs : ∀ u ∈ A, WeightedRowSplit (fun i j => (commonNeighbors G i j).card) A x δ v u 1 :=
    fun u hu => by simpa [WeightedRowSplit, RowSplit] using hsplit u hu
  simpa [coefSum] using sa_prog_bad (fun i j => (commonNeighbors G i j).card)
    (fun _ => 1) A R hδ hv hvδ hε0 hη hA x hR hs

/-- The sharp estimator with arbitrary nonnegative coefficients and row-wise scales.
Its output function and query budget are independent of the scales. -/
theorem exists_weightedEstimates (G : V → V → ℝ)
    (A : Finset V) (R : ℝ) {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2)
    (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x (r : V → ℝ), ((A ∩ marked x).card : ℝ) ≤ R →
        (∀ u ∈ A, WeightedRowSplit G A x δ v u (r u)) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - (∑ w ∈ A ∩ marked x, G u w)| ≤ 26 * δ * r u then P x o
          else 0 := by
  by_cases htriv : 1 ≤ ε ∨ A = ∅
  · refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 1,
      (sa_realizes_mono (sa_realizes_const ()) (Nat.zero_le _)).congr fun _ _ => by simp,
      fun x _ _ _ => ?_⟩
    rcases htriv with h | h
    · refine le_trans (by linarith) (Finset.sum_nonneg fun o _ => ?_)
      split_ifs <;> norm_num
    · subst h
      simpa using hε0.le
  · push Not at htriv
    obtain ⟨hε1, hA'⟩ := htriv
    have hη : 0 < ε / 3 := by positivity
    refine ⟨sa_Out A v δ ε, inferInstance, inferInstance, sa_z G A v δ ε,
      fun x o => (sa_prog A R v δ ε hη).law x o,
      sa_realizes_mono (sa_prog A R v δ ε hη).realizes
        (sh_prog_budget A R hδ hv hε0 hε1 hη hA'), fun x r hR hsplit => ?_⟩
    have hbad := sa_prog_bad G r A R hδ hv hvδ hε0 hη hA' x hR hsplit
    rw [sa_sum_ite_compl, Prog.sum_law] at hbad
    linarith

/-! ## The theorem -/

/-- **Simultaneous estimates of the common-neighbour sums** (`exists_estimateSums`). -/
private theorem sa_exists_estimateSums (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool) (estimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - coefSum G u (A ∩ marked x)| ≤ 26 * δ then P x o
          else 0 := by
  by_cases htriv : 1 ≤ ε ∨ A = ∅
  · refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 1,
      (sa_realizes_mono (sa_realizes_const ()) (Nat.zero_le _)).congr fun _ _ => by simp,
      fun x _ _ => ?_⟩
    rcases htriv with h | h
    · refine le_trans (by linarith) (Finset.sum_nonneg fun o _ => ?_)
      split_ifs <;> norm_num
    · subst h
      simpa using hε0.le
  · push Not at htriv
    obtain ⟨hε1, hA'⟩ := htriv
    have hη : 0 < ε / 3 := by positivity
    refine ⟨sa_Out A v δ ε, inferInstance, inferInstance,
      sa_z (fun i j => (commonNeighbors G i j).card) A v δ ε,
      fun x o => (sa_prog A R v δ ε hη).law x o,
      sa_realizes_mono (sa_prog A R v δ ε hη).realizes
        (sa_prog_budget A R hδ hv hvδ hε0 hε1 hη hA'), fun x hR hsplit => ?_⟩
    have hbad := sa_graph_bad G A R hδ hv hvδ hε0 hη hA' x hR hsplit
    rw [sa_sum_ite_compl, Prog.sum_law] at hbad
    linarith

/-- **Simultaneous estimates of the common-neighbour sums** [CGKLPZ26, Lemma 4.6 and
Algorithm 8]: for `0 < v ≤ δ²`, one algorithm with a finite outcome type and an estimate map `z`,
both fixed before the input, uses `estimateBudget n |A| R v δ ε` queries, and on every input with
`|A ∩ M| ≤ R` whose rows `u ∈ A` all split (`RowSplit G A x δ v u`), it returns, except with
probability `ε`, an outcome whose estimates satisfy `|z_u − ∑_{w ∈ A ∩ M} c_uw| ≤ 26 δ` for every
`u ∈ A`. -/
theorem exists_estimateSums (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (R : ℝ)
    {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool) (estimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - coefSum G u (A ∩ marked x)| ≤ 26 * δ then P x o
          else 0 := by
  exact sa_exists_estimateSums G A R hδ hv hvδ hε0

/-- **Simultaneous estimates with the sharp budget** [CGKLPZ26, Lemma 4.6 with (4.3) as used in
Lemma 4.7]: `exists_estimateSums` with `sharpEstimateBudget n |A| R v δ ε` queries. The sampling
cost `((2j + 1) h) √(a/r̂)` with `h = ⌈24 r̂ v/δ²⌉ + 1` is at most
`(2j + 1)(24 √(2 a R) v/δ² + 2 √a)` for `0 < r̂ ≤ 2R`. -/
theorem exists_estimateSums_sharp (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (R : ℝ) {v δ ε : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε0 : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (z : O → V → ℝ)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card R v δ ε) P ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if ∀ u ∈ A, |z o u - coefSum G u (A ∩ marked x)| ≤ 26 * δ then P x o
          else 0 := by
  obtain ⟨O,fo,de,z,P,hP,hz⟩ := exists_weightedEstimates
    (fun i j => (commonNeighbors G i j).card) A R hδ hv hvδ hε0
  refine ⟨O,fo,de,z,P,hP,fun x hc hs => ?_⟩
  have hw : ∀ u ∈ A, WeightedRowSplit (fun i j => (commonNeighbors G i j).card) A x δ v u 1 :=
    fun u hu => by simpa [WeightedRowSplit, RowSplit] using hs u hu
  simpa [coefSum] using hz x (fun _ => 1) hc hw

end QuantumQueryProblems.GraphCollision.Upper
