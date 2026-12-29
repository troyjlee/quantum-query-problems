import QuantumQueryProblems.FourCycle.Improved.OneEndBlock

/-!
# The one-endpoint class sums (manuscript §8, the classes `𝓑_u` and `𝓑_v`)

`OneEndBlock.oneEndRowBlock_le` and `OneEndBlock.oneEndColBlock_le` bound the squared
per-block discrepancy of a rectangle meeting exactly one endpoint of the queried slot
`e = (u, v)` by the query error `q_C` at `C`, its four first differences and its six second
differences at the recorded orientations. This file sums those bounds over the two one-endpoint
classes, regrouping the eleven parts onto the eight one-endpoint families of `OneEnd.lean`:

* the order-zero parts onto `T1(r)` (resp. `T5(w)`), contracted by the smoothed family sum
  `∑ ‖h_C‖² ≤ n² ‖f‖²`, then summed over the at most `n` anchor rows (resp. columns);
* the first-difference parts onto the joint `B₁(q)` family sums at `T1(r)` and `T2(r)`
  (resp. `T5(w)` and `T6(w)`), the `T2`/`T6` ones through the reparametrization
  `(i, j) ↦ ((r, i.2), (r, j.2))` (resp. its transpose), again summed over `n` anchors;
* the six second-difference parts: the row pairs `(i, j)` and `(k, l)` onto the `P₂(q)`
  family sums at `T1(r)` and `T2(r)` (resp. `T5(w)`, `T6(w)`) summed over `n` anchors, and the
  four mixed pairs onto the `P₂(q)` family sums at `T3`/`T4` (resp. `T7`/`T8`), regrouped by
  the spare column `x` of the pair and summed over the at most `n` spare columns.

The result is the one-endpoint class bound

  `∑_{C ∈ 𝓑} ‖g_C‖² ≤ oneEndK₁ n q R ‖f‖² + oneEndK₂ n q R · b ‖f‖∞²`

for both classes `𝓑 ∈ {oneEndRow u v, oneEndCol u v}`, with the constants packaged by
`oneEndK₁` and `oneEndK₂` from the family constants of `ThruSum.lean` (`b1qK₁`, `b1qK₂`,
`p2qK₁`, `p2qK₂`): `1105 · 16pn³/R²` from the order-zero part, `1105/p · 2n` from the
first-difference parts and `221/2p² · 6n` from the second-difference parts.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## Private helpers -/

/-- **Injective reparametrization of triple sums.** If `ψ, φ1, φ2` map the triple index set
`s ▹ B ▹ S` injectively into `s' ▹ B' ▹ S'` and the summands agree along the map, then the
`G`-sum is at most the `F`-sum: the target may drop, split or reuse indices. -/
private lemma sum3_reparam_le {n : ℕ} {ι ι' : Type} [DecidableEq ι'] [DecidableEq (Fin n × Fin n)]
    (s : Finset ι) (B : ι → Finset (Fin n × Fin n))
    (S : ∀ _a, (Fin n × Fin n) → Finset (Fin n × Fin n))
    (G : ι → (Fin n × Fin n) → (Fin n × Fin n) → ℝ)
    (s' : Finset ι') (B' : ι' → Finset (Fin n × Fin n))
    (S' : ∀ _a', (Fin n × Fin n) → Finset (Fin n × Fin n))
    (F : ι' → (Fin n × Fin n) → (Fin n × Fin n) → ℝ)
    (ψ : ι → (Fin n × Fin n) → (Fin n × Fin n) → ι')
    (φ1 φ2 : ι → (Fin n × Fin n) → (Fin n × Fin n) → (Fin n × Fin n))
    (hnn : ∀ a' i' j', 0 ≤ F a' i' j')
    (hagree : ∀ a ∈ s, ∀ i ∈ B a, ∀ j ∈ S a i,
      G a i j = F (ψ a i j) (φ1 a i j) (φ2 a i j))
    (hmem : ∀ a ∈ s, ∀ i ∈ B a, ∀ j ∈ S a i,
      ψ a i j ∈ s' ∧ φ1 a i j ∈ B' (ψ a i j) ∧ φ2 a i j ∈ S' (ψ a i j) (φ1 a i j))
    (hinj : ∀ a ∈ s, ∀ i ∈ B a, ∀ j ∈ S a i, ∀ a₂ ∈ s, ∀ i₂ ∈ B a₂, ∀ j₂ ∈ S a₂ i₂,
      ψ a i j = ψ a₂ i₂ j₂ → φ1 a i j = φ1 a₂ i₂ j₂ → φ2 a i j = φ2 a₂ i₂ j₂ →
        a = a₂ ∧ i = i₂ ∧ j = j₂) :
    ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, G a i j
      ≤ ∑ a' ∈ s', ∑ i' ∈ B' a', ∑ j' ∈ S' a' i', F a' i' j' := by
  -- convert both sides to sigma form
  have hsrc : ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, G a i j
      = ∑ x ∈ s.sigma (fun a => (B a).sigma (S a)), G x.1 x.2.1 x.2.2 := by
    simp only [Finset.sum_sigma']
  have htgt : ∑ a' ∈ s', ∑ i' ∈ B' a', ∑ j' ∈ S' a' i', F a' i' j'
      = ∑ y ∈ s'.sigma (fun a' => (B' a').sigma (S' a')), F y.1 y.2.1 y.2.2 := by
    simp only [Finset.sum_sigma']
  -- the reparametrization map and the transferred summand
  set Φ : (Σ a : ι, Σ i : Fin n × Fin n, Fin n × Fin n) →
      (Σ a' : ι', Σ i : Fin n × Fin n, Fin n × Fin n) :=
    fun x => ⟨ψ x.1 x.2.1 x.2.2, ⟨φ1 x.1 x.2.1 x.2.2, φ2 x.1 x.2.1 x.2.2⟩⟩ with hΦdef
  set H : (Σ a' : ι', Σ i : Fin n × Fin n, Fin n × Fin n) → ℝ :=
    fun y => F y.1 y.2.1 y.2.2 with hHdef
  -- per-point agreement
  have hagree' : ∑ x ∈ s.sigma (fun a => (B a).sigma (S a)), G x.1 x.2.1 x.2.2
      = ∑ x ∈ s.sigma (fun a => (B a).sigma (S a)), H (Φ x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨ha, hib⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hib
    exact hagree x.1 ha x.2.1 hi x.2.2 hj
  -- injectivity of the map
  have hinjΦ : Set.InjOn Φ ↑(s.sigma (fun a => (B a).sigma (S a))) := by
    intro x hx y hy heq
    obtain ⟨a, ⟨i, j⟩⟩ := x
    obtain ⟨a', ⟨i', j'⟩⟩ := y
    have e1 : ψ a i j = ψ a' i' j' := congrArg Sigma.fst heq
    have e2 : φ1 a i j = φ1 a' i' j' := congrArg Sigma.fst (congrArg Sigma.snd heq)
    have e3 : φ2 a i j = φ2 a' i' j' := congrArg Sigma.snd (congrArg Sigma.snd heq)
    obtain ⟨ha, hib⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hib
    obtain ⟨ha', hib'⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hi', hj'⟩ := Finset.mem_sigma.mp hib'
    obtain ⟨e_a, e_i, e_j⟩ := hinj a ha i hi j hj a' ha' i' hi' j' hj' e1 e2 e3
    rw [e_a, e_i, e_j]
  -- the image lands in the target sigma finset
  have hsub : (s.sigma (fun a => (B a).sigma (S a))).image Φ
      ⊆ s'.sigma (fun a' => (B' a').sigma (S' a')) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ha, hib⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hib
    obtain ⟨h1, h2, h3⟩ := hmem x.1 ha x.2.1 hi x.2.2 hj
    exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_sigma.mpr ⟨h2, h3⟩⟩
  calc ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, G a i j
        = ∑ x ∈ s.sigma (fun a => (B a).sigma (S a)), H (Φ x) := by
          rw [hsrc, hagree']
    _ = ∑ y ∈ (s.sigma (fun a => (B a).sigma (S a))).image Φ, H y :=
          (Finset.sum_image hinjΦ).symm
    _ ≤ ∑ y ∈ s'.sigma (fun a' => (B' a').sigma (S' a')), H y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hnn y.1 y.2.1 y.2.2
    _ = ∑ a' ∈ s', ∑ i' ∈ B' a', ∑ j' ∈ S' a' i', F a' i' j' := htgt.symm

/-- **Splitting a triple sum at the summand.** -/
private lemma sum3_add {n : ℕ} {ι : Type} (s : Finset ι)
    (B : ι → Finset (Fin n × Fin n))
    (S : ∀ _a, (Fin n × Fin n) → Finset (Fin n × Fin n))
    (F G : ι → (Fin n × Fin n) → (Fin n × Fin n) → ℝ) :
    ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, (F a i j + G a i j)
      = (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, F a i j)
        + ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, G a i j := by
  simp only [Finset.sum_add_distrib]

/-- **Pulling a constant out of a triple sum.** -/
private lemma sum3_mul {n : ℕ} {ι : Type} (s : Finset ι)
    (B : ι → Finset (Fin n × Fin n))
    (S : ∀ _a, (Fin n × Fin n) → Finset (Fin n × Fin n))
    (c : ℝ) (F : ι → (Fin n × Fin n) → (Fin n × Fin n) → ℝ) :
    ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, c * F a i j
      = c * ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, F a i j := by
  simp only [Finset.mul_sum]

/-- **Linear regrouping of a triple sum.** An elevenfold linear combination of per-block
terms, summed over `s ▹ B ▹ S`, equals the same combination of the grouped sums. The
summand shape is that of `oneEndRowBlock_le` and `oneEndColBlock_le`. -/
private lemma sum3_lin {n : ℕ} {ι : Type} (s : Finset ι)
    (B : ι → Finset (Fin n × Fin n))
    (S : ∀ _a, (Fin n × Fin n) → Finset (Fin n × Fin n))
    (c0 c1 c2 c3 : ℝ)
    (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : ι → (Fin n × Fin n) → (Fin n × Fin n) → ℝ) :
    ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i,
        (((c0 * X0 a i j + c1 * (X1 a i j + X2 a i j)) + c2 * (X3 a i j + X4 a i j))
          + c3 * (X5 a i j + (X6 a i j + (X7 a i j + (X8 a i j + (X9 a i j + X10 a i j))))))
      = c0 * (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X0 a i j)
        + (c1 * (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, (X1 a i j + X2 a i j))
          + (c2 * (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, (X3 a i j + X4 a i j))
            + c3 * (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X5 a i j
              + (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X6 a i j
                + (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X7 a i j
                  + (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X8 a i j
                    + (∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X9 a i j
                      + ∑ a ∈ s, ∑ i ∈ B a, ∑ j ∈ S a i, X10 a i j))))))) := by
  simp only [sum3_add, sum3_mul]
  ring

/-- **Constant-sum card bound**: `∑_{a ∈ s} c ≤ m * c` for `c ≥ 0` and `#s ≤ m`. -/
private lemma sum_const_le_of_card_le {ι : Type} (s : Finset ι) (c : ℝ) (m : ℕ)
    (hc : 0 ≤ c) (hm : s.card ≤ m) :
    ∑ _a ∈ s, c ≤ (m : ℝ) * c := by
  have h1 : ∑ _a ∈ s, c = (s.card : ℝ) * c := by
    simp [Finset.sum_const]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc

/-! ## The row class `𝓑_u` -/

/-- **Cover of the row class by its triples.** The sum of the squared per-block discrepancies
over `oneEndRow u v` is bounded by the sum over the triples `r ≠ u`, `i ∈ oeB1 u v`,
`j ∈ oeS1 u v i` at the rectangle `oeC1 hn u r i j`: every row-class rectangle is `oeC1` at
such a triple (`exists_oeC1_of_mem_oneEndRow`), possibly with multiplicity. -/
private lemma sum_oneEndRow_cover_le (hn : 2 ≤ n) {u v : Fin n} {R : ℝ}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq (phaseComm (fun y : (posDist n q (oeC1 hn u r i j)).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q (oeC1 hn u r i j) * rectAvg n q R (oeC1 hn u r i j)) (u, v) * f) := by
  classical
  have hcov : ∀ C ∈ oneEndRow u v, ∃ p ∈ (univ.erase u).sigma
      fun r => (oeB1 u v).sigma fun i => oeS1 u v i,
      oeC1 hn u p.1 p.2.1 p.2.2 = C := by
    intro C hC
    obtain ⟨r, i, j, hr, hi, hj, hCeq⟩ := exists_oeC1_of_mem_oneEndRow hn hC
    refine ⟨⟨r, ⟨i, j⟩⟩, ?_, hCeq.symm⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩,
      Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
  calc
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
        ≤ ∑ p ∈ (univ.erase u).sigma fun r => (oeB1 u v).sigma fun i => oeS1 u v i,
            jNormSq (phaseComm (fun y : (posDist n q (oeC1 hn u p.1 p.2.1 p.2.2)).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q (oeC1 hn u p.1 p.2.1 p.2.2)
                * rectAvg n q R (oeC1 hn u p.1 p.2.1 p.2.2)) (u, v) * f) :=
          sum_le_sum_comp_of_covers _ _ _ _ (fun C => jNormSq_nonneg _) hcov
    _ = ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq (phaseComm (fun y : (posDist n q (oeC1 hn u r i j)).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q (oeC1 hn u r i j) * rectAvg n q R (oeC1 hn u r i j)) (u, v) * f) := by
          simp only [Finset.sum_sigma']

/-- **The row-class sum bound, regrouped** (manuscript §8, the summation step over the class
`𝓑_u`): summing the per-block bound `oneEndRowBlock_le` over the triples `r ≠ u`,
`i ∈ oeB1 u v`, `j ∈ oeS1 u v i` and linearly regrouping gives the eleven family sums —
the order-zero part, the two joint first-difference parts (slots of rows `u` and `r`), and
the six second-difference parts (the row pairs `(i, j)`, `(k, l)` and the four mixed pairs),
each at the per-block coefficients `1105`, `1105/p` and `221/2p²`. -/
theorem sum_oneEndRow_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {u v : Fin n} {R : ℝ}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ 1105 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + (1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              (jNormSq ((negDist n q).condDiff i
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff j
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
          + (1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              (jNormSq ((negDist n q).condDiff (r, i.2)
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff (r, j.2)
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                    jNormSq ((negDist n q).condDiff (r, j.2)
                      * ((negDist n q).condDiff (r, i.2)
                        * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                  + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                      jNormSq ((negDist n q).condDiff (r, i.2)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                    + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                        jNormSq ((negDist n q).condDiff (r, j.2)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                      + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                          jNormSq ((negDist n q).condDiff (r, j.2)
                            * ((negDist n q).condDiff i
                              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                        + ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                            jNormSq ((negDist n q).condDiff (r, i.2)
                              * ((negDist n q).condDiff j
                                * queryErr n q R (oeC1 hn u r i j) (u, v) f))))))))) := by
  calc
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
        ≤ ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq (phaseComm (fun y : (posDist n q (oeC1 hn u r i j)).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q (oeC1 hn u r i j) * rectAvg n q R (oeC1 hn u r i j)) (u, v) * f) :=
          sum_oneEndRow_cover_le hn f
    _ ≤ ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          (((1105 * jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f)
              + 1105 / q.p * (jNormSq ((negDist n q).condDiff i
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                  + jNormSq ((negDist n q).condDiff j
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
              + 1105 / q.p * (jNormSq ((negDist n q).condDiff (r, i.2)
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                  + jNormSq ((negDist n q).condDiff (r, j.2)
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 *
                (jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                  + (jNormSq ((negDist n q).condDiff (r, j.2)
                      * ((negDist n q).condDiff (r, i.2)
                        * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                    + (jNormSq ((negDist n q).condDiff (r, i.2)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                      + (jNormSq ((negDist n q).condDiff (r, j.2)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                        + (jNormSq ((negDist n q).condDiff (r, j.2)
                            * ((negDist n q).condDiff i
                              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                          + jNormSq ((negDist n q).condDiff (r, i.2)
                              * ((negDist n q).condDiff j
                                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))))))) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            oneEndRowBlock_le hn h1 h2 (Finset.mem_erase.mp hr).1 hi hj f
    _ = 1105 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + (1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              (jNormSq ((negDist n q).condDiff i
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff j
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
          + (1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              (jNormSq ((negDist n q).condDiff (r, i.2)
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff (r, j.2)
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                    jNormSq ((negDist n q).condDiff (r, j.2)
                      * ((negDist n q).condDiff (r, i.2)
                        * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                  + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                      jNormSq ((negDist n q).condDiff (r, i.2)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                    + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                        jNormSq ((negDist n q).condDiff (r, j.2)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                      + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                          jNormSq ((negDist n q).condDiff (r, j.2)
                            * ((negDist n q).condDiff i
                              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                        + ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                            jNormSq ((negDist n q).condDiff (r, i.2)
                              * ((negDist n q).condDiff j
                                * queryErr n q R (oeC1 hn u r i j) (u, v) f))))))))) :=
          sum3_lin (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
            1105 (1105 / q.p) (1105 / q.p) (221 / 2 / q.p ^ 2)
            (fun r i j => jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f))
            (fun r i j => jNormSq ((negDist n q).condDiff i
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            (fun r i j => jNormSq ((negDist n q).condDiff j
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            (fun r i j => jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
              * ((negDist n q).condDiff (r, i.2)
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
              * ((negDist n q).condDiff j
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
            (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
              * ((negDist n q).condDiff j
                * queryErr n q R (oeC1 hn u r i j) (u, v) f)))

/-! ## The column class `𝓑_v` -/

/-- **Cover of the column class by its triples.** The sum of the squared per-block discrepancies
over `oneEndCol u v` is bounded by the sum over the triples `w ≠ v`, `i ∈ oeB5 u v`,
`j ∈ oeS5 u v i` at the rectangle `oeC5 hn v w i j`: every column-class rectangle is `oeC5` at
such a triple (`exists_oeC5_of_mem_oneEndCol`), possibly with multiplicity. -/
private lemma sum_oneEndCol_cover_le (hn : 2 ≤ n) {u v : Fin n} {R : ℝ}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          jNormSq (phaseComm (fun y : (posDist n q (oeC5 hn v w i j)).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q (oeC5 hn v w i j) * rectAvg n q R (oeC5 hn v w i j)) (u, v) * f) := by
  classical
  have hcov : ∀ C ∈ oneEndCol u v, ∃ p ∈ (univ.erase v).sigma
      fun w => (oeB5 u v).sigma fun i => oeS5 u v i,
      oeC5 hn v p.1 p.2.1 p.2.2 = C := by
    intro C hC
    obtain ⟨w, i, j, hw, hi, hj, hCeq⟩ := exists_oeC5_of_mem_oneEndCol hn hC
    refine ⟨⟨w, ⟨i, j⟩⟩, ?_, hCeq.symm⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩,
      Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
  calc
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
        ≤ ∑ p ∈ (univ.erase v).sigma fun w => (oeB5 u v).sigma fun i => oeS5 u v i,
            jNormSq (phaseComm (fun y : (posDist n q (oeC5 hn v p.1 p.2.1 p.2.2)).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q (oeC5 hn v p.1 p.2.1 p.2.2)
                * rectAvg n q R (oeC5 hn v p.1 p.2.1 p.2.2)) (u, v) * f) :=
          sum_le_sum_comp_of_covers _ _ _ _ (fun C => jNormSq_nonneg _) hcov
    _ = ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          jNormSq (phaseComm (fun y : (posDist n q (oeC5 hn v w i j)).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q (oeC5 hn v w i j) * rectAvg n q R (oeC5 hn v w i j)) (u, v) * f) := by
          simp only [Finset.sum_sigma']

/-- **The column-class sum bound, regrouped** (manuscript §8, the summation step over the class
`𝓑_v`): the transpose of `sum_oneEndRow_le`. Summing the per-block bound `oneEndColBlock_le`
over the triples `w ≠ v`, `i ∈ oeB5 u v`, `j ∈ oeS5 u v i` and linearly regrouping gives the
eleven family sums — the order-zero part, the two joint first-difference parts (slots of the
columns `v` and `w`), and the six second-difference parts, each at the per-block coefficients
`1105`, `1105/p` and `221/2p²`. -/
theorem sum_oneEndCol_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {u v : Fin n} {R : ℝ}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ 1105 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
            jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f))
        + (1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
              (jNormSq ((negDist n q).condDiff i
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff j
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
          + (1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
              (jNormSq ((negDist n q).condDiff (i.1, w)
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff (j.1, w)
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                     jNormSq ((negDist n q).condDiff (j.1, w)
                       * ((negDist n q).condDiff (i.1, w)
                         * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                  + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                       jNormSq ((negDist n q).condDiff (i.1, w)
                         * ((negDist n q).condDiff i
                           * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                     + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                          jNormSq ((negDist n q).condDiff (j.1, w)
                            * ((negDist n q).condDiff j
                              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                       + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                            jNormSq ((negDist n q).condDiff (j.1, w)
                              * ((negDist n q).condDiff i
                                * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                         + ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                             jNormSq ((negDist n q).condDiff (i.1, w)
                               * ((negDist n q).condDiff j
                                 * queryErr n q R (oeC5 hn v w i j) (u, v) f))))))))) := by
  calc
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
        ≤ ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
            jNormSq (phaseComm (fun y : (posDist n q (oeC5 hn v w i j)).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q (oeC5 hn v w i j) * rectAvg n q R (oeC5 hn v w i j)) (u, v) * f) :=
          sum_oneEndCol_cover_le hn f
    _ ≤ ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          (((1105 * jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f)
              + 1105 / q.p * (jNormSq ((negDist n q).condDiff i
                    * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                  + jNormSq ((negDist n q).condDiff j
                    * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
              + 1105 / q.p * (jNormSq ((negDist n q).condDiff (i.1, w)
                    * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                  + jNormSq ((negDist n q).condDiff (j.1, w)
                    * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 *
                (jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                  + (jNormSq ((negDist n q).condDiff (j.1, w)
                      * ((negDist n q).condDiff (i.1, w)
                        * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                    + (jNormSq ((negDist n q).condDiff (i.1, w)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                      + (jNormSq ((negDist n q).condDiff (j.1, w)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                        + (jNormSq ((negDist n q).condDiff (j.1, w)
                            * ((negDist n q).condDiff i
                              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                          + jNormSq ((negDist n q).condDiff (i.1, w)
                              * ((negDist n q).condDiff j
                                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))))))) :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            oneEndColBlock_le hn h1 h2 (Finset.mem_erase.mp hw).1 hi hj f
    _ = 1105 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
            jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f))
        + (1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
              (jNormSq ((negDist n q).condDiff i
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff j
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
          + (1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
              (jNormSq ((negDist n q).condDiff (i.1, w)
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)
                + jNormSq ((negDist n q).condDiff (j.1, w)
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            + 221 / 2 / q.p ^ 2 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                     jNormSq ((negDist n q).condDiff (j.1, w)
                       * ((negDist n q).condDiff (i.1, w)
                         * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                  + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                       jNormSq ((negDist n q).condDiff (i.1, w)
                         * ((negDist n q).condDiff i
                           * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                     + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                          jNormSq ((negDist n q).condDiff (j.1, w)
                            * ((negDist n q).condDiff j
                              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                       + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                            jNormSq ((negDist n q).condDiff (j.1, w)
                              * ((negDist n q).condDiff i
                                * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                         + ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                             jNormSq ((negDist n q).condDiff (i.1, w)
                               * ((negDist n q).condDiff j
                                 * queryErr n q R (oeC5 hn v w i j) (u, v) f))))))))) :=
          sum3_lin (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
            1105 (1105 / q.p) (1105 / q.p) (221 / 2 / q.p ^ 2)
            (fun w i j => jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f))
            (fun w i j => jNormSq ((negDist n q).condDiff i
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
            (fun w i j => jNormSq ((negDist n q).condDiff j
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
            (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
            (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
            (fun w i j => jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
              * ((negDist n q).condDiff (i.1, w)
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
              * ((negDist n q).condDiff j
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
              * ((negDist n q).condDiff i
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
            (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
              * ((negDist n q).condDiff j
                * queryErr n q R (oeC5 hn v w i j) (u, v) f)))

end QuantumQueryProblems.FourCycle.Improved
