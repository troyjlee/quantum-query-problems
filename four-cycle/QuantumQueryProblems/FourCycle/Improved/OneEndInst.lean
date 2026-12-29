import QuantumQueryProblems.FourCycle.Improved.OneEndSum
import QuantumQueryProblems.FourCycle.Improved.ThruSum

/-!
# The one-endpoint class bounds, instantiated at the eight families (manuscript §8)

`OneEndSum.sum_oneEndRow_le` and `OneEndSum.sum_oneEndCol_le` regroup the sums of the squared
per-block discrepancies over the rectangles meeting exactly one endpoint of the queried slot
`e = (u, v)` onto the eleven family sums of the recorded slots. This file instantiates the
family theorems (`QueryBound.lean` for `B₀(q)`, `B₁(q)` and `P₂(q)`) at the eight one-endpoint
families of `OneEnd.lean`, giving the one-endpoint class bounds

  `∑_{C ∈ 𝓑} ‖g_C‖² ≤ oneEndK₁ n q R ‖f‖² + oneEndK₂ n q R · b ‖f‖∞²`

for both classes `𝓑 ∈ {oneEndRow u v, oneEndCol u v}`. The constants reuse the family
constants of `ThruSum.lean` (`b1qK₁`, `b1qK₂`, `p2qK₁`, `p2qK₂`): `1105 · 16pn³/R²` from the
order-zero part, `1105/p · 2n` from the first-difference parts and `221/2p² · 6n` from the
second-difference parts.

The row class: the order-zero and row-`u` first- and second-difference parts are family sums
at `T1(r)` for each of the at most `n` anchor rows `r ≠ u`; the row-`r` parts are reindexed
`(i, j) ↦ ((r, i.2), (r, j.2))` onto `T2(r)`; the four mixed second-difference parts are
reindexed onto `T3`/`T4` grouped by the spare column. The column class is the transpose.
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

/-- **Injective reparametrization of triple sums** (copy of the private lemma of
`OneEndSum.lean`). If `ψ, φ1, φ2` map the triple index set `s ▹ B ▹ S` injectively into
`s' ▹ B' ▹ S'` and the summands agree along the map, then the `G`-sum is at most the `F`-sum:
the target may drop, split or reuse indices. -/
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

/-- **Sums of uniformly bounded summands over few anchors**: if every `g x` is at most `K ≥ 0`
and `s` has at most `n` elements, then `∑ x ∈ s, g x ≤ n · K`. -/
private lemma const_sum_le {ι : Type} {s : Finset ι} {g : ι → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hcard : s.card ≤ n) (h : ∀ x ∈ s, g x ≤ K) :
    ∑ x ∈ s, g x ≤ (n : ℝ) * K := by
  calc ∑ x ∈ s, g x ≤ ∑ x ∈ s, K := Finset.sum_le_sum h
    _ = s.card * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hK

/-- Erasing one element of the full type leaves at most `n` elements. -/
private lemma card_erase_univ_le (u : Fin n) : (univ.erase u).card ≤ n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

/-- `rectOf` is symmetric in its two row arguments (the row analogue of `rectOf_comm`). -/
private lemma rectOf_row_comm (hn : 2 ≤ n) {u r b c : Fin n} (hu : u ≠ r) (hb : b ≠ c) :
    rectOf hn u r b c = rectOf hn r u b c := by
  have hrows : ({u, r} : Finset (Fin n)) = {r, u} := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [rectOf_eq hn hu hb, rectOf_eq hn (Ne.symm hu) hb]
  exact Rect.eq_of_rows_cols hrows rfl

/-- **Two-vertex admissibility form of `T1`** (both vertices are `inl u`). -/
private lemma oeT1_adm2 (hn : 2 ≤ n) (u v r : Fin n) (hr : u ≠ r) :
    ∀ i ∈ oeB1 u v, oeS1 u v i ⊆ star (Sum.inl u : Vert n)
      ∧ ∀ j ∈ oeS1 u v i, (Sum.inl u : Vert n) ∈ rectVerts (oeC1 hn u r i j)
        ∧ (Sum.inl u : Vert n) ∈ rectVerts (oeC1 hn u r i j) :=
  fun i hi => ⟨(oeT1_adm hn u v r hr i hi).1, fun j hj =>
    ⟨(oeT1_adm hn u v r hr i hi).2 j hj, (oeT1_adm hn u v r hr i hi).2 j hj⟩⟩

/-- **Two-vertex admissibility form of `T2`** (both vertices are `inl r`). -/
private lemma oeT2_adm2 (hn : 2 ≤ n) (u r : Fin n) (hr : u ≠ r) :
    ∀ i ∈ oeB2 r, oeS2 r i ⊆ star (Sum.inl r : Vert n)
      ∧ ∀ j ∈ oeS2 r i, (Sum.inl r : Vert n) ∈ rectVerts (oeC1 hn u r i j)
        ∧ (Sum.inl r : Vert n) ∈ rectVerts (oeC1 hn u r i j) :=
  fun i hi => ⟨(oeT2_adm hn u r hr i hi).1, fun j hj =>
    ⟨(oeT2_adm hn u r hr i hi).2 j hj, (oeT2_adm hn u r hr i hi).2 j hj⟩⟩

/-- **Two-vertex admissibility form of `T5`** (both vertices are `inr v`). -/
private lemma oeT5_adm2 (hn : 2 ≤ n) (u v w : Fin n) (hw : v ≠ w) :
    ∀ i ∈ oeB5 u v, oeS5 u v i ⊆ star (Sum.inr v : Vert n)
      ∧ ∀ j ∈ oeS5 u v i, (Sum.inr v : Vert n) ∈ rectVerts (oeC5 hn v w i j)
        ∧ (Sum.inr v : Vert n) ∈ rectVerts (oeC5 hn v w i j) :=
  fun i hi => ⟨(oeT5_adm hn u v w hw i hi).1, fun j hj =>
    ⟨(oeT5_adm hn u v w hw i hi).2 j hj, (oeT5_adm hn u v w hw i hi).2 j hj⟩⟩

/-- **Two-vertex admissibility form of `T6`** (both vertices are `inr w`). -/
private lemma oeT6_adm2 (hn : 2 ≤ n) (u v w : Fin n) (hw : v ≠ w) :
    ∀ i ∈ oeB6 w, oeS6 w i ⊆ star (Sum.inr w : Vert n)
      ∧ ∀ j ∈ oeS6 w i, (Sum.inr w : Vert n) ∈ rectVerts (oeC5 hn v w i j)
        ∧ (Sum.inr w : Vert n) ∈ rectVerts (oeC5 hn v w i j) :=
  fun i hi => ⟨(oeT6_adm hn u v w hw i hi).1, fun j hj =>
    ⟨(oeT6_adm hn u v w hw i hi).2 j hj, (oeT6_adm hn u v w hw i hi).2 j hj⟩⟩

/-! ## The one-endpoint class constants -/

/-- **The `K₁` coefficient of the one-endpoint class bounds**: the order-zero part
`1105 · 16pn³/R²` (the `B₀(q)` bound at `T1`/`T5` contracted by `n²` and summed over `n`
anchors), the first-difference parts `1105/p · 2n` (the joint `B₁(q)` bounds at `T1`/`T2`,
resp. `T5`/`T6`) and the second-difference parts `221/2p² · 6n` (the `P₂(q)` bounds at the
six pair templates). -/
noncomputable def oneEndK₁ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  1105 * ((n : ℝ) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2))
    + 1105 / q.p * ((n : ℝ) * (2 * b1qK₁ n q R))
    + 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₁ n q R))

/-- **The `K₂` coefficient of the one-endpoint class bounds** (`B₀(q)` contributes no error
term). -/
noncomputable def oneEndK₂ (n : ℕ) (q : Density) (R : ℝ) : ℝ :=
  1105 / q.p * ((n : ℝ) * (2 * b1qK₂ n q R))
    + 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₂ n q R))

/-- `oneEndK₁ ≥ 0` for `R ≥ 0`. -/
theorem oneEndK₁_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ oneEndK₁ n q R := by
  unfold oneEndK₁
  have hp : 0 ≤ q.p := q.pos.le
  have h1 := b1qK₁_nonneg n q R hR
  have h2 := p2qK₁_nonneg n q R hR
  positivity

/-- `oneEndK₂ ≥ 0` for `R ≥ 0`. -/
theorem oneEndK₂_nonneg (n : ℕ) (q : Density) (R : ℝ) (hR : 0 ≤ R) : 0 ≤ oneEndK₂ n q R := by
  unfold oneEndK₂
  have hp : 0 ≤ q.p := q.pos.le
  have h1 := b1qK₂_nonneg n q R hR
  have h2 := p2qK₂_nonneg n q R hR
  positivity

/-! ## The row class `𝓑_u` -/

/-- **The row-class bound at the family theorems** (manuscript §8, the class `𝓑_u`): under the
standing hypotheses, the sum of the squared per-block discrepancies over the rectangles through
the row endpoint `u` only obeys

  `∑_{C ∈ oneEndRow u v} ‖g_C‖² ≤ oneEndK₁ n q R ‖f‖² + oneEndK₂ n q R · b ‖f‖∞²`.

Route: `sum_oneEndRow_le` regroups the sum onto the eleven family sums; `B₀(q)` is applied at
`T1(r)` followed by the smoothed family sum, `B₁(q)` at `T1(r)` and (after the reparametrization
`(i, j) ↦ ((r, i.2), (r, j.2))`) at `T2(r)`, all summed over the at most `n` anchor rows; `P₂(q)`
is applied at `T1(r)`, `T2(r)` and — after reindexing by the spare column — at `T3` and `T4`,
again summed over at most `n` anchors. -/
theorem sum_oneEndRow_inst_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ oneEndK₁ n q R * jNormSq f + oneEndK₂ n q R * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  have hcardR : (univ.erase u).card ≤ n := card_erase_univ_le u
  have hcardC : (univ.erase v).card ≤ n := card_erase_univ_le v
  have hnnc2 : 0 ≤ 1105 / q.p := div_nonneg (by norm_num) q.pos.le
  have hnnc4 : 0 ≤ 221 / 2 / q.p ^ 2 := div_nonneg (by norm_num) (sq_nonneg q.p)
  have hnnB1 : 0 ≤ b1qK₁ n q R * jNormSq f
      + b1qK₂ n q R * b * (negDist n q).infNormSq f :=
    add_nonneg (mul_nonneg (b1qK₁_nonneg n q R hR0.le) (jNormSq_nonneg f))
      (mul_nonneg (mul_nonneg (b1qK₂_nonneg n q R hR0.le) hb0)
        ((negDist n q).infNormSq_nonneg f))
  have hnnP2 : 0 ≤ p2qK₁ n q R * jNormSq f
      + p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    add_nonneg (mul_nonneg (p2qK₁_nonneg n q R hR0.le) (jNormSq_nonneg f))
      (mul_nonneg (mul_nonneg (p2qK₂_nonneg n q R hR0.le) hb0)
        ((negDist n q).infNormSq_nonneg f))
  -- the regrouped row-class sum
  have hST := sum_oneEndRow_le (u := u) (v := v) (R := R) hn h1 h2 f
  -- B₀(q) at T1(r), contracted by the smoothed family sum
  have hX1 : 1105 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ 1105 * ((n : ℝ) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2)) * jNormSq f := by
    have hper : ∀ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f)
      ≤ 16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2 * jNormSq f := by
      intro r hr
      have h0 : ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f)
        ≤ 16 * q.p / R ^ 2 * ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq (rectSmooth n q R (oeC1 hn u r i j) f) :=
        sum_jNormSq_queryErr_family_le n q hR0 (u, v) f
      have hs : ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq (rectSmooth n q R (oeC1 hn u r i j) f)
        ≤ (n : ℝ) * (n : ℝ) * jNormSq f :=
        p2q_smooth_sum_le n q hR (oeB1_sub_star u v) (v := fun _ => Sum.inl u)
          (oeT1_adm2 hn u v r (Ne.symm ((Finset.mem_erase.mp hr).1))) f
      have hnn : 0 ≤ 16 * q.p / R ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg R)
      exact (h0.trans (mul_le_mul_of_nonneg_left hs hnn)).trans_eq (by ring)
    have hnn : 0 ≤ 16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2 * jNormSq f :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        q.pos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg R)) (jNormSq_nonneg f)
    exact (mul_le_mul_of_nonneg_left (const_sum_le hnn hcardR hper) (by norm_num)).trans_eq
      (by ring)
  -- B₁(q) at T1(r)
  have hX2 : 1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        (jNormSq ((negDist n q).condDiff i * queryErr n q R (oeC1 hn u r i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff j * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
    ≤ 1105 / q.p * ((n : ℝ) * b1qK₁ n q R) * jNormSq f
      + 1105 / q.p * ((n : ℝ) * b1qK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hper : ∀ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        (jNormSq ((negDist n q).condDiff i * queryErr n q R (oeC1 hn u r i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff j * queryErr n q R (oeC1 hn u r i j) (u, v) f))
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro r hr
      exact sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
        (oeB1_sub_star u v) (v := fun _ => Sum.inl u)
        (oeT1_adm2 hn u v r (Ne.symm ((Finset.mem_erase.mp hr).1))) (u, v)
        (oeB1_ne_e u v) (fun i _ => oeS1_ne_e u v i) f
    exact (mul_le_mul_of_nonneg_left (const_sum_le hnnB1 hcardR hper) hnnc2).trans_eq (by ring)
  -- B₁(q) at T2(r), after the reparametrization (i, j) ↦ ((r, i.2), (r, j.2))
  have hX3 : 1105 / q.p * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        (jNormSq ((negDist n q).condDiff (r, i.2) * queryErr n q R (oeC1 hn u r i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff (r, j.2) * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
    ≤ 1105 / q.p * ((n : ℝ) * b1qK₁ n q R) * jNormSq f
      + 1105 / q.p * ((n : ℝ) * b1qK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          (jNormSq ((negDist n q).condDiff (r, i.2) * queryErr n q R (oeC1 hn u r i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff (r, j.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ r ∈ univ.erase u, ∑ a ∈ oeB2 r, ∑ c ∈ oeS2 r a,
          (jNormSq ((negDist n q).condDiff a * queryErr n q R (oeC1 hn u r a c) (u, v) f)
            + jNormSq ((negDist n q).condDiff c * queryErr n q R (oeC1 hn u r a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff (r, j.2)
            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
        (univ.erase u) (fun r => oeB2 r) (fun r a => oeS2 r a)
        (fun r a c => jNormSq ((negDist n q).condDiff a
            * queryErr n q R (oeC1 hn u r a c) (u, v) f)
          + jNormSq ((negDist n q).condDiff c * queryErr n q R (oeC1 hn u r a c) (u, v) f))
        (fun r _ _ => r) (fun r i _ => (r, i.2)) (fun r _ j => (r, j.2)) ?_ ?_ ?_ ?_
      · intro r a c
        exact add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)
      · intro r _ i _ j _
        rfl
      · intro r hr i hi j hj
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨hr, (mem_oeB2 r).mpr rfl, (mem_oeS2 r (r, i.2)).mpr ⟨rfl, hji⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi1₂ : i₂.1 = u := ((mem_oeB1 u v).mp hi₂).1
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj1₂ : j₂.1 = u := ((mem_oeS1 u v i₂).mp hj₂).1
        simp only [Prod.mk.injEq] at e2 e3
        exact ⟨e1, Prod.ext (hi1.trans hi1₂.symm) e2.2, Prod.ext (hj1.trans hj1₂.symm) e3.2⟩
    have hper : ∀ r ∈ univ.erase u, ∑ a ∈ oeB2 r, ∑ c ∈ oeS2 r a,
        (jNormSq ((negDist n q).condDiff a * queryErr n q R (oeC1 hn u r a c) (u, v) f)
          + jNormSq ((negDist n q).condDiff c * queryErr n q R (oeC1 hn u r a c) (u, v) f))
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro r hr
      exact sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
        (oeB2_sub_star r) (v := fun _ => Sum.inl r)
        (oeT2_adm2 hn u r (Ne.symm ((Finset.mem_erase.mp hr).1))) (u, v)
        (oeT2_ne_e u v r ((Finset.mem_erase.mp hr).1))
        (fun a _ => oeT2_ne_e' u v r ((Finset.mem_erase.mp hr).1) a) f
    exact le_trans (mul_le_mul_of_nonneg_left (hre.trans (const_sum_le hnnB1 hcardR hper)) hnnc2)
      (le_of_eq (by ring))
  -- P₂(q) at T1(r)
  have hX4 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro r hr
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB1_sub_star u v) (v := fun _ => Sum.inl u)
        (oeT1_adm2 hn u v r (Ne.symm ((Finset.mem_erase.mp hr).1))) (oeT1_ne u v) (u, v)
        (oeB1_ne_e u v) (fun i _ => oeS1_ne_e u v i) f
    exact (const_sum_le hnnP2 hcardR hper).trans_eq (by ring)
  -- P₂(q) at T2(r), after the reparametrization (i, j) ↦ ((r, i.2), (r, j.2))
  have hX5 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff (r, i.2)
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff (r, i.2)
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ r ∈ univ.erase u, ∑ a ∈ oeB2 r, ∑ c ∈ oeS2 r a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC1 hn u r a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
            * ((negDist n q).condDiff (r, i.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
        (univ.erase u) (fun r => oeB2 r) (fun r a => oeS2 r a)
        (fun r a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC1 hn u r a c) (u, v) f)))
        (fun r _ _ => r) (fun r i _ => (r, i.2)) (fun r _ j => (r, j.2)) ?_ ?_ ?_ ?_
      · intro r a c
        exact jNormSq_nonneg _
      · intro r _ i _ j _
        rfl
      · intro r hr i hi j hj
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨hr, (mem_oeB2 r).mpr rfl, (mem_oeS2 r (r, i.2)).mpr ⟨rfl, hji⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi1₂ : i₂.1 = u := ((mem_oeB1 u v).mp hi₂).1
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj1₂ : j₂.1 = u := ((mem_oeS1 u v i₂).mp hj₂).1
        simp only [Prod.mk.injEq] at e2 e3
        exact ⟨e1, Prod.ext (hi1.trans hi1₂.symm) e2.2, Prod.ext (hj1.trans hj1₂.symm) e3.2⟩
    have hper : ∀ r ∈ univ.erase u, ∑ a ∈ oeB2 r, ∑ c ∈ oeS2 r a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC1 hn u r a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro r hr
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB2_sub_star r) (v := fun _ => Sum.inl r)
        (oeT2_adm2 hn u r (Ne.symm ((Finset.mem_erase.mp hr).1))) (oeT2_ne r) (u, v)
        (oeT2_ne_e u v r ((Finset.mem_erase.mp hr).1))
        (fun a _ => oeT2_ne_e' u v r ((Finset.mem_erase.mp hr).1) a) f
    exact (hre.trans (const_sum_le hnnP2 hcardR hper)).trans_eq (by ring)
  -- P₂(q) at T3, the pair ((r, i.2), i) reindexed by the spare column j.2
  have hX6 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS3 u v a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC3 hn u x a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
            * ((negDist n q).condDiff i * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
        (univ.erase v) (fun x => oeB3 u v x) (fun _ a => oeS3 u v a)
        (fun x a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC3 hn u x a c) (u, v) f)))
        (fun _ _ j => j.2) (fun _ i _ => i) (fun r i _ => (r, i.2)) ?_ ?_ ?_ ?_
      · intro x a c
        exact jNormSq_nonneg _
      · intro r hr i hi j hj
        have hu : u ≠ r := Ne.symm ((Finset.mem_erase.mp hr).1)
        have hij : i.2 ≠ j.2 := fun h => ((mem_oeS1 u v i).mp hj).2.2 h.symm
        have hC : oeC1 hn u r i j = rectOf hn u r j.2 i.2 := rectOf_comm hn hu hij
        change jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
          = jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
              * queryErr n q R (oeC3 hn u j.2 i (r, i.2)) (u, v) f))
        rw [hC]
        rfl
      · intro r hr i hi j hj
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi2 : i.2 ≠ v := ((mem_oeB1 u v).mp hi).2
        have hj2 : j.2 ≠ v := ((mem_oeS1 u v i).mp hj).2.1
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩,
          (mem_oeB3 u v j.2).mpr ⟨hi1, hi2, Ne.symm hji⟩,
          (mem_oeS3 u v i).mpr ⟨(Finset.mem_erase.mp hr).1, rfl⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj1₂ : j₂.1 = u := ((mem_oeS1 u v i₂).mp hj₂).1
        have hi : i = i₂ := e2
        exact ⟨congrArg Prod.fst e3, hi, Prod.ext (hj1.trans hj1₂.symm) e1⟩
    have hper : ∀ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS3 u v a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC3 hn u x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB3_sub_star u v x) (v := fun a => Sum.inr a.2) (oeT3_adm hn u v x)
        (oeT3_ne u v x) (u, v) (oeB3_ne_e u v x) (fun a _ => oeS3_ne_e u v a) f
    exact (hre.trans (const_sum_le hnnP2 hcardC hper)).trans_eq (by ring)
  -- P₂(q) at T3, the pair ((r, j.2), j) reindexed by the spare column i.2
  have hX7 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff j
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff j
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS3 u v a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC3 hn u x a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
            * ((negDist n q).condDiff j * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
        (univ.erase v) (fun x => oeB3 u v x) (fun _ a => oeS3 u v a)
        (fun x a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC3 hn u x a c) (u, v) f)))
        (fun _ i _ => i.2) (fun _ _ j => j) (fun r _ j => (r, j.2)) ?_ ?_ ?_ ?_
      · intro x a c
        exact jNormSq_nonneg _
      · intro r _ i _ j _
        rfl
      · intro r hr i hi j hj
        have hi2 : i.2 ≠ v := ((mem_oeB1 u v).mp hi).2
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj2 : j.2 ≠ v := ((mem_oeS1 u v i).mp hj).2.1
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩,
          (mem_oeB3 u v i.2).mpr ⟨hj1, hj2, hji⟩,
          (mem_oeS3 u v j).mpr ⟨(Finset.mem_erase.mp hr).1, rfl⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi1₂ : i₂.1 = u := ((mem_oeB1 u v).mp hi₂).1
        have hj : j = j₂ := e2
        exact ⟨congrArg Prod.fst e3, Prod.ext (hi1.trans hi1₂.symm) e1, hj⟩
    have hper : ∀ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS3 u v a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC3 hn u x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB3_sub_star u v x) (v := fun a => Sum.inr a.2) (oeT3_adm hn u v x)
        (oeT3_ne u v x) (u, v) (oeB3_ne_e u v x) (fun a _ => oeS3_ne_e u v a) f
    exact (hre.trans (const_sum_le hnnP2 hcardC hper)).trans_eq (by ring)
  -- P₂(q) at T4, the pair ((r, j.2), i) reindexed by the spare column j.2
  have hX8 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff i
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff i
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS4 u x a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC4 hn u x a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, j.2)
            * ((negDist n q).condDiff i * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
        (univ.erase v) (fun x => oeB3 u v x) (fun x a => oeS4 u x a)
        (fun x a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC4 hn u x a c) (u, v) f)))
        (fun _ _ j => j.2) (fun _ i _ => i) (fun r _ j => (r, j.2)) ?_ ?_ ?_ ?_
      · intro x a c
        exact jNormSq_nonneg _
      · intro r _ i _ j _
        rfl
      · intro r hr i hi j hj
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi2 : i.2 ≠ v := ((mem_oeB1 u v).mp hi).2
        have hj2 : j.2 ≠ v := ((mem_oeS1 u v i).mp hj).2.1
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩,
          (mem_oeB3 u v j.2).mpr ⟨hi1, hi2, Ne.symm hji⟩,
          (mem_oeS4 u j.2 i).mpr ⟨(Finset.mem_erase.mp hr).1, rfl⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj1₂ : j₂.1 = u := ((mem_oeS1 u v i₂).mp hj₂).1
        have hi : i = i₂ := e2
        exact ⟨congrArg Prod.fst e3, hi, Prod.ext (hj1.trans hj1₂.symm) e1⟩
    have hper : ∀ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS4 u x a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC4 hn u x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB3_sub_star u v x) (v := fun _ => Sum.inr x) (oeT4_adm hn u v x)
        (oeT4_ne u v x) (u, v) (oeB3_ne_e u v x) (fun a _ => oeS4_ne_e u v x a) f
    exact (hre.trans (const_sum_le hnnP2 hcardC hper)).trans_eq (by ring)
  -- P₂(q) at T4, the pair ((r, i.2), j) reindexed by the spare column i.2
  have hX9 : ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
        jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
            * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS4 u x a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC4 hn u x a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase u) (fun _ => oeB1 u v) (fun _ i => oeS1 u v i)
        (fun r i j => jNormSq ((negDist n q).condDiff (r, i.2)
            * ((negDist n q).condDiff j * queryErr n q R (oeC1 hn u r i j) (u, v) f)))
        (univ.erase v) (fun x => oeB3 u v x) (fun x a => oeS4 u x a)
        (fun x a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC4 hn u x a c) (u, v) f)))
        (fun _ i _ => i.2) (fun _ _ j => j) (fun r i _ => (r, i.2)) ?_ ?_ ?_ ?_
      · intro x a c
        exact jNormSq_nonneg _
      · intro r hr i hi j hj
        have hu : u ≠ r := Ne.symm ((Finset.mem_erase.mp hr).1)
        have hij : i.2 ≠ j.2 := fun h => ((mem_oeS1 u v i).mp hj).2.2 h.symm
        have hC : oeC1 hn u r i j = rectOf hn u r j.2 i.2 := rectOf_comm hn hu hij
        change jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
          = jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
              * queryErr n q R (oeC4 hn u i.2 j (r, i.2)) (u, v) f))
        rw [hC]
        rfl
      · intro r hr i hi j hj
        have hi2 : i.2 ≠ v := ((mem_oeB1 u v).mp hi).2
        have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
        have hj2 : j.2 ≠ v := ((mem_oeS1 u v i).mp hj).2.1
        have hji : j.2 ≠ i.2 := ((mem_oeS1 u v i).mp hj).2.2
        exact ⟨Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩,
          (mem_oeB3 u v i.2).mpr ⟨hj1, hj2, hji⟩,
          (mem_oeS4 u i.2 j).mpr ⟨(Finset.mem_erase.mp hr).1, rfl⟩⟩
      · intro r hr i hi j hj r₂ hr₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
        have hi1₂ : i₂.1 = u := ((mem_oeB1 u v).mp hi₂).1
        have hj : j = j₂ := e2
        exact ⟨congrArg Prod.fst e3, Prod.ext (hi1.trans hi1₂.symm) e1, hj⟩
    have hper : ∀ x ∈ univ.erase v, ∑ a ∈ oeB3 u v x, ∑ c ∈ oeS4 u x a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC4 hn u x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB3_sub_star u v x) (v := fun _ => Sum.inr x) (oeT4_adm hn u v x)
        (oeT4_ne u v x) (u, v) (oeB3_ne_e u v x) (fun a _ => oeS4_ne_e u v x a) f
    exact (hre.trans (const_sum_le hnnP2 hcardC hper)).trans_eq (by ring)
  -- the six second-difference parts
  have hSix : (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff (r, i.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
          + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
                * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff j
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f))
              + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                  jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff i
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                + ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                    jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f)))))))
    ≤ 6 * (n : ℝ) * p2qK₁ n q R * jNormSq f
      + 6 * (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    (add_le_add hX4 (add_le_add hX5 (add_le_add hX6 (add_le_add hX7
      (add_le_add hX8 hX9))))).trans_eq (by ring)
  have hC : 221 / 2 / q.p ^ 2 * (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
          jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
            * queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
            jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff (r, i.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
          + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
              jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff i
                * queryErr n q R (oeC1 hn u r i j) (u, v) f))
            + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff j
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f))
              + (∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                  jNormSq ((negDist n q).condDiff (r, j.2) * ((negDist n q).condDiff i
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                + ∑ r ∈ univ.erase u, ∑ i ∈ oeB1 u v, ∑ j ∈ oeS1 u v i,
                    jNormSq ((negDist n q).condDiff (r, i.2) * ((negDist n q).condDiff j
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f)))))))
    ≤ 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₁ n q R)) * jNormSq f
      + 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₂ n q R)) * b * (negDist n q).infNormSq f :=
    (mul_le_mul_of_nonneg_left hSix hnnc4).trans_eq (by ring)
  -- assembly
  refine hST.trans ((add_le_add hX1 (add_le_add hX2 (add_le_add hX3 hC))).trans
    (le_of_eq ?_))
  unfold oneEndK₁ oneEndK₂
  ring

/-! ## The mixed-part reparametrizations of the column class -/

/-- **Reparametrization of the mixed part `(i.1, w) · i` onto `T7`** (the column analogue of the
`T3` reindexing of the row class): grouping by the spare row `j.1`, the pair `((i.1, w), i)` is
the `T7` pair `(c, a)` at the anchor `x = j.1`, the rectangle's two rows being swapped. -/
private lemma colRe_T7a {R : ℝ} (hn : 2 ≤ n) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS7 u v a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC7 hn v x a c) (u, v) f)) := by
  refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
    (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
        * ((negDist n q).condDiff i * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    (univ.erase u) (fun x => oeB7 u v x) (fun _ a => oeS7 u v a)
    (fun x a c => jNormSq ((negDist n q).condDiff c
        * ((negDist n q).condDiff a * queryErr n q R (oeC7 hn v x a c) (u, v) f)))
    (fun _ _ j => j.1) (fun _ i _ => i) (fun w i _ => (i.1, w)) ?_ ?_ ?_ ?_
  · intro x a c
    exact jNormSq_nonneg _
  · intro w hw i hi j hj
    have hij : i.1 ≠ j.1 := fun h => ((mem_oeS5 u v i).mp hj).2.2 h.symm
    have hvw : v ≠ w := Ne.symm ((Finset.mem_erase.mp hw).1)
    have hC : oeC5 hn v w i j = rectOf hn j.1 i.1 v w := rectOf_row_comm hn hij hvw
    change jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
      = jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC7 hn v j.1 i (i.1, w)) (u, v) f))
    rw [hC]
    rfl
  · intro w hw i hi j hj
    have hi1 : i.1 ≠ u := ((mem_oeB5 u v).mp hi).1
    have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
    have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    exact ⟨Finset.mem_erase.mpr ⟨((mem_oeS5 u v i).mp hj).1, Finset.mem_univ _⟩,
      (mem_oeB7 u v j.1).mpr ⟨hi1, hi2, Ne.symm hji⟩,
      (mem_oeS7 u v i).mpr ⟨rfl, hwv⟩⟩
  · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
    have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
    have hj2₂ : j₂.2 = v := ((mem_oeS5 u v i₂).mp hj₂).2.1
    simp only [Prod.mk.injEq] at e3
    exact ⟨e3.2, e2, Prod.ext e1 (hj2.trans hj2₂.symm)⟩

/-- **Reparametrization of the mixed part `(j.1, w) · j` onto `T7`**: grouping by the spare row
`i.1`, the pair `((j.1, w), j)` is the `T7` pair `(c, a)` at the anchor `x = i.1`. -/
private lemma colRe_T7b {R : ℝ} (hn : 2 ≤ n) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS7 u v a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC7 hn v x a c) (u, v) f)) := by
  refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
    (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
        * ((negDist n q).condDiff j * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    (univ.erase u) (fun x => oeB7 u v x) (fun _ a => oeS7 u v a)
    (fun x a c => jNormSq ((negDist n q).condDiff c
        * ((negDist n q).condDiff a * queryErr n q R (oeC7 hn v x a c) (u, v) f)))
    (fun _ i _ => i.1) (fun _ _ j => j) (fun w _ j => (j.1, w)) ?_ ?_ ?_ ?_
  · intro x a c
    exact jNormSq_nonneg _
  · intro w _ i _ j _
    rfl
  · intro w hw i hi j hj
    have hi1 : i.1 ≠ u := ((mem_oeB5 u v).mp hi).1
    have hj1 : j.1 ≠ u := ((mem_oeS5 u v i).mp hj).1
    have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
    have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    exact ⟨Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩,
      (mem_oeB7 u v i.1).mpr ⟨hj1, hj2, hji⟩,
      (mem_oeS7 u v j).mpr ⟨rfl, hwv⟩⟩
  · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
    have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
    have hi2₂ : i₂.2 = v := ((mem_oeB5 u v).mp hi₂).2
    simp only [Prod.mk.injEq] at e3
    exact ⟨e3.2, Prod.ext e1 (hi2.trans hi2₂.symm), e2⟩

/-- **Reparametrization of the mixed part `(j.1, w) · i` onto `T8`**: grouping by the spare row
`j.1`, the pair `((j.1, w), i)` is the `T8` pair `(c, a)` at the anchor `x = j.1`. -/
private lemma colRe_T8a {R : ℝ} (hn : 2 ≤ n) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS8 v x a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC8 hn v x a c) (u, v) f)) := by
  refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
    (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
        * ((negDist n q).condDiff i * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    (univ.erase u) (fun x => oeB7 u v x) (fun x a => oeS8 v x a)
    (fun x a c => jNormSq ((negDist n q).condDiff c
        * ((negDist n q).condDiff a * queryErr n q R (oeC8 hn v x a c) (u, v) f)))
    (fun _ _ j => j.1) (fun _ i _ => i) (fun w _ j => (j.1, w)) ?_ ?_ ?_ ?_
  · intro x a c
    exact jNormSq_nonneg _
  · intro w hw i hi j hj
    have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
    have hC : oeC5 hn v w i j = oeC8 hn v j.1 i (j.1, w) := by
      unfold oeC5 oeC8
      rw [← hi2]
    change jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
      = jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC8 hn v j.1 i (j.1, w)) (u, v) f))
    rw [hC]
  · intro w hw i hi j hj
    have hi1 : i.1 ≠ u := ((mem_oeB5 u v).mp hi).1
    have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
    have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    exact ⟨Finset.mem_erase.mpr ⟨((mem_oeS5 u v i).mp hj).1, Finset.mem_univ _⟩,
      (mem_oeB7 u v j.1).mpr ⟨hi1, hi2, Ne.symm hji⟩,
      (mem_oeS8 v j.1 i).mpr ⟨hwv, rfl⟩⟩
  · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
    have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
    have hj2₂ : j₂.2 = v := ((mem_oeS5 u v i₂).mp hj₂).2.1
    simp only [Prod.mk.injEq] at e3
    exact ⟨e3.2, e2, Prod.ext e1 (hj2.trans hj2₂.symm)⟩

/-- **Reparametrization of the mixed part `(i.1, w) · j` onto `T8`**: grouping by the spare row
`i.1`, the pair `((i.1, w), j)` is the `T8` pair `(c, a)` at the anchor `x = i.1`, the
rectangle's two rows being swapped. -/
private lemma colRe_T8b {R : ℝ} (hn : 2 ≤ n) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS8 v x a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC8 hn v x a c) (u, v) f)) := by
  refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
    (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
        * ((negDist n q).condDiff j * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    (univ.erase u) (fun x => oeB7 u v x) (fun x a => oeS8 v x a)
    (fun x a c => jNormSq ((negDist n q).condDiff c
        * ((negDist n q).condDiff a * queryErr n q R (oeC8 hn v x a c) (u, v) f)))
    (fun _ i _ => i.1) (fun _ _ j => j) (fun w i _ => (i.1, w)) ?_ ?_ ?_ ?_
  · intro x a c
    exact jNormSq_nonneg _
  · intro w hw i hi j hj
    have hij : i.1 ≠ j.1 := fun h => ((mem_oeS5 u v i).mp hj).2.2 h.symm
    have hvw : v ≠ w := Ne.symm ((Finset.mem_erase.mp hw).1)
    have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
    have hC : oeC5 hn v w i j = oeC8 hn v i.1 j (i.1, w) := by
      unfold oeC5 oeC8
      rw [hj2, rectOf_row_comm hn hij hvw]
    change jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
      = jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC8 hn v i.1 j (i.1, w)) (u, v) f))
    rw [hC]
  · intro w hw i hi j hj
    have hi1 : i.1 ≠ u := ((mem_oeB5 u v).mp hi).1
    have hj1 : j.1 ≠ u := ((mem_oeS5 u v i).mp hj).1
    have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
    have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    exact ⟨Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩,
      (mem_oeB7 u v i.1).mpr ⟨hj1, hj2, hji⟩,
      (mem_oeS8 v i.1 j).mpr ⟨hwv, rfl⟩⟩
  · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
    have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
    have hi2₂ : i₂.2 = v := ((mem_oeB5 u v).mp hi₂).2
    simp only [Prod.mk.injEq] at e3
    exact ⟨e3.2, Prod.ext e1 (hi2.trans hi2₂.symm), e2⟩

/-! ## The column class `𝓑_v` -/

/-- **The column-class bound at the family theorems** (manuscript §8, the class `𝓑_v`): the
transpose of `sum_oneEndRow_inst_le`. Under the standing hypotheses, the sum of the squared
per-block discrepancies over the rectangles meeting only the column endpoint `v` of the queried
slot `e = (u, v)` obeys

  `∑_{C ∈ oneEndCol u v} ‖g_C‖² ≤ oneEndK₁ n q R ‖f‖² + oneEndK₂ n q R · b ‖f‖∞²`.

Route: `sum_oneEndCol_le` regroups the sum onto the eleven family sums; `B₀(q)` is applied at
`T5(w)` followed by the smoothed family sum, `B₁(q)` at `T5(w)` and (after the reparametrization
`(i, j) ↦ ((i.1, w), (j.1, w))`) at `T6(w)`, all summed over the at most `n` anchor columns `w`;
`P₂(q)` is applied at `T5(w)`, `T6(w)` and — after reindexing by the spare row — at `T7` and
`T8`, again summed over at most `n` anchors. -/
theorem sum_oneEndCol_inst_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u v : Fin n}
    (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ oneEndK₁ n q R * jNormSq f + oneEndK₂ n q R * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2 : 8 ≤ R ^ 2 := le_trans (by norm_num : (8 : ℝ) ≤ 96) hR96
  have hcardR : (univ.erase u).card ≤ n := card_erase_univ_le u
  have hcardC : (univ.erase v).card ≤ n := card_erase_univ_le v
  have hnnc2 : 0 ≤ 1105 / q.p := div_nonneg (by norm_num) q.pos.le
  have hnnc4 : 0 ≤ 221 / 2 / q.p ^ 2 := div_nonneg (by norm_num) (sq_nonneg q.p)
  have hnnB1 : 0 ≤ b1qK₁ n q R * jNormSq f
      + b1qK₂ n q R * b * (negDist n q).infNormSq f :=
    add_nonneg (mul_nonneg (b1qK₁_nonneg n q R hR0.le) (jNormSq_nonneg f))
      (mul_nonneg (mul_nonneg (b1qK₂_nonneg n q R hR0.le) hb0)
        ((negDist n q).infNormSq_nonneg f))
  have hnnP2 : 0 ≤ p2qK₁ n q R * jNormSq f
      + p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    add_nonneg (mul_nonneg (p2qK₁_nonneg n q R hR0.le) (jNormSq_nonneg f))
      (mul_nonneg (mul_nonneg (p2qK₂_nonneg n q R hR0.le) hb0)
        ((negDist n q).infNormSq_nonneg f))
  -- the regrouped column-class sum
  have hST := sum_oneEndCol_le (u := u) (v := v) (R := R) hn h1 h2 f
  -- B₀(q) at T5(w), contracted by the smoothed family sum
  have hY1 : 1105 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ 1105 * ((n : ℝ) * (16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2)) * jNormSq f := by
    have hper : ∀ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f)
      ≤ 16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2 * jNormSq f := by
      intro w hw
      have h0 : ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f)
        ≤ 16 * q.p / R ^ 2 * ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
            jNormSq (rectSmooth n q R (oeC5 hn v w i j) f) :=
        sum_jNormSq_queryErr_family_le n q hR0 (u, v) f
      have hs : ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          jNormSq (rectSmooth n q R (oeC5 hn v w i j) f)
        ≤ (n : ℝ) * (n : ℝ) * jNormSq f :=
        p2q_smooth_sum_le n q hR (oeB5_sub_star u v) (v := fun _ => Sum.inr v)
          (oeT5_adm2 hn u v w (Ne.symm ((Finset.mem_erase.mp hw).1))) f
      have hnn : 0 ≤ 16 * q.p / R ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg R)
      exact (h0.trans (mul_le_mul_of_nonneg_left hs hnn)).trans_eq (by ring)
    have hnn : 0 ≤ 16 * q.p * (n : ℝ) * (n : ℝ) / R ^ 2 * jNormSq f :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        q.pos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg R)) (jNormSq_nonneg f)
    exact (mul_le_mul_of_nonneg_left (const_sum_le hnn hcardC hper) (by norm_num)).trans_eq
      (by ring)
  -- B₁(q) at T5(w)
  have hY2 : 1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        (jNormSq ((negDist n q).condDiff i * queryErr n q R (oeC5 hn v w i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff j * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    ≤ 1105 / q.p * ((n : ℝ) * b1qK₁ n q R) * jNormSq f
      + 1105 / q.p * ((n : ℝ) * b1qK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hper : ∀ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        (jNormSq ((negDist n q).condDiff i * queryErr n q R (oeC5 hn v w i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff j * queryErr n q R (oeC5 hn v w i j) (u, v) f))
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro w hw
      exact sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
        (oeB5_sub_star u v) (v := fun _ => Sum.inr v)
        (oeT5_adm2 hn u v w (Ne.symm ((Finset.mem_erase.mp hw).1))) (u, v)
        (oeT5_ne_e u v) (fun i _ => oeS5_ne_e u v i) f
    exact (mul_le_mul_of_nonneg_left (const_sum_le hnnB1 hcardC hper) hnnc2).trans_eq (by ring)
  -- B₁(q) at T6(w), after the reparametrization (i, j) ↦ ((i.1, w), (j.1, w))
  have hY3 : 1105 / q.p * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        (jNormSq ((negDist n q).condDiff (i.1, w)
            * queryErr n q R (oeC5 hn v w i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff (j.1, w)
            * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
    ≤ 1105 / q.p * ((n : ℝ) * b1qK₁ n q R) * jNormSq f
      + 1105 / q.p * ((n : ℝ) * b1qK₂ n q R) * b * (negDist n q).infNormSq f := by
    have hre : (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          (jNormSq ((negDist n q).condDiff (i.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff (j.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ w ∈ univ.erase v, ∑ a ∈ oeB6 w, ∑ c ∈ oeS6 w a,
          (jNormSq ((negDist n q).condDiff a
              * queryErr n q R (oeC5 hn v w a c) (u, v) f)
            + jNormSq ((negDist n q).condDiff c
              * queryErr n q R (oeC5 hn v w a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
        (fun w i j => jNormSq ((negDist n q).condDiff (i.1, w)
            * queryErr n q R (oeC5 hn v w i j) (u, v) f)
          + jNormSq ((negDist n q).condDiff (j.1, w)
            * queryErr n q R (oeC5 hn v w i j) (u, v) f))
        (univ.erase v) (fun w => oeB6 w) (fun w a => oeS6 w a)
        (fun w a c => jNormSq ((negDist n q).condDiff a
            * queryErr n q R (oeC5 hn v w a c) (u, v) f)
          + jNormSq ((negDist n q).condDiff c
            * queryErr n q R (oeC5 hn v w a c) (u, v) f))
        (fun w _ _ => w) (fun w i _ => (i.1, w)) (fun w _ j => (j.1, w)) ?_ ?_ ?_ ?_
      · intro w a c
        exact add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)
      · intro w _ i _ j _
        rfl
      · intro w hw i hi j hj
        have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
        exact ⟨hw, (mem_oeB6 w).mpr rfl, (mem_oeS6 w (i.1, w)).mpr ⟨rfl, hji⟩⟩
      · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
        have hi2₂ : i₂.2 = v := ((mem_oeB5 u v).mp hi₂).2
        have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
        have hj2₂ : j₂.2 = v := ((mem_oeS5 u v i₂).mp hj₂).2.1
        simp only [Prod.mk.injEq] at e2 e3
        exact ⟨e1, Prod.ext e2.1 (hi2.trans hi2₂.symm), Prod.ext e3.1 (hj2.trans hj2₂.symm)⟩
    have hper : ∀ w ∈ univ.erase v, ∑ a ∈ oeB6 w, ∑ c ∈ oeS6 w a,
        (jNormSq ((negDist n q).condDiff a
            * queryErr n q R (oeC5 hn v w a c) (u, v) f)
          + jNormSq ((negDist n q).condDiff c
            * queryErr n q R (oeC5 hn v w a c) (u, v) f))
      ≤ b1qK₁ n q R * jNormSq f + b1qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro w hw
      exact sum_jNormSq_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR2
        (oeB6_sub_star w) (v := fun _ => Sum.inr w)
        (oeT6_adm2 hn u v w (Ne.symm ((Finset.mem_erase.mp hw).1))) (u, v)
        (oeT6_ne_e u v w ((Finset.mem_erase.mp hw).1))
        (fun a _ => oeT6_ne_e' u v w ((Finset.mem_erase.mp hw).1) a) f
    exact le_trans (mul_le_mul_of_nonneg_left (hre.trans (const_sum_le hnnB1 hcardC hper)) hnnc2)
      (le_of_eq (by ring))
  -- P₂(q) at T5(w)
  have hY4 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro w hw
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB5_sub_star u v) (v := fun _ => Sum.inr v)
        (oeT5_adm2 hn u v w (Ne.symm ((Finset.mem_erase.mp hw).1))) (oeT5_ne u v) (u, v)
        (oeT5_ne_e u v) (fun i _ => oeS5_ne_e u v i) f
    exact (const_sum_le hnnP2 hcardC hper).trans_eq (by ring)
  -- P₂(q) at T6(w), after the reparametrization (i, j) ↦ ((i.1, w), (j.1, w))
  have hY5 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff (i.1, w)
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hre : (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
          jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff (i.1, w)
            * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
      ≤ ∑ w ∈ univ.erase v, ∑ a ∈ oeB6 w, ∑ c ∈ oeS6 w a,
          jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
            * queryErr n q R (oeC5 hn v w a c) (u, v) f)) := by
      refine sum3_reparam_le (univ.erase v) (fun _ => oeB5 u v) (fun _ i => oeS5 u v i)
        (fun w i j => jNormSq ((negDist n q).condDiff (j.1, w)
            * ((negDist n q).condDiff (i.1, w) * queryErr n q R (oeC5 hn v w i j) (u, v) f)))
        (univ.erase v) (fun w => oeB6 w) (fun w a => oeS6 w a)
        (fun w a c => jNormSq ((negDist n q).condDiff c
            * ((negDist n q).condDiff a * queryErr n q R (oeC5 hn v w a c) (u, v) f)))
        (fun w _ _ => w) (fun w i _ => (i.1, w)) (fun w _ j => (j.1, w)) ?_ ?_ ?_ ?_
      · intro w a c
        exact jNormSq_nonneg _
      · intro w _ i _ j _
        rfl
      · intro w hw i hi j hj
        have hji : j.1 ≠ i.1 := ((mem_oeS5 u v i).mp hj).2.2
        exact ⟨hw, (mem_oeB6 w).mpr rfl, (mem_oeS6 w (i.1, w)).mpr ⟨rfl, hji⟩⟩
      · intro w hw i hi j hj w₂ hw₂ i₂ hi₂ j₂ hj₂ e1 e2 e3
        have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
        have hi2₂ : i₂.2 = v := ((mem_oeB5 u v).mp hi₂).2
        have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
        have hj2₂ : j₂.2 = v := ((mem_oeS5 u v i₂).mp hj₂).2.1
        simp only [Prod.mk.injEq] at e2 e3
        exact ⟨e1, Prod.ext e2.1 (hi2.trans hi2₂.symm), Prod.ext e3.1 (hj2.trans hj2₂.symm)⟩
    have hper : ∀ w ∈ univ.erase v, ∑ a ∈ oeB6 w, ∑ c ∈ oeS6 w a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC5 hn v w a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro w hw
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB6_sub_star w) (v := fun _ => Sum.inr w)
        (oeT6_adm2 hn u v w (Ne.symm ((Finset.mem_erase.mp hw).1))) (oeT6_ne w) (u, v)
        (oeT6_ne_e u v w ((Finset.mem_erase.mp hw).1))
        (fun a _ => oeT6_ne_e' u v w ((Finset.mem_erase.mp hw).1) a) f
    exact (hre.trans (const_sum_le hnnP2 hcardC hper)).trans_eq (by ring)
  -- P₂(q) at T7, the pair ((i.1, w), i) reindexed by the spare row j.1
  have hY6 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS7 u v a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC7 hn v x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB7_sub_star u v x) (v := fun a => Sum.inl a.1) (oeT7_adm hn u v x)
        (oeT7_ne u v x) (u, v) (oeB7_ne_e u v x) (fun a _ => oeS7_ne_e u v a) f
    exact ((colRe_T7a (R := R) (u := u) (v := v) hn f).trans
      (const_sum_le hnnP2 hcardR hper)).trans_eq (by ring)
  -- P₂(q) at T7, the pair ((j.1, w), j) reindexed by the spare row i.1
  have hY7 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS7 u v a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC7 hn v x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB7_sub_star u v x) (v := fun a => Sum.inl a.1) (oeT7_adm hn u v x)
        (oeT7_ne u v x) (u, v) (oeB7_ne_e u v x) (fun a _ => oeS7_ne_e u v a) f
    exact ((colRe_T7b (R := R) (u := u) (v := v) hn f).trans
      (const_sum_le hnnP2 hcardR hper)).trans_eq (by ring)
  -- P₂(q) at T8, the pair ((j.1, w), i) reindexed by the spare row j.1
  have hY8 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS8 v x a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC8 hn v x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB7_sub_star u v x) (v := fun _ => Sum.inl x) (oeT8_adm hn u v x)
        (oeT8_ne u v x) (u, v) (oeB7_ne_e u v x) (fun a _ => oeS8_ne_e u v x a) f
    exact ((colRe_T8a (R := R) (u := u) (v := v) hn f).trans
      (const_sum_le hnnP2 hcardR hper)).trans_eq (by ring)
  -- P₂(q) at T8, the pair ((i.1, w), j) reindexed by the spare row i.1
  have hY9 : ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
        jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
    ≤ (n : ℝ) * p2qK₁ n q R * jNormSq f
      + (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f := by
    have hper : ∀ x ∈ univ.erase u, ∑ a ∈ oeB7 u v x, ∑ c ∈ oeS8 v x a,
        jNormSq ((negDist n q).condDiff c * ((negDist n q).condDiff a
          * queryErr n q R (oeC8 hn v x a c) (u, v) f))
      ≤ p2qK₁ n q R * jNormSq f + p2qK₂ n q R * b * (negDist n q).infNormSq f := by
      intro x hx
      exact sum_jNormSq_condDiff_condDiff_queryErr_family_le n q hb0 hbg h1 h2 hR hR96
        (oeB7_sub_star u v x) (v := fun _ => Sum.inl x) (oeT8_adm hn u v x)
        (oeT8_ne u v x) (u, v) (oeB7_ne_e u v x) (fun a _ => oeS8_ne_e u v x a) f
    exact ((colRe_T8b (R := R) (u := u) (v := v) hn f).trans
      (const_sum_le hnnP2 hcardR hper)).trans_eq (by ring)
  -- the six second-difference parts
  have hSix : (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
           jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
             * queryErr n q R (oeC5 hn v w i j) (u, v) f))
         + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
             jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff (i.1, w)
               * queryErr n q R (oeC5 hn v w i j) (u, v) f))
           + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
               jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
                 * queryErr n q R (oeC5 hn v w i j) (u, v) f))
             + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                 jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff j
                   * queryErr n q R (oeC5 hn v w i j) (u, v) f))
               + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                   jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
                     * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                 + ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                     jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
                       * queryErr n q R (oeC5 hn v w i j) (u, v) f)))))))
    ≤ 6 * (n : ℝ) * p2qK₁ n q R * jNormSq f
      + 6 * (n : ℝ) * p2qK₂ n q R * b * (negDist n q).infNormSq f :=
    (add_le_add hY4 (add_le_add hY5 (add_le_add hY6 (add_le_add hY7
      (add_le_add hY8 hY9))))).trans_eq (by ring)
  have hC : 221 / 2 / q.p ^ 2 * (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
           jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i
             * queryErr n q R (oeC5 hn v w i j) (u, v) f))
         + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
             jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff (i.1, w)
               * queryErr n q R (oeC5 hn v w i j) (u, v) f))
           + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
               jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff i
                 * queryErr n q R (oeC5 hn v w i j) (u, v) f))
             + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                 jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff j
                   * queryErr n q R (oeC5 hn v w i j) (u, v) f))
               + (∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                   jNormSq ((negDist n q).condDiff (j.1, w) * ((negDist n q).condDiff i
                     * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                 + ∑ w ∈ univ.erase v, ∑ i ∈ oeB5 u v, ∑ j ∈ oeS5 u v i,
                     jNormSq ((negDist n q).condDiff (i.1, w) * ((negDist n q).condDiff j
                       * queryErr n q R (oeC5 hn v w i j) (u, v) f)))))))
    ≤ 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₁ n q R)) * jNormSq f
      + 221 / 2 / q.p ^ 2 * ((n : ℝ) * (6 * p2qK₂ n q R)) * b * (negDist n q).infNormSq f :=
    (mul_le_mul_of_nonneg_left hSix hnnc4).trans_eq (by ring)
  -- assembly
  refine hST.trans ((add_le_add hY1 (add_le_add hY2 (add_le_add hY3 hC))).trans
    (le_of_eq ?_))
  unfold oneEndK₁ oneEndK₂
  ring

end QuantumQueryProblems.FourCycle.Improved
