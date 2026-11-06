import QuantumQueryProblems.KDistinctness.Lower.EqualElement

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The transfer operator of the Equal Element Problem in the Fourier basis

[Bel26, Section 4.2]. The reference distribution is uniform on `Z_qⁿ` (`unifZ n q`), with the
Fourier characters `|σ̂⟩` (`FinDist.fourierVec`). Write a vector of the input register as
`ϕ = ∑_σ α_σ |σ̂⟩` (`fourierCoeff ϕ σ = α_σ`). For a type `μ` and `τ ∈ Z_q^μ`, let `S[μ, τ]` be
the strings `σ` whose block sums are `τ`, that is `∑_{i∈B} σ(i) = τ(B)` for every block `B`
(`blockSum`). Proposition 4.5 says that the transfer operator `Υ_μ` sends `|σ̂⟩` to the Fourier
vector `|μ, τ̂⟩` of the block sums. Claim 4.6 restricts this to a family `F` of record sets:
`Υ^F_μ ϕ = ∑_τ (∑_{σ ∈ S[μ, τ], supp σ ∈ F} α_σ) |μ, τ̂⟩`. By Parseval's identity (4.5),

    ‖Υ^F ϕ‖² = (1/|M|) ∑_μ ∑_τ |∑_{σ ∈ S[μ, τ], supp σ ∈ F μ} α_σ|²    (`qNormSq_knowOp_mulVec`),

where the factor `1/|M|` comes from the uniform distribution on the types, as in [Bel26, (6.1)].
The statement also restricts to the types in a set `A`, as needed for anti-concentration, where
the valid outputs depend only on the type.

## Main definitions

* `unifZ n q`: the uniform distribution on `Z_qⁿ`.
* `fourierCoeff ϕ σ`: the Fourier coefficient `α_σ = ⟨σ̂|ϕ⟩`.
* `zsupp σ`, `blockSum P σ`: the support of `σ` and its block sums.
* `foldSq P F α = ∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-- **The reference distribution**: uniform on `Z_qⁿ`. -/
noncomputable abbrev unifZ (n q : ℕ) [NeZero q] : FinDist (Fin n → ZMod q) :=
  uniform (Fin n → ZMod q)

/-- **The Fourier coefficient** `α_σ = ⟨σ̂|ϕ⟩` of a vector `ϕ` of the input register
[Bel26, (3.16)]. -/
noncomputable def fourierCoeff (ϕ : (unifZ n q).Supp → ℂ) (σ : Fin n → ZMod q) : ℂ :=
  ∑ x : (unifZ n q).Supp, star (fourierVec σ x.1) * ϕ x

/-- The support of `σ ∈ Z_qⁿ`. -/
def zsupp (σ : Fin n → ZMod q) : Finset (Fin n) :=
  univ.filter fun i => σ i ≠ 0

/-- **The block sums** `τ(B) = ∑_{i∈B} σ(i)` of `σ` [Bel26, (4.6)]. -/
def blockSum (P : Part n) (σ : Fin n → ZMod q) : P.parts → ZMod q :=
  fun B => ∑ i ∈ B.1, σ i

/-- `∑_τ |∑_{σ ∈ S[P, τ], supp σ ∈ F} α_σ|²`, the squared norm of `Υ^F_μ ϕ` for a type `μ` with
partition `P` [Bel26, Claim 4.6 and (4.5)]. -/
noncomputable def foldSq (P : Part n) (F : Set (Finset (Fin n))) (α : (Fin n → ZMod q) → ℂ) :
    ℝ := by
  classical exact ∑ τ : P.parts → ZMod q,
    Complex.normSq (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ F), α σ)

/-! ## Characters of `Z_q^κ` -/

section Characters

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A product of characters at the same point is the character of the summed frequency. -/
theorem prod_zqChar_left {ι : Type*} (s : Finset ι) (f : ι → ZMod q) (x : ZMod q) :
    ∏ i ∈ s, zqChar (f i) x = zqChar (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zqChar_add_left]

/-- **Character orthogonality on `Z_q^κ`**: `∑_z χ_τ(z) χ_τ'(z)^* = q^|κ| [τ = τ']`. -/
theorem sum_prod_zqChar_mul_star (τ τ' : κ → ZMod q) :
    ∑ z : κ → ZMod q, (∏ i, zqChar (τ i) (z i)) * star (∏ i, zqChar (τ' i) (z i))
      = if τ = τ' then (q : ℂ) ^ Fintype.card κ else 0 := by
  have h : ∀ z : κ → ZMod q, (∏ i, zqChar (τ i) (z i)) * star (∏ i, zqChar (τ' i) (z i))
      = ∏ i, zqChar (τ i - τ' i) (z i) := by
    intro z
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [star_zqChar, ← zqChar_add_left, sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun z _ => h z,
    ← Fintype.prod_sum (f := fun i a => zqChar (τ i - τ' i) a)]
  simp_rw [sum_zqChar, sub_eq_zero]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  simp [funext_iff]

/-- **Parseval for character sums** on `Z_q^κ`:
`∑_z |∑_τ β_τ χ_τ(z)|² = q^|κ| ∑_τ |β_τ|²`. -/
theorem sum_normSq_sum_mul_prod_zqChar (β : (κ → ZMod q) → ℂ) :
    ∑ z : κ → ZMod q, Complex.normSq (∑ τ, β τ * ∏ i, zqChar (τ i) (z i))
      = (q : ℝ) ^ Fintype.card κ * ∑ τ, Complex.normSq (β τ) := by
  have key : ∀ τ τ' : κ → ZMod q, ∑ z : κ → ZMod q,
      (β τ * ∏ i, zqChar (τ i) (z i)) * star (β τ' * ∏ i, zqChar (τ' i) (z i))
        = if τ = τ' then (q : ℂ) ^ Fintype.card κ * (β τ * star (β τ)) else 0 := by
    intro τ τ'
    have hz : ∀ z : κ → ZMod q,
        (β τ * ∏ i, zqChar (τ i) (z i)) * star (β τ' * ∏ i, zqChar (τ' i) (z i))
          = (β τ * star (β τ'))
            * ((∏ i, zqChar (τ i) (z i)) * star (∏ i, zqChar (τ' i) (z i))) := by
      intro z
      rw [star_mul']
      ring
    rw [Finset.sum_congr rfl fun z _ => hz z, ← Finset.mul_sum, sum_prod_zqChar_mul_star]
    split_ifs with hττ
    · subst hττ
      ring
    · rw [mul_zero]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.mul_conj, starRingEnd_apply, star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm]
  simp only [key, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

end Characters

/-! ## The Fourier basis of `Z_qⁿ` -/

/-- The character `|σ̂⟩` in product form: `∏ᵢ ω_q^{σᵢxᵢ} / √q^n`. -/
theorem fourierVec_eq (σ x : Fin n → ZMod q) :
    fourierVec σ x = (∏ i, zqChar (σ i) (x i)) / ((Real.sqrt q : ℝ) : ℂ) ^ n := by
  rw [fourierVec, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A sum over the support of `unifZ n q` is a sum over all strings. -/
theorem sum_supp_unifZ {N : Type*} [AddCommMonoid N] (g : (Fin n → ZMod q) → N) :
    ∑ x : (unifZ n q).Supp, g x.1 = ∑ x, g x :=
  (Finset.sum_subtype Finset.univ (fun z => by
    simp only [Finset.mem_univ, true_iff, uniform_mass]
    positivity) g).symm

/-- **Completeness of the characters**: `∑_σ ⟨σ̂|y⟩ ⟨x|σ̂⟩ = [x = y]`. -/
theorem sum_star_fourierVec_mul (x y : Fin n → ZMod q) :
    ∑ σ, star (fourierVec σ y) * fourierVec σ x = if x = y then 1 else 0 := by
  have hs : star (((Real.sqrt q : ℝ) : ℂ) ^ n) * ((Real.sqrt q : ℝ) : ℂ) ^ n = (q : ℂ) ^ n := by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h : ∀ σ : Fin n → ZMod q, star (fourierVec σ y) * fourierVec σ x
      = (∏ i, zqChar (x i) (σ i)) * star (∏ i, zqChar (y i) (σ i)) / (q : ℂ) ^ n := by
    intro σ
    rw [fourierVec_eq, fourierVec_eq, star_div₀, ← hs]
    simp only [zqChar_comm (σ _)]
    ring
  rw [Finset.sum_congr rfl fun σ _ => h σ, ← Finset.sum_div, sum_prod_zqChar_mul_star,
    Fintype.card_fin]
  split_ifs
  · exact div_self hq
  · exact zero_div _

/-- **Fourier inversion** on `Z_qⁿ`: `ϕ = ∑_σ α_σ |σ̂⟩`. -/
theorem sum_fourierCoeff_mul_fourierVec (ϕ : (unifZ n q).Supp → ℂ) (x : (unifZ n q).Supp) :
    ∑ σ, fourierCoeff ϕ σ * fourierVec σ x.1 = ϕ x := by
  have hy : ∀ y : (unifZ n q).Supp, ∑ σ, star (fourierVec σ y.1) * ϕ y * fourierVec σ x.1
      = if x = y then ϕ y else 0 := by
    intro y
    have h1 : ∑ σ, star (fourierVec σ y.1) * ϕ y * fourierVec σ x.1
        = ϕ y * ∑ σ, star (fourierVec σ y.1) * fourierVec σ x.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, sum_star_fourierVec_mul]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      simp [hxy, hxy']
  simp only [fourierCoeff, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => hy y]
  simp

/-- The Fourier inversion formula as an identity of vectors. -/
theorem eq_sum_fourierCoeff_smul (ϕ : (unifZ n q).Supp → ℂ) :
    ϕ = ∑ σ, fourierCoeff ϕ σ • (fun y : (unifZ n q).Supp => fourierVec σ y.1) := by
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (sum_fourierCoeff_mul_fourierVec ϕ y).symm

/-! ## Helpers: Parseval, record vanishing, the full family -/

/-- **Parseval** on `Z_qⁿ`: `‖ϕ‖² = ∑_σ |α_σ|²`. -/
theorem qNormSq_eq_sum_fourierCoeff (ϕ : (unifZ n q).Supp → ℂ) :
    qNormSq ϕ = ∑ σ, Complex.normSq (fourierCoeff ϕ σ) := by
  have hq : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h : ∀ x : (unifZ n q).Supp, Complex.normSq (ϕ x)
      = Complex.normSq (∑ σ, fourierCoeff ϕ σ * ∏ i, zqChar (σ i) (x.1 i)) / (q : ℝ) ^ n := by
    intro x
    have hx : ϕ x = (∑ σ, fourierCoeff ϕ σ * ∏ i, zqChar (σ i) (x.1 i))
        / ((Real.sqrt q : ℝ) : ℂ) ^ n := by
      rw [← sum_fourierCoeff_mul_fourierVec ϕ x, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [fourierVec_eq, mul_div_assoc]
    rw [hx, Complex.normSq_div, map_pow, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [qNormSq_def, Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_div,
    sum_supp_unifZ (fun x => Complex.normSq (∑ σ, fourierCoeff ϕ σ * ∏ i, zqChar (σ i) (x i))),
    sum_normSq_sum_mul_prod_zqChar, Fintype.card_fin, mul_div_cancel_left₀ _ hq]

/-- `fourierCoeff ϕ σ` is the dot product `⟨σ̂|ϕ⟩`. -/
theorem fourierCoeff_eq_dotProduct (ϕ : (unifZ n q).Supp → ℂ) (σ : Fin n → ZMod q) :
    fourierCoeff ϕ σ = star (fun x : (unifZ n q).Supp => fourierVec σ x.1) ⬝ᵥ ϕ :=
  rfl

/-- The projection onto at most `t` records is Hermitian. -/
theorem recLe_conjTranspose (t : ℕ) : ((unifZ n q).recLe t)ᴴ = (unifZ n q).recLe t := by
  rw [recLe, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun S _ => (recProj_isHermitian S).eq

/-- The projection onto at most `t` records kills the characters with more than `t` records. -/
theorem recLe_mulVec_fourierVec {t : ℕ} {σ : Fin n → ZMod q} (hσ : t < (zsupp σ).card) :
    (unifZ n q).recLe t *ᵥ (fun x : (unifZ n q).Supp => fourierVec σ x.1) = 0 := by
  rw [recLe, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [recProj_uniform_mulVec_fourier]
  have hne : ¬ (Finset.univ.filter fun i => σ i ≠ 0) = S := by
    rintro rfl
    exact absurd (Finset.mem_filter.mp hS).2 (not_le.mpr hσ)
  rw [ite_eq_right hne]

/-- A vector with at most `t` records has no Fourier weight on supports larger than `t`. -/
theorem fourierCoeff_eq_zero_of_recLe {t : ℕ} {ϕ : (unifZ n q).Supp → ℂ}
    (hϕ : (unifZ n q).recLe t *ᵥ ϕ = ϕ) {σ : Fin n → ZMod q} (hσ : t < (zsupp σ).card) :
    fourierCoeff ϕ σ = 0 := by
  rw [fourierCoeff_eq_dotProduct, ← hϕ, Matrix.dotProduct_mulVec, ← recLe_conjTranspose,
    ← Matrix.star_mulVec, recLe_mulVec_fourierVec hσ, star_zero, zero_dotProduct]

/-- The projection onto all records is the identity. -/
theorem recIn_univ_unifZ :
    (unifZ n q).recIn (Set.univ : Set (Finset (Fin n))) = 1 := by
  classical
  simp only [recIn, Set.mem_univ, Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact sum_recProj isFullProduct_uniform

/-- The knowledge operator of the family of all record sets is the transfer operator. -/
theorem knowOp_univ {Ω M' : Type} [Fintype Ω] [DecidableEq Ω] (ν : FinDist Ω)
    (read : Ω → Fin n → ZMod q) (type : Ω → M') :
    knowOp (unifZ n q) ν read type (fun _ => Set.univ) = xferOp (unifZ n q) ν read := by
  ext ω x
  simp only [knowOp, recIn_univ_unifZ, Matrix.mul_one]

/-! ## The knowledge operators on the Fourier basis -/

/-- The projection onto the records in `G` keeps the characters whose support lies in `G` and
kills the others [Bel26, (3.20)]. -/
theorem recIn_mulVec_fourierVec (G : Set (Finset (Fin n))) [DecidablePred (· ∈ G)]
    (σ : Fin n → ZMod q) :
    (unifZ n q).recIn G *ᵥ (fun x : (unifZ n q).Supp => fourierVec σ x.1)
      = if zsupp σ ∈ G then (fun x : (unifZ n q).Supp => fourierVec σ x.1) else 0 := by
  rw [recIn, Matrix.sum_mulVec]
  simp_rw [recProj_uniform_mulVec_fourier]
  rw [Finset.sum_ite_eq]
  by_cases h : zsupp σ ∈ G
  · rw [ite_eq_left h]
    exact ite_eq_left (by simpa [zsupp] using h)
  · rw [ite_eq_right h]
    exact ite_eq_right (by simpa [zsupp] using h)

/-- **Claim 4.6 on the input register**: `Π_G ϕ = ∑_{σ : supp σ ∈ G} α_σ |σ̂⟩`. -/
theorem recIn_mulVec_apply (G : Set (Finset (Fin n))) [DecidablePred (· ∈ G)]
    (ϕ : (unifZ n q).Supp → ℂ) (x : (unifZ n q).Supp) :
    ((unifZ n q).recIn G *ᵥ ϕ) x
      = ∑ σ, if zsupp σ ∈ G then fourierCoeff ϕ σ * fourierVec σ x.1 else 0 := by
  conv_lhs => rw [eq_sum_fourierCoeff_smul ϕ]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mulVec_smul, recIn_mulVec_fourierVec]
  by_cases h : zsupp σ ∈ G <;> simp [h]

/-- **The value of a knowledge operator** in the Fourier basis [Bel26, Proposition 4.5]: row `ω`
of `Υ^L ϕ` is `√(ν(ω)/ρ(x)) ∑_{σ : supp σ ∈ L(type ω)} α_σ ⟨x|σ̂⟩` at `x = read ω`. -/
theorem knowOp_mulVec_apply {Ω M' : Type} [Fintype Ω] [DecidableEq Ω] (ν : FinDist Ω)
    (read : Ω → Fin n → ZMod q) (type : Ω → M') (L : M' → Set (Finset (Fin n)))
    (ϕ : (unifZ n q).Supp → ℂ) (ω : ν.Supp) [DecidablePred (· ∈ L (type ω))] :
    (knowOp (unifZ n q) ν read type L *ᵥ ϕ) ω
      = ((Real.sqrt (ν.mass ω / (unifZ n q).mass (read ω)) : ℝ) : ℂ)
        * ∑ σ, if zsupp σ ∈ L (type ω) then fourierCoeff ϕ σ * fourierVec σ (read ω) else 0 := by
  change ((xferOp (unifZ n q) ν read * (unifZ n q).recIn (L (type ω))) *ᵥ ϕ) ω = _
  rw [← Matrix.mulVec_mulVec]
  change ∑ x, xferOp (unifZ n q) ν read ω x * ((unifZ n q).recIn (L (type ω)) *ᵥ ϕ) x = _
  rw [xferOp_sum_mul isFullProduct_uniform, recIn_mulVec_apply]

/-- On a lift `z↑P`, the character `σ` is the character of the block sums of `σ` at `z`
[Bel26, Proposition 4.5]. -/
theorem prod_zqChar_liftBlocks (P : Part n) (σ : Fin n → ZMod q) (z : P.parts → ZMod q) :
    ∏ i, zqChar (σ i) (liftBlocks P z i) = ∏ B : P.parts, zqChar (blockSum P σ B) (z B) := by
  have h1 : ∏ i, zqChar (σ i) (liftBlocks P z i)
      = ∏ i ∈ P.parts.biUnion id, zqChar (σ i) (liftBlocks P z i) := by
    rw [P.biUnion_parts]
  rw [h1, Finset.prod_biUnion P.disjoint, ← Finset.prod_coe_sort P.parts]
  refine Finset.prod_congr rfl fun B _ => ?_
  rw [blockSum, ← prod_zqChar_left]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hz : liftBlocks P z i = z B := congrArg z (Subtype.ext (P.part_eq_of_mem B.2 hi))
  rw [hz]

/-- Grouping a sum over `σ` by the block sums `τ = blockSum P σ`. -/
theorem sum_ite_mul_prod_zqChar_blockSum (P : Part n) (G : Set (Finset (Fin n)))
    [DecidablePred (· ∈ G)] (α : (Fin n → ZMod q) → ℂ) (z : P.parts → ZMod q) :
    (∑ σ, if zsupp σ ∈ G then α σ * ∏ B : P.parts, zqChar (blockSum P σ B) (z B) else 0)
      = ∑ τ : P.parts → ZMod q,
          (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ G), α σ)
            * ∏ B : P.parts, zqChar (τ B) (z B) := by
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : zsupp σ ∈ G
  · simp [h, ite_mul]
  · simp [h]

variable {M : Type} [Fintype M] [DecidableEq M]

/-! ## Reindexing the relaxed inputs by block values -/

/-- Every relaxed input has positive mass. -/
theorem relaxedDist_mass_pos [Nonempty M] (part : M → Part n) (ω : RInput part q) :
    0 < (relaxedDist part q).mass ω := by
  change 0 < 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part (rType ω)).parts.card)
  have := NeZero.pos q
  positivity

/-- The relaxed input `(μ, z↑μ)` of type `μ` with block values `z`. -/
noncomputable def liftInput [Nonempty M] (part : M → Part n) (μ : M)
    (z : (part μ).parts → ZMod q) : (relaxedDist part q).Supp :=
  ⟨⟨(μ, liftBlocks (part μ) z), isBlockConst_liftBlocks _ _⟩, relaxedDist_mass_pos part _⟩

/-- `(μ, z) ↦ (μ, z↑μ)` is a bijection onto the relaxed inputs. -/
theorem liftInput_bijective [Nonempty M] (part : M → Part n) :
    Function.Bijective
      (fun p : (μ : M) × ((part μ).parts → ZMod q) => liftInput part p.1 p.2) := by
  constructor
  · rintro ⟨μ, z⟩ ⟨μ', z'⟩ h
    have h1 : μ = μ' := congrArg (fun ω : (relaxedDist part q).Supp => ω.1.1.1) h
    subst h1
    have h2 : liftBlocks (part μ) z = liftBlocks (part μ) z' :=
      congrArg (fun ω : (relaxedDist part q).Supp => ω.1.1.2) h
    rw [liftBlocks_injective _ h2]
  · rintro ⟨⟨⟨μ, x⟩, hx⟩, hpos⟩
    obtain ⟨z, hz⟩ := exists_liftBlocks_of_isBlockConst hx
    exact ⟨⟨μ, z⟩, Subtype.ext (Subtype.ext (by simp [liftInput, hz]))⟩

/-- A sum over the relaxed inputs is a sum over the types and the block values. -/
theorem sum_supp_relaxedDist [Nonempty M] (part : M → Part n) {N : Type*} [AddCommMonoid N]
    (g : (relaxedDist part q).Supp → N) :
    ∑ ω, g ω = ∑ μ, ∑ z : (part μ).parts → ZMod q, g (liftInput part μ z) :=
  calc ∑ ω, g ω = ∑ p : (μ : M) × ((part μ).parts → ZMod q), g (liftInput part p.1 p.2) :=
        (Fintype.sum_bijective _ (liftInput_bijective part) _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_sigma _

/-- **The squared norm of `Υ^F ϕ` on the rows of type `μ`** [Bel26, Claim 4.6 and (4.5)]. -/
theorem sum_normSq_knowOp_liftInput [Nonempty M] (part : M → Part n)
    (F : M → Set (Finset (Fin n))) (ϕ : (unifZ n q).Supp → ℂ) (μ : M) :
    ∑ z : (part μ).parts → ZMod q, Complex.normSq
        ((knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z))
      = 1 / (Fintype.card M : ℝ) * foldSq (part μ) (F μ) (fourierCoeff ϕ) := by
  classical
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval : ∀ z : (part μ).parts → ZMod q, Complex.normSq
      ((knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z))
        = 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part μ).parts.card)
          * Complex.normSq (∑ σ, if zsupp σ ∈ F μ then
              fourierCoeff ϕ σ * ∏ B : (part μ).parts, zqChar (blockSum (part μ) σ B) (z B)
            else 0) := by
    intro z
    have hν : (relaxedDist part q).mass (liftInput part μ z).1
        = 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part μ).parts.card) := rfl
    have hρ : (unifZ n q).mass (rRead (liftInput part μ z).1) = 1 / (q : ℝ) ^ n := by
      simp [uniform_mass]
    have hsum : (∑ σ, if zsupp σ ∈ F (rType (liftInput part μ z).1) then
          fourierCoeff ϕ σ * fourierVec σ (rRead (liftInput part μ z).1) else 0)
        = (∑ σ, if zsupp σ ∈ F μ then
            fourierCoeff ϕ σ * ∏ B : (part μ).parts, zqChar (blockSum (part μ) σ B) (z B)
          else 0) / ((Real.sqrt q : ℝ) : ℂ) ^ n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (if zsupp σ ∈ F μ then
          fourierCoeff ϕ σ * fourierVec σ (liftBlocks (part μ) z) else 0) = _
      rw [fourierVec_eq, prod_zqChar_liftBlocks]
      split_ifs
      · ring
      · rw [zero_div]
    rw [knowOp_mulVec_apply, hν, hρ, hsum, Complex.normSq_mul, Complex.normSq_div, map_pow,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [Finset.sum_congr rfl fun z _ => hval z, ← Finset.mul_sum]
  simp_rw [sum_ite_mul_prod_zqChar_blockSum]
  rw [sum_normSq_sum_mul_prod_zqChar, Fintype.card_coe]
  unfold foldSq
  field_simp

/-- **The knowledge operators in the Fourier basis** [Bel26, Proposition 4.5, Claim 4.6 and
(4.5)]: for any family of record sets `F μ` per type, `‖Υ^F ϕ‖²` restricted to the types in `A`
is `(1/|M|) ∑_{μ ∈ A} ∑_τ |∑_{σ ∈ S[μ, τ], supp σ ∈ F μ} α_σ|²`. With `F μ` all sets this is the
transfer operator `Υ` itself, with `F = L` the knowledge operator `Υ⁺`, with `F = Lᶜ` the
operator `Υ⁻`, and with `F = ∂ᵢL` the operator `Υ^{∂i}`. -/
theorem qNormSq_knowOp_mulVec [Nonempty M] (part : M → Part n) (F : M → Set (Finset (Fin n)))
    (A : Finset M) (ϕ : (unifZ n q).Supp → ℂ) :
    qNormSq (fun ω : (relaxedDist part q).Supp =>
        if rType ω.1 ∈ A then (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) ω
        else 0)
      = (1 / (Fintype.card M : ℝ)) * ∑ μ ∈ A, foldSq (part μ) (F μ) (fourierCoeff ϕ) := by
  have hμ : ∀ μ, ∑ z : (part μ).parts → ZMod q, Complex.normSq
      (if rType (liftInput part μ z).1 ∈ A then
        (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z) else 0)
        = if μ ∈ A then 1 / (Fintype.card M : ℝ) * foldSq (part μ) (F μ) (fourierCoeff ϕ)
          else 0 := by
    intro μ
    change ∑ z : (part μ).parts → ZMod q, Complex.normSq (if μ ∈ A then
        (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ) (liftInput part μ z)
        else 0) = _
    by_cases h : μ ∈ A
    · simp only [h, ↓reduceIte]
      exact sum_normSq_knowOp_liftInput part F ϕ μ
    · simp [h]
  rw [qNormSq_def, sum_supp_relaxedDist part, Finset.sum_congr rfl fun μ _ => hμ μ,
    Fintype.sum_ite_mem, Finset.mul_sum]

/-- **Column-wise form** of `qNormSq_knowOp_mulVec`, for a joint vector `ψ`. -/
theorem jNormSq_knowOp_mul [Nonempty M] (part : M → Part n) (F : M → Set (Finset (Fin n)))
    (A : Finset M) {B : Type} [Fintype B] (ψ : JVec (unifZ n q).Supp B) :
    jNormSq (fun (ω : (relaxedDist part q).Supp) (b : B) =>
        if rType ω.1 ∈ A then (knowOp (unifZ n q) (relaxedDist part q) rRead rType F * ψ) ω b
        else 0)
      = (1 / (Fintype.card M : ℝ))
        * ∑ b, ∑ μ ∈ A, foldSq (part μ) (F μ) (fourierCoeff fun x => ψ x b) := by
  rw [Finset.mul_sum,
    ← Finset.sum_congr rfl fun b _ => qNormSq_knowOp_mulVec part F A (fun x => ψ x b)]
  simp only [jNormSq, qNormSq_def]
  rw [Finset.sum_comm]
  rfl

end QuantumQueryProblems.KDistinctness.Lower
