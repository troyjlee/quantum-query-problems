import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Database

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Certificate search: the conditioning map

The conditioning part of the certificate search argument of Gilani and Zhou [GZ, Section 3.2]
(arXiv 2609.40263v2), for a certificate `C` of `q` coordinates and Bernoulli(`p`) bits.

**The conditioning map** [GZ, (3.3) and Lemma 3.5]. GZ condition on the event `x_C = 1` and
remove the coordinates of `C`: their `T_C : 𝒟 → 𝒟_{C̄}` maps the database `S` to
`(−η)^{|S∩C|}|S ∖ C⟩`, `η = √((1−p)/p)`. Here the map is kept on the full input register, where
it is the diagonal operator `condMat ρ p C = p^{−|C|/2} 1[x_C = 1]` (in the library's square-root
weighted coordinates, the row of `x` becomes `√(ρ(x)/p^{|C|}) 1[x_C = 1] φˣ`, the joint state of
the conditional law). Its action on database coefficients is GZ's formula (3.3), the matrix
`condDb p C`; the two have the same norms:
`‖condMat ρ p C f‖ = ‖condDb p C (dbMat ρ p f)‖` (`jNormSq_condMat_mul`). The image of
`condMat` is the input register on `x_C = 1`, a copy of GZ's `𝒟_{C̄}`. Since `condMat` is
diagonal in the input it commutes with every query and every workspace operator, which is GZ's
intertwining (3.4) (`condMat_mul_jOracle`, `mul_wsOp`).

**Normalization and the averaging identity.** The conditioned joint state has norm one
(`jNormSq_condMat_mul_jointXorState`, the last claim of [GZ, Lemma 3.5]), and the output
projectors `outMask` of the certificates of `F` turn success into the planted experiment:
`∑_{C∈F} ‖Π_C^{out} T_C ψ‖² = σ/p^q` for every joint vector (`sum_jNormSq_outMask_condMat`, the
identity behind [GZ, (3.4) and (3.8)]).

**Below threshold** [GZ, Lemma 3.7]. For a low family `L C`, `loDiag L C` keeps the databases
`S` with `S ∩ C ∈ L C`. Then `‖T_C Π_lo‖² ≤ ∑_{A⊆C, A∈L C} ((1−p)/p)^{|A|}`
(`jNormSq_condMat_lowProj_le`; GZ prove equality, the proof uses only the upper bound), and so at
most `2^q p^{−d}` when the low sets have at most `d` elements (`jNormSq_condMat_lowProj_le_pow`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity QuantumQueryComplexity.FinDist
open scoped Matrix
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}

/-! ## Cauchy–Schwarz and fibres -/

/-- **Cauchy–Schwarz** for a real-weighted sum of complex numbers. -/
lemma normSq_sum_mul_le {α : Type*} (s : Finset α) (a : α → ℝ) (z : α → ℂ) :
    Complex.normSq (∑ x ∈ s, (a x : ℂ) * z x)
      ≤ (∑ x ∈ s, a x ^ 2) * ∑ x ∈ s, Complex.normSq (z x) := by
  have h1 : ‖∑ x ∈ s, (a x : ℂ) * z x‖ ≤ ∑ x ∈ s, |a x| * ‖z x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => |a x|) (fun x => ‖z x‖)
  simp only [sq_abs] at h2
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ x ∈ s, (a x : ℂ) * z x‖ ^ 2 ≤ (∑ x ∈ s, |a x| * ‖z x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The databases with a given part `U` outside `C`. -/
def fibre (C U : Finset ι) : Finset (Finset ι) := Finset.univ.filter fun S => S \ C = U

lemma mem_fibre {C U S : Finset ι} : S ∈ fibre C U ↔ S \ C = U := by simp [fibre]

/-- On a fibre, `S ↦ S ∩ C` is injective into the subsets of `C`. -/
lemma sum_fibre_le (C U : Finset ι) (φ : Finset ι → ℝ) (hφ : ∀ A, 0 ≤ φ A) :
    ∑ S ∈ fibre C U, φ (S ∩ C) ≤ ∑ A ∈ C.powerset, φ A := by
  rw [← Finset.sum_image (g := fun S => S ∩ C) (f := φ)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hφ _
    intro A hA
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro S hS T hT h
    have hS' := mem_fibre.mp hS
    have hT' := mem_fibre.mp hT
    simp only at h
    rw [← Finset.sdiff_union_inter S C, ← Finset.sdiff_union_inter T C, hS', hT', h]

/-- Summing over all fibres is summing over all databases. -/
lemma sum_sum_fibre {M : Type*} [AddCommMonoid M] (C : Finset ι) (ψ : Finset ι → M) :
    ∑ U, ∑ S ∈ fibre C U, ψ S = ∑ S, ψ S :=
  Finset.sum_fiberwise Finset.univ (fun S => S \ C) ψ

/-! ## The conditioning map -/

/-- All bits of `C` are one. -/
def AllOne (C : Finset ι) (x : ι → Bool) : Prop := ∀ j ∈ C, x j = true

instance (C : Finset ι) (x : ι → Bool) : Decidable (AllOne C x) :=
  inferInstanceAs (Decidable (∀ j ∈ C, x j = true))

/-- The diagonal of the conditioning map: `p^{−|C|/2} 1[x_C = 1]`. -/
noncomputable def condWt (p : ℝ) (C : Finset ι) (x : ι → Bool) : ℝ :=
  if AllOne C x then (Real.sqrt p ^ C.card)⁻¹ else 0

lemma condWt_sq (hp : 0 ≤ p) (C : Finset ι) (x : ι → Bool) :
    condWt p C x ^ 2 = if AllOne C x then (p ^ C.card)⁻¹ else 0 := by
  unfold condWt
  split_ifs
  · rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp]
  · simp

/-- **The conditioning map** `T_C` on the full input register: the diagonal operator
`p^{−|C|/2} 1[x_C = 1]`. -/
noncomputable def condMat (ρ : FinDist (ι → Bool)) (p : ℝ) (C : Finset ι) :
    Matrix ρ.Supp ρ.Supp ℂ :=
  Matrix.diagonal fun x => (condWt p C x.1 : ℂ)

lemma condMat_mul_apply {B : Type} (C : Finset ι) (f : JVec ρ.Supp B) (x : ρ.Supp) (b : B) :
    (condMat ρ p C * f) x b = (condWt p C x.1 : ℂ) * f x b := by
  simp [condMat, Matrix.diagonal_mul]

/-- GZ's `η = √((1 − p)/p)`. -/
noncomputable def condEta (p : ℝ) : ℝ := Real.sqrt (1 - p) / Real.sqrt p

lemma condEta_sq (hp0 : 0 < p) (hp1 : p < 1) : condEta p ^ 2 = (1 - p) / p := by
  rw [condEta, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hp0.le]

/-- **The conditioning map on database coefficients** [GZ, (3.3)]:
`T_C |S⟩ = (−η)^{|S∩C|} |S ∖ C⟩`. -/
noncomputable def condDb (p : ℝ) (C : Finset ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  fun U S => if S \ C = U then (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ) else 0

lemma condDb_mul_apply {B : Type} (C : Finset ι) (h : JVec (Finset ι) B) (U : Finset ι) (b : B) :
    (condDb p C * h) U b
      = ∑ S ∈ fibre C U, (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ) * h S b := by
  rw [Matrix.mul_apply, fibre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [condDb]
  split_ifs <;> simp

/-- On `x_C = 1` the record basis vector of `S` is `(−η)^{|S∩C|}` times that of `S ∖ C`. -/
lemma bernVec_eq_condEta_mul (hp : 0 < p) {C : Finset ι} {x : ι → Bool} (hx : AllOne C x)
    (S : Finset ι) :
    bernVec p S x = (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ) * bernVec p (S \ C) x := by
  have hsp : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hpow : (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ)
      = ∏ i, (if i ∈ S ∩ C then ((-condEta p : ℝ) : ℂ) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    push_cast
    ring
  rw [hpow, bernVec_eq_prod, bernVec_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiC : i ∈ C
  · have hxi := hx i hiC
    by_cases hiS : i ∈ S
    · simp only [recFac, hiS, hiC, hxi, Finset.mem_inter, and_self, ↓reduceIte,
        Finset.mem_sdiff, not_true_eq_false, and_false, bernEta, bernOmega, condEta]
      push_cast
      field_simp
    · simp [recFac, hiS, hiC, Finset.mem_sdiff]
  · simp [recFac, hiC, Finset.mem_sdiff]

/-- The isometry behind the norm formula: `G(x, U) = p^{−|C|/2} 1[x_C = 1] β_U(x)` on the
databases `U` disjoint from `C`. -/
noncomputable def condIso (ρ : FinDist (ι → Bool)) (p : ℝ) (C : Finset ι) :
    Matrix ρ.Supp (Finset ι) ℂ :=
  fun x U => if Disjoint U C then (condWt p C x.1 : ℂ) * bernVec p U x.1 else 0

lemma condMat_mul_conjTranspose_dbMat (hρ : IsBern ρ p) (C : Finset ι) :
    condMat ρ p C * (dbMat ρ p)ᴴ = condIso ρ p C * condDb p C := by
  ext x S
  simp only [condMat, Matrix.diagonal_mul, conjTranspose_apply, dbMat_apply, star_bernVec]
  rw [Matrix.mul_apply, Finset.sum_eq_single (S \ C)]
  · simp only [condIso, Finset.sdiff_disjoint, ↓reduceIte, condDb]
    unfold condWt
    split_ifs with hx
    · rw [bernVec_eq_condEta_mul hρ.pos hx S]
      ring
    · simp
  · intro U _ hU
    simp [condDb, Ne.symm hU]
  · simp

lemma conjTranspose_condIso_mul_condIso (hρ : IsBern ρ p) (C : Finset ι) :
    (condIso ρ p C)ᴴ * condIso ρ p C = Matrix.diagonal fun U => if Disjoint U C then 1 else 0 := by
  have hp0 := hρ.pos.le
  have hp1 := hρ.lt_one.le
  ext U V
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, condIso]
  by_cases hU : Disjoint U C
  · by_cases hV : Disjoint V C
    · simp only [hU, hV, ↓reduceIte, star_mul', star_bernVec, Complex.star_def,
        Complex.conj_ofReal]
      have key : ∀ x : ι → Bool, (condWt p C x : ℂ) * bernVec p U x * ((condWt p C x : ℂ)
          * bernVec p V x)
          = ((p ^ C.card)⁻¹ : ℂ) * ((∏ i, (if i ∈ C then (if x i then (1 : ℂ) else 0) else 1))
            * bernVec p U x * bernVec p V x) := by
        intro x
        have hw : (condWt p C x : ℂ) * (condWt p C x : ℂ)
            = ((p ^ C.card)⁻¹ : ℂ) * ∏ i, (if i ∈ C then (if x i then (1 : ℂ) else 0) else 1) := by
          rw [← Complex.ofReal_mul, ← sq, condWt_sq hp0]
          by_cases hx : AllOne C x
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), Finset.prod_eq_one fun i _ => by
              split_ifs with h1 h2 <;> first | rfl | exact absurd (hx i h1) (by simpa using h2)]
            push_cast
            ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
            obtain ⟨i, hiC, hxi⟩ : ∃ i ∈ C, x i ≠ true := by
              unfold AllOne at hx
              push Not at hx
              exact hx
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiC, hxi])]
            simp
        linear_combination (bernVec p U x * bernVec p V x) * hw
      rw [sum_supp_eq_univ hρ.mass_pos (fun x => (condWt p C x : ℂ) * bernVec p U x
        * ((condWt p C x : ℂ) * bernVec p V x))]
      simp only [key, ← Finset.mul_sum]
      rw [sum_prod_mul_bernVec_mul p (fun i a => if i ∈ C then (if a then (1 : ℂ) else 0) else 1)]
      have hfac : ∀ i, ∑ a, (if i ∈ C then (if a then (1 : ℂ) else 0) else 1) * recFac p U i a
          * recFac p V i a
          = (if i ∈ C then (p : ℂ) else 1) * (if (i ∈ U ↔ i ∈ V) then 1 else 0) := by
        intro i
        by_cases hiC : i ∈ C
        · have hiU : i ∉ U := fun h => Finset.disjoint_left.mp hU h hiC
          have hiV : i ∉ V := fun h => Finset.disjoint_left.mp hV h hiC
          simp only [hiC, ↓reduceIte, Fintype.sum_bool, recFac, hiU, hiV, bernOmega, iff_self,
            Bool.false_eq_true]
          linear_combination sqrtC_mul_self hp0
        · simp only [hiC, ↓reduceIte, one_mul]
          exact sum_recFac_mul_recFac hp0 hp1 U V i
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_const, prod_ite_iff, Matrix.diagonal_apply, hU,
        ↓reduceIte]
      have hpne : (p : ℂ) ^ C.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast hρ.pos.ne')
      split_ifs <;> field_simp
    · have hUV : U ≠ V := fun h => hV (h ▸ hU)
      simp only [hV, ↓reduceIte, mul_zero, Finset.sum_const_zero, Matrix.diagonal_apply, hUV]
  · simp [hU, Matrix.diagonal_apply]

lemma diagonal_disjoint_mul_condDb (C : Finset ι) :
    (Matrix.diagonal fun U => if Disjoint U C then (1 : ℂ) else 0) * condDb p C = condDb p C := by
  ext U S
  rw [Matrix.diagonal_mul]
  by_cases h : S \ C = U
  · subst h
    simp [Finset.sdiff_disjoint]
  · simp [condDb, h]

lemma jNormSq_condIso_mul (hρ : IsBern ρ p) (C : Finset ι) {B : Type} [Fintype B]
    [DecidableEq B] (k : JVec (Finset ι) B)
    (hk : (Matrix.diagonal fun U => if Disjoint U C then (1 : ℂ) else 0) * k = k) :
    jNormSq (condIso ρ p C * k) = jNormSq k := by
  have h1 := jInner_mul_right (condIso ρ p C) (condIso ρ p C * k) k
  rw [← Matrix.mul_assoc, conjTranspose_condIso_mul_condIso hρ, hk, jInner_self,
    jInner_self] at h1
  exact_mod_cast h1

/-- **The norm formula** for the conditioning map: `‖T_C Φ† h‖ = ‖condDb h‖`. -/
theorem jNormSq_condMat_mul_conjTranspose (hρ : IsBern ρ p) (C : Finset ι) {B : Type}
    [Fintype B] [DecidableEq B] (h : JVec (Finset ι) B) :
    jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * h)) = jNormSq (condDb p C * h) := by
  rw [← Matrix.mul_assoc, condMat_mul_conjTranspose_dbMat hρ, Matrix.mul_assoc]
  have hDk : (Matrix.diagonal fun U => if Disjoint U C then (1 : ℂ) else 0) * (condDb p C * h)
      = condDb p C * h := by
    rw [← Matrix.mul_assoc, diagonal_disjoint_mul_condDb]
  exact jNormSq_condIso_mul hρ C _ hDk

/-- **The norm of the conditioned vector** is the norm of GZ's conditioned database vector
`T_C (Φ f)` [GZ, (3.3)]. -/
theorem jNormSq_condMat_mul (hρ : IsBern ρ p) (C : Finset ι) {B : Type} [Fintype B]
    [DecidableEq B] (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * f) = jNormSq (condDb p C * (dbMat ρ p * f)) := by
  rw [← jNormSq_condMat_mul_conjTranspose hρ, conjTranspose_dbMat_mul_dbMat_mul hρ]

/-- The conditioning map commutes with every joint oracle, as both are diagonal in the input
[GZ, (3.4)]. -/
theorem condMat_mul_jOracle {A : Type} [Fintype A] (C : Finset ι) (O : (ι → Bool) → Matrix A A ℂ)
    (f : JVec ρ.Supp A) :
    condMat ρ p C * jOracle O (fun x : ρ.Supp => x.1) f
      = jOracle O (fun x : ρ.Supp => x.1) (condMat ρ p C * f) := by
  ext x b
  simp only [condMat_mul_apply, jOracle, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ## Normalization -/

/-- `∑_x 1[x_C = 1] μ_p(x) = p^{|C|}`. -/
lemma sum_allOne_bernMass (C : Finset ι) :
    ∑ x : ι → Bool, (if AllOne C x then bernMass p x else 0) = p ^ C.card := by
  have h : ∀ x : ι → Bool, (if AllOne C x then bernMass p x else 0)
      = ∏ i, (if i ∈ C then (if x i then p else 0) else (if x i then p else 1 - p)) := by
    intro x
    unfold bernMass
    by_cases hx : AllOne C x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hiC : i ∈ C
      · simp [hiC, hx i hiC]
      · simp [hiC]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
      obtain ⟨i, hiC, hxi⟩ : ∃ i ∈ C, x i ≠ true := by
        unfold AllOne at hx
        push Not at hx
        exact hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiC, hxi])).symm
  simp only [h]
  have hps := (Fintype.prod_sum (fun i (a : Bool) =>
    if i ∈ C then (if a then p else 0) else (if a then p else 1 - p))).symm
  rw [hps]
  have h2 : ∀ i, ∑ a : Bool, (if i ∈ C then (if a then p else 0) else (if a then p else 1 - p))
      = if i ∈ C then p else 1 := by
    intro i
    by_cases hiC : i ∈ C <;> simp [hiC]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **The conditioned joint state is normalized** [GZ, Lemma 3.5]: `‖T_C ψ_t‖ = 1`. -/
theorem jNormSq_condMat_mul_jointXorState (hρ : IsBern ρ p) (C : Finset ι) {O W : Type}
    [DecidableEq O] [Fintype W] [DecidableEq W] (A : QAlg ι Bool O W) (t : ℕ) :
    jNormSq (condMat ρ p C * ρ.jointXorState (fun x => x) A t) = 1 := by
  have hrow : ∀ x : ρ.Supp, qNormSq ((condMat ρ p C * ρ.jointXorState (fun x => x) A t) x)
      = condWt p C x.1 ^ 2 * ρ.mass x := by
    intro x
    have hx : (condMat ρ p C * ρ.jointXorState (fun x => x) A t) x
        = (condWt p C x.1 : ℂ) • ρ.jointXorState (fun x => x) A t x := by
      funext b
      rw [condMat_mul_apply]
      rfl
    have hq : qNormSq (ρ.jointXorState (fun x => x) A t x) = ρ.mass x := by
      have hs : qNormSq (xorState A x.1 t) = 1 := xorState_isQState A _ t
      rw [FinDist.jointXorState]
      simp only [FinDist.ofWvec, qNormSq_def, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Real.mul_self_sqrt (ρ.mass_nonneg _)]
      rw [← Finset.mul_sum, ← qNormSq_def, hs, mul_one]
    rw [hx, qNormSq_def]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← Finset.mul_sum, ← qNormSq_def, hq]
    ring
  simp only [jNormSq, hrow]
  rw [sum_supp_eq_univ hρ.mass_pos (fun x => condWt p C x ^ 2 * ρ.mass x)]
  simp only [condWt_sq hρ.pos.le, hρ.mass_eq, ite_mul, zero_mul]
  rw [show (∑ x : ι → Bool, if AllOne C x then (p ^ C.card)⁻¹ * bernMass p x else 0)
      = (p ^ C.card)⁻¹ * ∑ x : ι → Bool, (if AllOne C x then bernMass p x else 0) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
    sum_allOne_bernMass]
  exact inv_mul_cancel₀ (pow_ne_zero _ hρ.pos.ne')

/-! ## Output projectors and the averaging identity -/

/-- The output projector `Π_C^{out}`: keep the workspace basis states that output `C`. -/
def outMask {X B : Type} (rd : B → Finset ι) (C : Finset ι) (g : JVec X B) : JVec X B :=
  fun x b => if rd b = C then g x b else 0

/-- Output projectors act on the workspace, so they commute with input-register operators. -/
lemma mul_outMask {X Y B : Type} [Fintype X] (M : Matrix Y X ℂ) (rd : B → Finset ι)
    (C : Finset ι) (g : JVec X B) : M * outMask rd C g = outMask rd C (M * g) := by
  ext y b
  simp only [outMask, Matrix.mul_apply]
  split_ifs <;> simp

lemma outMask_add {X B : Type} (rd : B → Finset ι) (C : Finset ι) (g h : JVec X B) :
    outMask rd C (g + h) = outMask rd C g + outMask rd C h := by
  ext x b
  simp only [outMask, Matrix.add_apply]
  split_ifs <;> simp

lemma jNormSq_outMask_le {X B : Type} [Fintype X] [Fintype B] [DecidableEq B]
    (rd : B → Finset ι) (C : Finset ι) (g : JVec X B) : jNormSq (outMask rd C g) ≤ jNormSq g := by
  simp only [jNormSq, qNormSq_def, outMask]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs <;> simp [Complex.normSq_nonneg]

/-- The output projectors of distinct certificates are orthogonal:
`∑_{C∈F} ‖Π_C^{out} g‖² ≤ ‖g‖²`. -/
lemma sum_jNormSq_outMask_le {X B : Type} [Fintype X] [Fintype B] [DecidableEq B]
    (rd : B → Finset ι) (F : Finset (Finset ι)) (g : JVec X B) :
    ∑ C ∈ F, jNormSq (outMask rd C g) ≤ jNormSq g := by
  simp only [jNormSq, qNormSq_def, outMask]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [apply_ite Complex.normSq, map_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp [Complex.normSq_nonneg]

/-- **Success**: the output is a certificate of `F` all of whose bits are one. -/
def Found (F : Finset (Finset ι)) (x : ι → Bool) (C : Finset ι) : Prop := C ∈ F ∧ AllOne C x

instance (F : Finset (Finset ι)) (x : ι → Bool) : DecidablePred (Found F x) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The averaging identity** [GZ, (3.4) with Lemma 3.5]: for every joint vector `f`,
`∑_{C∈F} ‖Π_C^{out} T_C f‖² = ‖Π_{success} f‖²/p^q`. For the algorithm's state the right side
is `σ/p^q` (`avgXorSuccessProb_eq_jNormSq_goodMask`). -/
theorem sum_jNormSq_outMask_condMat (hρ : IsBern ρ p) {q : ℕ} (F : Finset (Finset ι))
    (hFq : ∀ C ∈ F, C.card = q) {B : Type} [Fintype B] [DecidableEq B] (rd : B → Finset ι)
    (f : JVec ρ.Supp B) :
    ∑ C ∈ F, jNormSq (outMask rd C (condMat ρ p C * f))
      = jNormSq (ρ.goodMask rd (Found F) f) / p ^ q := by
  simp only [jNormSq, qNormSq_def, outMask, condMat_mul_apply, FinDist.goodMask]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [apply_ite Complex.normSq, map_zero, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [Finset.sum_ite_eq]
  by_cases hb : rd b ∈ F
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ← sq, condWt_sq hρ.pos.le, hFq _ hb]
    unfold Found
    by_cases hx : AllOne (rd b) x.1
    · simp only [hx, hb, and_self, ↓reduceIte]
      rw [div_eq_inv_mul]
    · simp [hx]
  · simp [Found, hb]

/-! ## Below threshold -/

/-- The projector onto the databases below the threshold of `C`: `S ∩ C ∈ L C`. -/
noncomputable def loDiag (L : Finset ι → Finset (Finset ι)) (C : Finset ι) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S => if S ∩ C ∈ L C then 1 else 0

/-- The projector onto the databases above the threshold of `C`. -/
noncomputable def hiDiag (L : Finset ι → Finset (Finset ι)) (C : Finset ι) :
    Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S => if S ∩ C ∈ L C then 0 else 1

lemma loDiag_add_hiDiag (L : Finset ι → Finset (Finset ι)) (C : Finset ι) :
    loDiag L C + hiDiag L C = 1 := by
  ext S T
  simp only [loDiag, hiDiag, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The conditioning norm below threshold**, on database coefficients [GZ, Lemma 3.7, as an
upper bound]. -/
theorem jNormSq_condDb_loDiag_le (L : Finset ι → Finset (Finset ι)) (C : Finset ι) {B : Type}
    [Fintype B] [DecidableEq B] (h : JVec (Finset ι) B) :
    jNormSq (condDb p C * (loDiag L C * h))
      ≤ (∑ A ∈ C.powerset, if A ∈ L C then condEta p ^ (2 * A.card) else 0) * jNormSq h := by
  set Λ := ∑ A ∈ C.powerset, if A ∈ L C then condEta p ^ (2 * A.card) else 0
  have hentry : ∀ U b, (condDb p C * (loDiag L C * h)) U b
      = ∑ S ∈ fibre C U, (((-condEta p) ^ (S ∩ C).card * (if S ∩ C ∈ L C then 1 else 0) : ℝ)
        : ℂ) * h S b := by
    intro U b
    rw [condDb_mul_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [loDiag, Matrix.diagonal_mul]
    split_ifs <;> push_cast <;> ring
  have hpt : ∀ U b, Complex.normSq ((condDb p C * (loDiag L C * h)) U b)
      ≤ Λ * ∑ S ∈ fibre C U, Complex.normSq (h S b) := by
    intro U b
    rw [hentry]
    refine (normSq_sum_mul_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    refine le_trans (le_of_eq ?_) (sum_fibre_le C U
      (fun A => if A ∈ L C then condEta p ^ (2 * A.card) else 0)
      (fun A => by
        split_ifs
        · rw [pow_mul]
          exact pow_nonneg (sq_nonneg _) _
        · exact le_refl 0))
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [← pow_mul, mul_comm]
  calc jNormSq (condDb p C * (loDiag L C * h))
      = ∑ U, ∑ b, Complex.normSq ((condDb p C * (loDiag L C * h)) U b) := by
        simp only [jNormSq, qNormSq_def]
    _ ≤ ∑ U, ∑ b, Λ * ∑ S ∈ fibre C U, Complex.normSq (h S b) :=
        Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun b _ => hpt U b
    _ = Λ * jNormSq h := by
        simp only [← Finset.mul_sum, jNormSq, qNormSq_def]
        congr 1
        rw [← sum_sum_fibre C (fun S => ∑ b, Complex.normSq (h S b))]
        exact Finset.sum_congr rfl fun U _ => Finset.sum_comm

/-- **The conditioning norm below threshold** [GZ, Lemma 3.7, as an upper bound]:
`‖T_C Π_lo f‖² ≤ (∑_{A⊆C, A∈L C} η^{2|A|}) ‖f‖²`, with `Π_lo = Φ† loDiag Φ`. -/
theorem jNormSq_condMat_lowProj_le (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι))
    (C : Finset ι) {B : Type} [Fintype B] [DecidableEq B] (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * (loDiag L C * (dbMat ρ p * f))))
      ≤ (∑ A ∈ C.powerset, if A ∈ L C then ((1 - p) / p) ^ A.card else 0) * jNormSq f := by
  rw [jNormSq_condMat_mul_conjTranspose hρ, ← jNormSq_dbMat_mul hρ f]
  refine (jNormSq_condDb_loDiag_le L C _).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pow_mul, condEta_sq hρ.pos hρ.lt_one]

/-- The bound of Lemma 3.7 when the low sets have at most `d` elements:
`∑_{A⊆C, A∈L C} η^{2|A|} ≤ 2^{|C|} p^{−d}`. -/
lemma sum_lowWeight_le (hp0 : 0 < p) (hp1 : p < 1) (L : Finset ι → Finset (Finset ι))
    (C : Finset ι) {d : ℕ} (hd : ∀ A ∈ L C, A.card ≤ d) :
    (∑ A ∈ C.powerset, if A ∈ L C then ((1 - p) / p) ^ A.card else 0)
      ≤ 2 ^ C.card / p ^ d := by
  have hle : ∀ A ∈ C.powerset, (if A ∈ L C then ((1 - p) / p) ^ A.card else 0) ≤ 1 / p ^ d := by
    intro A _
    split_ifs with hA
    · have h1 : (1 - p) / p ≤ 1 / p := by gcongr; linarith
      have h2 : (1 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      calc ((1 - p) / p) ^ A.card ≤ (1 / p) ^ A.card :=
            pow_le_pow_left₀ (div_nonneg (by linarith) hp0.le) h1 _
        _ ≤ (1 / p) ^ d := pow_le_pow_right₀ h2 (hd A hA)
        _ = 1 / p ^ d := by rw [div_pow, one_pow]
    · positivity
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast
  ring

/-- **The conditioning norm below threshold**, in the form used by the theorem:
`‖T_C Π_lo f‖² ≤ 2^{|C|} p^{−d} ‖f‖²` when the low sets of `C` have at most `d` elements. -/
theorem jNormSq_condMat_lowProj_le_pow (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι))
    (C : Finset ι) {d : ℕ} (hd : ∀ A ∈ L C, A.card ≤ d) {B : Type} [Fintype B] [DecidableEq B]
    (f : JVec ρ.Supp B) :
    jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * (loDiag L C * (dbMat ρ p * f))))
      ≤ 2 ^ C.card / p ^ d * jNormSq f :=
  (jNormSq_condMat_lowProj_le hρ L C f).trans
    (mul_le_mul_of_nonneg_right (sum_lowWeight_le hρ.pos hρ.lt_one L C hd) (jNormSq_nonneg f))

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
