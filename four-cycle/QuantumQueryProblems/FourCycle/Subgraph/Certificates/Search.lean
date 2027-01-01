import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Conditioning

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The certificate search theorem

Gilani and Zhou [GZ], arXiv 2609.40263v2, Section 3: Theorem 3.1 (`certificate_search`),
Corollary 3.2 (`certificate_search_queries`), and the form G1 of
`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7) takes, in the XOR model
(`certificate_search_lower`) and in the value-oracle model (`certificate_search_lower_std`).

**Setting** [GZ, Section 3]. Coordinates `ι`, a family `F` of certificates, each of `q`
coordinates, independent Bernoulli(`p`) bits, `0 < p < 1`. An algorithm succeeds when it outputs
a certificate of `F` all of whose bits are one (`Found F`); `σ` is its average success
(`avgXorSuccessProb`). Each certificate `C` has a low family `L C`: nonempty, downward closed,
of sets with at most `d` elements (`LowFamilies F L d`). The crossing family
`F(j, S) = {C ∈ F : S ∩ C ∈ L C, (S ∪ {j}) ∩ C ∉ L C}` is `crossing F L j S`.

**The proof** follows GZ. In the database basis (`Certificates/Database`) the query changes one
coordinate of the database, and the database size has binomial moments
`⟨C(N, i)⟩ ≤ C(t, i)(2√(p(1−p)))^i` [GZ, Lemma 3.4]. The conditioning map `T_C`
(`Certificates/Conditioning`) turns success into the planted experiment, and the threshold of
`C` splits each conditioned state into a low part and a high part.
- [GZ, Lemma 3.6]: success forces progress, `√(σ/(|F|p^q)) ≤ Λ/√|F| + κ_t`
  (`sqrt_success_le`), where `Λ` bounds `‖T_C Π_lo‖` and `κ_t` is the root mean square of
  `‖T_C Π_hi ψ_t‖` (`progress`); a query changes progress only at the boundary,
  `κ_{t+1} ≤ κ_t + √((1/|F|) ∑_C ‖B_C ψ_t‖²)` (`progress_succ_le`), with
  `B_C = T_C[Π_hi, R]` (`bdry`).
- [GZ, Lemma 3.7]: `‖T_C Π_lo‖² ≤ 2^q p^{−d}` (`jNormSq_condMat_lowProj_le_pow`).
- [GZ, Lemma 3.8]: `∑_C ‖B_C ψ‖² ≤ 4 C(q−1, d) δ p^{−d} ⟨ψ|C(N, i)|ψ⟩`
  (`sum_jNormSq_boundary_le`).

The library's algorithms make XOR queries; GZ's phase oracle is the Hadamard conjugate of the
XOR oracle on the answer register (`jOracle_xor_eq_hadAns_phase`), and the Hadamard gate is a
workspace unitary, which changes neither the progress nor the moments.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity QuantumQueryComplexity.FinDist
open scoped Matrix
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : FinDist (ι → Bool)} {p : ℝ}

/-! ## Low families and crossings -/

/-- **The crossing family** `F(j, S)` [GZ, (10)]: the certificates whose threshold is crossed
when `j` is added to `S`. -/
def crossing (F : Finset (Finset ι)) (L : Finset ι → Finset (Finset ι)) (j : ι) (S : Finset ι) :
    Finset (Finset ι) :=
  F.filter fun C => S ∩ C ∈ L C ∧ insert j S ∩ C ∉ L C

/-- **Low families** [GZ, Section 3]: for each certificate, a nonempty downward-closed family of
sets with at most `d` elements. -/
structure LowFamilies (F : Finset (Finset ι)) (L : Finset ι → Finset (Finset ι)) (d : ℕ) :
    Prop where
  nonempty : ∀ C ∈ F, (L C).Nonempty
  down : ∀ C ∈ F, ∀ A ∈ L C, ∀ A' ⊆ A, A' ∈ L C
  card_le : ∀ C ∈ F, ∀ A ∈ L C, A.card ≤ d

lemma LowFamilies.empty_mem {F : Finset (Finset ι)} {L : Finset ι → Finset (Finset ι)} {d : ℕ}
    (hL : LowFamilies F L d) {C : Finset ι} (hC : C ∈ F) : ∅ ∈ L C := by
  obtain ⟨A, hA⟩ := hL.nonempty C hC
  exact hL.down C hC A hA ∅ (Finset.empty_subset _)

/-! ## Minkowski -/

/-- **Minkowski's inequality** for root mean squares: if `u_x ≤ (a_x + b_x)²` then
`√(c ∑ u) ≤ √(c ∑ a²) + √(c ∑ b²)` for `c ≥ 0`. -/
lemma sqrt_mul_sum_le {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 ≤ c) (u a b : α → ℝ)
    (hu : ∀ x ∈ s, u x ≤ (a x + b x) ^ 2) :
    Real.sqrt (c * ∑ x ∈ s, u x)
      ≤ Real.sqrt (c * ∑ x ∈ s, a x ^ 2) + Real.sqrt (c * ∑ x ∈ s, b x ^ 2) := by
  set A := ∑ x ∈ s, a x ^ 2
  set B := ∑ x ∈ s, b x ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ x ∈ s, a x * b x ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b))
  have hsum : ∑ x ∈ s, u x ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    calc ∑ x ∈ s, u x ≤ ∑ x ∈ s, (a x + b x) ^ 2 := Finset.sum_le_sum hu
      _ = A + 2 * ∑ x ∈ s, a x * b x + B := by
          simp only [A, B, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          ring_nf
      _ ≤ A + 2 * (Real.sqrt A * Real.sqrt B) + B := by linarith
      _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
          ring
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt (∑ x ∈ s, u x) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

/-! ## The query on database coefficients and the boundary operator -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The phase query on database coefficients, `R̂ = Φ O Φ†`. -/
noncomputable def dbQuery (ρ : FinDist (ι → Bool)) (p : ℝ) (g : JVec (Finset ι) (QBasis ι Bool W)) :
    JVec (Finset ι) (QBasis ι Bool W) :=
  dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) ((dbMat ρ p)ᴴ * g)

lemma dbMat_mul_dbMat_conjTranspose_mul (hρ : IsBern ρ p) {B : Type} [Fintype B]
    (g : JVec (Finset ι) B) : dbMat ρ p * ((dbMat ρ p)ᴴ * g) = g := by
  rw [← Matrix.mul_assoc, dbMat_mul_conjTranspose hρ, Matrix.one_mul]

lemma dbQuery_sector (hρ : IsBern ρ p) (g : JVec (Finset ι) (QBasis ι Bool W)) (S : Finset ι)
    (j : ι) (w : W) :
    dbQuery ρ p g S (some j, some true, w)
      = (phaseCoef p j S : ℂ) * g S (some j, some true, w)
        + (offCoef p : ℂ) * g (toggle j S) (some j, some true, w) := by
  rw [dbQuery, dbMat_mul_jOracle_phase_sector hρ, dbMat_mul_dbMat_conjTranspose_mul hρ]

lemma dbQuery_of_not_sector (hρ : IsBern ρ p) (g : JVec (Finset ι) (QBasis ι Bool W))
    (S : Finset ι) (b : QBasis ι Bool W) (hb : ∀ e w, b ≠ (some e, some true, w)) :
    dbQuery ρ p g S b = g S b := by
  rw [dbQuery, dbMat_mul_jOracle_phase_of_not_sector _ _ _ hb,
    dbMat_mul_dbMat_conjTranspose_mul hρ]

/-- **The phase query in the database basis**: `Φ (O f) = R̂ (Φ f)` for the phase query `O`,
where `Φ = dbMat ρ p` and `R̂ = Φ O Φ†` (`dbQuery`). This is the change of basis
`R = (I ⊗ F†) O (I ⊗ F)` of [GZ, (17)], used in `progress_succ_le` after the Hadamard conjugation
`jOracle_xor_eq_hadAns_phase`. It does not say that workspace operators commute with the query,
which is false in general. -/
lemma dbQuery_wsOp_hadAns_eq (hρ : IsBern ρ p) (f : JVec ρ.Supp (QBasis ι Bool W)) :
    dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) f = dbQuery ρ p (dbMat ρ p * f) := by
  rw [dbQuery, conjTranspose_dbMat_mul_dbMat_mul hρ]

/-- The commutator `[Π_hi, R̂]` on database coefficients. -/
noncomputable def hiComm (ρ : FinDist (ι → Bool)) (p : ℝ) (L : Finset ι → Finset (Finset ι))
    (C : Finset ι) (g : JVec (Finset ι) (QBasis ι Bool W)) : JVec (Finset ι) (QBasis ι Bool W) :=
  hiDiag L C * dbQuery ρ p g - dbQuery ρ p (hiDiag L C * g)

/-- **The boundary crossing operator** `B_C = T_C [Π_hi, R]` [GZ, (33)], on database
coefficients. -/
noncomputable def bdry (ρ : FinDist (ι → Bool)) (p : ℝ) (L : Finset ι → Finset (Finset ι))
    (C : Finset ι) (g : JVec (Finset ι) (QBasis ι Bool W)) : JVec (Finset ι) (QBasis ι Bool W) :=
  condDb p C * hiComm ρ p L C g

/-- The high indicator of a set `A ⊆ C`. -/
noncomputable def hiInd (L : Finset ι → Finset (Finset ι)) (C A : Finset ι) : ℝ :=
  if A ∈ L C then 0 else 1

lemma hiDiag_mul_apply {B : Type} (L : Finset ι → Finset (Finset ι)) (C : Finset ι)
    (g : JVec (Finset ι) B) (S : Finset ι) (b : B) :
    (hiDiag L C * g) S b = (hiInd L C (S ∩ C) : ℂ) * g S b := by
  simp only [hiDiag, Matrix.diagonal_mul, hiInd]
  split_ifs <;> simp

lemma hiComm_sector (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι)) (C : Finset ι)
    (g : JVec (Finset ι) (QBasis ι Bool W)) (S : Finset ι) (j : ι) (w : W) :
    hiComm ρ p L C g S (some j, some true, w)
      = (offCoef p : ℂ) * ((hiInd L C (S ∩ C) - hiInd L C (toggle j S ∩ C) : ℝ) : ℂ)
        * g (toggle j S) (some j, some true, w) := by
  simp only [hiComm, Matrix.sub_apply, hiDiag_mul_apply, dbQuery_sector hρ]
  push_cast
  ring

lemma hiComm_of_not_sector (hρ : IsBern ρ p) (L : Finset ι → Finset (Finset ι)) (C : Finset ι)
    (g : JVec (Finset ι) (QBasis ι Bool W)) (S : Finset ι) (b : QBasis ι Bool W)
    (hb : ∀ e w, b ≠ (some e, some true, w)) : hiComm ρ p L C g S b = 0 := by
  simp only [hiComm, Matrix.sub_apply, hiDiag_mul_apply, dbQuery_of_not_sector hρ _ _ _ hb]
  ring

/-! ## Progress -/

/-- **The progress** `κ` [GZ, (31)]: the root mean square over `C ∈ F` of `‖T_C Π_hi ψ‖`, for a
vector `g = Φψ` of database coefficients. -/
noncomputable def progress {B : Type} [Fintype B] [DecidableEq B] (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) (p : ℝ) (g : JVec (Finset ι) B) : ℝ :=
  Real.sqrt ((F.card : ℝ)⁻¹ * ∑ C ∈ F, jNormSq (condDb p C * (hiDiag L C * g)))

lemma progress_wsOp {B : Type} [Fintype B] [DecidableEq B] (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) {U : Matrix B B ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (g : JVec (Finset ι) B) : progress F L p (wsOp U g) = progress F L p g := by
  simp only [progress, mul_wsOp, jNormSq_wsOp_of_mem_unitaryGroup hU]

/-- The norm of `T_C R̂ k` is that of `T_C k`. On the full input register the conditioning map
`condMat` is diagonal in the input, so it commutes with the query `O` (`condMat_mul_jOracle`),
which is unitary; the norm formula `jNormSq_condMat_mul` carries this to database coefficients.
On the compressed register `condDb` does not commute with `R̂`: it intertwines `R̂` with GZ's
unitary conditional oracle `R_C` [GZ, (28)]. -/
lemma jNormSq_condDb_dbQuery (hρ : IsBern ρ p) (C : Finset ι)
    (k : JVec (Finset ι) (QBasis ι Bool W)) :
    jNormSq (condDb p C * dbQuery ρ p k) = jNormSq (condDb p C * k) := by
  rw [dbQuery, ← jNormSq_condMat_mul hρ, condMat_mul_jOracle]
  have h : jNormSq (jOracle phaseOracleMat (fun x : ρ.Supp => x.1)
      (condMat ρ p C * ((dbMat ρ p)ᴴ * k))) = jNormSq (condMat ρ p C * ((dbMat ρ p)ᴴ * k)) := by
    simp only [jNormSq, jOracle, qNormSq_mulVec (phaseOracleMat_mem_unitaryGroup _)]
  rw [h, jNormSq_condMat_mul_conjTranspose hρ]

lemma progress_zero (hρ : IsBern ρ p) {d : ℕ} (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) (hL : LowFamilies F L d) {O : Type}
    (A : QAlg ι Bool O W) :
    progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A 0) = 0 := by
  unfold progress
  have h0 : ∀ C ∈ F, hiDiag L C * (dbMat ρ p * ρ.jointXorState (fun x => x) A 0) = 0 := by
    intro C hC
    ext S b
    rw [hiDiag_mul_apply, dbMat_mul_jointXorState_zero hρ]
    by_cases hS : S = ∅
    · subst hS
      simp [hiInd, hL.empty_mem hC]
    · simp [hS]
  rw [Finset.sum_congr rfl fun C hC => by rw [h0 C hC, Matrix.mul_zero]]
  simp [jNormSq, qNormSq_def]

/-- **Success forces progress** [GZ, Lemma 3.6, (32)]: if `Λ` bounds the conditioning map
below threshold, `‖T_C Π_lo‖ ≤ Λ`, then `√(σ/(|F|p^q)) ≤ Λ/√|F| + κ_t`. -/
theorem sqrt_success_le (hρ : IsBern ρ p) {q : ℕ} (F : Finset (Finset ι))
    (hFq : ∀ C ∈ F, C.card = q) (L : Finset ι → Finset (Finset ι)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ C ∈ F, ∀ h : JVec (Finset ι) (QBasis ι Bool W),
      jNormSq (condDb p C * (loDiag L C * h)) ≤ Λ ^ 2 * jNormSq h)
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) :
    Real.sqrt (ρ.avgXorSuccessProb A t (fun x => x) (Found F) / (F.card * p ^ q))
      ≤ Λ / Real.sqrt F.card + progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A t) := by
  set Ψ := ρ.jointXorState (fun x => x) A t
  set g := dbMat ρ p * Ψ
  rcases Nat.eq_zero_or_pos F.card with hF0 | hFpos
  · rw [hF0, Nat.cast_zero, zero_mul, div_zero, Real.sqrt_zero]
    exact add_nonneg (div_nonneg hΛ0 le_rfl) (Real.sqrt_nonneg _)
  have hFr : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFpos
  have hg : jNormSq g = 1 := by
    rw [jNormSq_dbMat_mul hρ, FinDist.jNormSq_jointXorState]
  -- the averaging identity
  have hpalm : ρ.avgXorSuccessProb A t (fun x => x) (Found F) / p ^ q
      = ∑ C ∈ F, jNormSq (condDb p C * outMask A.readout C g) := by
    rw [FinDist.avgXorSuccessProb_eq_jNormSq_goodMask, ← sum_jNormSq_outMask_condMat hρ F hFq]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← mul_outMask, jNormSq_condMat_mul hρ, mul_outMask]
  -- split into the low and high parts
  have hsplit : ∀ C, condDb p C * outMask A.readout C g
      = condDb p C * (loDiag L C * outMask A.readout C g)
        + condDb p C * (hiDiag L C * outMask A.readout C g) := by
    intro C
    rw [← Matrix.mul_add, ← Matrix.add_mul, loDiag_add_hiDiag, Matrix.one_mul]
  have hmain : Real.sqrt ((1 : ℝ) * ρ.avgXorSuccessProb A t (fun x => x) (Found F) / p ^ q)
      ≤ Real.sqrt (1 * ∑ C ∈ F, jNorm (condDb p C * (loDiag L C * outMask A.readout C g)) ^ 2)
        + Real.sqrt (1 * ∑ C ∈ F,
            jNorm (condDb p C * (hiDiag L C * outMask A.readout C g)) ^ 2) := by
    rw [one_mul, hpalm, ← one_mul (∑ C ∈ F, jNormSq (condDb p C * outMask A.readout C g))]
    refine sqrt_mul_sum_le F zero_le_one _ _ _ fun C _ => ?_
    rw [hsplit C, ← jNorm_sq]
    exact pow_le_pow_left₀ (jNorm_nonneg _) (jNorm_add_le _ _) 2
  have hlo : ∑ C ∈ F, jNorm (condDb p C * (loDiag L C * outMask A.readout C g)) ^ 2 ≤ Λ ^ 2 := by
    calc ∑ C ∈ F, jNorm (condDb p C * (loDiag L C * outMask A.readout C g)) ^ 2
        ≤ ∑ C ∈ F, Λ ^ 2 * jNormSq (outMask A.readout C g) :=
          Finset.sum_le_sum fun C hC => by rw [jNorm_sq]; exact hΛ C hC _
      _ = Λ ^ 2 * ∑ C ∈ F, jNormSq (outMask A.readout C g) := by rw [Finset.mul_sum]
      _ ≤ Λ ^ 2 * jNormSq g :=
          mul_le_mul_of_nonneg_left (sum_jNormSq_outMask_le _ _ _) (sq_nonneg _)
      _ = Λ ^ 2 := by rw [hg, mul_one]
  have hhi : ∑ C ∈ F, jNorm (condDb p C * (hiDiag L C * outMask A.readout C g)) ^ 2
      ≤ ∑ C ∈ F, jNormSq (condDb p C * (hiDiag L C * g)) := by
    refine Finset.sum_le_sum fun C _ => ?_
    rw [jNorm_sq, mul_outMask, mul_outMask]
    exact jNormSq_outMask_le _ _ _
  have h1 : Real.sqrt (ρ.avgXorSuccessProb A t (fun x => x) (Found F) / p ^ q)
      ≤ Λ + Real.sqrt (∑ C ∈ F, jNormSq (condDb p C * (hiDiag L C * g))) := by
    have := hmain
    simp only [one_mul] at this
    refine this.trans (add_le_add ?_ (Real.sqrt_le_sqrt hhi))
    calc Real.sqrt (∑ C ∈ F, jNorm (condDb p C * (loDiag L C * outMask A.readout C g)) ^ 2)
        ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt hlo
      _ = Λ := Real.sqrt_sq hΛ0
  have hsF : 0 < Real.sqrt F.card := Real.sqrt_pos.mpr hFr
  have e1 : Real.sqrt (ρ.avgXorSuccessProb A t (fun x => x) (Found F) / (F.card * p ^ q))
      = Real.sqrt (ρ.avgXorSuccessProb A t (fun x => x) (Found F) / p ^ q) / Real.sqrt F.card := by
    rw [← Real.sqrt_div' _ hFr.le]
    congr 1
    rw [div_div, mul_comm]
  have e2 : progress F L p g
      = Real.sqrt (∑ C ∈ F, jNormSq (condDb p C * (hiDiag L C * g))) / Real.sqrt F.card := by
    rw [progress, ← Real.sqrt_div' _ hFr.le, inv_mul_eq_div]
  rw [e1, e2, ← add_div]
  exact div_le_div_of_nonneg_right h1 hsF.le

/-- **A query changes progress only at the boundary** [GZ, Lemma 3.6, (34)]:
`κ_{t+1} ≤ κ_t + √((1/|F|) ∑_C ‖B_C ψ_t‖²)`, where `ψ_t` is the state before the phase query
(the Hadamard conjugate of the state before the XOR query). -/
theorem progress_succ_le (hρ : IsBern ρ p) (F : Finset (Finset ι))
    (L : Finset ι → Finset (Finset ι)) {O : Type} (A : QAlg ι Bool O W) (t : ℕ) :
    progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A (t + 1))
      ≤ progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
        + Real.sqrt ((F.card : ℝ)⁻¹ * ∑ C ∈ F,
            jNormSq (bdry ρ p L C
              (dbMat ρ p * wsOp hadAns (ρ.jointXorState (fun x => x) A t)))) := by
  set Ψ := ρ.jointXorState (fun x => x) A t
  set g' := dbMat ρ p * wsOp hadAns Ψ
  have hstep : dbMat ρ p * ρ.jointXorState (fun x => x) A (t + 1)
      = wsOp (A.step (t + 1)) (wsOp hadAns (dbQuery ρ p g')) := by
    rw [FinDist.jointXorState_succ, jOracle_xor_eq_hadAns_phase, dbMat_mul_wsOp, dbMat_mul_wsOp,
      dbQuery_wsOp_hadAns_eq hρ]
  have hg' : progress F L p g' = progress F L p (dbMat ρ p * Ψ) := by
    rw [show g' = wsOp hadAns (dbMat ρ p * Ψ) from dbMat_mul_wsOp _ _,
      progress_wsOp F L hadAns_mem_unitaryGroup]
  rw [hstep, progress_wsOp F L (A.step_unitary _), progress_wsOp F L hadAns_mem_unitaryGroup,
    ← hg']
  have hdec : ∀ C, condDb p C * (hiDiag L C * dbQuery ρ p g')
      = condDb p C * dbQuery ρ p (hiDiag L C * g') + bdry ρ p L C g' := by
    intro C
    rw [bdry, hiComm, Matrix.mul_sub]
    abel
  unfold progress
  refine (sqrt_mul_sum_le F (inv_nonneg.mpr (Nat.cast_nonneg _)) _
    (fun C => jNorm (condDb p C * (hiDiag L C * g'))) (fun C => jNorm (bdry ρ p L C g'))
    fun C _ => ?_).trans_eq ?_
  · rw [hdec C, ← jNorm_sq]
    refine pow_le_pow_left₀ (jNorm_nonneg _) ((jNorm_add_le _ _).trans_eq ?_) 2
    simp only [jNorm, jNormSq_condDb_dbQuery hρ]
  · simp only [jNorm_sq]

/-! ## The boundary crossing bound -/

/-- The binomial bound [GZ, (42)]: `∑_{A⊆s, |A|≤d} x^{|A|} ≤ C(|s|, d)(1 + x)^d` for
`d ≤ |s|`, `x ≥ 0`. -/
lemma sum_powerset_card_le_pow {s : Finset ι} {d : ℕ} (hd : d ≤ s.card) {x : ℝ} (hx : 0 ≤ x) :
    ∑ A ∈ s.powerset, (if A.card ≤ d then x ^ A.card else 0)
      ≤ (s.card.choose d : ℝ) * (1 + x) ^ d := by
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ d then x ^ m else 0)]
  have hterm : ∀ m ∈ Finset.range (s.card + 1),
      (s.card.choose m) • (if m ≤ d then x ^ m else 0)
        ≤ (s.card.choose d : ℝ) * ((d.choose m : ℝ) * x ^ m) := by
    intro m _
    rw [nsmul_eq_mul]
    split_ifs with hm
    · have h := Nat.choose_mul (n := s.card) (k := d) (s := m) hm
      have hle : s.card.choose m ≤ s.card.choose d * d.choose m := by
        rw [h]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      have hle' : (s.card.choose m : ℝ) ≤ (s.card.choose d : ℝ) * d.choose m := by
        exact_mod_cast hle
      calc (s.card.choose m : ℝ) * x ^ m ≤ (s.card.choose d : ℝ) * d.choose m * x ^ m :=
            mul_le_mul_of_nonneg_right hle' (pow_nonneg hx _)
        _ = _ := by ring
    · push Not at hm
      rw [Nat.choose_eq_zero_of_lt hm]
      simp
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [add_comm 1 x, add_pow, ← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ s.card + 1))
    (f := fun m => (d.choose m : ℝ) * x ^ m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega : d < m)]
    simp

/-- The weight sum of the boundary [GZ, (41)–(42)]: for `j ∈ C`, the squared coefficients of
the boundary on one fibre sum to at most `4 C(q−1, d)/p^d`. -/
lemma sum_bdryWeight_le (hp0 : 0 < p) (hp1 : p < 1) {q d : ℕ} (hdq : d < q)
    {F : Finset (Finset ι)} {L : Finset ι → Finset (Finset ι)} (hL : LowFamilies F L d)
    {C : Finset ι} (hC : C ∈ F) (hCq : C.card = q) {j : ι} (hj : j ∈ C) :
    ∑ B ∈ C.powerset, (offCoef p * (-condEta p) ^ (toggle j B).card
        * (hiInd L C (toggle j B) - hiInd L C B)) ^ 2
      ≤ 4 * (q - 1).choose d / p ^ d := by
  have he2v : condEta p ^ 2 = (1 - p) / p := condEta_sq hp0 hp1
  have he2n : 0 ≤ condEta p ^ 2 := sq_nonneg _
  have hneg : ∀ k : ℕ, ((-condEta p) ^ k) ^ 2 = (condEta p ^ 2) ^ k := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, neg_sq]
  have ho2 : offCoef p ^ 2 * (1 + condEta p ^ 2) = 4 * (1 - p) := by
    rw [he2v, offCoef, mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith)]
    field_simp
    ring
  have hCe : C = insert j (C.erase j) := (Finset.insert_erase hj).symm
  have hje : j ∉ C.erase j := Finset.notMem_erase j C
  rw [hCe, Finset.sum_powerset_insert hje, ← Finset.sum_add_distrib, ← hCe]
  have hpair : ∀ A ∈ (C.erase j).powerset,
      (offCoef p * (-condEta p) ^ (toggle j A).card * (hiInd L C (toggle j A) - hiInd L C A)) ^ 2
        + (offCoef p * (-condEta p) ^ (toggle j (insert j A)).card
          * (hiInd L C (toggle j (insert j A)) - hiInd L C (insert j A))) ^ 2
      ≤ 4 * (if A.card ≤ d then (condEta p ^ 2) ^ A.card else 0) := by
    intro A hA
    have hjA : j ∉ A := fun h => hje (Finset.mem_powerset.mp hA h)
    have t1 : toggle j A = insert j A := by simp [toggle, hjA]
    have t2 : toggle j (insert j A) = A := by simp [toggle, Finset.erase_insert hjA]
    rw [t1, t2, Finset.card_insert_of_notMem hjA]
    have hsq : (hiInd L C A - hiInd L C (insert j A)) ^ 2 ≤ if A.card ≤ d then 1 else 0 := by
      by_cases hAL : A ∈ L C
      · have hAd := hL.card_le C hC A hAL
        unfold hiInd
        simp only [hAL, hAd, ↓reduceIte]
        split_ifs <;> norm_num
      · have h1 : insert j A ∉ L C := fun h =>
          hAL (hL.down C hC _ h A (Finset.subset_insert j A))
        unfold hiInd
        simp only [hAL, h1, ↓reduceIte, sub_self]
        split_ifs <;> norm_num
    have h1 : ((-condEta p) ^ (A.card + 1)) ^ 2 = (condEta p ^ 2) ^ A.card * condEta p ^ 2 := by
      rw [hneg, pow_succ]
    have hfac : (offCoef p * (-condEta p) ^ (A.card + 1) * (hiInd L C (insert j A) - hiInd L C A))
          ^ 2
        + (offCoef p * (-condEta p) ^ A.card * (hiInd L C A - hiInd L C (insert j A))) ^ 2
        = offCoef p ^ 2 * (1 + condEta p ^ 2) * (condEta p ^ 2) ^ A.card
          * (hiInd L C A - hiInd L C (insert j A)) ^ 2 := by
      simp only [mul_pow]
      rw [h1, hneg]
      ring
    rw [hfac, ho2]
    have h4 : 4 * (1 - p) ≤ 4 := by linarith
    have hpw : 0 ≤ (condEta p ^ 2) ^ A.card := pow_nonneg he2n _
    have hsq0 : 0 ≤ (hiInd L C A - hiInd L C (insert j A)) ^ 2 := sq_nonneg _
    by_cases hAd : A.card ≤ d
    · simp only [hAd, ↓reduceIte] at hsq ⊢
      calc 4 * (1 - p) * (condEta p ^ 2) ^ A.card * (hiInd L C A - hiInd L C (insert j A)) ^ 2
          ≤ 4 * (condEta p ^ 2) ^ A.card * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h4 hpw) hsq hsq0 (by positivity)
        _ = 4 * (condEta p ^ 2) ^ A.card := by ring
    · simp only [hAd, ↓reduceIte] at hsq ⊢
      have : (hiInd L C A - hiInd L C (insert j A)) ^ 2 = 0 := le_antisymm hsq hsq0
      rw [this]
      simp
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [← Finset.mul_sum]
  have hcard : (C.erase j).card = q - 1 := by rw [Finset.card_erase_of_mem hj, hCq]
  have hb := sum_powerset_card_le_pow (s := C.erase j) (d := d) (by omega) he2n
  rw [hcard] at hb
  have hpd : (1 + condEta p ^ 2) ^ d = 1 / p ^ d := by
    rw [he2v, show 1 + (1 - p) / p = 1 / p by field_simp; ring, div_pow, one_pow]
  rw [hpd] at hb
  calc 4 * ∑ A ∈ (C.erase j).powerset, (if A.card ≤ d then (condEta p ^ 2) ^ A.card else 0)
      ≤ 4 * ((q - 1).choose d * (1 / p ^ d)) := by linarith
    _ = 4 * (q - 1).choose d / p ^ d := by ring

/-- `T ↦ T ∖ {j}` and `toggle`: the crossing condition for the pair through `T`. -/
lemma hiInd_ne_imp_mem_crossing {F : Finset (Finset ι)} {L : Finset ι → Finset (Finset ι)}
    {d : ℕ} (hL : LowFamilies F L d) {C : Finset ι} (hC : C ∈ F) (j : ι) (T : Finset ι)
    (h : hiInd L C (toggle j T ∩ C) ≠ hiInd L C (T ∩ C)) :
    C ∈ crossing F L j (T.erase j) := by
  have hsub : T.erase j ∩ C ⊆ insert j (T.erase j) ∩ C :=
    Finset.inter_subset_inter_right (Finset.subset_insert _ _)
  have hpair : (T ∩ C = T.erase j ∩ C ∧ toggle j T ∩ C = insert j (T.erase j) ∩ C)
      ∨ (T ∩ C = insert j (T.erase j) ∩ C ∧ toggle j T ∩ C = T.erase j ∩ C) := by
    by_cases hjT : j ∈ T
    · right
      refine ⟨by rw [Finset.insert_erase hjT], by simp [toggle, hjT]⟩
    · left
      refine ⟨by rw [Finset.erase_eq_of_notMem hjT],
        by simp [toggle, hjT]⟩
  simp only [crossing, Finset.mem_filter]
  refine ⟨hC, ?_⟩
  by_contra hc
  apply h
  have hsame : hiInd L C (T.erase j ∩ C) = hiInd L C (insert j (T.erase j) ∩ C) := by
    unfold hiInd
    by_cases h0 : T.erase j ∩ C ∈ L C
    · have h1 : insert j (T.erase j) ∩ C ∈ L C := by
        by_contra h1
        exact hc ⟨h0, h1⟩
      simp only [h0, h1, ↓reduceIte]
    · have h1 : insert j (T.erase j) ∩ C ∉ L C := fun h' => h0 (hL.down C hC _ h' _ hsub)
      simp only [h0, h1, ↓reduceIte]
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact hsame.symm
  · exact hsame

/-- **One fibre of the boundary** [GZ, (40)–(43)]: at the query basis state `(j, 1, w)`
and the database `U` outside `C`, the conditioned boundary has squared modulus at most
`4 C(q−1, d)/p^d` times the mass of the crossing databases of the fibre. -/
lemma normSq_bdry_le (hρ : IsBern ρ p) {q d : ℕ} (hdq : d < q) {F : Finset (Finset ι)}
    {L : Finset ι → Finset (Finset ι)} (hL : LowFamilies F L d) {C : Finset ι} (hC : C ∈ F)
    (hCq : C.card = q) (g : JVec (Finset ι) (QBasis ι Bool W)) (U : Finset ι) (j : ι) (w : W) :
    Complex.normSq (bdry ρ p L C g U (some j, some true, w))
      ≤ 4 * (q - 1).choose d / p ^ d * ∑ T ∈ fibre C U,
          (if C ∈ crossing F L j (T.erase j) then
            Complex.normSq (g T (some j, some true, w)) else 0) := by
  have hK : 0 ≤ 4 * ((q - 1).choose d : ℝ) / p ^ d := by
    have := hρ.pos
    positivity
  have hR : 0 ≤ ∑ T ∈ fibre C U, (if C ∈ crossing F L j (T.erase j) then
      Complex.normSq (g T (some j, some true, w)) else 0) :=
    Finset.sum_nonneg fun T _ => by split_ifs <;> simp [Complex.normSq_nonneg]
  rw [bdry, condDb_mul_apply]
  simp only [hiComm_sector hρ]
  by_cases hj : j ∈ C
  · -- reindex by `toggle j`, which preserves the fibre
    have hfib : ∀ T, toggle j T \ C = T \ C := by
      intro T
      unfold toggle
      split_ifs
      · rw [Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem (by simp [hj])]
      · rw [Finset.insert_sdiff_of_mem _ hj]
    have hcap : ∀ T, toggle j T ∩ C = toggle j (T ∩ C) := by
      intro T
      unfold toggle
      by_cases hjT : j ∈ T
      · simp [hjT, hj, Finset.erase_inter]
      · simp [hjT, hj, Finset.insert_inter_of_mem hj]
    set κ : Finset ι → ℝ := fun T => offCoef p * (-condEta p) ^ (toggle j T ∩ C).card
      * (hiInd L C (toggle j T ∩ C) - hiInd L C (T ∩ C))
    have hre : ∑ S ∈ fibre C U, (((-condEta p) ^ (S ∩ C).card : ℝ) : ℂ)
        * ((offCoef p : ℂ) * ((hiInd L C (S ∩ C) - hiInd L C (toggle j S ∩ C) : ℝ) : ℂ)
          * g (toggle j S) (some j, some true, w))
        = ∑ T ∈ fibre C U, (κ T : ℂ)
          * (if C ∈ crossing F L j (T.erase j) then g T (some j, some true, w) else 0) := by
      refine Finset.sum_nbij' (toggle j) (toggle j) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [mem_fibre] at hS ⊢
        rw [hfib, hS]
      · intro S hS
        simp only [mem_fibre] at hS ⊢
        rw [hfib, hS]
      · intro S _
        exact toggle_toggle j S
      · intro S _
        exact toggle_toggle j S
      · intro S _
        simp only [κ, toggle_toggle]
        split_ifs with hcr
        · push_cast
          ring
        · have : hiInd L C (S ∩ C) = hiInd L C (toggle j S ∩ C) := by
            by_contra hne
            refine hcr (hiInd_ne_imp_mem_crossing hL hC j (toggle j S) ?_)
            rw [toggle_toggle]
            exact hne
          rw [this, sub_self]
          simp
    rw [hre]
    refine (normSq_sum_mul_le _ _ _).trans ?_
    have hw : ∑ T ∈ fibre C U, κ T ^ 2 ≤ 4 * (q - 1).choose d / p ^ d := by
      refine le_trans (le_of_eq ?_) ((sum_fibre_le C U (fun B => (offCoef p *
        (-condEta p) ^ (toggle j B).card * (hiInd L C (toggle j B) - hiInd L C B)) ^ 2)
        (fun _ => sq_nonneg _)).trans (sum_bdryWeight_le hρ.pos hρ.lt_one hdq hL hC hCq hj))
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [κ, hcap]
    have hz : ∑ T ∈ fibre C U, Complex.normSq
        (if C ∈ crossing F L j (T.erase j) then g T (some j, some true, w) else 0)
        = ∑ T ∈ fibre C U, (if C ∈ crossing F L j (T.erase j) then
          Complex.normSq (g T (some j, some true, w)) else 0) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [hz]
    exact mul_le_mul_of_nonneg_right hw hR
  · -- `j ∉ C`: the query does not move `S ∩ C`
    have hzero : ∀ S, hiInd L C (S ∩ C) - hiInd L C (toggle j S ∩ C) = 0 := by
      intro S
      have : toggle j S ∩ C = S ∩ C := by
        unfold toggle
        split_ifs
        · rw [Finset.erase_inter, Finset.erase_eq_of_notMem (by simp [hj])]
        · rw [Finset.insert_inter_of_notMem hj]
      rw [this, sub_self]
    simp only [hzero, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      map_zero]
    exact mul_nonneg hK hR

/-- **The boundary crossing bound** [GZ, Lemma 3.8, (38)]: for every vector `g` of database
coefficients, `∑_{C∈F} ‖B_C g‖² ≤ 4 C(q−1, d) δ p^{−d} ⟨g|C(N, i)|g⟩`. (GZ state it averaged
over `F`, with `1/|F|` on both sides.) -/
theorem sum_jNormSq_boundary_le (hρ : IsBern ρ p) {q d i : ℕ} (hdq : d < q) {δ : ℝ}
    (hδ : 0 ≤ δ) (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q)
    (L : Finset ι → Finset (Finset ι)) (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    (g : JVec (Finset ι) (QBasis ι Bool W)) :
    ∑ C ∈ F, jNormSq (bdry ρ p L C g) ≤ 4 * (q - 1).choose d * δ / p ^ d * dbMoment i g := by
  set K : ℝ := 4 * (q - 1).choose d / p ^ d with hK_def
  have hK : 0 ≤ K := by
    have := hρ.pos
    positivity
  -- only the sectors contribute
  have hsec : ∀ C, jNormSq (bdry ρ p L C g)
      = ∑ U, ∑ j, ∑ w, Complex.normSq (bdry ρ p L C g U (some j, some true, w)) := by
    intro C
    simp only [jNormSq, qNormSq_def]
    refine Finset.sum_congr rfl fun U _ => ?_
    refine sum_eq_sum_sector _ fun b hb => ?_
    rw [bdry, condDb_mul_apply]
    simp only [hiComm_of_not_sector hρ L C g _ b hb, mul_zero, Finset.sum_const_zero, map_zero]
  calc ∑ C ∈ F, jNormSq (bdry ρ p L C g)
      = ∑ C ∈ F, ∑ U, ∑ j, ∑ w, Complex.normSq (bdry ρ p L C g U (some j, some true, w)) :=
        Finset.sum_congr rfl fun C _ => hsec C
    _ ≤ ∑ C ∈ F, ∑ U, ∑ j, ∑ w, K * ∑ T ∈ fibre C U,
          (if C ∈ crossing F L j (T.erase j) then
            Complex.normSq (g T (some j, some true, w)) else 0) :=
        Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun w _ => normSq_bdry_le hρ hdq hL hC (hFq C hC) g U j w
    _ = K * ∑ j, ∑ w, ∑ T, ∑ C ∈ F, (if C ∈ crossing F L j (T.erase j) then
            Complex.normSq (g T (some j, some true, w)) else 0) := by
        simp only [← Finset.mul_sum]
        congr 1
        calc ∑ C ∈ F, ∑ U, ∑ j, ∑ w, ∑ T ∈ fibre C U, (if C ∈ crossing F L j (T.erase j) then
              Complex.normSq (g T (some j, some true, w)) else 0)
            = ∑ C ∈ F, ∑ j, ∑ w, ∑ U, ∑ T ∈ fibre C U, (if C ∈ crossing F L j (T.erase j) then
              Complex.normSq (g T (some j, some true, w)) else 0) := by
                refine Finset.sum_congr rfl fun C _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ C ∈ F, ∑ j, ∑ w, ∑ T, (if C ∈ crossing F L j (T.erase j) then
              Complex.normSq (g T (some j, some true, w)) else 0) := by
                refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun w _ => sum_sum_fibre C _
          _ = ∑ j, ∑ w, ∑ T, ∑ C ∈ F, (if C ∈ crossing F L j (T.erase j) then
              Complex.normSq (g T (some j, some true, w)) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_comm]
    _ ≤ K * ∑ j, ∑ w, ∑ T, δ * (T.card.choose i : ℝ)
          * Complex.normSq (g T (some j, some true, w)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ =>
          Finset.sum_le_sum fun T _ => ?_
        have hsubF : crossing F L j (T.erase j) ⊆ F := Finset.filter_subset _ _
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_eq_right.mpr hsubF]
        have h1 := hcross j (T.erase j) (Finset.notMem_erase j T)
        have h2 : ((T.erase j).card.choose i : ℝ) ≤ T.card.choose i := by
          exact_mod_cast Nat.choose_le_choose i (Finset.card_erase_le)
        have h3 := Complex.normSq_nonneg (g T (some j, some true, w))
        calc ((crossing F L j (T.erase j)).card : ℝ) * Complex.normSq (g T (some j, some true, w))
            ≤ δ * ((T.erase j).card.choose i : ℝ) * Complex.normSq (g T (some j, some true, w)) :=
              mul_le_mul_of_nonneg_right h1 h3
          _ ≤ δ * (T.card.choose i : ℝ) * Complex.normSq (g T (some j, some true, w)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hδ) h3
    _ = K * δ * ∑ j, ∑ w, ∑ T, (T.card.choose i : ℝ)
          * Complex.normSq (g T (some j, some true, w)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun T _ => ?_
        ring
    _ ≤ K * δ * dbMoment i g := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hδ)
        rw [dbMoment_eq_sum]
        exact sum_sector_le (fun b => ∑ T, (T.card.choose i : ℝ) * Complex.normSq (g T b))
          fun b => Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _)
            (Complex.normSq_nonneg _)
    _ = 4 * (q - 1).choose d * δ / p ^ d * dbMoment i g := by
        rw [hK_def]
        ring

/-! ## The certificate search theorem -/

/-- The low term of Lemma 3.6: `‖T_C Π_lo h‖² ≤ (2^q/p^d) ‖h‖²` [GZ, Lemma 3.7]. -/
lemma jNormSq_condDb_loDiag_le_sq (hp0 : 0 < p) (hp1 : p < 1) {q d : ℕ}
    {F : Finset (Finset ι)} (hFq : ∀ C ∈ F, C.card = q) {L : Finset ι → Finset (Finset ι)}
    (hL : LowFamilies F L d) {B : Type} [Fintype B] [DecidableEq B] :
    ∀ C ∈ F, ∀ h : JVec (Finset ι) B,
      jNormSq (condDb p C * (loDiag L C * h)) ≤ Real.sqrt (2 ^ q / p ^ d) ^ 2 * jNormSq h := by
  intro C hC h
  rw [Real.sq_sqrt (by positivity)]
  refine (jNormSq_condDb_loDiag_le L C h).trans
    (mul_le_mul_of_nonneg_right ?_ (jNormSq_nonneg h))
  have := sum_lowWeight_le hp0 hp1 L C (hL.card_le C hC)
  rw [hFq C hC] at this
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pow_mul, condEta_sq hp0 hp1]

/-- Progress after `t` queries, from Lemmas 3.4, 3.6 and 3.8 and `κ_0 = 0`. -/
lemma progress_le_sum (hρ : IsBern ρ p) {q d i : ℕ} (hdq : d < q) {δ : ℝ} (hδ : 0 ≤ δ)
    (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q) (L : Finset ι → Finset (Finset ι))
    (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    {O : Type} (A : QAlg ι Bool O W) (t : ℕ) :
    progress F L p (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
      ≤ ∑ s ∈ Finset.range t, Real.sqrt ((F.card : ℝ)⁻¹ * (4 * (q - 1).choose d * δ / p ^ d
          * ((s.choose i : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ i))) := by
  induction t with
  | zero =>
    rw [progress_zero hρ F L hL]
    simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    refine (progress_succ_le hρ F L A t).trans (add_le_add ih (Real.sqrt_le_sqrt ?_))
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine (sum_jNormSq_boundary_le hρ hdq hδ F hFq L hL hcross _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by have := hρ.pos; positivity)
    rw [dbMat_mul_wsOp, dbMoment_wsOp hadAns_mem_unitaryGroup]
    exact dbMoment_jointXorState_le hρ A t i

/-- `p^{d − i/2} = p^d/√p^i`. -/
lemma rpow_sub_half (hp : 0 < p) (d i : ℕ) :
    p ^ ((d : ℝ) - i / 2) = p ^ d / Real.sqrt p ^ i := by
  rw [Real.rpow_sub hp, Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
  congr 2
  ring

/-- `t √(t^i) = t^{(i+2)/2}`. -/
lemma mul_sqrt_pow_eq_rpow (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    t * Real.sqrt (t ^ i) = t ^ (((i : ℝ) + 2) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht,
    show ((i : ℝ) + 2) / 2 = 1 + (i : ℝ) * (1 / 2) by ring,
    Real.rpow_add' ht (by positivity), Real.rpow_one]

/-- The increment of progress at step `s`, in GZ's constant: with
`K = 2^{i+2} C(q−1, d) δ/(i! |F| p^{d−i/2})`, the squared increment is at most `K s^i`. -/
lemma increment_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℝ} (hn : 0 < n) {Cq δ : ℝ} (hCq : 0 ≤ Cq)
    (hδ : 0 ≤ δ) (d i s : ℕ) :
    n⁻¹ * (4 * Cq * δ / p ^ d * ((s.choose i : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ i))
      ≤ 2 ^ (i + 2) * Cq * δ / (i.factorial * n * p ^ ((d : ℝ) - i / 2)) * (s : ℝ) ^ i := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hch : (s.choose i : ℝ) ≤ (s : ℝ) ^ i / i.factorial := Nat.choose_le_pow_div i s
  have hroot : 2 * Real.sqrt (p * (1 - p)) ≤ 2 * Real.sqrt p := by
    have : p * (1 - p) ≤ p := by nlinarith
    linarith [Real.sqrt_le_sqrt this]
  have hpow : (2 * Real.sqrt (p * (1 - p))) ^ i ≤ (2 * Real.sqrt p) ^ i :=
    pow_le_pow_left₀ (by positivity) hroot i
  have hA : 0 ≤ n⁻¹ * (4 * Cq * δ / p ^ d) := by positivity
  calc n⁻¹ * (4 * Cq * δ / p ^ d * ((s.choose i : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ i))
      = n⁻¹ * (4 * Cq * δ / p ^ d) * ((s.choose i : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ i) := by
        ring
    _ ≤ n⁻¹ * (4 * Cq * δ / p ^ d) * ((s : ℝ) ^ i / i.factorial * (2 * Real.sqrt p) ^ i) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hch hpow (by positivity) (by positivity)) hA
    _ = 2 ^ (i + 2) * Cq * δ / (i.factorial * n * p ^ ((d : ℝ) - i / 2)) * (s : ℝ) ^ i := by
        rw [rpow_sub_half hp0, mul_pow, pow_add]
        have hf : (i.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-- **The certificate search theorem** [GZ, Theorem 3.1]. Let `0 ≤ d < q`, `i ≥ 0`, `δ ≥ 0`;
let `F` be a family of `q`-sets of coordinates with low families `L` (nonempty, downward
closed, of sets with at most `d` elements) such that `|F(j, S)| ≤ δ C(|S|, i)` for all `j ∉ S`.
Then for independent Bernoulli(`p`) bits, `0 < p < 1`, every algorithm with `t` XOR queries has
average success `σ` (outputting a certificate of `F` all of whose bits are one) with
`√(σ/(|F|p^q)) ≤ √(2^q/(|F|p^d)) + √(2^{i+2} C(q−1, d) δ/(i! |F| p^{d−i/2})) t^{(i+2)/2}`. -/
theorem certificate_search {q d i : ℕ} (hdq : d < q) {δ : ℝ} (hδ : 0 ≤ δ)
    (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q) (L : Finset ι → Finset (Finset ι))
    (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) :
    Real.sqrt ((FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F)
        / (F.card * p ^ q))
      ≤ Real.sqrt (2 ^ q / (F.card * p ^ d))
        + Real.sqrt (2 ^ (i + 2) * (q - 1).choose d * δ
            / (i.factorial * F.card * p ^ ((d : ℝ) - i / 2))) * (t : ℝ) ^ (((i : ℝ) + 2) / 2) := by
  have hρ : IsBern (FinDist.bern p hp0.le hp1.le : FinDist (ι → Bool)) p := isBern_bern hp0 hp1
  rcases Nat.eq_zero_or_pos F.card with hF0 | hFpos
  · rw [hF0, Nat.cast_zero, zero_mul, div_zero, Real.sqrt_zero]
    positivity
  have hFr : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFpos
  have h1 := sqrt_success_le hρ F hFq L (Real.sqrt_nonneg _)
    (jNormSq_condDb_loDiag_le_sq hp0 hp1 hFq hL) A t
  have hΛ : Real.sqrt (2 ^ q / p ^ d) / Real.sqrt F.card
      = Real.sqrt (2 ^ q / (F.card * p ^ d)) := by
    rw [← Real.sqrt_div' _ hFr.le, div_div, mul_comm]
  rw [hΛ] at h1
  refine h1.trans (add_le_add_right ?_ _)
  set K := 2 ^ (i + 2) * ((q - 1).choose d : ℝ) * δ
    / (i.factorial * F.card * p ^ ((d : ℝ) - i / 2)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK, rpow_sub_half hp0]
    positivity
  refine (progress_le_sum hρ hdq hδ F hFq L hL hcross A t).trans ?_
  have hterm : ∀ s ∈ Finset.range t, Real.sqrt ((F.card : ℝ)⁻¹ * (4 * (q - 1).choose d * δ / p ^ d
      * ((s.choose i : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ i)))
      ≤ Real.sqrt K * Real.sqrt ((t : ℝ) ^ i) := by
    intro s hs
    rw [← Real.sqrt_mul hK0]
    refine Real.sqrt_le_sqrt ((increment_le hp0 hp1 hFr (Nat.cast_nonneg _) hδ d i s).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ i) hK0
    exact_mod_cast (Finset.mem_range.mp hs).le
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
    mul_sqrt_pow_eq_rpow _ (Nat.cast_nonneg t)]

/-- **The query bound for certificate search** [GZ, Corollary 3.2]: in the setting of
`certificate_search` with `δ > 0`, if `|F| p^q = 1` and `σ ≥ 2^{q+2} p^{q−d}`, then
`t ≥ (i! σ/(2^{i+4} C(q−1, d) δ p^{q−d+i/2}))^{1/(i+2)}`. -/
theorem certificate_search_queries {q d i : ℕ} (hdq : d < q) {δ : ℝ} (hδ : 0 < δ)
    (F : Finset (Finset ι)) (hFq : ∀ C ∈ F, C.card = q) (L : Finset ι → Finset (Finset ι))
    (hL : LowFamilies F L d)
    (hcross : ∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose i))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hFp : (F.card : ℝ) * p ^ q = 1)
    (hσ : 2 ^ (q + 2) * p ^ (q - d)
      ≤ (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F)) :
    ((i.factorial : ℝ) * (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x)
        (Found F) / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ ((q : ℝ) - d + i / 2)))
        ^ (1 / ((i : ℝ) + 2)) ≤ t := by
  set σ := (FinDist.bern p hp0.le hp1.le : FinDist (ι → Bool)).avgXorSuccessProb A t
    (fun x => x) (Found F) with hσdef
  have H := certificate_search hdq hδ.le F hFq L hL hcross hp0 hp1 A t
  rw [← hσdef, hFp, div_one] at H
  have hFeq : (F.card : ℝ) = (p ^ q)⁻¹ := eq_inv_of_mul_eq_one_left hFp
  have hpq : p ^ q ≠ 0 := pow_ne_zero _ hp0.ne'
  have hpd : p ^ d ≠ 0 := pow_ne_zero _ hp0.ne'
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  have hC : 0 < ((q - 1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- the first term is at most `√σ/2`
  have hfirst : Real.sqrt (2 ^ q / (F.card * p ^ d)) ≤ Real.sqrt σ / 2 := by
    have e : 2 ^ q / ((F.card : ℝ) * p ^ d) = 2 ^ q * p ^ (q - d) := by
      rw [hFeq, pow_sub₀ p hp0.ne' hdq.le]
      field_simp
    rw [e, show Real.sqrt σ / 2 = Real.sqrt (σ / 4) by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc 2 ^ q * p ^ (q - d) * 4 = 2 ^ (q + 2) * p ^ (q - d) := by ring
      _ ≤ σ := hσ
  -- the second constant
  set e : ℝ := (q : ℝ) - d + i / 2 with he
  set M : ℝ := 2 ^ (i + 2) * (q - 1).choose d * δ * p ^ e / i.factorial with hM
  have hpe : 0 < p ^ e := Real.rpow_pos_of_pos hp0 e
  have hM0 : 0 < M := by positivity
  have hsecond : 2 ^ (i + 2) * ((q - 1).choose d : ℝ) * δ
      / (i.factorial * F.card * p ^ ((d : ℝ) - i / 2)) = M := by
    have hsplit : p ^ e = p ^ q / p ^ ((d : ℝ) - i / 2) := by
      rw [he, show (q : ℝ) - d + i / 2 = (q : ℝ) - ((d : ℝ) - i / 2) by ring, Real.rpow_sub hp0,
        Real.rpow_natCast]
    have hpos : 0 < p ^ ((d : ℝ) - i / 2) := Real.rpow_pos_of_pos hp0 _
    rw [hM, hsplit, hFeq]
    field_simp
  rw [hsecond] at H
  set r : ℝ := ((i : ℝ) + 2) / 2 with hr
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hhalf : Real.sqrt σ / 2 ≤ Real.sqrt M * (t : ℝ) ^ r := by linarith
  have hsq : σ / 4 ≤ M * (t : ℝ) ^ ((i : ℝ) + 2) := by
    have h2 := pow_le_pow_left₀ (by positivity) hhalf 2
    have htr : ((t : ℝ) ^ r) ^ 2 = (t : ℝ) ^ ((i : ℝ) + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht, hr]
      congr 1
      push_cast
      ring
    rw [div_pow, Real.sq_sqrt hσ0, mul_pow, Real.sq_sqrt hM0.le, htr] at h2
    calc σ / 4 = σ / 2 ^ 2 := by norm_num
      _ ≤ _ := h2
  have hX : (i.factorial : ℝ) * σ / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ e)
      ≤ (t : ℝ) ^ ((i : ℝ) + 2) := by
    have e2 : (i.factorial : ℝ) * σ / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ e)
        = σ / 4 / M := by
      rw [hM]
      have hf : (i.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [e2, div_le_iff₀ hM0, mul_comm]
    exact hsq
  have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  calc ((i.factorial : ℝ) * σ / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ e)) ^ (1 / ((i : ℝ) + 2))
      ≤ ((t : ℝ) ^ ((i : ℝ) + 2)) ^ (1 / ((i : ℝ) + 2)) :=
        Real.rpow_le_rpow (by positivity) hX (by positivity)
    _ = t := by
        rw [← Real.rpow_mul ht, mul_one_div_cancel hi2.ne', Real.rpow_one]

/-- **G1 of the plan, XOR model**: for `d < q`, `h ≥ 1` and every success threshold `σ₀ > 0`
there are `c > 0` and `p₀ > 0`, depending only on `q`, `d`, `h` and `σ₀`, such that for every
family of `q`-sets with low families of sets of at most `d` elements and crossing bound
`|F(j, S)| ≤ δ C(|S|, h − 1)`, `δ > 0`, every algorithm with average success at least `σ₀` at
bias `p = |F|^{−1/q} ≤ p₀` makes `t ≥ c (δ p^{q−d+(h−1)/2})^{−1/(h+1)}` XOR queries. -/
theorem certificate_search_lower (q d h : ℕ) (hdq : d < q) (hh : 1 ≤ h) (σ₀ : ℝ)
    (hσ₀ : 0 < σ₀) :
    ∃ c > 0, ∃ p₀ > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
      (L : Finset ι → Finset (Finset ι)) (δ p : ℝ) {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hp0 : 0 < p) (hp1 : p < 1),
      (∀ C ∈ F, C.card = q) → LowFamilies F L d → 0 < δ →
      (∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose (h - 1))) →
      (F.card : ℝ) * p ^ q = 1 → p ≤ p₀ →
      σ₀ ≤ (FinDist.bern p hp0.le hp1.le).avgXorSuccessProb A t (fun x => x) (Found F) →
      c * (δ * p ^ ((q : ℝ) - d + ((h : ℝ) - 1) / 2)) ^ (-1 / ((h : ℝ) + 1)) ≤ t := by
  set i := h - 1 with hi
  have hi' : ((i : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [hi, Nat.cast_sub hh, Nat.cast_one]
  have hC : 0 < ((q - 1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hqd : ((q - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - d ≠ 0)
  set a : ℝ := (i.factorial : ℝ) * σ₀ / (2 ^ (i + 4) * (q - 1).choose d) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨a ^ (1 / ((i : ℝ) + 2)), Real.rpow_pos_of_pos ha0 _,
    (σ₀ / 2 ^ (q + 2)) ^ (((q - d : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro ι _ _ F L δ p W _ _ A t hp0 hp1 hFq hL hδ hcross hFp hpp₀ hσ
  set σ := (FinDist.bern p hp0.le hp1.le : FinDist (ι → Bool)).avgXorSuccessProb A t
    (fun x => x) (Found F) with hσdef
  have hσ0 : 0 < σ := lt_of_lt_of_le hσ₀ hσ
  -- the success threshold of Corollary 3.2
  have hthr : 2 ^ (q + 2) * p ^ (q - d) ≤ σ := by
    have h1 : p ^ (q - d) ≤ ((σ₀ / 2 ^ (q + 2)) ^ (((q - d : ℕ) : ℝ)⁻¹)) ^ (q - d) :=
      pow_le_pow_left₀ hp0.le hpp₀ _
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at h1
    have h2 : 2 ^ (q + 2) * p ^ (q - d) ≤ σ₀ := by
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    linarith
  have H := certificate_search_queries hdq hδ F hFq L hL hcross hp0 hp1 A t hFp hthr
  rw [← hσdef] at H
  set e : ℝ := (q : ℝ) - d + i / 2 with he
  have he' : (q : ℝ) - d + ((h : ℝ) - 1) / 2 = e := by rw [he, hi']
  have hr' : -1 / ((h : ℝ) + 1) = -(1 / ((i : ℝ) + 2)) := by
    rw [hi', neg_div]
    congr 2
    ring
  rw [he', hr']
  have hb : 0 < δ * p ^ e := mul_pos hδ (Real.rpow_pos_of_pos hp0 e)
  refine le_trans (le_of_eq ?_) (le_trans (Real.rpow_le_rpow (by positivity)
    (show (i.factorial : ℝ) * σ₀ / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ e)
      ≤ (i.factorial : ℝ) * σ / (2 ^ (i + 4) * (q - 1).choose d * δ * p ^ e) by
      gcongr) (by positivity)) H)
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, ← Real.div_rpow ha0.le hb.le]
  congr 1
  rw [ha]
  field_simp

/-- **G1 of the plan, value-oracle model**: the same constants bound the number of value
queries, up to the factor `2` of the simulation of `t` value queries by `2t` XOR queries, two
XOR queries per value query (`A.simToXor t`, `avgXorSuccessProb_simToXor`). -/
theorem certificate_search_lower_std (q d h : ℕ) (hdq : d < q) (hh : 1 ≤ h) (σ₀ : ℝ)
    (hσ₀ : 0 < σ₀) :
    ∃ c > 0, ∃ p₀ > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι))
      (L : Finset ι → Finset (Finset ι)) (δ p : ℝ) {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg ι Bool (Finset ι) W) (t : ℕ) (hp0 : 0 < p) (hp1 : p < 1),
      (∀ C ∈ F, C.card = q) → LowFamilies F L d → 0 < δ →
      (∀ j S, j ∉ S → ((crossing F L j S).card : ℝ) ≤ δ * (S.card.choose (h - 1))) →
      (F.card : ℝ) * p ^ q = 1 → p ≤ p₀ →
      σ₀ ≤ (FinDist.bern p hp0.le hp1.le).avgSuccessProb A t (fun x => x) (Found F) →
      c * (δ * p ^ ((q : ℝ) - d + ((h : ℝ) - 1) / 2)) ^ (-1 / ((h : ℝ) + 1)) ≤ 2 * t := by
  obtain ⟨c, hc, p₀, hp₀, H⟩ := certificate_search_lower q d h hdq hh σ₀ hσ₀
  refine ⟨c, hc, p₀, hp₀, ?_⟩
  intro ι _ _ F L δ p W _ _ A t hp0 hp1 hFq hL hδ hcross hFp hpp₀ hσ
  rw [← avgXorSuccessProb_simToXor] at hσ
  have := H F L δ p (A.simToXor t) (2 * t) hp0 hp1 hFq hL hδ hcross hFp hpp₀ hσ
  push_cast at this
  exact this

/-! ## The hypotheses can hold -/

/-- For every family, the sets of at most `d` elements of each certificate form low families. -/
theorem lowFamilies_card_le (F : Finset (Finset ι)) (d : ℕ) :
    LowFamilies F (fun C => C.powerset.filter fun A => A.card ≤ d) d where
  nonempty _ _ := ⟨∅, by simp⟩
  down _ _ A hA A' hA' := by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨hA'.trans hA.1, (Finset.card_le_card hA').trans hA.2⟩
  card_le _ _ _ hA := (Finset.mem_filter.mp hA).2

/-- The crossing bound always holds with `i = 0` and `δ = |F|`, so the hypotheses of
`certificate_search` can be met for every family. -/
theorem crossing_card_le_card (F : Finset (Finset ι)) (L : Finset ι → Finset (Finset ι)) (j : ι)
    (S : Finset ι) : ((crossing F L j S).card : ℝ) ≤ (F.card : ℝ) * (S.card.choose 0) := by
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact_mod_cast Finset.card_filter_le _ _

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
