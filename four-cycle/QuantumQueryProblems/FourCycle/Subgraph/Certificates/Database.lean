import QuantumQueryComplexity.Quantum.Records.BiasedBudget
import QuantumQueryComplexity.Quantum.JointState.Success
import QuantumQueryComplexity.Quantum.Transfer.Lemma

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Certificate search: the database basis of biased bits

The certificate track (G1 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 7) formalizes
the certificate search theorem of Gilani and Zhou [GZ], *Superlinear Quantum Query Lower Bounds
for Subgraph Detection*, arXiv 2609.40263v2, Section 3. This module holds the compressed-oracle
part of the argument [GZ, Section 3.1]: the database register, the query in the database basis,
and the moments of the database size (Lemma 3.4 of [GZ]).

**The model.** The input is a string `x : ι → Bool` of independent Bernoulli(`p`) bits,
`0 < p < 1`: a law `ρ` with `IsBern ρ p` (the library's `FinDist.bern p`, `isBern_bern`). Joint
vectors live on the input register `ρ.Supp` (every string, as the law has full support) tensored
with the workspace, in the library's square-root weighted coordinates (`JVec`).

**The database basis.** The database `S ⊆ ι` is the record basis vector `FinDist.bernVec p S`
of `Records/BiasedBudget`: `|η_p⟩ = √p|0⟩ − √(1−p)|1⟩` on `S` and `|ω_p⟩ = √(1−p)|0⟩ + √p|1⟩`
elsewhere. These are the decompressions `F|S⟩` of [GZ, (16)] (`S|ξ⟩ = η_p`, `S|⊥⟩ = ω_p`). The
matrix `dbMat ρ p` has these vectors as rows, so `dbMat ρ p * f` is the vector of database
coefficients of `f` (GZ's compressed state `(I ⊗ F†)f`). It is unitary
(`dbMat_mul_conjTranspose`, `conjTranspose_mul_dbMat`), hence Parseval (`jNormSq_dbMat_mul`).

**The query.** The phase query on the sector `(j, 1)` multiplies by `(−1)^{x_j}`; on the database
coordinate `j` it acts by `R_j = [[1−2p, 2√(p(1−p))], [2√(p(1−p)), 2p−1]]` [GZ, (18)], and it
fixes the other coordinates (`dbMat_mul_jOracle_phase_sector`); off the sectors it is the
identity (`dbMat_mul_jOracle_phase_of_not_sector`). The library's XOR oracle is the Hadamard
conjugate of the phase oracle (`jOracle_xor_eq_hadAns_phase`), and the Hadamard gate acts on the
workspace. The initial state is the empty database (`dbMat_mul_jointXorState_zero`).

**Moments of the database size** [GZ, Lemma 3.4]. `dbMoment k g = ∑_S C(|S|, k) ‖g_S‖²` is
`⟨C(N, k)⟩`. One query raises it by at most `2√(p(1−p))⟨C(N, k − 1)⟩`
(`dbMoment_jOracle_xor_succ_le`, [GZ, (23)]), so after `t` queries
`⟨C(N, k)⟩ ≤ C(t, k)(2√(p(1−p)))^k` (`dbMoment_jointXorState_le`).

The proof of the one-query step is GZ's: on a pair `(S, S ∪ {j})` the query acts by `R_j`, a
real orthogonal matrix (a reflection, of determinant `−1`), which preserves `|u|² + |v|²`. The
squared modulus `|v|²` of the second component changes by at most `2√(p(1−p))(|u|² + |v|²)`
[GZ, (22)], and the moment changes by that change multiplied by the binomial-weight difference
`C(|S|+1, k) − C(|S|, k) = C(|S|, k−1)`. It is done one workspace basis state at a time, where
`u` and `v` are complex numbers.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity QuantumQueryComplexity.FinDist
open scoped Matrix
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Bernoulli laws -/

/-- `ρ` is the product law of independent Bernoulli(`p`) bits, with `0 < p < 1`. -/
structure IsBern (ρ : FinDist (ι → Bool)) (p : ℝ) : Prop where
  pos : 0 < p
  lt_one : p < 1
  mass_eq : ∀ x, ρ.mass x = bernMass p x

/-- The library's product Bernoulli law. -/
theorem isBern_bern {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsBern (FinDist.bern p hp0.le hp1.le : FinDist (ι → Bool)) p :=
  ⟨hp0, hp1, fun x => FinDist.bern_mass _ _ x⟩

variable {ρ : FinDist (ι → Bool)} {p : ℝ}

theorem IsBern.mass_pos (hρ : IsBern ρ p) (x : ι → Bool) : 0 < ρ.mass x := by
  rw [hρ.mass_eq]
  exact Finset.prod_pos fun i _ => by
    split_ifs
    · exact hρ.pos
    · linarith [hρ.lt_one]

/-! ## One bit -/

/-- `(√p)² = p` in `ℂ`. -/
lemma sqrtC_mul_self {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = r := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- The record factor of coordinate `i`: `η_p` if `i ∈ S`, `ω_p` otherwise. -/
noncomputable def recFac (p : ℝ) (S : Finset ι) (i : ι) (a : Bool) : ℂ :=
  if i ∈ S then bernEta p a else bernOmega p a

lemma bernVec_eq_prod (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    bernVec p S x = ∏ i, recFac p S i (x i) := rfl

lemma star_recFac (p : ℝ) (S : Finset ι) (i : ι) (a : Bool) :
    star (recFac p S i a) = recFac p S i a := by
  unfold recFac bernEta bernOmega
  split_ifs <;> simp [Complex.conj_ofReal]

lemma star_bernVec (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    star (bernVec p S x) = bernVec p S x := by
  rw [bernVec_eq_prod, star_prod]
  exact Finset.prod_congr rfl fun i _ => star_recFac p S i (x i)

/-- One coordinate of the orthonormality: `∑_a f(a) g(a) = [f = g]` for `f, g ∈ {ω_p, η_p}`. -/
lemma sum_recFac_mul_recFac (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S T : Finset ι) (i : ι) :
    ∑ a, recFac p S i a * recFac p T i a = if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
  have hp := sqrtC_mul_self hp0
  have hq := sqrtC_mul_self (sub_nonneg.mpr hp1)
  push_cast at hq
  unfold recFac bernEta bernOmega
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [hS, hT, Fintype.sum_bool, ↓reduceIte, iff_self, iff_false, false_iff,
      not_true_eq_false, Bool.false_eq_true] <;>
    first | ring1 | linear_combination hp + hq

/-- **Product sums.** A sum over strings of a product weight times two record basis vectors is a
product of one-bit sums. -/
lemma sum_prod_mul_bernVec_mul (p : ℝ) (w : ι → Bool → ℂ) (S T : Finset ι) :
    ∑ x : ι → Bool, (∏ i, w i (x i)) * bernVec p S x * bernVec p T x
      = ∏ i, ∑ a, w i a * recFac p S i a * recFac p T i a := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bernVec_eq_prod, ← Finset.prod_mul_distrib]

/-- A product of indicators of agreement is the indicator of equality. -/
lemma prod_ite_iff (S T : Finset ι) :
    (∏ i, (if (i ∈ S ↔ i ∈ T) then (1 : ℂ) else 0)) = if S = T then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h' => absurd h' hi)

/-- **Orthonormality** of the record basis vectors. -/
theorem sum_bernVec_mul_bernVec (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S T : Finset ι) :
    ∑ x : ι → Bool, bernVec p S x * bernVec p T x = if S = T then 1 else 0 := by
  have h := sum_prod_mul_bernVec_mul p (fun _ _ => 1) S T
  simp only [Finset.prod_const_one, one_mul] at h
  rw [h, ← prod_ite_iff]
  exact Finset.prod_congr rfl fun i _ => sum_recFac_mul_recFac hp0 hp1 S T i

/-! ## The database matrix -/

/-- **The database transform**: row `S` is the record basis vector with records exactly at `S`,
so `dbMat ρ p * f` lists the database coefficients of `f`. -/
noncomputable def dbMat (ρ : FinDist (ι → Bool)) (p : ℝ) : Matrix (Finset ι) ρ.Supp ℂ :=
  fun S x => bernVec p S x.1

lemma dbMat_apply (S : Finset ι) (x : ρ.Supp) : dbMat ρ p S x = bernVec p S x.1 := rfl

/-- The database basis is orthonormal: `Φ Φ† = 1`. -/
theorem dbMat_mul_conjTranspose (hρ : IsBern ρ p) : dbMat ρ p * (dbMat ρ p)ᴴ = 1 := by
  ext S T
  simp only [Matrix.mul_apply, conjTranspose_apply, dbMat_apply, star_bernVec]
  rw [sum_supp_eq_univ hρ.mass_pos (fun x => bernVec p S x * bernVec p T x),
    sum_bernVec_mul_bernVec hρ.pos.le hρ.lt_one.le, Matrix.one_apply]

/-- The database basis is complete: `Φ† Φ = 1`. -/
theorem conjTranspose_mul_dbMat (hρ : IsBern ρ p) : (dbMat ρ p)ᴴ * dbMat ρ p = 1 := by
  have hcard : Fintype.card (Finset ι) = Fintype.card ρ.Supp := by
    rw [Fintype.card_finset, Fintype.card_congr (Equiv.subtypeUnivEquiv hρ.mass_pos),
      Fintype.card_fun, Fintype.card_bool]
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp
    (dbMat_mul_conjTranspose hρ)

/-- **Parseval** in the database basis. -/
theorem jNormSq_dbMat_mul (hρ : IsBern ρ p) {B : Type} [Fintype B] [DecidableEq B]
    (f : JVec ρ.Supp B) :
    jNormSq (dbMat ρ p * f) = jNormSq f :=
  jNormSq_mul_of_isometry (conjTranspose_mul_dbMat hρ) f

/-- Reconstruction from the database coefficients. -/
theorem conjTranspose_dbMat_mul_dbMat_mul (hρ : IsBern ρ p) {B : Type} [Fintype B]
    [DecidableEq B] (f : JVec ρ.Supp B) : (dbMat ρ p)ᴴ * (dbMat ρ p * f) = f := by
  rw [← Matrix.mul_assoc, conjTranspose_mul_dbMat hρ, Matrix.one_mul]

/-- Workspace operators act on database coefficients row by row. -/
theorem dbMat_mul_wsOp {B : Type} [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (f : JVec ρ.Supp B) :
    dbMat ρ p * wsOp U f = wsOp U (dbMat ρ p * f) :=
  mul_wsOp _ _ _

/-! ## The initial state -/

/-- `√ρ(x)` is the empty-database vector `ω_p^{⊗ι}`. -/
lemma ket_eq_bernVec_empty (hρ : IsBern ρ p) (x : ρ.Supp) : ρ.ket x = bernVec p ∅ x.1 := by
  have h0 := hρ.pos.le
  have h1 := sub_nonneg.mpr hρ.lt_one.le
  rw [FinDist.ket, hρ.mass_eq, bernMass, Real.sqrt_prod _ fun i _ => by split_ifs <;> assumption,
    bernVec_eq_prod]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [recFac, Finset.notMem_empty, ↓reduceIte, bernOmega]
  split_ifs <;> rfl

/-- **The initial compressed state is the empty database** [GZ, Lemma 3.3]:
`Φ Ψ₀ = |∅⟩ ⊗ U₀|init⟩`. -/
theorem dbMat_mul_jointXorState_zero (hρ : IsBern ρ p) {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool O W) :
    dbMat ρ p * ρ.jointXorState (fun x => x) A 0
      = fun S => if S = ∅ then A.step 0 *ᵥ A.init else 0 := by
  ext S b
  rw [Matrix.mul_apply, FinDist.jointXorState_zero]
  simp only [Pi.smul_apply, smul_eq_mul, dbMat_apply, ket_eq_bernVec_empty hρ, ← mul_assoc]
  rw [← Finset.sum_mul, sum_supp_eq_univ hρ.mass_pos (fun x => bernVec p S x * bernVec p ∅ x),
    sum_bernVec_mul_bernVec hρ.pos.le hρ.lt_one.le]
  split_ifs <;> simp

/-! ## The query in the database basis -/

/-- The coordinate `j` toggled in the database `S`. -/
def toggle (j : ι) (S : Finset ι) : Finset ι := if j ∈ S then S.erase j else insert j S

lemma mem_toggle_of_ne {j i : ι} (h : i ≠ j) (S : Finset ι) : i ∈ toggle j S ↔ i ∈ S := by
  unfold toggle
  split_ifs <;> simp [h]

lemma toggle_toggle (j : ι) (S : Finset ι) : toggle j (toggle j S) = S := by
  unfold toggle
  by_cases h : j ∈ S
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

lemma toggle_ne (j : ι) (S : Finset ι) : toggle j S ≠ S := by
  unfold toggle
  split_ifs with h
  · exact fun e => Finset.notMem_erase j S (by rw [e]; exact h)
  · exact fun e => h (e ▸ Finset.mem_insert_self j S)

/-- The diagonal entry of `R_j` at the database `S`: `2p − 1` if `j ∈ S`, `1 − 2p` otherwise. -/
noncomputable def phaseCoef (p : ℝ) (j : ι) (S : Finset ι) : ℝ :=
  if j ∈ S then 2 * p - 1 else 1 - 2 * p

/-- The off-diagonal entry `2√p√(1 − p) = 2√(p(1 − p))` of `R_j`. -/
noncomputable def offCoef (p : ℝ) : ℝ := 2 * Real.sqrt p * Real.sqrt (1 - p)

lemma offCoef_nonneg (p : ℝ) : 0 ≤ offCoef p :=
  mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma offCoef_eq (hp0 : 0 ≤ p) : offCoef p = 2 * Real.sqrt (p * (1 - p)) := by
  rw [offCoef, Real.sqrt_mul hp0, mul_assoc]

/-- **The phase `(−1)^{x_j}` in the database basis** [GZ, (18)]: it maps the database `S` to
`R_j` applied on coordinate `j`. -/
lemma phase_mul_bernVec (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ι) (S : Finset ι) (x : ι → Bool) :
    (if x j then -1 else 1) * bernVec p S x
      = (phaseCoef p j S : ℂ) * bernVec p S x + (offCoef p : ℂ) * bernVec p (toggle j S) x := by
  have hp := sqrtC_mul_self hp0
  have hq := sqrtC_mul_self (sub_nonneg.mpr hp1)
  push_cast at hq
  rw [bernVec_eq_prod, bernVec_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => recFac p (toggle j S) i (x i))
      (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, recFac p (toggle j S) i (x i)
      = ∏ i ∈ Finset.univ.erase j, recFac p S i (x i) :=
    Finset.prod_congr rfl fun i hi => by
      simp only [recFac, mem_toggle_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  have hj : (if x j then -1 else 1) * recFac p S j (x j)
      = (phaseCoef p j S : ℂ) * recFac p S j (x j)
        + (offCoef p : ℂ) * recFac p (toggle j S) j (x j) := by
    unfold recFac phaseCoef offCoef toggle bernEta bernOmega
    by_cases hS : j ∈ S <;> cases hxj : x j <;>
      simp only [hS, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        Finset.mem_insert_self, Bool.false_eq_true] <;>
      push_cast <;>
      first
      | linear_combination (-2 * ((Real.sqrt p : ℝ) : ℂ)) * hq
      | linear_combination (-2 * ((Real.sqrt (1 - p) : ℝ) : ℂ)) * hp
      | linear_combination (2 * ((Real.sqrt p : ℝ) : ℂ)) * hq
  linear_combination (∏ i ∈ Finset.univ.erase j, recFac p S i (x i)) * hj

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The phase query on a sector, in the database basis** [GZ, (18)]: on the sector `(j, 1)`
the query acts on the database coordinate `j` by `R_j` and fixes the others. -/
theorem dbMat_mul_jOracle_phase_sector (hρ : IsBern ρ p) (f : JVec ρ.Supp (QBasis ι Bool W))
    (S : Finset ι) (j : ι) (w : W) :
    (dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) f) S (some j, some true, w)
      = (phaseCoef p j S : ℂ) * (dbMat ρ p * f) S (some j, some true, w)
        + (offCoef p : ℂ) * (dbMat ρ p * f) (toggle j S) (some j, some true, w) := by
  simp only [Matrix.mul_apply, dbMat_apply, jOracle, phaseOracleMat, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := phase_mul_bernVec hρ.pos.le hρ.lt_one.le j S x.1
  have hs : phaseSign (W := W) x.1 (some j, some true, w) = if x.1 j then -1 else 1 := rfl
  rw [hs]
  linear_combination f x (some j, some true, w) * h

/-- **Off the sectors the phase query is the identity**, also in the database basis. -/
theorem dbMat_mul_jOracle_phase_of_not_sector (f : JVec ρ.Supp (QBasis ι Bool W))
    (S : Finset ι) (b : QBasis ι Bool W) (hb : ∀ e w, b ≠ (some e, some true, w)) :
    (dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) f) S b = (dbMat ρ p * f) S b := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [jOracle_phase_apply_of_not_sector _ f x b hb]

/-- The sector basis states are distinct, so a nonnegative function sums over them to at most its
full sum. -/
lemma sum_sector_le (g : QBasis ι Bool W → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ e, ∑ w, g (some e, some true, w) ≤ ∑ b, g b := by
  calc ∑ e, ∑ w, g (some e, some true, w)
      ≤ ∑ e, ∑ t, ∑ w, g (some e, t, w) :=
        Finset.sum_le_sum fun e _ =>
          Finset.single_le_sum (f := fun t => ∑ w, g (some e, t, w))
            (fun t _ => Finset.sum_nonneg fun w _ => hg _) (Finset.mem_univ (some true))
    _ ≤ ∑ i : Option ι, ∑ t, ∑ w, g (i, t, w) := by
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun w _ => hg _)
    _ = ∑ b, g b := by simp only [Fintype.sum_prod_type]

/-- A function on the query basis that vanishes off the sectors sums over the sectors. -/
lemma sum_eq_sum_sector (g : QBasis ι Bool W → ℝ)
    (hg : ∀ b, (∀ e w, b ≠ (some e, some true, w)) → g b = 0) :
    ∑ b, g b = ∑ e, ∑ w, g (some e, some true, w) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
  have h0 : ∀ t w, g (none, t, w) = 0 := fun t w => hg _ fun e w' h => by cases h
  have h1 : ∀ e w, g (some e, none, w) = 0 := fun e w => hg _ fun e' w' h => by cases h
  have h2 : ∀ e w, g (some e, some false, w) = 0 := fun e w => hg _ fun e' w' h => by cases h
  simp [h0, h1, h2]

/-! ## Moments of the database size -/

/-- **The binomial moment of the database size** `⟨C(N, k)⟩ = ∑_S C(|S|, k) ‖g_S‖²` of a vector
of database coefficients [GZ, (19)]. -/
noncomputable def dbMoment {B : Type} [Fintype B] [DecidableEq B] (k : ℕ)
    (g : JVec (Finset ι) B) : ℝ :=
  ∑ S, (S.card.choose k : ℝ) * qNormSq (g S)

lemma dbMoment_nonneg {B : Type} [Fintype B] [DecidableEq B] (k : ℕ) (g : JVec (Finset ι) B) :
    0 ≤ dbMoment k g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (qNormSq_nonneg _)

lemma dbMoment_zero {B : Type} [Fintype B] [DecidableEq B] (g : JVec (Finset ι) B) :
    dbMoment 0 g = jNormSq g := by
  simp [dbMoment, jNormSq]

lemma dbMoment_eq_sum {B : Type} [Fintype B] [DecidableEq B] (k : ℕ) (g : JVec (Finset ι) B) :
    dbMoment k g = ∑ b, ∑ S, (S.card.choose k : ℝ) * Complex.normSq (g S b) := by
  simp only [dbMoment, qNormSq_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Workspace unitaries preserve the moments. -/
lemma dbMoment_wsOp {B : Type} [Fintype B] [DecidableEq B] {U : Matrix B B ℂ}
    (hU : U ∈ Matrix.unitaryGroup B ℂ) (k : ℕ) (g : JVec (Finset ι) B) :
    dbMoment k (wsOp U g) = dbMoment k g := by
  simp only [dbMoment, wsOp, qNormSq_mulVec hU]

/-- Splitting a sum over databases into the pairs `(S, S ∪ {j})` with `j ∉ S`. -/
lemma sum_finset_eq_sum_pairs {M : Type*} [AddCommMonoid M] (j : ι) (F : Finset ι → M) :
    ∑ S, F S = ∑ S ∈ (Finset.univ.erase j).powerset, (F S + F (insert j S)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase j _),
    Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]

/-- `|a u + b v|²` for real `a`, `b`, in coordinates. -/
lemma normSq_real_comb (a b : ℝ) (u v : ℂ) :
    Complex.normSq ((a : ℂ) * u + (b : ℂ) * v)
      = (a * u.re + b * v.re) ^ 2 + (a * u.im + b * v.im) ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

/-- The quadratic form behind the moment step: with `c² = 1 − 4s²`, `s ≥ 0`,
`(1 − 2s)u² − 2cuv + (1 + 2s)v² ≥ 0`. -/
lemma quad_nonneg {s c : ℝ} (hs : 0 ≤ s) (hc : c ^ 2 = 1 - 4 * s ^ 2) (u v : ℝ) :
    0 ≤ (1 - 2 * s) * u ^ 2 - 2 * c * u * v + (1 + 2 * s) * v ^ 2 := by
  have h : (1 + 2 * s) * ((1 - 2 * s) * u ^ 2 - 2 * c * u * v + (1 + 2 * s) * v ^ 2)
      = ((1 + 2 * s) * v - c * u) ^ 2 := by
    linear_combination (-(u ^ 2)) * hc
  have hpos : 0 < 1 + 2 * s := by linarith
  have := sq_nonneg ((1 + 2 * s) * v - c * u)
  rw [← h] at this
  exact (mul_nonneg_iff_of_pos_left hpos).mp this

/-- **One pair of the moment step** [GZ, (22)], at one workspace basis state: on
`(u, v) = (g_S, g_{S∪{j}})`, `j ∉ S`, the query is the reflection `R_j`, and the moment of order
`k + 1` grows by at most `2√(p(1−p))` times the moment of order `k`. -/
lemma pair_moment_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) (u v : ℂ) :
    (n.choose (k + 1) : ℝ) * Complex.normSq (((1 - 2 * p : ℝ) : ℂ) * u + (offCoef p : ℂ) * v)
      + ((n + 1).choose (k + 1) : ℝ)
        * Complex.normSq (((2 * p - 1 : ℝ) : ℂ) * v + (offCoef p : ℂ) * u)
    ≤ (n.choose (k + 1) : ℝ) * Complex.normSq u + ((n + 1).choose (k + 1) : ℝ) * Complex.normSq v
      + offCoef p * ((n.choose k : ℝ) * Complex.normSq u
        + ((n + 1).choose k : ℝ) * Complex.normSq v) := by
  set s := Real.sqrt p * Real.sqrt (1 - p) with hs_def
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs2 : s ^ 2 = p * (1 - p) := by
    rw [hs_def, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (sub_nonneg.mpr hp1)]
  have hoff : offCoef p = 2 * s := by rw [offCoef, hs_def]; ring
  have hc : (2 * p - 1) ^ 2 = 1 - 4 * s ^ 2 := by rw [hs2]; ring
  rw [add_comm (((2 * p - 1 : ℝ) : ℂ) * v), hoff, normSq_real_comb, normSq_real_comb,
    Complex.normSq_apply, Complex.normSq_apply]
  set c := 2 * p - 1 with hc_def
  have h1p : 1 - 2 * p = -c := by rw [hc_def]; ring
  rw [h1p]
  set u1 := u.re
  set u2 := u.im
  set v1 := v.re
  set v2 := v.im
  -- the reflection `R_j` is orthogonal, so it preserves the norm
  have E1 : ((-c) * u1 + 2 * s * v1) ^ 2 + ((-c) * u2 + 2 * s * v2) ^ 2
      + ((2 * s * u1 + c * v1) ^ 2 + (2 * s * u2 + c * v2) ^ 2)
      = (u1 * u1 + u2 * u2) + (v1 * v1 + v2 * v2) := by
    linear_combination (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2) * hc
  -- the squared modulus of the second component grows by at most `2s(|u|² + |v|²)`
  have E2 : (2 * s * u1 + c * v1) ^ 2 + (2 * s * u2 + c * v2) ^ 2
      ≤ (v1 * v1 + v2 * v2) + 2 * s * ((u1 * u1 + u2 * u2) + (v1 * v1 + v2 * v2)) := by
    have q1 := mul_nonneg (mul_nonneg zero_le_two hs) (quad_nonneg hs hc u1 v1)
    have q2 := mul_nonneg (mul_nonneg zero_le_two hs) (quad_nonneg hs hc u2 v2)
    nlinarith [q1, q2, hc]
  have hpas : ((n + 1).choose (k + 1) : ℝ) = n.choose (k + 1) + n.choose k := by
    rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  have hmono : (n.choose k : ℝ) ≤ (n + 1).choose k := by
    exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
  have hc0 : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ n.choose (k + 1) := Nat.cast_nonneg _
  have hb : 0 ≤ v1 * v1 + v2 * v2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [hpas]
  nlinarith [mul_le_mul_of_nonneg_left E2 hc0, mul_nonneg (mul_nonneg hs hb) (sub_nonneg.mpr hmono)]

/-- **The moment step for one phase query** [GZ, (23)]. -/
theorem dbMoment_jOracle_phase_succ_le (hρ : IsBern ρ p) (f : JVec ρ.Supp (QBasis ι Bool W))
    (k : ℕ) :
    dbMoment (k + 1) (dbMat ρ p * jOracle phaseOracleMat (fun x : ρ.Supp => x.1) f)
      ≤ dbMoment (k + 1) (dbMat ρ p * f) + offCoef p * dbMoment k (dbMat ρ p * f) := by
  rw [dbMoment_eq_sum, dbMoment_eq_sum, dbMoment_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : ∃ j w, b = (some j, some true, w)
  · obtain ⟨j, w, rfl⟩ := hb
    rw [sum_finset_eq_sum_pairs j, sum_finset_eq_sum_pairs j, sum_finset_eq_sum_pairs j,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have hjS : j ∉ S := fun h => by simpa using Finset.mem_powerset.mp hS h
    simp only [dbMat_mul_jOracle_phase_sector hρ]
    have t1 : toggle j S = insert j S := by simp [toggle, hjS]
    have t2 : toggle j (insert j S) = S := by
      simp [toggle, Finset.erase_insert hjS]
    have c1 : phaseCoef p j S = 1 - 2 * p := by simp [phaseCoef, hjS]
    have c2 : phaseCoef p j (insert j S) = 2 * p - 1 := by simp [phaseCoef]
    rw [t1, t2, c1, c2, Finset.card_insert_of_notMem hjS]
    have := pair_moment_le hρ.pos.le hρ.lt_one.le S.card k
      ((dbMat ρ p * f) S (some j, some true, w))
      ((dbMat ρ p * f) (insert j S) (some j, some true, w))
    linarith
  · push Not at hb
    have hb' : ∀ e w, b ≠ (some e, some true, w) := fun e w => hb e w
    simp only [dbMat_mul_jOracle_phase_of_not_sector f _ b hb']
    exact le_add_of_nonneg_right (mul_nonneg (offCoef_nonneg p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)))

/-- **The moment step for one XOR query**: the XOR oracle is the phase oracle conjugated by a
Hadamard gate on the workspace, which preserves the moments. -/
theorem dbMoment_jOracle_xor_succ_le (hρ : IsBern ρ p) (f : JVec ρ.Supp (QBasis ι Bool W))
    (k : ℕ) :
    dbMoment (k + 1) (dbMat ρ p * jOracle xorOracleMat (fun x : ρ.Supp => x.1) f)
      ≤ dbMoment (k + 1) (dbMat ρ p * f) + offCoef p * dbMoment k (dbMat ρ p * f) := by
  have h := dbMoment_jOracle_phase_succ_le hρ (wsOp hadAns f) k
  rw [dbMat_mul_wsOp, dbMoment_wsOp hadAns_mem_unitaryGroup, dbMoment_wsOp hadAns_mem_unitaryGroup]
    at h
  rw [jOracle_xor_eq_hadAns_phase, dbMat_mul_wsOp, dbMoment_wsOp hadAns_mem_unitaryGroup]
  exact h

/-- One XOR query preserves the norm. -/
lemma jNormSq_jOracle_xor (f : JVec ρ.Supp (QBasis ι Bool W)) :
    jNormSq (jOracle xorOracleMat (fun x : ρ.Supp => x.1) f) = jNormSq f := by
  simp only [jNormSq, jOracle, qNormSq_mulVec (xorOracleMat_mem_unitaryGroup _)]

/-- **Moments of the database size** [GZ, Lemma 3.4]: after `t` XOR queries,
`⟨C(N, k)⟩ ≤ C(t, k)(2√(p(1−p)))^k`. -/
theorem dbMoment_jointXorState_le (hρ : IsBern ρ p) {O : Type} (A : QAlg ι Bool O W)
    (t k : ℕ) :
    dbMoment k (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
      ≤ (t.choose k : ℝ) * (2 * Real.sqrt (p * (1 - p))) ^ k := by
  rw [← offCoef_eq hρ.pos.le]
  induction t generalizing k with
  | zero =>
    rw [dbMat_mul_jointXorState_zero hρ]
    have hv : qNormSq (A.step 0 *ᵥ A.init) = 1 := by
      rw [qNormSq_mulVec (A.step_unitary 0)]
      exact A.init_isQState
    have hsum : dbMoment k (fun S : Finset ι => if S = ∅ then A.step 0 *ᵥ A.init else 0)
        = (Nat.choose 0 k : ℝ) := by
      unfold dbMoment
      rw [Finset.sum_eq_single (∅ : Finset ι)]
      · simp [hv]
      · intro S _ hS
        simp [hS, qNormSq_def]
      · simp
    rw [hsum]
    rcases k with _ | k
    · simp
    · simp
  | succ t ih =>
    rw [FinDist.jointXorState_succ, dbMat_mul_wsOp, dbMoment_wsOp (A.step_unitary _)]
    rcases k with _ | k
    · rw [dbMoment_zero, jNormSq_dbMat_mul hρ, jNormSq_jOracle_xor, ← jNormSq_dbMat_mul hρ,
        ← dbMoment_zero]
      have := ih 0
      simpa using this
    · refine (dbMoment_jOracle_xor_succ_le hρ _ k).trans ?_
      have h1 := ih (k + 1)
      have h2 := ih k
      have hoff := offCoef_nonneg p
      calc dbMoment (k + 1) (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
            + offCoef p * dbMoment k (dbMat ρ p * ρ.jointXorState (fun x => x) A t)
          ≤ (t.choose (k + 1) : ℝ) * offCoef p ^ (k + 1)
            + offCoef p * ((t.choose k : ℝ) * offCoef p ^ k) := by gcongr
        _ = ((t + 1).choose (k + 1) : ℝ) * offCoef p ^ (k + 1) := by
          rw [Nat.choose_succ_succ', Nat.cast_add]; ring

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
