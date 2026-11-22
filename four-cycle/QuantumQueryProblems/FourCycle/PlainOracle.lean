import QuantumQueryComplexity.Quantum.XorOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The standard XOR oracle, without idle or blank sectors

The library's XOR model (`QuantumQueryComplexity.XorOracle`) runs algorithms on the basis
`QBasis ι Bool W = Option ι × Option Bool × W`: besides the indices `some i` and the answers
`some b`, the query register has an *idle* value `none` and the answer register a *blank* value
`none`, on which the oracle acts as the identity. The usual textbook model has neither. Its basis
is `PBasis ι W = ι × Bool × W`, and the oracle maps `|i, b, w⟩` to `|i, b ⊕ a i, w⟩`
(`plainOracleMat`). This file defines that model (`PAlg`, `PlainComputesWithErrorOn`,
`PlainQueryCounts`, `plainQQueryOn`) and proves that the two models have the same achievable
query counts, with **no overhead in either direction**, whenever the index type is nonempty.

* **Plain to library** (`PAlg.toXor`, `xorComputes_toXor`). A plain algorithm is a library
  algorithm on the same workspace that never leaves the sector of states `(some i, some b, w)`:
  its unitaries act as the plain ones on that sector and as the identity elsewhere, and on that
  sector the two oracles agree. The output distribution is the same after every number of
  queries. No assumption on `ι` is needed: a plain algorithm has a unit initial state, so its
  basis, and hence `ι`, is nonempty.
* **Library to plain** (`QAlg.toPlain`, `plainComputes_toPlain`). The simulation keeps the
  library algorithm's whole basis `QBasis ι Bool W` as its workspace. Its own query register
  holds a fixed index `i₀`, and its answer register the state `(|0⟩ + |1⟩)/√2`, which an XOR
  leaves unchanged. Around every query it applies an involutive basis permutation: when the
  simulated index and answer are `some i` and `some b`, it exchanges them with its own index and
  answer. A query of the simulated algorithm at `(some i, some b)` then becomes a plain query at
  `i`, while an idle or blank query becomes a plain query at `i₀` that changes nothing. So each
  library query costs exactly one plain query.

The construction of the simulation follows the library's index restriction
(`QAlg.restrictIdx`, `QuantumQueryComplexity.JointState.Restrict`).

## Main results

* `xorComputes_toXor`, `plainComputes_toPlain` — the two simulations, for deciders.
* `plainQueryCounts_eq` — for a nonempty index type, `PlainQueryCounts = XorQueryCounts`, for
  every promise, function and error; hence `plainQQueryOn_eq`.
-/

namespace QuantumQueryProblems.FourCycle.Plain

open QuantumQueryComplexity
open scoped Matrix
open Matrix

variable {ι W O X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-! ## The model -/

/-- **The basis of the standard model**: a query index, an answer bit and a workspace. -/
abbrev PBasis (ι W : Type) : Type := ι × Bool × W

/-- **The standard XOR oracle** on the basis: `|i, b, w⟩ ↦ |i, b ⊕ a i, w⟩`. -/
def plainOracleMap (a : ι → Bool) (p : PBasis ι W) : PBasis ι W :=
  (p.1, xor p.2.1 (a p.1), p.2.2)

lemma plainOracleMap_involutive (a : ι → Bool) :
    Function.Involutive (plainOracleMap (W := W) a) := by
  rintro ⟨i, b, w⟩
  simp [plainOracleMap]

/-- The standard XOR oracle as a permutation of the basis. -/
def plainOraclePerm (a : ι → Bool) : Equiv.Perm (PBasis ι W) :=
  Function.Involutive.toPerm _ (plainOracleMap_involutive a)

/-- **The standard XOR oracle unitary.** -/
def plainOracleMat (a : ι → Bool) : Matrix (PBasis ι W) (PBasis ι W) ℂ :=
  qPerm (plainOraclePerm a)

theorem plainOracleMat_mem_unitaryGroup (a : ι → Bool) :
    plainOracleMat (W := W) a ∈ Matrix.unitaryGroup (PBasis ι W) ℂ :=
  qPerm_mem_unitaryGroup _

lemma plainOracleMat_mulVec_apply (a : ι → Bool) (ψ : PBasis ι W → ℂ) (p : PBasis ι W) :
    (plainOracleMat a *ᵥ ψ) p = ψ (plainOracleMap a p) := by
  rw [plainOracleMat, qPerm_mulVec_apply]
  rfl

/-- **A quantum query algorithm in the standard model**: an initial unit state, input-independent
unitaries, and a readout of the final computational-basis measurement. -/
structure PAlg (ι O W : Type) [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] where
  /-- The initial state. -/
  init : PBasis ι W → ℂ
  /-- The initial state is a unit vector. -/
  init_isQState : IsQState init
  /-- The unitaries; `step t` is applied after the `t`-th query (`step 0` before the first). -/
  step : ℕ → Matrix (PBasis ι W) (PBasis ι W) ℂ
  /-- Each step is unitary. -/
  step_unitary : ∀ t, step t ∈ Matrix.unitaryGroup (PBasis ι W) ℂ
  /-- The readout of the final measurement. -/
  readout : PBasis ι W → O

namespace PAlg

/-- **The state of a standard-model algorithm on input `a` after `t` queries.** -/
def state (A : PAlg ι O W) (a : ι → Bool) : ℕ → (PBasis ι W → ℂ)
  | 0 => A.step 0 *ᵥ A.init
  | t + 1 => A.step (t + 1) *ᵥ (plainOracleMat a *ᵥ A.state a t)

@[simp] lemma state_zero (A : PAlg ι O W) (a : ι → Bool) : A.state a 0 = A.step 0 *ᵥ A.init :=
  rfl

@[simp] lemma state_succ (A : PAlg ι O W) (a : ι → Bool) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (plainOracleMat a *ᵥ A.state a t) := rfl

end PAlg

variable [DecidableEq O] [Fintype X]

/-- `A` computes `f` on the promise `read` with error at most `ε` in `q` **standard XOR
queries**: on every input the right answer has probability at least `1 - ε`. -/
def PlainComputesWithErrorOn (A : PAlg ι O W) (q : ℕ) (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) : Prop :=
  ∀ x : X, 1 - ε ≤ qProb A.readout (A.state (read x) q) (f x)

/-- The query counts achievable in the standard model, by an algorithm on some finite workspace
chosen before the input. -/
def PlainQueryCounts (read : X → ι → Bool) (f : X → O) (ε : ℝ) : Set ℕ :=
  {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg ι O W),
    PlainComputesWithErrorOn A q read f ε}

/-- **Quantum query complexity in the standard XOR model.** -/
noncomputable def plainQQueryOn (read : X → ι → Bool) (f : X → O) (ε : ℝ) : ℕ :=
  sInf (PlainQueryCounts read f ε)

/-! ## Plain algorithms are library algorithms -/

section ToXor

/-- The library basis, split into the sector `(some i, some b, w)` and the rest. -/
def secEquiv : QBasis ι Bool W ≃ PBasis ι W ⊕ ((Option Bool × W) ⊕ (ι × W)) where
  toFun
    | (none, t, w) => Sum.inr (Sum.inl (t, w))
    | (some i, none, w) => Sum.inr (Sum.inr (i, w))
    | (some i, some b, w) => Sum.inl (i, b, w)
  invFun
    | Sum.inl (i, b, w) => (some i, some b, w)
    | Sum.inr (Sum.inl (t, w)) => (none, t, w)
    | Sum.inr (Sum.inr (i, w)) => (some i, none, w)
  left_inv := by rintro ⟨_ | i, _ | b, w⟩ <;> rfl
  right_inv := by rintro (⟨i, b, w⟩ | ⟨t, w⟩ | ⟨i, w⟩) <;> rfl

/-- A plain state, placed in the sector `(some i, some b, w)`. -/
def secEmbed (ψ : PBasis ι W → ℂ) : QBasis ι Bool W → ℂ :=
  Sum.elim ψ 0 ∘ secEquiv

/-- A plain operator, acting on the sector `(some i, some b, w)` and as the identity elsewhere. -/
noncomputable def secMat (M : Matrix (PBasis ι W) (PBasis ι W) ℂ) :
    Matrix (QBasis ι Bool W) (QBasis ι Bool W) ℂ :=
  (Matrix.fromBlocks M 0 0 (1 : Matrix ((Option Bool × W) ⊕ (ι × W))
    ((Option Bool × W) ⊕ (ι × W)) ℂ)).submatrix secEquiv secEquiv

lemma secMat_mem_unitaryGroup {M : Matrix (PBasis ι W) (PBasis ι W) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (PBasis ι W) ℂ) :
    secMat M ∈ Matrix.unitaryGroup (QBasis ι Bool W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, secMat,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  have h := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.star_eq_conjTranspose] at h
  simp [h, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

lemma secMat_mulVec_secEmbed (M : Matrix (PBasis ι W) (PBasis ι W) ℂ) (ψ : PBasis ι W → ℂ) :
    secMat M *ᵥ secEmbed ψ = secEmbed (M *ᵥ ψ) := by
  rw [secMat, secEmbed, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id,
    Matrix.fromBlocks_mulVec, secEmbed]
  congr 1
  funext s
  rcases s with q | r <;> simp

lemma xorOracleMat_mulVec_secEmbed (a : ι → Bool) (ψ : PBasis ι W → ℂ) :
    xorOracleMat a *ᵥ secEmbed ψ = secEmbed (plainOracleMat a *ᵥ ψ) := by
  funext p
  rw [xorOracleMat_mulVec_apply]
  rcases p with ⟨_ | i, _ | b, w⟩ <;>
    simp [secEmbed, secEquiv, plainOracleMat_mulVec_apply, plainOracleMap]

lemma sum_secEmbed (ψ : PBasis ι W → ℂ) (g : QBasis ι Bool W → ℂ → ℝ) (hg : ∀ p, g p 0 = 0) :
    ∑ p, g p (secEmbed ψ p) = ∑ q, g (secEquiv.symm (Sum.inl q)) (ψ q) := by
  rw [← Equiv.sum_comp secEquiv.symm, Fintype.sum_sum_type]
  simp [secEmbed, hg]

lemma isQState_secEmbed {ψ : PBasis ι W → ℂ} (hψ : IsQState ψ) :
    IsQState (secEmbed ψ) := by
  rw [IsQState, qNormSq_def, sum_secEmbed ψ (fun _ z => Complex.normSq z) (by simp)]
  exact hψ

/-- A space carrying a unit vector is nonempty. -/
lemma nonempty_of_isQState {H : Type} [Fintype H] {ψ : H → ℂ} (hψ : IsQState ψ) : Nonempty H := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [IsQState, qNormSq_def, Finset.univ_eq_empty, Finset.sum_empty] at hψ
  exact zero_ne_one hψ

/-- The sector point of a library basis state, or a default point outside the sector. -/
def secProj (d : PBasis ι W) (p : QBasis ι Bool W) : PBasis ι W :=
  Sum.elim id (fun _ => d) (secEquiv p)

/-- **A standard-model algorithm as a library algorithm** on the same workspace: the same
unitaries on the sector `(some i, some b, w)`, and the identity elsewhere. -/
noncomputable def PAlg.toXor (A : PAlg ι O W) : QAlg ι Bool O W where
  init := secEmbed A.init
  init_isQState := isQState_secEmbed A.init_isQState
  step t := secMat (A.step t)
  step_unitary t := secMat_mem_unitaryGroup (A.step_unitary t)
  readout p := A.readout (secProj (Classical.choice (nonempty_of_isQState A.init_isQState)) p)

/-- The library state of `A.toXor` is the plain state of `A`, in the sector. -/
theorem xorState_toXor (A : PAlg ι O W) (a : ι → Bool) (t : ℕ) :
    xorState A.toXor a t = secEmbed (A.state a t) := by
  induction t with
  | zero =>
      rw [xorState_zero, PAlg.state_zero]
      exact secMat_mulVec_secEmbed _ _
  | succ t ih =>
      rw [xorState_succ, PAlg.state_succ, ih, xorOracleMat_mulVec_secEmbed]
      exact secMat_mulVec_secEmbed _ _

/-- The readout of `A.toXor` on a state in the sector has the distribution of `A`'s readout. -/
theorem qProb_toXor (A : PAlg ι O W) (ψ : PBasis ι W → ℂ) (o : O) :
    qProb A.toXor.readout (secEmbed ψ) o = qProb A.readout ψ o := by
  rw [qProb, qProb, sum_secEmbed ψ
    (fun p z => if A.toXor.readout p = o then Complex.normSq z else 0) (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [PAlg.toXor, secProj]

/-- **Plain to library**: a standard-model decider is a library XOR-model decider with the same
query count and error. -/
theorem xorComputes_toXor {A : PAlg ι O W} {q : ℕ} {read : X → ι → Bool} {f : X → O} {ε : ℝ}
    (hA : PlainComputesWithErrorOn A q read f ε) : XorComputesWithErrorOn A.toXor q read f ε := by
  intro x
  rw [xorState_toXor, qProb_toXor]
  exact hA x

end ToXor

/-! ## Library algorithms are simulated by plain ones -/

section ToPlain

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The plain basis over the workspace `R`, split as (workspace, plain registers). -/
def wEquiv : PBasis ι R ≃ R × (ι × Bool) where
  toFun p := (p.2.2, (p.1, p.2.1))
  invFun x := (x.2.1, x.2.2, x.1)
  left_inv := by rintro ⟨i, b, r⟩; rfl
  right_inv := by rintro ⟨r, i, b⟩; rfl

/-- An operator on the workspace, acting as the identity on the plain registers. -/
noncomputable def wLift (M : Matrix R R ℂ) : Matrix (PBasis ι R) (PBasis ι R) ℂ :=
  (Matrix.blockDiagonal fun _ : ι × Bool => M).submatrix wEquiv wEquiv

lemma wLift_mem_unitaryGroup {M : Matrix R R ℂ} (hM : M ∈ Matrix.unitaryGroup R ℂ) :
    wLift (ι := ι) M ∈ Matrix.unitaryGroup (PBasis ι R) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, wLift,
    Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose,
    Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rw [show (fun _ : ι × Bool => Mᴴ * M) = (1 : ι × Bool → Matrix R R ℂ) from
      funext fun _ => conjTranspose_mul_self_of_unitary hM,
    Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

lemma wLift_mulVec_apply (M : Matrix R R ℂ) (v : PBasis ι R → ℂ) (p : PBasis ι R) :
    (wLift M *ᵥ v) p = (M *ᵥ fun r => v (p.1, p.2.1, r)) p.2.2 := by
  obtain ⟨i, b, r⟩ := p
  simp only [Matrix.mulVec, dotProduct, wLift, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp wEquiv.symm, Fintype.sum_prod_type]
  simp [Matrix.blockDiagonal_apply, wEquiv]

/-- The amplitude `1/√2` of each value of the answer bit in `(|0⟩ + |1⟩)/√2`. -/
noncomputable def halfAmp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma normSq_halfAmp_mul (z : ℂ) : Complex.normSq (halfAmp * z) = Complex.normSq z / 2 := by
  rw [Complex.normSq_mul, halfAmp, Complex.normSq_ofReal, ← sq, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

variable (i₀ : ι)

/-- A workspace state, with the plain index register at `i₀` and the answer register in
`(|0⟩ + |1⟩)/√2`. -/
noncomputable def sEmbed (ψ : R → ℂ) : PBasis ι R → ℂ :=
  fun p => if p.1 = i₀ then halfAmp * ψ p.2.2 else 0

lemma wLift_mulVec_sEmbed (M : Matrix R R ℂ) (ψ : R → ℂ) :
    wLift M *ᵥ sEmbed i₀ ψ = sEmbed i₀ (M *ᵥ ψ) := by
  funext p
  rw [wLift_mulVec_apply]
  by_cases h : p.1 = i₀
  · have hψ : (fun r => sEmbed i₀ ψ (p.1, p.2.1, r)) = halfAmp • ψ :=
      funext fun r => by simp [sEmbed, h]
    rw [hψ, Matrix.mulVec_smul]
    simp [sEmbed, h]
  · have hψ : (fun r => sEmbed i₀ ψ (p.1, p.2.1, r)) = 0 :=
      funext fun r => by simp [sEmbed, h]
    rw [hψ, Matrix.mulVec_zero]
    simp [sEmbed, h]

/-- Sums over the embedded states: the two answer values each carry half of the weight. -/
lemma sum_sEmbed (ψ : R → ℂ) (g : R → ℝ) :
    ∑ p : PBasis ι R, (if p.1 = i₀ then g p.2.2 * (Complex.normSq (ψ p.2.2) / 2) else 0)
      = ∑ r, g r * Complex.normSq (ψ r) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
  · simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · intro j _ hj
    simp [hj]
  · simp

lemma isQState_sEmbed {ψ : R → ℂ} (hψ : IsQState ψ) : IsQState (sEmbed (ι := ι) i₀ ψ) := by
  rw [IsQState, qNormSq_def] at hψ ⊢
  have h := sum_sEmbed (ι := ι) i₀ ψ (fun _ => 1)
  simp only [one_mul] at h
  rw [← hψ, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = i₀ <;> simp [sEmbed, hp, normSq_halfAmp_mul]

/-- **The basis permutation around each query**: when the simulated index and answer are
`some i` and `some b`, exchange them with the plain index and answer. -/
def sMap : PBasis ι (QBasis ι Bool W) → PBasis ι (QBasis ι Bool W)
  | (j, c, (some i, some b, w)) => (i, b, (some j, some c, w))
  | (j, c, (none, t, w)) => (j, c, (none, t, w))
  | (j, c, (some i, none, w)) => (j, c, (some i, none, w))

lemma sMap_involutive : Function.Involutive (sMap (ι := ι) (W := W)) := by
  rintro ⟨j, c, _ | i, _ | b, w⟩ <;> rfl

/-- The permutation `sMap`. -/
def sPerm : Equiv.Perm (PBasis ι (QBasis ι Bool W)) :=
  Function.Involutive.toPerm _ (sMap_involutive (ι := ι) (W := W))

lemma sPerm_mulVec_apply (ψ : PBasis ι (QBasis ι Bool W) → ℂ) (p : PBasis ι (QBasis ι Bool W)) :
    (qPerm (sPerm (ι := ι) (W := W)) *ᵥ ψ) p = ψ (sMap p) := by
  rw [qPerm_mulVec_apply]
  rfl

/-- **One simulated query**: the permutation, the plain oracle on `a`, and the permutation again
act on the embedded states as the library's XOR oracle on `a`. -/
lemma sPerm_plain_sPerm (a : ι → Bool) (ψ : QBasis ι Bool W → ℂ) :
    qPerm (sPerm (ι := ι) (W := W)) *ᵥ (plainOracleMat a *ᵥ
        (qPerm (sPerm (ι := ι) (W := W)) *ᵥ sEmbed i₀ ψ))
      = sEmbed i₀ (xorOracleMat a *ᵥ ψ) := by
  funext p
  rw [sPerm_mulVec_apply, plainOracleMat_mulVec_apply, sPerm_mulVec_apply]
  rcases p with ⟨j, c, _ | i, _ | b, w⟩ <;>
    simp [sMap, sEmbed, plainOracleMap, xorOracleMat_mulVec_apply] <;> rfl

/-- The steps of the simulation: the library step on the workspace, conjugated by the
permutation around each query. -/
noncomputable def sStep (A : QAlg ι Bool O W) :
    ℕ → Matrix (PBasis ι (QBasis ι Bool W)) (PBasis ι (QBasis ι Bool W)) ℂ
  | 0 => qPerm sPerm * wLift (A.step 0)
  | s + 1 => qPerm sPerm * wLift (A.step (s + 1)) * qPerm sPerm

lemma sStep_mem_unitaryGroup (A : QAlg ι Bool O W) (s : ℕ) :
    sStep A s ∈ Matrix.unitaryGroup (PBasis ι (QBasis ι Bool W)) ℂ := by
  cases s with
  | zero =>
      exact (Matrix.unitaryGroup _ ℂ).mul_mem (qPerm_mem_unitaryGroup _)
        (wLift_mem_unitaryGroup (A.step_unitary 0))
  | succ s =>
      exact (Matrix.unitaryGroup _ ℂ).mul_mem ((Matrix.unitaryGroup _ ℂ).mul_mem
        (qPerm_mem_unitaryGroup _) (wLift_mem_unitaryGroup (A.step_unitary (s + 1))))
        (qPerm_mem_unitaryGroup _)

/-- **The standard-model simulation of a library XOR-model algorithm**, with the plain index
register parked at `i₀`. It makes the same number of queries; its workspace holds the library
algorithm's whole basis. -/
noncomputable def QAlg.toPlain (A : QAlg ι Bool O W) : PAlg ι O (QBasis ι Bool W) where
  init := sEmbed i₀ A.init
  init_isQState := isQState_sEmbed i₀ A.init_isQState
  step := sStep A
  step_unitary := sStep_mem_unitaryGroup A
  readout p := A.readout (sMap p).2.2

/-- The simulation's state is the library state, embedded and permuted. -/
theorem state_toPlain (A : QAlg ι Bool O W) (a : ι → Bool) (t : ℕ) :
    (QAlg.toPlain i₀ A).state a t = qPerm sPerm *ᵥ sEmbed i₀ (xorState A a t) := by
  induction t with
  | zero =>
      rw [PAlg.state_zero, xorState_zero]
      change (qPerm sPerm * wLift (A.step 0)) *ᵥ sEmbed i₀ A.init = _
      rw [← Matrix.mulVec_mulVec, wLift_mulVec_sEmbed]
  | succ t ih =>
      rw [PAlg.state_succ, xorState_succ, ih]
      change (qPerm sPerm * wLift (A.step (t + 1)) * qPerm sPerm) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sPerm_plain_sPerm,
        wLift_mulVec_sEmbed]

/-- The simulation's readout has the distribution of the library readout. -/
theorem qProb_toPlain (A : QAlg ι Bool O W) (ψ : QBasis ι Bool W → ℂ) (o : O) :
    qProb (QAlg.toPlain i₀ A).readout (qPerm sPerm *ᵥ sEmbed i₀ ψ) o = qProb A.readout ψ o := by
  rw [qProb, qProb]
  conv_lhs => rw [← Equiv.sum_comp (sPerm (ι := ι) (W := W))]
  have h := sum_sEmbed (ι := ι) i₀ ψ (fun r => if A.readout r = o then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sPerm_mulVec_apply, show sPerm p = sMap p from rfl, sMap_involutive p]
  by_cases hp : p.1 = i₀ <;> by_cases ho : A.readout p.2.2 = o <;>
    simp [QAlg.toPlain, sEmbed, hp, ho, normSq_halfAmp_mul, sMap_involutive p]

/-- **Library to plain**: a library XOR-model decider is simulated by a standard-model decider
with the same query count and error. -/
theorem plainComputes_toPlain {A : QAlg ι Bool O W} {q : ℕ} {read : X → ι → Bool} {f : X → O}
    {ε : ℝ} (hA : XorComputesWithErrorOn A q read f ε) :
    PlainComputesWithErrorOn (QAlg.toPlain i₀ A) q read f ε := by
  intro x
  rw [state_toPlain, qProb_toPlain]
  exact hA x

end ToPlain

/-! ## The two models have the same query counts -/

/-- A standard-model query count is a library XOR-model query count. -/
theorem xorQueryCounts_of_plain {read : X → ι → Bool} {f : X → O} {ε : ℝ} {q : ℕ}
    (h : q ∈ PlainQueryCounts read f ε) : q ∈ XorQueryCounts read f ε := by
  obtain ⟨W, _, _, A, hA⟩ := h
  exact mem_xorQueryCounts (xorComputes_toXor hA)

/-- For a nonempty index type, a library XOR-model query count is a standard-model query count. -/
theorem plainQueryCounts_of_xor [Nonempty ι] {read : X → ι → Bool} {f : X → O} {ε : ℝ} {q : ℕ}
    (h : q ∈ XorQueryCounts read f ε) : q ∈ PlainQueryCounts read f ε := by
  obtain ⟨W, _, _, A, hA⟩ := h
  exact ⟨_, inferInstance, inferInstance, QAlg.toPlain (Classical.arbitrary ι) A,
    plainComputes_toPlain _ hA⟩

/-- **The two models are equivalent**: for a nonempty index type, the standard model and the
library's XOR model achieve exactly the same query counts, for every promise, function and
error. -/
theorem plainQueryCounts_eq [Nonempty ι] (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    PlainQueryCounts read f ε = XorQueryCounts read f ε :=
  Set.ext fun _ => ⟨xorQueryCounts_of_plain, plainQueryCounts_of_xor⟩

/-- **Equal complexities**: for a nonempty index type, the standard-model query complexity is the
library's XOR-model query complexity. -/
theorem plainQQueryOn_eq [Nonempty ι] (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    plainQQueryOn read f ε = xorQQueryOn read f ε := by
  rw [plainQQueryOn, xorQQueryOn, plainQueryCounts_eq]

end QuantumQueryProblems.FourCycle.Plain
