import QuantumQueryComplexity.Quantum.AlphabetSimulation
import QuantumQueryComplexity.Quantum.Program

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Address-dependent alphabet lookup with two physical queries

The layout and embedded-state lemmas are those of the pinned alphabet simulator.
Only the middle transposition is changed: its table is indexed by both the
public query address and the physical answer already in the register.
-/

namespace QuantumQueryComplexity

open Matrix
open scoped Matrix BigOperators

variable {ι σ τ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ] [Fintype W] [DecidableEq W]

private def addrSwapMap (lift : ι → σ → τ) :
    QBasis ι σ (Option τ × W) → QBasis ι σ (Option τ × W)
  | (some i, some s, t, w) => (some i, some s, Equiv.swap none (some (lift i s)) t, w)
  | p => p

private theorem addrSwapMap_involutive (lift : ι → σ → τ) :
    Function.Involutive (addrSwapMap (W := W) lift) := by
  rintro ⟨i, s, t, w⟩
  cases i <;> cases s <;> simp [addrSwapMap, Equiv.swap_apply_self]

private theorem addrSwapMap_fst (lift : ι → σ → τ)
    (p : QBasis ι σ (Option τ × W)) : (addrSwapMap lift p).1 = p.1 := by
  obtain ⟨i,s,t,w⟩ := p
  cases i <;> cases s <;> rfl

private theorem addrSwapMap_snd (lift : ι → σ → τ)
    (p : QBasis ι σ (Option τ × W)) : (addrSwapMap lift p).2.1 = p.2.1 := by
  obtain ⟨i,s,t,w⟩ := p
  cases i <;> cases s <;> rfl

private noncomputable def addrSwapMat (lift : ι → σ → τ) :
    Matrix (QBasis ι σ (Option τ × W)) (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm (addrSwapMap_involutive (W := W) lift).toPerm

private theorem addrSwapMat_apply (lift : ι → σ → τ)
    (ψ : QBasis ι σ (Option τ × W) → ℂ) (p : QBasis ι σ (Option τ × W)) :
    (addrSwapMat lift *ᵥ ψ) p = ψ (addrSwapMap lift p) := by
  rw [addrSwapMat, qPerm_mulVec_apply]
  rfl

private theorem addrSwapMat_unitary (lift : ι → σ → τ) :
    addrSwapMat (W := W) lift ∈ Matrix.unitaryGroup (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm_mem_unitaryGroup _

private theorem addrGadget_snd (lift : ι → σ → τ) (a : ι → σ)
    (p : QBasis ι σ (Option τ × W)) :
    (oracleMap a (addrSwapMap lift (oracleMap a p))).2.1 = p.2.1 := by
  have hfst : (addrSwapMap lift (oracleMap a p)).1 = p.1 := by
    rw [addrSwapMap_fst, oracleMap_fst]
  have hsnd : (addrSwapMap lift (oracleMap a p)).2.1 = (oracleMap a p).2.1 :=
    addrSwapMap_snd lift _
  cases hi : p.1 with
  | none =>
    rw [oracleMap_snd_of_fst_none (by rw [hfst, hi]), hsnd, oracleMap_snd_of_fst_none hi]
  | some i =>
    rw [oracleMap_snd_of_fst_some (show (addrSwapMap lift
      (oracleMap a p)).1 = some i from by rw [hfst, hi]), hsnd,
      oracleMap_snd_of_fst_some hi, Equiv.swap_apply_self]

private theorem addrGadget_blank (lift : ι → σ → τ) (a : ι → σ)
    (i : Option ι) (t : Option τ) (w : W) :
    oracleMap a (addrSwapMap lift
        (oracleMap a ((i, none, t, w) : QBasis ι σ (Option τ × W))))
      = ((oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).1,
          none,
          (oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).2.1,
          (oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).2.2) := by
  cases i with
  | none => rfl
  | some i =>
    rw [oracleMap_some, Equiv.swap_apply_left]
    change oracleMap a ((some i, some (a i),
      Equiv.swap none (some (lift i (a i))) t, w) : QBasis ι σ (Option τ × W)) = _
    rw [oracleMap_some, Equiv.swap_apply_right]
    rfl

private theorem addrGadget_mulVec (lift : ι → σ → τ) (a : ι → σ)
    (ψ : QBasis ι τ W → ℂ) :
    oracleMat a *ᵥ (addrSwapMat lift *ᵥ (oracleMat a *ᵥ embedAnswer (σ := σ) ψ)) =
      embedAnswer (σ := σ) (oracleMat (fun j => lift j (a j)) *ᵥ ψ) := by
  funext p
  rw [oracleMat_mulVec_apply, addrSwapMat_apply, oracleMat_mulVec_apply]
  obtain ⟨i,s,t,w⟩ := p
  cases s with
  | some s =>
    have hs : (oracleMap a (addrSwapMap lift (oracleMap a
      ((i, some s, t, w) : QBasis ι σ (Option τ × W))))).2.1 = some s :=
      addrGadget_snd lift a _
    rw [embedAnswer_eq, embedAnswer_eq, hs, blankAnswer_some, mul_zero]
    exact (mul_zero _).symm
  | none =>
    rw [addrGadget_blank, embedAnswer_apply, embedAnswer_apply, oracleMat_mulVec_apply]

private noncomputable def mapAddressRoutine (lift : ι → σ → τ) (R : QRoutine ι τ W) :
    QRoutine ι σ (Option τ × W) where
  len := 2 * R.len
  step t := if t % 2 = 1 then addrSwapMat lift else kronLift basisEquiv (R.step (t / 2))
  step_unitary t := by
    by_cases h : t % 2 = 1
    · rw [ite_eq_left h]
      exact addrSwapMat_unitary lift
    · rw [ite_eq_right h]
      exact kronLift_mem_unitaryGroup _ (R.step_unitary _)

private theorem mapAddressRoutine_even (lift : ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (mapAddressRoutine lift R).step (2 * j) = kronLift basisEquiv (R.step j) := by
  change (if (2 * j) % 2 = 1 then addrSwapMat lift
    else kronLift basisEquiv (R.step ((2 * j) / 2))) = _
  rw [ite_eq_right (by omega), show 2 * j / 2 = j by omega]

private theorem mapAddressRoutine_odd (lift : ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (mapAddressRoutine lift R).step (2 * j + 1) = addrSwapMat lift := by
  change (if (2 * j + 1) % 2 = 1 then addrSwapMat lift
    else kronLift basisEquiv (R.step ((2 * j + 1) / 2))) = _
  rw [ite_eq_left (by omega)]

private theorem mapAddressRoutine_runUpto (lift : ι → σ → τ) (R : QRoutine ι τ W)
    (a : ι → σ) (ψ : QBasis ι τ W → ℂ) (t : ℕ) :
    (mapAddressRoutine lift R).runUpto a (2 * t) *ᵥ embedAnswer (σ := σ) ψ =
      embedAnswer (σ := σ) (R.runUpto (fun j => lift j (a j)) t *ᵥ ψ) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, QRoutine.runUpto_zero, QRoutine.runUpto_zero,
      show (mapAddressRoutine lift R).step 0 = kronLift basisEquiv (R.step 0) from by
        simpa using mapAddressRoutine_even lift R 0,
      embedAnswer, embedAnswer, kronLift_mulVec_splitVec]
  | succ t ih =>
    have hstep : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [hstep, QRoutine.runUpto_succ, QRoutine.runUpto_succ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
      mapAddressRoutine_odd lift R t, addrGadget_mulVec,
      show (2 * t + 1) + 1 = 2 * (t + 1) from by omega,
      mapAddressRoutine_even lift R (t + 1),
      embedAnswer, embedAnswer, kronLift_mulVec_splitVec,
      QRoutine.runUpto_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- A lookup that may depend on the public index can be simulated at
two physical value queries, with exactly the same outcome probabilities. -/
theorem Realizes.mapAlphabetAt {O : Type} [DecidableEq O] (lift : ι → σ → τ)
    {q : ℕ} {P : (ι → τ) → O → ℝ}
    (h : Realizes (id : (ι → τ) → ι → τ) q P) :
    Realizes (id : (ι → σ) → ι → σ) (2 * q) (fun a o => P (fun i => lift i (a i)) o) := by
  obtain ⟨W, _, _, A, hA⟩ := h
  let R := QRoutine.mk q A.step A.step_unitary
  let B := (mapAddressRoutine lift R).toAlg (embedAnswer (σ := σ) A.init)
    (isQState_embedAnswer A.init_isQState) (fun p => A.readout (basisEquiv p).1)
  refine ⟨Option τ × W, inferInstance, inferInstance, B, ?_⟩
  intro a o
  have hstate := QRoutine.toAlg_state (mapAddressRoutine lift R)
    (embedAnswer (σ := σ) A.init) (isQState_embedAnswer A.init_isQState)
    (fun p => A.readout (basisEquiv p).1) a (2 * q)
  unfold B
  rw [QAlg.prob, id_eq, hstate, mapAddressRoutine_runUpto]
  change qProb (fun p : QBasis ι σ (Option τ × W) => A.readout (basisEquiv p).1)
    (embedAnswer (σ := σ) (R.runUpto (fun j => lift j (a j)) q *ᵥ A.init)) o = _
  rw [qProb_embedAnswer]
  unfold R
  rw [← state_eq_runUpto2 A q]
  exact hA (fun i => lift i (a i)) o

variable {O : Type}

/-- Compile every call to a program written against the recoded alphabet. -/
noncomputable def Prog.mapAlphabetAt (lift : ι → σ → τ) : Prog ι τ O → Prog ι σ O
  | .ret o => .ret o
  | @Prog.call _ _ _ _ _ _ _ B fo eo q _P hP k =>
    @Prog.call _ _ _ _ _ _ _ B fo eo (2 * q) _ (hP.mapAlphabetAt lift)
      (fun o => Prog.mapAlphabetAt lift (k o))

theorem Prog.mapAlphabetAt_budget (lift : ι → σ → τ) (p : Prog ι τ O) :
    (p.mapAlphabetAt lift).budget ≤ 2 * p.budget := by
  induction p with
  | ret o => exact le_rfl
  | call B q P hP k ih =>
    simp only [Prog.mapAlphabetAt, Prog.budget_call, Nat.mul_add]
    apply Nat.add_le_add_left
    apply Finset.sup_le
    intro a ha
    exact (ih a).trans (Nat.mul_le_mul_left 2 (Finset.le_sup (f := fun b => (k b).budget) ha))

theorem Prog.mapAlphabetAt_law [DecidableEq O] (lift : ι → σ → τ) (p : Prog ι τ O)
    (a : ι → σ) (o : O) :
    (p.mapAlphabetAt lift).law a o = p.law (fun i => lift i (a i)) o := by
  induction p with
  | ret o' => rfl
  | call B q P hP k ih =>
    simp only [Prog.mapAlphabetAt, Prog.law_call, ih]

end QuantumQueryComplexity
