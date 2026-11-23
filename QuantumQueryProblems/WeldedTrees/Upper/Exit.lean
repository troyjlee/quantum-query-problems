import QuantumQueryProblems.WeldedTrees.Upper.Walk
import QuantumQueryComplexity.Quantum.FirstOf
import QuantumQueryComplexity.Quantum.PostQuery
import QuantumQueryComplexity.Quantum.Padding
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.Mixture

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
-- The clocked workspace of the transducer algorithm nests five products deep; instance search on
-- its basis needs a larger size budget (as in the library's `Transducer.lean`).
set_option synthInstance.maxSize 4096

/-!
# Welded trees upper bounds: exit finding (statements of milestone UB5)

Exit finding with `O(n)` adjacency-list queries: §3.5 of `docs/welded-trees/UPPER_BOUND_PLAN.md`.
The transducer algorithm of Belovs, Jeffery and Yolcu [BJY23, Theorem 5.5] (the library's
`exists_transducerRoutine_of_realizes`, milestone UB1) runs the `12`-query walk step `−U_reg` of
`Upper/Walk.lean` on the transduction of milestone UB4.

## One trial

* **The walk.** The clock has `K = clockSize n = 320 (n + 1)` values. The routine of
  `exists_walkRoutine`, on the read gadget's parked sector, realizes `S = −U_reg` for every input;
  on a valid instance of positive height it transduces `|s⟩ = |0, ⊥⟩` into `±|t⟩ = ±|⊥, e⟩` with a
  catalyst of squared norm at most `5 (n + 1)` (`exists_regWalk_transduces`). The transducer
  algorithm makes `12 K` queries, and its final state is within
  `2 √(5 (n + 1)) / √K = 1/4` of `±|0⟩_K ⊗ |⊥, e⟩` (`two_mul_sqrt_div_sqrt_clockSize`).
  Measuring the second walk register then gives `e` with probability at least
  `(1 − 1/4)² = 9/16` (`exists_walkAlg`).
* **Verification.** The output `u` is read again classically: three port queries at `u` (the
  library's `QAlg.postQuery`, with the ports `portAddr n (some u)` of the walk), and `u` is kept
  only if `u ≠ 0` and the answers pass the exit test (`exitCheck`). On a valid instance of positive
  height the check accepts exactly the exit (`exitCheck_adjOf`, from UB3's `exitTest_iff`). A trial
  therefore makes `trialBudget n = 12 K + 3` queries, outputs `some e` with probability at least
  `9/16`, and never outputs a wrong label (`exists_exitTrialOnce`).

## Two trials

The library's `firstOf` runs two trials independently and returns the first output that is not
`none`. It fails with probability at most `(7/16)² = 49/256` (`pr_firstOf_none`) and never returns a
wrong label (`OTrial.pr_orElse_some`, `OTrial.pr_never_some`), so it returns `some e` with
probability at least `207/256`, with `exitBudget n = 2 (12 K + 3) = 7680 (n + 1) + 6` queries
(`exists_exitTrial`). This is the **option-valued law** that pathfinding (milestone UB6) composes
with `Realizes.bind`: combining only the `2/3` of the endpoint with the `8/9` of the search would
give `16/27 < 2/3`.

At height `0` the exit of a valid instance is always `1` (`eq_one_of_isWeldedTrees_zero`;
`Label 0` has two elements), and the trial that announces `some 1` without a query, padded to
`exitBudget 0`, satisfies the same law. Height `1` has no valid instance. So `exists_exitTrial`
holds at every height.

The endpoint `exit_finding` of milestone UB0 (`Upper/Main.lean`) follows: read `none` as `0`, and
pad the algorithm with idle queries (the library's `padAlg`) from `exitBudget n` to the headline
count `10⁴ (n + 1)` (`exitBudget_le`); `207/256 ≥ 2/3`.

## Main statements

* `clockSize`, `trialBudget`, `exitBudget`, with `exitBudget_eq` and `exitBudget_le`;
  `two_mul_sqrt_div_sqrt_clockSize` (the error `1/4`).
* `exitCheck`, `exitCheck_adjOf`: the verification of a trial's output.
* `exists_walkAlg`: the transducer algorithm with `12 K` queries, probability `≥ 9/16` of `e`.
* `exists_exitTrialOnce`: one verified trial.
* `exists_exitTrial`: two verified trials, at every height.

## Status and proofs

Milestone UB5: all statements are proved.
* **The walk algorithm.** The walk register is embedded in the read gadget's basis with the query
  registers idle and the scratch blank (`walkEnc`); the library's `Transducer.embedVia` along it is
  the parked vector (`embedVia_walkEnc`). The routine `exists_walkRoutine` realizes `−U_reg` there;
  `exists_transducerRoutine_of_realizes` with the catalyst of `exists_regWalk_transduces` puts the
  final state within `1/4` of the clock-`0` embedding of `±|⊥, e⟩`, whose readout (the second walk
  register, `clockRead`) is `e` with probability `1` (`qProb_clockRead_target`). The library's
  `sqrt_qProb_le_add` gives `√Pr[e] ≥ 3/4`.
* **Verification.** `postQuery_prob_eq_sum` makes the mass at `some u` the walk's mass at the labels
  that verify to `some u`, which by `exitCheck_adjOf` is the mass at `e` for `u = e` and `0`
  otherwise.
* **Two trials.** With no wrong label, `Pr[none] = 1 − Pr[some e]` for each trial
  (`pr_none_add_pr_some_of_forall_ne`); `pr_firstOf_none` multiplies the failures.
* **Height `0`.** The zero-query algorithm announcing `some 1`, padded with `padAlg`.

The proofs adapt the probes of the UB5 statement review.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees QuantumQueryComplexity Matrix

variable {n : ℕ}

/-! ### Budgets -/

/-- **The clock size** `K = 320 (n + 1)` of the transducer algorithm. -/
def clockSize (n : ℕ) : ℕ := 320 * (n + 1)

/-- **The queries of one trial**: `12` per clock value for the walk, then `3` to verify. -/
def trialBudget (n : ℕ) : ℕ := 12 * clockSize n + 3

/-- **The queries of exit finding**: two trials. -/
def exitBudget (n : ℕ) : ℕ := 2 * trialBudget n

/-- `exitBudget n = 7680 (n + 1) + 6`. -/
theorem exitBudget_eq (n : ℕ) : exitBudget n = 7680 * (n + 1) + 6 := by
  unfold exitBudget trialBudget clockSize
  omega

/-- The budget is below the headline count `10⁴ (n + 1)` of `exit_finding`. -/
theorem exitBudget_le (n : ℕ) : exitBudget n ≤ 10 ^ 4 * (n + 1) := by
  rw [exitBudget_eq]
  omega

/-- **The error of the transducer algorithm** with a catalyst of squared norm `5 (n + 1)`:
`2 √(5 (n + 1)) / √K = 1/4`. -/
theorem two_mul_sqrt_div_sqrt_clockSize (n : ℕ) :
    2 * Real.sqrt (5 * (n + 1)) / Real.sqrt (clockSize n) = 1 / 4 := by
  have hk : (clockSize n : ℝ) = 64 * (5 * ((n : ℝ) + 1)) := by
    unfold clockSize
    push_cast
    ring
  rw [hk, Real.sqrt_mul (by norm_num)]
  norm_num
  have hs : 0 < Real.sqrt (5 * ((n : ℝ) + 1)) := by positivity
  field_simp
  ring

/-! ### Verification -/

/-- **The verification of a trial's output `u`** from the three port answers `s` at `u`: keep `u`
if `u ≠ 0` and the answers pass the exit test, and return `none` otherwise. It is applied to the
answers of three completed reads at `u` (`QAlg.postQuery` with the ports `portAddr n (some u)`). -/
def exitCheck (u : Label n) (s : ReadScratch (Option (Label n)) 3) : Option (Label n) :=
  if u ≠ 0 ∧ ExitPorts s then some u else none

/-- **The check accepts exactly the exit** on a valid instance of positive height. -/
theorem exitCheck_adjOf {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    exitCheck u (readAnswers (portAddr n) (adjOf F) (some u)) = if u = e then some e else none := by
  have hp : (u ≠ 0 ∧ ExitPorts (readAnswers (portAddr n) (adjOf F) (some u))) ↔ u = e := by
    simpa [ExitPorts, readAnswers, portAddr] using exitTest_iff hn hF u
  unfold exitCheck
  by_cases hu : u = e
  · rw [ite_eq_left (hp.mpr hu), ite_eq_left hu, hu]
  · rw [ite_eq_right (mt hp.mp hu), ite_eq_right hu]

/-! ### The walk algorithm -/

/-- **The walk register in the read gadget's basis**: query registers idle, scratch blank. -/
def walkEnc (p : WalkReg n) : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) :=
  (none, none, blankScratch, p)

theorem walkEnc_injective : Function.Injective (walkEnc (n := n)) :=
  fun _ _ h => congrArg (fun b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) =>
    b.2.2.2) h

/-- Embedding along `walkEnc` is parking. -/
theorem embedVia_walkEnc (ψ : WalkReg n → ℂ) :
    Transducer.embedVia walkEnc ψ =
      readPark (ι := Label n × Fin 3) (σ := Option (Label n)) (k := 3) ψ := by
  funext ⟨i, a, s, p⟩
  by_cases h : i = none ∧ a = none ∧ s = blankScratch
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact (Transducer.embedVia_apply_self walkEnc_injective ψ p).trans (by simp [readPark])
  · rw [Transducer.embedVia_apply_of_forall_ne]
    · simp [readPark, h]
    · intro p' hp
      exact h ⟨(congrArg (fun b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) =>
          b.1) hp).symm,
        (congrArg (fun b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) =>
          b.2.1) hp).symm,
        (congrArg (fun b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) =>
          b.2.2.1) hp).symm⟩

/-- The readout of the walk's basis: the second walk register, with `⊥` read as `0`. -/
def walkRead (b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n)) : Label n :=
  b.2.2.2.2.getD 0

/-- The readout of the clocked basis of the transducer algorithm: `walkRead`, ignoring the clock
and the control bit. -/
def clockRead (n : ℕ) :
    QBasis (Label n × Fin 3) (Option (Label n))
      (ClockWork (Label n × Fin 3) (clockSize n) (WalkWork n)) → Label n :=
  dropCtrl (stripReadout walkRead)

/-- The ideal final state `±|0⟩_K ⊗ |⊥, e⟩` reads `e` with probability `1`. -/
theorem qProb_clockRead_target (c : Fin (clockSize n)) (e : Label n) :
    qProb (clockRead n) (embedClock c false
      (Transducer.embedVia walkEnc (((-1 : ℂ) ^ (n + 1)) • tgtVec e))) e = 1 := by
  rw [clockRead, embedClock, qProb_embedCtrl]
  change qProb (fun r => walkRead (r.1, r.2.1, r.2.2.2)) (embedReg c _) e = 1
  rw [qProb_embedReg walkRead c, embedVia_walkEnc]
  change qProb (fun b : QBasis (Label n × Fin 3) (Option (Label n)) (WalkWork n) =>
    (fun p : WalkReg n => p.2.getD 0) b.2.2.2) (readPark _) e = 1
  rw [qProb_readPark (ι := Label n × Fin 3) (σ := Option (Label n)) (k := 3)
      (fun p : WalkReg n => p.2.getD 0), qProb_smul, tgtVec, qProb_qBasis]
  simp

/-! ### Exit finding -/

/-- **The transducer algorithm**: at positive height, one algorithm, fixed before the input, with
`12 K` queries outputs the exit of every valid instance with probability at least `9/16`. -/
theorem exists_walkAlg (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        9 / 16 ≤ A.prob (adjOf F) (12 * clockSize n) e := by
  obtain ⟨R, hr, hR⟩ := exists_walkRoutine n
  have hK : 0 < clockSize n := by unfold clockSize; omega
  obtain ⟨T, ht, hT⟩ := exists_transducerRoutine_of_realizes R walkEnc walkEnc_injective walkPriv hK
  have hlen : T.len = 12 * clockSize n := by rw [ht, hr, Nat.mul_comm]
  let c : Fin (clockSize n) := ⟨0, hK⟩
  let init := embedClock c false (Transducer.embedVia walkEnc (srcVec n))
  have hinit : IsQState init := by
    change IsQState (embedCtrl false (embedReg c (Transducer.embedVia walkEnc (srcVec n))))
    rw [srcVec, Transducer.embedVia_qBasis]
    exact isQState_embedCtrl _ (isQState_embedReg _ (isQState_qBasis _))
  refine ⟨_, inferInstance, inferInstance, T.toAlg init hinit (clockRead n), ?_⟩
  intro F e hF
  have hreal (ψ : WalkReg n → ℂ) : R.run (adjOf F) *ᵥ Transducer.embedVia walkEnc ψ =
      Transducer.embedVia walkEnc ((-regWalk (adjOf F)) *ᵥ ψ) := by
    simpa only [embedVia_walkEnc] using hR (adjOf F) ψ
  obtain ⟨v, hv, hsize⟩ := exists_regWalk_transduces hn hF
  let goal := embedClock c false (Transducer.embedVia walkEnc (((-1 : ℂ) ^ (n + 1)) • tgtVec e))
  let out := T.run (adjOf F) *ᵥ init
  have hrad : qNorm (out - goal) ≤ 1 / 4 := calc
    _ ≤ 2 * qNorm v / Real.sqrt (clockSize n) := hT (adjOf F) _ hreal _ _ _ hv
    _ ≤ 2 * Real.sqrt (5 * (n + 1)) / Real.sqrt (clockSize n) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsize) (by norm_num)) (Real.sqrt_nonneg _)
    _ = 1 / 4 := two_mul_sqrt_div_sqrt_clockSize n
  have h := sqrt_qProb_le_add (clockRead n) e goal out
  rw [show qProb (clockRead n) goal e = 1 from qProb_clockRead_target c e, Real.sqrt_one,
    qNorm_sub_comm goal out] at h
  have hs : 3 / 4 ≤ Real.sqrt (qProb (clockRead n) out e) := by linarith
  have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3 / 4) hs
  rw [Real.mul_self_sqrt (qProb_nonneg _ _ _)] at hsq
  rw [QAlg.prob, ← hlen, QRoutine.toAlg_state_len]
  change 9 / 16 ≤ qProb (clockRead n) out e
  linarith

/-- **One verified trial**: at positive height, a trial with `trialBudget n` queries outputs
`some e` with probability at least `9/16` on every valid instance, and never a wrong label. -/
theorem exists_exitTrialOnce (hn : 1 ≤ n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n), T.q = trialBudget n ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        9 / 16 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  obtain ⟨W, fW, dW, A, hA⟩ := exists_walkAlg hn
  let sel := fun u : Label n => portAddr n (some u)
  let q := 12 * clockSize n
  let T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n) :=
    { W := _, alg := A.postQuery sel q exitCheck, q := q + 3 }
  refine ⟨T, rfl, ?_⟩
  intro F e hF
  have hcheck (o : Label n) : exitCheck o (fun m => Option.map (adjOf F) (sel o m)) =
      (if o = e then some e else none) := exitCheck_adjOf hn hF o
  have law (u : Label n) :
      T.pr (adjOf F) (some u) = if u = e then A.prob (adjOf F) q e else 0 := by
    change (A.postQuery sel q exitCheck).prob (adjOf F) (q + 3) (some u) = _
    rw [postQuery_prob_eq_sum, Finset.sum_filter]
    by_cases hu : u = e
    · subst u
      simp [hcheck]
    · simp [hcheck, hu, Ne.symm hu]
  exact ⟨by simpa [law] using hA F e hF, fun u hu => by simp [law, hu]⟩

/-- At height `0` the exit of a valid instance is `1`. -/
theorem eq_one_of_isWeldedTrees_zero {F : Label 0 → Color → Label 0} {e : Label 0}
    (hF : IsWeldedTrees 0 F 0 e) : e = 1 := by
  obtain ⟨_, col, hc⟩ := isWeldedTrees_iff.mp hF
  have h0 := (hc.1 0).mpr rfl
  have he := (hc.2.1 e).mpr rfl
  have hne : e ≠ 0 := by rintro rfl; rw [h0] at he; contradiction
  exact (by decide +kernel : ∀ v : Label 0, v ≠ 0 → v = 1) e hne

/-- A trial with no wrong label fails exactly when it does not output `e`. -/
theorem pr_none_add_pr_some_of_forall_ne {ι σ O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype O] [DecidableEq O] (T : OTrial ι σ O) (a : ι → σ) (e : O)
    (hw : ∀ u, u ≠ e → T.pr a (some u) = 0) : T.pr a none + T.pr a (some e) = 1 := by
  have h := T.sum_pr a
  rw [Fintype.sum_option, Finset.sum_eq_single e (fun u _ hu => hw u hu) (by simp)] at h
  exact h

/-- Two verified trials at positive height. -/
theorem exists_exitTrial_of_pos (hn : 1 ≤ n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n), T.q = exitBudget n ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        207 / 256 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  obtain ⟨T, hq, hT⟩ := exists_exitTrialOnce hn
  let B := OTrial.firstOf [T, T]
  refine ⟨B, by simp [B, OTrial.firstOf_q, exitBudget, hq, two_mul], ?_⟩
  intro F e hF
  obtain ⟨hgood, hwrong⟩ := hT F e hF
  have hw (u : Label n) (hu : u ≠ e) : B.pr (adjOf F) (some u) = 0 := by
    simp [B, OTrial.firstOf, OTrial.pr_orElse_some, OTrial.pr_never_some, hwrong u hu]
  have hf := pr_none_add_pr_some_of_forall_ne T (adjOf F) e hwrong
  have hf' := pr_none_add_pr_some_of_forall_ne B (adjOf F) e hw
  have hfmax : T.pr (adjOf F) none ≤ 7 / 16 := by linarith
  have hs := mul_self_le_mul_self (T.pr_nonneg (adjOf F) none) hfmax
  have hprod : B.pr (adjOf F) none = T.pr (adjOf F) none * T.pr (adjOf F) none := by
    simp [B, OTrial.pr_firstOf_none]
  exact ⟨by rw [hprod] at hf'; linarith, hw⟩

/-- At height `0`: the zero-query trial announcing `some 1`, padded to `exitBudget 0`. -/
theorem exists_exitTrial_zero :
    ∃ T : OTrial (Label 0 × Fin 3) (Option (Label 0)) (Label 0), T.q = exitBudget 0 ∧
      ∀ (F : Label 0 → Color → Label 0) (e : Label 0), IsWeldedTrees 0 F 0 e →
        207 / 256 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  let p : QBasis (Label 0 × Fin 3) (Option (Label 0)) Unit := (none, none, ())
  let A := (QRoutine.identity (ι := Label 0 × Fin 3) (σ := Option (Label 0)) (W := Unit)).toAlg
    (qBasis p) (isQState_qBasis _) (fun _ => (some 1 : Option (Label 0)))
  let T : OTrial (Label 0 × Fin 3) (Option (Label 0)) (Label 0) :=
    { W := _, alg := padAlg A 0 (exitBudget 0), q := 0 + exitBudget 0 }
  refine ⟨T, by simp [T], ?_⟩
  intro F e hF
  have he := eq_one_of_isWeldedTrees_zero hF
  subst e
  have h (u : Label 0) : T.pr (adjOf F) (some u) = if (1 : Label 0) = u then 1 else 0 := by
    change (padAlg A 0 (exitBudget 0)).prob _ (0 + exitBudget 0) _ = _
    rw [padAlg_prob, QAlg.prob]
    have hstate : A.state (adjOf F) 0 = qBasis p := by
      change (1 : Matrix _ _ ℂ) *ᵥ qBasis p = qBasis p
      exact Matrix.one_mulVec _
    rw [hstate, qProb_qBasis]
    simp [A, QRoutine.toAlg]
  exact ⟨by rw [h, ite_eq_left rfl]; norm_num, fun u hu => by rw [h, ite_eq_right hu.symm]⟩

/-- **Exit finding, the option-valued law**: at every height, a trial with `exitBudget n` queries
outputs `some e` with probability at least `207/256` on every valid instance, and never a wrong
label. -/
theorem exists_exitTrial (n : ℕ) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Label n), T.q = exitBudget n ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        207 / 256 ≤ T.pr (adjOf F) (some e) ∧ ∀ u, u ≠ e → T.pr (adjOf F) (some u) = 0 := by
  cases n with
  | zero => exact exists_exitTrial_zero
  | succ k => exact exists_exitTrial_of_pos (Nat.succ_pos k)

end QuantumQueryProblems.WeldedTrees.Upper
