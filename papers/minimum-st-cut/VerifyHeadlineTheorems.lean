import QuantumQueryProblems.MinimumSTCut.Upper.DenseBounds

/-! # Weighted minimum s–t cut: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, or a
library theorem that the page cites, word for word, and proves it by citing the library. If this
file compiles, the library proves exactly these statements. After every theorem, an axiom check
(`#print axioms`, guarded by `#guard_msgs`) confirms that the proof uses only Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry` and no extra assumption.
Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the size of the budget for moderate `n`, the existence of exact
weight codes, the lower bound in the paper's existential form, and the fact that the hypotheses
of the lower bounds can be met (by the algorithm of the upper bound). The `example`s are the
page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/minimum-st-cut/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace MinimumSTCutHeadlineVerification

/-! ## The library's model: unfolded definitions -/

section Model

open QuantumQueryComplexity
open scoped Matrix

variable {ι σ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype W] [DecidableEq W]

/-- The state after `t + 1` queries: a query, then the next input-independent unitary. -/
theorem state_succ_unfold (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'MinimumSTCutHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumSTCutHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'MinimumSTCutHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumSTCutHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'MinimumSTCutHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumSTCutHeadlineVerification.oracleMap_none

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'MinimumSTCutHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumSTCutHeadlineVerification.prob_unfold

/-- The success probability of an algorithm for a relation: the mass of the final state on
outputs that are valid for the input. -/
theorem successProbOn_unfold {X : Type} (A : QAlg ι σ O W) (t : ℕ) (read : X → ι → σ)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    successProbOn A t read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (A.state (read x) t h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'MinimumSTCutHeadlineVerification.successProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.successProbOn_unfold

/-- Solving a relation with error `ε`: a valid output with probability at least `1 − ε`, on
every input of the promise. -/
theorem solvesWithErrorOn_unfold {X : Type} [Fintype X] (A : QAlg ι σ O W) (t : ℕ)
    (read : X → ι → σ) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (ε : ℝ) :
    SolvesWithErrorOn A t read Good ε ↔ ∀ x, 1 - ε ≤ successProbOn A t read Good x :=
  Iff.rfl

/-- info: 'MinimumSTCutHeadlineVerification.solvesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.solvesWithErrorOn_unfold

/-- The two ways of writing a success probability agree: summing `A.prob` over the valid outputs
(the form of Theorem 1) is the mass on valid outputs (the form of the lower bounds). -/
theorem sum_ite_prob_eq_goodProb [Fintype O] [DecidableEq O] (A : QAlg ι σ O W) (P : O → Prop)
    [DecidablePred P] (a : ι → σ) (t : ℕ) :
    (∑ o, if P o then A.prob a t o else 0) = goodProb A.readout P (A.state a t) := by
  rw [goodProb_eq_sum_ite]
  simp only [QAlg.prob, qProb]
  calc (∑ o, if P o then ∑ h, (if A.readout h = o then Complex.normSq (A.state a t h) else 0)
        else 0)
      = ∑ o, ∑ h, (if P o then (if A.readout h = o then Complex.normSq (A.state a t h) else 0)
          else 0) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases hp : P o <;> simp [hp]
    _ = ∑ h, ∑ o, (if P o then (if A.readout h = o then Complex.normSq (A.state a t h) else 0)
          else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_eq_single (A.readout h)]
        · simp
        · intro o _ ho
          simp [Ne.symm ho]
        · simp

/-- info: 'MinimumSTCutHeadlineVerification.sum_ite_prob_eq_goodProb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.sum_ite_prob_eq_goodProb

/-- A weaker validity predicate has at least the same success probability. -/
theorem goodProb_mono {H : Type} [Fintype H] [DecidableEq H] (rd : H → O) {P Q : O → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ o, P o → Q o) (ψ : H → ℂ) :
    goodProb rd P ψ ≤ goodProb rd Q ψ := by
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hp : P (rd h)
  · simp [hp, hPQ _ hp]
  · simp only [hp, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- info: 'MinimumSTCutHeadlineVerification.goodProb_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.goodProb_mono

end Model

/-! ## Graphs, cuts and the arrays: the page's examples and two library facts -/

section Graphs

open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumSTCut

/-- The triangle with `w(0,1) = 2`, `w(1,2) = 3`, `w(0,2) = 1`: the minimum `0`–`2` cut is `3`,
and `{0}` is a minimum shore. -/
example : stMinCut (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)) 0 2 = 3 ∧
    IsMinSTShore (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)) 0 2 {0} := by
  decide +kernel

/-- The sorted arrays of the triangle, with the weight code `w ↦ ⌊w⌋ mod 4`: vertex `1` has
degree `2`; its second entry is vertex `2` with weight code `3`; its third slot is blank. -/
example : orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inl 1) = .inl 2 ∧
    orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inr (1, 1)) = .inr (some (2, 3)) ∧
    orderedRead (fun w : ℚ => Fin.ofNat 4 ⌊w⌋₊)
      (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ : WGraph (Fin 3))
      (.inr (1, 2)) = .inr none := by
  have h : (⟨![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]], by decide, by decide, by decide⟩ :
      WGraph (Fin 3)).nbrs 1 = {0, 2} := by decide +kernel
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  simp [orderedRead, arrayRead, sortedTable, Finset.orderEmbOfFin_apply, h, Finset.sort_insert]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem check_isMinSTShore_iff {G : WGraph V} {s t : V} {S : Finset V} :
    IsMinSTShore G s t S ↔ IsSTShore s t S ∧ cutWeight G S = stMinCut G s t :=
  QuantumQueryProblems.MinimumSTCut.isMinSTShore_iff

/-- info: 'MinimumSTCutHeadlineVerification.check_isMinSTShore_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_isMinSTShore_iff

theorem check_exists_isMinSTShore (G : WGraph V) {s t : V} (hst : s ≠ t) :
    ∃ S, IsMinSTShore G s t S :=
  QuantumQueryProblems.MinimumSTCut.exists_isMinSTShore G hst

/-- info: 'MinimumSTCutHeadlineVerification.check_exists_isMinSTShore' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_exists_isMinSTShore

end Graphs

/-! ## Theorem 1: the upper bound -/

section Upper

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumSTCut
open QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryProblems.MinimumSTCut.Lower (HasWeightCap)

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

open scoped Classical in
theorem check_orderedOrUnorderedArray_stMinCut_upper (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0 :=
  QuantumQueryProblems.MinimumSTCut.Upper.orderedOrUnorderedArray_stMinCut_upper code dec s t hst m
    τ hτ

/-- info: 'MinimumSTCutHeadlineVerification.check_orderedOrUnorderedArray_stMinCut_upper' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_orderedOrUnorderedArray_stMinCut_upper

theorem check_weightedSTQueryBudget_le (n m : ℕ) {τ : ℝ} (hn : 0 < n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n m τ : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) :=
  QuantumQueryProblems.MinimumSTCut.Upper.weightedSTQueryBudget_le n m hn hτ

/-- info: 'MinimumSTCutHeadlineVerification.check_weightedSTQueryBudget_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_weightedSTQueryBudget_le

omit [Fintype C] [DecidableEq C] in
/-- A good joint answer, unfolded: a minimum shore, and value records whose decoded weights sum to
the minimum cut value. -/
theorem sweepAnswerGood_iff (dec : C → ℚ) (G : WGraph (Fin n)) (s t : Fin n)
    (o : JointSTAnswer n C) :
    SweepAnswerGood dec G s t o ↔ IsMinSTShore G s t o.1 ∧ ∑ e ∈ o.2, dec e.2.2 = stMinCut G s t :=
  Iff.rfl

/-- info: 'MinimumSTCutHeadlineVerification.sweepAnswerGood_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.sweepAnswerGood_iff

/-- The logarithmic factor of the budget is `⌈log₂ n⌉ + 1`. -/
theorem sweepLog_eq (n : ℕ) : sweepLog n = Nat.clog 2 n + 1 :=
  rfl

/-- info: 'MinimumSTCutHeadlineVerification.sweepLog_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MinimumSTCutHeadlineVerification.sweepLog_eq

/-- For `τ > n` the budget is `n + min(2m, n²)`: read the degrees, then every entry. -/
theorem weightedSTQueryBudget_of_lt (n m : ℕ) {τ : ℝ} (h : (n : ℝ) < τ) :
    weightedSTQueryBudget n m τ = n + min (2 * m) (n ^ 2) := by
  unfold weightedSTQueryBudget
  rw [ite_eq_right (not_le.mpr h)]

/-- info: 'MinimumSTCutHeadlineVerification.weightedSTQueryBudget_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.weightedSTQueryBudget_of_lt

/-- **The budget for moderate `n`.** For `2 ≤ n ≤ 5·10^16` and every `m` and `τ ≥ 1`, the budget is
at least `n + min(2m, n²)`, the cost of reading every degree and then every entry of a graph with at
most `m` edges. So Theorem 1 improves on reading the whole graph only for larger `n`. -/
theorem budget_ge_full_read (n m : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) (hn2 : 2 ≤ n)
    (hn : n ≤ 5 * 10 ^ 16) :
    n + min (2 * m) (n ^ 2) ≤ weightedSTQueryBudget n m τ := by
  unfold weightedSTQueryBudget
  split_ifs with hτn
  · apply Nat.add_le_add_left
    apply min_le_min_left
    -- `n² ≤ sweepBodyBudget n K` with `K = n ⌈τ⌉ ≥ n`.
    set K := sweepWeightK n τ with hKdef
    have hK : n ≤ K := by
      have h1 : 1 ≤ ⌈τ⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (by linarith)).ne'
      simpa [hKdef, sweepWeightK] using Nat.mul_le_mul_left n h1
    have hb : 1 ≤ bandCountBase n := Nat.clog_pos (by norm_num) (by omega)
    have htries : 6 ≤ sweepTries n := by
      have := sweepLog_pos n
      unfold sweepTries
      omega
    have hsq : Nat.sqrt n ≤ Nat.sqrt K := Nat.sqrt_le_sqrt hK
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hsn : Nat.sqrt n < 244192932 := Nat.sqrt_lt.mpr (by omega)
    have hacq : 2 * (294919 * 6 * (69 * n * (Nat.sqrt n + 1))) ≤
        2 * sweepAcquisitionBudget n K := by
      unfold sweepAcquisitionBudget
      have h1 : 69 * n * (Nat.sqrt n + 1) ≤ 69 * n * (Nat.sqrt K + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 294919 * 6 ≤ 294919 * sweepTries n := Nat.mul_le_mul_left _ htries
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
    have hbody : 2 * sweepAcquisitionBudget n K ≤ sweepBodyBudget n K := by
      unfold sweepBodyBudget sweepBucketBudget
      have hbb : 2 ≤ 2 * bandCountBase n * bandCountBase n := by nlinarith
      calc 2 * sweepAcquisitionBudget n K
          ≤ 2 * bandCountBase n * bandCountBase n * sweepAcquisitionBudget n K :=
            Nat.mul_le_mul_right _ hbb
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hmain : n ^ 2 ≤ 2 * (294919 * 6 * (69 * n * (Nat.sqrt n + 1))) := by
      have hs1 : Nat.sqrt n + 1 ≤ 244192932 := hsn
      have hn' : n ≤ 244192932 * (Nat.sqrt n + 1) :=
        hlt.le.trans (Nat.mul_le_mul_right _ hs1)
      nlinarith
    exact hmain.trans (hacq.trans hbody)
  · exact le_rfl

/-- info: 'MinimumSTCutHeadlineVerification.budget_ge_full_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.budget_ge_full_read

/-- A graph on `n` vertices has at most `n²/2` edges. So Theorem 1 with `m = n²` covers every graph
on `n` vertices. -/
theorem two_mul_edges_le (G : WGraph (Fin n)) : 2 * G.edges.card ≤ n ^ 2 := by
  rw [← degreeSum]
  calc ∑ v, G.deg v ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ => (degree_lt_size G v).le
    _ = n ^ 2 := by simp [pow_two]

/-- info: 'MinimumSTCutHeadlineVerification.two_mul_edges_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.two_mul_edges_le

/-- **Exact codes exist.** For every finite set `Q` of rationals there is a finite alphabet with a
code and a decoder that recover every weight in `Q`; Theorem 1 then covers every graph whose
weights lie in `Q`. -/
theorem exists_exact_code (Q : Finset ℚ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (code : ℚ → C) (dec : C → ℚ),
      ∀ w ∈ Q, dec (code w) = w := by
  classical
  refine ⟨Option {w // w ∈ Q}, inferInstance, inferInstance,
    fun w => if h : w ∈ Q then some ⟨w, h⟩ else none,
    fun c => c.elim 0 Subtype.val, ?_⟩
  intro w hw
  simp [hw]

/-- info: 'MinimumSTCutHeadlineVerification.exists_exact_code' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.exists_exact_code

end Upper

/-! ## Theorem 2: the lower bound -/

section Lower

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumSTCut
open QuantumQueryProblems.MinimumSTCut.Lower

variable {n : ℕ} {τ : ℝ}

theorem check_all_n_ordered_value_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z o => IsValueOutput valueDecode (allSizeHardGraph hn τ z.1)
        (allSizeSource hn) (allSizeTerminal hn) o)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T :=
  QuantumQueryProblems.MinimumSTCut.Lower.all_n_ordered_value_lower hn hτ code valueDecode A T hA

/-- info: 'MinimumSTCutHeadlineVerification.check_all_n_ordered_value_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_all_n_ordered_value_lower

theorem check_all_n_ordered_shore_lower (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z S =>
        IsMinSTShore (allSizeHardGraph hn τ z.1) (allSizeSource hn) (allSizeTerminal hn) S)
      (1 / 3)) :
    min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T :=
  QuantumQueryProblems.MinimumSTCut.Lower.all_n_ordered_shore_lower hn hτ code A T hA

/-- info: 'MinimumSTCutHeadlineVerification.check_all_n_ordered_shore_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_all_n_ordered_shore_lower

theorem check_allSizeSource_ne_terminal (hn : 33 ≤ n) :
    allSizeSource hn ≠ allSizeTerminal hn :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSizeSource_ne_terminal hn

/-- info: 'MinimumSTCutHeadlineVerification.check_allSizeSource_ne_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSizeSource_ne_terminal

theorem check_allSizeHardGraph_weightCap (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    (z : OffDiag (allSizeQ n) → Bool) : HasWeightCap τ (allSizeHardGraph hn τ z) :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_weightCap hn hτ z

/-- info: 'MinimumSTCutHeadlineVerification.check_allSizeHardGraph_weightCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSizeHardGraph_weightCap

theorem check_allSizeHardGraph_deg_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (allSizeHardGraph hn τ z).deg v = (allSizeHardGraph hn τ z').deg v :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_deg_eq hn τ z z' v

/-- info: 'MinimumSTCutHeadlineVerification.check_allSizeHardGraph_deg_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSizeHardGraph_deg_eq

theorem check_allSizeHardGraph_weightedDegree_eq (hn : 33 ≤ n) (τ : ℝ)
    (z z' : OffDiag (allSizeQ n) → Bool) (v : Fin n) :
    (∑ u, (allSizeHardGraph hn τ z).w v u) = ∑ u, (allSizeHardGraph hn τ z').w v u :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSizeHardGraph_weightedDegree_eq hn τ z z' v

/-- info: 'MinimumSTCutHeadlineVerification.check_allSizeHardGraph_weightedDegree_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSizeHardGraph_weightedDegree_eq

theorem check_allSize_padding_le (hn : 33 ≤ n) : n - allSizeN₀ n ≤ 31 :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSize_padding_le hn

/-- info: 'MinimumSTCutHeadlineVerification.check_allSize_padding_le' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSize_padding_le

theorem check_allSize_scale_eq_min (n : ℕ) (τ : ℝ) :
    (n : ℝ) * Real.sqrt ((n : ℝ) * min (n : ℝ) τ) =
      min ((n : ℝ)^2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) :=
  QuantumQueryProblems.MinimumSTCut.Lower.allSize_scale_eq_min n τ

/-- info: 'MinimumSTCutHeadlineVerification.check_allSize_scale_eq_min' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSize_scale_eq_min

/-- **The family is not empty**: some switch pattern has exactly `d + 1` ones. -/
theorem countPromise_nonempty (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    Nonempty (CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ))) := by
  classical
  obtain ⟨_, hN⟩ := countingParams (allSizeQ_ge hn) (allSizeW_pos hn hτ) (allSizeW_le_q n τ)
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (OffDiag (allSizeQ n))))
    (n := countingLevel (allSizeQ n) (allSizeW n τ) + 1)
    (by rw [Finset.card_univ]; omega)
  refine ⟨⟨QuantumQueryProblems.MinimumCut.Lower.ind S, Or.inl ?_⟩⟩
  have h : QuantumQueryProblems.MinimumCut.Lower.ones
      (QuantumQueryProblems.MinimumCut.Lower.ind S) = S := by
    ext u
    simp [QuantumQueryProblems.MinimumCut.Lower.ones, QuantumQueryProblems.MinimumCut.Lower.ind]
  rw [QuantumQueryProblems.MinimumCut.Lower.hw, h, hS]

/-- info: 'MinimumSTCutHeadlineVerification.countPromise_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.countPromise_nonempty

end Lower

section LowerFixed

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumSTCut
open QuantumQueryProblems.MinimumSTCut.Lower

variable {q W : ℕ}

theorem check_ordered_value_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x o => IsValueOutput valueDecode (hardGraph q W x.1) (source q) (terminal q) o)
      (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T :=
  QuantumQueryProblems.MinimumSTCut.Lower.ordered_value_lower hq hq8 hW hWq code valueDecode A T hA

/-- info: 'MinimumSTCutHeadlineVerification.check_ordered_value_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_ordered_value_lower

theorem check_ordered_shore_lower (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W)
    (hWq : W ≤ q)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C)
      (Finset (Fin (4 * q + 1))) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x S => IsMinSTShore (hardGraph q W x.1) (source q) (terminal q) S) (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T :=
  QuantumQueryProblems.MinimumSTCut.Lower.ordered_shore_lower hq hq8 hW hWq code A T hA

/-- info: 'MinimumSTCutHeadlineVerification.check_ordered_shore_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_ordered_shore_lower

end LowerFixed

/-! ## The hard family's edge count, and both theorems in one model -/

section Dense

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumSTCut
open QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryProblems.MinimumSTCut.Lower

variable {n : ℕ} {τ : ℝ}

theorem check_hardFamilyEdges_dense (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    n ^ 2 ≤ 256 * hardFamilyEdges hn τ :=
  QuantumQueryProblems.MinimumSTCut.Upper.hardFamilyEdges_dense hn hτ

/-- info: 'MinimumSTCutHeadlineVerification.check_hardFamilyEdges_dense' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_hardFamilyEdges_dense

theorem check_allSizeHardGraph_edges_eq_public (hn : 33 ≤ n) (τ : ℝ)
    (z : OffDiag (allSizeQ n) → Bool) :
    (allSizeHardGraph hn τ z).edges.card = hardFamilyEdges hn τ :=
  QuantumQueryProblems.MinimumSTCut.Upper.allSizeHardGraph_edges_eq_public hn τ z

/-- info: 'MinimumSTCutHeadlineVerification.check_allSizeHardGraph_edges_eq_public' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_allSizeHardGraph_edges_eq_public

/-- **Theorem 2 in the paper's form.** For `n ≥ 33` and `τ ≥ 1` there are a nonempty finite family
of graphs on `Fin n` and vertices `s ≠ t` such that every graph of the family has at least `n²/256`
edges and weights in `[1, τ]`, all of them have the same degree and the same weighted degree at
every vertex, and every algorithm that outputs the exact value, or a minimum shore, with error at
most `1/3` from the sorted arrays of every graph of the family makes at least
`min(n², n√(nτ))/48960` queries. -/
theorem theorem_2_paper_form (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    ∃ (Z : Type) (_ : Fintype Z) (G : Z → WGraph (Fin n)) (s t : Fin n),
      Nonempty Z ∧ s ≠ t ∧
      (∀ z, n ^ 2 ≤ 256 * (G z).edges.card) ∧
      (∀ z, HasWeightCap τ (G z)) ∧
      (∀ z z' v, (G z).deg v = (G z').deg v ∧ (∑ u, (G z).w v u) = ∑ u, (G z').w v u) ∧
      (∀ {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
        (code : ℚ → C) (valueDecode : O → ℚ) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O Space)
        (T : ℕ),
        SolvesWithErrorOn A T (fun z => orderedRead code (G z))
          (fun z o => IsValueOutput valueDecode (G z) s t o) (1 / 3) →
        min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T) ∧
      (∀ {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
        (code : ℚ → C) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) Space)
        (T : ℕ),
        SolvesWithErrorOn A T (fun z => orderedRead code (G z))
          (fun z S => IsMinSTShore (G z) s t S) (1 / 3) →
        min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T) := by
  refine ⟨CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)),
    inferInstance, fun z => allSizeHardGraph hn τ z.1, allSizeSource hn, allSizeTerminal hn,
    countPromise_nonempty hn hτ, allSizeSource_ne_terminal hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [allSizeHardGraph_edges_eq_public]
    exact hardFamilyEdges_dense hn hτ
  · intro z
    exact allSizeHardGraph_weightCap hn hτ z.1
  · intro z z' v
    exact ⟨allSizeHardGraph_deg_eq hn τ z.1 z'.1 v,
      allSizeHardGraph_weightedDegree_eq hn τ z.1 z'.1 v⟩
  · intro C O Space _ _ _ _ code valueDecode A T hA
    exact all_n_ordered_value_lower hn hτ code valueDecode A T hA
  · intro C Space _ _ _ _ code A T hA
    exact all_n_ordered_shore_lower hn hτ code A T hA

/-- info: 'MinimumSTCutHeadlineVerification.theorem_2_paper_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.theorem_2_paper_form

section Endpoint

variable {C : Type} [Fintype C] [DecidableEq C]

open scoped Classical in
theorem check_stMinCut_dense_query_bounds (hn : 33 ≤ n) (hτ : 1 ≤ τ) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    let s := allSizeSource hn
    let t := allSizeTerminal hn
    let m := hardFamilyEdges hn τ
    let bound := min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0) ∧
    (∀ {O W : Type} [Fintype W] [DecidableEq W] (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsValueOutput value G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsMinSTShore G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) :=
  QuantumQueryProblems.MinimumSTCut.Upper.stMinCut_dense_query_bounds hn hτ code dec hOne hHeavy

/-- info: 'MinimumSTCutHeadlineVerification.check_stMinCut_dense_query_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.check_stMinCut_dense_query_bounds

/-- **The hypotheses of the lower bounds can be met.** With a weight code that recovers the two
weights `1` and `W` of the hard family, the algorithm of Theorem 1, read as a value algorithm or
(by keeping only the shore) as a shore algorithm, satisfies the hypothesis of each lower bound of
the combined theorem, and of each lower bound of Theorem 2, at the budget of Theorem 1. -/
theorem lower_hypotheses_met (hn : 33 ≤ n) (hτ : 1 ≤ τ) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    (∃ (O W : Type) (_ : Fintype W) (_ : DecidableEq W) (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb →
        G.edges.card ≤ hardFamilyEdges hn τ →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsValueOutput value G (allSizeSource hn) (allSizeTerminal hn))
          (A.state (arrayRead code G nb) (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ))) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb →
        G.edges.card ≤ hardFamilyEdges hn τ →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsMinSTShore G (allSizeSource hn) (allSizeTerminal hn))
          (A.state (arrayRead code G nb) (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ))) ∧
    (∃ (O W : Type) (_ : Fintype W) (_ : DecidableEq W) (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W),
      SolvesWithErrorOn A (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ)
        (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
          orderedRead code (allSizeHardGraph hn τ z.1))
        (fun z o => IsValueOutput value (allSizeHardGraph hn τ z.1)
          (allSizeSource hn) (allSizeTerminal hn) o)
        (1 / 3)) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W),
      SolvesWithErrorOn A (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ)
        (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
          orderedRead code (allSizeHardGraph hn τ z.1))
        (fun z S =>
          IsMinSTShore (allSizeHardGraph hn τ z.1) (allSizeSource hn) (allSizeTerminal hn) S)
        (1 / 3)) := by
  classical
  obtain ⟨W, hW, hWd, A, hA⟩ := orderedOrUnorderedArray_stMinCut_upper code dec
    (allSizeSource hn) (allSizeTerminal hn) (allSizeSource_ne_terminal hn)
    (hardFamilyEdges hn τ) τ hτ
  set T := weightedSTQueryBudget n (hardFamilyEdges hn τ) τ
  set s := allSizeSource hn
  set t := allSizeTerminal hn
  let value : JointSTAnswer n C → ℚ := fun o => ∑ e ∈ o.2, dec e.2.2
  -- The value algorithm: `A` itself, with the decoder of its value records.
  have hval : ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb →
      G.edges.card ≤ hardFamilyEdges hn τ →
      (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
      2 / 3 ≤ goodProb A.readout (IsValueOutput value G s t) (A.state (arrayRead code G nb) T) := by
    intro G nb hnb hm hdec hw
    refine (hA G nb hnb hm hdec hw).trans ?_
    rw [sum_ite_prob_eq_goodProb]
    exact goodProb_mono _ (fun o ho => ho.2) _
  -- The shore algorithm: `A` with its readout followed by the first projection.
  have hshore : ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb →
      G.edges.card ≤ hardFamilyEdges hn τ →
      (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
      2 / 3 ≤ goodProb (A.postcomp Prod.fst).readout (IsMinSTShore G s t)
        ((A.postcomp Prod.fst).state (arrayRead code G nb) T) := by
    intro G nb hnb hm hdec hw
    refine (hA G nb hnb hm hdec hw).trans ?_
    rw [sum_ite_prob_eq_goodProb, QAlg.postcomp_state, QAlg.postcomp_readout,
      goodProb_eq_sum_ite, goodProb_eq_sum_ite]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hg : SweepAnswerGood dec G s t (A.readout h)
    · simp [hg, hg.1]
    · simp only [hg, ite_false]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  -- On the hard family with its sorted arrays, the hypotheses of Theorem 1 hold.
  have hfam : ∀ z : OffDiag (allSizeQ n) → Bool,
      IsNbrTable (allSizeHardGraph hn τ z) (sortedTable (allSizeHardGraph hn τ z)) ∧
      (allSizeHardGraph hn τ z).edges.card ≤ hardFamilyEdges hn τ ∧
      (∀ u v, 0 < (allSizeHardGraph hn τ z).w u v →
        dec (code ((allSizeHardGraph hn τ z).w u v)) = (allSizeHardGraph hn τ z).w u v) ∧
      HasWeightCap τ (allSizeHardGraph hn τ z) := fun z =>
    ⟨(isSortedTable_sortedTable _).1, (allSizeHardGraph_edges_eq_public hn τ z).le,
      allSizeHardGraph_encoded hn code dec hOne hHeavy z, allSizeHardGraph_weightCap hn hτ z⟩
  refine ⟨⟨_, W, hW, hWd, value, A, hval⟩, ⟨W, hW, hWd, A.postcomp Prod.fst, hshore⟩,
    ⟨_, W, hW, hWd, value, A, ?_⟩, ⟨W, hW, hWd, A.postcomp Prod.fst, ?_⟩⟩
  · intro z
    obtain ⟨h1, h2, h3, h4⟩ := hfam z.1
    have h := hval _ _ h1 h2 h3 h4
    simpa only [successProbOn, orderedRead, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using h
  · intro z
    obtain ⟨h1, h2, h3, h4⟩ := hfam z.1
    have h := hshore _ _ h1 h2 h3 h4
    simpa only [successProbOn, orderedRead, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using h

/-- info: 'MinimumSTCutHeadlineVerification.lower_hypotheses_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.lower_hypotheses_met

/-- **The two bounds are consistent**: on the hard family's edge count, the lower bound is at most
the budget of Theorem 1. -/
theorem lower_bound_le_budget (hn : 33 ≤ n) (hτ : 1 ≤ τ) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960
      ≤ weightedSTQueryBudget n (hardFamilyEdges hn τ) τ := by
  obtain ⟨-, -, -, ⟨W, _, _, A, hA⟩⟩ := lower_hypotheses_met hn hτ code dec hOne hHeavy
  exact all_n_ordered_shore_lower hn hτ code A _ hA

/-- info: 'MinimumSTCutHeadlineVerification.lower_bound_le_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.lower_bound_le_budget

/-- **The budget on the hard family's edge count** `m₀`: since `2m₀ ≤ n²`, it is at most
`n + min(n², 4.8·10¹³ n√(nτ) (⌈log₂ n⌉ + 1)⁶)`. -/
theorem dense_budget_le (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ : ℝ)
      ≤ (n : ℝ) + min ((n : ℝ) ^ 2)
        (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) := by
  have hm := two_mul_edges_le (allSizeHardGraph hn τ (fun _ => false))
  have hmR : 2 * (hardFamilyEdges hn τ : ℝ) ≤ (n : ℝ) ^ 2 := by
    unfold hardFamilyEdges
    exact_mod_cast hm
  refine (weightedSTQueryBudget_le n _ (by omega) hτ).trans ?_
  gcongr

/-- info: 'MinimumSTCutHeadlineVerification.dense_budget_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.dense_budget_le

/-- **The gap between the two bounds is polylogarithmic.** On the hard family's edge count, the
budget of Theorem 1 is at most `1 + 4.8·10¹³ (⌈log₂ n⌉ + 1)⁶` times `min(n², n√(nτ))`, which is
`48960` times the lower bound of Theorem 2. -/
theorem dense_budget_le_ratio (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ : ℝ)
      ≤ (1 + 48000000000000 * (sweepLog n : ℝ) ^ 6)
        * min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) := by
  set x := (n : ℝ) * Real.sqrt ((n : ℝ) * τ) with hxdef
  set k := 48000000000000 * (sweepLog n : ℝ) ^ 6 with hkdef
  have hL : (1 : ℝ) ≤ (sweepLog n : ℝ) ^ 6 :=
    one_le_pow₀ (by exact_mod_cast sweepLog_pos n)
  have hk : 1 ≤ k := by rw [hkdef]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq : 1 ≤ Real.sqrt ((n : ℝ) * τ) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have hx : (n : ℝ) ≤ x := by
    rw [hxdef]
    nlinarith
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hnM : (n : ℝ) ≤ min ((n : ℝ) ^ 2) x := le_min hn2 hx
  have hmin : min ((n : ℝ) ^ 2)
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6)
        ≤ k * min ((n : ℝ) ^ 2) x := by
    have he : 48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6
        = k * x := by rw [hkdef, hxdef]; ring
    rw [he]
    rcases le_total ((n : ℝ) ^ 2) x with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith [sq_nonneg (n : ℝ)])
    · rw [min_eq_right h]
      exact min_le_right _ _
  calc (weightedSTQueryBudget n (hardFamilyEdges hn τ) τ : ℝ)
      ≤ (n : ℝ) + min ((n : ℝ) ^ 2)
        (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) :=
        dense_budget_le hn hτ
    _ ≤ min ((n : ℝ) ^ 2) x + k * min ((n : ℝ) ^ 2) x := add_le_add hnM hmin
    _ = (1 + k) * min ((n : ℝ) ^ 2) x := by ring

/-- info: 'MinimumSTCutHeadlineVerification.dense_budget_le_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumSTCutHeadlineVerification.dense_budget_le_ratio

end Endpoint

end Dense

end MinimumSTCutHeadlineVerification
