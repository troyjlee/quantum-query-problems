import QuantumQueryProblems.MinimumCut.Lower.Main
import QuantumQueryProblems.MinimumCut.Upper.Closed
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LowerBound

/-! # Minimum cut: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the repository. If this file compiles, the repository proves
exactly these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, that the hypotheses of the lower bounds can be met, the lower
bound for algorithms that are correct on every hard graph, the upper bounds with one algorithm for
all graphs at once, the comparison of the sparsifier definition with the paper's, the size of the
matrix budget for moderate `n`, and learning the packing of every table.
The `example`s are the page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/minimum-cut/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace MinimumCutHeadlineVerification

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

/-- info: 'MinimumCutHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumCutHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'MinimumCutHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumCutHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'MinimumCutHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumCutHeadlineVerification.oracleMap_none

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'MinimumCutHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimumCutHeadlineVerification.prob_unfold

/-- Computing a function with error `ε`: the right value with probability at least `1 − ε`, on
every input. -/
theorem computesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    ComputesWithErrorOn A q read f ε ↔ ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x) :=
  Iff.rfl

/-- info: 'MinimumCutHeadlineVerification.computesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.computesWithErrorOn_unfold

/-- The success probability of an algorithm for a relation: the mass of the final state on
outputs that are valid for the input. -/
theorem successProbOn_unfold {X : Type} (A : QAlg ι σ O W) (t : ℕ) (read : X → ι → σ)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    successProbOn A t read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (A.state (read x) t h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'MinimumCutHeadlineVerification.successProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.successProbOn_unfold

/-- Solving a relation with error `ε`: a valid output with probability at least `1 − ε`, on every
input. -/
theorem solvesWithErrorOn_unfold {X : Type} [Fintype X] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (ε : ℝ) :
    SolvesWithErrorOn A q read Good ε ↔ ∀ x : X, 1 - ε ≤ successProbOn A q read Good x :=
  Iff.rfl

/-- info: 'MinimumCutHeadlineVerification.solvesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.solvesWithErrorOn_unfold

/-- The bounded-error query complexity on a promise: the least budget at which some algorithm on
some finite workspace computes `f` with error at most `1/3`. -/
theorem boundedErrorQQueryOn_unfold {X : Type} [Fintype X] [DecidableEq O] (read : X → ι → σ)
    (f : X → O) :
    boundedErrorQQueryOn read f
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
          ComputesWithErrorOn A q read f (1 / 3)} :=
  rfl

/-- info: 'MinimumCutHeadlineVerification.boundedErrorQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.boundedErrorQQueryOn_unfold

/-- An algorithm that outputs a valid answer `f x` with probability at least `1 − ε` solves the
relation with error `ε`. -/
theorem solvesWithErrorOn_of_computes {X : Type} [DecidableEq O] {A : QAlg ι σ O W} {q : ℕ}
    {read : X → ι → σ} {f : X → O} {Good : X → O → Prop} [∀ x, DecidablePred (Good x)] {ε : ℝ}
    (hA : ComputesWithErrorOn A q read f ε) (hf : ∀ x, Good x (f x)) :
    SolvesWithErrorOn A q read Good ε := by
  intro x
  refine (hA x).trans ?_
  rw [successProbOn, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1 ▸ hf x) h2
  · exact Complex.normSq_nonneg _
  · exact le_rfl

/-- info: 'MinimumCutHeadlineVerification.solvesWithErrorOn_of_computes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.solvesWithErrorOn_of_computes

end Model

/-! ## Theorem 29 and Corollary 31 of [AL]: the lower bounds -/

section Lower

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumCut.Lower

variable {C : Type} [Fintype C] [DecidableEq C]
variable {W : Type} [Fintype W] [DecidableEq W]
variable {n τ : ℕ}

theorem check_theorem_29_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_value hτ hτn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_theorem_29_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_29_value

theorem check_theorem_29_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_shore hτ hτn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_theorem_29_shore' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_29_shore

theorem check_theorem_29_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_edges hτ hτn hα hαn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_theorem_29_edges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_29_edges

theorem check_theorem_29_family (hτ : 1 ≤ τ) (hτn : τ < n) :
    7 * n ≤ 7 * blockSize n ∧ 7 * blockSize n < 7 * n + 28 ∧
      (∀ M, 6 * n ^ 2 ≤ (hardGraph (blockSize n) τ M).edges.card) ∧
      ∀ M u v, hardW (blockSize n) τ M u v = 0 ∨ hardW (blockSize n) τ M u v = 1 ∨
        hardW (blockSize n) τ M u v = τ :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_family hτ hτn

/-- info: 'MinimumCutHeadlineVerification.check_theorem_29_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_29_family

theorem check_corollary_31_array_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      ComputesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.corollary_31_array_value hτ hτn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_corollary_31_array_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_corollary_31_array_value

theorem check_matrix_value_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.matrix_value_lower hτ hτn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_matrix_value_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_matrix_value_lower

theorem check_corollary_31_matrix_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.corollary_31_matrix_value hτ hτn code A q hA

/-- info: 'MinimumCutHeadlineVerification.check_corollary_31_matrix_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_corollary_31_matrix_value

omit [Fintype C] in
/-- **The hypothesis `hA` of `theorem_29_value` can be met**: for every `n`, `τ` and code, some
algorithm computes the minimum cut value of the hard graphs with error at most `1/3` (reading the
whole ordered array, which determines `M`). -/
theorem theorem_29_value_hypothesis_met [Fintype C] (code : ℚ → C) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ),
      ComputesWithErrorOn A q
        (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) := by
  obtain ⟨q, W, hW, hW', A, hA⟩ := queryCounts_nonempty
    (read := fun M : CountPromise (blockSize n) τ =>
      orderedRead code (hardGraph (blockSize n) τ M.1))
    (f := fun M => minCut (hardGraph (blockSize n) τ M.1))
    (fun M M' h => by rw [Subtype.ext (eq_of_orderedRead h)]) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hW', A, q, hA⟩

/-- info: 'MinimumCutHeadlineVerification.theorem_29_value_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_value_hypothesis_met

omit [Fintype C] in
/-- **The hypothesis `hA` of `theorem_29_shore` can be met**: for `1 ≤ n` and every code, some
algorithm outputs a minimum-cut shore of the hard graphs with error at most `1/3`. -/
theorem theorem_29_shore_hypothesis_met [Fintype C] (hn : 1 ≤ n) (code : ℚ → C) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
        (Finset (Fin (7 * blockSize n))) W) (q : ℕ),
      SolvesWithErrorOn A q
        (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3) := by
  have hV : 2 ≤ Fintype.card (Fin (7 * blockSize n)) := by
    obtain ⟨h1, -, -⟩ := blockSize_spec n
    rw [Fintype.card_fin]; omega
  have hS := fun M : CountPromise (blockSize n) τ =>
    exists_isMinShore (hardGraph (blockSize n) τ M.1) hV
  obtain ⟨q, W, hW, hW', A, hA⟩ := queryCounts_nonempty
    (read := fun M : CountPromise (blockSize n) τ =>
      orderedRead code (hardGraph (blockSize n) τ M.1))
    (f := fun M => (hS M).choose)
    (fun M M' h => by rw [Subtype.ext (eq_of_orderedRead h)]) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hW', A, q, solvesWithErrorOn_of_computes hA fun M => (hS M).choose_spec⟩

/-- info: 'MinimumCutHeadlineVerification.theorem_29_shore_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_shore_hypothesis_met

omit [Fintype C] in
/-- **The hypothesis `hA` of `theorem_29_edges` can be met**: for `1 ≤ n`, `1 ≤ α` and every
code, some algorithm outputs the edges of an `α`-approximate minimum cut of the hard graphs with
error at most `1/3`. -/
theorem theorem_29_edges_hypothesis_met [Fintype C] (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α)
    (code : ℚ → C) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
        (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ),
      SolvesWithErrorOn A q
        (fun M : ApproxPromise (blockSize n) τ α =>
          orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3) := by
  have hV : 2 ≤ Fintype.card (Fin (7 * blockSize n)) := by
    obtain ⟨h1, -, -⟩ := blockSize_spec n
    rw [Fintype.card_fin]; omega
  have hS := fun M : ApproxPromise (blockSize n) τ α =>
    exists_isMinShore (hardGraph (blockSize n) τ M.1) hV
  obtain ⟨q, W, hW, hW', A, hA⟩ := queryCounts_nonempty
    (read := fun M : ApproxPromise (blockSize n) τ α =>
      orderedRead code (hardGraph (blockSize n) τ M.1))
    (f := fun M => cutEdges (hardGraph (blockSize n) τ M.1) (hS M).choose)
    (fun M M' h => by rw [Subtype.ext (eq_of_orderedRead h)]) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hW', A, q, solvesWithErrorOn_of_computes hA fun M =>
    ⟨_, IsMinShore.isApproxMinShore _ (hS M).choose_spec hα, rfl⟩⟩

/-- info: 'MinimumCutHeadlineVerification.theorem_29_edges_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_edges_hypothesis_met

/-- **Theorem 29, part 1, for the whole family**: an algorithm that computes the minimum cut value
of every hard graph `G_M`, with no promise on `M`, needs the same number of queries. -/
theorem theorem_29_value_all_M (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : Fin (blockSize n) × Fin (blockSize n) → Bool =>
        orderedRead code (hardGraph (blockSize n) τ M))
      (fun M => minCut (hardGraph (blockSize n) τ M)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_value hτ hτn code A q fun M => hA M.1

/-- info: 'MinimumCutHeadlineVerification.theorem_29_value_all_M' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_value_all_M

/-- **Theorem 29, part 2, for the whole family.** -/
theorem theorem_29_shore_all_M (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : Fin (blockSize n) × Fin (blockSize n) → Bool =>
        orderedRead code (hardGraph (blockSize n) τ M))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_shore hτ hτn code A q fun M => hA M.1

/-- info: 'MinimumCutHeadlineVerification.theorem_29_shore_all_M' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_shore_all_M

/-- **Theorem 29, part 3, for the whole family.** -/
theorem theorem_29_edges_all_M (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : Fin (blockSize n) × Fin (blockSize n) → Bool =>
        orderedRead code (hardGraph (blockSize n) τ M))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q :=
  QuantumQueryProblems.MinimumCut.Lower.theorem_29_edges hτ hτn hα hαn code A q fun M => hA M.1

/-- info: 'MinimumCutHeadlineVerification.theorem_29_edges_all_M' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_29_edges_all_M

end Lower

/-! ## Theorem 17 of [AL] -/

section Template

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ}
variable {ι σ X C : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype X]
  [DecidableEq C]

theorem check_theorem_17 (read : X → ι → σ) (G : X → WGraph (Fin n)) (dec : C → ℚ) (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v')
    {K q₁ q₂ q₃ : ℕ}
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A q₁ read (fun x => starMin (G x)) (1 / 16))
    (h₂ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A q₂ read (fun x H => IsSparsifierRecs (G x) dec (1 / 100) K H) (1 / 16))
    (h₃ : ∀ P : Finpartition (univ : Finset (Fin n)), ∃ (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (A : QAlg ι σ (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A q₃ read (fun x => learnContraction (G x) P ⌊100 * τ * n⌋₊) (1 / 16)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (q₁ + q₂ + q₃) read (fun x o => IsMinCutAnswer (G x) o) (3 / 16) :=
  QuantumQueryProblems.MinimumCut.Upper.theorem_17 read G dec hn hτ hratio h₁ h₂ h₃

/-- info: 'MinimumCutHeadlineVerification.check_theorem_17' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_17

end Template

/-! ## Theorem 19 of [AL]: the upper bound -/

section Upper

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ}
variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

theorem check_theorem_19_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetMatrix n τ) (n.choose 2)) (fun x => matrixRead code (G x))
        (fun x o => IsMinCutAnswer (G x) o) (1 / 4) :=
  QuantumQueryProblems.MinimumCut.Upper.theorem_19_matrix G code dec hdec hn hτ hratio

/-- info: 'MinimumCutHeadlineVerification.check_theorem_19_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_19_matrix

theorem check_theorem_19_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetArray n m τ) (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x)) (fun x o => IsMinCutAnswer (G x) o) (1 / 4) :=
  QuantumQueryProblems.MinimumCut.Upper.theorem_19_array G nb code dec hdec m hnb hm hn hτ hratio

/-- info: 'MinimumCutHeadlineVerification.check_theorem_19_array' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_theorem_19_array

omit [Fintype C] [DecidableEq C] in
/-- A graph is determined by the codes of its weights when `dec` decodes them. -/
theorem wgraph_eq_of_codes (code : ℚ → C) (dec : C → ℚ) {G H : WGraph (Fin n)}
    (hG : ∀ u v, dec (code (G.w u v)) = G.w u v) (hH : ∀ u v, dec (code (H.w u v)) = H.w u v)
    (h : ∀ u v, code (G.w u v) = code (H.w u v)) : G = H := by
  obtain ⟨w, _, _, _⟩ := G
  obtain ⟨w', _, _, _⟩ := H
  have e : w = w' := by
    funext u v
    calc w u v = dec (code (w u v)) := (hG u v).symm
      _ = dec (code (w' u v)) := by rw [h u v]
      _ = w' u v := hH u v
  subst e
  rfl

/-- info: 'MinimumCutHeadlineVerification.wgraph_eq_of_codes' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.wgraph_eq_of_codes

/-- **Theorem 19, adjacency matrix, one algorithm for all graphs**: for a code and a decoder, one
algorithm handles every graph on `n` vertices whose weights the decoder recovers and whose positive
weights have ratio at most `τ`. (These graphs form a finite family, since the alphabet is finite.) -/
theorem theorem_19_matrix_all_graphs (code : ℚ → C) (dec : C → ℚ) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      ∀ G : WGraph (Fin n), (∀ u v, dec (code (G.w u v)) = G.w u v) →
        (∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') →
        SolvesWithErrorOn A (min (mcBudgetMatrix n τ) (n.choose 2))
          (fun _ : Unit => matrixRead code G) (fun _ o => IsMinCutAnswer G o) (1 / 4) := by
  classical
  let P : WGraph (Fin n) → Prop := fun G => (∀ u v, dec (code (G.w u v)) = G.w u v) ∧
    ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v'
  have : Finite {G // P G} :=
    Finite.of_injective (fun G : {G // P G} => fun u v => code (G.1.w u v))
      fun G H h => Subtype.ext (wgraph_eq_of_codes code dec G.2.1 H.2.1
        fun u v => congrFun (congrFun h u) v)
  let : Fintype {G // P G} := Fintype.ofFinite _
  obtain ⟨W, hW, hW', A, hA⟩ := QuantumQueryProblems.MinimumCut.Upper.theorem_19_matrix
    (fun G : {G // P G} => G.1) code dec (fun G u v => G.2.1 u v) hn hτ (fun G => G.2.2)
  exact ⟨W, hW, hW', A, fun G h1 h2 _ => hA ⟨G, h1, h2⟩⟩

/-- info: 'MinimumCutHeadlineVerification.theorem_19_matrix_all_graphs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_19_matrix_all_graphs

/-- **Theorem 19, adjacency array, one algorithm for all graphs**: for a code, a decoder and a
number of edges `m`, one algorithm handles every graph on `n` vertices with `m` edges, every valid
neighbour table, whose weights the decoder recovers and whose positive weights have ratio at most
`τ`. -/
theorem theorem_19_array_all_graphs (code : ℚ → C) (dec : C → ℚ) (m : ℕ) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card = m →
        (∀ u v, dec (code (G.w u v)) = G.w u v) →
        (∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') →
        SolvesWithErrorOn A (min (mcBudgetArray n m τ) (n + 2 * m))
          (fun _ : Unit => arrayRead code G nb) (fun _ o => IsMinCutAnswer G o) (1 / 4) := by
  classical
  let P : WGraph (Fin n) × NbrTable n → Prop := fun p =>
    IsNbrTable p.1 p.2 ∧ p.1.edges.card = m ∧ (∀ u v, dec (code (p.1.w u v)) = p.1.w u v) ∧
      ∀ u v u' v', 0 < p.1.w u v → 0 < p.1.w u' v' → (p.1.w u v : ℝ) ≤ τ * p.1.w u' v'
  have : Finite {p // P p} :=
    Finite.of_injective (fun p : {p // P p} => ((fun u v => code (p.1.1.w u v)), p.1.2))
      fun p p' h => by
        simp only [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext (wgraph_eq_of_codes code dec p.2.2.2.1 p'.2.2.2.1
          fun u v => congrFun (congrFun h.1 u) v) h.2)
  let : Fintype {p // P p} := Fintype.ofFinite _
  obtain ⟨W, hW, hW', A, hA⟩ := QuantumQueryProblems.MinimumCut.Upper.theorem_19_array
    (fun p : {p // P p} => p.1.1) (fun p => p.1.2) code dec (fun p u v => p.2.2.2.1 u v) m
    (fun p => p.2.1) (fun p => p.2.2.1) hn hτ (fun p => p.2.2.2.2)
  exact ⟨W, hW, hW', A, fun G nb h1 h2 h3 h4 _ => hA ⟨(G, nb), h1, h2, h3, h4⟩⟩

/-- info: 'MinimumCutHeadlineVerification.theorem_19_array_all_graphs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.theorem_19_array_all_graphs

end Upper

/-! ## The budgets of Theorem 19 -/

section Closed

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ}

theorem check_mcBudgetMatrix_le_closed (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ) :
    (mcBudgetMatrix n τ : ℝ) ≤ mcClosedMatrix n τ :=
  QuantumQueryProblems.MinimumCut.Upper.mcBudgetMatrix_le_closed hn hτ

/-- info: 'MinimumCutHeadlineVerification.check_mcBudgetMatrix_le_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_mcBudgetMatrix_le_closed

theorem check_mcBudgetArray_le_closed (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n.choose 2) {τ : ℝ}
    (hτ : 1 ≤ τ) : (mcBudgetArray n m τ : ℝ) ≤ mcClosedArray n m τ :=
  QuantumQueryProblems.MinimumCut.Upper.mcBudgetArray_le_closed hn hm hmn hτ

/-- info: 'MinimumCutHeadlineVerification.check_mcBudgetArray_le_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_mcBudgetArray_le_closed

/-- **For `n ≤ 2^39` the matrix budget is no better than reading every pair**: already its first
term, the budget of the minimum star, is at least `n(n − 1)/2`, so in Theorem 19 the minimum is the
read-all cap. -/
theorem mcBudgetMatrix_ge_choose (hn : 2 ≤ n) (hn' : n ≤ 2 ^ 39) (τ : ℝ) :
    n.choose 2 ≤ mcBudgetMatrix n τ := by
  have h1 : n.choose 2 ≤ ⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_choose_two]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn39 : (n : ℝ) ≤ 2 ^ 39 := by exact_mod_cast hn'
    have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hs : Real.sqrt n ≤ 786432 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hsq : (n : ℝ) ≤ 786432 * Real.sqrt n := by nlinarith
    nlinarith
  unfold mcBudgetMatrix
  omega

/-- info: 'MinimumCutHeadlineVerification.mcBudgetMatrix_ge_choose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.mcBudgetMatrix_ge_choose

end Closed

/-! ## Quantum cut sparsification ([CS]) -/

section SparsifierGraphs

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ} {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

theorem check_sparsify_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n ε δ) (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (n.choose 2) n ε δ) H) δ :=
  QuantumQueryProblems.MinimumCut.Upper.sparsify_matrix G code dec hdec hε hε1 hδ hδ1

/-- info: 'MinimumCutHeadlineVerification.check_sparsify_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_sparsify_matrix

theorem check_sparsify_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m ε δ) (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (2 * m) n ε (δ / 2)) H) δ :=
  QuantumQueryProblems.MinimumCut.Upper.sparsify_array G nb code dec hdec m hnb hm hε hε1 hδ hδ1

/-- info: 'MinimumCutHeadlineVerification.check_sparsify_array' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_sparsify_array

/-- **The sparsifier in the adjacency matrix, one algorithm for all graphs** whose weights the
decoder recovers. -/
theorem sparsify_matrix_all_graphs (code : ℚ → C) (dec : C → ℚ) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      ∀ G : WGraph (Fin n), (∀ u v, dec (code (G.w u v)) = G.w u v) →
        SolvesWithErrorOn A (sparsBudget (n.choose 2) n ε δ) (fun _ : Unit => matrixRead code G)
          (fun _ H => IsSparsifierRecs G dec ε (sparsSize (n.choose 2) n ε δ) H) δ := by
  classical
  let P : WGraph (Fin n) → Prop := fun G => ∀ u v, dec (code (G.w u v)) = G.w u v
  have : Finite {G // P G} :=
    Finite.of_injective (fun G : {G // P G} => fun u v => code (G.1.w u v))
      fun G H h => Subtype.ext (wgraph_eq_of_codes code dec G.2 H.2
        fun u v => congrFun (congrFun h u) v)
  let : Fintype {G // P G} := Fintype.ofFinite _
  obtain ⟨W, hW, hW', A, hA⟩ := QuantumQueryProblems.MinimumCut.Upper.sparsify_matrix
    (fun G : {G // P G} => G.1) code dec (fun G u v => G.2 u v) hε hε1 hδ hδ1
  exact ⟨W, hW, hW', A, fun G h _ => hA ⟨G, h⟩⟩

/-- info: 'MinimumCutHeadlineVerification.sparsify_matrix_all_graphs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.sparsify_matrix_all_graphs

/-- **The sparsifier in the adjacency array, one algorithm for all graphs** with `m` edges, every
valid neighbour table, whose weights the decoder recovers. -/
theorem sparsify_array_all_graphs (code : ℚ → C) (dec : C → ℚ) (m : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card = m →
        (∀ u v, dec (code (G.w u v)) = G.w u v) →
        SolvesWithErrorOn A (sparsArrayBudget n m ε δ) (fun _ : Unit => arrayRead code G nb)
          (fun _ H => IsSparsifierRecs G dec ε (sparsSize (2 * m) n ε (δ / 2)) H) δ := by
  classical
  let P : WGraph (Fin n) × NbrTable n → Prop := fun p =>
    IsNbrTable p.1 p.2 ∧ p.1.edges.card = m ∧ ∀ u v, dec (code (p.1.w u v)) = p.1.w u v
  have : Finite {p // P p} :=
    Finite.of_injective (fun p : {p // P p} => ((fun u v => code (p.1.1.w u v)), p.1.2))
      fun p p' h => by
        simp only [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext (wgraph_eq_of_codes code dec p.2.2.2 p'.2.2.2
          fun u v => congrFun (congrFun h.1 u) v) h.2)
  let : Fintype {p // P p} := Fintype.ofFinite _
  obtain ⟨W, hW, hW', A, hA⟩ := QuantumQueryProblems.MinimumCut.Upper.sparsify_array
    (fun p : {p // P p} => p.1.1) (fun p => p.1.2) code dec (fun p u v => p.2.2.2 u v) m
    (fun p => p.2.1) (fun p => p.2.2.1) hε hε1 hδ hδ1
  exact ⟨W, hW, hW', A, fun G nb h1 h2 h3 _ => hA ⟨(G, nb), h1, h2, h3⟩⟩

/-- info: 'MinimumCutHeadlineVerification.sparsify_array_all_graphs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.sparsify_array_all_graphs

end SparsifierGraphs

section SparsifierDefinition

open Finset
open QuantumQueryProblems.MinimumCut

variable {V C : Type} [Fintype V] [DecidableEq V]

/-- **The sparsifier definition implies [AL]'s Definition 7**: for `ε ≥ 0`, a set of records that
preserves every cut within `1 + ε` both ways satisfies `(1 − ε) w(Δ(S)) ≤ w_H(Δ(S)) ≤ (1 + ε)
w(Δ(S))` for every `S`. -/
theorem isSparsifierRecs_two_sided {G : WGraph V} {dec : C → ℚ} {ε : ℝ} {M : ℕ}
    {H : Finset (Sym2 V × C × ℕ)} (h : IsSparsifierRecs G dec ε M H) (hε : 0 ≤ ε)
    (S : Finset V) :
    (1 - ε) * (cutWeight G S : ℝ) ≤ (recWeight dec H S : ℝ) ∧
      (recWeight dec H S : ℝ) ≤ (1 + ε) * (cutWeight G S : ℝ) := by
  obtain ⟨hrec, -, -, hcut⟩ := h
  obtain ⟨h1, h2⟩ := hcut S
  have hR : 0 ≤ recWeight dec H S := by
    unfold recWeight
    refine Finset.sum_nonneg fun x hx => ?_
    obtain ⟨hpos, hdec⟩ := hrec x (Finset.mem_filter.1 hx).1
    rw [hdec]
    positivity
  have hR' : (0 : ℝ) ≤ (recWeight dec H S : ℝ) := by exact_mod_cast hR
  have hC : (0 : ℝ) ≤ (cutWeight G S : ℝ) := by exact_mod_cast cutWeight_nonneg G S
  refine ⟨?_, h2⟩
  rcases le_total ε 1 with hε1 | hε1
  · nlinarith [mul_nonneg hε hε]
  · nlinarith

/-- info: 'MinimumCutHeadlineVerification.isSparsifierRecs_two_sided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.isSparsifierRecs_two_sided

end SparsifierDefinition

/-! ## The sparsifier on a table ([CS]) -/

section SparsifierSlots

open QuantumQueryComplexity Finset
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ]

theorem check_sparsifySlots [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Type} [Fintype X]
    (read : X → ι → σ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (Fintype.card ι) (Fintype.card V) ε δ) read
        (fun x H => IsSlotSparsifier en wt ε
          (sparsSize (Fintype.card ι) (Fintype.card V) ε δ) (read x) H) δ :=
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.sparsifySlots en wt hε hε1 hδ hδ1 read

/-- info: 'MinimumCutHeadlineVerification.check_sparsifySlots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_sparsifySlots

end SparsifierSlots

/-! ## Learning `k` maximum spanning forests ([CS]) -/

section LearnPacking

open QuantumQueryComplexity Finset
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]
variable (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)

theorem check_learnPacking {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (read x) univ)) ((1 / 2) ^ t) :=
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.learnPacking en wt k read ht

/-- info: 'MinimumCutHeadlineVerification.check_learnPacking' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_learnPacking

/-- **Learning the packing of every table**: `learnPacking` with the promise of all tables,
`X = ι → σ` read as itself. -/
theorem learnPacking_all_tables {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t)
        (fun a : ι → σ => a) (fun a => recs a (canon en wt k a univ)) ((1 / 2) ^ t) :=
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.learnPacking en wt k (fun a : ι → σ => a) ht

/-- info: 'MinimumCutHeadlineVerification.learnPacking_all_tables' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.learnPacking_all_tables

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype σ] [DecidableEq σ] in
theorem check_packBudget_le (N n k t : ℕ) :
    (packBudget N n k t : ℝ) ≤ 16 * t * packLevels N * packAmp (packLevels N) *
      (8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1)))) :=
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.packBudget_le N n k t

/-- info: 'MinimumCutHeadlineVerification.check_packBudget_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_packBudget_le

end LearnPacking

section LearnPackingLower

open QuantumQueryComplexity Finset
open scoped Matrix Matrix.Norms.L2Operator
open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]

theorem check_learnPacking_lower (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset (ι × σ)) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun a : ι → σ => a) (fun a => recs a (canon en wt k a univ))
      (1 / 3)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q :=
  QuantumQueryProblems.MinimumCut.Upper.Sparsifier.learnPacking_lower en wt k hN hblank hedge A q
    hA

/-- info: 'MinimumCutHeadlineVerification.check_learnPacking_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms MinimumCutHeadlineVerification.check_learnPacking_lower

end LearnPackingLower

/-! ## The page's examples -/

section Examples

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut

example :
    let G : WGraph (Fin 3) :=
      ⟨![![0, 3, 0], ![3, 0, 1], ![0, 1, 0]], by decide, by decide, by decide⟩
    cutWeight G {0} = 3 ∧ minCut G = 1 ∧ IsMinShore G {2} ∧ IsMinShore G {0, 1} ∧
      cutEdges G {2} = {s(1, 2)} := by
  decide +kernel

example :
    let G : WGraph (Fin 3) :=
      ⟨![![0, 3, 0], ![3, 0, 1], ![0, 1, 0]], by decide, by decide, by decide⟩
    let nb : NbrTable 3 := ![![some 1, none, none], ![some 2, some 0, none], ![some 1, none, none]]
    IsNbrTable G nb ∧ matrixRead id G ⟨s(0, 1), by decide⟩ = 3 ∧
      arrayRead id G nb (.inl 1) = .inl 2 ∧ arrayRead id G nb (.inr (1, 0)) = .inr (some (2, 1)) ∧
      arrayRead id G nb (.inr (1, 2)) = .inr none := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

end Examples

end MinimumCutHeadlineVerification
