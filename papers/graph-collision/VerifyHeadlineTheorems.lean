import QuantumQueryProblems.GraphCollision.Upper.Main
import QuantumQueryProblems.GraphCollision.Lower.Padded

/-! # Graph collision: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the simulations between the two oracles, that the value of
`graphCollision` does not depend on the decision procedure for adjacency, that the hypotheses of
the lower bounds can be met, the two-sided bound for the hard graph, and the numbers the page
gives for the constants. The `example`s are the page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/graph-collision/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace GraphCollisionHeadlineVerification

/-! ## The library's model: unfolded definitions -/

section Model

open QuantumQueryComplexity
open scoped Matrix

variable {ι σ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype W] [DecidableEq W]

omit [DecidableEq σ] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] [Fintype σ] in
/-- An initial vector is a state: its squared amplitudes sum to `1`. -/
theorem isQState_unfold {H : Type} [Fintype H] [DecidableEq H] (ψ : H → ℂ) :
    IsQState ψ ↔ ∑ h, Complex.normSq (ψ h) = 1 :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.isQState_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.isQState_unfold

/-- The state after no query: the first unitary applied to the initial vector. -/
theorem state_zero_unfold (A : QAlg ι σ O W) (a : ι → σ) :
    A.state a 0 = A.step 0 *ᵥ A.init :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.state_zero_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.state_zero_unfold

/-- The state after `t + 1` queries: a query, then the next input-independent unitary. -/
theorem state_succ_unfold (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCollisionHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCollisionHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCollisionHeadlineVerification.oracleMap_none

/-- A value query permutes the amplitudes of the basis states by `oracleMap`. -/
theorem oracleMat_mulVec (a : ι → σ) (ψ : QBasis ι σ W → ℂ) (p : QBasis ι σ W) :
    (oracleMat a *ᵥ ψ) p = ψ (oracleMap a p) :=
  oracleMat_mulVec_apply a ψ p

/-- info: 'GraphCollisionHeadlineVerification.oracleMat_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCollisionHeadlineVerification.oracleMat_mulVec

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCollisionHeadlineVerification.prob_unfold

/-- Computing a function with error `ε`: the right value with probability at least `1 − ε`, on
every input. -/
theorem computesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    ComputesWithErrorOn A q read f ε ↔ ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x) :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.computesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.computesWithErrorOn_unfold

/-- The bounded-error query complexity of a total function: the least budget at which some
algorithm on some finite workspace computes it with error at most `1/3`. -/
theorem boundedErrorQQuery_unfold [DecidableEq O] (f : (ι → σ) → O) :
    boundedErrorQQuery f
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
          ComputesWithErrorOn A q (id : (ι → σ) → ι → σ) f (1 / 3)} :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.boundedErrorQQuery_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.boundedErrorQQuery_unfold

end Model

/-! ## The XOR oracle: unfolded definitions and the simulations -/

section Xor

open QuantumQueryComplexity
open scoped Matrix

variable {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- The XOR oracle on a query index with a nonblank answer `b`: the answer becomes `b ⊕ a i`. -/
theorem xorOracleMap_some_some (a : ι → Bool) (i : ι) (b : Bool) (w : W) :
    xorOracleMap a (some i, some b, w) = (some i, some (xor b (a i)), w) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorOracleMap_some_some' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorOracleMap_some_some

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- The XOR oracle leaves a blank answer blank. -/
theorem xorOracleMap_some_none (a : ι → Bool) (i : ι) (w : W) :
    xorOracleMap a (some i, (none : Option Bool), w) = (some i, none, w) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorOracleMap_some_none' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorOracleMap_some_none

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- The XOR oracle does nothing when no query is made. -/
theorem xorOracleMap_none (a : ι → Bool) (t : Option Bool) (w : W) :
    xorOracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorOracleMap_none' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorOracleMap_none

/-- The state after no XOR query. -/
theorem xorState_zero_unfold [DecidableEq O] (A : QAlg ι Bool O W) (a : ι → Bool) :
    xorState A a 0 = A.step 0 *ᵥ A.init :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorState_zero_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorState_zero_unfold

/-- The state after `t + 1` XOR queries. -/
theorem xorState_succ_unfold [DecidableEq O] (A : QAlg ι Bool O W) (a : ι → Bool) (t : ℕ) :
    xorState A a (t + 1) = A.step (t + 1) *ᵥ (xorOracleMat a *ᵥ xorState A a t) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorState_succ_unfold

/-- An XOR query permutes the amplitudes of the basis states by `xorOracleMap`. -/
theorem xorOracleMat_mulVec (a : ι → Bool) (ψ : QBasis ι Bool W → ℂ) (p : QBasis ι Bool W) :
    (xorOracleMat a *ᵥ ψ) p = ψ (xorOracleMap a p) :=
  xorOracleMat_mulVec_apply a ψ p

/-- info: 'GraphCollisionHeadlineVerification.xorOracleMat_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorOracleMat_mulVec

/-- Computing a function with error `ε` with XOR queries. -/
theorem xorComputesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι Bool O W) (q : ℕ)
    (read : X → ι → Bool) (f : X → O) (ε : ℝ) :
    XorComputesWithErrorOn A q read f ε
      ↔ ∀ x : X, 1 - ε ≤ qProb A.readout (xorState A (read x) q) (f x) :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.xorComputesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorComputesWithErrorOn_unfold

/-- The XOR-oracle query complexity: the least number of XOR queries at which some algorithm on
some finite workspace computes `f` with error at most `ε`. -/
theorem xorQQueryOn_unfold {X : Type} [DecidableEq O] (read : X → ι → Bool) (f : X → O)
    (ε : ℝ) :
    xorQQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι Bool O W),
          XorComputesWithErrorOn A q read f ε} :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.xorQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xorQQueryOn_unfold

/-- `q` value queries are simulated by `2q` XOR queries, with the same error. -/
theorem value_to_xor_simulation {X : Type} [Fintype X] [DecidableEq O] {read : X → ι → Bool} {f : X → O}
    {ε : ℝ} {q : ℕ} (hq : q ∈ QueryCounts read f ε) :
    2 * q ∈ XorQueryCounts read f ε :=
  two_mul_mem_xorQueryCounts_of_std hq

/-- info: 'GraphCollisionHeadlineVerification.value_to_xor_simulation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.value_to_xor_simulation

/-- `q` XOR queries are simulated by `2q` value queries, with the same error. -/
theorem xor_to_value_simulation {X : Type} [Fintype X] [DecidableEq O] {read : X → ι → Bool} {f : X → O}
    {ε : ℝ} {q : ℕ} (hq : q ∈ XorQueryCounts read f ε) :
    2 * q ∈ QueryCounts read f ε :=
  two_mul_mem_queryCounts_of_xor hq

/-- info: 'GraphCollisionHeadlineVerification.xor_to_value_simulation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.xor_to_value_simulation

end Xor

/-! ## The problem -/

section Problem

open Finset
open QuantumQueryProblems.GraphCollision

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A collision is an edge with both endpoints marked. -/
theorem hasCollision_unfold (x : V → Bool) :
    HasCollision G x ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.hasCollision_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hasCollision_unfold

omit [DecidableEq V] in
/-- `graphCollision G x` decides whether there is a collision. -/
theorem graphCollision_unfold (x : V → Bool) :
    graphCollision G x = decide (HasCollision G x) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.graphCollision_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.graphCollision_unfold

theorem check_graphCollision_eq_true_iff (x : V → Bool) :
    graphCollision G x = true ↔ HasCollision G x :=
  QuantumQueryProblems.GraphCollision.graphCollision_eq_true_iff x

/-- info: 'GraphCollisionHeadlineVerification.check_graphCollision_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_graphCollision_eq_true_iff

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The value of `graphCollision G` does not depend on the procedure that decides adjacency. -/
theorem graphCollision_instance_irrelevant (H : SimpleGraph V) (d₁ d₂ : DecidableRel H.Adj)
    (x : V → Bool) :
    @graphCollision V _ H d₁ x = @graphCollision V _ H d₂ x := by
  congr

/-- info: 'GraphCollisionHeadlineVerification.graphCollision_instance_irrelevant' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.graphCollision_instance_irrelevant

end Problem

/-! ## Theorem 1.1: the upper bound -/

section Upper

open QuantumQueryComplexity Finset
open QuantumQueryProblems.GraphCollision QuantumQueryProblems.GraphCollision.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The budget of Theorem 1.1, as defined. -/
theorem upperBudget_unfold (n : ℕ) (ε : ℝ) :
    upperBudget n ε = ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε))⌉₊ :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.upperBudget_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.upperBudget_unfold

/-- The budget of the high-probability form, as defined. -/
theorem highProbBudget_unfold (n a : ℕ) :
    highProbBudget n a =
      ⌈10 ^ 39 * (a + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21⌉₊ :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.highProbBudget_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.highProbBudget_unfold

theorem check_theorem_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (upperBudget (Fintype.card V) ε) id (graphCollision G) ε :=
  QuantumQueryProblems.GraphCollision.Upper.theorem_1_1 G hε0

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_1

theorem check_theorem_1_1_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      3 * 10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
        (1 + Real.log (Fintype.card V + 1)) ^ 20 :=
  QuantumQueryProblems.GraphCollision.Upper.theorem_1_1_real G

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_1_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_1_real

theorem check_theorem_1_1_high_probability (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (highProbBudget (Fintype.card V) a) id (graphCollision G)
        ((Fintype.card V : ℝ) ^ (-(a : ℝ))) :=
  QuantumQueryProblems.GraphCollision.Upper.theorem_1_1_high_probability G a

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_1_high_probability' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_1_high_probability

theorem check_theorem_1_1_xor (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      XorComputesWithErrorOn A (2 * upperBudget (Fintype.card V) ε) id (graphCollision G) ε :=
  QuantumQueryProblems.GraphCollision.Upper.theorem_1_1_xor G hε0

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_1_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_1_xor

/-- **The size of the constant**: for every `n ≤ 10^110` and every error `0 < ε ≤ 1`, the budget
of Theorem 1.1 is at least `n`, the number of queries that reads every input bit. -/
theorem card_le_upperBudget {n : ℕ} (hn : n ≤ 10 ^ 110) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    n ≤ upperBudget n ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hnR : (n : ℝ) ≤ 10 ^ 110 := by exact_mod_cast hn
  have hL : 1 ≤ (1 + Real.log ((n : ℝ) + 1)) ^ 20 :=
    one_le_pow₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by linarith)])
  have hE : 1 ≤ 1 + Real.log (1 / ε) := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have h6 : (n : ℝ) ^ ((6 : ℝ) / 17) ≤ 10 ^ 39 := by
    calc (n : ℝ) ^ ((6 : ℝ) / 17) ≤ ((10 : ℝ) ^ 110) ^ ((6 : ℝ) / 17) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = (10 : ℝ) ^ ((660 : ℝ) / 17) := by
          rw [← Real.rpow_natCast (10 : ℝ) 110, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (10 : ℝ) ^ (39 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 10 ^ 39 := by norm_num
  have hsplit : (n : ℝ) = (n : ℝ) ^ ((6 : ℝ) / 17) * (n : ℝ) ^ ((11 : ℝ) / 17) := by
    rw [← Real.rpow_add hn0]
    norm_num
  have h11 : 0 ≤ (n : ℝ) ^ ((11 : ℝ) / 17) := Real.rpow_nonneg hn0.le _
  have hX : 0 ≤ 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) := by positivity
  have key : (n : ℝ) ≤ 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε)) := by
    calc (n : ℝ) = (n : ℝ) ^ ((6 : ℝ) / 17) * (n : ℝ) ^ ((11 : ℝ) / 17) := hsplit
      _ ≤ 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) := mul_le_mul_of_nonneg_right h6 h11
      _ ≤ 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 :=
          le_mul_of_one_le_right hX hL
      _ ≤ 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
            (1 + Real.log (1 / ε)) :=
          le_mul_of_one_le_right (mul_nonneg hX (by positivity)) hE
  have hc := Nat.le_ceil (10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε)))
  unfold upperBudget
  exact_mod_cast key.trans hc

/-- info: 'GraphCollisionHeadlineVerification.card_le_upperBudget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.card_le_upperBudget

end Upper

/-! ## Theorem 6.1: the incidence graphs -/

section Incidence

open Finset QuantumQueryProblems.GraphCollision
open QuantumQueryProblems.GraphCollision.Lower

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- The point `(a, b)` is on the line `(s, t)` when `b = s a + t`. -/
theorem incident_unfold (P L : F × F) : Incident F P L ↔ P.2 = L.1 * P.1 + L.2 :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.incident_unfold' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incident_unfold

omit [Fintype F] [DecidableEq F] in
/-- A point and a line are adjacent when they are incident. -/
theorem incGraph_adj_inl_inr (P L : F × F) :
    (incGraph F).Adj (Sum.inl P) (Sum.inr L) ↔ Incident F P L :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.incGraph_adj_inl_inr' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incGraph_adj_inl_inr

omit [Fintype F] [DecidableEq F] in
/-- A line and a point are adjacent when they are incident. -/
theorem incGraph_adj_inr_inl (P L : F × F) :
    (incGraph F).Adj (Sum.inr L) (Sum.inl P) ↔ Incident F P L :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.incGraph_adj_inr_inl' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incGraph_adj_inr_inl

omit [Fintype F] [DecidableEq F] in
/-- Two points are never adjacent. -/
theorem incGraph_adj_inl_inl (P P' : F × F) : (incGraph F).Adj (Sum.inl P) (Sum.inl P') ↔ False :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.incGraph_adj_inl_inl' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incGraph_adj_inl_inl

omit [Fintype F] [DecidableEq F] in
/-- Two lines are never adjacent. -/
theorem incGraph_adj_inr_inr (L L' : F × F) : (incGraph F).Adj (Sum.inr L) (Sum.inr L') ↔ False :=
  Iff.rfl

/-- info: 'GraphCollisionHeadlineVerification.incGraph_adj_inr_inr' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incGraph_adj_inr_inr

theorem check_card_incVertex : Fintype.card (IncVertex F) = 2 * Fintype.card F ^ 2 :=
  QuantumQueryProblems.GraphCollision.Lower.card_incVertex F

/-- info: 'GraphCollisionHeadlineVerification.check_card_incVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_card_incVertex

theorem check_degree_incGraph (v : IncVertex F) : (incGraph F).degree v = Fintype.card F :=
  QuantumQueryProblems.GraphCollision.Lower.degree_incGraph F v

/-- info: 'GraphCollisionHeadlineVerification.check_degree_incGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_degree_incGraph

theorem check_card_edgeFinset_incGraph : (incGraph F).edgeFinset.card = Fintype.card F ^ 3 :=
  QuantumQueryProblems.GraphCollision.Lower.card_edgeFinset_incGraph F

/-- info: 'GraphCollisionHeadlineVerification.check_card_edgeFinset_incGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_card_edgeFinset_incGraph

end Incidence

section Lower61

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator
open QuantumQueryProblems.GraphCollision.Lower

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem check_theorem_6_1 (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_6_1 hq A t hA

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_6_1

theorem check_theorem_6_1_boundedErrorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤
      boundedErrorQQuery (graphCollision (incGraph F)) :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_6_1_boundedErrorQQuery hq

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_6_1_boundedErrorQQuery' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_6_1_boundedErrorQQuery

theorem check_theorem_6_1_xor (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤ t :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_6_1_xor hq A t hA

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_6_1_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_6_1_xor

/-- **The hypothesis `hA` can be met**: Theorem 1.1 gives an algorithm that computes graph
collision on `G_q` with error at most `1/3`. -/
theorem incGraph_hypothesis_can_be_met :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (IncVertex F) Bool Bool W)
      (t : ℕ), ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3) := by
  obtain ⟨W, hW, hW', A, hA⟩ := Upper.theorem_1_1 (incGraph F) (ε := 1 / 3) (by norm_num)
  exact ⟨W, hW, hW', A, _, hA⟩

/-- info: 'GraphCollisionHeadlineVerification.incGraph_hypothesis_can_be_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incGraph_hypothesis_can_be_met

/-- **The size of the constant**: the bound `q √(ln q)/5000` exceeds `q` exactly when
`ln q > 2.5·10⁷`. -/
theorem incidence_bound_le_card_iff {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * √(Real.log q) / 5000 ≤ q ↔ Real.log q ≤ 25 * 10 ^ 6 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h5 : (5000 : ℝ) = √(25 * 10 ^ 6) := by
    rw [show (25 * 10 ^ 6 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5000)]
  constructor
  · intro h
    have h1 : √(Real.log q) ≤ 5000 := le_of_mul_le_mul_left h hq0
    rwa [h5, Real.sqrt_le_sqrt_iff (by norm_num)] at h1
  · intro h
    have h1 : √(Real.log q) ≤ 5000 := by
      rw [h5]
      exact Real.sqrt_le_sqrt h
    exact mul_le_mul_of_nonneg_left h1 hq0.le

/-- info: 'GraphCollisionHeadlineVerification.incidence_bound_le_card_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.incidence_bound_le_card_iff

end Lower61

/-! ## Theorem 1.2: a hard graph on every large number of vertices -/

section Lower12

open Finset QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open QuantumQueryProblems.GraphCollision.Lower

theorem check_theorem_1_2 {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 30000 ≤ t :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_1_2 hn A t hA

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_2

theorem check_theorem_1_2_boundedErrorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 30000 ≤ boundedErrorQQuery (graphCollision (hardGraph n)) :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_1_2_boundedErrorQQuery hn

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_2_boundedErrorQQuery' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_2_boundedErrorQQuery

theorem check_theorem_1_2_xor {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 60000 ≤ t :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_1_2_xor hn A t hA

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_2_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_2_xor

theorem check_theorem_1_2_exists {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
        ComputesWithErrorOn A t id (graphCollision G) (1 / 3) → √(n * Real.log n) / 30000 ≤ t :=
  QuantumQueryProblems.GraphCollision.Lower.theorem_1_2_exists hn

/-- info: 'GraphCollisionHeadlineVerification.check_theorem_1_2_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_theorem_1_2_exists

/-- **The hypothesis `hA` can be met**: Theorem 1.1 gives an algorithm that computes graph
collision on `hardGraph n` with error at most `1/3`. -/
theorem hardGraph_hypothesis_can_be_met (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
      ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3) := by
  obtain ⟨W, hW, hW', A, hA⟩ := Upper.theorem_1_1 (hardGraph n) (ε := 1 / 3) (by norm_num)
  exact ⟨W, hW, hW', A, _, hA⟩

/-- info: 'GraphCollisionHeadlineVerification.hardGraph_hypothesis_can_be_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hardGraph_hypothesis_can_be_met

/-- **Both bounds for the hard graph**: `√(n ln n)/30000 ≤ Q₂ ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰`
for `n ≥ 2^41`. -/
theorem hardGraph_two_sided {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 30000 ≤ (boundedErrorQQuery (graphCollision (hardGraph n)) : ℝ) ∧
      (boundedErrorQQuery (graphCollision (hardGraph n)) : ℝ) ≤
        3 * 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 := by
  refine ⟨theorem_1_2_boundedErrorQQuery hn, ?_⟩
  have h := Upper.theorem_1_1_real (hardGraph n)
  rw [Fintype.card_fin] at h
  exact h

/-- info: 'GraphCollisionHeadlineVerification.hardGraph_two_sided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hardGraph_two_sided

/-- **Both bounds with the XOR oracle**, for the graph of Theorem 1.2. -/
theorem hardGraph_two_sided_xor {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 60000 ≤ (xorQQueryOn id (graphCollision (hardGraph n)) (1 / 3) : ℝ) ∧
      xorQQueryOn id (graphCollision (hardGraph n)) (1 / 3) ≤ 2 * Upper.upperBudget n (1 / 3) := by
  refine ⟨theorem_1_2_xorQQuery hn, ?_⟩
  have h := Upper.theorem_1_1_xorQQuery (hardGraph n)
  rw [Fintype.card_fin] at h
  exact h

/-- info: 'GraphCollisionHeadlineVerification.hardGraph_two_sided_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hardGraph_two_sided_xor

/-- **The size of the constant**: the bound `√(n ln n)/30000` exceeds `√n` exactly when
`ln n > 9·10⁸`. -/
theorem lower_bound_le_sqrt_iff {n : ℕ} (hn : 1 ≤ n) :
    √(n * Real.log n) / 30000 ≤ √n ↔ Real.log n ≤ 9 * 10 ^ 8 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(n : ℝ) * 30000 = √(9 * 10 ^ 8 * n) := by
    rw [Real.sqrt_mul (by norm_num), show (9 * 10 ^ 8 : ℝ) = 30000 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), mul_comm]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 30000), h1, Real.sqrt_le_sqrt_iff (by positivity)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- info: 'GraphCollisionHeadlineVerification.lower_bound_le_sqrt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.lower_bound_le_sqrt_iff

/-- **The base of the logarithm**: `ln x = ln 2 · log₂ x`, so `√(n ln n) = √(ln 2) · √(n log₂ n)`. -/
theorem log_eq_log_two_mul_logb (x : ℝ) : Real.log x = Real.log 2 * Real.logb 2 x := by
  rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- info: 'GraphCollisionHeadlineVerification.log_eq_log_two_mul_logb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.log_eq_log_two_mul_logb

/-! ### The hard graph -/

/-- The exponent, as defined. -/
theorem gcExp_unfold (n : ℕ) : gcExp n = Nat.log 4 (n / 2) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.gcExp_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.gcExp_unfold

/-- The field, as defined. -/
theorem hardField_unfold (n : ℕ) : hardField n = GaloisField 2 (gcExp n) :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.hardField_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hardField_unfold

/-- The hard graph, as defined. -/
theorem hardGraph_unfold (n : ℕ) :
    hardGraph n =
      if h : Fintype.card (IncVertex (hardField n)) ≤ n then (incGraph (hardField n)).map (finEmb h)
      else ⊥ :=
  rfl

/-- info: 'GraphCollisionHeadlineVerification.hardGraph_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.hardGraph_unfold

theorem check_card_hardField {n : ℕ} (hn : 8 ≤ n) : Fintype.card (hardField n) = 2 ^ gcExp n :=
  QuantumQueryProblems.GraphCollision.Lower.card_hardField hn

/-- info: 'GraphCollisionHeadlineVerification.check_card_hardField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_card_hardField

theorem check_hardGraph_eq_map {n : ℕ} (hn : 8 ≤ n) :
    ∃ e : IncVertex (hardField n) ↪ Fin n, hardGraph n = (incGraph (hardField n)).map e :=
  QuantumQueryProblems.GraphCollision.Lower.hardGraph_eq_map hn

/-- info: 'GraphCollisionHeadlineVerification.check_hardGraph_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_hardGraph_eq_map

theorem check_degree_hardGraph {n : ℕ} (hn : 8 ≤ n) (i : Fin n) :
    (hardGraph n).degree i = 2 ^ gcExp n ∨ (hardGraph n).degree i = 0 :=
  QuantumQueryProblems.GraphCollision.Lower.degree_hardGraph hn i

/-- info: 'GraphCollisionHeadlineVerification.check_degree_hardGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_degree_hardGraph

theorem check_card_filter_degree_hardGraph {n : ℕ} (hn : 8 ≤ n) :
    (univ.filter fun i => (hardGraph n).degree i ≠ 0).card = 2 * 4 ^ gcExp n :=
  QuantumQueryProblems.GraphCollision.Lower.card_filter_degree_hardGraph hn

/-- info: 'GraphCollisionHeadlineVerification.check_card_filter_degree_hardGraph' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_card_filter_degree_hardGraph

theorem check_two_mul_four_pow_gcExp_le {n : ℕ} (hn : 2 ≤ n) : 2 * 4 ^ gcExp n ≤ n :=
  QuantumQueryProblems.GraphCollision.Lower.two_mul_four_pow_gcExp_le hn

/-- info: 'GraphCollisionHeadlineVerification.check_two_mul_four_pow_gcExp_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_two_mul_four_pow_gcExp_le

theorem check_lt_eight_mul_four_pow_gcExp (n : ℕ) : n < 8 * 4 ^ gcExp n :=
  QuantumQueryProblems.GraphCollision.Lower.lt_eight_mul_four_pow_gcExp n

/-- info: 'GraphCollisionHeadlineVerification.check_lt_eight_mul_four_pow_gcExp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_lt_eight_mul_four_pow_gcExp

theorem check_twenty_le_gcExp {n : ℕ} (hn : 2 ^ 41 ≤ n) : 20 ≤ gcExp n :=
  QuantumQueryProblems.GraphCollision.Lower.twenty_le_gcExp hn

/-- info: 'GraphCollisionHeadlineVerification.check_twenty_le_gcExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.check_twenty_le_gcExp

/-- **A field meeting the hypothesis of Theorem 6.1**: at `n = 2^41`, `hardField n` has exactly
`2^20` elements. -/
theorem card_hardField_two_pow_41 : Fintype.card (hardField (2 ^ 41)) = 2 ^ 20 := by
  have h : gcExp (2 ^ 41) = 20 := by
    unfold gcExp
    rw [show (2 : ℕ) ^ 41 / 2 = 4 ^ 20 by norm_num, Nat.log_pow (by norm_num : 1 < 4)]
  rw [card_hardField (by norm_num), h]

/-- info: 'GraphCollisionHeadlineVerification.card_hardField_two_pow_41' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms GraphCollisionHeadlineVerification.card_hardField_two_pow_41

end Lower12

/-! ## The page's examples -/

section Examples

open QuantumQueryComplexity
open QuantumQueryProblems.GraphCollision QuantumQueryProblems.GraphCollision.Lower

/-- On the triangle, two marked vertices make a collision; one does not. -/
example : graphCollision (⊤ : SimpleGraph (Fin 3)) ![true, true, false] = true := by decide

example : graphCollision (⊤ : SimpleGraph (Fin 3)) ![true, false, false] = false := by decide

/-- Over the two-element field, the point `(0, 1)` lies on the line `b = a + 1`; the point
`(1, 1)` does not. -/
example : (incGraph (ZMod 2)).Adj (Sum.inl (0, 1)) (Sum.inr (1, 1)) := by decide

example : ¬ (incGraph (ZMod 2)).Adj (Sum.inl (1, 1)) (Sum.inr (1, 1)) := by decide

/-- One value query on index `0` reads `x 0` exactly. -/
example : ComputesWithErrorOn (projAlg Bool (0 : Fin 2)) 1 id (fun x => some (x 0)) 0 :=
  computesWithErrorOn_proj id 0 le_rfl

/-- On a graph with no edges, the zero-query algorithm that always answers `false` computes graph
collision exactly. -/
example : ComputesWithErrorOn (constAlg (Fin 3) Bool false) 0 id
    (graphCollision (⊥ : SimpleGraph (Fin 3))) 0 :=
  computesWithErrorOn_const id false (fun x => by simp [graphCollision, HasCollision]) le_rfl

end Examples

end GraphCollisionHeadlineVerification
