import QuantumQueryProblems.Collision.Sandwich
import QuantumQueryComplexity.Quantum.AddSimulation

/-! # Collision: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown or cited in `README.md` in this folder,
word for word, and proves it by citing the library. If this file compiles, the library proves
exactly these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`,
confirms that the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the lower bound for Kutin's additive oracle, the upper bound as
the existence of an algorithm, the satisfiability of the hypotheses, the invariance of the
symmetrized value under relabelling, and the numbers the page gives for small `n`.
The `example`s are the page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/collision/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace CollisionHeadlineVerification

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

/-- info: 'CollisionHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.oracleMap_none

/-- A value query is the permutation matrix of `oracleMap`. -/
theorem oracleMat_unfold (a : ι → σ) :
    oracleMat (W := W) a = qPerm (oraclePerm a) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oracleMat_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.oracleMat_unfold

/-- A value query moves the amplitude of the basis state `p` to `oracleMap a p` (the oracle is an
involution). -/
theorem check_oracleMat_mulVec_apply (a : ι → σ) (ψ : QBasis ι σ W → ℂ) (p : QBasis ι σ W) :
    (oracleMat a *ᵥ ψ) p = ψ (oracleMap a p) :=
  QuantumQueryComplexity.oracleMat_mulVec_apply a ψ p

/-- info: 'CollisionHeadlineVerification.check_oracleMat_mulVec_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_oracleMat_mulVec_apply

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'CollisionHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.prob_unfold

/-- For a decision algorithm, the probabilities of the two outputs sum to `1`. -/
theorem prob_true_add_prob_false (A : QAlg ι σ Bool W) (a : ι → σ) (t : ℕ) :
    A.prob a t true + A.prob a t false = 1 := by
  have h := sum_qProb_eq_one (A.state_isQState a t) A.readout
  rw [Fintype.sum_bool] at h
  exact h

/-- info: 'CollisionHeadlineVerification.prob_true_add_prob_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.prob_true_add_prob_false

/-- Computing a function with error `ε`: the right value with probability at least `1 − ε`, on
every input. -/
theorem computesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    ComputesWithErrorOn A q read f ε ↔ ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x) :=
  Iff.rfl

/-- info: 'CollisionHeadlineVerification.computesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.computesWithErrorOn_unfold

omit [Fintype W] [DecidableEq W] in
/-- The query complexity on a promise: the least budget at which some algorithm on some finite
workspace computes `f` with error at most `ε`. -/
theorem qQueryOn_unfold {X : Type} [DecidableEq O] (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    qQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
          ComputesWithErrorOn A q read f ε} :=
  rfl

/-- info: 'CollisionHeadlineVerification.qQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.qQueryOn_unfold

omit [Fintype W] [DecidableEq W] in
/-- On a determined problem the least budget is attained by an algorithm. -/
theorem check_exists_computes_qQueryOn_of_det [Fintype O] [DecidableEq O] {X : Type} [Fintype X]
    [Nonempty O] {read : X → ι → σ} {f : X → O} {ε : ℝ} (hdet : ∀ x y, read x = read y → f x = f y)
    (hε0 : 0 ≤ ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A (qQueryOn read f ε) read f ε :=
  QuantumQueryComplexity.exists_computes_qQueryOn_of_det hdet hε0

/-- info: 'CollisionHeadlineVerification.check_exists_computes_qQueryOn_of_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_exists_computes_qQueryOn_of_det

end Model

/-! ## Polynomials in the one-hot variables -/

section Polynomials

open QuantumQueryComplexity

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The real value of a Boolean. -/
theorem bit_unfold (b : Bool) : bit b = if b then 1 else 0 :=
  rfl

/-- info: 'CollisionHeadlineVerification.bit_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.bit_unfold

/-- Evaluating a polynomial at a Boolean point: each variable takes the value `0` or `1`. -/
theorem evalBool_unfold {κ : Type} (p : MvPolynomial κ ℝ) (a : κ → Bool) :
    evalBool p a = MvPolynomial.eval (fun i => bit (a i)) p :=
  rfl

/-- info: 'CollisionHeadlineVerification.evalBool_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.evalBool_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] in
/-- The one-hot variable `δ_{i,j}` at the input `a`: whether `a i = j`. -/
theorem oneHot_unfold (a : ι → σ) (i : ι) (j : σ) : oneHot a (i, j) = decide (a i = j) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oneHot_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.oneHot_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] in
/-- `p` approximates `f` within `ε` on the promise, in the one-hot variables. -/
theorem oneHotApproximatesOn_unfold {X : Type} (p : MvPolynomial (ι × σ) ℝ) (read : X → ι → σ)
    (f : X → Bool) (ε : ℝ) :
    OneHotApproximatesOn p read f ε ↔ ∀ x, |evalBool p (oneHot (read x)) - bit (f x)| ≤ ε :=
  Iff.rfl

/-- info: 'CollisionHeadlineVerification.oneHotApproximatesOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.oneHotApproximatesOn_unfold

/-- **The polynomial method** in the one-hot variables. -/
theorem check_exists_approx_polynomial_oneHot {W : Type} [Fintype W] [DecidableEq W] {X : Type}
    [Fintype X] {A : QAlg ι σ Bool W} {t : ℕ} {read : X → ι → σ} {f : X → Bool} {ε : ℝ}
    (h : ComputesWithErrorOn A t read f ε) :
    ∃ p : MvPolynomial (ι × σ) ℝ, p.totalDegree ≤ 2 * t ∧ OneHotApproximatesOn p read f ε ∧
      ∀ a : ι → σ, 0 ≤ evalBool p (oneHot a) ∧ evalBool p (oneHot a) ≤ 1 :=
  QuantumQueryComplexity.ComputesWithErrorOn.exists_approx_polynomial_oneHot h

/-- info: 'CollisionHeadlineVerification.check_exists_approx_polynomial_oneHot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_exists_approx_polynomial_oneHot

end Polynomials

/-! ## The two special cases of Paturi's theorem -/

section Paturi

open QuantumQueryComplexity Polynomial

theorem check_sq_natDegree_ge_of_endpoint_jump {p : ℝ[X]} {K : ℕ} (hK : 2 ≤ K) {B c : ℝ}
    (hc : 0 < c) (hB : ∀ i : ℕ, 1 ≤ i → i ≤ K → |p.eval (i : ℝ)| ≤ B)
    (hjump : c ≤ |p.eval 2 - p.eval 1|) :
    min (((K : ℝ) - 1) / 4) (c * ((K : ℝ) - 1) / (8 * B)) ≤ (p.natDegree : ℝ) ^ 2 :=
  QuantumQueryComplexity.sq_natDegree_ge_of_endpoint_jump hK hc hB hjump

/-- info: 'CollisionHeadlineVerification.check_sq_natDegree_ge_of_endpoint_jump' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_sq_natDegree_ge_of_endpoint_jump

theorem check_natDegree_ge_of_center_bump {p : ℝ[X]} {L : ℕ}
    (hB : ∀ i : ℕ, i ≤ L → |p.eval (i : ℝ)| ≤ 1) {ξ : ℝ} (hξ : |ξ - (L : ℝ) / 2| ≤ 2)
    (hbig : 5 ≤ |p.eval ξ|) : (L : ℝ) ≤ 2000 * p.natDegree :=
  QuantumQueryComplexity.natDegree_ge_of_center_bump hB hξ hbig

/-- info: 'CollisionHeadlineVerification.check_natDegree_ge_of_center_bump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_natDegree_ge_of_center_bump

end Paturi

/-! ## Dual adversary certificates and their extraction -/

section Dual

open QuantumQueryComplexity

variable {ι σ X O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype X]
  [DecidableEq O]

omit [DecidableEq ι] [Fintype σ] in
/-- A certificate of cost at most `c`: a dual solution on some finite dimension. -/
theorem hasDualOn_unfold (read : X → ι → σ) (f : X → O) (c : ℝ) :
    HasDualOn read f c ↔ ∃ (K : Type) (_ : Fintype K) (P : DualPairOn read K f), P.IsCostLe c :=
  Iff.rfl

/-- info: 'CollisionHeadlineVerification.hasDualOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.hasDualOn_unfold

omit [DecidableEq ι] [Fintype σ] in
/-- The constraint of a dual solution, for every pair of promised inputs. -/
theorem dualPairOn_constraint {K : Type} [Fintype K] {read : X → ι → σ} {f : X → O}
    (P : DualPairOn read K f) (x y : X) :
    (∑ i, if read x i = read y i then 0 else ∑ k, P.u x i k * P.v y i k)
      = if f x = f y then 0 else 1 :=
  P.constraint x y

/-- info: 'CollisionHeadlineVerification.dualPairOn_constraint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.dualPairOn_constraint

omit [DecidableEq ι] [Fintype σ] in
/-- The cost of a dual solution: the squared norms on each side, at every promised input. -/
theorem isCostLe_unfold {K : Type} [Fintype K] {read : X → ι → σ} {f : X → O}
    (P : DualPairOn read K f) (c : ℝ) :
    P.IsCostLe c ↔ (∀ x, ∑ i, ∑ k, P.u x i k * P.u x i k ≤ c) ∧
      (∀ x, ∑ i, ∑ k, P.v x i k * P.v x i k ≤ c) :=
  Iff.rfl

/-- info: 'CollisionHeadlineVerification.isCostLe_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.isCostLe_unfold

/-- The extraction constant is the number `8192`. -/
theorem uniformExtractionConstant_eq : uniformExtractionConstant = 8192 :=
  rfl

/-- info: 'CollisionHeadlineVerification.uniformExtractionConstant_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.uniformExtractionConstant_eq

variable {read : X → ι → σ} {f : X → O}

/-- **From a certificate to an algorithm**: a dual solution of cost `c` gives
`Q_{1/3} ≤ 8192 (1 + c)`. -/
theorem check_qQueryOn_third_le_of_hasDualOn_uniform [Nonempty O] {c : ℝ}
    (h : HasDualOn read f c) (hc : 0 ≤ c) :
    (qQueryOn read f (1 / 3) : ℝ)
      ≤ uniformExtractionConstant * (1 + c) :=
  QuantumQueryComplexity.qQueryOn_third_le_of_hasDualOn_uniform h hc

/-- info: 'CollisionHeadlineVerification.check_qQueryOn_third_le_of_hasDualOn_uniform' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_qQueryOn_third_le_of_hasDualOn_uniform

end Dual

/-! ## Other oracles: unfolded definitions -/

section Oracles

open QuantumQueryComplexity
open scoped Matrix

variable {ι O W G σ : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype σ] [DecidableEq σ]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
  [Fintype σ] [DecidableEq σ] in
/-- The additive oracle on a query index adds `a i` to the answer. -/
theorem addOracleMap_some (a : ι → G) (i : ι) (t : Option G) (w : W) :
    addOracleMap a (some i, t, w) = (some i, t.map (· + a i), w) :=
  rfl

/-- info: 'CollisionHeadlineVerification.addOracleMap_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.addOracleMap_some

omit [Fintype σ] [DecidableEq σ] in
/-- Computing a function with additive queries. -/
theorem addComputesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι G O W) (q : ℕ)
    (read : X → ι → G) (f : X → O) (ε : ℝ) :
    AddComputesWithErrorOn A q read f ε
      ↔ ∀ x : X, 1 - ε ≤ qProb A.readout (addState A (read x) q) (f x) :=
  Iff.rfl

/-- info: 'CollisionHeadlineVerification.addComputesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.addComputesWithErrorOn_unfold

omit [Fintype σ] [DecidableEq σ] in
/-- The state after `t + 1` additive queries. -/
theorem addState_succ_unfold (A : QAlg ι G O W) (a : ι → G) (t : ℕ) :
    addState A a (t + 1) = A.step (t + 1) *ᵥ (addOracleMat a *ᵥ addState A a t) :=
  rfl

/-- info: 'CollisionHeadlineVerification.addState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.addState_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
  [Fintype σ] in
/-- The one-hot oracle on a query index XORs the one-hot code of `a i` into the answer. -/
theorem oneHotOracleMap_some (a : ι → σ) (i : ι) (h : Hot σ) (w : W) :
    oneHotOracleMap a (some i, some h, w) = (some i, some (fun b => xor (h b) (decide (b = a i))), w) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oneHotOracleMap_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.oneHotOracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
  [Fintype σ] in
/-- The one-hot oracle leaves a blank answer alone. -/
theorem oneHotOracleMap_blank (a : ι → σ) (i : ι) (w : W) :
    oneHotOracleMap a ((some i, none, w) : QBasis ι (Hot σ) W) = (some i, none, w) :=
  rfl

/-- info: 'CollisionHeadlineVerification.oneHotOracleMap_blank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.oneHotOracleMap_blank

omit [Fintype G] [DecidableEq G] in
/-- The one-hot query complexity: the least budget at which some algorithm, whose answer register
holds one bit per letter, computes `f` with error at most `ε` using one-hot queries. -/
theorem oneHotQQueryOn_unfold {X : Type} [Fintype X] [DecidableEq O] (read : X → ι → σ)
    (f : X → O) (ε : ℝ) :
    oneHotQQueryOn read f ε
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι (Hot σ) O W),
          ∀ x : X, 1 - ε ≤ qProb A.readout (oneHotState A (read x) q) (f x)} :=
  rfl

/-- info: 'CollisionHeadlineVerification.oneHotQQueryOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.oneHotQQueryOn_unfold

omit [Fintype σ] [DecidableEq σ] in
/-- The value-oracle simulation of an additive-oracle algorithm has the same output distribution,
at twice the number of queries. -/
theorem check_prob_simAddAlg [DecidableEq O] (A : QAlg ι G O W) (q : ℕ) (a : ι → G) (o : O) :
    (simAddAlg A q).prob a (2 * q) o = qProb A.readout (addState A a q) o :=
  QuantumQueryComplexity.prob_simAddAlg A q a o

/-- info: 'CollisionHeadlineVerification.check_prob_simAddAlg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_prob_simAddAlg

omit [Fintype σ] [DecidableEq σ] in
/-- The additive-oracle simulation of a value-oracle algorithm has the same output distribution,
at twice the number of queries. -/
theorem check_prob_simTransAddAlg [DecidableEq O] (A : QAlg ι G O W) (q : ℕ) (a : ι → G)
    (o : O) :
    qProb (simTransAddAlg A q).readout (addState (simTransAddAlg A q) a (2 * q)) o
      = A.prob a q o :=
  QuantumQueryComplexity.prob_simTransAddAlg A q a o

/-- info: 'CollisionHeadlineVerification.check_prob_simTransAddAlg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_prob_simTransAddAlg

omit [Fintype σ] [DecidableEq σ] in
/-- An algorithm with `q` additive queries gives one with `2q` value queries and the same output
distribution. -/
theorem check_addComputesWithErrorOn_simAddAlg {X : Type} [DecidableEq O] {A : QAlg ι G O W}
    {q : ℕ} {read : X → ι → G} {f : X → O} {ε : ℝ} (h : AddComputesWithErrorOn A q read f ε) :
    ComputesWithErrorOn (simAddAlg A q) (2 * q) read f ε :=
  QuantumQueryComplexity.AddComputesWithErrorOn.simAddAlg h

/-- info: 'CollisionHeadlineVerification.check_addComputesWithErrorOn_simAddAlg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_addComputesWithErrorOn_simAddAlg

omit [Fintype σ] [DecidableEq σ] in
/-- An algorithm with `q` value queries gives one with `2q` additive queries and the same output
distribution. -/
theorem check_computesWithErrorOn_simTransAddAlg {X : Type} [DecidableEq O] {A : QAlg ι G O W}
    {q : ℕ} {read : X → ι → G} {f : X → O} {ε : ℝ} (h : ComputesWithErrorOn A q read f ε) :
    AddComputesWithErrorOn (simTransAddAlg A q) (2 * q) read f ε :=
  QuantumQueryComplexity.ComputesWithErrorOn.simTransAddAlg h

/-- info: 'CollisionHeadlineVerification.check_computesWithErrorOn_simTransAddAlg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_computesWithErrorOn_simTransAddAlg

end Oracles

/-! ## Transport between the value oracle and the one-hot oracle -/

section Transport

open QuantumQueryComplexity

variable {ι σ O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq O]
  [Nonempty O] {X : Type} [Fintype X]

/-- A lower bound in the value-oracle model halves in the one-hot model. -/
theorem check_half_le_oneHotQQueryOn_of_le_qQueryOn {read : X → ι → σ} {f : X → O}
    {ε : ℝ} (hdet : ∀ x y, read x = read y → f x = f y) (hε0 : 0 ≤ ε) {c : ℝ}
    (h : c ≤ (qQueryOn read f ε : ℝ)) :
    c / 2 ≤ (oneHotQQueryOn read f ε : ℝ) :=
  QuantumQueryComplexity.half_le_oneHotQQueryOn_of_le_qQueryOn hdet hε0 h

/-- info: 'CollisionHeadlineVerification.check_half_le_oneHotQQueryOn_of_le_qQueryOn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_half_le_oneHotQQueryOn_of_le_qQueryOn

/-- An upper bound in the value-oracle model doubles in the one-hot model. -/
theorem check_oneHotQQueryOn_le_two_mul_of_qQueryOn_le {read : X → ι → σ} {f : X → O}
    {ε : ℝ} (hdet : ∀ x y, read x = read y → f x = f y) (hε0 : 0 ≤ ε) {c : ℝ}
    (h : (qQueryOn read f ε : ℝ) ≤ c) :
    (oneHotQQueryOn read f ε : ℝ) ≤ 2 * c :=
  QuantumQueryComplexity.oneHotQQueryOn_le_two_mul_of_qQueryOn_le hdet hε0 h

/-- info: 'CollisionHeadlineVerification.check_oneHotQQueryOn_le_two_mul_of_qQueryOn_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_oneHotQQueryOn_le_two_mul_of_qQueryOn_le

end Transport

/-! ## The problem -/

section Problem

open Finset QuantumQueryComplexity
open QuantumQueryProblems.Collision

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem check_not_isTwoToOne_of_injective [Nonempty ι] {x : ι → σ} (hx : Function.Injective x) :
    ¬ IsTwoToOne x :=
  QuantumQueryProblems.Collision.not_isTwoToOne_of_injective hx

/-- info: 'CollisionHeadlineVerification.check_not_isTwoToOne_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_not_isTwoToOne_of_injective

theorem check_collFun_det :
    ∀ x y : Promise ι σ, (Subtype.val x : ι → σ) = Subtype.val y → collFun x = collFun y :=
  QuantumQueryProblems.Collision.collFun_det

/-- info: 'CollisionHeadlineVerification.check_collFun_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.check_collFun_det

omit [Fintype σ] in
/-- With no position, the empty input is both one-to-one and two-to-one. -/
theorem empty_input_both (x : Fin 0 → σ) : Function.Injective x ∧ IsTwoToOne x :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- info: 'CollisionHeadlineVerification.empty_input_both' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.empty_input_both

end Problem

/-! ## Theorem 1.1 of [Kut05]: the lower bound -/

section Lower

open Finset QuantumQueryComplexity
open QuantumQueryProblems.Collision

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem check_queries_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3)) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤ t :=
  QuantumQueryProblems.Collision.queries_lower heven hσ A t hA

/-- info: 'CollisionHeadlineVerification.check_queries_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.check_queries_lower

theorem check_qQuery_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) :=
  QuantumQueryProblems.Collision.qQuery_lower heven hσ

/-- info: 'CollisionHeadlineVerification.check_qQuery_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.check_qQuery_lower

theorem check_degree_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    (p : MvPolynomial (ι × σ) ℝ)
    (hbound : ∀ x : ι → σ, 0 ≤ evalBool p (oneHot x) ∧ evalBool p (oneHot x) ≤ 1)
    (hinj : ∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3)
    (htwo : ∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x)) :
    Fintype.card ι ≤ 10 ^ 6 * p.totalDegree ^ 3 :=
  QuantumQueryProblems.Collision.degree_lower heven hσ p hbound hinj htwo

/-- info: 'CollisionHeadlineVerification.check_degree_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.check_degree_lower

theorem check_exists_symm_polynomial (p : MvPolynomial (ι × σ) ℝ) :
    ∃ R : MvPolynomial (Fin 3) ℝ, R.totalDegree ≤ p.totalDegree ∧
      ∀ (q₁ a q₂ b : ℕ) (h : q₁ * a + q₂ * b = Fintype.card ι)
        (hσ : q₁ + q₂ ≤ Fintype.card σ),
        MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R = symAvg p (kutinFun h hσ) :=
  QuantumQueryProblems.Collision.exists_symm_polynomial p

/-- info: 'CollisionHeadlineVerification.check_exists_symm_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_exists_symm_polynomial

theorem check_kutinFun_injective {q₁ q₂ : ℕ} (h : q₁ * 1 + q₂ * 1 = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : Function.Injective (kutinFun h hσ) :=
  QuantumQueryProblems.Collision.kutinFun_injective h hσ

/-- info: 'CollisionHeadlineVerification.check_kutinFun_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_kutinFun_injective

theorem check_kutinFun_isTwoToOne {q₁ q₂ : ℕ} (h : q₁ * 2 + q₂ * 2 = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : IsTwoToOne (kutinFun h hσ) :=
  QuantumQueryProblems.Collision.kutinFun_isTwoToOne h hσ

/-- info: 'CollisionHeadlineVerification.check_kutinFun_isTwoToOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_kutinFun_isTwoToOne

theorem check_card_kutinFun_fibre {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) (w : Fin q₁ ⊕ Fin q₂) :
    #{i | kutinFun h hσ i = kutinValues hσ w} = Sum.elim (fun _ => a) (fun _ => b) w :=
  QuantumQueryProblems.Collision.card_kutinFun_fibre h hσ w

/-- info: 'CollisionHeadlineVerification.check_card_kutinFun_fibre' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_card_kutinFun_fibre

/-- **The symmetrized value does not depend on the labels**: relabelling the input by any
permutation `π₀` of the positions and `τ₀` of the values leaves `symAvg` unchanged. So the
particular blocks and labels that `kutinFun` picks do not matter. -/
theorem symAvg_relabel (p : MvPolynomial (ι × σ) ℝ) (x : ι → σ) (π₀ : Equiv.Perm ι)
    (τ₀ : Equiv.Perm σ) : symAvg p (τ₀ ∘ x ∘ π₀) = symAvg p x := by
  unfold symAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun π => ?_
  refine Fintype.sum_equiv (Equiv.mulRight τ₀) _ _ fun τ => ?_
  rfl

/-- info: 'CollisionHeadlineVerification.symAvg_relabel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.symAvg_relabel

/-- **The hypothesis of `queries_lower` can be met**: some algorithm decides collision with error
at most `1/3`, for every `ι` and `σ`. -/
theorem queries_lower_hypothesis_satisfiable :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W) (t : ℕ),
      ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) := by
  obtain ⟨W, hW, hWd, A, hA⟩ := exists_computes_qQueryOn_of_det
    (read := (Subtype.val : Promise ι σ → ι → σ)) collFun_det (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hWd, A, _, hA⟩

/-- info: 'CollisionHeadlineVerification.queries_lower_hypothesis_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.queries_lower_hypothesis_satisfiable

/-- **The hypotheses of the degree form can be met** as soon as there is a position: the
acceptance polynomial of an algorithm that decides collision satisfies them. -/
theorem degree_lower_hypotheses_satisfiable [Nonempty ι] :
    ∃ p : MvPolynomial (ι × σ) ℝ,
      (∀ x : ι → σ, 0 ≤ evalBool p (oneHot x) ∧ evalBool p (oneHot x) ≤ 1) ∧
      (∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3) ∧
      (∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x)) := by
  obtain ⟨W, _, _, A, hA⟩ := exists_computes_qQueryOn_of_det
    (collFun_det (ι := ι) (σ := σ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  obtain ⟨p, -, happrox, hbound⟩ := hA.exists_approx_polynomial_oneHot
  refine ⟨p, hbound, fun x hx => ?_, fun x hx => ?_⟩
  · have := happrox ⟨x, Or.inl hx⟩
    rw [collFun_of_injective _ hx, bit_false, sub_zero] at this
    exact (le_abs_self _).trans this
  · have := happrox ⟨x, Or.inr hx⟩
    rw [collFun_of_isTwoToOne _ hx, bit_true] at this
    linarith [(abs_le.mp this).1]

/-- info: 'CollisionHeadlineVerification.degree_lower_hypotheses_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.degree_lower_hypotheses_satisfiable

omit [DecidableEq ι] [Fintype σ] in
/-- A two-to-one input has an even number of positions. -/
theorem even_of_isTwoToOne {x : ι → σ} (hx : IsTwoToOne x) : Even (Fintype.card ι) := by
  have h := Finset.card_eq_sum_card_image x (univ : Finset ι)
  have h2 : ∀ v ∈ univ.image x, #(univ.filter fun j => x j = v) = 2 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact hx i
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, card_univ] at h
  exact ⟨#(univ.image x), by omega⟩

/-- info: 'CollisionHeadlineVerification.even_of_isTwoToOne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.even_of_isTwoToOne

/-- **The hypothesis `n` even is needed**: for odd `n` no input is two-to-one, so the problem is
constant on the promise and needs no query. -/
theorem qQuery_eq_zero_of_odd (hodd : ¬ Even (Fintype.card ι)) :
    qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) = 0 :=
  qQueryOn_const_eq_zero _ (c := false)
    (fun x => decide_eq_false fun h => hodd (even_of_isTwoToOne h)) (by norm_num)

/-- info: 'CollisionHeadlineVerification.qQuery_eq_zero_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.qQuery_eq_zero_of_odd

/-- **Some hypothesis on the range is needed**: for `|σ| < n` no input is one-to-one, so the
problem is constant on the promise and needs no query. -/
theorem qQuery_eq_zero_of_card_lt (hσ : Fintype.card σ < Fintype.card ι) :
    qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) = 0 :=
  qQueryOn_const_eq_zero _ (c := true)
    (fun x => by
      have : IsTwoToOne x.1 := x.2.resolve_left fun hinj =>
        absurd (Fintype.card_le_of_injective _ hinj) (not_le.mpr hσ)
      simp [collFun, this]) (by norm_num)

/-- info: 'CollisionHeadlineVerification.qQuery_eq_zero_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.qQuery_eq_zero_of_card_lt

/-- **Theorem 1.1 of [Kut05] with Kutin's oracle** `|i, j⟩ ↦ |i, f(i) + j mod N⟩`: for the
additive oracle over `Z_N`, with `N ≥ n` and `n` even, every algorithm deciding collision with
error at most `1/3` makes at least `n^{1/3}/400` queries. An additive query costs two value
queries (`simAddAlg`), so the value-oracle bound halves. -/
theorem kutin_oracle_lower {N : ℕ} [NeZero N] (heven : Even (Fintype.card ι))
    (hN : Fintype.card ι ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι (ZMod N) Bool W) (t : ℕ)
    (hA : AddComputesWithErrorOn A t (Subtype.val : Promise ι (ZMod N) → ι → ZMod N) collFun
      (1 / 3)) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤ t := by
  have hσ : Fintype.card ι ≤ Fintype.card (ZMod N) := by rwa [ZMod.card]
  have h := queries_lower heven hσ (simAddAlg A t) (2 * t) hA.simAddAlg
  push_cast at h
  linarith

/-- info: 'CollisionHeadlineVerification.kutin_oracle_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.kutin_oracle_lower

/-- **The lower bound is below one query up to `n = 200³ = 8 000 000`.** -/
theorem lower_bound_le_one (n : ℕ) (hn : n ≤ 200 ^ 3) :
    (n : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤ 1 := by
  have h : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 200 := by
    calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((200 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) (by norm_num)
      _ = 200 := by
          rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  linarith

/-- info: 'CollisionHeadlineVerification.lower_bound_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.lower_bound_le_one

end Lower

/-! ## The upper bound, after [BHT98] -/

section Upper

open Finset QuantumQueryComplexity
open QuantumQueryProblems.Collision

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem check_hasDualOn_upper {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card ι)
    (h8 : Fintype.card ι ≤ 8 * k ^ 3) :
    HasDualOn (Subtype.val : Promise ι σ → ι → σ) collFun (6 * (k : ℝ)) :=
  QuantumQueryProblems.Collision.hasDualOn_upper hk h2k h8

/-- info: 'CollisionHeadlineVerification.check_hasDualOn_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_hasDualOn_upper

theorem check_qQuery_upper (hn : 2 ≤ Fintype.card ι) :
    (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  QuantumQueryProblems.Collision.qQuery_upper hn

/-- info: 'CollisionHeadlineVerification.check_qQuery_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.check_qQuery_upper

/-- **The upper bound as an algorithm**: some algorithm on some finite workspace decides collision
with error at most `1/3` in at most `57344 n^{1/3}` value queries. In particular the set whose
least element `qQueryOn` is, is not empty. -/
theorem upper_bound_algorithm (hn : 2 ≤ Fintype.card ι) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W) (t : ℕ),
      (t : ℝ) ≤ 57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) ∧
      ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) := by
  obtain ⟨W, hW, hWd, A, hA⟩ := exists_computes_qQueryOn_of_det
    (read := (Subtype.val : Promise ι σ → ι → σ)) collFun_det (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨W, hW, hWd, A, _, qQuery_upper hn, hA⟩

/-- info: 'CollisionHeadlineVerification.upper_bound_algorithm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.upper_bound_algorithm

/-- **The hypotheses of the certificate can be met for every `n ≥ 2`**: the largest `k` with
`k³ ≤ n` has `1 ≤ k`, `2k ≤ n` and `n ≤ 8k³`. -/
theorem hasDualOn_upper_parameters (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧ n ≤ 8 * k ^ 3 ∧ k ^ 3 ≤ n := by
  set k := Nat.findGreatest (fun k => k ^ 3 ≤ n) n
  have h1 : (fun k => k ^ 3 ≤ n) 1 := by simp only [one_pow]; omega
  have hk3 : k ^ 3 ≤ n := Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ n) (by omega) h1
  have hk1 : 1 ≤ k := Nat.le_findGreatest (P := fun k => k ^ 3 ≤ n) (by omega) h1
  have hlt : n < (k + 1) ^ 3 := by
    refine lt_of_not_ge fun h => ?_
    have hkn : k + 1 ≤ n := le_trans (Nat.le_self_pow (by norm_num) _) h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hkn h
  have h8 : n ≤ 8 * k ^ 3 := by
    have : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at this
    omega
  have h2k : 2 * k ≤ n := by
    rcases Nat.lt_or_ge k 2 with h | h
    · omega
    · have : 2 * k ≤ k ^ 3 := by nlinarith
      omega
  exact ⟨k, hk1, h2k, h8, hk3⟩

/-- info: 'CollisionHeadlineVerification.hasDualOn_upper_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.hasDualOn_upper_parameters

/-- **The upper bound is at least `n` up to `n = 239³ = 13 651 919`**, so below that size it says
less than reading the whole input. -/
theorem upper_bound_ge_n (n : ℕ) (hn : n ≤ 239 ^ 3) :
    (n : ℝ) ≤ 57344 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  set y := (n : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hy3 : y ^ 3 = n := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hy239 : y ≤ 239 := by
    calc y ≤ ((239 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) (by norm_num)
      _ = 239 := by
          rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have hsq : y ^ 2 ≤ 57344 := by nlinarith
  rw [← hy3]
  nlinarith

/-- info: 'CollisionHeadlineVerification.upper_bound_ge_n' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.upper_bound_ge_n

/-- **The upper bound with Kutin's oracle**: some algorithm with the additive oracle over `Z_N`
decides collision with error at most `1/3` in at most `2 · 57344 n^{1/3}` queries. A value query
costs two additive queries (`simTransAddAlg`). -/
theorem kutin_oracle_upper {N : ℕ} [NeZero N] (hn : 2 ≤ Fintype.card ι) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι (ZMod N) Bool W) (t : ℕ),
      (t : ℝ) ≤ 2 * (57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3)) ∧
      AddComputesWithErrorOn A t (Subtype.val : Promise ι (ZMod N) → ι → ZMod N) collFun
        (1 / 3) := by
  obtain ⟨W, _, _, A, t, ht, hA⟩ := upper_bound_algorithm (σ := ZMod N) hn
  refine ⟨_, inferInstance, inferInstance, simTransAddAlg A t, 2 * t, ?_, hA.simTransAddAlg⟩
  push_cast
  linarith

/-- info: 'CollisionHeadlineVerification.kutin_oracle_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CollisionHeadlineVerification.kutin_oracle_upper

end Upper

/-! ## The two-sided bound -/

section Sandwich

open Finset QuantumQueryComplexity
open QuantumQueryProblems.Collision

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem check_qQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
        (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  QuantumQueryProblems.Collision.qQuery_sandwich hn heven hσ

/-- info: 'CollisionHeadlineVerification.check_qQuery_sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_qQuery_sandwich

theorem check_oneHotQQuery_sandwich (hn : 2 ≤ Fintype.card ι) (heven : Even (Fintype.card ι))
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 400 ≤
        (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ∧
      (oneHotQQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
        114688 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) :=
  QuantumQueryProblems.Collision.oneHotQQuery_sandwich hn heven hσ

/-- info: 'CollisionHeadlineVerification.check_oneHotQQuery_sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.check_oneHotQQuery_sandwich

/-- The two constants of the two-sided bound are `200 · 57344 = 11 468 800` apart. -/
theorem sandwich_constant_ratio : (200 : ℝ) * 57344 = 11468800 := by
  norm_num

/-- info: 'CollisionHeadlineVerification.sandwich_constant_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms CollisionHeadlineVerification.sandwich_constant_ratio

end Sandwich

/-! ## The page's examples -/

section Examples

open QuantumQueryProblems.Collision

/-- `(0, 0, 1, 1)` is two-to-one; `(0, 0, 1, 2)` is neither one-to-one nor two-to-one. -/
example : IsTwoToOne (![0, 0, 1, 1] : Fin 4 → Fin 4) := by decide

example : ¬ (Function.Injective (![0, 0, 1, 2] : Fin 4 → Fin 4) ∨
    IsTwoToOne (![0, 0, 1, 2] : Fin 4 → Fin 4)) := by decide

end Examples

end CollisionHeadlineVerification
