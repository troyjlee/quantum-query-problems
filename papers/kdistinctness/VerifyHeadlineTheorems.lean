import QuantumQueryProblems.KDistinctness.Lower.KDistinctness
import QuantumQueryProblems.KDistinctness.Upper.Restriction
import QuantumQueryProblems.KDistinctness.Tight
import QuantumQueryComplexity.Quantum.AddSimulation

/-! # k-distinctness: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: the unfolded forms of the library's
definitions that the page quotes, the relations between the oracles, both bounds for the additive
(standard) oracle, the two forms of the exponent, restatements of the results the page cites by
name, and the numbers it gives for `k = 2`.
The `example`s are the page's examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/kdistinctness/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace KDistinctnessHeadlineVerification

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

/-- info: 'KDistinctnessHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle on a query index: swap the blank answer with the answer `a i`. -/
theorem oracleMap_some (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.oracleMap_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.oracleMap_some

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- The value oracle does nothing when no query is made. -/
theorem oracleMap_none (a : ι → σ) (t : Option σ) (w : W) :
    oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.oracleMap_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.oracleMap_none

/-- A value query is the permutation matrix of `oracleMap`. -/
theorem oracleMat_unfold (a : ι → σ) :
    oracleMat (W := W) a = qPerm (oraclePerm a) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.oracleMat_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.oracleMat_unfold

/-- The probability of output `o`: measure the final state and apply the readout. -/
theorem prob_unfold [DecidableEq O] (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) (o : O) :
    A.prob a t o = ∑ h, if A.readout h = o then Complex.normSq (A.state a t h) else 0 :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.prob_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.prob_unfold

/-- Computing a function with error `ε`: the right value with probability at least `1 − ε`, on
every input. -/
theorem computesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι σ O W) (q : ℕ)
    (read : X → ι → σ) (f : X → O) (ε : ℝ) :
    ComputesWithErrorOn A q read f ε ↔ ∀ x : X, 1 - ε ≤ A.prob (read x) q (f x) :=
  Iff.rfl

/-- info: 'KDistinctnessHeadlineVerification.computesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.computesWithErrorOn_unfold

/-- The success probability of a search algorithm: the mass of the final state on outputs that
are valid for the input. -/
theorem successProbOn_unfold {X : Type} (A : QAlg ι σ O W) (t : ℕ) (read : X → ι → σ)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    successProbOn A t read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (A.state (read x) t h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'KDistinctnessHeadlineVerification.successProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.successProbOn_unfold

/-- The same with the phase oracle over `Z_q` in place of the value oracle. -/
theorem zqSuccessProbOn_unfold {X : Type} {q : ℕ} [NeZero q] (A : QAlg ι (ZMod q) O W) (t : ℕ)
    (read : X → ι → ZMod q) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    zqSuccessProbOn A t read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (zqState A (read x) t h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'KDistinctnessHeadlineVerification.zqSuccessProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.zqSuccessProbOn_unfold

omit [Fintype σ] in
/-- `kdFun k x` is `true` exactly when `k` distinct indices carry equal values. -/
theorem kdFun_unfold {k : ℕ} {x : ι → σ} :
    kdFun k x = true ↔ ∃ a : Fin k → ι, Function.Injective a ∧ ∀ i j : Fin k, x (a i) = x (a j) :=
  kdFun_eq_true_iff

/-- info: 'KDistinctnessHeadlineVerification.kdFun_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.kdFun_unfold

/-- The bounded-error query complexity of a total function: the least budget at which some
algorithm on some finite workspace computes it with error at most `1/3`. -/
theorem boundedErrorQQuery_unfold [DecidableEq O] (f : (ι → σ) → O) :
    boundedErrorQQuery f
      = sInf {q | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
          ComputesWithErrorOn A q (id : (ι → σ) → ι → σ) f (1 / 3)} :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.boundedErrorQQuery_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.boundedErrorQQuery_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] in
/-- The phase oracle on `(some i, some c, w)`: the phase `ω_q^{c·aᵢ}`. -/
theorem phaseZqSign_some {q : ℕ} [NeZero q] (a : ι → ZMod q) (i : ι) (c : ZMod q) (w : W) :
    phaseZqSign a (some i, some c, w) = zqChar c (a i) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.phaseZqSign_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.phaseZqSign_some

/-- The character `ω_q^{c·x}`, with `ω_q = e^{2πi/q}`. -/
theorem zqChar_unfold {q : ℕ} [NeZero q] (c x : ZMod q) :
    zqChar c x = Complex.exp (2 * Real.pi * Complex.I / q) ^ (c * x).val :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.zqChar_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.zqChar_unfold

/-- The state after `t + 1` phase queries; the phase oracle is the diagonal matrix of
`phaseZqSign`. -/
theorem zqState_succ_unfold {q : ℕ} [NeZero q] (A : QAlg ι (ZMod q) O W) (a : ι → ZMod q)
    (t : ℕ) :
    zqState A a (t + 1)
      = A.step (t + 1) *ᵥ (Matrix.diagonal (phaseZqSign a) *ᵥ zqState A a t) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.zqState_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.zqState_succ_unfold

/-- The additive oracle over `Z_q` is the phase oracle conjugated by the Fourier transform on the
answer register. -/
theorem additive_is_fourier_phase {q : ℕ} [NeZero q] (a : ι → ZMod q) :
    addOracleMat (W := W) a = ansFourierZq * phaseZqOracleMat a * ansFourierZqᴴ :=
  addOracleMat_eq_fourier_phase a

/-- info: 'KDistinctnessHeadlineVerification.additive_is_fourier_phase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.additive_is_fourier_phase

omit [Fintype σ] in
/-- With fewer than `k` indices, every input is negative. -/
theorem kdFun_eq_false_of_card_lt {k : ℕ} (hk : Fintype.card ι < k) (x : ι → σ) :
    kdFun k x = false := by
  cases h : kdFun k x
  · rfl
  · obtain ⟨a, ha, -⟩ := kdFun_eq_true_iff.mp h
    have := Fintype.card_le_of_injective a ha
    rw [Fintype.card_fin] at this
    omega

/-- info: 'KDistinctnessHeadlineVerification.kdFun_eq_false_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.kdFun_eq_false_of_card_lt

/-- `t` value queries are simulated by `2t` phase queries, with the same success probability for
every relation. -/
theorem value_to_phase_simulation {X : Type} [Fintype X] {q : ℕ} [NeZero q] (A : QAlg ι (ZMod q) O W) (t : ℕ)
    (read : X → ι → ZMod q) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    zqSuccessProbOn (A.simStdToZq t) (2 * t) read Good x = successProbOn A t read Good x :=
  zqSuccessProbOn_simStdToZq A t read Good x

/-- info: 'KDistinctnessHeadlineVerification.value_to_phase_simulation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.value_to_phase_simulation

end Model

/-! ## The additive oracle: unfolded definitions -/

section Additive

open QuantumQueryComplexity

variable {ι O W G : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G] in
/-- The additive oracle on a query index adds `a i` to the answer. -/
theorem addOracleMap_some (a : ι → G) (i : ι) (t : Option G) (w : W) :
    addOracleMap a (some i, t, w) = (some i, t.map (· + a i), w) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.addOracleMap_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.addOracleMap_some

/-- Search success with additive queries. -/
theorem addSuccessProbOn_unfold {X : Type} (A : QAlg ι G O W) (t : ℕ) (read : X → ι → G)
    (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (x : X) :
    addSuccessProbOn A t read Good x
      = ∑ h, if Good x (A.readout h) then Complex.normSq (addState A (read x) t h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'KDistinctnessHeadlineVerification.addSuccessProbOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.addSuccessProbOn_unfold

/-- Computing a function with additive queries. -/
theorem addComputesWithErrorOn_unfold {X : Type} [DecidableEq O] (A : QAlg ι G O W) (q : ℕ)
    (read : X → ι → G) (f : X → O) (ε : ℝ) :
    AddComputesWithErrorOn A q read f ε
      ↔ ∀ x : X, 1 - ε ≤ qProb A.readout (addState A (read x) q) (f x) :=
  Iff.rfl

/-- info: 'KDistinctnessHeadlineVerification.addComputesWithErrorOn_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.addComputesWithErrorOn_unfold

end Additive

/-! ## Theorem 6.16 of [Bel26]: the lower bound -/

section Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix
open QuantumQueryProblems.KDistinctness.Lower

variable {n q : ℕ} [NeZero q]

theorem check_theorem_6_16_std {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t :=
  QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_std hk hn hq A t hA

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_6_16_std' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_6_16_std

theorem check_theorem_6_16_zq {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
      ≤ t :=
  QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_zq hk hn hq A t hA

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_6_16_zq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_6_16_zq

theorem check_theorem_6_16_profile_zq_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t :=
  QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_profile_zq_two_thirds h hm hq hnm A t hA

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_6_16_profile_zq_two_thirds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_6_16_profile_zq_two_thirds

theorem check_exists_isKDPart {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    ∃ (m : ℕ) (P₀ : Part n), IsKDPart k m P₀ ∧ n ≤ 2 * k ^ 2 * m :=
  QuantumQueryProblems.KDistinctness.Lower.exists_isKDPart hk hn

/-- info: 'KDistinctnessHeadlineVerification.check_exists_isKDPart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_exists_isKDPart

theorem check_isStrictFor_isUniqueKEqual {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    {x : Fin n → ZMod q} (hx : IsStrictFor P₀ x) : IsUniqueKEqual k x :=
  QuantumQueryProblems.KDistinctness.Lower.IsStrictFor.isUniqueKEqual h hx

/-- info: 'KDistinctnessHeadlineVerification.check_isStrictFor_isUniqueKEqual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_isStrictFor_isUniqueKEqual

theorem check_kd_exponent_eq {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) = 3 / 4 - 1 / (4 * (2 ^ k - 1)) :=
  QuantumQueryProblems.KDistinctness.Lower.kd_exponent_eq hk

/-- info: 'KDistinctnessHeadlineVerification.check_kd_exponent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_kd_exponent_eq

/-- **The value-oracle bound at the threshold, for `k = 2`**: `n = (8k)^{3k} = 2^24`, where the
bound `n^β/(2D^{k+1})` is `1/8`. -/
theorem lower_bound_value_at_threshold_k2 :
    (8 * 2) ^ (3 * 2) = 2 ^ 24 ∧
      (((2 ^ 24 : ℕ) : ℝ) ^ ((3 * 2 ^ (2 - 2) - 1 : ℝ) / (2 ^ 2 - 1))
          / (2 * ((2 : ℕ) * 2 ^ (2 + 3) : ℝ) ^ (2 + 1))) = 1 / 8 := by
  refine ⟨by norm_num, ?_⟩
  have hexp : (3 * 2 ^ (2 - 2) - 1 : ℝ) / (2 ^ 2 - 1) = 2 / 3 := by norm_num
  have h : ((2 ^ 24 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 2 ^ 16 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 24,
      ← Real.rpow_mul (by norm_num),
      show ((24 : ℕ) : ℝ) * (2 / 3) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hexp, h]
  norm_num

/-- info: 'KDistinctnessHeadlineVerification.lower_bound_value_at_threshold_k2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.lower_bound_value_at_threshold_k2

/-- **Theorem 6.16 for the additive (standard) oracle** `|i, c⟩ ↦ |i, c + xᵢ⟩`: an additive
query costs two value queries (`simAddAlg`), so the value-oracle bound halves. -/
theorem lower_bound_additive_oracle {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ addSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (4 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t := by
  have h := QuantumQueryProblems.KDistinctness.Lower.theorem_6_16_std hk hn hq
    (simAddAlg A t) (2 * t) fun x hx => by
      rw [successProbOn_simAddAlg]
      exact hA x hx
  push_cast at h
  have hD : (0 : ℝ) < (k * 2 ^ (k + 3) : ℝ) ^ (k + 1) := by positivity
  have heq : (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (4 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      = ((n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))
          / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))) / 2 := by
    field_simp
    ring
  rw [heq]
  linarith

/-- info: 'KDistinctnessHeadlineVerification.lower_bound_additive_oracle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.lower_bound_additive_oracle

end Lower

/-! ## Theorem 8 of [Bel12]: the upper bound -/

section Upper

open QuantumQueryComplexity Finset
open QuantumQueryProblems.KDistinctness.Upper

theorem check_theorem_8 {k : ℕ} (hk : 2 ≤ k) (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W),
      ComputesWithErrorOn A (totalBudget k (Fintype.card ι)) (id : (ι → σ) → ι → σ) (kdFun k)
        (1 / 3) :=
  QuantumQueryProblems.KDistinctness.Upper.theorem_8 hk ι σ

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_8' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.check_theorem_8

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [Fintype σ] [DecidableEq σ]

theorem check_theorem_8_boundedErrorQQuery {k : ℕ} (hk : 2 ≤ k) :
    boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) ≤ totalBudget k (Fintype.card ι) :=
  QuantumQueryProblems.KDistinctness.Upper.theorem_8_boundedErrorQQuery hk

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_8_boundedErrorQQuery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_8_boundedErrorQQuery

theorem check_theorem_8_real {k : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ Fintype.card ι) :
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ 2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k :=
  QuantumQueryProblems.KDistinctness.Upper.theorem_8_real hk hn

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_8_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_8_real

/-- `beta k` is literally the exponent written in the lower-bound statements. -/
theorem beta_eq_lower_exponent (k : ℕ) : beta k = (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) :=
  rfl

/-- info: 'KDistinctnessHeadlineVerification.beta_eq_lower_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.beta_eq_lower_exponent

/-- **The exponent of [Bel12] Theorem 8**: `β = 1 − 2^{k−2}/(2^k − 1)` for `k ≥ 2`. -/
theorem beta_eq_bel12_exponent {k : ℕ} (hk : 2 ≤ k) :
    beta k = 1 - (2 : ℝ) ^ (k - 2) / (2 ^ k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  unfold beta
  rw [Nat.add_sub_cancel, pow_add]
  have hX : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ j * 2 ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- info: 'KDistinctnessHeadlineVerification.beta_eq_bel12_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.beta_eq_bel12_exponent

/-- **Theorem 8 for the additive (standard) oracle** over `Z_m`: one algorithm with twice the
budget, since an additive-oracle algorithm simulates a value query with two queries
(`simTransAddAlg`). -/
theorem upper_bound_additive_oracle {k m : ℕ} [NeZero m] (hk : 2 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι (ZMod m) Bool W),
      AddComputesWithErrorOn A (2 * totalBudget k (Fintype.card ι))
        (id : (ι → ZMod m) → ι → ZMod m) (kdFun k) (1 / 3) := by
  obtain ⟨W, hW, hW', A, hA⟩ :=
    QuantumQueryProblems.KDistinctness.Upper.theorem_8 hk ι (ZMod m)
  exact ⟨_, inferInstance, inferInstance, simTransAddAlg A _, hA.simTransAddAlg⟩

/-- info: 'KDistinctnessHeadlineVerification.upper_bound_additive_oracle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.upper_bound_additive_oracle

/-- `C'_2 = 2^122`. -/
theorem totalConst_two : totalConst 2 = 2 ^ 122 := by
  norm_num [totalConst, dualConst]

/-- info: 'KDistinctnessHeadlineVerification.totalConst_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms KDistinctnessHeadlineVerification.totalConst_two

/-- For `k = 2` the budget of Theorem 8 is at least `n` for every `n ≤ 2^366`. -/
theorem theorem_8_budget_vs_trivial_k2 (n : ℕ) (hn : n ≤ 2 ^ 366) :
    (n : ℝ) ≤ totalConst 2 * (n : ℝ) ^ beta 2 := by
  have hb : beta 2 = 2 / 3 := by norm_num [beta]
  rw [totalConst_two, hb]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hnR : (n : ℝ) ≤ 2 ^ 366 := by exact_mod_cast hn
  have h13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 ^ 122 := by
    calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((2 : ℝ) ^ 366) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hn0.le hnR (by norm_num)
      _ = 2 ^ 122 := by
          rw [← Real.rpow_natCast (2 : ℝ) 366, ← Real.rpow_mul (by norm_num),
            show ((366 : ℕ) : ℝ) * (1 / 3) = ((122 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hn0]
    norm_num
  calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := hsplit
    _ ≤ 2 ^ 122 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hn0.le _)

/-- info: 'KDistinctnessHeadlineVerification.theorem_8_budget_vs_trivial_k2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.theorem_8_budget_vs_trivial_k2

end Upper

/-! ## The search algorithm -/

section Search

open QuantumQueryComplexity Finset
open QuantumQueryProblems.KDistinctness QuantumQueryProblems.KDistinctness.Upper

theorem check_search_uniqueKEqual {k : ℕ} (hk : 2 ≤ k) (n q : ℕ) [NeZero q] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, Lower.IsUniqueKEqual k x →
        2 / 3 ≤ successProbOn A (searchBudget k n) id (Lower.IsKEqual k) x :=
  QuantumQueryProblems.KDistinctness.Upper.search_uniqueKEqual hk n q

/-- info: 'KDistinctnessHeadlineVerification.check_search_uniqueKEqual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_search_uniqueKEqual

/-- For `k = 2`, the upper constant `C''_2` is `81 · 2^107` times the lower constant `1/(2D^3)`. -/
theorem tight_constant_ratio_k2 :
    searchConst 2 * (2 * ((2 : ℕ) * 2 ^ (2 + 3) : ℝ) ^ (2 + 1)) = 81 * 2 ^ 107 := by
  norm_num [searchConst, dualConst]

/-- info: 'KDistinctnessHeadlineVerification.tight_constant_ratio_k2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.tight_constant_ratio_k2

end Search

/-! ## The two-sided bound -/

section Tight

open QuantumQueryComplexity Finset
open QuantumQueryProblems.KDistinctness QuantumQueryProblems.KDistinctness.Lower

theorem check_theorem_6_16_tight {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n)
    (hq : n ^ 2 ≤ q) :
    (valueSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (valueSearchBudgets n q k) ≤ Upper.searchBudget k n ∧
    (phaseSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (phaseSearchBudgets n q k) ≤ 2 * Upper.searchBudget k n :=
  QuantumQueryProblems.KDistinctness.theorem_6_16_tight hk hn hq

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_6_16_tight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_6_16_tight

theorem check_theorem_6_16_tight_real {n q k : ℕ} [NeZero q] (hk : 2 ≤ k)
    (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 2 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) ∧
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 4 * Upper.searchConst k * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) :=
  QuantumQueryProblems.KDistinctness.theorem_6_16_tight_real hk hn hq

/-- info: 'KDistinctnessHeadlineVerification.check_theorem_6_16_tight_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms KDistinctnessHeadlineVerification.check_theorem_6_16_tight_real

end Tight

/-! ## The page's examples -/

section Examples

open QuantumQueryComplexity
open QuantumQueryProblems.KDistinctness.Lower

/-- The word `(0, 1, 0)` has two equal elements; `(0, 1, 2)` has none. -/
example : kdFun 2 ![(0 : ZMod 5), 1, 0] = true := by decide

example : kdFun 2 ![(0 : ZMod 5), 1, 2] = false := by decide

/-- `(0, 1, 0)` has exactly one pair of equal elements, `{0, 2}`; `(0, 0, 0)` has three. -/
example : IsUniqueKEqual 2 ![(0 : ZMod 9), 1, 0] := by decide

example : ¬ IsUniqueKEqual 2 ![(0 : ZMod 9), 0, 0] := by decide

end Examples

end KDistinctnessHeadlineVerification
