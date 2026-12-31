import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S6 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphPowers.lean

Each `example` restates a statement of milestone S6 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file; the first section pins the new definitions with every constant
written out:

* the definitions: `M = I + B/R`, `J_k`, `S_k`, the degree tail `τ`, the growth factor `Θ`, the
  tail constant `Z`, and the tails of (10) and (9);
* gap c (the weighted Cauchy–Schwarz inequality of a positive semidefinite form) and gap d (the
  one-step and iterated replacements of the spectral Jensen step);
* (11): the recursion `S_{k+2} ≤ 2 S_k(F ·) + …` and (11) for every power, alone and on a degree
  event;
* (10): one factor `M` on `‖·‖²`, the commutator recursion and its error, the identity for
  `‖B g‖²` and the odd step, and both halves of (10) for every `k`;
* (9): the monotonicity of the degree event, the forms `J_k` of a partial sum, and (9);
* the law of copies: (9) for `U' ⊆ U` and (11);
* the tests at `d = 3` and `d = 4`: (10) at `k = 2, 3`, (9) at `k = 3, 4` and (11) for `S₃`, `S₄`,
  `S₅`, with the constants evaluated, and the scale conditions for `k ≤ 4` satisfied once
  `R ≥ a + 3`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density cTail dThr)
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound)
open scoped Matrix MatrixOrder ComplexOrder

/-! ## The definitions -/

example {X : Type} [Fintype X] [DecidableEq X] (R : ℝ) (H : Matrix X X ℂ) :
    mOp R H = 1 + ((R⁻¹ : ℝ) : ℂ) • H :=
  rfl

example {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] (R : ℝ) (H : Matrix X X ℂ) (k : ℕ)
    (h : Matrix X A ℂ) :
    jPow R H k h = (jInner h ((1 + ((R⁻¹ : ℝ) : ℂ) • H) ^ k * h)).re :=
  rfl

example {ι σ A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype A]
    (ρ : FinDist (ι → σ)) (R : ℝ) (w : ι → ℝ) (k : ℕ) (h : JVec ρ.Supp A) :
    sPow ρ R w k h
      = ∑ i, w i * (jInner (ρ.condDiff i * h)
          (resolvent R (ρ.varOp w) ^ k * (ρ.condDiff i * h))).re :=
  rfl

example (p wmax b' Λ : ℝ) :
    degTail p wmax b' Λ = (2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2) * (2 * wmax * b') :=
  rfl

example (ν wmax : ℝ) : powTheta ν wmax = ν ^ 2 * (2 + 8 * wmax ^ 2) :=
  rfl

example (p wmax b' Λ b : ℝ) :
    powZ p wmax b' Λ b
      = (128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1)
          * ((2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2) * (2 * wmax * b'))
        + 2 * (16 * p ^ 2 * wmax ^ 3 * b) :=
  rfl

example (p wmax b' Λ b ν : ℝ) (k : ℕ) :
    tenTail p wmax b' Λ b ν k
      = ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1)
          * ((128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1)
              * ((2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2) * (2 * wmax * b'))
            + 2 * (16 * p ^ 2 * wmax ^ 3 * b))
          * (ν ^ 2 * (2 + 8 * wmax ^ 2)) ^ (k + 1) :=
  rfl

example (p wmax b' Λ b ν : ℝ) (k : ℕ) :
    nineTail p wmax b' Λ b ν k
      = (k : ℝ) ^ 3
          * ((128 * wmax + 3 * (2 * Λ + 2 * p * wmax) + 1)
              * ((2 * Λ + 2 * p * wmax + 1 + 2 * wmax ^ 2) * (2 * wmax * b'))
            + 2 * (16 * p ^ 2 * wmax ^ 3 * b))
          * (ν ^ 2 * (2 + 8 * wmax ^ 2)) ^ (2 * k) :=
  rfl

/-! ## Gaps c and d -/

example {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] {T : Matrix X X ℂ} (hT : 0 ≤ T)
    (a b : Matrix X A ℂ) {ε : ℝ} (hε : 0 < ε) :
    2 * (jInner a (T * b)).re ≤ ε * (jInner a (T * a)).re + ε⁻¹ * (jInner b (T * b)).re :=
  two_mul_re_jInner_mul_le hT a b hε

example {ι σ A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype A]
    {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R a c : ℝ} (hR : 0 < R) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g) (s : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re
      ≤ (1 + a / R) * (jInner h (resolvent R (ρ.varOp w) ^ (s + 1) * h)).re
        + c / R * ρ.infNormSq h :=
  re_jInner_resolvent_pow_le_succ hR hw ha hc hE s h

example {ι σ A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype A]
    {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R a c : ℝ} (hR : 0 < R) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hE : ∀ g : JVec ρ.Supp A, energy ρ w g ≤ a * jNormSq g + c * ρ.infNormSq g) (s t : ℕ)
    (h : JVec ρ.Supp A) :
    (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re
      ≤ (1 + a / R) ^ t * (jInner h (resolvent R (ρ.varOp w) ^ (s + t) * h)).re
        + t * (1 + a / R) ^ t * (c / R) * ρ.infNormSq h :=
  re_jInner_resolvent_pow_le_add hR hw ha hc hE s t h

/-! ## (11) -/

example {ι σ A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype A]
    {ρ : FinDist (ι → σ)} {w : ι → ℝ} {R : ℝ} (hR : 0 < R) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (h : JVec ρ.Supp A) :
    sPow ρ R w (k + 2) h ≤ 2 * sPow ρ R w k (resolvent R (ρ.varOp w) * h)
      + 2 / R ^ 2 * ∑ i, w i * jNormSq ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w)
          * (resolvent R (ρ.varOp w) * h)) :=
  sPow_add_two_le hR hw k h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d R a c : ℝ}
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hE : ∀ g : JVec μ.dist.Supp A, energy μ.dist w g ≤ a * jNormSq g + c * μ.dist.infNormSq g)
    (k : ℕ) (hscale : (1 + a / R) ^ (k - 1) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * (1 + a / R) ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + c) / R ^ 2) * μ.dist.infNormSq h :=
  sPow_succ_le hI hR ha hc hE k hscale h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 1) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R * (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k
          * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) * μ.dist.infNormSq h :=
  sPow_succ_le_of_degreeBound hD hI hR hν k hsc h

/-! ## (10) -/

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G' : (ι → Bool) → Prop} [DecidablePred G'] {b' Λ R ν : ℝ}
    (hD : DegreeBound μ w wmax G' b' Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (x : JVec μ.dist.Supp A) :
    jNormSq (mOp R (μ.dist.varOp w) * x)
      ≤ ν ^ 2 * jNormSq x + 3 * degTail μ.p wmax b' Λ * μ.dist.infNormSq x :=
  jNormSq_mOp_mul_le hD hR hν x

example {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] (R : ℝ) (H C : Matrix X X ℂ)
    (t : ℕ) (h : Matrix X A ℂ) :
    mOp R H ^ (t + 1) * (C * h) - C * (mOp R H ^ (t + 1) * h)
      = mOp R H * (mOp R H ^ t * (C * h) - C * (mOp R H ^ t * h))
        + ((R⁻¹ : ℝ) : ℂ) • ((H * C - C * H) * (mOp R H ^ t * h)) :=
  mOp_pow_succ_comm R H C t h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (t : ℕ) (h : JVec μ.dist.Supp A) :
    ν ^ 2 * ∑ i, w i * jNormSq (mOp R (μ.dist.varOp w) ^ t * (μ.dist.condDiff i * h)
        - μ.dist.condDiff i * (mOp R (μ.dist.varOp w) ^ t * h))
      ≤ t * 2 ^ t * (2 * Λ + 2 * μ.p * wmax) * ν ^ (2 * t) * R⁻¹ ^ 2 * jNormSq h
        + ν ^ 2 * (t : ℝ) ^ 2 * 2 ^ t * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ t
          * μ.dist.infNormSq h :=
  sum_jNormSq_commErr_le hD hI hR hν t h

example {ι σ A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype A]
    (ρ : FinDist (ι → σ)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (g : JVec ρ.Supp A) :
    jNormSq (ρ.varOp w * g) = ∑ i, w i * (energy ρ w (ρ.condDiff i * g)
      - (jInner (ρ.condDiff i * g)
          ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re) :=
  jNormSq_varOp_mul_eq ρ hw g

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (ρ : FinDist (ι → Bool))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (R : ℝ) (g : JVec ρ.Supp A) :
    R⁻¹ * ∑ i, w i * jPow R (ρ.varOp w) 1 (ρ.condDiff i * g)
      = (jNormSq (mOp R (ρ.varOp w) * g) - jPow R (ρ.varOp w) 1 g)
        + R⁻¹ ^ 2 * ∑ i, w i * (jInner (ρ.condDiff i * g)
          ((ρ.varOp w * ρ.condDiff i - ρ.condDiff i * ρ.varOp w) * g)).re :=
  sum_jPow_one_condDiff_eq ρ hw R g

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 1) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) (k + 1) h
      ≤ 2 ^ (k + 1) * (jPow R (μ.dist.varOp w) k h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h))
        + tenTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  jPow_succ_le hD hI hR hν k hsc h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ) (hsc : ν ^ (k - 1) ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) k h
        + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) k (μ.dist.condDiff i * h)
      ≤ 2 ^ (k + 2) * jPow R (μ.dist.varOp w) (k + 1) h
        + tenTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  le_jPow_succ hD hI hR hν k hsc h

/-! ## (9) -/

example {ι : Type} [Fintype ι] [DecidableEq ι] {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ}
    {G : (ι → Bool) → Prop} [DecidablePred G] {b Λ : ℝ} (h : DegreeBound μ w wmax G b Λ)
    {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) (hvw : ∀ j, v j ≤ w j) : DegreeBound μ v wmax G b Λ :=
  h.mono hv hvw

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w l : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp l) k h
      ≤ 2 ^ (k * (k + 2)) * jPow R (μ.dist.varOp w) k h
        + 2 ^ (k * (k + 2)) * nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  jPow_partial_le hD hI hl hlw hR hν k hsc h

example {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w l : ι → ℝ}
    {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
    {b' Λ b d R ν : ℝ} (hD : DegreeBound μ w wmax G' b' Λ)
    (hI : InteractionBound μ w wmax G b d) (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec μ.dist.Supp A) :
    (jInner h (resolvent R (μ.dist.varOp w) ^ k * h)).re
      ≤ 2 ^ (k * (k + 2)) * (jInner h (resolvent R (μ.dist.varOp l) ^ k * h)).re
        + nineTail μ.p wmax b' Λ b ν k * μ.dist.infNormSq h :=
  re_jInner_resolvent_pow_le_partial hD hI hl hlw hR hν k hsc h

/-! ## The law of copies -/

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ}
    (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (m : ℕ)
    (hm : ((Fintype.card V * m : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U U' : Finset W}
    (hU : U.card ≤ Fintype.card V) (hU' : U' ⊆ U) {R ν : ℝ} (hR : 1 ≤ R)
    (hν : 1 + (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 2) ≤ R ^ 2) (h : JVec (negDist T H hE q).Supp A) :
    (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) ^ k * h)).re
      ≤ 2 ^ (k * (k + 2))
          * (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U')) ^ k * h)).re
        + nineTail q.p (Fintype.card V * n) (2 * n * Real.exp (-(cTail * n * q.p)))
            (U.card * dThr n q) (n ^ 2 / 2 ^ m + 2 * n * Real.exp (-(cTail * n * q.p))) ν k
          * (negDist T H hE q).infNormSq h :=
  re_jInner_resolvent_pow_vertWeight_le T hE q hθ hγ hn hc0 hc1 hp hK m hm hU hU' hR hν k hsc h

example {ι W V A : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] [Fintype A] (T : Host ι W n) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ}
    (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (m : ℕ)
    (hm : ((Fintype.card V * m : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) {R ν : ℝ} (hR : 1 ≤ R)
    (hν : 1 + (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) / R ≤ ν) (k : ℕ)
    (hsc : ν ^ (k - 1) ≤ R ^ 2) (h : JVec (negDist T H hE q).Supp A) :
    sPow (negDist T H hE q) R (T.vertWeight U) (k + 1) h
      ≤ (2 ^ (k / 2 + 2) - 1) * R
          * (jInner h (resolvent R ((negDist T H hE q).varOp (T.vertWeight U)) ^ k * h)).re
        + 2 ^ k * (k + 1) * ν ^ k
          * ((32 * q.p ^ 2 * (Fintype.card V * n) ^ 3
              * (n ^ 2 / 2 ^ m + 2 * n * Real.exp (-(cTail * n * q.p)))
            + 2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))) / R ^ 2)
          * (negDist T H hE q).infNormSq h :=
  sPow_succ_vertWeight_le T hE q hθ hγ hn hc0 hc1 hp hK m hm hU hR hν k hsc h

/-! ## The tests at `d = 3` and `d = 4`

(10) is needed for `k < d`, (9) and (11) for `k ≤ d`. The constants are evaluated: (10) at
`k = 2` with `8`, `16` and tail `72 Z Θ³`, at `k = 3` with `16`, `32` and tail `256 Z Θ⁴`; (9)
at `k = 3` with `2¹⁵` and tail `27 Z Θ⁶`, at `k = 4` with `2²⁴` and tail `64 Z Θ⁸`; (11) for
`S₃`, `S₄` with `7 R` and for `S₅` with `15 R`. -/

section Tests

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {μ : CondBern ι} {w l : ι → ℝ}
  {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b' Λ b d R ν : ℝ}

example (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (hsc : ν ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) 3 h
        ≤ 8 * (jPow R (μ.dist.varOp w) 2 h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) 2 (μ.dist.condDiff i * h))
          + 72 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 3 * μ.dist.infNormSq h ∧
      jPow R (μ.dist.varOp w) 2 h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) 2 (μ.dist.condDiff i * h)
        ≤ 16 * jPow R (μ.dist.varOp w) 3 h
          + 72 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 3 * μ.dist.infNormSq h := by
  have h1 := jPow_succ_le hD hI hR hν 2 (by simpa using hsc) h
  have h2 := le_jPow_succ hD hI hR hν 2 (by simpa using hsc) h
  norm_num [tenTail] at h1 h2
  constructor <;> linarith

example (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (hsc : ν ^ 2 ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    jPow R (μ.dist.varOp w) 4 h
        ≤ 16 * (jPow R (μ.dist.varOp w) 3 h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) 3 (μ.dist.condDiff i * h))
          + 256 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 4 * μ.dist.infNormSq h ∧
      jPow R (μ.dist.varOp w) 3 h
          + R⁻¹ * ∑ i, w i * jPow R (μ.dist.varOp w) 3 (μ.dist.condDiff i * h)
        ≤ 32 * jPow R (μ.dist.varOp w) 4 h
          + 256 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 4 * μ.dist.infNormSq h := by
  have h1 := jPow_succ_le hD hI hR hν 3 (by simpa using hsc) h
  have h2 := le_jPow_succ hD hI hR hν 3 (by simpa using hsc) h
  norm_num [tenTail] at h1 h2
  constructor <;> linarith

example (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (hsc : ν ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    (jInner h (resolvent R (μ.dist.varOp w) ^ 3 * h)).re
      ≤ 32768 * (jInner h (resolvent R (μ.dist.varOp l) ^ 3 * h)).re
        + 27 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 6 * μ.dist.infNormSq h := by
  have h1 := re_jInner_resolvent_pow_le_partial hD hI hl hlw hR hν 3 (by simpa using hsc) h
  norm_num [nineTail] at h1
  linarith

example (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hl : ∀ i, 0 ≤ l i) (hlw : ∀ i, l i ≤ w i) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (hsc : ν ^ 2 ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    (jInner h (resolvent R (μ.dist.varOp w) ^ 4 * h)).re
      ≤ 16777216 * (jInner h (resolvent R (μ.dist.varOp l) ^ 4 * h)).re
        + 64 * powZ μ.p wmax b' Λ b * powTheta ν wmax ^ 8 * μ.dist.infNormSq h := by
  have h1 := re_jInner_resolvent_pow_le_partial hD hI hl hlw hR hν 4 (by simpa using hsc) h
  norm_num [nineTail] at h1
  linarith

example (hD : DegreeBound μ w wmax G' b' Λ) (hI : InteractionBound μ w wmax G b d)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * μ.p * wmax + 1) / R ≤ ν) (hsc : ν ^ 3 ≤ R ^ 2)
    (h : JVec μ.dist.Supp A) :
    sPow μ.dist R w 3 h
        ≤ 7 * R * (jInner h (resolvent R (μ.dist.varOp w) ^ 2 * h)).re
          + 12 * ν ^ 2 * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2)
            * μ.dist.infNormSq h ∧
      sPow μ.dist R w 4 h
        ≤ 7 * R * (jInner h (resolvent R (μ.dist.varOp w) ^ 3 * h)).re
          + 32 * ν ^ 3 * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2)
            * μ.dist.infNormSq h ∧
      sPow μ.dist R w 5 h
        ≤ 15 * R * (jInner h (resolvent R (μ.dist.varOp w) ^ 4 * h)).re
          + 80 * ν ^ 4 * ((32 * μ.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2)
            * μ.dist.infNormSq h := by
  have hν1 : 1 ≤ ν := by
    have := hD.occ_nonneg; have := hD.wmax_nonneg; have := μ.p_pos
    have : 0 ≤ (2 * Λ + 2 * μ.p * wmax + 1) / R := by positivity
    linarith
  have hs1 : ν ^ (2 - 1) ≤ R ^ 2 := by
    rw [show 2 - 1 = 1 by rfl, pow_one]
    exact le_trans (by nlinarith [pow_le_pow_right₀ hν1 (show 1 ≤ 3 by norm_num)]) hsc
  have hs2 : ν ^ (3 - 1) ≤ R ^ 2 :=
    le_trans (pow_le_pow_right₀ hν1 (by norm_num)) hsc
  have hs3 : ν ^ (4 - 1) ≤ R ^ 2 := by simpa using hsc
  have h3 := sPow_succ_le_of_degreeBound hD hI hR hν 2 hs1 h
  have h4 := sPow_succ_le_of_degreeBound hD hI hR hν 3 hs2 h
  have h5 := sPow_succ_le_of_degreeBound hD hI hR hν 4 hs3 h
  norm_num at h3 h4 h5
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Tests

/-- The scale conditions of (9), (10) and (11) for `k ≤ 4` hold at `ν = 1 + (a + 1)/R` once
`R ≥ a + 3`: then `ν ≤ 2` and `ν³ ≤ 8 < R²`. -/
example (a R : ℝ) (ha : 0 ≤ a) (hR : a + 3 ≤ R) : (1 + (a + 1) / R) ^ 3 ≤ R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have h1 : (a + 1) / R ≤ 1 := (div_le_one hR0).mpr (by linarith)
  have h0 : 0 ≤ 1 + (a + 1) / R := by positivity
  have h2 : (1 + (a + 1) / R) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
  nlinarith
