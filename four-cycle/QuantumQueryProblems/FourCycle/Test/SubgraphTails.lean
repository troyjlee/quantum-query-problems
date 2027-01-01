import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S2 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphTails.lean

Each `example` restates a statement of milestone S2 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
in full, with nothing abbreviated, and proves it by the library theorem, so that a change of
statement fails this file; the first section pins the new definitions by `rfl`:

* the definitions: degrees, the pairs and required slots, the interaction count `Y_i`, the prefix
  sums, the moment constant `K = m² 2^{m+v} c`, the overlap gap, the star weights, the good event
  and the number of moments;
* the degree tail on a general host (with the square host's degrees those of
  `Lower.Interactions`);
* the interaction count: `#{j ≠ i : A_ij} ≤ Y_i` and `∑_{j ≠ i} w_j [A_ij] ≤ 2 Y_i` for `w ≤ 2`;
* the gap: a positive overlap gap under `OverlapHyp`, and under `InterpHyp`;
* the moment: `Φ_i(U) ≤ K/p`, the moment recursion, `E_π Y_i^k ≤ (K/p)^k`, and the tails
  `π(Y_i > 2K/p) ≤ 2^{−k}` and `μ(some Y_i > 2K/p) ≤ n²/2^k`;
* the hypotheses: the star weights (on the square host those of `Quadratic.Smoothing`), the
  failure probability of the good event, the degree event, and `InteractionBound` with failure
  bound `n²/2^k + 2n e^{−c₀ np}` and with `n^{−A}`.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density cTail dThr)

/-! ## The definitions -/

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (x : ι → Bool) (w : W) :
    T.degIn x w = ((T.star w).filter fun i => x i = true).card :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ι) :
    pairs T H i
      = (T.slotCopies H ×ˢ Finset.univ).filter fun P => i ∈ P.1 ∧ P.2 ∈ P.1 ∧ P.2 ≠ i :=
  rfl

example {ι : Type} [DecidableEq ι] (i : ι) (P : Finset ι × ι) :
    req i P = (P.1.erase i).erase P.2 :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ι) (x : ι → Bool) :
    yCount T H i x = ((pairs T H i).filter fun P => Present (req i P) x).card :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : ι) (p : ℝ) (U : Finset ι) :
    prefixSum T H i p U = ∑ P ∈ pairs T H i, p ^ (req i P \ U).card :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : ℝ) :
    momentConst H c
      = (H.edgeFinset.card : ℝ) ^ 2 * 2 ^ (H.edgeFinset.card + Fintype.card V) * c :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (θ γ : ℝ) :
    OverlapGap H θ γ ↔ ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
      (Fintype.card V : ℝ) - (support J).card + γ ≤ θ * ((H.edgeFinset.card : ℝ) - J.card) :=
  Iff.rfl

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (U : Finset W) (j : ι) :
    T.vertWeight U j = ((U.filter fun w => w ∈ T.ends j).card : ℝ) :=
  rfl

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (y : ℝ) (q : Density) (x : ι → Bool) :
    Good T H y q x ↔ (∀ i, (yCount T H i x : ℝ) ≤ y) ∧ ∀ w, T.degIn x w ≤ dThr n q :=
  Iff.rfl

example (A n : ℕ) : momentOrder A n = (A + 3) * Nat.clog 2 n :=
  rfl

/-! ## Degrees -/

example {n : ℕ} (x : Fin n × Fin n → Bool) (w : Fin n ⊕ Fin n) :
    (Host.square n).degIn x w = QuantumQueryProblems.FourCycle.degIn x w :=
  Host.square_degIn x w

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (w : W) :
    (prior T H hE q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ T.degIn x w)
      ≤ Real.exp (-(cTail * n * q.p)) :=
  prior_probOf_degIn_ge T H hE q w

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) :
    (negDist T H hE q).probOf (fun x => ∃ w, dThr n q < T.degIn x w)
      ≤ 2 * n * Real.exp (-(cTail * n * q.p)) :=
  negDist_probOf_degIn_gt T H hE q

/-! ## The interaction count -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (i : ι) (x : ι → Bool) :
    ((Finset.univ.erase i).filter fun j => (subCB T H hE q).Interact i j x).card
      ≤ yCount T H i x :=
  card_interact_le_yCount hE q i x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) (i : ι) (x : ι → Bool) {w : ι → ℝ}
    (hw : ∀ j, w j ≤ 2) :
    ∑ j ∈ Finset.univ.erase i, w j * (if (subCB T H hE q).Interact i j x then 1 else 0)
      ≤ 2 * yCount T H i x :=
  sum_weight_interact_le hE q i x hw

/-! ## The overlap gap -/

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {θ : ℝ} (hθ : OverlapHyp H θ) :
    ∃ γ, 0 < γ ∧ OverlapGap H θ γ :=
  hθ.exists_overlapGap

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : ℕ} (hH : InterpHyp H d) :
    ∃ γ, 0 < γ ∧
      OverlapGap H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) γ :=
  hH.exists_overlapGap

/-! ## The moment and the interaction tail -/

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c p : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hp : p ≤ c * (n : ℝ) ^ (-θ)) (i : ι)
    (U : Finset ι) {L : ℕ} (hUL : (T.verts (insert i U)).card ≤ L)
    (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    prefixSum T H i p U ≤ momentConst H c / p :=
  prefixSum_le hθ hγ hn hc0 hc1 hp0 hp i U hUL hLn

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 0 ≤ κ) (i : ι) (B : ℕ)
    (hΦ : ∀ U : Finset ι, (T.verts U).card + Fintype.card V ≤ B → prefixSum T H i p U ≤ κ)
    (k : ℕ) (U : Finset ι) (hU : (T.verts U).card + Fintype.card V * k ≤ B) :
    ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0) * (yCount T H i x : ℝ) ^ k)
      ≤ p ^ U.card * κ ^ k :=
  moment_le_of_prefixSum_le T H hp0 hκ i B hΦ k U hU

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) (i : ι) :
    ∑ x : ι → Bool, (prior T H hE q).mass x * (yCount T H i x : ℝ) ^ k
      ≤ (momentConst H c / q.p) ^ k :=
  prior_moment_le hE q hθ hγ hn hc0 hc1 hp k hk i

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) (i : ι) :
    (prior T H hE q).probOf (fun x => 2 * (momentConst H c / q.p) < yCount T H i x)
      ≤ (2 ^ k)⁻¹ :=
  prior_probOf_yCount_gt hE q hθ hγ hn hc0 hc1 hp k hk i

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    (negDist T H hE q).probOf (fun x => ∃ i, 2 * (momentConst H c / q.p) < yCount T H i x)
      ≤ n ^ 2 / 2 ^ k :=
  negDist_probOf_yCount_gt hE q hθ hγ hn hc0 hc1 hp k hk

/-! ## The interaction hypotheses -/

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (U : Finset W) (j : ι) :
    T.vertWeight U j ≤ 2 :=
  T.vertWeight_le_two U j

example {n : ℕ} (U : Finset (Fin n ⊕ Fin n)) (j : Fin n × Fin n) :
    (Host.square n).vertWeight U j = QuantumQueryProblems.FourCycle.Quadratic.vertWeight U j :=
  Host.square_vertWeight U j

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (U : Finset W) :
    ∑ j, T.vertWeight U j ≤ U.card * n :=
  T.sum_vertWeight_le U

example {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    (T : Host ι W n) (U : Finset W) (x : ι → Bool) :
    ∑ j, T.vertWeight U j * (if x j then 1 else 0) = ∑ w ∈ U, (T.degIn x w : ℝ) :=
  T.sum_vertWeight_mul_eq U x

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    {y : ℝ} {q : Density} {x : ι → Bool} (hx : Good T H y q x) (U : Finset W) :
    ∑ j, T.vertWeight U j * (if x j then 1 else 0) ≤ U.card * dThr n q :=
  sum_vertWeight_mul_le_of_good hx U

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    (negDist T H hE q).probOf (fun x => ¬ Good T H (2 * (momentConst H c / q.p)) q x)
      ≤ n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p)) :=
  negDist_probOf_not_good_le hE q hθ hγ hn hc0 hc1 hp k hk

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    QuantumQueryProblems.FourCycle.Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U)
      (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  interactionBound_vertWeight hE q hθ hγ hn hc0 hc1 hp hK k hk hU

example {n : ℕ} (A : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 2 ^ momentOrder A n ≤ ((n : ℝ) ^ A)⁻¹ / 2 :=
  sq_div_two_pow_momentOrder_le A hn

example {n : ℕ} (A : ℕ) (hn : 1 ≤ n) {q : Density}
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    2 * n * Real.exp (-(cTail * n * q.p)) ≤ ((n : ℝ) ^ A)⁻¹ / 2 :=
  two_mul_exp_le_of_log_le A hn hD

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) (q : Density) {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    QuantumQueryProblems.FourCycle.Quadratic.InteractionBound (subCB T H hE q) (T.vertWeight U)
      (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q) ((n : ℝ) ^ A)⁻¹
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  interactionBound_vertWeight_pow T hE q hθ hγ hn hc0 hc1 hp hK A hk hD hU
