import QuantumQueryComplexity.Quantum.Amplitude.LabelSearch
import QuantumQueryComplexity.Quantum.Program
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Marked-neighbourhood sampling

[CGKLPZ26, Lemma 4.1 and Algorithm 5]. The known graph `G` on `n` vertices, a known source set
`S` of size `a`, a threshold `θ > 0` and a **declared count bound** `R`. The routine either
reports a collision (`none`) or returns a vertex set `D`, and the residual graph is
`isolate G D`: `G` with every edge at `D` deleted (`exists_sampleNbr`). Using

    sampleNbrBudget n a R θ ε = ⌈10⁵ (√n + √(aR)/θ) (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries on every execution:
* a reported collision is always real;
* on a positive input, a collision is reported or survives in the residual graph, except with
  probability `ε`;
* if `|M ∩ S| ≤ R`, then, except with probability `ε`, a collision is reported or every vertex has
  at most `θ` marked neighbours in `S` in the residual graph (`NbrBounded`).

Construction (for `ε < 1`, each step with error `ε/3`):
1. estimate `r = |M ∩ S|` by `r̂` (`exists_count`);
2. if `r̂ = 0` or `r̂ > 2R`, return `D = ∅`;
3. take `s = ⌈(2r̂/θ) ln(3n/ε)⌉` independent uniform marked samples `Z` from `S`
   (`exists_sample`); if sampling fails, return `D = ∅`;
4. search `N_G(Z)` for a marked vertex (`exists_count` on `N_G(Z)`); report a collision if the
   estimate is nonzero;
5. otherwise return `D = N_G(Z)`.

A vertex with more than `θ` marked neighbours in `S` is missed by every sample with probability
at most `(1 − θ/(2r̂))^s ≤ ε/(3n)` when `r ≤ 2r̂`; a union bound over the vertices gives the
neighbour bound. A deleted collision has a marked endpoint in `N_G(Z)`, so the search reports it.
A reported collision is real: the samples are marked, and the search estimate is surely `0`
when `N_G(Z)` has no marked vertex.

**Change from the paper.** The paper's cost bound `Õ(√n + √(ar)/θ)` holds conditionally on a good
count estimate, and its callers enforce a global cutoff. Here the caller declares a bound `R`
on `r` (both callers have one: Algorithm 6's invariant, and the count bound of Lemma 4.4), and
an estimate above `2R` returns `D = ∅`. A good estimate is at most `2r ≤ 2R`, so this changes
nothing on a good execution, and the budget is a worst-case bound on **every** execution.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Isolating a vertex set**: `G` with every edge that has an endpoint in `D` deleted. The
vertex labels and the marks are unchanged. -/
def isolate (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ D ∧ v ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    DecidableRel (isolate G D).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ D ∧ v ∉ D))

/-- **The marked neighbours in `S`** of `u`: `N_G(u) ∩ S ∩ M`. -/
def markedNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) (u : V) :
    Finset V :=
  G.neighborFinset u ∩ (S ∩ marked x)

/-- **Every vertex has at most `θ` marked neighbours in `S`.** -/
def NbrBounded (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) (θ : ℝ) :
    Prop :=
  ∀ u, ((markedNbrs G S x u).card : ℝ) ≤ θ

/-- **The sampling budget** for `n` vertices, a source of size `a`, a declared count bound `R`,
threshold `θ` and error `ε`: `⌈10⁵ (√n + √(aR)/θ) (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def sampleNbrBudget (n a : ℕ) (R θ ε : ℝ) : ℕ :=
  ⌈10 ^ 5 * (Real.sqrt n + Real.sqrt (a * R) / θ) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

open Classical in
/-- **Marked-neighbourhood sampling** [CGKLPZ26, Lemma 4.1 and Algorithm 5]: `none` reports a
collision, `some D` returns the residual graph `isolate G D`. With the fixed budget
`sampleNbrBudget n |S| R θ ε`: a reported collision is real; on a positive input a collision is
reported or survives, except with probability `ε`; and if `|M ∩ S| ≤ R`, then, except with
probability `ε`, a collision is reported or every vertex has at most `θ` marked neighbours in `S`
in the residual graph. -/
theorem exists_sampleNbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (R : ℝ)
    {θ ε : ℝ} (hθ : 0 < θ) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (sampleNbrBudget (Fintype.card V) S.card R θ ε) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((S ∩ marked x).card : ℝ) ≤ R →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) S x θ then P x (some D) else 0 := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
