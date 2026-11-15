import QuantumQueryProblems.WeldedTrees.Distributions
import QuantumQueryProblems.WeldedTrees.WordHybrid

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Transfer to a single-cycle weld

[WT26, Lemma 4.13]. An algorithm accepts with probability under `D_sing` at most
`2 p_{D_prod} + 32 n q²/N`, where `N = 2^n`. The bound does not divide by the probability that
the weld is a single cycle, which can be small.

**The coupling** ([WT26, proof of Lemma 4.13]). For a color `η`, the weld edges of color `η` form
a bijection from the leaves `L_η` of `T₁` whose parent color is not `η` to the corresponding
leaves `R_η` of `T₂`, with `m_η = |L_η|` and `N/2 ≤ m_η ≤ N` (`card_edgeSet_weld`). Here this
bijection is `u ↦ swapSide (σ_{wld,η} u)`. Let `h = (h_η)` be the weld of `σ' ∼ D_sing`.

One color at a time, the points of `L_η` are revealed in a uniformly random order, independent
of `h`. At each step, `r` points are still unrevealed. Reveal `u` and `y = h_η(u)`. With
probability `1 − 1/r`, set `z = y`. Otherwise, draw `z` from the correction distribution
`t(u, ·) = 1 − (r − 1) Pr[h_η(u) = · | revealed record]`, the probability taken given the record
before `(u, y)` is added. Then exchange the values of `φ_η` at `y` and `z`, where `φ_η` starts as
the identity on `R_η`. At the last step (`r = 1`) the only unrevealed value is `y`, so `z = y`
and nothing moves.

For `r ≥ 2` the correction distribution is nonnegative by the conditional marginal estimate
[WT26, (73)]: `Pr[h_η(u) = v | record] ≤ 1/(r − 1)`, a property of uniform single-cycle welds.
It sums to one in each argument. Then `z` is uniform on the unrevealed values, so
`g_η = φ_η ∘ h_η` is a uniform bijection, independent across colors. This is the weld of
`D_prod`.

A point is unrevealed at the step with `r` points left with probability `r/m_η`, and its value
under `φ_η` moves at that step with probability at most `2/r²` if `r ≥ 2` (never if `r = 1`).
Hence, for every fixed `h` and every point `x` [WT26, (74)],
`Pr[g_η(x) ≠ h_η(x) | h] ≤ (2/m_η) ∑_{r=2}^{m_η} 1/r ≤ 2n/m_η ≤ 4n/N`,
and the same bound holds for `g_η⁻¹` against `h_η⁻¹`.

The label permutation and the tree-class permutations are shared by `σ` and `σ'`. So
`F_σ(l, α)` and `F_σ'(l, α)` can differ only when `σ_label⁻¹(l)` is a leaf and `α` is one of its
weld colors. Conditioned on `σ'`, this happens with probability at most `4n/N`
(`exists_coupling_Dprod_Dsing`).

**The transfer.** The hybrid argument along this coupling (`avgWordSuccessProb_le_of_coupling`,
with `ε = 4n/N`) gives `p_{D_sing}(Acc) ≤ 2 p_{D_prod}(Acc) + 8 q² · 4n/N` (`lemma_4_13`). Its
disagreement hypothesis is conditioned on `σ' ∼ D_sing`, the distribution of the oracle on whose
run the hybrid's intermediate states depend. Conditioning on `σ ∼ D_prod` instead would fail:
for a weld that splits into many cycles, every single-cycle weld differs from it at many points.

**Scope.** [WT26] states `p_{D_sing}(A) = O(p_{D_prod}(A) + n q²/N)` for `q ≥ 1`. Here the
constants are explicit, every `q` is allowed (for `q = 0` the two probabilities are equal), and
so are every finite workspace, every output type and every acceptance predicate on outputs. The
predicate must not depend on the input. Downstream it is applied to the verifier of [WT26,
Algorithm 3.9], which runs the pathfinding algorithm and checks the output path with further
queries, not to the pathfinding algorithm itself.

## Main statements

* `exists_coupling_Dprod_Dsing`: a coupling of `D_prod` and `D_sing` in which every oracle value
  disagrees with probability at most `4n/2^n`, conditioned on the `D_sing` input.
* `lemma_4_13` [WT26, Lemma 4.13]: `p_{D_sing}(Acc) ≤ 2 p_{D_prod}(Acc) + 32 n q²/2^n`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

/-- **The coupling of `D_prod` and `D_sing`** [WT26, proof of Lemma 4.13]. The first coordinate
`σ` has law `D_prod` and the second `σ'` has law `D_sing`. For every `σ'`, every label `l` and
every color `α`, `Pr[F_σ(l, α) ≠ F_σ'(l, α) | σ'] ≤ 4n/2^n`, stated without division. -/
theorem exists_coupling_Dprod_Dsing (hn : 2 ≤ n) :
    ∃ π : FinDist (WTInput n ℓ × WTInput n ℓ), IsCoupling π (Dprod n ℓ) (Dsing n ℓ) ∧
      ∀ (σ' : WTInput n ℓ) (l : Label n) (α : Color),
        ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else π.mass (σ, σ')) ≤
          4 * (n : ℝ) / 2 ^ n * (Dsing n ℓ).mass σ' := by
  sorry

/-- **Lemma 4.13** [WT26]: for every algorithm on every finite workspace, every number of
queries `q` and every acceptance predicate `Acc` on outputs, the acceptance probability under
`D_sing` is at most twice the acceptance probability under `D_prod`, plus `32 n q²/2^n`. -/
theorem lemma_4_13 (hn : 2 ≤ n) (W : Type) [Fintype W] [DecidableEq W] {O : Type}
    (A : QAlg (Query n) (Word n) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun _ => Acc) ≤
      2 * avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun _ => Acc) +
        32 * (n : ℝ) * (q : ℝ) ^ 2 / 2 ^ n := by
  sorry

end QuantumQueryProblems.WeldedTrees
