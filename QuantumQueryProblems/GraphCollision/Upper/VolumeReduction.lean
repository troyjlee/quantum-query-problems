import QuantumQueryProblems.GraphCollision.Upper.PieceReduction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Iterated volume reduction: the low-degree algorithm

[CGKLPZ26, Lemma 4.8 and Algorithm 10]. For a known bipartite graph with disjoint sides on
`n = |V|` vertices and maximum degree at most `d`, one algorithm with

    lowDegBudget n d ε = ⌈10³² · min(√(nd), T) · (1 + ln(n + 1))²⁰ · (1 + ln(1/ε))⌉,
    T = max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3}),

queries on every execution decides graph collision with error `ε` (`exists_lowDegree`).

Algorithm 10, with `L = 1 + ln(n + 1)`, `t = 64 L³ T` (the paper's `K log^{10}(2n) T`; three
powers of the logarithm suffice here) and, for `d > n`, `d` replaced by `n`:
1. if `t ≥ √(nd)`, run the cover test (Lemma 2.7) with cover `A` and bound `nd`;
2. otherwise let `s = (nd)^{3/2}/t³` and `ℓ = nd`; while `ℓ > t²` (at most `⌈log₂ n⌉ + 1`
   rounds): partition the current edge list (Lemma C.2, `j ≤ partCount n` pieces, `γ = partGamma
   n`); test each piece with at most `t²` edges by the cover test (cover `A`, bound its edge count)
   and discard it; run Algorithm 9 (`exists_reduceVolume`) on every other piece, with sides its
   `pieceSide`s of sizes `a`, `b`, degree bounds its attained maxima, and
   `p = min(1, γℓ/m)`, `τ_A = ℓ/(32 j a)`, `τ_B = ℓ/(32 j b)`, `δ = c ℓ t²/(j² γ² a b)`,
   `θ_A = a √p/t`, `θ_B = b √p/t`, `s_A = s √(b/a)`, `s_B = s √(a/b)`, `c = 1/2000`; keep the
   union of the retained edge lists and halve `ℓ`;
3. run the cover test with cover `A` and bound `⌊t²⌋`.
Every call has error `ε/N`, `N` a fixed bound on the number of calls. The number of rounds, `N`
and each round's padded cost are fixed from known data, so the budget holds on every execution,
including those on which the marked-volume invariant below fails.

Proof. Empty vertex types, edgeless graphs, `d = 0` and `ε ≥ 1` are handled first; otherwise `d`
is clamped to `n`. On a good negative execution the current marked volume stays at most `ℓ`: by
`piece_bounds` on the original active side sets each large piece has `|M ∩ pieceSide| ≤ a p` and
`≤ b p`; Lemma 4.7 retains at most `ℓ/(16 j) + 4 √(26 c/γ) ℓ/j ≤ ℓ/(4 j)` per piece (`γ ≥ 8`, and
`4 √(26/16000) ≤ 0.162 < 3/16`); the retained lists are disjoint, so the next volume is at most
`ℓ/4`. The preconditions `v_A, v_B ≤ δ²` follow from `v_A/δ² ≤ 2 j⁴ γ⁵ n⁶ d²/(c² t^{11})` and
`T^{11} ≥ n^{13/2} d^{3/2} ≥ n⁶ d²`. Each piece costs `O(t · polylog n)`: sampling `√n + t`;
extraction `√(m/s_A) ≤ t`, `√m s^{-1/3} ≤ t`, `√(m d_A/δ) ≤ j γ n^{3/2} d/(2 √c t²) ≤ t`;
estimation (sharp) `a √p v_A/δ² ≤ j⁴ γ⁶ s n⁵/(16 c² t⁷)` with `s n⁵/t⁷ = n^{13/2} d^{3/2}/t^{10}
≤ t`; the cover test `√n + √b_out` with `b_out ≤ 212992 c t² < 121 t²`. (Sampling and the cover
test use the ambient size `n`; `√n ≤ t` absorbs it.) None of these cost and precondition bounds
uses the marked-volume invariant. On positive inputs every deleted collision is covered by a
preceding test, so a collision is reported or survives; a union bound over the calls gives
error `ε`.

**Changes from the paper.** The polylogarithmic slack in `t` is `64 (1 + ln(n + 1))³` instead
of `K log^{10}(2n)`, and `c = 1/2000`; both are internal to the algorithm. No timeout and no
`d ≤ n` hypothesis are needed (for `d > n` the algorithm uses `d = n`, and the budget is monotone
in `d`). Constants: `10³²` and `(1 + ln(n + 1))²⁰`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The low-degree budget** for `n` vertices, maximum degree `d` and error `ε`:
`⌈10³² · min(√(nd), max(n^{13/22} d^{3/22}, n^{1/2} d^{1/3})) · (1 + ln(n + 1))²⁰ · (1 + ln(1/ε))⌉`.
-/
noncomputable def lowDegBudget (n d : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 32 * min (Real.sqrt (n * d))
      (max ((n : ℝ) ^ ((13 : ℝ) / 22) * (d : ℝ) ^ ((3 : ℝ) / 22))
        (Real.sqrt n * (d : ℝ) ^ ((1 : ℝ) / 3))) *
      (1 + Real.log (n + 1)) ^ 20 * (1 + Real.log (1 / ε))⌉₊

/-- **Iterated volume reduction** [CGKLPZ26, Lemma 4.8 and Algorithm 10]: for a known bipartite
graph with disjoint sides `A`, `B` and maximum degree at most `d`, one algorithm with
`lowDegBudget n d ε` queries accepts every positive input and rejects every negative input, each
with probability at least `1 − ε`. -/
theorem exists_lowDegree (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (lowDegBudget (Fintype.card V) d ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
