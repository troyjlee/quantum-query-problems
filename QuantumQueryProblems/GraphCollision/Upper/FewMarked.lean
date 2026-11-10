import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Few marked vertices in a cover

[CGKLPZ26, Lemma 2.9]. `U` is a known vertex cover of the known graph `G` on `n` vertices. The
test accepts every positive input and rejects every negative input with `|M ∩ U| ≤ k`, each with
error `ε`, using

    fewMarkedBudget n k ε = ⌈10¹³ √n (1 + k)^{1/6} (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries (`exists_fewMarkedTest`).

Construction: the bipartite graph on the labels `V × Bool` whose side `A = V × {false}` is a copy
of all vertices and whose side `B = U × {true}` is a copy of the cover, with `(u, false)`
adjacent to `(v, true)` when `G.Adj u v` and `v ∈ U`. The input is copied, `x̃ (v, c) = x v`. A
collision of `G` has an endpoint in `U`, so it gives a collision of the copy, and conversely; and
`|M̃ ∩ B| = |M ∩ U|`. The bipartite test (`exists_bipartiteTest`, with `a = n` and `b = |U| ≤ n`)
runs on the copy, and `Realizes.reindex` charges each copied label one original query. Its budget
is at most `fewMarkedBudget`: `√n + √|U| + (n²|U|k)^{1/6} ≤ 3√n (1 + k)^{1/6}` and
`1 + ln(n + |U| + 1) ≤ 2 (1 + ln(n + 1))`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the few-marked test**:
`⌈10¹³ √n (1 + k)^{1/6} (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def fewMarkedBudget (n k : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 13 * Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **Few marked vertices in a cover** [CGKLPZ26, Lemma 2.9]: if `U` covers every edge of `G`,
one algorithm with `fewMarkedBudget n k ε` queries accepts every positive input and rejects
every negative input with `|M ∩ U| ≤ k`, each with probability at least `1 − ε`. -/
theorem exists_fewMarkedTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (fewMarkedBudget (Fintype.card V) k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (U ∩ marked x).card ≤ k)
        ε := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
