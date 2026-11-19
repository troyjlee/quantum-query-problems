import QuantumQueryProblems.MinimumCut.Lower.Main
import QuantumQueryComplexity.Quantum.AddSimulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 29 and Corollary 31 for the paper's oracles

[AL, Section 2.3] query a weighted graph through oracles that add the answer into the answer
register. The adjacency matrix oracle XORs the weight, `|{u, v}⟩|b⟩ ↦ |{u, v}⟩|b ⊕ w(u, v)⟩`.
The adjacency array oracle acts on the valid slots `(v, i)`, `i ∈ [deg v]`, by
`|(v, i)⟩|x⟩|b⟩ ↦ |(v, i)⟩|x + σ(f_v(i)) mod N⟩|b ⊕ w(v, f_v(i))⟩`, where `N` is the number of
vertices and `σ` is a bijection from the vertices onto `{0, …, N − 1}` (the paper calls it `τ`;
here `τ` is the weight of the hard graphs). Both are the library's additive oracle
`QuantumQueryComplexity.addOracleMat` over a finite abelian group `H`: on the reading
`matrixRead bin` with `H = Fin M → ZMod 2`, and on `orderedSlotRead enc G d` or
`slotRead enc G nb d` with `H = ZMod N × (Fin M → ZMod 2)` and
`enc u w = (ZMod.finEquiv N u, bin w)` (`Oracle.lean`). The hard graphs have
`N = 7 * blockSize n` vertices.

The per-algorithm bounds below hold for every finite abelian group `H` and every encoding; for an
encoding that loses the graph, no algorithm meets their hypothesis. The two query-complexity
forms assume that the reading determines the graph (`henc` and `hd` for arrays, `hbin` for
matrices); without that, `addQQueryOn` can be `sInf ∅ = 0`.

The library simulates one additive query by two native queries with the same output distribution
(`QuantumQueryComplexity.AddComputesWithErrorOn.simAddAlg`,
`QuantumQueryComplexity.AddSolvesWithErrorOn.simAddAlg`), so the native bounds of `Main.lean`
hold for the paper's oracles with the constants doubled:

* Theorem 29 (the paper's array oracle on the ordered adjacency array): `n√(nτ)/500` queries for
  the value and for a minimum-cut shore, and `n√(nτ/α)/2000` for the edges of an `α`-approximate
  minimum cut (`theorem_29_*_add`). They hold for every public degree function `d`, in particular
  for the degrees of `G_M`, which do not depend on `M` (`deg_hardGraph_eq`): each slot reads at
  most one entry of `M` (`isLocal_orderedSlotRead`).
* Corollary 31, adjacency arrays: the same bounds for algorithms correct for every valid neighbour
  table (`corollary_31_array_*_add`).
* The adjacency matrix (the paper's XOR oracle): the same bounds directly
  (`matrix_*_lower_add`), and explicit forms of Corollary 31's `/log n` bounds with
  `L(n) = 1 + ln(n + 1)` (`corollary_31_matrix_*_add`).
* Additive query complexity of the value in both models, when the reading determines the graph
  (`theorem_29_value_qQuery_add`, `matrix_value_qQuery_add`).

The library's additive model is at least as strong as the paper's model. Its answer register
`Option H` has a blank state that the oracle fixes, and its index register has an idle state. An
algorithm of the paper's model is one that uses neither.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open QuantumQueryComplexity

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The paper's ordered array reading of `G_M` is local**: each slot reads at most one entry
of `M`, for every encoding `enc` and every degree function `d`. -/
theorem isLocal_orderedSlotRead {b τ : ℕ} (hb : 0 < b) (hτ : 1 ≤ τ)
    (enc : Fin (7 * b) → ℚ → H) (d : Fin (7 * b) → ℕ) :
    IsLocal fun M : Fin b × Fin b → Bool => orderedSlotRead enc (hardGraph b τ M) d := by
  sorry

variable {n τ : ℕ}

/-! ## Theorem 29: the paper's array oracle on the ordered adjacency array -/

/-- **Theorem 29, part 1, the paper's array oracle** [AL]: for `1 ≤ τ < n`, computing the minimum
cut value of the hard graphs `G_M` (`|M| = bτ/4 ± 1`) with error at most `1/3` takes
`n√(nτ)/500` additive queries. -/
theorem theorem_29_value_add (hτ : 1 ≤ τ) (hτn : τ < n) (enc : Fin (7 * blockSize n) → ℚ → H)
    (d : Fin (7 * blockSize n) → ℕ) (A : QAlg (ArraySlot (7 * blockSize n) d) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **Theorem 29, part 2, the paper's array oracle** [AL]: for `1 ≤ τ < n`, returning a
minimum-cut shore (either orientation) of the hard graphs with error at most `1/3` takes
`n√(nτ)/500` additive queries. -/
theorem theorem_29_shore_add (hτ : 1 ≤ τ) (hτn : τ < n) (enc : Fin (7 * blockSize n) → ℚ → H)
    (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **Theorem 29, part 3, the paper's array oracle** [AL]: for `1 ≤ τ < n`, `α ≥ 1` and
`nτ ≥ 16α`, listing the edges of an `α`-approximate minimum cut of the hard graphs
(`|M| = ⌊bτ/(4α)⌋ − 1`) with error at most `1/3` takes `n√(nτ/α)/2000` additive queries. -/
theorem theorem_29_edges_add (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Sym2 (Fin (7 * blockSize n)))) W)
    (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q := by
  sorry

/-- **Theorem 29, part 1, the paper's array oracle, query complexity**: the additive
`Q_{1/3} ≥ n√(nτ)/500` for the minimum cut value of the hard graphs, when the encoding names the
neighbour (`enc u w = enc u' w'` forces `u = u'`) and every filled slot is a valid one. -/
theorem theorem_29_value_qQuery_add (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (henc : ∀ u u' w w', enc u w = enc u' w' → u = u')
    (d : Fin (7 * blockSize n) → ℕ) (hd : ∀ M v, (hardGraph (blockSize n) τ M).deg v ≤ d v) :
    (n : ℝ) * √(n * τ) / 500 ≤
      addQQueryOn
        (fun M : CountPromise (blockSize n) τ =>
          orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) := by
  sorry

/-! ## Corollary 31: the paper's array oracle on every valid neighbour table -/

/-- **Corollary 31, part 1, the paper's array oracle** [AL]: computing the minimum cut value of
the hard graphs for every valid neighbour table takes `n√(nτ)/500` additive queries. -/
theorem corollary_31_array_value_add (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H ℚ W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddComputesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **Corollary 31, part 2, the paper's array oracle** [AL]: returning a minimum-cut shore of the
hard graphs for every valid neighbour table takes `n√(nτ)/500` additive queries. -/
theorem corollary_31_array_shore_add (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddSolvesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **Corollary 31, part 3, the paper's array oracle** [AL]: for `α ≥ 1` and `nτ ≥ 16α`, listing
the edges of an `α`-approximate minimum cut of the hard graphs for every valid neighbour table
takes `n√(nτ/α)/2000` additive queries. -/
theorem corollary_31_array_edges_add (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Sym2 (Fin (7 * blockSize n)))) W)
    (q : ℕ)
    (hA : ∀ nb : ApproxPromise (blockSize n) τ α → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddSolvesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q := by
  sorry

/-! ## The paper's adjacency matrix oracle -/

/-- **The value with the paper's matrix oracle**: computing the minimum cut value of the hard
graphs takes `n√(nτ)/500` additive queries, without the `log n` of Corollary 31 (the paper's
Theorem 3 states this log-free order for the value). -/
theorem matrix_value_lower_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **A shore with the paper's matrix oracle**: returning a minimum-cut shore of the hard graphs
takes `n√(nτ)/500` additive queries. -/
theorem matrix_shore_lower_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  sorry

/-- **Approximate cut edges with the paper's matrix oracle**: for `α ≥ 1` and `nτ ≥ 16α`, listing
the edges of an `α`-approximate minimum cut of the hard graphs takes `n√(nτ/α)/2000` additive
queries. -/
theorem matrix_edges_lower_add (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q := by
  sorry

/-- **The value with the paper's matrix oracle, query complexity**: the additive
`Q_{1/3} ≥ n√(nτ)/500` when the encoding tells weight `0` from weight `τ`. -/
theorem matrix_value_qQuery_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (hbin : bin 0 ≠ bin τ) :
    (n : ℝ) * √(n * τ) / 500 ≤
      addQQueryOn
        (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) := by
  sorry

/-- **Corollary 31, part 1, the paper's matrix oracle, explicit** [AL]: `n√(nτ)/(500 L(n))`
additive queries, with `L(n) = 1 + ln(n + 1)`, which gives the paper's `Ω(n^{3/2}√τ / log n)`
(the constant and `L` are this formalization's); implied by `matrix_value_lower_add`. -/
theorem corollary_31_matrix_value_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

/-- **Corollary 31, part 2, the paper's matrix oracle, explicit** [AL]: `n√(nτ)/(500 L(n))`
additive queries, which gives the paper's `Ω(n^{3/2}√τ / log n)`; implied by
`matrix_shore_lower_add`. -/
theorem corollary_31_matrix_shore_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

/-- **Corollary 31, part 3, the paper's matrix oracle, explicit** [AL]: `n√(nτ/α)/(2000 L(n))`
additive queries for every `α ≥ 1` with `16α ≤ nτ`, which gives the paper's
`Ω(n^{3/2}√τ / log n)` for each constant `α > 1`; implied by `matrix_edges_lower_add`. -/
theorem corollary_31_matrix_edges_add (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / (2000 * (1 + Real.log (n + 1))) ≤ q := by
  sorry

end QuantumQueryProblems.MinimumCut.Lower
