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

The per-algorithm bounds below hold for every finite abelian group `H` and every encoding. The
two query-complexity forms assume that the reading determines the graph (`henc` and `hd` for
arrays, `hbin` for matrices). That suffices, though it is not necessary, for some algorithm to
succeed; when none succeeds, as for a constant encoding, `addQQueryOn` is `sInf ∅ = 0`.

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

/-- The answer of a filled ordered-array slot over the alphabet `Fin N → H`: the code of the
weight evaluated at the neighbour; `0` otherwise. -/
private def slotAnswer {N : ℕ} : ArrayAnswer N (Fin N → H) → H
  | .inr (some (u, c)) => c u
  | _ => 0

/-- **The paper's ordered array reading of `G_M` is local**: each slot reads at most one entry
of `M`, for every encoding `enc` and every degree function `d`. -/
theorem isLocal_orderedSlotRead {b τ : ℕ} (hb : 0 < b) (hτ : 1 ≤ τ)
    (enc : Fin (7 * b) → ℚ → H) (d : Fin (7 * b) → ℕ) :
    IsLocal fun M : Fin b × Fin b → Bool => orderedSlotRead enc (hardGraph b τ M) d := by
  rintro ⟨⟨v, i⟩, hi⟩
  obtain ⟨u, g, hg⟩ := isLocal_orderedRead (C := Fin (7 * b) → H) hb hτ
    (fun w u => enc u w) (.inr (v, i))
  refine ⟨u, fun c => slotAnswer (g c), fun M => ?_⟩
  have hgM := hg M
  simp only at hgM ⊢
  rw [← hgM]
  simp only [orderedSlotRead, slotRead, orderedRead, arrayRead]
  cases sortedTable (hardGraph b τ M) v i <;> rfl

variable {n τ : ℕ}

/-! ## Native bounds for the slot readings -/

private lemma value_mono {n b τ : ℕ} (h : n ≤ b) :
    (n : ℝ) * √(n * τ) / 250 ≤ (b : ℝ) * √(b * τ) / 250 := by
  have h' : (n : ℝ) ≤ b := by exact_mod_cast h
  gcongr

private lemma edges_mono {n b τ : ℕ} {α : ℝ} (hα : 0 < α) (h : n ≤ b) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ (b : ℝ) * √(b * τ / α) / 1000 := by
  have h' : (n : ℝ) ≤ b := by exact_mod_cast h
  gcongr

/-- The value with the native oracle on the ordered slot reading: `n√(nτ)/250`. -/
private lemma slot_value (hτ : 1 ≤ τ) (hτn : τ < n) (enc : Fin (7 * blockSize n) → ℚ → H)
    (d : Fin (7 * blockSize n) → ℕ) (A : QAlg (ArraySlot (7 * blockSize n) d) H ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (value_lower_of_isLocal
    (enc := fun M => orderedSlotRead enc (hardGraph (blockSize n) τ M) d) h3 hτ (by omega)
    (isLocal_orderedSlotRead (by omega) hτ enc d) A q hA)

/-- A minimum-cut shore with the native oracle on the ordered slot reading: `n√(nτ)/250`. -/
private lemma slot_shore (hτ : 1 ≤ τ) (hτn : τ < n) (enc : Fin (7 * blockSize n) → ℚ → H)
    (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (shore_lower_of_isLocal
    (enc := fun M => orderedSlotRead enc (hardGraph (blockSize n) τ M) d) h3 hτ (by omega)
    (isLocal_orderedSlotRead (by omega) hτ enc d) A q hA)

/-- Approximate cut edges with the native oracle on the ordered slot reading: `n√(nτ/α)/1000`. -/
private lemma slot_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg (ArraySlot (7 * blockSize n) d) H (Finset (Sym2 (Fin (7 * blockSize n)))) W)
    (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  have hnb : (n : ℝ) * τ ≤ blockSize n * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg τ)
  exact (edges_mono (by linarith) h1).trans (edges_lower_of_isLocal
    (enc := fun M => orderedSlotRead enc (hardGraph (blockSize n) τ M) d) h3 hτ (by omega) hα
    (hαn.trans hnb) (isLocal_orderedSlotRead (by omega) hτ enc d) A q hA)

/-- Equal ordered slot readings of two hard graphs have equal sorted tables, when the encoding
names the neighbour and the slots cover the degrees (which do not depend on `M`). -/
private lemma sortedTable_eq_of_orderedSlotRead {b : ℕ} (hτ : 1 ≤ τ) {enc : Fin (7 * b) → ℚ → H}
    (henc : ∀ u u' w w', enc u w = enc u' w' → u = u') {d : Fin (7 * b) → ℕ}
    {M M' : Fin b × Fin b → Bool} (hd : ∀ v, (hardGraph b τ M).deg v ≤ d v)
    (h : orderedSlotRead enc (hardGraph b τ M) d = orderedSlotRead enc (hardGraph b τ M') d) :
    sortedTable (hardGraph b τ M) = sortedTable (hardGraph b τ M') := by
  funext v i
  have hdeg : ((hardGraph b τ M).nbrs v).card = ((hardGraph b τ M').nbrs v).card :=
    deg_hardGraph_eq hτ M M' v
  by_cases hi : (i : ℕ) < ((hardGraph b τ M).nbrs v).card
  · have hi' : (i : ℕ) < ((hardGraph b τ M').nbrs v).card := hdeg ▸ hi
    have h1 := congrFun h ⟨(v, i), lt_of_lt_of_le hi (hd v)⟩
    simp only [orderedSlotRead, slotRead, sortedTable] at h1 ⊢
    rw [dite_eq_left hi, dite_eq_left hi'] at h1 ⊢
    exact congrArg some (henc _ _ _ _ h1)
  · have hi' : ¬ (i : ℕ) < ((hardGraph b τ M').nbrs v).card := hdeg ▸ hi
    simp only [sortedTable]
    rw [dite_eq_right hi, dite_eq_right hi']

/-- **The ordered slot reading determines `M`**, when the encoding names the neighbour and the
slots cover the degrees. -/
private lemma eq_of_orderedSlotRead {b : ℕ} (hτ : 1 ≤ τ) {enc : Fin (7 * b) → ℚ → H}
    (henc : ∀ u u' w w', enc u w = enc u' w' → u = u') {d : Fin (7 * b) → ℕ}
    {M M' : Fin b × Fin b → Bool} (hd : ∀ v, (hardGraph b τ M).deg v ≤ d v)
    (h : orderedSlotRead enc (hardGraph b τ M) d = orderedSlotRead enc (hardGraph b τ M') d) :
    M = M' := by
  have hs := sortedTable_eq_of_orderedSlotRead hτ henc hd h
  refine eq_of_orderedRead (code := fun _ : ℚ => ()) (τ := τ) ?_
  funext x
  rcases x with v | ⟨v, i⟩
  · simp only [orderedRead, arrayRead]
    rw [show degAnswer (hardGraph b τ M) v = degAnswer (hardGraph b τ M') v from
      Fin.ext (deg_hardGraph_eq hτ M M' v)]
  · simp only [orderedRead, arrayRead, hs]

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
  have h := slot_value hτ hτn enc d _ _ hA.simAddAlg
  push_cast at h
  linarith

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
  have h := slot_shore hτ hτn enc d _ _ hA.simAddAlg
  push_cast at h
  linarith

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
  have h := slot_edges hτ hτn hα hαn enc d _ _ hA.simAddAlg
  push_cast at h
  linarith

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
  have h1 : (n : ℝ) * √(n * τ) / 250 ≤ (qQueryOn
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) := by
    refine le_qQueryOn_real (queryCounts_nonempty (fun M M' h => ?_) (by norm_num))
      fun q W _ _ A hA => slot_value hτ hτn enc d A q hA
    rw [Subtype.ext (eq_of_orderedSlotRead (by omega) henc (hd M.1) h)]
  have h2 : (qQueryOn
      (fun M : CountPromise (blockSize n) τ =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) ≤
      2 * (addQQueryOn
        (fun M : CountPromise (blockSize n) τ =>
          orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) := by
    exact_mod_cast qQueryOn_le_two_mul_addQQueryOn
  linarith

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
  exact theorem_29_value_add hτ hτn enc d A q (hA _ fun M => (isSortedTable_sortedTable _).1)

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
  exact theorem_29_shore_add hτ hτn enc d A q (hA _ fun M => (isSortedTable_sortedTable _).1)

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
  exact theorem_29_edges_add hτ hτn hα hαn enc d A q
    (hA _ fun M => (isSortedTable_sortedTable _).1)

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
  have h := matrix_value_lower hτ hτn bin _ _ hA.simAddAlg
  push_cast at h
  linarith

/-- **A shore with the paper's matrix oracle**: returning a minimum-cut shore of the hard graphs
takes `n√(nτ)/500` additive queries. -/
theorem matrix_shore_lower_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q := by
  have h := matrix_shore_lower hτ hτn bin _ _ hA.simAddAlg
  push_cast at h
  linarith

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
  have h := matrix_edges_lower hτ hτn hα hαn bin _ _ hA.simAddAlg
  push_cast at h
  linarith

/-- **The value with the paper's matrix oracle, query complexity**: the additive
`Q_{1/3} ≥ n√(nτ)/500` when the encoding tells weight `0` from weight `τ`. -/
theorem matrix_value_qQuery_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (hbin : bin 0 ≠ bin τ) :
    (n : ℝ) * √(n * τ) / 500 ≤
      addQQueryOn
        (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) := by
  have h1 : (n : ℝ) * √(n * τ) / 250 ≤ (qQueryOn
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) :=
    matrix_value_qQuery hτ hτn bin hbin
  have h2 : (qQueryOn
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) ≤
      2 * (addQQueryOn
        (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) : ℝ) := by
    exact_mod_cast qQueryOn_le_two_mul_addQQueryOn
  linarith

/-- **Corollary 31, part 1, the paper's matrix oracle, explicit** [AL]: `n√(nτ)/(500 L(n))`
additive queries, with `L(n) = 1 + ln(n + 1)`, which gives the paper's `Ω(n^{3/2}√τ / log n)`
(the constant and `L` are this formalization's); implied by `matrix_value_lower_add`. -/
theorem corollary_31_matrix_value_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q := by
  refine le_trans ?_ (matrix_value_lower_add hτ hτn bin A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

/-- **Corollary 31, part 2, the paper's matrix oracle, explicit** [AL]: `n√(nτ)/(500 L(n))`
additive queries, which gives the paper's `Ω(n^{3/2}√τ / log n)`; implied by
`matrix_shore_lower_add`. -/
theorem corollary_31_matrix_shore_add (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q := by
  refine le_trans ?_ (matrix_shore_lower_add hτ hτn bin A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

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
  refine le_trans ?_ (matrix_edges_lower_add hτ hτn hα hαn bin A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

end QuantumQueryProblems.MinimumCut.Lower
