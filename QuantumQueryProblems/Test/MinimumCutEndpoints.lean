import QuantumQueryProblems.MinimumCut

/-!
# Endpoint statements of the minimum-cut bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutEndpoints.lean

The endpoints of [AL, Theorem 27, Lemma 28, Theorem 29 and Corollary 31] are restated here in
full, with every hypothesis and constant written out and the promises expanded, and each
restatement is proved by the theorem it restates. A change that weakens an endpoint, or changes
what it says, breaks this file. A further section restates the same endpoints for the paper's
additive oracles; the remaining sections restate the upper-bound results so far: Lemma 2, the
structural lemma; bounded enumeration (Theorem 11), Proposition 14 and the subroutines of Lemma
18; and, for the cut sparsifier, cut projections, the canonical forest packing, one sampling
round, insertion and filtering, learning the packing and its lower bound on tables, and the
composed sparsifier on a table of slots with its adjacency matrix and adjacency array forms and
their constant-accuracy (U3) instances; and Theorem 17 (the corrected template of Algorithm 6)
and Theorem 19 in both models, with the cut edges and the read-all caps, in the native oracle and
in the paper's additive oracles, and its budgets bounded by closed polylogarithmic forms, with
Theorem 19 restated through them.

Every lower bound holds for every finite workspace `W`, every algorithm `A` on it and every query
count `q`, in the native value oracle or (`PaperOracles`) the paper's additive oracles; the
upper-bound section instead gives one algorithm, in the native value oracle. The hard family
(`hardGraph`, with block size `blockSize n`) is fixed before the algorithm.
`ComputesWithErrorOn A q read f (1/3)` says that after `q` queries to the library's value oracle
on the input `read x`, `A` announces `f x` with probability at least `2/3`, for every promise
input `x`; `SolvesWithErrorOn A q read Good (1/3)` says that `A` announces an output `o` with
`Good x o` with probability at least `2/3`. Weights are read through an arbitrary code
`code : ℚ → C` into a finite alphabet, one query per weight.
-/

open Finset QuantumQueryComplexity QuantumQueryProblems.MinimumCut
  QuantumQueryProblems.MinimumCut.Lower

/-! ## Theorem 27 and Lemma 28 -/

/-- **Theorem 27**: deciding `|x| = k + 1` versus `|x| = k − 1` on `N` bits, `1 ≤ k`,
`2k + 1 ≤ N`, takes `√(Nk)/102` queries. -/
example {U : Type} [Fintype U] [DecidableEq U] {k : ℕ} (hk : 1 ≤ k)
    (hN : 2 * k + 1 ≤ Fintype.card U) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg U Bool Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun x : {x : U → Bool // (univ.filter fun u => x u = true).card = k + 1 ∨
        (univ.filter fun u => x u = true).card = k - 1} => x.1)
      (fun x => decide ((univ.filter fun u => x.1 u = true).card = k + 1)) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 102 ≤ q :=
  theorem_27 hk hN A q hA

/-- **Lemma 28**: outputting the support of an input of weight `k` on `N` bits, `1 ≤ k ≤ N/2`,
takes `√(Nk)/278` queries. -/
example {U : Type} [Fintype U] [DecidableEq U] {k : ℕ} (hk : 1 ≤ k)
    (hkN : 2 * k ≤ Fintype.card U) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg U Bool (Finset U) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun x : {x : U → Bool // (univ.filter fun u => x u = true).card = k} => x.1)
      (fun x => univ.filter fun u => x.1 u = true) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 278 ≤ q :=
  lemma_28 hk hkN A q hA

/-! ## The hard family -/

/-- The block size is the least multiple of `4` that is at least `n`. -/
example (n : ℕ) : n ≤ blockSize n ∧ blockSize n < n + 4 ∧ 4 ∣ blockSize n :=
  blockSize_spec n

/-- **The hard family of Theorem 29**: `7b` vertices with `7n ≤ 7b < 7n + 28`, at least `6n²`
edges, weights `0`, `1` or `τ`. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) :
    7 * n ≤ 7 * blockSize n ∧ 7 * blockSize n < 7 * n + 28 ∧
      (∀ M, 6 * n ^ 2 ≤ (hardGraph (blockSize n) τ M).edges.card) ∧
      ∀ M u v, hardW (blockSize n) τ M u v = 0 ∨ hardW (blockSize n) τ M u v = 1 ∨
        hardW (blockSize n) τ M u v = τ :=
  theorem_29_family hτ hτn

/-! ## Theorem 29: ordered adjacency arrays -/

/-- **Theorem 29, part 1**: the minimum cut value, `n√(nτ)/250` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  theorem_29_value hτ hτn code A q hA

/-- **Theorem 29, part 2**: a minimum-cut shore, `n√(nτ)/250` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  theorem_29_shore hτ hτn code A q hA

/-- **Theorem 29, part 3**: the edges of an `α`-approximate minimum cut, `α ≥ 1`, `nτ ≥ 16α`,
`n√(nτ/α)/1000` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q :=
  theorem_29_edges hτ hτn hα hαn code A q hA

/-- **Theorem 29, part 1**, query complexity of the value function. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) :
    (n : ℝ) * √(n * τ) / 250 ≤
      qQueryOn
        (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
          hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
          orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) :=
  theorem_29_value_qQuery hτ hτn code

/-! ## Corollary 31: adjacency arrays, for every valid neighbour table -/

/-- **Corollary 31, part 1, adjacency arrays.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} →
          NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      ComputesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  corollary_31_array_value hτ hτn code A q hA

/-- **Corollary 31, part 2, adjacency arrays.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} →
          NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  corollary_31_array_shore hτ hτn code A q hA

/-- **Corollary 31, part 3, adjacency arrays.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q :=
  corollary_31_array_edges hτ hτn hα hαn code A q hA

/-! ## The adjacency matrix -/

/-- **The value, adjacency matrix**: `n√(nτ)/250` queries, no `log n` loss. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  matrix_value_lower hτ hτn code A q hA

/-- **A shore, adjacency matrix**: `n√(nτ)/250` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q :=
  matrix_shore_lower hτ hτn code A q hA

/-- **Approximate cut edges, adjacency matrix**: `n√(nτ/α)/1000` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q :=
  matrix_edges_lower hτ hτn hα hαn code A q hA

/-- **The value, adjacency matrix, query complexity**, when the code tells `0` from `τ`. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) (hcode : code 0 ≠ code τ) :
    (n : ℝ) * √(n * τ) / 250 ≤
      qQueryOn
        (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
          hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
          matrixRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) :=
  matrix_value_qQuery hτ hτn code hcode

/-- **Corollary 31, part 1, adjacency matrix, explicit**: `n√(nτ)/(250 L(n))` queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_value hτ hτn code A q hA

/-- **Corollary 31, part 2, adjacency matrix, explicit.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {C : Type} [Fintype C] [DecidableEq C]
    (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_shore hτ hτn code A q hA

/-- **Corollary 31, part 3, adjacency matrix, explicit.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / (1000 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_edges hτ hτn hα hαn code A q hA

/-! ## The paper's additive oracles [AL, Section 2.3]

The paper's oracles add the answer into the answer register (XOR of the weight for the matrix;
`x + σ(f_v(i)) mod N` and `b ⊕ w` for the array on the valid slots). They are the library's
additive oracle over a finite abelian group `H`: `AddComputesWithErrorOn A q read f (1/3)` and
`AddSolvesWithErrorOn A q read Good (1/3)` are the success criteria above for an algorithm whose
`q` queries are additive, and `addQQueryOn` is the corresponding query complexity. Array slots are
the pairs `(v, i)` with `i < d v` for a public degree function `d`; the slot `(v, i)` answers
`enc u (w(v, u))` for the `i`-th smallest neighbour `u` of `v`, and `0` past the last one. -/

section PaperOracles

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : Type} [Fintype W]
  [DecidableEq W]

/-- **Each ordered-array slot of `G_M` reads at most one entry of `M`**, for every encoding and
every degree function. -/
example {b τ : ℕ} (hb : 0 < b) (hτ : 1 ≤ τ) (enc : Fin (7 * b) → ℚ → H)
    (d : Fin (7 * b) → ℕ) :
    ∀ s : {p : Fin (7 * b) × Fin (7 * b) // (p.2 : ℕ) < d p.1}, ∃ u : Fin b × Fin b,
      ∃ g : Bool → H, ∀ M : Fin b × Fin b → Bool,
        orderedSlotRead enc (hardGraph b τ M) d s = g (M u) :=
  isLocal_orderedSlotRead hb hτ enc d

/-- **Theorem 29, part 1, the paper's array oracle**: `n√(nτ)/500` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  theorem_29_value_add hτ hτn enc d A q hA

/-- **Theorem 29, part 2, the paper's array oracle**: `n√(nτ)/500` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  theorem_29_shore_add hτ hτn enc d A q hA

/-- **Theorem 29, part 3, the paper's array oracle**: `n√(nτ/α)/2000` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q :=
  theorem_29_edges_add hτ hτn hα hαn enc d A q hA

/-- **Theorem 29, part 1, the paper's array oracle, query complexity**, when the encoding names
the neighbour and the slots cover the degrees. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (henc : ∀ u u' w w', enc u w = enc u' w' → u = u')
    (d : Fin (7 * blockSize n) → ℕ) (hd : ∀ M v, (hardGraph (blockSize n) τ M).deg v ≤ d v) :
    (n : ℝ) * √(n * τ) / 500 ≤
      addQQueryOn
        (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
          hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
          orderedSlotRead enc (hardGraph (blockSize n) τ M.1) d)
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) :=
  theorem_29_value_qQuery_add hτ hτn enc henc d hd

/-- **Corollary 31, part 1, the paper's array oracle**: the same bound for every valid
neighbour table. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H ℚ W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} →
        NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddComputesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  corollary_31_array_value_add hτ hτn enc d A q hA

/-- **Corollary 31, part 2, the paper's array oracle**: the same bound for every valid
neighbour table. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} →
        NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddSolvesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  corollary_31_array_shore_add hτ hτn enc d A q hA

/-- **Corollary 31, part 3, the paper's array oracle**: the same bound for every valid
neighbour table. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (enc : Fin (7 * blockSize n) → ℚ → H) (d : Fin (7 * blockSize n) → ℕ)
    (A : QAlg {p : Fin (7 * blockSize n) × Fin (7 * blockSize n) // (p.2 : ℕ) < d p.1}
      H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : ∀ nb : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      AddSolvesWithErrorOn A q
        (fun M => slotRead enc (hardGraph (blockSize n) τ M.1) (nb M) d)
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q :=
  corollary_31_array_edges_add hτ hτn hα hαn enc d A q hA

/-- **The value, the paper's matrix oracle**: `n√(nτ)/500` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  matrix_value_lower_add hτ hτn bin A q hA

/-- **A shore, the paper's matrix oracle**: `n√(nτ)/500` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 500 ≤ q :=
  matrix_shore_lower_add hτ hτn bin A q hA

/-- **Approximate cut edges, the paper's matrix oracle**: `n√(nτ/α)/2000` additive queries. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 2000 ≤ q :=
  matrix_edges_lower_add hτ hτn hα hαn bin A q hA

/-- **The value, the paper's matrix oracle, query complexity**, when the encoding tells `0` from
`τ`. -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (hbin : bin 0 ≠ bin τ) :
    (n : ℝ) * √(n * τ) / 500 ≤
      addQQueryOn
        (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
          hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
          matrixRead bin (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3) :=
  matrix_value_qQuery_add hτ hτn bin hbin

/-- **Corollary 31, part 1, the paper's matrix oracle, explicit.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H ℚ W) (q : ℕ)
    (hA : AddComputesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_value_add hτ hτn bin A q hA

/-- **Corollary 31, part 2, the paper's matrix oracle, explicit.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = blockSize n * τ / 4 + 1 ∨ hw M = blockSize n * τ / 4 - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (500 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_shore_add hτ hτn bin A q hA

/-- **Corollary 31, part 3, the paper's matrix oracle, explicit.** -/
example {n τ : ℕ} (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (bin : ℚ → H)
    (A : QAlg (Pair (7 * blockSize n)) H (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : AddSolvesWithErrorOn A q
      (fun M : {M : Fin (blockSize n) × Fin (blockSize n) → Bool //
        hw M = ⌊(blockSize n * τ : ℝ) / (4 * α)⌋₊ - 1} =>
        matrixRead bin (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / (2000 * (1 + Real.log (n + 1))) ≤ q :=
  corollary_31_matrix_edges_add hτ hτn hα hαn bin A q hA

end PaperOracles

/-! ## Lemma 2 [AL, Section 3]

The definitions behind Lemma 2 are pinned first by their unfoldings: the least star weight
`d = min_v w(Δ({v}))`; the near-minimum non-star shores, the sets `S` with `|S|, |Sᶜ| ≥ 2` and
`w(Δ(S)) ≤ λ(G) + ηd`; the atoms of a family, the classes of `Finpartition.atomise`; and the
crossing edges of a partition, the edges of `G` (pairs of positive weight) whose endpoints lie in
different blocks, with their total weight. -/

section Lemma2

variable {V : Type} [Fintype V] [DecidableEq V]

example (G : WGraph V) :
    minStar G = if h : (univ : Finset V).Nonempty then univ.inf' h fun v => cutWeight G {v}
      else 0 := rfl

example (G : WGraph V) (η : ℝ) (S : Finset V) :
    S ∈ nearCuts G η ↔
      (2 ≤ S.card ∧ 2 ≤ Sᶜ.card) ∧ (cutWeight G S : ℝ) ≤ minCut G + η * minStar G := by
  unfold nearCuts
  rw [Finset.mem_filter]
  simp [IsNonStar]

example (T : Finset (Finset V)) : atoms T = Finpartition.atomise univ T := rfl

example (G : WGraph V) (P : Finpartition (univ : Finset V)) (e : Sym2 V) :
    e ∈ crossingEdges G P ↔ e ∈ G.edges ∧ ¬ ∃ p ∈ P.parts, ∀ x ∈ e, x ∈ p := by
  simp [crossingEdges]

example (G : WGraph V) (P : Finpartition (univ : Finset V)) :
    crossingWeight G P = ∑ e ∈ crossingEdges G P, G.wPair e := rfl

example (P : Finpartition (univ : Finset V)) (S : Finset V) :
    Respects P S ↔ ∀ p ∈ P.parts, p ⊆ S ∨ p ⊆ Sᶜ := Iff.rfl

/-- **Crossing edges and weight**: for every partition, when every edge weighs at least `1`, there
are at most as many crossing edges as their total weight. -/
example (G : WGraph V) (P : Finpartition (univ : Finset V))
    (h1 : ∀ u v, 0 < G.w u v → 1 ≤ G.w u v) :
    ((crossingEdges G P).card : ℚ) ≤ crossingWeight G P :=
  card_crossingEdges_le_crossingWeight G P h1

/-- **Claim 15**: for a positive integer `r ≤ n/2`, if each `X_{i+1}` refines an atom of
`{X₁, …, X_i}` into two pieces of size at least `r`, then `(k + 1) r ≤ n`. -/
example {r : ℕ} (hr : 0 < r) (hrn : 2 * r ≤ Fintype.card V) (Xs : List (Finset V))
    (hXs : ∀ (i : ℕ) (hi : i < Xs.length),
      ∃ A ∈ (Finpartition.atomise univ (Xs.take i).toFinset).parts,
        r ≤ (A ∩ Xs[i]).card ∧ r ≤ (A \ Xs[i]).card) :
    (Xs.length + 1) * r ≤ Fintype.card V :=
  Upper.claim_15 hr hrn Xs hXs

/-- **Lemma 2**: with every weight at most `τ` and `0 ≤ η < 1`, the edges between distinct atoms of
the near-minimum non-star shores weigh at most `68τn/(1 − η)²` in total. -/
example (G : WGraph V) {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hτ : ∀ u v, (G.w u v : ℝ) ≤ τ) :
    (crossingWeight G (atoms (nearCuts G η)) : ℝ) ≤ 68 * τ * Fintype.card V / (1 - η) ^ 2 :=
  Upper.lemma_2 G hη0 hη1 hτ

/-- **Lemma 2, the number of crossing edges**: if moreover every edge weighs at least `1`, at most
`68τn/(1 − η)²` edges join distinct atoms. -/
example (G : WGraph V) {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hτ : ∀ u v, (G.w u v : ℝ) ≤ τ) (h1 : ∀ u v, 0 < G.w u v → 1 ≤ G.w u v) :
    ((crossingEdges G (atoms (nearCuts G η))).card : ℝ) ≤
      68 * τ * Fintype.card V / (1 - η) ^ 2 :=
  Upper.card_crossingEdges_atoms_nearCuts_le G hη0 hη1 hτ h1

/-- **The near-minimum non-star cuts survive the contraction**: every block of the atoms lies on
one side of every near-minimum non-star shore. -/
example (G : WGraph V) (η : ℝ) (S : Finset V) (hS : S ∈ nearCuts G η) :
    ∀ p ∈ (atoms (nearCuts G η)).parts, p ⊆ S ∨ p ⊆ Sᶜ :=
  Upper.respects_atoms_nearCuts G η hS

end Lemma2

/-! ## Bounded enumeration, Proposition 14 and the subroutines of Lemma 18 [AL, Sections 2.4–4]

Each upper bound gives one algorithm `A` on a finite workspace `W`, chosen before the input, with
a fixed number of queries and error at most `1/16` (or `2^{-s}`) on every input `x` of an
arbitrary finite promise family `X`: `ComputesWithErrorOn A q read f ε` says that after `q`
queries to the value oracle on `read x`, `A` announces `f x` with probability at least `1 − ε`.
The graphs `G x` on `Fin n` are read through `matrixRead code` or through `arrayRead code` with a
valid neighbour table, and the algorithm knows a decoder `dec` of the weights. The outputs are
pinned first by their unfoldings. -/

section Upper2

variable {V : Type} [Fintype V] [DecidableEq V]

example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (mark : ι → σ → Bool) (t : ℕ) (x : ι → σ) :
    Upper.enumUpTo mark t x =
      if (univ.filter fun i => mark i (x i)).card ≤ t then
        some ((univ.filter fun i => mark i (x i)).image fun i => (i, x i))
      else none := rfl

example (G : WGraph V) (P : Finpartition (univ : Finset V)) (M : ℕ) :
    learnContraction G P M =
      if (crossingEdges G P).card ≤ M then
        some ((crossingEdges G P).image fun e => (e, G.wPair e))
      else none := rfl

example (G : WGraph V) :
    maxWeight G = if h : G.edges.Nonempty then G.edges.sup' h G.wPair else 0 := rfl

example (G : WGraph V) :
    minWeight G = if h : G.edges.Nonempty then G.edges.inf' h G.wPair else 0 := rfl

example {n : ℕ} (G : WGraph (Fin n)) :
    starMin G = if h : (univ : Finset (Fin n)).Nonempty then
      some (ofLex (univ.inf' h fun v => toLex (cutWeight G {v}, v))) else none := rfl

example {n : ℕ} {C : Type} [DecidableEq C] (code : ℚ → C) (mark : Fin n → Fin n → C → Bool)
    (t : ℕ) (G : WGraph (Fin n)) :
    arcEnum code mark t G =
      if (univ.filter fun p : Fin n × Fin n =>
          0 < G.w p.1 p.2 ∧ mark p.1 p.2 (code (G.w p.1 p.2)) = true).card ≤ t then
        some ((univ.filter fun p : Fin n × Fin n =>
          0 < G.w p.1 p.2 ∧ mark p.1 p.2 (code (G.w p.1 p.2)) = true).image
            fun p => (p.1, p.2, code (G.w p.1 p.2)))
      else none := rfl

/-- **Theorem 11, bounded enumeration**: for any reading `read : X → ι → σ`, the marked positions
of the reading with their letters, or `none` beyond `t` of them, with error `1/16` and
`⌊8192 (1 + 8 √(N (t + 1)))⌋` queries, `N = |ι|`. -/
example {X ι σ : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (read : X → ι → σ) (mark : ι → σ → Bool) (t : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (Finset (ι × σ))) W),
      ComputesWithErrorOn A
        ⌊8192 * (1 + 8 * Real.sqrt ((Fintype.card ι : ℝ) * ((t : ℝ) + 1)))⌋₊ read
        (fun x => Upper.enumUpTo mark t (read x)) (1 / 16) :=
  Upper.exists_enum_alg read mark t

/-- **Theorem 11 at error `2^{-s}`**, with `4s` times the queries. -/
example {X ι σ : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (read : X → ι → σ) (mark : ι → σ → Bool) (t : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (Finset (ι × σ))) W),
      ComputesWithErrorOn A
        (4 * s * ⌊8192 * (1 + 8 * Real.sqrt ((Fintype.card ι : ℝ) * ((t : ℝ) + 1)))⌋₊) read
        (fun x => Upper.enumUpTo mark t (read x)) ((1 / 2) ^ s) :=
  Upper.theorem_11 read mark t hs

/-- **Amplification** (the library's `exists_alg_amplify`, first proved for this bound): error
`1/16` with `q` queries gives error `2^{-s}` with `4sq` queries, for any output type. -/
example {X ι σ O : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [DecidableEq O] [Nonempty O] {read : X → ι → σ} {f : X → O} {q : ℕ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A q read f (1 / 16)) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A (4 * s * q) read f ((1 / 2) ^ s) :=
  exists_alg_amplify h hs

/-- **A minimum cut has at most `(n − 1)τ` edges** when the edge-weight ratio is at most `τ`. -/
example {G : WGraph V} {S : Finset V} (hS : IsMinShore G S) {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    ((cutEdges G S).card : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * τ :=
  Upper.card_cutEdges_le hS hτ hratio

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] {X : Type} [Fintype X]

/-- **Proposition 14, adjacency matrix**: the edges of a given minimum cut, edge-weight ratio at
most `τ ≥ 1`, with error `1/16` and `⌊57344 n√(nτ)⌋` matrix queries. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (S : Finset (Fin n)) {τ : ℝ} (hτ : 1 ≤ τ) (hmin : ∀ x, IsMinShore (G x) S)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊
        (fun x => matrixRead code (G x)) (fun x => cutEdges (G x) S) (1 / 16) :=
  Upper.proposition_14_matrix G code dec hdec S hτ hmin hratio

/-- **Proposition 14, adjacency array**: the same with `m` edges, for every valid neighbour
order, with `⌊286720 √(mnτ)⌋` array queries. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (S : Finset (Fin n)) {τ : ℝ} (hτ : 1 ≤ τ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) (hmin : ∀ x, IsMinShore (G x) S)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A ⌊286720 * Real.sqrt (m * n * τ)⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => cutEdges (G x) S) (1 / 16) :=
  Upper.proposition_14_array G nb code dec hdec S hτ m hnb hm hmin hratio

/-- **LearnContraction, adjacency matrix**: the crossing edges of a public partition with their
weights, or `none` beyond `M` of them, with `⌊8192 (1 + 8 √(C(n,2) (M + 1)))⌋` queries. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (P : Finpartition (univ : Finset (Fin n))) (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A
        ⌊8192 * (1 + 8 * Real.sqrt (((n.choose 2 : ℕ) : ℝ) * ((M : ℝ) + 1)))⌋₊
        (fun x => matrixRead code (G x)) (fun x => learnContraction (G x) P M) (1 / 16) :=
  Upper.learnContraction_matrix G code dec hdec P M

/-- **LearnContraction, adjacency array**: with `m` edges, for every valid neighbour order, with
`⌊8192 (1 + 8 (√(n (2m + 1)) + √((2m + 1)(2M + 1))))⌋` queries. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (P : Finpartition (univ : Finset (Fin n))) (M m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A
        ⌊8192 * (1 + 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1))
          + Real.sqrt ((2 * (m : ℝ) + 1) * (((2 * M : ℕ) : ℝ) + 1))))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => learnContraction (G x) P M) (1 / 16) :=
  Upper.learnContraction_array G nb code dec hdec P M m hnb hm

/-- **Marked arcs, adjacency array**: with `m` edges, for every valid neighbour order. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (mark : Fin n → Fin n → C → Bool) (t m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (Finset (Fin n × Fin n × C))) W),
      ComputesWithErrorOn A
        ⌊8192 * (1 + 8 * (Real.sqrt ((n : ℝ) * (2 * m + 1))
          + Real.sqrt ((2 * (m : ℝ) + 1) * ((t : ℝ) + 1))))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => arcEnum code mark t (G x)) (1 / 16) :=
  Upper.exists_arcEnum_alg G nb code mark t m hnb hm

/-- **FindMaxWeight and the smallest positive weight, adjacency matrix**:
`⌊8192 (1 + 24 √C(n,2))⌋` queries each. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * Real.sqrt (n.choose 2))⌋₊
        (fun x => matrixRead code (G x)) (fun x => maxWeight (G x)) (1 / 16)) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * Real.sqrt (n.choose 2))⌋₊
        (fun x => matrixRead code (G x)) (fun x => minWeight (G x)) (1 / 16)) :=
  ⟨Upper.findMaxWeight_matrix G code dec hdec, Upper.findMinWeight_matrix G code dec hdec⟩

/-- **FindMaxWeight and the smallest positive weight, adjacency array**: for every valid neighbour
order, `⌊8192 (1 + 24 n)⌋` queries each. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * (n : ℝ))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => maxWeight (G x)) (1 / 16)) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * (n : ℝ))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => minWeight (G x)) (1 / 16)) :=
  ⟨Upper.findMaxWeight_array G nb code dec hdec hnb,
    Upper.findMinWeight_array G nb code dec hdec hnb⟩

/-- **FindMinStar, adjacency matrix**: the least weighted degree with the least vertex attaining
it, with `⌊8192 (1 + 48 (n − 1) √n)⌋` queries. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A ⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
        (fun x => matrixRead code (G x)) (fun x => starMin (G x)) (1 / 16) :=
  Upper.findMinStar_matrix G code dec hdec

/-- The degree stage of the adjacency array, pinned by its unfoldings: the degree queries mark the
nonzero degrees, and the enumeration outcome decodes to degrees (`0` on an overflow). -/
example (v : Fin n) (a : ArrayAnswer n C) : Upper.nzDegMark v a = decide (a ≠ Sum.inl 0) := rfl

example (k : Fin (n + 1)) : Upper.ansDeg (Sum.inl k : ArrayAnswer n C) = k := rfl

example (o : Option (Fin n × C)) : Upper.ansDeg (Sum.inr o : ArrayAnswer n C) = 0 := rfl

example : Upper.decDeg (none : Option (Finset (Fin n × ArrayAnswer n C))) = fun _ => 0 := rfl

example (R : Finset (Fin n × ArrayAnswer n C)) :
    Upper.decDeg (some R) = fun v => ∑ p ∈ R, if p.1 = v then Upper.ansDeg p.2 else 0 := rfl

/-- **The degree stage is correct**: with cap `t ≥ 2|E|`, bounded enumeration of the nonzero
degrees decodes to the degrees. -/
example (G : WGraph (Fin n)) (nb : NbrTable n) (code : ℚ → C) {t : ℕ}
    (ht : 2 * G.edges.card ≤ t) :
    Upper.decDeg (Upper.enumUpTo Upper.nzDegMark t (arrayRead code G nb ∘ Sum.inl)) = G.deg :=
  Upper.decDeg_enum G nb code ht

/-- **FindMinStar, adjacency array**: for graphs with `m` edges, for every valid neighbour order,
the least weighted degree with the least vertex attaining it, with
`⌊8192 (1 + 40 √(n (2m + 1)))⌋` queries. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A ⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
        (fun x => arrayRead code (G x) (nb x)) (fun x => starMin (G x)) (1 / 16) :=
  Upper.findMinStar_array G nb code dec hdec m hnb hm

/-- `starMin` returns `d_min = min_v w(Δ({v}))` and a vertex attaining it. -/
example (G : WGraph (Fin n)) (hn : 0 < n) :
    ∃ v, starMin G = some (minStar G, v) ∧ cutWeight G {v} = minStar G :=
  starMin_spec G hn

/-- The vertex returned by `starMin` is the least vertex of least weighted degree. -/
example (G : WGraph (Fin n)) {d : ℚ} {v : Fin n} (h : starMin G = some (d, v)) {u : Fin n}
    (hu : cutWeight G {u} = minStar G) : v ≤ u :=
  starMin_least G h hu

end Upper2

/-! ## The cut sparsifier: cut projections and the canonical forest packing

Milestones 1 and 3 (first part) of `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`. Slots `ι` carry the
unordered pairs `ends i` of their endpoints. The definitions are pinned by their unfoldings. -/

section Sparsifier

open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

example (S : Finset V) (u v : V) : crosses S s(u, v) = xor (decide (u ∈ S)) (decide (v ∈ S)) :=
  rfl

example (ends : ι → Sym2 V) (S : Finset V) (F : Finset ι) :
    crossing ends S F = F.filter fun i => crosses S (ends i) = true := rfl

example (ends : ι → Sym2 V) (F : Finset ι) :
    slotGraph ends F = SimpleGraph.fromEdgeSet {e | ∃ i ∈ F, ends i = e} := rfl

example (ends : ι → Sym2 V) (F : Finset ι) (e : Sym2 V) :
    Spans ends F e ↔ ∀ u v, e = s(u, v) → (slotGraph ends F).Reachable u v := Iff.rfl

example (ends : ι → Sym2 V) (F : Finset ι) (i : ι) :
    kruskalStep ends F i =
      @ite _ (Spans ends F (ends i)) (Classical.propDecidable _) F (insert i F) := rfl

example (ends : ι → Sym2 V) (l : List ι) : kruskal ends l = l.foldl (kruskalStep ends) ∅ := rfl

example (ends : ι → Sym2 V) (l : List ι) : resid ends l 0 = l := rfl

example (ends : ι → Sym2 V) (l : List ι) (j : ℕ) :
    resid ends l (j + 1) =
      (resid ends l j).filter fun i => decide (i ∉ kruskal ends (resid ends l j)) := rfl

example (ends : ι → Sym2 V) (l : List ι) (j : ℕ) :
    forest ends l j = kruskal ends (resid ends l j) := rfl

example (ends : ι → Sym2 V) (l : List ι) (k : ℕ) :
    packing ends l k = (Finset.range k).biUnion (forest ends l) := rfl

/-- **Cut projections**: `k > 0` disjoint sets of at most `n − 1` slots inside `E`, each joining
the endpoints of every residual slot; the cuts crossing between `jk` and `(j + 1)k − 1` slots of
`E` have at most `k nʲ` projections on the residual slots. -/
example (ends : ι → Sym2 V) {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hR : ∀ e ∈ R, ∀ i, ∀ u v, ends e = s(u, v) → (slotGraph ends (Fs i)).Reachable u v)
    (j : ℕ) :
    ((Finset.univ.filter fun S : Finset V =>
        j * k ≤ (crossing ends S E).card ∧ (crossing ends S E).card < (j + 1) * k).image
      fun S => crossing ends S R).card ≤ k * Fintype.card V ^ j :=
  card_cutProjections_le hk Fs hdisj hcard hFE hR j

/-- **Small cuts cross no residual slot.** -/
example (ends : ι → Sym2 V) {k : ℕ} (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j)) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hR : ∀ e ∈ R, ∀ i, ∀ u v, ends e = s(u, v) → (slotGraph ends (Fs i)).Reachable u v)
    {S : Finset V} (hS : (crossing ends S E).card < k) : crossing ends S R = ∅ :=
  crossing_eq_empty_of_card_lt Fs hdisj hFE hR hS

/-- **The canonical packing**: pairwise disjoint forests, at most `k (n − 1)` slots, every slot
outside the packing joined in every forest. -/
example (ends : ι → Sym2 V) (l : List ι) (k : ℕ) :
    (∀ j j', j ≠ j' → Disjoint (forest ends l j) (forest ends l j')) ∧
      (packing ends l k).card ≤ k * (Fintype.card V - 1) ∧
      ∀ i ∈ l, i ∉ packing ends l k → ∀ j < k, ∀ u v, ends i = s(u, v) →
        (slotGraph ends (forest ends l j)).Reachable u v :=
  ⟨fun _ _ h => disjoint_forest ends l h, card_packing_le ends l k,
    fun _ hi hiP _ hj => spans_forest_of_notMem_packing ends l hi hiP hj⟩

/-- **Prefixes and thresholds**: the packing of a prefix is the packing cut to the prefix, and the
residual slots of a prefix are joined in every forest through slots of the prefix. -/
example (ends : ι → Sym2 V) {l : List ι} (hnd : l.Nodup) (m k : ℕ) :
    packing ends (l.take m) k = packing ends l k ∩ (l.take m).toFinset ∧
      ∀ i ∈ l.take m, i ∉ packing ends l k → ∀ j < k, ∀ u v, ends i = s(u, v) →
        (slotGraph ends (forest ends l j ∩ (l.take m).toFinset)).Reachable u v :=
  ⟨packing_take ends hnd m k,
    fun _ hi hiP _ hj => packing_threshold_reachable ends hnd m hi hiP hj⟩

/-- **Cut projections of the canonical packing**, and empty projections below `k`. -/
example (ends : ι → Sym2 V) (l : List ι) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ((Finset.univ.filter fun S : Finset V =>
        j * k ≤ (crossing ends S l.toFinset).card ∧
          (crossing ends S l.toFinset).card < (j + 1) * k).image
      fun S => crossing ends S (l.toFinset \ packing ends l k)).card ≤
        k * Fintype.card V ^ j ∧
      ∀ S : Finset V, (crossing ends S l.toFinset).card < k →
        crossing ends S (l.toFinset \ packing ends l k) = ∅ :=
  ⟨card_cutProjections_packing_le ends l hk j, fun _ hS => crossing_resid_eq_empty ends l hS⟩

end Sparsifier

/-! ## The cut sparsifier: one sampling round

Milestone 2 of `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`. A coin table `c : ι → Bool` is uniform
(one independent fair coin per slot), and `coinProb p` is the fraction of tables satisfying `p`.
A round sets `B` aside and deletes every other slot on tails and doubles it on heads. The
definitions are pinned by their unfoldings; in the restatements `Spans` is expanded. -/

section SparsifierSampling

open QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

example (b : Bool) : coinSign b = if b then 1 else -1 := rfl

open Classical in
example (p : (ι → Bool) → Prop) :
    coinProb p = ((Finset.univ.filter p).card : ℝ) / Fintype.card (ι → Bool) := rfl

example (A : Finset ℝ) (a : ℝ) :
    predIn A a = (insert 0 (A.filter (· < a))).max' (Finset.insert_nonempty _ _) := rfl

example (B : Finset ι) (c : ι → Bool) (i : ι) :
    roundMult B c i = if i ∈ B then 1 else if c i then 2 else 0 := rfl

example (ends : ι → Sym2 V) (w : ι → ℝ) (S : Finset V) :
    slotCut ends w S = ∑ i ∈ crossing ends S Finset.univ, w i := rfl

/-- **Hoeffding for fair signs**: `P(|Σ_{i∈P} ±1| ≥ t) ≤ 2 exp(−t²/(2m))` for `|P| ≤ m`. -/
example (P : Finset ι) {m t : ℝ} (hm : 0 < m) (hP : (P.card : ℝ) ≤ m) (ht : 0 ≤ t) :
    coinProb (fun c : ι → Bool => t ≤ |∑ i ∈ P, if c i then (1 : ℝ) else -1|) ≤
      2 * Real.exp (-(t ^ 2) / (2 * m)) :=
  coinProb_sign_tail_le P hm hP ht

/-- **One round with unit weights** [CS, Lemma "One round with unit weights"]: the tail
`Σ_{1 ≤ j ≤ |E|/k} 2k nʲ e^{−η²jk/4}`. -/
example (ends : ι → Sym2 V) {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) {E R : Finset ι} (hFE : ∀ i, Fs i ⊆ E)
    (hRE : R ⊆ E)
    (hR : ∀ e ∈ R, ∀ i, ∀ u v, ends e = s(u, v) → (slotGraph ends (Fs i)).Reachable u v)
    {η : ℝ} (hη : 0 ≤ η) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * (crossing ends S E).card <
          |∑ i ∈ crossing ends S R, if c i then (1 : ℝ) else -1|) ≤
      ∑ j ∈ Finset.Icc 1 (E.card / k),
        2 * k * (Fintype.card V : ℝ) ^ j * Real.exp (-(η ^ 2 * j * k / 4)) :=
  coinProb_round_unit_le ends hk Fs hdisj hcard hFE hRE hR hη

/-- **Weights by thresholds**: `Σ_{i∈D} x_i w_i = Σ_ℓ (a_ℓ − a_{ℓ−1}) Σ_{i∈D, w_i ≥ a_ℓ} x_i`. -/
example (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (D : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ D, w i = 0 ∨ w i ∈ A) :
    ∑ i ∈ D, x i * w i = ∑ a ∈ A, (a - predIn A a) * ∑ i ∈ D.filter (fun i => a ≤ w i), x i :=
  sum_mul_eq_sum_gap A hA D w x hw

/-- **One weighted round, shell form**: every positive slot outside `B` is joined in each `F_j`
through slots at least as heavy; failure probability `≤ N Σ_{1 ≤ j ≤ N/k} 2k nʲ e^{−η²jk/4}`. -/
example (ends : ι → Sym2 V) {k : ℕ} (hk : 0 < k) (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) (B : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hspan : ∀ i ∉ B, 0 < w i → ∀ j, ∀ u v, ends i = s(u, v) →
      (slotGraph ends ((Fs j).filter fun f => w i ≤ w f)).Reachable u v)
    {η : ℝ} (hη : 0 ≤ η) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * ∑ i ∈ crossing ends S Finset.univ, w i <
          |∑ i ∈ crossing ends S Finset.univ, roundMult B c i * w i -
            ∑ i ∈ crossing ends S Finset.univ, w i|) ≤
      Fintype.card ι * ∑ j ∈ Finset.Icc 1 (Fintype.card ι / k),
        2 * k * (Fintype.card V : ℝ) ^ j * Real.exp (-(η ^ 2 * j * k / 4)) :=
  halfSample_allCuts_shell ends hk Fs hdisj hcard B w hw hspan hη

/-- **One weighted round** [CS, Lemma "One weighted round"]: for `k ≥ 4 η⁻² ln(4 n N² / ρ)`,
every cut weight is preserved within `1 ± η` with probability at least `1 − ρ`. -/
example (ends : ι → Sym2 V) {k : ℕ} (Fs : Fin k → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (Fs i) (Fs j))
    (hcard : ∀ i, (Fs i).card ≤ Fintype.card V - 1) (B : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hspan : ∀ i ∉ B, 0 < w i → ∀ j, ∀ u v, ends i = s(u, v) →
      (slotGraph ends ((Fs j).filter fun f => w i ≤ w f)).Reachable u v)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hkρ : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * ∑ i ∈ crossing ends S Finset.univ, w i <
          |∑ i ∈ crossing ends S Finset.univ, roundMult B c i * w i -
            ∑ i ∈ crossing ends S Finset.univ, w i|) ≤ ρ :=
  halfSample_allCuts ends Fs hdisj hcard B w hw hspan hη hρ hρ1 hkρ

/-- **One round of the algorithm**: the canonical packing of a priority list in decreasing weight
order is set aside; for `k ≥ 4 η⁻² ln(4 n N² / ρ)` every cut weight is preserved within `1 ± η`
with probability at least `1 − ρ`. -/
example (ends : ι → Sym2 V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (l : List ι) (hnd : l.Nodup)
    (hsort : l.Pairwise fun i i' => w i' ≤ w i) (hl : ∀ i, 0 < w i → i ∈ l) {k : ℕ}
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hkρ : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun c : ι → Bool => ∃ S : Finset V,
        η * ∑ i ∈ crossing ends S Finset.univ, w i <
          |∑ i ∈ crossing ends S Finset.univ, roundMult (packing ends l k) c i * w i -
            ∑ i ∈ crossing ends S Finset.univ, w i|) ≤ ρ :=
  halfSample_allCuts_packing ends w hw l hnd hsort hl hη hρ hρ1 hkρ

end SparsifierSampling

/-! ## The cut sparsifier: insertion, filtering and learning the packing

Milestones 3 (second part) and 5 of `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`. `canonOn ends L k A`
is the canonical packing `B(A)` of a set of slots in the global priority order `L`; for a table
`a`, `canon en wt k a A` uses the priority list `prio wt a` (decreasing weight, ties by index). The
definitions are pinned by their unfoldings; in the restatements `Spans` is expanded. -/

section SparsifierLearn

open QuantumQueryProblems.MinimumCut.Upper QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]

example (ends : ι → Sym2 V) (L : List ι) (k : ℕ) (A : Finset ι) :
    canonOn ends L k A = packing ends (L.filter (· ∈ A)) k := rfl

example (wt : σ → ℝ) (a : ι → σ) (i : ι) :
    prioKey wt a i = toLex (OrderDual.toDual (wt (a i)), i) := rfl

example (wt : σ → ℝ) (a : ι → σ) :
    prio wt a = (((Finset.univ.filter fun i => 0 < wt (a i)).image (prioKey wt a)).sort
      (· ≤ ·)).map fun p => (ofLex p).2 := rfl

example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ) (a : ι → σ) (A : Finset ι) :
    canon en wt k a A = canonOn (fun i => en (a i)) (prio wt a) k A := rfl

example (a : ι → σ) (A : Finset ι) : recs a A = A.image fun i => (i, a i) := rfl

example {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) (i : ι) :
    coinAt c ℓ i = if h : ℓ < b then c (⟨ℓ, h⟩, i) else false := rfl

example {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) :
    lvl c ℓ = Finset.univ.filter fun i => ∀ m < ℓ, coinAt c m i = true := rfl

example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ) (a : ι → σ) {b : ℕ} (c : Fin b × ι → Bool)
    (ℓ : ℕ) :
    marks en wt k a c ℓ = (lvl c ℓ).filter fun e => coinAt c ℓ e = false ∧
      e ∈ canon en wt k a (insert e (canon en wt k a (lvl c (ℓ + 1)))) := rfl

example (N : ℕ) : packLevels N = Nat.log 2 (64 * N) + 1 := rfl

example (b : ℕ) : packAmp b = Nat.log 2 (64 * b) + 1 := rfl

example (N b r : ℕ) : packCap N b r = min N (64 * b * r) := rfl

example (N n k : ℕ) : attemptBudget N n k = packLevels N *
    (4 * packAmp (packLevels N) * enumBudget N (packCap N (packLevels N) (k * (n - 1)))) := rfl

example (N n k t : ℕ) : packBudget N n k t = 4 * t * attemptBudget N n k := rfl

/-- **Acceptance**: in a list without repetition, Kruskal's rule accepts `x` iff the slots before
`x` do not join its endpoints. -/
example (ends : ι → Sym2 V) {p s : List ι} {x : ι} (hnd : (p ++ x :: s).Nodup) :
    x ∈ kruskal ends (p ++ x :: s) ↔
      ¬ ∀ u v, ends x = s(u, v) → (slotGraph ends p.toFinset).Reachable u v :=
  mem_kruskal_iff ends hnd

/-- **Rejection is permanent**: for `T ⊆ A`, a slot of `T` outside `B(T)` is outside `B(A)`. -/
example (ends : ι → Sym2 V) {L : List ι} (hL : L.Nodup) (k : ℕ) {T A : Finset ι} (hTA : T ⊆ A)
    {x : ι} (hxT : x ∈ T) (hx : x ∉ canonOn ends L k T) : x ∉ canonOn ends L k A :=
  notMem_canonOn_of_subset ends hL k hTA hxT hx

/-- **Deletion**: `B(A) ⊆ A' ⊆ A` implies `B(A') = B(A)`, for every list `L`. -/
example (ends : ι → Sym2 V) {L : List ι} (k : ℕ) {A A' : Finset ι}
    (h₁ : canonOn ends L k A ⊆ A') (h₂ : A' ⊆ A) : canonOn ends L k A' = canonOn ends L k A :=
  canonOn_eq_of_subset ends k h₁ h₂

/-- **The filter identity** [CS, Lemma "Insertion and filtering"]: `B(B(T) ∪ {e}) = B(T ∪ {e})`,
for every `e`. -/
example (ends : ι → Sym2 V) {L : List ι} (hL : L.Nodup) (k : ℕ) {T : Finset ι} {e : ι} :
    canonOn ends L k (insert e (canonOn ends L k T)) = canonOn ends L k (insert e T) :=
  canonOn_insert ends hL k

/-- **Exact recovery** from `B(T)` and the marked slots of `A \ T`. -/
example (ends : ι → Sym2 V) {L : List ι} (hL : L.Nodup) (k : ℕ) {T A : Finset ι} (hTA : T ⊆ A) :
    canonOn ends L k (canonOn ends L k T ∪
        (A \ T).filter fun e => e ∈ canonOn ends L k (insert e (canonOn ends L k T))) =
      canonOn ends L k A :=
  canonOn_recover ends hL k hTA

/-- **The priority list**: the positive slots, by decreasing weight, ties by increasing index. -/
example (wt : σ → ℝ) (a : ι → σ) :
    (∀ i, i ∈ prio wt a ↔ 0 < wt (a i)) ∧ (prio wt a).Nodup ∧
      (prio wt a).Pairwise fun i j => wt (a j) < wt (a i) ∨ (wt (a i) = wt (a j) ∧ i < j) :=
  ⟨mem_prio wt a, prio_nodup wt a, prio_pairwise wt a⟩

/-- On all slots, `canon` is milestone 3's packing of the priority list; `B(A)` depends only on
the letters of `A`. -/
example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ) (a y : ι → σ) (A : Finset ι)
    (h : ∀ i ∈ A, a i = y i) :
    canon en wt k a Finset.univ = packing (fun i => en (a i)) (prio wt a) k ∧
      canon en wt k a A = canon en wt k y A :=
  ⟨canon_univ en wt k a, canon_congr en wt k h⟩

/-- **Few marks**: more than `q` marks at a level with probability at most `r / (q + 1)`. -/
example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ) (a : ι → σ) {b : ℕ} (ℓ : ℕ) (hℓ : ℓ < b) (q : ℕ) :
    coinProb (fun c : Fin b × ι → Bool => q < (marks en wt k a c ℓ).card) ≤
      (k * (Fintype.card V - 1) : ℕ) / ((q : ℝ) + 1) :=
  coinProb_marks_gt_le en wt k a ℓ hℓ q

/-- **The bottom is empty** except with probability at most `N / 2^b`. -/
example (b : ℕ) :
    coinProb (fun c : Fin b × ι → Bool => (lvl c b).Nonempty) ≤ (Fintype.card ι : ℝ) / 2 ^ b :=
  coinProb_lvl_nonempty_le b

/-- **The budget** is `Õ(t √(N r))` for `N, r ≥ 1`, `r = k (n − 1)`; at `N = 0` or `r = 0` it
stays positive (`packBudget 0 n k t = 917504 t`). -/
example (N n k t : ℕ) :
    (packBudget N n k t : ℝ) ≤ 16 * t * packLevels N * packAmp (packLevels N) *
      (8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1)))) :=
  packBudget_le N n k t

/-- **Learning the canonical packing** [CS, Theorem "Learning the packing"]: one algorithm, for
any promise `X` read through `read`, returns the records of the canonical packing of all slots
with error at most `2^{−t}` within `packBudget N n k t` queries. -/
example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ) {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (read x) Finset.univ)) ((1 / 2) ^ t) :=
  learnPacking en wt k read ht

/-- **Learning the canonical packing of a recoded table**: the slot `i` holding `s` is read as the
letter `lift i s`; the records keep the original letters. -/
example {τ : Type} [Fintype τ] [DecidableEq τ] (en : τ → Sym2 V) (wt : τ → ℝ) (k : ℕ)
    (lift : ι → σ → τ) {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (fun i => lift i (read x i)) Finset.univ))
        ((1 / 2) ^ t) :=
  learnPacking_lift en wt k lift read ht

/-- **A lower bound for learning the canonical packing on tables**: for `2 k (n − 1) ≤ N`, every
algorithm, on every finite workspace, that outputs the records of the canonical packing of `k`
forests of every table of `N` slots on `n` vertices with probability at least `2/3` after `q`
queries has `√(N k (n − 1))/341 ≤ q`, when the alphabet has a letter of nonpositive weight and,
for any two distinct vertices, a letter of positive weight with those endpoints. For
`k (n − 1) > 0` this matches the budget of learning the packing up to its logarithmic factors. -/
example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset (ι × σ)) W) (q : ℕ)
    (hA : ∀ a : ι → σ, 1 - 1 / 3 ≤ A.prob a q (recs a (canon en wt k a Finset.univ))) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q :=
  learnPacking_lower en wt k hN hblank hedge A q hA

/-- **The same bound for the slots alone**, without their letters. -/
example (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset ι) W) (q : ℕ)
    (hA : ∀ a : ι → σ, 1 - 1 / 3 ≤ A.prob a q (canon en wt k a Finset.univ)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q :=
  learnPacking_lower_slots en wt k hN hblank hedge A q hA

end SparsifierLearn

/-! ## The cut sparsifier: the rounds composed, and the two oracle models

Milestone 6 of `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md` and U3. A slot `i` holding the letter `s`
is an edge `en i s` of weight `wt i s` if that weight is positive, a blank otherwise; a record
`(i, s, ℓ)` has weight `2^ℓ · wt i s`. The definitions are pinned by their unfoldings. -/

section SparsifierMain

open QuantumQueryProblems.MinimumCut.Upper QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]

example (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (a : ι → σ) (S : Finset V) :
    tableCut en wt a S = ∑ i ∈ Finset.univ.filter
      (fun i => crosses S (en i (a i)) = true ∧ 0 < wt i (a i)), wt i (a i) := rfl

example (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (H : Finset (ι × σ × ℕ)) (S : Finset V) :
    recCut en wt H S =
      ∑ h ∈ H.filter (fun h => crosses S (en h.1 h.2.1) = true), 2 ^ h.2.2 * wt h.1 h.2.1 := rfl

example (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (ε : ℝ) (M : ℕ) (a : ι → σ)
    (H : Finset (ι × σ × ℕ)) :
    IsSlotSparsifier en wt ε M a H ↔
      (∀ h ∈ H, h.2.1 = a h.1 ∧ 0 < wt h.1 h.2.1) ∧
      (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
      ∀ S : Finset V, tableCut en wt a S ≤ (1 + ε) * recCut en wt H S ∧
        recCut en wt H S ≤ (1 + ε) * tableCut en wt a S := Iff.rfl

example (N : ℕ) (δ : ℝ) : sparsRounds N δ = Nat.log 2 ⌈4 * N / δ⌉₊ + 1 := rfl

example (N n : ℕ) (ε δ : ℝ) : sparsForests N n ε δ =
    ⌈4 / (ε / (2 * sparsRounds N δ)) ^ 2 *
      Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * sparsRounds N δ)))⌉₊ := rfl

example (N : ℕ) (δ : ℝ) : sparsConf N δ = Nat.log 2 ⌈4 * sparsRounds N δ / δ⌉₊ + 1 := rfl

example (N n : ℕ) (ε δ : ℝ) : sparsBudget N n ε δ =
    sparsRounds N δ * packBudget N n (sparsForests N n ε δ) (sparsConf N δ) := rfl

example (N n : ℕ) (ε δ : ℝ) : sparsSize N n ε δ =
    sparsRounds N δ * (sparsForests N n ε δ * (n - 1)) := rfl

example {C : Type} (dec : C → ℚ) (H : Finset (Sym2 V × C × ℕ)) (S : Finset V) :
    recWeight dec H S =
      ∑ h ∈ H.filter (fun h => crosses S h.1 = true), 2 ^ h.2.2 * dec h.2.1 := rfl

example {C : Type} (G : WGraph V) (dec : C → ℚ) (ε : ℝ) (M : ℕ) (H : Finset (Sym2 V × C × ℕ)) :
    IsSparsifierRecs G dec ε M H ↔
      (∀ h ∈ H, 0 < G.wPair h.1 ∧ dec h.2.1 = G.wPair h.1) ∧
      (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
      ∀ S : Finset V, (cutWeight G S : ℝ) ≤ (1 + ε) * (recWeight dec H S : ℝ) ∧
        (recWeight dec H S : ℝ) ≤ (1 + ε) * (cutWeight G S : ℝ) := Iff.rfl

example (δ : ℝ) : degConf δ = Nat.log 2 ⌈2 / δ⌉₊ + 1 := rfl

example (n m : ℕ) (ε δ : ℝ) : sparsArrayBudget n m ε δ =
    4 * degConf δ * enumBudget n (2 * m) + sparsBudget (2 * m) n ε (δ / 2) := rfl

/-- **The budget, explicitly**: `L · 16 t b s · 8192 (1 + 8 √(N (64 b k (n − 1) + 1)))`. -/
example (N n : ℕ) (ε δ : ℝ) :
    (sparsBudget N n ε δ : ℝ) ≤ sparsRounds N δ * (16 * sparsConf N δ * packLevels N *
      packAmp (packLevels N) * (8192 * (1 + 8 * Real.sqrt
        (N * (64 * packLevels N * (sparsForests N n ε δ * (n - 1) : ℕ) + 1))))) :=
  sparsBudget_le N n ε δ

/-- **The cut sparsifier on a table of slots** [CS, Theorem "The sparsifier on a table"]: one
algorithm, for any promise read through `read`, returns a `(1 + ε)`-cut sparsifier of the table
with at most `sparsSize N n ε δ` records, error at most `δ`, within `sparsBudget N n ε δ`
queries. -/
example (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Type} [Fintype X] (read : X → ι → σ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (Fintype.card ι) (Fintype.card V) ε δ) read
        (fun x H => IsSlotSparsifier en wt ε
          (sparsSize (Fintype.card ι) (Fintype.card V) ε δ) (read x) H) δ :=
  sparsifySlots en wt hε hε1 hδ hδ1 read

end SparsifierMain

section SparsifierModels

open QuantumQueryProblems.MinimumCut.Upper QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] {X : Type} [Fintype X]

/-- **The cut sparsifier, adjacency matrix**: with a decoder of the weights, one algorithm returns
a `(1 + ε)`-cut sparsifier of every input graph as records, error at most `δ`, within
`sparsBudget (n choose 2) n ε δ` matrix queries. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n ε δ) (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (n.choose 2) n ε δ) H) δ :=
  sparsify_matrix G code dec hdec hε hε1 hδ hδ1

/-- **U3, adjacency matrix**: `ε = 1/100`, error `1/16`. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (n.choose 2) n (1 / 100) (1 / 16))
        (fun x => matrixRead code (G x))
        (fun x H => IsSparsifierRecs (G x) dec (1 / 100)
          (sparsSize (n.choose 2) n (1 / 100) (1 / 16)) H) (1 / 16) :=
  sparsify_matrix_u3 G code dec hdec

/-- **The cut sparsifier, adjacency array**: with `m` edges, valid neighbour tables in any order
and a decoder of the weights, one algorithm returns a `(1 + ε)`-cut sparsifier of every input
graph as records, error at most `δ`, within `sparsArrayBudget n m ε δ` array queries. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m ε δ) (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (2 * m) n ε (δ / 2)) H) δ :=
  sparsify_array G nb code dec hdec m hnb hm hε hε1 hδ hδ1

/-- **U3, adjacency array**: `ε = 1/100`, error `1/16`. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m (1 / 100) (1 / 16))
        (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec (1 / 100)
          (sparsSize (2 * m) n (1 / 100) (1 / 16 / 2)) H) (1 / 16) :=
  sparsify_array_u3 G nb code dec hdec m hnb hm

end SparsifierModels

/-! ## Theorems 17 and 19

The template of Algorithm 6 with the corrected threshold of line 5 (`1 + 3/100`), its exact part
and its composition for any oracle (Theorem 17), and Theorem 19 in both models, for the value with a
minimum-cut shore and with its cut edges, within the smaller of the budget of Algorithm 6 and the
read-all cap. The output relations and the budgets are written out. -/

section Theorem19

open QuantumQueryProblems.MinimumCut.Upper QuantumQueryProblems.MinimumCut.Upper.Sparsifier

section Exact

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The output relations: the value `λ(G)` and a minimum-cut shore, and with its cut edges. -/
example (G : WGraph V) (o : ℚ × Finset V) :
    IsMinCutAnswer G o = (o.1 = minCut G ∧ IsMinShore G o.2) := rfl

example (G : WGraph V) (o : ℚ × Finset V × Finset (Sym2 V)) :
    IsMinCutAnswerEdges G o = (o.1 = minCut G ∧ IsMinShore G o.2.1 ∧ o.2.2 = cutEdges G o.2.1) :=
  rfl

/-- The edges of a minimum cut are the edges of an `α`-approximate minimum cut, `α ≥ 1`. -/
example (G : WGraph V) {o : ℚ × Finset V × Finset (Sym2 V)} (h : IsMinCutAnswerEdges G o) {α : ℝ}
    (hα : 1 ≤ α) : ∃ S, IsApproxMinShore G α S ∧ cutEdges G S = o.2.2 :=
  h.isApproxCutEdges hα

/-- The family and the partition of line 5, with the corrected threshold `1 + 3/100`. -/
example (c : Finset V → ℚ) :
    tmplCuts c = univ.filter fun S => IsNonStar S ∧ c S ≤ (1 + 3 / 100) * shoreMin c := rfl

example {C : Type} (dec : C → ℚ) (H : Finset (Sym2 V × C × ℕ)) :
    tmplPart dec H = atoms (tmplCuts (recWeight dec H)) := rfl

example (c : Finset V → ℚ) :
    shoreMin c = if h : (univ.filter (IsShore (V := V))).Nonempty then
      (univ.filter (IsShore (V := V))).inf' h c else 0 := rfl

/-- Lines 7–8: the cut function of the learned edges and the shores respecting a partition. -/
example (L : Finset (Sym2 V × ℚ)) (S : Finset V) :
    listCut L S = ∑ p ∈ L.filter (fun p => crosses S p.1 = true), p.2 := rfl

example (P : Finpartition (univ : Finset V)) :
    respShores P = univ.filter fun S => IsShore S ∧ Respects P S := rfl

/-- **Every non-star minimum-cut shore survives line 5** of a `(1 + 1/100)`-cut sparsifier. -/
example (G : WGraph V) {C : Type} (dec : C → ℚ) {K : ℕ} {H : Finset (Sym2 V × C × ℕ)}
    (hH : IsSparsifierRecs G dec (1 / 100) K H) {S : Finset V} (hS : IsMinShore G S)
    (hns : IsNonStar S) : S ∈ tmplCuts (recWeight dec H) :=
  mem_tmplCuts_of_isMinShore G dec hH hS hns

/-- **The shores of line 5 are near-minimum**: `T_H ⊆ nearCuts G (1/10)`. -/
example (G : WGraph V) {C : Type} (dec : C → ℚ) {K : ℕ} {H : Finset (Sym2 V × C × ℕ)}
    (hH : IsSparsifierRecs G dec (1 / 100) K H) :
    tmplCuts (recWeight dec H) ⊆ nearCuts G (1 / 10) :=
  tmplCuts_subset_nearCuts G dec hH

/-- Fewer shores, fewer crossing edges. -/
example (G : WGraph V) {F₁ F₂ : Finset (Finset V)} (hF : F₁ ⊆ F₂) :
    crossingEdges G (atoms F₁) ⊆ crossingEdges G (atoms F₂) :=
  crossingEdges_atoms_subset G hF

/-- **The cap of LearnContraction**: at most `⌊100 τ n⌋` crossing edges. -/
example (G : WGraph V) {C : Type} (dec : C → ℚ) {K : ℕ} {H : Finset (Sym2 V × C × ℕ)}
    (hH : IsSparsifierRecs G dec (1 / 100) K H) {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    (crossingEdges G (tmplPart dec H)).card ≤ ⌊100 * τ * Fintype.card V⌋₊ :=
  card_crossingEdges_tmplPart_le G dec hH hτ hratio

/-- Lifting: on a shore respecting `P`, the learned crossing edges give the cut weight. -/
example (G : WGraph V) (P : Finpartition (univ : Finset V)) {S : Finset V} (hS : Respects P S) :
    listCut ((crossingEdges G P).image fun e => (e, G.wPair e)) S = cutWeight G S :=
  listCut_crossingEdges G P hS

/-- **Lines 7–8 are correct.** -/
example (G : WGraph V) (hV : 2 ≤ Fintype.card V) {v : V} (hv : cutWeight G {v} = minStar G)
    {P : Finpartition (univ : Finset V)}
    (hP : ∀ S, IsMinShore G S → IsNonStar S → Respects P S) :
    IsMinCutAnswer G (tmplOut (some (minStar G, v)) P
      (some ((crossingEdges G P).image fun e => (e, G.wPair e)))) :=
  tmplOut_correct G hV hv hP

/-- The canonical answer of the read-all algorithms is correct. -/
example (G : WGraph V) (hV : 2 ≤ Fintype.card V) :
    (canonAnswer G).1 = minCut G ∧ IsMinShore G (canonAnswer G).2.1 ∧
      (canonAnswer G).2.2 = cutEdges G (canonAnswer G).2.1 :=
  canonAnswer_spec G hV

end Exact

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] {X : Type} [Fintype X]

/-- **Sequential composition**: solve `R₁` with error `ε₁` in `q₁` queries, then, chosen by the
output `o`, an algorithm succeeding with probability `≥ 1 − ε₂` on every input `x` with `R₁ x o`, in
`q₂` queries; the pair satisfies `R₂` with error `ε₁ + ε₂` in `q₁ + q₂` queries. -/
example {ι σ O O' : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq O]
    [DecidableEq O'] {read : X → ι → σ} {q₁ q₂ : ℕ} {ε₁ ε₂ : ℝ} {R₁ : X → O → Prop}
    [∀ x, DecidablePred (R₁ x)] {R₂ : X → O × O' → Prop} [∀ x, DecidablePred (R₂ x)]
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      SolvesWithErrorOn A q₁ read R₁ ε₁)
    (h₂ : ∀ o, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O' W),
      ∀ x, R₁ x o → 1 - ε₂ ≤ goodProb A.readout (fun o' => R₂ x (o, o')) (A.state (read x) q₂))
    (hε₂ : 0 ≤ ε₂) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (O × O') W),
      SolvesWithErrorOn A (q₁ + q₂) read R₂ (ε₁ + ε₂) :=
  solves_seq h₁ h₂ hε₂

/-- **The cut edges after the shore**: a minimum-cut answer with error `ε`, then an edge lister for
every minimum-cut shore with error `ε₄`, gives the answer with its cut edges with error
`ε + ε₄`. -/
example {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype V]
    [DecidableEq V] {read : X → ι → σ} {G : X → WGraph V} {q q₄ : ℕ} {ε ε₄ : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset V) W),
      SolvesWithErrorOn A q read (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) ε)
    (h₄ : ∀ S : Finset V, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 V)) W),
      ∀ x, IsMinShore (G x) S → 1 - ε₄ ≤ A.prob (read x) q₄ (cutEdges (G x) S))
    (hε₄ : 0 ≤ ε₄) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (ℚ × Finset V × Finset (Sym2 V)) W),
      SolvesWithErrorOn A (q + q₄) read
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        (ε + ε₄) :=
  solves_append_cutEdges h h₄ hε₄

/-- **Theorem 17, the exact part**: correct subroutine outputs give `λ(G)` and a minimum-cut
shore. -/
example (G : WGraph (Fin n)) (hn : 2 ≤ n) (dec : C → ℚ) {K : ℕ}
    {H : Finset (Sym2 (Fin n) × C × ℕ)} (hH : IsSparsifierRecs G dec (1 / 100) K H) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    (tmplOut (starMin G) (tmplPart dec H)
        (learnContraction G (tmplPart dec H) ⌊100 * τ * n⌋₊)).1 = minCut G ∧
      IsMinShore G (tmplOut (starMin G) (tmplPart dec H)
        (learnContraction G (tmplPart dec H) ⌊100 * τ * n⌋₊)).2 :=
  theorem_17_exact G hn dec hH hτ hratio

/-- **Theorem 17**, for any oracle: FindMinStar, a `(1 + 1/100)`-cut sparsifier and LearnContraction
with cap `⌊100 τ n⌋`, each with error `1/16`, give `λ(G)` and a minimum-cut shore with error `3/16`
and the sum of their budgets. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (read : X → ι → σ) (G : X → WGraph (Fin n)) (dec : C → ℚ) (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v')
    {K q₁ q₂ q₃ : ℕ}
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A q₁ read (fun x => starMin (G x)) (1 / 16))
    (h₂ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A q₂ read (fun x H => IsSparsifierRecs (G x) dec (1 / 100) K H) (1 / 16))
    (h₃ : ∀ P : Finpartition (univ : Finset (Fin n)), ∃ (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (A : QAlg ι σ (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A q₃ read (fun x => learnContraction (G x) P ⌊100 * τ * n⌋₊) (1 / 16)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (q₁ + q₂ + q₃) read
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (3 / 16) :=
  theorem_17 read G dec hn hτ hratio h₁ h₂ h₃

/-- **Theorem 19, adjacency matrix**: `λ(G)` and a minimum-cut shore with error `1/4`, with at most
the smaller of the budget of Algorithm 6 and `n(n − 1)/2` matrix queries. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A
        (min (⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
          + sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
          + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊) (n.choose 2))
        (fun x => matrixRead code (G x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_matrix G code dec hdec hn hτ hratio

/-- **Theorem 19, adjacency array**: for graphs with `m` edges and every valid neighbour order,
`λ(G)` and a minimum-cut shore with error `1/4`, with at most the smaller of the budget of
Algorithm 6 and `n + 2m` array queries. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A
        (min (⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
          + sparsArrayBudget n m (1 / 100) (1 / 16) + arrayBudget n m (2 * ⌊100 * τ * n⌋₊))
          (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_array G nb code dec hdec m hnb hm hn hτ hratio

/-- **Theorem 19 with the cut edges, adjacency matrix** (Proposition 14 after the shore). -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A
        (min (⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
          + sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
          + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊
          + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2))
        (fun x => matrixRead code (G x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        (1 / 4) :=
  theorem_19_matrix_edges G code dec hdec hn hτ hratio

/-- **Theorem 19 with the cut edges, adjacency array** (Proposition 14 after the shore). -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A
        (min (⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
          + sparsArrayBudget n m (1 / 100) (1 / 16) + arrayBudget n m (2 * ⌊100 * τ * n⌋₊)
          + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        (1 / 4) :=
  theorem_19_array_edges G nb code dec hdec m hnb hm hn hτ hratio

/-- **The edgeless adjacency array** (`m = 0`): the value, a shore and its (empty) cut, with no
query and no error. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A 0 (fun x => arrayRead code (G x) (nb x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        0 :=
  theorem_19_array_edges_zero G nb code hm hn

example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A 0 (fun x => arrayRead code (G x) (nb x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) 0 :=
  theorem_19_array_zero G nb code hm hn

/-- **Reading the adjacency matrix**: the canonical answer with `n(n − 1)/2` queries, no error. -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A (n.choose 2) (fun x => matrixRead code (G x))
        (fun x => canonAnswer (G x)) 0 :=
  readAll_matrix G code dec hdec

/-- **Reading the adjacency array**: the canonical answer with `n + 2m` queries, no error, for every
valid neighbour order. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A (n + 2 * m) (fun x => arrayRead code (G x) (nb x))
        (fun x => canonAnswer (G x)) 0 :=
  readAll_array G nb code dec hdec m hnb hm

end Theorem19

/-! ## Theorem 19 for the paper's oracles

The paper's oracles add the answer into the answer register: the library's additive oracle over a
finite abelian group `H`, on the reading `matrixRead bin` (the matrix oracle, XOR of the weight for
`H = Fin M → ZMod 2`) and on the slot reading `slotRead enc G nb d` with public degrees `d` (the
array oracle). The output relations and the budgets are written out. -/

section PaperOraclesUpper

open QuantumQueryProblems.MinimumCut.Upper

/-- **The section lookup with a position-dependent lift**: two queries to `a` per query to
`j ↦ lift j (a j)`, with the same output distribution on every input. -/
example {ι σ τ W O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] [Fintype W] [DecidableEq W] [DecidableEq O] (lift : ι → σ → τ)
    (A : QAlg ι τ O W) (q : ℕ) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (A' : QAlg ι σ O W'),
      ∀ a o, A'.prob a (2 * q) o = A.prob (fun j => lift j (a j)) q o :=
  realizes_posLift lift A q

variable {n : ℕ} {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {X : Type} [Fintype X]

/-- The native answers from the slot answers: known degrees, known empty slots, decoded filled
slots. -/
example (d : Fin n → ℕ) (v₀ : Fin n) (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ) (v : Fin n)
    (h : H) : slotLift d v₀ enc de (Sum.inl v) h =
      Sum.inl ⟨min (d v) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

example (d : Fin n → ℕ) (v₀ : Fin n) (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ) (v i : Fin n)
    (h : H) : slotLift d v₀ enc de (Sum.inr (v, i)) h =
      if (i : ℕ) < d v then Sum.inr (some ((de h).1, enc v₀ (de h).2)) else Sum.inr none := rfl

/-- **The native array reading through the slot reading.** -/
example {G : WGraph (Fin n)} {nb : NbrTable n} (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ u a b, de (enc u (G.w a b)) = (u, G.w a b)) {d : Fin n → ℕ} (hnb : IsNbrTable G nb)
    (hd : ∀ v, G.deg v = d v) (v₀ : Fin n) (s₀ : ArraySlot n d) :
    arrayRead (enc v₀) G nb =
      fun q => slotLift d v₀ enc de q (slotRead enc G nb d (slotPos d s₀ q)) :=
  arrayRead_eq_slotLift enc de hde hnb hd v₀ s₀

/-- **Native array algorithms on the slots**, at two native slot queries per native array query,
for every relation and error. -/
example {O : Type} [DecidableEq O] (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v) (v₀ : Fin n)
    (s₀ : ArraySlot n d) {R : X → O → Prop} [∀ x, DecidablePred (R x)] {q : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n H) O W),
      SolvesWithErrorOn A q (fun x => arrayRead (enc v₀) (G x) (nb x)) R ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (ArraySlot n d) H O W),
      SolvesWithErrorOn A (2 * q) (fun x => slotRead enc (G x) (nb x) d) R ε :=
  solves_slot_of_solves_array G nb enc de hde d hnb hd v₀ s₀ h

/-- **Native array algorithms on the paper's array oracle**, at four additive slot queries per
native query, for every relation and error. -/
example {O : Type} [DecidableEq O] (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v) (v₀ : Fin n)
    (s₀ : ArraySlot n d) {R : X → O → Prop} [∀ x, DecidablePred (R x)] {q : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n H) O W),
      SolvesWithErrorOn A q (fun x => arrayRead (enc v₀) (G x) (nb x)) R ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (ArraySlot n d) H O W),
      AddSolvesWithErrorOn A (4 * q) (fun x => slotRead enc (G x) (nb x) d) R ε :=
  addSolves_slot_of_solves_array G nb enc de hde d hnb hd v₀ s₀ h

/-- **Theorem 19, the paper's matrix oracle**: twice the native budget, error `1/4`. -/
example (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A
        (2 * min (⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
          + Sparsifier.sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
          + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊) (n.choose 2))
        (fun x => matrixRead bin (G x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_matrix_add G bin dec hdec hn hτ hratio

/-- **Theorem 19 with the cut edges, the paper's matrix oracle.** -/
example (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A
        (2 * min (⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
          + Sparsifier.sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
          + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊
          + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2))
        (fun x => matrixRead bin (G x))
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        (1 / 4) :=
  theorem_19_matrix_edges_add G bin dec hdec hn hτ hratio

/-- **Theorem 19, the paper's array oracle**: public degrees `d`, `m ≥ 1` edges, every valid
neighbour order, slot answers decoded by `de`; four times the native budget, error `1/4`. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H)
    (de : H → Fin n × ℚ) (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b))
    (d : Fin n → ℕ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hd : ∀ x v, (G x).deg v = d v) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A
        (4 * min (⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
          + sparsArrayBudget n m (1 / 100) (1 / 16)
          + arrayBudget n m (2 * ⌊100 * τ * n⌋₊)) (n + 2 * m))
        (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_array_add G nb enc de hde d m hnb hd hm hm0 hn hτ hratio

/-- **Theorem 19 with the cut edges, the paper's array oracle.** -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H)
    (de : H → Fin n × ℚ) (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b))
    (d : Fin n → ℕ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hd : ∀ x v, (G x).deg v = d v) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A
        (4 * min (⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
          + sparsArrayBudget n m (1 / 100) (1 / 16)
          + arrayBudget n m (2 * ⌊100 * τ * n⌋₊)
          + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m))
        (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        (1 / 4) :=
  theorem_19_array_edges_add G nb enc de hde d m hnb hd hm hm0 hn hτ hratio

/-- **The paper's array oracle without edges** (`m = 0`): no query, no error. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H) (d : Fin n → ℕ)
    (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A 0 (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧ o.2.2 = cutEdges (G x) o.2.1)
        0 :=
  theorem_19_array_edges_add_zero G nb enc d hm hn

example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H) (d : Fin n → ℕ)
    (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A 0 (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) 0 :=
  theorem_19_array_add_zero G nb enc d hm hn

/-- On an edgeless graph with `n ≥ 2`, `(0, {0}, ∅)` is a correct answer. -/
example {G : WGraph (Fin n)} (hm : G.edges.card = 0) (hn : 2 ≤ n) :
    IsMinCutAnswerEdges G (0, {⟨0, by omega⟩}, ∅) :=
  isMinCutAnswerEdges_edgeless hm hn

/-- **On the paper's registers**: the paper's query, and two of them around an input-independent
permutation simulate one native query on the simulated registers, restoring the physical answer
to `0`. -/
example {I W : Type} (a : I → H) (p : I × H × W) : paperQuery a p = (p.1, p.2.1 + a p.1, p.2.2) :=
  rfl

example {I W : Type} :
    Function.Bijective (paperControl (I := I) (H := H) (W := W)) :=
  paperControl_bijective

example {I W : Type} (a : I → H) (fallback : I) (i : Option I) (t : Option H)
    (w : W) :
    paperQuery a (paperControl (paperQuery a (i.getD fallback, (0 : H), i, t, w))) =
      (i.getD fallback, (0 : H), oracleMap a (i, t, w)) :=
  paperQuery_gadget a fallback i t w

end PaperOraclesUpper

/-! ## Theorem 19 with closed polylogarithmic bounds

The budgets of Theorem 19 bounded by closed forms in `n`, `m`, `τ` and `log₂ n` with explicit
constants, for all `n ≥ 2` and `τ ≥ 1` (and `1 ≤ m ≤ n(n − 1)/2` in the array), and Theorem 19
restated through them. The exact budgets, the closed forms and the output relations are written
out. -/

section ClosedBounds

open QuantumQueryProblems.MinimumCut.Upper QuantumQueryProblems.MinimumCut.Upper.Sparsifier

variable {n : ℕ} {X : Type} [Fintype X]

example (n : ℕ) (τ : ℝ) : mcClosedMatrix n τ =
    47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 := rfl

example (n m : ℕ) (τ : ℝ) : mcClosedArray n m τ =
    17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 := rfl

/-- **The matrix budget in closed form**, `λ = log₂ n + 3`. -/
example (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ) :
    ((⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
      + sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
      + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊ : ℕ) : ℝ) ≤
      47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 :=
  mcBudgetMatrix_le_closed hn hτ

/-- **The array budget in closed form**, `μ = log₂ n + 4`. -/
example (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n.choose 2) {τ : ℝ} (hτ : 1 ≤ τ) :
    ((⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
      + sparsArrayBudget n m (1 / 100) (1 / 16) + arrayBudget n m (2 * ⌊100 * τ * n⌋₊) : ℕ) : ℝ) ≤
      17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 :=
  mcBudgetArray_le_closed hn hm hmn hτ

/-- A graph on `n` vertices has at most `n(n − 1)/2` edges. -/
example (G : WGraph (Fin n)) : G.edges.card ≤ n.choose 2 := card_edges_le_choose G

section Native

variable {C : Type} [Fintype C] [DecidableEq C]

/-- **Theorem 19, adjacency matrix, closed bound.** -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤
      47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 ∧
      q ≤ n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
        SolvesWithErrorOn A q (fun x => matrixRead code (G x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_matrix_closed G code dec hdec hn hτ hratio

/-- **Theorem 19 with the cut edges, adjacency matrix, closed bound.** -/
example (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤
      47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 +
        57344 * (n * Real.sqrt n) * Real.sqrt τ ∧
      q ≤ n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        SolvesWithErrorOn A q (fun x => matrixRead code (G x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧
            o.2.2 = cutEdges (G x) o.2.1) (1 / 4) :=
  theorem_19_matrix_edges_closed G code dec hdec hn hτ hratio

/-- **Theorem 19, adjacency array, closed bound**, for `m ≥ 1` and every valid neighbour order. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m)
    (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤
      17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 ∧
      q ≤ n + 2 * m ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
        SolvesWithErrorOn A q (fun x => arrayRead code (G x) (nb x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_array_closed G nb code dec hdec m hnb hm hm0 hn hτ hratio

/-- **Theorem 19 with the cut edges, adjacency array, closed bound**, for `m ≥ 1`. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m)
    (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤
      17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 +
        286720 * Real.sqrt (m * n * τ) ∧
      q ≤ n + 2 * m ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArrayQuery n) (ArrayAnswer n C)
          (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        SolvesWithErrorOn A q (fun x => arrayRead code (G x) (nb x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧
            o.2.2 = cutEdges (G x) o.2.1) (1 / 4) :=
  theorem_19_array_edges_closed G nb code dec hdec m hnb hm hm0 hn hτ hratio

end Native

section Additive

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- **Theorem 19, the paper's matrix oracle, closed bound**, in the library's additive model. -/
example (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 2 * (
      47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2) ∧
      q ≤ 2 * n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) H (ℚ × Finset (Fin n)) W),
        AddSolvesWithErrorOn A q (fun x => matrixRead bin (G x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_matrix_add_closed G bin dec hdec hn hτ hratio

/-- **Theorem 19 with the cut edges, the paper's matrix oracle, closed bound.** -/
example (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 2 * (
      47 * 10 ^ 4 * (n * Real.sqrt n) * Real.sqrt τ + 55 * 10 ^ 9 * (n * Real.sqrt n) *
        (Real.logb 2 n + 3) ^ 4 * (8 + Real.logb 2 (Real.logb 2 n + 3)) ^ 2 +
        57344 * (n * Real.sqrt n) * Real.sqrt τ) ∧
      q ≤ 2 * n.choose 2 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Pair n) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        AddSolvesWithErrorOn A q (fun x => matrixRead bin (G x))
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧
            o.2.2 = cutEdges (G x) o.2.1) (1 / 4) :=
  theorem_19_matrix_edges_add_closed G bin dec hdec hn hτ hratio

/-- **Theorem 19, the paper's array oracle, closed bound**, with public degrees and `m ≥ 1`. -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H)
    (de : H → Fin n × ℚ) (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b))
    (d : Fin n → ℕ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hd : ∀ x v, (G x).deg v = d v) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m)
    (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 4 * (
      17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2) ∧
      q ≤ 4 * (n + 2 * m) ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
        AddSolvesWithErrorOn A q (fun x => slotRead enc (G x) (nb x) d)
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2) (1 / 4) :=
  theorem_19_array_add_closed G nb enc de hde d m hnb hd hm hm0 hn hτ hratio

/-- **Theorem 19 with the cut edges, the paper's array oracle, closed bound.** -/
example (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (enc : Fin n → ℚ → H)
    (de : H → Fin n × ℚ) (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b))
    (d : Fin n → ℕ) (m : ℕ) (hnb : ∀ x, IsNbrTable (G x) (nb x))
    (hd : ∀ x v, (G x).deg v = d v) (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m)
    (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ q : ℕ, (q : ℝ) ≤ 4 * (
      17 * 10 ^ 5 * Real.sqrt (m * n * τ) + 12 * 10 ^ 10 * Real.sqrt (m * n) *
        (Real.logb 2 n + 4) ^ 4 * (9 + Real.logb 2 (Real.logb 2 n + 4)) ^ 2 +
        286720 * Real.sqrt (m * n * τ)) ∧
      q ≤ 4 * (n + 2 * m) ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
        AddSolvesWithErrorOn A q (fun x => slotRead enc (G x) (nb x) d)
          (fun x o => o.1 = minCut (G x) ∧ IsMinShore (G x) o.2.1 ∧
            o.2.2 = cutEdges (G x) o.2.1) (1 / 4) :=
  theorem_19_array_edges_add_closed G nb enc de hde d m hnb hd hm hm0 hn hτ hratio

end Additive

end ClosedBounds
