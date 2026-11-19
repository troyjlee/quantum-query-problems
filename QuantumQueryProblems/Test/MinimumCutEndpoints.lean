import QuantumQueryProblems.MinimumCut

/-!
# Endpoint statements of the minimum-cut lower bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/MinimumCutEndpoints.lean

The endpoints of [AL, Theorem 27, Lemma 28, Theorem 29 and Corollary 31] are restated here in
full, with every hypothesis and constant written out and the promises expanded, and each
restatement is proved by the theorem it restates. A change that weakens an endpoint, or changes
what it says, breaks this file. A further section restates the same endpoints for the paper's
additive oracles, and the last one restates Lemma 2, the structural lemma of the upper bound.

Every bound holds for every finite workspace `W`, every algorithm `A` on it and every query count
`q`; the hard family (`hardGraph`, with block size `blockSize n`) is fixed before the algorithm.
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
