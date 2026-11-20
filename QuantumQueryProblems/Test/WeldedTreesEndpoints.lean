import QuantumQueryProblems.WeldedTrees

/-!
# Endpoint statements of the welded trees pathfinding lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/WeldedTreesEndpoints.lean

The endpoints of [WT26, Theorems 4.1 and 1.1] are restated here in full, with every hypothesis
and constant written out, and each restatement is proved by the theorem it restates. A change
that weakens an endpoint, or changes what it says, breaks this file. The axioms of the endpoints
are checked by `WeldedTreesAxioms.lean`.

**The model.** Labels are `Label n = Fin (M + 1)` with `M = labelMax n = 2^{2n}`; words are
`Word n`, `2n + 1` bits; colors are `Color = Fin 3`. An algorithm is a library `QAlg` on an
arbitrary finite workspace `W`, with input-independent initial state, unitaries and readout. It
makes `q` word-XOR queries `|(w, α), a⟩ ↦ |(w, α), a ⊕ x(w, α)⟩` (one query per full answer word)
to the input `x = oracleOf F`: at the address of a label `l` and a color `α` the word of the
neighbor label `F l α`, at an address above `M` the zero word. Its readout is a list: steps
`(α, z)` for color-annotated outputs, labels for label-only outputs, of any length. The success
event is relational: the output is a walk from the entrance `0` to the exit in the hidden graph
(`IsColoredWalk`, `IsWalk`; consecutive labels joined by an edge, no self-loop steps). The hard
distribution `D_sing n ℓ` (uniform on the inputs `σ` whose weld is a single cycle) is fixed before
the algorithm; the average is `avgWordSuccessProb`. The first section unfolds these definitions.

**The parameters.** `N = 2^n`, `N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}`; heights `n ≥ 16` (even heights
for the existential endpoints, as in the paper; every height for the explicit ones),
`2 ≤ ℓ ≤ n − 4`, and `q ≥ 1` queries. The constants: `10¹²` (Theorem 4.1, color-annotated
outputs), `2 · 10¹⁵` (label-only outputs), `6 · 10¹⁵` (Theorem 1.1, `ℓ = ⌊2n/3⌋`), and
`c = 1/(18 · 10¹⁵)` in the query bounds.

**Other oracle models (milestone WT9).** The last section restates the generic simulation of value
queries by word-XOR queries, the value-oracle and adjacency-list simulations (`2` and `6` word
queries per query), and Theorem 1.1 and the query bounds (average and worst case) for the value
oracle on the label table (`48 · 10¹⁵`, `c = 1/(36 · 10¹⁵)`) and for the adjacency-list oracle
(`1296 · 10¹⁵`, `c = 1/(108 · 10¹⁵)`). There the algorithm makes the library's standard queries
`|i, ⊥⟩ ↔ |i, y i⟩` (`QAlg.state`, the swap oracle `oracleMap`) to the table `y`, and the average
is the library's `FinDist.avgSuccessProb`; the section first unfolds that model and the adjacency
list.
-/

open Matrix QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

/-! ## The model, unfolded -/

/-- The average success probability is the `ρ`-average of the success probabilities. -/
example {Ω ι κ O W : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] (ρ : FinDist Ω) (A : QAlg ι (Hot κ) O W) (q : ℕ)
    (read : Ω → ι → Hot κ) (G : Ω → O → Prop) [∀ ω, DecidablePred (G ω)] :
    avgWordSuccessProb ρ A q read G = ∑ ω, ρ.mass ω * wordSuccessProb A q (read ω) (G ω) :=
  rfl

/-- The success probability is the probability that the readout of the final state satisfies
the relation. -/
example {ι κ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    (G : O → Prop) [DecidablePred G] :
    wordSuccessProb A q x G = goodProb A.readout G (wordState A x q) :=
  rfl

/-- The state after `t` queries: `U_t O_x ⋯ O_x U_0 |init⟩`. -/
example {ι κ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) (t : ℕ) :
    wordState A x 0 = A.step 0 *ᵥ A.init ∧
      wordState A x (t + 1) = A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ wordState A x t) :=
  ⟨rfl, rfl⟩

/-- One query XORs the whole answer word into the answer register; the idle index and the blank
answer are fixed. -/
example {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x : ι → Hot κ) (i : ι) (a : Hot κ) (w : W) :
    wordOracleMap x ((some i, some a, w) : QBasis ι (Hot κ) W) =
        (some i, some (hotXor a (x i)), w) ∧
      wordOracleMap x ((some i, none, w) : QBasis ι (Hot κ) W) = (some i, none, w) ∧
      ∀ t : Option (Hot κ), wordOracleMap x ((none, t, w) : QBasis ι (Hot κ) W) = (none, t, w) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The welded trees input: the word of `F l α` at the address of the label `l`, the zero word at
every address whose value exceeds `M`; the input of `σ` is that of its neighbor function. -/
example {n ℓ : ℕ} (F : Label n → Color → Label n) (l : Label n) (α : Color) (w : Word n)
    (σ : WTInput n ℓ) :
    oracleOf F (labelWord l, α) = labelWord (F l α) ∧
      (labelMax n < wordVal w → oracleOf F (w, α) = hotZero) ∧
      oracleInput σ = oracleOf (nbLabel σ) := by
  refine ⟨by simp [oracleOf, wordLabel?_labelWord], fun h => ?_, rfl⟩
  have h' : ¬ wordVal w < labelMax n + 1 := by omega
  simp [oracleOf, wordLabel?, h']

/-- Walks: a label-only walk from `z` to `e` lists the labels after `z`, each joined to the
previous one by an edge of some color and different from it; a color-annotated walk also names
the color of each edge. -/
example {n : ℕ} (F : Label n → Color → Label n) (z z' e : Label n) (α : Color)
    (p : List (Label n)) (s : List (Color × Label n)) :
    (IsWalk F z [] e ↔ z = e) ∧
      (IsWalk F z (z' :: p) e ↔ (∃ β, F z β = z') ∧ z' ≠ z ∧ IsWalk F z' p e) ∧
      (IsColoredWalk F z [] e ↔ z = e) ∧
      (IsColoredWalk F z ((α, z') :: s) e ↔ F z α = z' ∧ z' ≠ z ∧ IsColoredWalk F z' s e) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The hard distribution: `D_sing n ℓ` is uniform on the inputs whose weld is a single cycle
(for `n ≥ 2`); `D_prod` is uniform on all inputs. -/
example {n ℓ : ℕ} (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Dsing n ℓ).mass σ =
      if IsSingleCycle σ.2 then
        1 / ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
      else 0 :=
  Dsing_mass hn σ

/-- Every input in the support of `D_sing` is a valid labelled welded trees instance with
entrance `0` and exit `exitLabel σ`. -/
example {n ℓ : ℕ} (hn : 2 ≤ n) (σ : WTInput n ℓ) (h : 0 < (Dsing n ℓ).mass σ) :
    IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ) :=
  isWeldedTrees_of_mass_pos hn σ h

/-! ## Explicit constants -/

/-- **Theorem 4.1 with `C = 10¹²`**: color-annotated outputs, every height `n ≥ 16`. -/
example {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      10 ^ 12 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_4_1_explicit hn hℓ2 hℓn W A hq

/-- **Theorem 4.1 for label-only outputs with `C = 2 · 10¹⁵`**. -/
example {n ℓ : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      2 * 10 ^ 15 * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_4_1_labels_explicit hn hℓ2 hℓn W A hq

/-- **Theorem 1.1 with `C = 6 · 10¹⁵`**: `ℓ = ⌊2n/3⌋`, label-only outputs. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1_explicit hn W A hq

/-- **The query bound with `c = 1/(18 · 10¹⁵)`**: average success at least `2/3` under
`D_sing n ⌊2n/3⌋`. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_explicit hn W A hq hA

/-- **The worst case with `c = 1/(18 · 10¹⁵)`**: success at least `2/3` on every valid labelled
welded trees graph of height `n` with entrance `0`. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase_explicit hn W A hq hA

/-! ## The existential endpoints (milestone WT0), even heights as in the paper -/

/-- **Theorem 4.1** [WT26]. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_4_1

/-- **Theorem 4.1 for label-only outputs**. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_4_1_labels

/-- **Theorem 1.1** [WT26]. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1

/-- **Constant success needs `Ω((N/(n + 1))^{1/3})` queries**. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound

/-- **The worst case**. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
          2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase

/-! ## Other oracle models (milestone WT9) -/

/-! ### The standard query model, unfolded -/

/-- The library's average success probability is the `ρ`-average of the success probabilities on
the inputs `read ω`. -/
example {Ω ι σ O W : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype W] [DecidableEq W] (ρ : FinDist Ω) (A : QAlg ι σ O W) (q : ℕ) (read : Ω → ι → σ)
    (G : Ω → O → Prop) [∀ ω, DecidablePred (G ω)] :
    ρ.avgSuccessProb A q read G =
      ∑ ω, ρ.mass ω * goodProb A.readout (G ω) (A.state (read ω) q) :=
  rfl

/-- The state after `t` value queries: `U_t O_y ⋯ O_y U_0 |init⟩`, with `O_y` the swap oracle. -/
example {ι σ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (y : ι → σ) (t : ℕ) :
    A.state y 0 = A.step 0 *ᵥ A.init ∧
      A.state y (t + 1) = A.step (t + 1) *ᵥ (oracleMat y *ᵥ A.state y t) ∧
      oracleMat (W := W) y = qPerm (oraclePerm y) :=
  ⟨rfl, rfl, rfl⟩

/-- One value query swaps the blank answer `none` with the value `y i`, and fixes every other
answer and the idle index. -/
example {ι σ W : Type} [DecidableEq σ] (y : ι → σ) (i : ι) (v : σ) (w : W) :
    oracleMap y ((some i, none, w) : QBasis ι σ W) = (some i, some (y i), w) ∧
      oracleMap y ((some i, some (y i), w) : QBasis ι σ W) = (some i, none, w) ∧
      (v ≠ y i → oracleMap y ((some i, some v, w) : QBasis ι σ W) = (some i, some v, w)) ∧
      ∀ t : Option σ, oracleMap y ((none, t, w) : QBasis ι σ W) = (none, t, w) := by
  refine ⟨by simp [oracleMap], by simp [oracleMap], fun hv => ?_, fun _ => rfl⟩
  have hv' : (some v : Option σ) ≠ some (y i) := by simpa using hv
  simp [oracleMap, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none v) hv']

/-- The neighbors of `v` are the labels `F v α` other than `v`; port `j` of the adjacency list
is the `j`-th of them in increasing label order, `none` past the degree. -/
example {n : ℕ} (F : Label n → Color → Label n) (v u : Label n) (j : Fin 3) :
    (u ∈ nbrSet F v ↔ (∃ α, F v α = u) ∧ u ≠ v) ∧
      adjOf F (v, j) = ((nbrSet F v).sort (· ≤ ·))[(j : ℕ)]? := by
  refine ⟨?_, rfl⟩
  simp [nbrSet, and_comm]

/-- A label without edges has no neighbors: every port is `none`. -/
example {n : ℕ} (F : Label n → Color → Label n) (v : Label n) (hv : ∀ α, F v α = v)
    (j : Fin 3) : adjOf F (v, j) = none := by
  have : nbrSet F v = ∅ := by
    ext u
    simp [nbrSet, hv, eq_comm]
  simp [adjOf, this]

/-- Height `1` (labels `0, …, 4`): a neighbor function whose row at label `0` is `[3, 1, 0]` by
color (colors `0` and `1` lead to `3` and `1`; color `2` is the fixed point, so no edge) and which
fixes every other label. Only that row matters for the ports of `0`, which list the neighbors `1, 3`
in increasing order: `1, 3, none`. The colors are not revealed. (This `F` is not a valid graph:
the reverse steps from `3` and `1` are absent.) -/
example : adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 0) = some 1 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 1) = some 3 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 2) = none := by
  have h : nbrSet (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) 0 =
      ({1, 3} : Finset (Label 1)) := by
    decide
  have hs : ({1, 3} : Finset (Label 1)).sort (· ≤ ·) = [1, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]
  simp only [adjOf, h, hs]
  decide

/-! ### The simulations -/

/-- **Value queries by word-XOR queries** (generic): if every value is a decoding `d i` of `k ≥ 1`
word answers `x (e i j)`, one algorithm `B`, fixed before the input, reproduces the success
probability of `q` value queries with `2kq` word-XOR queries, for every `q`, input and relation. -/
example {ι κ W ι' σ O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype W] [DecidableEq W] [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]
    {k : ℕ} (hk : 0 < k) (e : ι' → Fin k → ι) (d : ι' → (Fin k → Hot κ) → σ)
    (A : QAlg ι' σ O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg ι (Hot κ) O W'),
      ∀ (q : ℕ) (x : ι → Hot κ) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * k * q) x G =
          goodProb A.readout G (A.state (fun i => d i fun j => x (e i j)) q) :=
  exists_wordSim hk e d A

/-- **One value query costs two word-XOR queries**, for every neighbor function `F`. -/
example {n : ℕ} {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg (Query n) (Word n) O W'),
      ∀ (q : ℕ) (F : Label n → Color → Label n) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * q) (oracleOf F) G =
          goodProb A.readout G (A.state (Function.uncurry F) q) :=
  value_simulation A

/-- **One adjacency-list query costs six word-XOR queries**, for every neighbor function `F`. -/
example {n : ℕ} {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg (Query n) (Word n) O W'),
      ∀ (q : ℕ) (F : Label n → Color → Label n) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (6 * q) (oracleOf F) G =
          goodProb A.readout G (A.state (adjOf F) q) :=
  adjacency_simulation A

/-! ### The value oracle: the label table `(l, α) ↦ F l α` -/

/-- **Theorem 1.1 for the value oracle with `C = 48 · 10¹⁵`**. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => Function.uncurry (nbLabel σ))
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      48 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1_value hn W A hq

/-- **The value-oracle query bound with `c = 1/(36 · 10¹⁵)`**: average success at least `2/3`
under `D_sing n ⌊2n/3⌋`. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ (Dsing n (2 * n / 3)).avgSuccessProb A q
      (fun σ => Function.uncurry (nbLabel σ))
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (36 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_value hn W A hq hA

/-- **The value-oracle worst case with `c = 1/(36 · 10¹⁵)`**: success at least `2/3` on every
valid labelled welded trees graph of height `n` with entrance `0`. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (Function.uncurry F) q)) :
    1 / (36 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase_value hn W A hq hA

/-! ### The adjacency-list oracle `adjOf F` -/

/-- **Theorem 1.1 for the adjacency-list oracle with `C = 1296 · 10¹⁵`**. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => adjOf (nbLabel σ))
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      1296 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1_adjacency hn W A hq

/-- **The adjacency-list query bound with `c = 1/(108 · 10¹⁵)`**: average success at least `2/3`
under `D_sing n ⌊2n/3⌋`. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => adjOf (nbLabel σ))
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_adjacency hn W A hq hA

/-- **The adjacency-list worst case with `c = 1/(108 · 10¹⁵)`**: success at least `2/3` on every
valid labelled welded trees graph of height `n` with entrance `0`, seen through its adjacency
list. -/
example {n : ℕ} (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q)) :
    1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase_adjacency hn W A hq hA
