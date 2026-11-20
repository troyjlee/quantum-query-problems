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
