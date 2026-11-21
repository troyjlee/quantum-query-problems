import QuantumQueryProblems.WeldedTrees.Lower.OracleModels

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the upper bounds (statements of milestone UB0)

The plan is `docs/welded-trees/UPPER_BOUND_PLAN.md`. Two algorithmic results match the lower bounds
of `Lower/Main.lean` and `Lower/OracleModels.lean`:

* **Exit finding** (the welded tree problem): from the entrance `0`, output the label of the exit
  with `10⁴ (n + 1)` queries, by Belovs's discrete-time quantum walk (arXiv:2404.19476, Theorem 8)
  run through the transducer theorem of Belovs, Jeffery and Yolcu (arXiv:2311.15873, Theorem 5.5).
* **Pathfinding**: output a shortest entrance–exit walk with `⌊10⁴ (n + 1) 2^{n/3}⌋` queries, after
  the sketch in [WT26, §1]: find the exit, walk from both roots to the leaves, and search for a
  pair of joined leaves.

The oracle is the adjacency list `adjOf F` of `Lower/OracleModels.lean` (ports in increasing label
order, `none` past the degree), queried with the library's standard swap oracle (`QAlg.state`).
Success is judged on **every** valid labelled welded trees graph `IsWeldedTrees n F 0 e`, with the
algorithm, its workspace and its query count fixed before `F` and `e`, for **every** height `n`
(height `1` is vacuous: `Label 1` has five elements, the graph six vertices; at height `0` the exit
is always `1`). The query counts in the statements are the headline bounds; the constructions use
fewer queries (the plan's `7680 (n + 1) + 6` and `pathBudget n`) and are padded with idle queries.

The word-XOR oracle of the paper and the value oracle `Function.uncurry F` follow at six times the
queries (`adjacency_simulation`, and a simulation of adjacency queries by value queries). The
tightness statements pair the pathfinding upper bound with the worst-case lower bounds; since a
shortest walk is a walk, both bounds apply to finding any walk and to finding a shortest one.

This file freezes the statements. The four statements `exit_finding`, `path_finding`,
`exit_finding_value` and `path_finding_value` are deferred to milestones UB5–UB7 (`sorry`); the
word-XOR versions follow from the adjacency-list ones by `adjacency_simulation`, and the tightness
statements from the upper bounds and the proved worst-case lower bounds.

## Main definitions and statements

* `IsShortestWalk F z p e`: `p` is a walk from `z` to `e` no longer than any other.
* `exit_finding`, `path_finding`: the adjacency-list upper bounds.
* `exit_finding_word`, `path_finding_word`, `exit_finding_value`, `path_finding_value`: the other
  two oracle models.
* `pathfinding_tight_adjacency`, `pathfinding_tight_value`, `pathfinding_tight_word`: the upper and
  lower bounds together, for `n ≥ 16`.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-- **A shortest walk** from `z` to `e` along `F`: a walk (`IsWalk`, label-only, the start omitted)
that is no longer than any walk from `z` to `e`. -/
def IsShortestWalk (F : Label n → Color → Label n) (z : Label n) (p : List (Label n))
    (e : Label n) : Prop :=
  IsWalk F z p e ∧ ∀ p' : List (Label n), IsWalk F z p' e → p.length ≤ p'.length

/-- A shortest walk is a walk. -/
theorem IsShortestWalk.isWalk {F : Label n → Color → Label n} {z e : Label n}
    {p : List (Label n)} (h : IsShortestWalk F z p e) : IsWalk F z p e :=
  h.1

/-! ### The adjacency list -/

/-- **Exit finding with `10⁴ (n + 1)` adjacency-list queries** ([Bel24, Theorem 8] and [BJY23,
Theorem 5.5]): one algorithm, fixed before the input, outputs the exit of every valid labelled
welded trees graph of height `n` with probability at least `2/3`. -/
theorem exit_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (10 ^ 4 * (n + 1))) := by
  sorry

open scoped Classical in
/-- **Pathfinding with `⌊10⁴ (n + 1) 2^{n/3}⌋` adjacency-list queries** ([WT26, §1]): one
algorithm, fixed before the input, outputs a shortest entrance–exit walk of every valid labelled
welded trees graph of height `n` with probability at least `2/3`. -/
theorem path_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊) := by
  sorry

/-! ### The word-XOR oracle and the value oracle -/

/-- **Exit finding with `6 · 10⁴ (n + 1)` word-XOR queries** (the paper's oracle). -/
theorem exit_finding_word (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Query n) (Word n) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A (6 * (10 ^ 4 * (n + 1))) (oracleOf F) (fun l => l = e) := by
  obtain ⟨W, _, _, A, hA⟩ := exit_finding n
  obtain ⟨W', _, _, B, hB⟩ := adjacency_simulation A
  exact ⟨W', inferInstance, inferInstance, B, fun F e hF => (hA F e hF).trans_eq (hB _ F _).symm⟩

open scoped Classical in
/-- **Pathfinding with `6 ⌊10⁴ (n + 1) 2^{n/3}⌋` word-XOR queries** (the paper's oracle). -/
theorem path_finding_word (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
          (oracleOf F) (fun p => IsShortestWalk F 0 p e) := by
  obtain ⟨W, _, _, A, hA⟩ := path_finding n
  obtain ⟨W', _, _, B, hB⟩ := adjacency_simulation A
  exact ⟨W', inferInstance, inferInstance, B, fun F e hF => (hA F e hF).trans_eq (hB _ F _).symm⟩

/-- **Exit finding with `6 · 10⁴ (n + 1)` value queries** to the label table `(l, α) ↦ F l α`. -/
theorem exit_finding_value (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Color) (Label n) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e)
          (A.state (Function.uncurry F) (6 * (10 ^ 4 * (n + 1)))) := by
  sorry

open scoped Classical in
/-- **Pathfinding with `6 ⌊10⁴ (n + 1) 2^{n/3}⌋` value queries** to the label table. -/
theorem path_finding_value (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Color) (Label n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (Function.uncurry F)
            (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)) := by
  sorry

/-! ### Tightness -/

open scoped Classical in
/-- **Pathfinding is `2^{n/3}` up to a polynomial factor, with the adjacency list**: for `n ≥ 16`,
some algorithm outputs a shortest entrance–exit walk on every valid instance with probability at
least `2/3` from `⌊10⁴ (n + 1) 2^{n/3}⌋` queries, and every algorithm that outputs an entrance–exit
walk on every valid instance with probability at least `2/3` makes at least
`(2^n/(n + 1))^{1/3}/(108 · 10¹⁵)` queries. -/
theorem pathfinding_tight_adjacency (hn : 16 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) (q : ℕ), 1 ≤ q →
      (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q)) →
      1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  ⟨path_finding n, fun W _ _ A _ hq hA => query_lower_bound_worstCase_adjacency hn W A hq hA⟩

open scoped Classical in
/-- **Pathfinding is `2^{n/3}` up to a polynomial factor, with the value oracle** (`n ≥ 16`). -/
theorem pathfinding_tight_value (hn : 16 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Color) (Label n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (Function.uncurry F)
            (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊))) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
      (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (Function.uncurry F) q)) →
      1 / (36 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  ⟨path_finding_value n, fun W _ _ A _ hq hA => query_lower_bound_worstCase_value hn W A hq hA⟩

open scoped Classical in
/-- **Pathfinding is `2^{n/3}` up to a polynomial factor, with the paper's word-XOR oracle**
(`n ≥ 16`). -/
theorem pathfinding_tight_word (hn : 16 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
          (oracleOf F) (fun p => IsShortestWalk F 0 p e)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (A : QAlg (Query n) (Word n) (List (Label n)) W)
      (q : ℕ), 1 ≤ q →
      (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
      1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  ⟨path_finding_word n, fun W _ _ A _ hq hA => query_lower_bound_worstCase_explicit hn W A hq hA⟩

end QuantumQueryProblems.WeldedTrees.Upper
