import QuantumQueryProblems.WeldedTrees.Lower.OracleModels
import QuantumQueryProblems.WeldedTrees.Upper.Basic
import QuantumQueryProblems.WeldedTrees.Upper.Exit
import QuantumQueryProblems.WeldedTrees.Upper.Collision

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the upper bounds (milestones UB0 and UB7)

The plan is `docs/welded-trees/UPPER_BOUND_PLAN.md`. Pathfinding matches the worst-case lower bounds
of `Lower/Main.lean` and `Lower/OracleModels.lean` up to a factor polynomial in `n`; exit finding is
its linear-query subroutine:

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
queries (`adjacency_simulation`, and `adjacency_value_simulation`, which decodes each port from the
three colored values with `valuePort`). The
tightness statements pair the pathfinding upper bound with the worst-case lower bounds; since a
shortest walk is a walk, both bounds apply to finding any walk and to finding a shortest one.

This file freezes the statements of milestone UB0, and every statement is proved. `exit_finding`
is proved in milestone UB5, from the option-valued law `exists_exitTrial` of `Upper/Exit.lean`,
padded to the headline count, and `path_finding` in milestone UB6, from `exists_pathAlg` of
`Upper/Collision.lean`, padded likewise. Milestone UB7 adds the decoding `valuePort` with
`valuePort_uncurry` and the value-oracle simulation `adjacency_value_simulation` (the library's
`exists_readsSim`), from which `exit_finding_value` and `path_finding_value` follow. The word-XOR
versions follow from the adjacency-list ones by `adjacency_simulation`, and the tightness
statements from the upper bounds and the proved worst-case lower bounds.

## Main statements

The success notion `IsShortestWalk` is defined in `Upper/Basic.lean`.

* `exit_finding`, `path_finding`: the adjacency-list upper bounds.
* `exit_finding_word`, `path_finding_word`, `exit_finding_value`, `path_finding_value`: the other
  two oracle models.
* `valuePort`, `valuePort_uncurry`, `adjacency_value_simulation`: one adjacency-list query from
  six value queries (milestone UB7).
* `pathfinding_tight_adjacency`, `pathfinding_tight_value`, `pathfinding_tight_word`: the upper and
  lower bounds together, for `n ≥ 16`.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-! ### The adjacency list -/

-- The proof's padded workspace nests the clocked workspace of `Upper/Exit.lean` once more; instance
-- search on its basis needs the larger size budget used there.
set_option synthInstance.maxSize 4096 in
/-- **Exit finding with `10⁴ (n + 1)` adjacency-list queries** ([Bel24, Theorem 8] and [BJY23,
Theorem 5.5]): one algorithm, fixed before the input, outputs the exit of every valid labelled
welded trees graph of height `n` with probability at least `2/3`. -/
theorem exit_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (10 ^ 4 * (n + 1))) := by
  -- Two verified trials (`exists_exitTrial`), with `none` read as `0`, padded with idle queries
  -- from `exitBudget n` to `10⁴ (n + 1)`; `207/256 ≥ 2/3`.
  obtain ⟨T, hq, hT⟩ := exists_exitTrial n
  let g := fun o : Option (Label n) => o.getD 0
  let A := T.alg.postcomp g
  let k := 10 ^ 4 * (n + 1) - T.q
  have hlen : T.q + k = 10 ^ 4 * (n + 1) := by
    have := exitBudget_le n
    omega
  refine ⟨_, inferInstance, inferInstance, padAlg A T.q k, ?_⟩
  intro F e hF
  rw [goodProb_eq, ← hlen]
  change 2 / 3 ≤ (padAlg A T.q k).prob (adjOf F) (T.q + k) e
  rw [padAlg_prob]
  have hm := qProb_comp_ge g T.alg.readout (T.alg.state (adjOf F) T.q) (some e)
  calc (2 : ℝ) / 3 ≤ 207 / 256 := by norm_num
    _ ≤ T.pr (adjOf F) (some e) := (hT F e hF).1
    _ ≤ A.prob (adjOf F) T.q e := by simpa [A, g, OTrial.pr, QAlg.prob] using hm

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
  -- `exists_pathAlg` (`pathBudget n` queries), padded with idle queries to the headline count
  -- (`pathBudget_le_floor`); padding keeps the readout, so the success event is unchanged.
  obtain ⟨W, _, _, A, hA⟩ := exists_pathAlg n
  let Q := ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊
  let k := Q - pathBudget n
  have hlen : pathBudget n + k = Q := Nat.add_sub_of_le (pathBudget_le_floor n)
  refine ⟨_, inferInstance, inferInstance, padAlg A (pathBudget n) k, ?_⟩
  intro F e hF
  change 2 / 3 ≤ goodProb _ _ ((padAlg A (pathBudget n) k).state (adjOf F) Q)
  rw [← hlen, padAlg_state]
  let test := fun h => decide (IsShortestWalk F 0 (A.readout h) e)
  change 2 / 3 ≤ qProb (dropCtrl test) (embedCtrl false (A.state (adjOf F) (pathBudget n))) true
  rw [qProb_embedCtrl]
  exact hA F e hF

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

/-- **Decoding a port from the three colored values** at `v` (milestone UB7): port `j` is the
`j`-th (from `0`) of the distinct labels `ls α` other than `v`, in increasing order, and `none` if
there are at most `j` of them. The label-valued analogue of `adjPort`, which decodes the same port
from word answers. -/
def valuePort (v : Label n) (j : Fin 3) (ls : Color → Label n) : Option (Label n) :=
  (((Finset.univ.image ls).erase v).sort (· ≤ ·))[j.val]?

/-- On the value oracle's answers at `v`, the decoding is the adjacency list, for every neighbor
function `F`. -/
theorem valuePort_uncurry (F : Label n → Color → Label n) (p : Label n × Fin 3) :
    valuePort p.1 p.2 (fun α => Function.uncurry F (p.1, α)) = adjOf F p := by
  -- Both sides are the `j`-th entry of the sorted set `(univ.image (F v)).erase v` (`adjOf` and
  -- `nbrSet` in `Lower/OracleModels.lean`), so they agree by unfolding.
  rcases p with ⟨v, j⟩
  rfl

/-- **One adjacency-list query costs six value queries** (milestone UB7; the library's
`exists_readsSim` with the three non-adaptive reads `(v, α)`, `α ∈ Color`, decoded by
`valuePort`). Every algorithm `A` making queries to the adjacency list `adjOf F` has a simulation
`B` on a finite workspace `W'`, independent of `F`, such that for every `q`, every neighbor
function `F` and every relation `G` on outputs, `B` after `6q` value queries to the label table
`Function.uncurry F` succeeds with the probability that `A` after `q` adjacency queries succeeds. -/
theorem adjacency_value_simulation {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W')
      (B : QAlg (Label n × Color) (Label n) O W'),
      ∀ (q : ℕ) (F : Label n → Color → Label n) (G : O → Prop) [DecidablePred G],
        goodProb B.readout G (B.state (Function.uncurry F) (6 * q)) =
          goodProb A.readout G (A.state (adjOf F) q) := by
  -- `exists_readsSim` with `k = 3` reads: port `p` reads the labels `(p.1, α)`, `α ∈ Color`, and
  -- is decoded by `valuePort p.1 p.2`; it costs `2 · 3 · q` queries. The simulated oracle is
  -- `adjOf F` by `valuePort_uncurry`, which `congr` closes by unfolding.
  obtain ⟨W', f, dec, B, h⟩ := exists_readsSim (k := 3) (by decide)
    (fun p α => (p.1, α)) (fun p => valuePort p.1 p.2) A
  refine ⟨W', f, dec, B, fun q F G _ => ?_⟩
  have hq : 6 * q = 2 * 3 * q := by ring
  rw [hq, h q (Function.uncurry F) G]
  congr 3

/-- **Exit finding with `6 · 10⁴ (n + 1)` value queries** to the label table `(l, α) ↦ F l α`. -/
theorem exit_finding_value (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Color) (Label n) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e)
          (A.state (Function.uncurry F) (6 * (10 ^ 4 * (n + 1)))) := by
  obtain ⟨W, _, _, A, hA⟩ := exit_finding n
  obtain ⟨W', _, _, B, hB⟩ := adjacency_value_simulation A
  exact ⟨W', inferInstance, inferInstance, B, fun F e hF => (hA F e hF).trans_eq (hB _ F _).symm⟩

open scoped Classical in
/-- **Pathfinding with `6 ⌊10⁴ (n + 1) 2^{n/3}⌋` value queries** to the label table. -/
theorem path_finding_value (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Color) (Label n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (Function.uncurry F)
            (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)) := by
  obtain ⟨W, _, _, A, hA⟩ := path_finding n
  obtain ⟨W', _, _, B, hB⟩ := adjacency_value_simulation A
  exact ⟨W', inferInstance, inferInstance, B, fun F e hF => (hA F e hF).trans_eq (hB _ F _).symm⟩

/-! ### Tightness -/

open scoped Classical in
/-- **Pathfinding is `2^{n/3}` up to a polynomial factor, with the adjacency list**: for `n ≥ 16`,
some algorithm outputs a shortest entrance–exit walk on every valid instance with probability at
least `2/3` from `⌊10⁴ (n + 1) 2^{n/3}⌋` queries, and every algorithm that outputs an entrance–exit
walk on every valid instance with probability at least `2/3` from `q ≥ 1` queries has
`q ≥ (2^n/(n + 1))^{1/3}/(108 · 10¹⁵)`. -/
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
/-- **Pathfinding is `2^{n/3}` up to a polynomial factor, with the value oracle** (`n ≥ 16`): the
value-oracle upper bound, and `q ≥ (2^n/(n + 1))^{1/3}/(36 · 10¹⁵)` for every algorithm that
outputs an entrance–exit walk on every valid instance with probability at least `2/3` from `q ≥ 1`
queries. -/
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
(`n ≥ 16`): the word-XOR upper bound, and `q ≥ (2^n/(n + 1))^{1/3}/(18 · 10¹⁵)` for every algorithm
that outputs an entrance–exit walk on every valid instance with probability at least `2/3` from
`q ≥ 1` queries. -/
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
