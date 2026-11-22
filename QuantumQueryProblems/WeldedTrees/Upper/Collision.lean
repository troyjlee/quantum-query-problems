import QuantumQueryProblems.WeldedTrees.Upper.Layers
import QuantumQueryProblems.WeldedTrees.Upper.Exit
import QuantumQueryComplexity.Quantum.DecisionTree
import QuantumQueryComplexity.Quantum.AdaptiveRun
import QuantumQueryComplexity.Quantum.Amplitude.Search
import Mathlib.Data.Fintype.Vector

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: pathfinding (statements of milestone UB6)

Pathfinding with `O(n · 2^{n/3})` adjacency-list queries: §3.6 of
`docs/welded-trees/UPPER_BOUND_PLAN.md`, after the sketch in [WT26, §1]. Find the exit, walk from
the entrance to `2^a` leaves, where `a = ⌈n/3⌉`, and search the leaves reached from the exit for one
joined to a stored leaf by a weld edge; the two walks and that edge form a shortest walk.

The parameters are `a = leftBits n = ⌈n/3⌉` and `b = searchBits n = ⌈(n − a)/2⌉`. Bit strings are
read least significant bit first (`bitsOf m i`: the `m` lowest bits of `i`), and a nonbacktracking
walk takes, at each step, the smallest (`false`) or second smallest (`true`) neighbor other than
the previous label, and stays at the current label when that neighbor is absent (UB3's `nbWalk`,
`nbEnd`; on the root-to-leaf walks of a valid instance it is always present).

## The stages

* **Stage 0: the exit** (milestone UB5). `exists_exitTrial` makes `exitBudget n` queries and
  outputs `some e` with probability at least `207/256`, and never a wrong label.
* **Stage 1: the left walks.** For each of the `2^a` words `leftWord n b` (the `a` bits of `b`,
  then zeros), the `n` labels of the nonbacktracking walk from the entrance (`leftWalks`). Each walk
  reads the three ports of its first `n` labels, the entrance included: `3n · 2^a` queries, and
  the output is exact (`realizes_leftWalks`, the library's decision trees, G1). At positive height
  the leaves (`walkLeaves`) are `2^a` distinct labels of column `n`.
* **Stage 2: the search.** A string `r < 2^n` is **marked** (`markedBit`) when the end `y_r` of the
  walk from the exit along the `n` bits of `r` (a leaf of column `n + 1`) has a neighbor among the
  stored leaves. A decision tree reads it with `3 (n + 1)` queries: the walk, then the three ports
  of `y_r`. By Hall's condition for the weld (UB3) at least `2^a` strings are marked
  (`le_markedCount`). The library's `searchAlg` with `m = 2^b` rounds satisfies `m · √(2^a/2^n) ≥ 1`
  (`one_le_searchRounds`), so it returns a string with probability at least `2/3` and never an
  unmarked one. Its `searchBudget m = 8m` queries to the marked bits are simulated by the library's
  derived oracles (`exists_treeSim`, G2) with `2 · 3 (n + 1)` adjacency-list queries each
  (`exists_searchOnce`). Two searches (`firstOf`) fail with probability at most `1/9`
  (`exists_searchTrial`).
* **Stage 3: the splice.** From a marked `r`, recompute the right walk `R` from the exit and read
  the ports of its end `y_r` (`3 (n + 1)` queries, `realizes_spliceOut`); pick the first stored walk
  `L` whose leaf is a neighbor of `y_r`, and output `L ++ (e :: R).reverse` (`spliceOut`): the left
  walk, then `y_r`, the right walk back, and `e`, `2n + 1` labels. It is a shortest walk from the
  entrance to the exit (`isShortestWalk_spliceOut`, from UB3's `isShortestWalk_splice`).

Stages 1–3 form an algorithm built from the exit `e` that, on every valid instance with exit `e`,
outputs a shortest walk with probability at least `8/9` (`exists_collisionAlg`): the library's
`Realizes.bind` composes the exact stages 1 and 3 with the search trial chosen by the stored walks.
`Realizes.bind` then runs it on the outcome of stage 0, over the finite set of valid instances:
the success probability is at least `(207/256) · (8/9) = 23/32 ≥ 2/3`, with
`pathBudget n = exitBudget n + collisionBudget n` queries (`exists_pathAlg`). At height `0` the
constant output `[1]` is a shortest walk (`isShortestWalk_zero`), and height `1` has no valid
instance, so `exists_pathAlg` holds at every height.

The budget is

```text
pathBudget n = 7680 (n + 1) + 6 + 3n · 2^a + 2 · 2 · 3 (n + 1) · 8 · 2^b + 3 (n + 1)
             ≤ 10⁴ (n + 1) · 2^{n/3}
```

(`pathBudget_eq`, `pathBudget_le`), since `2^a ≤ 2 · 2^{n/3}` and `2^b ≤ √2 · 2^{n/3}`; for example
`23 643` queries at height `2` (`⌊10⁴ · 3 · 2^{2/3}⌋ = 47 622`). The endpoint `path_finding` of
milestone UB0 (`Upper/Main.lean`) follows by padding with idle queries (the library's `padAlg`) to
the headline count (`pathBudget_le_floor`).

## Main statements

* `leftBits`, `searchBits`, `searchStageBudget`, `collisionBudget`, `pathBudget`, with
  `one_le_searchRounds`, `pathBudget_eq`, `pathBudget_le`, `pathBudget_le_floor`.
* `bitsOf`, `leftWord`, `leftWalks`, `walkLeaves`: stage 1, and `realizes_leftWalks`.
* `markedBit`, `le_markedCount`: the derived input of stage 2 and the count of marked strings.
* `exists_searchOnce`, `exists_searchTrial`: one search, and two.
* `spliceOut`, `realizes_spliceOut`, `isShortestWalk_spliceOut`: stage 3.
* `exists_collisionAlg`: stages 1–3 from a known exit.
* `isShortestWalk_zero`, `exists_pathAlg`: pathfinding at every height, with `pathBudget n`
  queries.

## Status

Milestone UB6, statements for review: the proofs are `sorry`, except `leftBits_le` and
`length_leftWord`, which the definition of `leftWalks` uses.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-! ### Parameters and budgets -/

/-- **`a = ⌈n/3⌉`**: the left walks follow `2^a` bit strings. -/
def leftBits (n : ℕ) : ℕ := (n + 2) / 3

/-- **`b = ⌈(n − a)/2⌉`**: each search runs amplitude amplification with `m = 2^b` rounds, so that
`m · √(2^a/2^n) ≥ 1`. -/
def searchBits (n : ℕ) : ℕ := (n - leftBits n + 1) / 2

/-- **The cost of stage 2**: two searches (`firstOf`), each making `searchBudget (2^b) = 8 · 2^b`
queries to the marked bits, each simulated with `2 · 3 (n + 1)` adjacency-list queries. -/
def searchStageBudget (n : ℕ) : ℕ := 2 * (2 * (3 * (n + 1)) * searchBudget (2 ^ searchBits n))

/-- **The cost of stages 1–3**: `3n · 2^a` for the left walks, the search, and `3 (n + 1)` for the
splice. -/
def collisionBudget (n : ℕ) : ℕ := 3 * n * 2 ^ leftBits n + searchStageBudget n + 3 * (n + 1)

/-- **The pathfinding budget**: exit finding (`exitBudget n`), then stages 1–3. -/
def pathBudget (n : ℕ) : ℕ := exitBudget n + collisionBudget n

/-- `a ≤ n`. -/
theorem leftBits_le (n : ℕ) : leftBits n ≤ n := by
  unfold leftBits
  omega

/-- **The search has enough rounds**: with `2^a` marked strings among `2^n`, `m = 2^b` satisfies
`m · √(2^a/2^n) ≥ 1` (the hypothesis of the library's `two_thirds_le_searchReturnProb`), since
`2b + a ≥ n`. -/
theorem one_le_searchRounds (n : ℕ) :
    1 ≤ ((2 ^ searchBits n : ℕ) : ℝ) *
      Real.sqrt (((2 ^ leftBits n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
  sorry

/-- **The pathfinding budget**, expanded: `7680 (n + 1) + 6` (exit finding), `3n · 2^a` (the left
walks), `96 (n + 1) · 2^b` (two searches of `8 · 2^b` simulated queries of `6 (n + 1)` queries each)
and `3 (n + 1)` (the splice). -/
theorem pathBudget_eq (n : ℕ) :
    pathBudget n = 7680 * (n + 1) + 6 + 3 * n * 2 ^ leftBits n +
      96 * (n + 1) * 2 ^ searchBits n + 3 * (n + 1) := by
  sorry

/-- **The pathfinding budget is at most `10⁴ (n + 1) · 2^{n/3}`** (a real power, as in the
endpoint `path_finding`). -/
theorem pathBudget_le (n : ℕ) :
    (pathBudget n : ℝ) ≤ 10 ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3) := by
  sorry

/-- **The pathfinding budget is at most the headline count** `⌊10⁴ (n + 1) · 2^{n/3}⌋` of
`path_finding`. -/
theorem pathBudget_le_floor (n : ℕ) :
    pathBudget n ≤ ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ := by
  sorry

/-! ### Stage 1: the left walks -/

/-- **The `m` lowest bits of `i`**, least significant first. For `i < 2^m` they determine `i`, and
every bit list of length `m` arises from exactly one such `i`. -/
def bitsOf (m i : ℕ) : List Bool := List.ofFn fun j : Fin m => i.testBit j

/-- **The left words**: the `a` bits of `b`, then `n − a` zeros. They are `2^a` distinct bit lists
of length `n`. -/
def leftWord (n : ℕ) (b : Fin (2 ^ leftBits n)) : List Bool :=
  bitsOf (leftBits n) b ++ List.replicate (n - leftBits n) false

/-- A left word has `n` bits. -/
theorem length_leftWord (n : ℕ) (b : Fin (2 ^ leftBits n)) : (leftWord n b).length = n := by
  have := leftBits_le n
  simp only [leftWord, bitsOf, List.length_append, List.length_ofFn, List.length_replicate]
  omega

/-- **The left walks** (the outcome of stage 1): for each `b < 2^a`, the `n` labels of the
nonbacktracking walk from the entrance along `leftWord n b` (the entrance omitted). On a valid
instance of positive height it ends at a leaf of column `n`, and different `b` give different
leaves (UB3's `isWalk_nbWalk_entrance`, `nbEnd_entrance_injOn`). -/
def leftWalks (F : Label n → Color → Label n) (b : Fin (2 ^ leftBits n)) :
    List.Vector (Label n) n :=
  ⟨nbWalk F 0 (leftWord n b), by rw [length_nbWalk, length_leftWord]⟩

/-- **The leaves of stored walks**: the last label of each (the entrance `0` for an empty walk). On
the left walks they are the ends `nbEnd F 0 (leftWord n b)` (UB3's `getLastD_nbWalk`). -/
def walkLeaves {k : ℕ} (w : Fin k → List.Vector (Label n) n) (b : Fin k) : Label n :=
  (w b).toList.getLastD 0

/-- **Stage 1 costs what it reads** (the library's `ReadTree.realizes`, G1): on every input, one
algorithm makes `3n · 2^a` adjacency-list queries and outputs the left walks with probability one.
Each of the `2^a` walks reads the three ports of each of its first `n` labels; the next label is
computed from the answers. Stated for any finite promise `G : X → (neighbor functions)`, so that it
enters `Realizes.bind`. -/
theorem realizes_leftWalks {X : Type} [Fintype X] (G : X → Label n → Color → Label n) :
    Realizes (fun x => adjOf (G x)) (3 * n * 2 ^ leftBits n)
      (fun x w => if w = leftWalks (G x) then (1 : ℝ) else 0) := by
  sorry

/-! ### Stage 2: the search -/

/-- **The marked bits** (the derived input of stage 2): the string `r < 2^n` is marked when the
end of the nonbacktracking walk from `e` along the `n` bits of `r` has a neighbor among the labels
`xs b`. With the exit as `e` and the stored leaves as `xs`, that end is a leaf `y_r` of column
`n + 1`, and a marked `r` is joined to a stored leaf by a weld edge. -/
def markedBit (F : Label n → Color → Label n) (e : Label n) {k : ℕ} (xs : Fin k → Label n)
    (r : Fin (2 ^ n)) : Bool :=
  decide (∃ b, xs b ∈ nbrSet F (nbEnd F e (bitsOf n r)))

/-- **At least `2^a` strings are marked** on a valid instance of positive height: the `2^a` stored
leaves are distinct labels of column `n`, so by Hall's condition for the weld
(`card_le_card_weldNbrs`) they have at least `2^a` neighbors in column `n + 1`, and each of those
is the end of the right walk along exactly one string (`exists_nbEnd_exit`, `nbEnd_exit_injOn`). -/
theorem le_markedCount (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) :
    2 ^ leftBits n ≤ markedCount (markedBit F e (walkLeaves (leftWalks F))) := by
  sorry

/-- **One search** (the library's `searchAlg` with `2^b` rounds, through `exists_treeSim`, G2):
an algorithm built from `e` and the labels `xs`, with `2 · 3 (n + 1) · 8 · 2^b` adjacency-list
queries, such that on **every** neighbor function `F` with at least `2^a` marked strings it fails
(`none`) with probability at most `1/3` and never returns an unmarked string. Each query to the
marked bits is simulated by a decision tree of depth `3 (n + 1)`: the walk from `e` (three ports at
each of its first `n` labels), then the three ports of its end. -/
theorem exists_searchOnce (n : ℕ) (e : Label n) {k : ℕ} (xs : Fin k → Label n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Fin (2 ^ n)),
      T.q = 2 * (3 * (n + 1)) * searchBudget (2 ^ searchBits n) ∧
      ∀ F : Label n → Color → Label n, 2 ^ leftBits n ≤ markedCount (markedBit F e xs) →
        T.pr (adjOf F) none ≤ 1 / 3 ∧
        ∀ r, markedBit F e xs r = false → T.pr (adjOf F) (some r) = 0 := by
  sorry

/-- **Two searches** (`firstOf`): `searchStageBudget n` queries; on every `F` with at least `2^a`
marked strings, failure with probability at most `(1/3)² = 1/9`, and never an unmarked string. -/
theorem exists_searchTrial (n : ℕ) (e : Label n) {k : ℕ} (xs : Fin k → Label n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Fin (2 ^ n)),
      T.q = searchStageBudget n ∧
      ∀ F : Label n → Color → Label n, 2 ^ leftBits n ≤ markedCount (markedBit F e xs) →
        T.pr (adjOf F) none ≤ 1 / 9 ∧
        ∀ r, markedBit F e xs r = false → T.pr (adjOf F) (some r) = 0 := by
  sorry

/-! ### Stage 3: the splice -/

/-- **The output of stage 3** on the search outcome. For `some r`: the right walk `R` from `e` along
the `n` bits of `r`, ending at `y`; the first stored walk `L` (in the order of `b`) whose leaf is a
neighbor of `y`; and `L ++ (e :: R).reverse`, that is the left walk, then `y`, the right walk back
and `e`. With no such stored walk, or for `none`, the empty list. -/
def spliceOut (F : Label n → Color → Label n) (e : Label n) {k : ℕ}
    (w : Fin k → List.Vector (Label n) n) : Option (Fin (2 ^ n)) → List (Label n)
  | none => []
  | some r =>
    match (List.finRange k).find? fun b =>
        decide (walkLeaves w b ∈ nbrSet F (nbEnd F e (bitsOf n r))) with
    | some b => (w b).toList ++ (e :: nbWalk F e (bitsOf n r)).reverse
    | none => []

/-- **Stage 3 costs what it reads** (G1): for given `e`, stored walks `w` and search outcome `o`,
on every input, one algorithm makes `3 (n + 1)` adjacency-list queries (the walk from `e`, then the
three ports of its end) and outputs `spliceOut` with probability one. -/
theorem realizes_spliceOut {X : Type} [Fintype X] (G : X → Label n → Color → Label n)
    (e : Label n) {k : ℕ} (w : Fin k → List.Vector (Label n) n) (o : Option (Fin (2 ^ n))) :
    Realizes (fun x => adjOf (G x)) (3 * (n + 1))
      (fun x p => if p = spliceOut (G x) e w o then (1 : ℝ) else 0) := by
  sorry

/-- **The splice is a shortest walk**: on a valid instance of positive height, for a string `r`
marked by the left leaves, stage 3 on the left walks outputs a shortest walk from the entrance to
the exit (UB3's `isShortestWalk_splice`). -/
theorem isShortestWalk_spliceOut (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) {r : Fin (2 ^ n)}
    (hr : markedBit F e (walkLeaves (leftWalks F)) r = true) :
    IsShortestWalk F 0 (spliceOut F e (leftWalks F) (some r)) e := by
  sorry

/-! ### Assembly -/

open scoped Classical in
/-- **Stages 1–3 from a known exit**: for `n ≥ 1` and every label `e`, an algorithm built from
`e`, with `collisionBudget n` queries, outputs a shortest walk from the entrance to `e` with
probability at least `8/9` on every valid instance with exit `e`. It runs stage 1, the search
trial of the stored leaves, and stage 3 on the stored walks and the search outcome
(`Realizes.bind`). -/
theorem exists_collisionAlg (hn : 1 ≤ n) (e : Label n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ F : Label n → Color → Label n, IsWeldedTrees n F 0 e →
        8 / 9 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) (collisionBudget n)) := by
  sorry

/-- **Height `0`**: the exit is the only other label, joined to the entrance, so `[e]` is a shortest
walk. -/
theorem isShortestWalk_zero {F : Label 0 → Color → Label 0} {e : Label 0}
    (hF : IsWeldedTrees 0 F 0 e) : IsShortestWalk F 0 [e] e := by
  sorry

open scoped Classical in
/-- **Pathfinding with `pathBudget n` adjacency-list queries**, at every height: one algorithm,
fixed before the input, outputs a shortest walk from the entrance to the exit with probability at
least `2/3` on every valid instance. For `n ≥ 1`, `Realizes.bind` runs `exists_collisionAlg` on the
outcome of `exists_exitTrial`, over the finite set of valid instances:
`(207/256) · (8/9) = 23/32 ≥ 2/3`. At height `0` the constant output `[1]`, padded. -/
theorem exists_pathAlg (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) (pathBudget n)) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Upper
