import QuantumQueryProblems.WeldedTrees.Lower.OracleModels
import QuantumQueryProblems.WeldedTrees.Upper.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: valid instances as layered graphs (statements of milestone UB3)

The combinatorial facts about valid instances (`IsWeldedTrees`) that the upper-bound algorithms
use: §3.1 of `docs/welded-trees/UPPER_BOUND_PLAN.md`. They are stated for a neighbor function `F`
on labels, an entrance `0` and an exit `e`, either through `IsWeldedTrees n F 0 e` or through its
two parts: the involutions `∀ l α, F (F l α) α = l` and a column function `col` with
`IsColumnFn n F 0 e col` (the conditions of `IsWeldedTrees` after its existential).

* **No parallel edges** at positive height: two colors at a label never lead to the same other
  label (`eq_of_nbLabel_eq`). So the neighbor sets `nbrSet` of the adjacency list have the
  degrees of the graph.
* **Columns and layers:** neighbors lie in adjacent columns (`col_of_mem_nbrSet`), a vertex of
  column `c` has `upDeg n c` neighbors in column `c + 1` and `downDeg n c` in column `c − 1`
  (`card_nbrSet_up`, `card_nbrSet_down`), labels outside the columns are isolated
  (`nbrSet_eq_empty`), column `c` has `2^{min(c, 2n+1−c)}` labels (`card_column`) and the layer
  between columns `c` and `c + 1` has `2^{min(c+1, 2n+1−c)}` edges (`card_layer`).
* **The exit test:** the exit is the only label `u ≠ 0` whose port `1` is a label and whose port
  `2` is `none` (`exitTest_iff`).
* **Distance:** every walk from `0` to `e` has at least `2n + 1` labels
  (`two_mul_add_one_le_length`), so a walk with `2n + 1` labels is shortest
  (`isShortestWalk_of_length`); a shortest walk visits no label twice, its start included
  (`IsShortestWalk.nodup`).
* **Nonbacktracking walks** (`nbStep`, `nbPair`, `nbWalk`, `nbEnd`, `nbParent`): at each step, the
  `b`-th smallest neighbor other than the previous label. From `0` a walk of `n` steps descends
  to column `n`, from `e` to column `n + 1` (`isWalk_nbWalk_entrance`, `isWalk_nbWalk_exit`); the
  end is a bijection between bit lists of length `n` and the column (`nbEnd_entrance_injOn`,
  `exists_nbEnd_entrance`, and the same for the exit); the neighbors of a right end other than its
  parent are its weld neighbors (`nbrSet_erase_nbParent_exit`).
* **The weld:** Hall's condition, `|S| ≤ |N(S) ∩ col⁻¹(n + 1)|` for `S ⊆ col⁻¹(n)`
  (`card_le_card_weldNbrs`).
* **The assembled path:** a left walk, a weld edge and a reversed right walk form a shortest
  walk from `0` to `e` (`isShortestWalk_splice`).

All proofs except `isShortestWalk_of_length` (a consequence of the distance bound) are deferred to
the UB3 proof loop; this file freezes the statements.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-! ### Column functions -/

/-- **A column function** for `F` with entrance `entr` and exit `ext`: the conditions of
`IsWeldedTrees` after its existential (the entrance and the exit alone in columns `0` and
`2n + 1`, columns bounded by `2n + 1`, labels outside the columns isolated, edges between adjacent
columns, the degrees `upDeg`/`downDeg`, a connected weld). -/
def IsColumnFn (n : ℕ) (F : Label n → Color → Label n) (entr ext : Label n)
    (col : Label n → Option ℕ) : Prop :=
  (∀ l, col l = some 0 ↔ l = entr) ∧
  (∀ l, col l = some (2 * n + 1) ↔ l = ext) ∧
  (∀ l c, col l = some c → c ≤ 2 * n + 1) ∧
  (∀ l α, col l = none → F l α = l) ∧
  (∀ l c α, col l = some c → F l α ≠ l →
    col (F l α) = some (c + 1) ∨ ∃ c', col (F l α) = some c' ∧ c' + 1 = c) ∧
  (∀ l c, col l = some c →
    (Finset.univ.filter fun α => F l α ≠ l ∧ col (F l α) = some (c + 1)).card = upDeg n c ∧
    (Finset.univ.filter fun α => F l α ≠ l ∧
      ∃ c', col (F l α) = some c' ∧ c' + 1 = c).card = downDeg n c) ∧
  (∀ l l', (col l = some n ∨ col l = some (n + 1)) → (col l' = some n ∨ col l' = some (n + 1)) →
    (SimpleGraph.fromRel fun a b =>
      col a = some n ∧ col b = some (n + 1) ∧ ∃ α, F a α = b).Reachable l l')

/-- `IsWeldedTrees` is the involutions together with a column function. -/
theorem isWeldedTrees_iff {F : Label n → Color → Label n} {entr ext : Label n} :
    IsWeldedTrees n F entr ext ↔
      (∀ l α, F (F l α) α = l) ∧ ∃ col, IsColumnFn n F entr ext col :=
  Iff.rfl

/-! ### No parallel edges -/

/-- **No parallel edges at positive height**: two colors leading from `l` to the same other label
are equal. -/
theorem eq_of_nbLabel_eq (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) {l : Label n} {α β : Color} (hα : F l α ≠ l)
    (hαβ : F l α = F l β) : α = β := by
  sorry

/-! ### Columns, degrees and layers -/

variable {F : Label n → Color → Label n} {e : Label n} {col : Label n → Option ℕ}

/-- Labels outside the columns have no neighbors. -/
theorem nbrSet_eq_empty (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : col u = none) :
    nbrSet F u = ∅ := by
  sorry

/-- **Neighbors lie in adjacent columns.** -/
theorem col_of_mem_nbrSet (hcol : IsColumnFn n F 0 e col) {u w : Label n} {c : ℕ}
    (hu : col u = some c) (hw : w ∈ nbrSet F u) :
    col w = some (c + 1) ∨ (1 ≤ c ∧ col w = some (c - 1)) := by
  sorry

/-- **Up-degrees**: a vertex of column `c` has `upDeg n c` neighbors in column `c + 1`. -/
theorem card_nbrSet_up (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} {c : ℕ} (hu : col u = some c) :
    ((nbrSet F u).filter fun w => col w = some (c + 1)).card = upDeg n c := by
  sorry

/-- **Down-degrees**: a vertex of column `c ≥ 1` has `downDeg n c` neighbors in column `c − 1`. -/
theorem card_nbrSet_down (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} {c : ℕ} (hu : col u = some c) (hc : 1 ≤ c) :
    ((nbrSet F u).filter fun w => col w = some (c - 1)).card = downDeg n c := by
  sorry

/-- **Column sizes**: column `c ≤ 2n + 1` has `2^{min(c, 2n+1−c)}` labels. -/
theorem card_column (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col) {c : ℕ}
    (hc : c ≤ 2 * n + 1) :
    (Finset.univ.filter fun l => col l = some c).card = 2 ^ min c (2 * n + 1 - c) := by
  sorry

/-- **Layer sizes**: the layer between columns `c` and `c + 1` (`c ≤ 2n`) has
`2^{min(c+1, 2n+1−c)}` edges, counted as pairs `(u, w)` with `u` in column `c`. -/
theorem card_layer (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {c : ℕ} (hc : c ≤ 2 * n) :
    (Finset.univ.filter fun p : Label n × Label n =>
      col p.1 = some c ∧ col p.2 = some (c + 1) ∧ p.2 ∈ nbrSet F p.1).card =
      2 ^ min (c + 1) (2 * n + 1 - c) := by
  sorry

/-! ### The exit test -/

/-- **The exit test**: on a valid instance of positive height, the exit is the only label `u ≠ 0`
whose port `1` holds a label and whose port `2` is `none` (the roots have two neighbors, the other
vertices three, the other labels none). -/
theorem exitTest_iff (hn : 1 ≤ n) (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    (u ≠ 0 ∧ adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none) ↔ u = e := by
  sorry

/-! ### Distance -/

/-- **Every walk from the entrance to the exit has at least `2n + 1` labels**: each step changes
the column by exactly one. -/
theorem two_mul_add_one_le_length (hF : IsWeldedTrees n F 0 e) {p : List (Label n)}
    (hp : IsWalk F 0 p e) : 2 * n + 1 ≤ p.length := by
  sorry

/-- **A walk with `2n + 1` labels is shortest.** -/
theorem isShortestWalk_of_length (hF : IsWeldedTrees n F 0 e) {p : List (Label n)}
    (hp : IsWalk F 0 p e) (hl : p.length = 2 * n + 1) : IsShortestWalk F 0 p e :=
  ⟨hp, fun _ hp' => hl ▸ two_mul_add_one_le_length hF hp'⟩

/-- **A shortest walk visits no label twice**, its start included (`IsWalk` lists omit it). -/
theorem IsShortestWalk.nodup {F : Label n → Color → Label n} {z e : Label n}
    {p : List (Label n)} (h : IsShortestWalk F z p e) : (z :: p).Nodup := by
  sorry

/-! ### Nonbacktracking walks -/

/-- **One nonbacktracking step** from `cur`, having come from `prev`: the `b`-th smallest
(`false` the smaller, `true` the larger) neighbor of `cur` other than `prev`, and `cur` itself if
there is none. Starting at a root `r`, the previous label is taken to be `r` itself. -/
def nbStep (F : Label n → Color → Label n) (prev cur : Label n) (b : Bool) : Label n :=
  ((((nbrSet F cur).erase prev).sort (· ≤ ·))[if b then 1 else 0]?).getD cur

/-- **The state after a nonbacktracking walk**: the pair (previous label, current label). -/
def nbPair (F : Label n → Color → Label n) : Label n × Label n → List Bool → Label n × Label n
  | s, [] => s
  | (prev, cur), b :: bs => nbPair F (cur, nbStep F prev cur b) bs

/-- **The labels of a nonbacktracking walk** from `prev`, `cur` (the start omitted). -/
def nbWalkFrom (F : Label n → Color → Label n) : Label n → Label n → List Bool → List (Label n)
  | _, _, [] => []
  | prev, cur, b :: bs => nbStep F prev cur b :: nbWalkFrom F cur (nbStep F prev cur b) bs

/-- **The nonbacktracking walk** from the root `r` along the bits `bs` (the start omitted). -/
def nbWalk (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) : List (Label n) :=
  nbWalkFrom F r r bs

/-- **The end** of the nonbacktracking walk from `r` along `bs`. -/
def nbEnd (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) : Label n :=
  (nbPair F (r, r) bs).2

/-- **The label before the end** of the nonbacktracking walk from `r` along `bs` (`r` itself for
the empty walk). -/
def nbParent (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) : Label n :=
  (nbPair F (r, r) bs).1

/-- **Left walks**: on a valid instance, a nonbacktracking walk of at most `n` steps from the
entrance is a walk to its end, which lies in the column equal to its length. -/
theorem isWalk_nbWalk_entrance (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length ≤ n) :
    IsWalk F 0 (nbWalk F 0 bs) (nbEnd F 0 bs) ∧ col (nbEnd F 0 bs) = some bs.length := by
  sorry

/-- **Right walks**: on a valid instance, a nonbacktracking walk of at most `n` steps from the exit
is a walk to its end, which lies in column `2n + 1` minus its length. -/
theorem isWalk_nbWalk_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length ≤ n) :
    IsWalk F e (nbWalk F e bs) (nbEnd F e bs) ∧
      col (nbEnd F e bs) = some (2 * n + 1 - bs.length) := by
  sorry

/-- Different bit lists of length `n` lead from the entrance to different leaves. -/
theorem nbEnd_entrance_injOn (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    Set.InjOn (nbEnd F 0) {bs : List Bool | bs.length = n} := by
  sorry

/-- Different bit lists of length `n` lead from the exit to different leaves. -/
theorem nbEnd_exit_injOn (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    Set.InjOn (nbEnd F e) {bs : List Bool | bs.length = n} := by
  sorry

/-- Every label of column `n` is the end of a left walk of `n` steps. -/
theorem exists_nbEnd_entrance (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {x : Label n} (hx : col x = some n) :
    ∃ bs : List Bool, bs.length = n ∧ nbEnd F 0 bs = x := by
  sorry

/-- Every label of column `n + 1` is the end of a right walk of `n` steps. -/
theorem exists_nbEnd_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {y : Label n} (hy : col y = some (n + 1)) :
    ∃ bs : List Bool, bs.length = n ∧ nbEnd F e bs = y := by
  sorry

/-- **The weld neighbors of a right leaf**: the neighbors of the end of a right walk of `n` steps,
other than the label before it, are its neighbors in column `n`. -/
theorem nbrSet_erase_nbParent_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length = n) :
    (nbrSet F (nbEnd F e bs)).erase (nbParent F e bs) =
      (nbrSet F (nbEnd F e bs)).filter fun x => col x = some n := by
  sorry

/-! ### The weld and the assembled path -/

/-- **Hall's condition for the weld**: a set `S` of labels of column `n` has at least `|S|`
neighbors in column `n + 1`. -/
theorem card_le_card_weldNbrs (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (S : Finset (Label n)) (hS : ∀ x ∈ S, col x = some n) :
    S.card ≤ (Finset.univ.filter fun y => col y = some (n + 1) ∧ ∃ x ∈ S, x ∈ nbrSet F y).card := by
  sorry

/-- **The assembled path**: if the end of a left walk of `n` steps is a neighbor of the end of a
right walk of `n` steps, the left walk followed by the reversed right walk (`L ++ (e :: R).reverse`)
is a shortest walk from the entrance to the exit. -/
theorem isShortestWalk_splice (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {bl br : List Bool} (hl : bl.length = n)
    (hr : br.length = n) (hx : nbEnd F 0 bl ∈ nbrSet F (nbEnd F e br)) :
    IsShortestWalk F 0 (nbWalk F 0 bl ++ (e :: nbWalk F e br).reverse) e := by
  sorry

end QuantumQueryProblems.WeldedTrees.Upper
