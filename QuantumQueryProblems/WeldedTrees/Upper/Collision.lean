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
# Welded trees upper bounds: pathfinding (milestone UB6)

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

## Proof helpers

* `PortTree`, `portSet`, `portRow`, `walkTree`, `eachTree`, `leafTree`, `markTree`, `spliceTree`:
  the decision trees that read three ports per step and compute the next label, the marked bit or
  the splice from the answers alone, on every table (`portSet_adjOf`: on real answers the labels
  found are `nbrSet F v`).
* `bitsFn_bijective`, `exists_bitsOf_eq`, `leftWord_injective`: the bit words, for the count.
* `sum_good_qProb_le`, `sum_image_good_qProb`: success probabilities of the list-valued output
  through finite partial sums of the outcome law.
* `exists_pathAlg_pos`: the composition with exit finding at positive height, success `23/32`.

## Status

Milestone UB6: proved (statements `fbf5b7d` + `da8b8ed`, accepted by the owner; proofs adapted from
the statement review's certificate).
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
  push_cast
  have hexp : n ≤ searchBits n + searchBits n + leftBits n := by
    unfold searchBits leftBits
    omega
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  simp only [pow_add] at hpow
  set s : ℝ := 2 ^ leftBits n / 2 ^ n with hs_def
  have hs : 0 ≤ s := by positivity
  have hratio : 1 ≤ ((2 : ℝ) ^ searchBits n) ^ 2 * s := by
    rw [hs_def, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    simpa [sq] using hpow
  rw [← Real.sq_sqrt hs, ← mul_pow] at hratio
  have hp : 0 ≤ (2 : ℝ) ^ searchBits n * Real.sqrt s := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ searchBits n * Real.sqrt s - 1)]

/-- **The pathfinding budget**, expanded: `7680 (n + 1) + 6` (exit finding), `3n · 2^a` (the left
walks), `96 (n + 1) · 2^b` (two searches of `8 · 2^b` simulated queries of `6 (n + 1)` queries each)
and `3 (n + 1)` (the splice). -/
theorem pathBudget_eq (n : ℕ) :
    pathBudget n = 7680 * (n + 1) + 6 + 3 * n * 2 ^ leftBits n +
      96 * (n + 1) * 2 ^ searchBits n + 3 * (n + 1) := by
  rw [pathBudget, exitBudget_eq]
  unfold collisionBudget searchStageBudget searchBudget
  ring

/-- **The pathfinding budget is at most `10⁴ (n + 1) · 2^{n/3}`** (a real power, as in the
endpoint `path_finding`). -/
theorem pathBudget_le (n : ℕ) :
    (pathBudget n : ℝ) ≤ 10 ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3) := by
  -- `2^k ≤ 2 · 2^{n/3}` for `3k ≤ n + 3`, applied to `a` and `b`.
  set u := (2 : ℝ) ^ ((n : ℝ) / 3) with hu_def
  have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) (by positivity)
  have haux (k : ℕ) (hk : 3 * k ≤ n + 3) : (2 : ℝ) ^ k ≤ 2 * u := by
    have hk' : (3 : ℝ) * k ≤ n + 3 := by exact_mod_cast hk
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * u := by rw [Real.rpow_add_one (by norm_num), hu_def]; ring
  have ha := haux (leftBits n) (by unfold leftBits; omega)
  have hb := haux (searchBits n) (by unfold searchBits leftBits; omega)
  rw [pathBudget_eq]
  push_cast
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 3 * (n : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 96 * ((n : ℝ) + 1) by positivity),
    mul_le_mul_of_nonneg_left hu hn]

/-- **The pathfinding budget is at most the headline count** `⌊10⁴ (n + 1) · 2^{n/3}⌋` of
`path_finding`. -/
theorem pathBudget_le_floor (n : ℕ) :
    pathBudget n ≤ ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ :=
  Nat.le_floor (pathBudget_le n)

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

/-! ### Decision trees from the port answers

Helpers for `realizes_leftWalks`, `exists_searchOnce` and `realizes_spliceOut`: each step reads
the three ports of a label and computes what it needs from the answers alone, on every table. -/

section Trees

variable {O O' : Type}

/-- Decision trees over the adjacency-list oracle. -/
abbrev PortTree (n : ℕ) (O : Type) := ReadTree (Label n × Fin 3) (Option (Label n)) O

/-- The labels held by three port answers. On the answers of `adjOf F` at `v` they form
`nbrSet F v` (`portSet_adjOf`). -/
def portSet (ans : Fin 3 → Option (Label n)) : Finset (Label n) :=
  Finset.univ.filter fun u => ∃ j, ans j = some u

theorem portSet_adjOf (F : Label n → Color → Label n) (v : Label n) :
    portSet (fun j => adjOf F (v, j)) = nbrSet F v := by
  have hc : (nbrSet F v).card ≤ 3 :=
    Finset.card_erase_le.trans (Finset.card_image_le.trans (by simp))
  ext u
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp h).2
    exact ((nbrSet F v).mem_sort (· ≤ ·)).mp (List.mem_iff_getElem?.mpr ⟨j.val, hj⟩)
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (((nbrSet F v).mem_sort (· ≤ ·)).mpr h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i, hi.trans_le (by simpa using hc)⟩, ?_⟩⟩
    change ((nbrSet F v).sort (· ≤ ·))[i]? = some u
    rw [List.getElem?_eq_getElem hi, he]

/-- Read the three ports of `v`, then apply `f` to the labels found. -/
def portRow (v : Label n) (f : Finset (Label n) → O) : PortTree n O :=
  ReadTree.reads 3 (fun j => (v, j)) fun ans => f (portSet ans)

theorem portRow_eval (F : Label n → Color → Label n) (v : Label n) (f : Finset (Label n) → O) :
    (portRow v f).eval (adjOf F) = f (nbrSet F v) := by
  rw [portRow, ReadTree.eval_reads, portSet_adjOf]

theorem portRow_depth (v : Label n) (f : Finset (Label n) → O) : (portRow v f).depth ≤ 3 :=
  ReadTree.depth_reads_le ..

/-- Apply `g` to the output of a tree, with no further queries. -/
def relabelTree (t : PortTree n O) (g : O → O') : PortTree n O' :=
  t.bind fun x => .leaf (g x)

theorem relabelTree_eval (t : PortTree n O) (g : O → O') (x : Label n × Fin 3 → Option (Label n)) :
    (relabelTree t g).eval x = g (t.eval x) := by
  rw [relabelTree, ReadTree.eval_bind, ReadTree.eval_leaf]

theorem relabelTree_depth (t : PortTree n O) (g : O → O') :
    (relabelTree t g).depth ≤ t.depth :=
  (ReadTree.depth_bind_le (T₂ := 0) le_rfl (fun _ => le_rfl) : (relabelTree t g).depth ≤ _)

/-- The nonbacktracking walk from `v` (previous label `p`) along `bs`, one row of ports per step;
it computes `nbWalkFrom F p v bs` on the answers of `adjOf F` (`walkTree_eval`). -/
def walkTree (p v : Label n) : (bs : List Bool) → PortTree n (List.Vector (Label n) bs.length)
  | [] => .leaf ⟨[], rfl⟩
  | b :: bs =>
    (portRow v (fun s => (((s.erase p).sort (· ≤ ·))[if b then 1 else 0]?).getD v)).bind
      fun u => relabelTree (walkTree v u bs) (List.Vector.cons u)

theorem walkTree_eval (F : Label n → Color → Label n) (p v : Label n) (bs : List Bool) :
    ((walkTree p v bs).eval (adjOf F)).toList = nbWalkFrom F p v bs := by
  induction bs generalizing p v with
  | nil => rfl
  | cons b bs ih =>
    simp [walkTree, nbWalkFrom, ReadTree.eval_bind, portRow_eval, relabelTree_eval, nbStep, ih]

theorem walkTree_depth (p v : Label n) (bs : List Bool) :
    (walkTree p v bs).depth ≤ 3 * bs.length := by
  induction bs generalizing p v with
  | nil => exact le_rfl
  | cons b bs ih =>
    calc _ ≤ 3 + 3 * bs.length := ReadTree.depth_bind_le (portRow_depth ..)
          (fun u => (relabelTree_depth ..).trans (ih v u))
      _ = 3 * (b :: bs).length := by simp [Nat.mul_succ, Nat.add_comm]

/-- Run `k` trees one after another and collect their outputs (no queries beyond theirs). -/
def eachTree : (k : ℕ) → (Fin k → PortTree n O) → PortTree n (Fin k → O)
  | 0, _ => .leaf Fin.elim0
  | k + 1, t => (t 0).bind fun y => relabelTree (eachTree k (fun j => t j.succ))
      (fun tail => Fin.cons (α := fun _ => O) y tail)

theorem eachTree_eval (k : ℕ) (t : Fin k → PortTree n O) (x : Label n × Fin 3 → Option (Label n)) :
    (eachTree k t).eval x = fun j => (t j).eval x := by
  induction k with
  | zero => funext j; exact Fin.elim0 j
  | succ k ih =>
    simp only [eachTree, ReadTree.eval_bind, relabelTree_eval, ih]
    exact Fin.cons_self_tail (α := fun _ => O) (fun j => (t j).eval x)

theorem eachTree_depth (k d : ℕ) (t : Fin k → PortTree n O) (h : ∀ i, (t i).depth ≤ d) :
    (eachTree k t).depth ≤ d * k := by
  induction k with
  | zero => simp [eachTree, ReadTree.depth_leaf]
  | succ k ih =>
    calc _ ≤ d + d * k := ReadTree.depth_bind_le (h 0)
          (fun _ => (relabelTree_depth ..).trans (ih _ (fun j => h j.succ)))
      _ = d * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm d]

/-- The walk from `e` along the bits of `r`, then the ports of its end: `f` gets the walk and the
labels found there (`leafTree_eval`), with `3 (n + 1)` queries. -/
def leafTree (e : Label n) (r : Fin (2 ^ n)) (f : List (Label n) → Finset (Label n) → O) :
    PortTree n O :=
  (walkTree e e (bitsOf n r)).bind fun v => portRow (v.toList.getLastD e) (f v.toList)

theorem leafTree_eval (F : Label n → Color → Label n) (e : Label n) (r : Fin (2 ^ n))
    (f : List (Label n) → Finset (Label n) → O) :
    (leafTree e r f).eval (adjOf F) =
      f (nbWalk F e (bitsOf n r)) (nbrSet F (nbEnd F e (bitsOf n r))) := by
  simp only [leafTree, ReadTree.eval_bind, portRow_eval, walkTree_eval]
  rw [← getLastD_nbWalk]
  rfl

theorem leafTree_depth (e : Label n) (r : Fin (2 ^ n))
    (f : List (Label n) → Finset (Label n) → O) : (leafTree e r f).depth ≤ 3 * (n + 1) := by
  rw [Nat.mul_succ]
  exact ReadTree.depth_bind_le (by simpa [bitsOf] using walkTree_depth e e (bitsOf n r))
    (fun _ => portRow_depth ..)

end Trees

/-- **Stage 1 costs what it reads** (the library's `ReadTree.realizes`, G1): on every input, one
algorithm makes `3n · 2^a` adjacency-list queries and outputs the left walks with probability one.
Each of the `2^a` walks reads the three ports of each of its first `n` labels; the next label is
computed from the answers. Stated for any finite promise `G : X → (neighbor functions)`, so that it
enters `Realizes.bind`. -/
theorem realizes_leftWalks {X : Type} [Fintype X] (G : X → Label n → Color → Label n) :
    Realizes (fun x => adjOf (G x)) (3 * n * 2 ^ leftBits n)
      (fun x w => if w = leftWalks (G x) then (1 : ℝ) else 0) := by
  -- One walk tree per left word, run one after another.
  let t (i : Fin (2 ^ leftBits n)) : PortTree n (List.Vector (Label n) n) :=
    relabelTree (walkTree (0 : Label n) 0 (leftWord n i))
      (fun v => (⟨v.toList, v.2.trans (length_leftWord n i)⟩ : List.Vector (Label n) n))
  let _ : Nonempty (Fin (2 ^ leftBits n) → List.Vector (Label n) n) := ⟨leftWalks (fun l _ => l)⟩
  have ht (i) : (t i).depth ≤ 3 * n :=
    (relabelTree_depth ..).trans ((walkTree_depth (0 : Label n) 0 (leftWord n i)).trans_eq
      (congrArg (3 * ·) (length_leftWord n i)))
  let all := eachTree (2 ^ leftBits n) t
  have hall : ∀ F : Label n → Color → Label n, all.eval (adjOf F) = leftWalks F := by
    intro F
    rw [eachTree_eval]
    funext i
    apply Subtype.ext
    dsimp only [t]
    erw [relabelTree_eval]
    exact walkTree_eval F 0 0 _
  exact (ReadTree.realizes (O := Fin (2 ^ leftBits n) → List.Vector (Label n) n)
    _ all (eachTree_depth _ _ t ht)).congr (fun x w =>
      congrArg (fun v => if w = v then (1 : ℝ) else 0) (hall (G x)))

/-! ### Stage 2: the search -/

/-- **The marked bits** (the derived input of stage 2): the string `r < 2^n` is marked when the
end of the nonbacktracking walk from `e` along the `n` bits of `r` has a neighbor among the labels
`xs b`. With the exit as `e` and the stored leaves as `xs`, that end is a leaf `y_r` of column
`n + 1`, and a marked `r` is joined to a stored leaf by a weld edge. -/
def markedBit (F : Label n → Color → Label n) (e : Label n) {k : ℕ} (xs : Fin k → Label n)
    (r : Fin (2 ^ n)) : Bool :=
  decide (∃ b, xs b ∈ nbrSet F (nbEnd F e (bitsOf n r)))

/-- The `m` lowest bits of `i < 2^m`, as a function on `Fin m`. -/
def bitsFn (m : ℕ) (i : Fin (2 ^ m)) (j : Fin m) : Bool := i.val.testBit j

theorem bitsFn_bijective (m : ℕ) : Function.Bijective (bitsFn m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · exact congrFun h ⟨j, hj⟩
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hp),
      Nat.testBit_eq_false_of_lt (y.isLt.trans_le hp)]

/-- Every bit list of length `m` is `bitsOf m i` for some `i < 2^m`. -/
theorem exists_bitsOf_eq {m : ℕ} {bs : List Bool} (h : bs.length = m) :
    ∃ i : Fin (2 ^ m), bitsOf m i = bs := by
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (mem_image_ofFn_iff.mpr h)
  obtain ⟨i, hi⟩ := (bitsFn_bijective m).surjective f
  exact ⟨i, (congrArg List.ofFn hi).trans hf⟩

/-- Different `b` give different left words. -/
theorem leftWord_injective (n : ℕ) : Function.Injective (leftWord n) := by
  intro i j h
  exact (bitsFn_bijective _).injective (List.ofFn_injective (List.append_cancel_right h))

/-- **At least `2^a` strings are marked** on a valid instance of positive height: the `2^a` stored
leaves are distinct labels of column `n`, so by Hall's condition for the weld
(`card_le_card_weldNbrs`) they have at least `2^a` neighbors in column `n + 1`, and each of those
is the end of the right walk along exactly one string (`exists_nbEnd_exit`, `nbEnd_exit_injOn`). -/
theorem le_markedCount (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) :
    2 ^ leftBits n ≤ markedCount (markedBit F e (walkLeaves (leftWalks F))) := by
  classical
  obtain ⟨inv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  let xs := walkLeaves (leftWalks F)
  have hx (b) : xs b = nbEnd F 0 (leftWord n b) := getLastD_nbWalk ..
  have hinj : Function.Injective xs := by
    intro i j hij
    rw [hx, hx] at hij
    exact leftWord_injective n (nbEnd_entrance_injOn hn inv hcol (length_leftWord n i)
      (length_leftWord n j) hij)
  -- The stored leaves: `2^a` labels of column `n`.
  let S := Finset.univ.image xs
  have hcard : S.card = 2 ^ leftBits n := by simp [S, Finset.card_image_of_injective _ hinj]
  have hcolS (x) (h : x ∈ S) : col x = some n := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    rw [hx]
    simpa only [length_leftWord] using
      (isWalk_nbWalk_entrance hn inv hcol _ (length_leftWord n i).le).2
  -- Hall's condition, then each neighbor in column `n + 1` is the end of a right walk.
  have hHall := card_le_card_weldNbrs hn inv hcol S hcolS
  apply (hcard.symm.le.trans hHall).trans
  unfold markedCount
  apply Finset.card_le_card_of_surjOn (fun r : Fin (2 ^ n) => nbEnd F e (bitsOf n r))
  intro y hy
  obtain ⟨hycol, x, hxS, hxy⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxS
  obtain ⟨bs, hbs, hend⟩ := exists_nbEnd_exit hn inv hcol hycol
  obtain ⟨r, hr⟩ := exists_bitsOf_eq hbs
  have he : nbEnd F e (bitsOf n r) = y := hr ▸ hend
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
  exact decide_eq_true ⟨b, he.symm ▸ hxy⟩

/-- The marked bit of `r` as a tree of depth `3 (n + 1)`: the walk from `e`, then the ports of its
end (`markTree_eval`, on every table). -/
def markTree (e : Label n) {k : ℕ} (xs : Fin k → Label n) (r : Fin (2 ^ n)) : PortTree n Bool :=
  leafTree e r (fun _ s => decide (∃ b, xs b ∈ s))

theorem markTree_eval (F : Label n → Color → Label n) (e : Label n) {k : ℕ}
    (xs : Fin k → Label n) : treeInput (markTree e xs) (adjOf F) = markedBit F e xs := by
  funext r
  exact leafTree_eval F e r _

-- The simulated search nests the control workspaces of `searchAlg` inside the simulation's
-- workspace; instance search on its basis needs a larger size budget.
set_option synthInstance.maxSize 100000 in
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
  classical
  let m := 2 ^ searchBits n
  have hN : 0 < 2 ^ n := by positivity
  have hm : 0 < m := by positivity
  let A := searchAlg hN m hm
  obtain ⟨V, _, _, B, sim⟩ := exists_treeSim (show 0 < 3 * (n + 1) by omega)
    (markTree e xs) (fun r => leafTree_depth e r _) A
  let T : OTrial (Label n × Fin 3) (Option (Label n)) (Fin (2 ^ n)) :=
    { W := V, alg := B, q := 2 * (3 * (n + 1)) * searchBudget m }
  refine ⟨T, rfl, fun F hc => ?_⟩
  -- The simulated search has the law of `searchAlg` on the marked bits.
  have law (o) : T.pr (adjOf F) o = A.prob (markedBit F e xs) (searchBudget m) o := by
    have h := sim (searchBudget m) (adjOf F) (fun z => z = o)
    simpa only [goodProb_eq, markTree_eval, OTrial.pr, QAlg.prob, T] using h
  refine ⟨?_, fun r hr => ?_⟩
  · have h := two_thirds_le_searchReturnProb hN hm (markedBit F e xs)
      (k := 2 ^ leftBits n) (by positivity) hc (one_le_searchRounds n)
    rw [law]
    unfold searchReturnProb at h
    dsimp [A]
    linarith
  · rw [law]
    exact searchAlg_prob_some_of_unmarked hN hm _ hr

/-- **Two searches** (`firstOf`): `searchStageBudget n` queries; on every `F` with at least `2^a`
marked strings, failure with probability at most `(1/3)² = 1/9`, and never an unmarked string. -/
theorem exists_searchTrial (n : ℕ) (e : Label n) {k : ℕ} (xs : Fin k → Label n) :
    ∃ T : OTrial (Label n × Fin 3) (Option (Label n)) (Fin (2 ^ n)),
      T.q = searchStageBudget n ∧
      ∀ F : Label n → Color → Label n, 2 ^ leftBits n ≤ markedCount (markedBit F e xs) →
        T.pr (adjOf F) none ≤ 1 / 9 ∧
        ∀ r, markedBit F e xs r = false → T.pr (adjOf F) (some r) = 0 := by
  obtain ⟨T, hq, hT⟩ := exists_searchOnce n e xs
  refine ⟨OTrial.firstOf [T, T], by simp [OTrial.firstOf_q, searchStageBudget, hq, two_mul], ?_⟩
  intro F hc
  obtain ⟨hf, hw⟩ := hT F hc
  constructor
  · have h := mul_self_le_mul_self (T.pr_nonneg (adjOf F) none) hf
    simpa [OTrial.pr_firstOf_none] using
      (show T.pr (adjOf F) none * T.pr (adjOf F) none ≤ 1 / 9 by linarith)
  · intro r hr
    simp [OTrial.firstOf, OTrial.pr_orElse_some, OTrial.pr_never_some, hw r hr]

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

/-- Stage 3 as a tree: nothing for `none`; for `some r`, the walk from `e` and the ports of its
end, then the splice computed from the answers. -/
def spliceTree (e : Label n) {k : ℕ} (w : Fin k → List.Vector (Label n) n) :
    Option (Fin (2 ^ n)) → PortTree n (List (Label n))
  | none => .leaf []
  | some r => leafTree e r (fun v s =>
      match (List.finRange k).find? (fun b => decide (walkLeaves w b ∈ s)) with
      | some b => (w b).toList ++ (e :: v).reverse
      | none => [])

/-- **Stage 3 costs what it reads** (G1): for given `e`, stored walks `w` and search outcome `o`,
on every input, one algorithm makes `3 (n + 1)` adjacency-list queries (the walk from `e`, then the
three ports of its end) and outputs `spliceOut` with probability one. -/
theorem realizes_spliceOut {X : Type} [Fintype X] (G : X → Label n → Color → Label n)
    (e : Label n) {k : ℕ} (w : Fin k → List.Vector (Label n) n) (o : Option (Fin (2 ^ n))) :
    Realizes (fun x => adjOf (G x)) (3 * (n + 1))
      (fun x p => if p = spliceOut (G x) e w o then (1 : ℝ) else 0) := by
  let t := spliceTree e w o
  have ht : t.depth ≤ 3 * (n + 1) := by
    dsimp only [t]
    cases o with
    | none => exact Nat.zero_le _
    | some r => unfold spliceTree; apply leafTree_depth
  refine (ReadTree.realizes _ t ht).congr (fun x p => ?_)
  have he : t.eval (adjOf (G x)) = spliceOut (G x) e w o := by
    dsimp only [t]
    cases o with
    | none => rfl
    | some r =>
      simp only [spliceTree, spliceOut, leafTree_eval]
  rw [he]

/-- **The splice is a shortest walk**: on a valid instance of positive height, for a string `r`
marked by the left leaves, stage 3 on the left walks outputs a shortest walk from the entrance to
the exit (UB3's `isShortestWalk_splice`). -/
theorem isShortestWalk_spliceOut (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) {r : Fin (2 ^ n)}
    (hr : markedBit F e (walkLeaves (leftWalks F)) r = true) :
    IsShortestWalk F 0 (spliceOut F e (leftWalks F) (some r)) e := by
  obtain ⟨inv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  let pred := fun b => decide (walkLeaves (leftWalks F) b ∈ nbrSet F (nbEnd F e (bitsOf n r)))
  obtain ⟨b, hb⟩ := of_decide_eq_true hr
  have hp : pred b = true := decide_eq_true hb
  cases hf : (List.finRange (2 ^ leftBits n)).find? pred with
  | none => exact False.elim (List.find?_eq_none.mp hf b (by simp) hp)
  | some i =>
    have hi : walkLeaves (leftWalks F) i ∈ nbrSet F (nbEnd F e (bitsOf n r)) :=
      of_decide_eq_true (show pred i = true from List.find?_some hf)
    change (nbWalk F 0 (leftWord n i)).getLastD 0 ∈ _ at hi
    rw [getLastD_nbWalk] at hi
    simp only [spliceOut]
    erw [hf]
    exact isShortestWalk_splice hn inv hcol (length_leftWord n i) (by simp [bitsOf]) hi

/-! ### Assembly -/

section Mass

/-! The output type `List (Label n)` is infinite, so success probabilities are bounded below by
finite partial sums of the outcome law. -/

variable {H O : Type} [Fintype H] [DecidableEq H] [DecidableEq O]
variable (rd : H → O) (good : O → Prop) [DecidablePred good] (ψ : H → ℂ)

omit [DecidableEq H] in
/-- A finite partial sum of the good part of an outcome law, as a sum over the basis. -/
theorem sum_good_qProb_eq (s : Finset O) :
    (∑ y ∈ s, if good y then qProb rd ψ y else 0) =
      ∑ h, if rd h ∈ s ∧ good (rd h) then Complex.normSq (ψ h) else 0 := by
  calc _ = ∑ y ∈ s, ∑ h, if rd h = y then (if good y then Complex.normSq (ψ h) else 0) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : good y <;> simp [qProb, hy]
    _ = ∑ h, ∑ y ∈ s, if rd h = y then (if good y then Complex.normSq (ψ h) else 0) else 0 :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_ite_eq]
        by_cases hy : rd h ∈ s <;> simp [hy]

/-- A finite partial sum of the good part of an outcome law is at most the success probability. -/
theorem sum_good_qProb_le (s : Finset O) :
    (∑ y ∈ s, if good y then qProb rd ψ y else 0) ≤ goodProb rd good ψ := by
  rw [sum_good_qProb_eq, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hg : good (rd h) <;> by_cases hs : rd h ∈ s <;> simp [hg, hs, Complex.normSq_nonneg]

/-- Over the image of the readout, the partial sum is the success probability. -/
theorem sum_image_good_qProb :
    (∑ y ∈ Finset.univ.image rd, if good y then qProb rd ψ y else 0) = goodProb rd good ψ := by
  rw [sum_good_qProb_eq, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun h _ => by simp [Finset.mem_image_of_mem rd (Finset.mem_univ h)]

end Mass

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
  classical
  let X := {F : Label n → Color → Label n // IsWeldedTrees n F 0 e}
  let G : X → Label n → Color → Label n := Subtype.val
  let read := fun x : X => adjOf (G x)
  -- The search trial of each possible outcome of stage 1.
  choose T hq hs using
    (fun w : Fin (2 ^ leftBits n) → List.Vector (Label n) n =>
      exists_searchTrial n e (walkLeaves w))
  have search (w : Fin (2 ^ leftBits n) → List.Vector (Label n) n) :
      Realizes read (searchStageBudget n) (fun x o => (T w).pr (read x) o) := by
    refine ⟨(T w).W, inferInstance, inferInstance, (T w).alg, fun x o => ?_⟩
    rw [← hq w]
    rfl
  have both := (realizes_leftWalks G).bind search
  have all := both.bind (fun z => realizes_spliceOut G e z.1 z.2)
  obtain ⟨W, _, _, A, law⟩ := all
  refine ⟨W, inferInstance, inferInstance, A.postcomp Prod.snd, ?_⟩
  intro F hF
  let w := leftWalks F
  let mark := markedBit F e (walkLeaves w)
  let M := Finset.univ.filter fun r => mark r = true
  let emit := fun r : Fin (2 ^ n) => ((w, some r), spliceOut F e w (some r))
  have inj : Function.Injective emit :=
    fun _ _ h => Option.some.inj (congrArg (fun z => z.1.2) h)
  have prob (r : Fin (2 ^ n)) : A.prob (adjOf F) (collisionBudget n) (emit r) =
      (T w).pr (adjOf F) (some r) := by
    simpa [emit, w, G, read, collisionBudget] using law (⟨F, hF⟩ : X) (emit r)
  obtain ⟨hf, hw⟩ := hs w F (le_markedCount hn hF)
  -- The search returns a marked string with probability at least `8/9`.
  have norm := (T w).sum_pr (adjOf F)
  rw [Fintype.sum_option] at norm
  have total : 8 / 9 ≤ ∑ r ∈ M, (T w).pr (adjOf F) (some r) := by
    have hm : ∑ r ∈ M, (T w).pr (adjOf F) (some r) = ∑ r, (T w).pr (adjOf F) (some r) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      apply hw
      cases hb : mark r with
      | false => exact hb
      | true => exact False.elim (hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    rw [hm]
    linarith
  -- On a marked string stage 3 outputs a shortest walk.
  let good := fun z : ((Fin (2 ^ leftBits n) → List.Vector (Label n) n) × Option (Fin (2 ^ n))) ×
    List (Label n) => IsShortestWalk F 0 z.2 e
  calc (8 : ℝ) / 9 ≤ _ := total
    _ = ∑ z ∈ M.image emit, if good z then A.prob (adjOf F) (collisionBudget n) z else 0 := by
      rw [Finset.sum_image inj.injOn]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hg : good (emit r) := isShortestWalk_spliceOut hn hF (Finset.mem_filter.mp hr).2
      rw [ite_eq_left hg, prob]
    _ ≤ goodProb A.readout good (A.state (adjOf F) (collisionBudget n)) :=
      sum_good_qProb_le A.readout good _ _
    _ = _ := by rw [QAlg.postcomp_state]; rfl

/-- **Height `0`**: the exit is the only other label, joined to the entrance, so `[e]` is a shortest
walk. -/
theorem isShortestWalk_zero {F : Label 0 → Color → Label 0} {e : Label 0}
    (hF : IsWeldedTrees 0 F 0 e) : IsShortestWalk F 0 [e] e := by
  obtain ⟨_, col, hcol⟩ := isWeldedTrees_iff.mp hF
  have deg := (hcol.2.2.2.2.2.1 0 0 ((hcol.1 _).mpr rfl)).1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < _ by rw [deg]; decide)
  obtain ⟨hne, hc⟩ := (Finset.mem_filter.mp ha).2
  have h := (hcol.2.1 (F 0 a)).mp hc
  exact isShortestWalk_of_length hF ⟨⟨a, h⟩, h ▸ hne, rfl⟩ rfl

open scoped Classical in
/-- **Pathfinding at positive height, from the exit trial**: `Realizes.bind` runs
`exists_collisionAlg` on the outcome of `exists_exitTrial` (on `none`, the algorithm for the
dummy exit `0`), over the finite set of valid instances, with success at least
`(207/256) · (8/9) = 23/32`. -/
theorem exists_pathAlg_pos (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        23 / 32 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) (pathBudget n)) := by
  classical
  let X := {z : (Label n → Color → Label n) × Label n // IsWeldedTrees n z.1 0 z.2}
  let read := fun x : X => adjOf x.val.1
  obtain ⟨T, hq, hT⟩ := exists_exitTrial n
  have exitLaw : Realizes read (exitBudget n) (fun x o => T.pr (read x) o) := by
    refine ⟨T.W, inferInstance, inferInstance, T.alg, fun x o => ?_⟩
    rw [← hq]
    rfl
  choose V hV dV C hC using (fun o : Option (Label n) => exists_collisionAlg hn (o.getD 0))
  let _ (o) : Fintype (V o) := hV o
  let _ (o) : DecidableEq (V o) := dV o
  have branch (o) :
      Realizes read (collisionBudget n) (fun x p => (C o).prob (read x) (collisionBudget n) p) :=
    ⟨V o, hV o, dV o, C o, fun _ _ => rfl⟩
  obtain ⟨W, _, _, A, law⟩ := exitLaw.bind branch
  refine ⟨W, inferInstance, inferInstance, A.postcomp Prod.snd, ?_⟩
  intro F e hF
  let o := some e
  let B := C o
  let pExit := T.pr (adjOf F) o
  let good := fun p => IsShortestWalk F 0 p e
  let S := Finset.univ.image B.readout
  let emit := fun p : List (Label n) => (o, p)
  have inj : Function.Injective emit := fun _ _ h => congrArg Prod.snd h
  have prob (p) : A.prob (adjOf F) (pathBudget n) (emit p) =
      pExit * B.prob (adjOf F) (collisionBudget n) p := law (⟨(F, e), hF⟩ : X) (emit p)
  have h1 : 207 / 256 ≤ pExit := (hT F e hF).1
  have h2 : 8 / 9 ≤ goodProb B.readout good (B.state (adjOf F) (collisionBudget n)) := hC o F hF
  calc (23 : ℝ) / 32 = (207 / 256) * (8 / 9) := by norm_num
    _ ≤ pExit * goodProb B.readout good (B.state (adjOf F) (collisionBudget n)) :=
      mul_le_mul h1 h2 (by norm_num) (T.pr_nonneg _ _)
    _ = ∑ z ∈ S.image emit, if good z.2 then A.prob (adjOf F) (pathBudget n) z else 0 := by
      rw [← sum_image_good_qProb B.readout good, Finset.mul_sum, Finset.sum_image inj.injOn]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (pExit * (if good p then B.prob _ _ p else 0)) =
        if good p then A.prob _ _ (emit p) else 0
      rw [prob]
      by_cases h : good p <;> simp [h]
    _ ≤ goodProb A.readout (fun z => good z.2) (A.state (adjOf F) (pathBudget n)) :=
      sum_good_qProb_le A.readout (fun z => good z.2) _ _
    _ = _ := by rw [QAlg.postcomp_state]; rfl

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
  classical
  cases n with
  | succ k =>
    obtain ⟨W, hW, dW, A, hA⟩ := exists_pathAlg_pos (Nat.succ_pos k)
    exact ⟨W, hW, dW, A, fun F e hF => le_trans (by norm_num) (hA F e hF)⟩
  | zero =>
    -- The constant output `[1]`; the exit is `1` at height `0`.
    let t : ReadTree (Label 0 × Fin 3) (Option (Label 0)) (List (Label 0)) := .leaf [1]
    obtain ⟨W, _, _, A, law⟩ := ReadTree.realizes (fun F : Label 0 → Color → Label 0 => adjOf F) t
      (show t.depth ≤ pathBudget 0 from Nat.zero_le _)
    refine ⟨W, inferInstance, inferInstance, A, ?_⟩
    intro F e hF
    obtain rfl := eq_one_of_isWeldedTrees_zero hF
    let good := fun p => IsShortestWalk F 0 p 1
    have hg : good [1] := isShortestWalk_zero hF
    have hp : A.prob (adjOf F) (pathBudget 0) [1] = 1 := by simpa [t] using law F [1]
    have hcut := sum_good_qProb_le A.readout good (A.state (adjOf F) (pathBudget 0)) {[1]}
    simp only [Finset.sum_singleton, ite_eq_left hg] at hcut
    change A.prob (adjOf F) (pathBudget 0) [1] ≤ _ at hcut
    rw [hp] at hcut
    exact le_trans (by norm_num : (2 : ℝ) / 3 ≤ 1) hcut

end QuantumQueryProblems.WeldedTrees.Upper
