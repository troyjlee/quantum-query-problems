import QuantumQueryProblems.WeldedTrees.Paths
import QuantumQueryProblems.WeldedTrees.PostQuery

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Path verification (WT3)

[WT26, Section 3.3, Algorithm 3.9]. A candidate path is `x_path = (z₀, α₁, z₁, …, α_m, z_m)` with
`z₀ = 0` and pairwise distinct labels; here the output of a color-annotated algorithm is the list
of steps `p = [(α₁, z₁), …, (α_m, z_m)]` (`Paths.lean`). Algorithm 3.9 checks a candidate with
further queries to the same oracle `F`:

* **short outputs**, `m ≤ 2q + 1` (item 3, `ShortTest`): every step is an answer of the oracle,
  `F(z_{i−1}, α_i) = z_i`, and exactly two of the three colors give an answer at `z_m` different
  from `z_m` (the roots are the only vertices with exactly two incident edges; colors are counted,
  not distinct neighbors, since `D_prod` allows parallel weld edges);
* **long outputs**, `m > 2q + 1` (item 4, `LongTest`): each of the first `2q + 1` noninitial
  labels has some answer different from itself, i.e. it is the label of a structural vertex.

`VerAccept F q p` is the acceptance of Algorithm 3.9 on the output `p` (non-candidates are
rejected); `LongAccept F q zs` is the relaxed long-output test on a list of labels, used for
label-only outputs. Both are input-dependent predicates on outputs. The actual verifier, an
algorithm making the queries, is `exists_verifier`: with `q ≥ 1` it makes at most
`max(2q + 4, 6q + 3) = 6q + 3` queries after the `q` queries of the pathfinding algorithm, so
`7q + 3` in total, and accepts with exactly the probability that `VerAccept` holds.

**Candidates.** [WT26] requires `m ≥ n` of a candidate; here only `m ≥ 1` is required
(`IsCandidate`), so more outputs are accepted and the upper bound of Theorem 3.12
(`Compressed/Recording.lean`) is the stronger statement. `m ≥ 1` is what the exit test needs: it
makes `z_m ≠ z₀ = 0`, so a root reached by a candidate is the exit.

**Loops** are removed without queries ([WT26]: "without loss of generality"). `loopEraseL` and
`loopErase` erase the loops of a walk from the entrance chronologically; a walk from `0` to `e`
becomes a walk from `0` to `e` with pairwise distinct labels (`isWalk_loopEraseL`,
`isColoredWalk_loopErase`). The verifier is applied to the loop-erased output (the library's
`QAlg.postcomp`), and accepts every successful output (`verAccept_of_isColoredWalk`; for
label-only outputs `longAccept_of_isWalk` on long outputs).

**Label-only outputs** [plan, WT3]. A label-only output of length at most `2q + 1` is turned into a
color-annotated one by querying the three colors at each of its first `m` labels, at most
`3(2q + 1)` queries (`exists_colorRecovery`); a long one is checked by the relaxed verifier,
`3(2q + 1)` queries (`exists_longVerifier`). Neither compares the augmented algorithm's records
with the original `2q` label-record bound.

## Main definitions

* `loopEraseL`, `loopErase`: chronological loop erasure from the entrance.
* `pathLabels p = z₀ … z_m`, `endLabel p = z_m`, `IsCandidate`.
* `ShortTest`, `LongTest`, `VerAccept` (Algorithm 3.9), `LongAccept` (its relaxed long-output test).

## Main statements

* `isWalk_loopEraseL`, `isColoredWalk_loopErase`: loop erasure keeps walks and makes them paths.
* `verAccept_of_isColoredWalk`, `longAccept_of_isWalk`: the one-sided guarantee, for every input
  `σ` (in particular on the supports of `D_prod` and `D_sing`).
* `exists_verifier`, `exists_longVerifier`: the verifiers as algorithms with `7q + 3` queries.
* `exists_colorRecovery`: short label-only walks become color-annotated walks with `7q + 3`
  queries.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

/-! ### Loop erasure -/

/-- One step of loop erasure on label lists: the current path from the entrance is kept reversed
(its last label first); the entrance `0` clears it, a label already on it cuts the path back to
that label, and a new label is appended. -/
def eraseStepL (path : List (Label n)) (z : Label n) : List (Label n) :=
  if z = 0 then [] else if z ∈ path then path.dropWhile (· ≠ z) else z :: path

/-- **Loop erasure** of the label walk `0, z₁, …, z_m` from the entrance, as the list of its
noninitial labels. -/
def loopEraseL (zs : List (Label n)) : List (Label n) := (zs.foldl eraseStepL []).reverse

/-- One step of loop erasure on color-annotated steps (loops are detected on the labels). -/
def eraseStep (path : List (Color × Label n)) (s : Color × Label n) : List (Color × Label n) :=
  if s.2 = 0 then [] else if s.2 ∈ path.map Prod.snd then path.dropWhile (·.2 ≠ s.2) else s :: path

/-- **Loop erasure** of a color-annotated walk from the entrance. -/
def loopErase (p : List (Color × Label n)) : List (Color × Label n) :=
  (p.foldl eraseStep []).reverse

/-- **Loop erasure keeps label walks** and makes their labels, with `z₀ = 0`, pairwise
distinct. -/
theorem isWalk_loopEraseL {F : Label n → Color → Label n} {zs : List (Label n)} {e : Label n}
    (h : IsWalk F 0 zs e) : IsWalk F 0 (loopEraseL zs) e ∧ (0 :: loopEraseL zs).Nodup := by
  sorry

/-- **Loop erasure keeps color-annotated walks** and makes their labels, with `z₀ = 0`,
pairwise distinct. -/
theorem isColoredWalk_loopErase {F : Label n → Color → Label n} {p : List (Color × Label n)}
    {e : Label n} (h : IsColoredWalk F 0 p e) :
    IsColoredWalk F 0 (loopErase p) e ∧ (0 :: (loopErase p).map Prod.snd).Nodup := by
  sorry

/-! ### Algorithm 3.9 -/

/-- The labels `z₀ = 0, z₁, …, z_m` of a color-annotated output. -/
def pathLabels (p : List (Color × Label n)) : List (Label n) := 0 :: p.map Prod.snd

/-- The last label `z_m` of a color-annotated output (`z₀ = 0` for the empty output). -/
def endLabel (p : List (Color × Label n)) : Label n :=
  (0 :: p.map Prod.snd).getLast (List.cons_ne_nil _ _)

/-- **A candidate** [WT26, before Algorithm 3.9], given by its noninitial labels `z₁, …, z_m`:
`m ≥ 1`, and `z₀ = 0, z₁, …, z_m` are pairwise distinct. ([WT26] asks `m ≥ n`; see the module
documentation.) -/
def IsCandidate (zs : List (Label n)) : Prop := zs ≠ [] ∧ (0 :: zs).Nodup

instance (zs : List (Label n)) : Decidable (IsCandidate zs) :=
  inferInstanceAs (Decidable (zs ≠ [] ∧ (0 :: zs).Nodup))

/-- **[WT26, Algorithm 3.9, item 3]** (outputs with `m ≤ 2q + 1`): (a) for each `i ∈ [m]` the
query `(z_{i−1}, α_i)` answers `z_i`; (b) exactly two of the three queries `(z_m, α)` answer a
label different from `z_m`. -/
def ShortTest (F : Label n → Color → Label n) (p : List (Color × Label n)) : Prop :=
  (∀ s ∈ (pathLabels p).zip p, F s.1 s.2.1 = s.2.2) ∧
    (Finset.univ.filter fun α => F (endLabel p) α ≠ endLabel p).card = 2

instance (F : Label n → Color → Label n) (p : List (Color × Label n)) :
    Decidable (ShortTest F p) :=
  inferInstanceAs (Decidable ((∀ s ∈ (pathLabels p).zip p, F s.1 s.2.1 = s.2.2) ∧
    (Finset.univ.filter fun α => F (endLabel p) α ≠ endLabel p).card = 2))

/-- **[WT26, Algorithm 3.9, item 4]** (outputs with `m > 2q + 1`), on the noninitial labels
`z₁, …, z_m`: for each `i ∈ [2q + 1]` some query `(z_i, α)` answers a label different from
`z_i`. -/
def LongTest (F : Label n → Color → Label n) (q : ℕ) (zs : List (Label n)) : Prop :=
  ∀ z ∈ zs.take (2 * q + 1), ∃ α, F z α ≠ z

instance (F : Label n → Color → Label n) (q : ℕ) (zs : List (Label n)) :
    Decidable (LongTest F q zs) :=
  inferInstanceAs (Decidable (∀ z ∈ zs.take (2 * q + 1), ∃ α, F z α ≠ z))

/-- **Acceptance of [WT26, Algorithm 3.9]** on the output `p` of an algorithm making `q` queries
to the oracle `F`: `p` is a candidate, and it passes item 3 if `m ≤ 2q + 1`, item 4 if
`m > 2q + 1`. -/
def VerAccept (F : Label n → Color → Label n) (q : ℕ) (p : List (Color × Label n)) : Prop :=
  IsCandidate (p.map Prod.snd) ∧ (p.length ≤ 2 * q + 1 → ShortTest F p) ∧
    (2 * q + 1 < p.length → LongTest F q (p.map Prod.snd))

instance (F : Label n → Color → Label n) (q : ℕ) : DecidablePred (VerAccept F q) := fun p =>
  inferInstanceAs (Decidable (IsCandidate (p.map Prod.snd) ∧
    (p.length ≤ 2 * q + 1 → ShortTest F p) ∧
    (2 * q + 1 < p.length → LongTest F q (p.map Prod.snd))))

/-- **The relaxed long-output test** on a list of labels `z₁, …, z_m`: a candidate with
`m > 2q + 1` passing item 4 of Algorithm 3.9. -/
def LongAccept (F : Label n → Color → Label n) (q : ℕ) (zs : List (Label n)) : Prop :=
  IsCandidate zs ∧ 2 * q + 1 < zs.length ∧ LongTest F q zs

instance (F : Label n → Color → Label n) (q : ℕ) : DecidablePred (LongAccept F q) := fun zs =>
  inferInstanceAs (Decidable (IsCandidate zs ∧ 2 * q + 1 < zs.length ∧ LongTest F q zs))

/-! ### The one-sided guarantee -/

/-- **Algorithm 3.9 accepts every successful path** [WT26, after Algorithm 3.9]: for every input
`σ`, a color-annotated walk from the entrance to the exit with pairwise distinct labels is
accepted, whatever the query budget `q`. -/
theorem verAccept_of_isColoredWalk (hn : 2 ≤ n) (σ : WTInput n ℓ) (q : ℕ)
    {p : List (Color × Label n)} (hp : IsColoredWalk (nbLabel σ) 0 p (exitLabel σ))
    (hnd : (0 :: p.map Prod.snd).Nodup) :
    VerAccept (nbLabel σ) q p := by
  sorry

/-- **The relaxed test accepts every successful long path**: for every input `σ`, a label-only
walk from the entrance to the exit with pairwise distinct labels and more than `2q + 1` steps
passes `LongAccept`. -/
theorem longAccept_of_isWalk (hn : 2 ≤ n) (σ : WTInput n ℓ) (q : ℕ) {zs : List (Label n)}
    (hz : IsWalk (nbLabel σ) 0 zs (exitLabel σ)) (hnd : (0 :: zs).Nodup)
    (hlong : 2 * q + 1 < zs.length) :
    LongAccept (nbLabel σ) q zs := by
  sorry

/-! ### The verifiers as algorithms -/

/-- **The verifier of [WT26, Algorithm 3.9] as an algorithm**: for `q ≥ 1`, running a
color-annotated pathfinding algorithm `A` with `q` queries and then checking its output with the
queries of item 3 or item 4 is an algorithm `V` (independent of the input) with `7q + 3` queries
that accepts, for every oracle `F`, with exactly the probability that `A`'s output satisfies
`VerAccept F q`. -/
theorem exists_verifier (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ) (hq : 1 ≤ q) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (V : QAlg (Query n) (Word n) Bool W'),
      ∀ F : Label n → Color → Label n,
        wordSuccessProb V (7 * q + 3) (oracleOf F) (fun b => b = true) =
          wordSuccessProb A q (oracleOf F) (VerAccept F q) := by
  sorry

/-- **The relaxed long-output verifier as an algorithm**: running a label-only pathfinding
algorithm `A` with `q` queries and then querying the three colors at the first `2q + 1`
noninitial labels of its output is an algorithm `V` with `7q + 3` queries that accepts, for every
oracle `F`, with exactly the probability that `A`'s output satisfies `LongAccept F q`. -/
theorem exists_longVerifier (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (V : QAlg (Query n) (Word n) Bool W'),
      ∀ F : Label n → Color → Label n,
        wordSuccessProb V (7 * q + 3) (oracleOf F) (fun b => b = true) =
          wordSuccessProb A q (oracleOf F) (LongAccept F q) := by
  sorry

/-- **Color recovery for short label-only outputs** [plan, WT3]: running a label-only pathfinding
algorithm `A` with `q` queries and then querying the three colors at each of the first `m`
labels `z₀, …, z_{m−1}` of an output of length `m ≤ 2q + 1` is a color-annotated algorithm `A'`
with `7q + 3` queries; for every oracle `F` and every label `e`, `A'` outputs a color-annotated
walk from `0` to `e` at least as often as `A` outputs a walk from `0` to `e` with at most
`2q + 1` steps. -/
theorem exists_colorRecovery (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W')
      (A' : QAlg (Query n) (Word n) (List (Color × Label n)) W'),
      ∀ (F : Label n → Color → Label n) (e : Label n),
        wordSuccessProb A q (oracleOf F) (fun zs => IsWalk F 0 zs e ∧ zs.length ≤ 2 * q + 1) ≤
          wordSuccessProb A' (7 * q + 3) (oracleOf F) (fun p => IsColoredWalk F 0 p e) := by
  sorry

end QuantumQueryProblems.WeldedTrees
