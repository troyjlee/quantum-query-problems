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

/-- Walks split at a concatenation: a walk along `l₁ ++ l₂` is a walk along `l₁` followed by a
walk along `l₂`. -/
theorem isWalk_append_iff {F : Label n → Color → Label n} {a e : Label n}
    {l₁ l₂ : List (Label n)} :
    IsWalk F a (l₁ ++ l₂) e ↔ ∃ m, IsWalk F a l₁ m ∧ IsWalk F m l₂ e := by
  induction l₁ generalizing a with
  | nil => simp [IsWalk]
  | cons z l ih => simp [IsWalk, ih, and_assoc]

/-- Color-annotated walks split at a concatenation. -/
theorem isColoredWalk_append_iff {F : Label n → Color → Label n} {a e : Label n}
    {l₁ l₂ : List (Color × Label n)} :
    IsColoredWalk F a (l₁ ++ l₂) e ↔ ∃ m, IsColoredWalk F a l₁ m ∧ IsColoredWalk F m l₂ e := by
  induction l₁ generalizing a with
  | nil => simp [IsColoredWalk]
  | cons s l ih => simp [IsColoredWalk, ih, and_assoc]

/-- A walk ending with the label `z` ends at `z`. -/
theorem eq_of_isWalk_append_singleton {F : Label n → Color → Label n} {a z e : Label n}
    {l : List (Label n)} (h : IsWalk F a (l ++ [z]) e) : z = e := by
  obtain ⟨m, -, hm⟩ := isWalk_append_iff.1 h
  exact hm.2.2

/-- A color-annotated walk ending with the step `s` ends at its label `s.2`. -/
theorem eq_of_isColoredWalk_append_singleton {F : Label n → Color → Label n} {a e : Label n}
    {s : Color × Label n} {l : List (Color × Label n)} (h : IsColoredWalk F a (l ++ [s]) e) :
    s.2 = e := by
  obtain ⟨m, -, hm⟩ := isColoredWalk_append_iff.1 h
  exact hm.2.2

/-- Up to the first element failing `p`, `dropWhile p` drops a prefix. -/
private theorem exists_dropWhile_eq_cons {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, (∃ x ∈ l, ¬ p x) →
      ∃ x t, ¬ p x ∧ l.dropWhile p = x :: t ∧ ∃ u, l = u ++ x :: t
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, ⟨x, hx, hpx⟩ => by
    by_cases ha : p a
    · have hxl : x ∈ l := by
        rcases List.mem_cons.1 hx with rfl | hxl
        · exact absurd ha hpx
        · exact hxl
      obtain ⟨y, t, hy, hdrop, u, hl⟩ := exists_dropWhile_eq_cons p ⟨x, hxl, hpx⟩
      refine ⟨y, t, hy, ?_, a :: u, ?_⟩
      · rw [List.dropWhile_cons_of_pos ha, hdrop]
      · rw [hl, List.cons_append]
    · exact ⟨a, l, ha, List.dropWhile_cons_of_neg ha, [], rfl⟩

/-- One step of label loop erasure keeps the invariant: the reversed path is a walk from `0` to
the current label, avoiding `0`, without repetitions. -/
private theorem eraseStepL_inv {F : Label n → Color → Label n} {path : List (Label n)}
    {c z : Label n} (hw : IsWalk F 0 path.reverse c) (h0 : 0 ∉ path) (hnd : path.Nodup)
    (hstep : ∃ α, F c α = z) (hne : z ≠ c) :
    IsWalk F 0 (eraseStepL path z).reverse z ∧ 0 ∉ eraseStepL path z ∧
      (eraseStepL path z).Nodup := by
  unfold eraseStepL
  split_ifs with hz hmem
  · subst hz
    simp [IsWalk]
  · obtain ⟨x, t, hx, hdrop, u, hpath⟩ :=
      exists_dropWhile_eq_cons (fun y => decide (y ≠ z)) ⟨z, hmem, by simp⟩
    have hxz : x = z := by simpa using hx
    subst hxz
    have hsuf : x :: t <:+ path := hdrop ▸ List.dropWhile_suffix _
    rw [hdrop]
    refine ⟨?_, fun h => h0 (hsuf.subset h), hsuf.sublist.nodup hnd⟩
    rw [hpath, List.reverse_append, List.reverse_cons] at hw
    obtain ⟨m, hm, -⟩ := isWalk_append_iff.1 hw
    rw [List.reverse_cons]
    rwa [← eq_of_isWalk_append_singleton hm] at hm
  · refine ⟨?_, ?_, List.nodup_cons.2 ⟨hmem, hnd⟩⟩
    · rw [List.reverse_cons]
      exact isWalk_append_iff.2 ⟨c, hw, hstep, hne, rfl⟩
    · rw [List.mem_cons, not_or]
      exact ⟨fun h => hz h.symm, h0⟩

/-- Label loop erasure from an arbitrary valid state. -/
private theorem foldl_eraseStepL_inv {F : Label n → Color → Label n} {e : Label n} :
    ∀ {zs path : List (Label n)} {c : Label n}, IsWalk F 0 path.reverse c → 0 ∉ path →
      path.Nodup → IsWalk F c zs e →
      IsWalk F 0 (zs.foldl eraseStepL path).reverse e ∧ 0 ∉ zs.foldl eraseStepL path ∧
        (zs.foldl eraseStepL path).Nodup
  | [], _, _, hw, h0, hnd, h => by
    obtain rfl := h
    exact ⟨hw, h0, hnd⟩
  | _ :: _, _, _, hw, h0, hnd, ⟨hstep, hne, h⟩ => by
    obtain ⟨hw', h0', hnd'⟩ := eraseStepL_inv hw h0 hnd hstep hne
    rw [List.foldl_cons]
    exact foldl_eraseStepL_inv hw' h0' hnd' h

/-- **Loop erasure keeps label walks** and makes their labels, with `z₀ = 0`, pairwise
distinct. -/
theorem isWalk_loopEraseL {F : Label n → Color → Label n} {zs : List (Label n)} {e : Label n}
    (h : IsWalk F 0 zs e) : IsWalk F 0 (loopEraseL zs) e ∧ (0 :: loopEraseL zs).Nodup := by
  obtain ⟨hw, h0, hnd⟩ :=
    foldl_eraseStepL_inv (path := []) (c := 0) (by simp [IsWalk]) (by simp) List.nodup_nil h
  refine ⟨hw, ?_⟩
  rw [loopEraseL, List.nodup_cons, List.mem_reverse, List.nodup_reverse]
  exact ⟨h0, hnd⟩

/-- One step of color-annotated loop erasure keeps the invariant. -/
private theorem eraseStep_inv {F : Label n → Color → Label n} {path : List (Color × Label n)}
    {c : Label n} {s : Color × Label n} (hw : IsColoredWalk F 0 path.reverse c)
    (h0 : 0 ∉ path.map Prod.snd) (hnd : (path.map Prod.snd).Nodup) (hstep : F c s.1 = s.2)
    (hne : s.2 ≠ c) :
    IsColoredWalk F 0 (eraseStep path s).reverse s.2 ∧ 0 ∉ (eraseStep path s).map Prod.snd ∧
      ((eraseStep path s).map Prod.snd).Nodup := by
  unfold eraseStep
  split_ifs with hz hmem
  · rw [hz]
    simp [IsColoredWalk]
  · obtain ⟨y, hy, hys⟩ := List.mem_map.1 hmem
    obtain ⟨x, t, hx, hdrop, u, hpath⟩ :=
      exists_dropWhile_eq_cons (fun y => decide (y.2 ≠ s.2)) ⟨y, hy, by simp [hys]⟩
    have hxs : x.2 = s.2 := by simpa using hx
    have hsuf : (x :: t).map Prod.snd <:+ path.map Prod.snd :=
      (hdrop ▸ List.dropWhile_suffix _).map _
    rw [hdrop]
    refine ⟨?_, fun h => h0 (hsuf.subset h), hsuf.sublist.nodup hnd⟩
    rw [hpath, List.reverse_append, List.reverse_cons] at hw
    obtain ⟨m, hm, -⟩ := isColoredWalk_append_iff.1 hw
    rw [List.reverse_cons, ← hxs]
    rwa [← eq_of_isColoredWalk_append_singleton hm] at hm
  · refine ⟨?_, ?_, ?_⟩
    · rw [List.reverse_cons]
      exact isColoredWalk_append_iff.2 ⟨c, hw, hstep, hne, rfl⟩
    · rw [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun h => hz h.symm, h0⟩
    · rw [List.map_cons]
      exact List.nodup_cons.2 ⟨hmem, hnd⟩

/-- Color-annotated loop erasure from an arbitrary valid state. -/
private theorem foldl_eraseStep_inv {F : Label n → Color → Label n} {e : Label n} :
    ∀ {p path : List (Color × Label n)} {c : Label n}, IsColoredWalk F 0 path.reverse c →
      0 ∉ path.map Prod.snd → (path.map Prod.snd).Nodup → IsColoredWalk F c p e →
      IsColoredWalk F 0 (p.foldl eraseStep path).reverse e ∧
        0 ∉ (p.foldl eraseStep path).map Prod.snd ∧ ((p.foldl eraseStep path).map Prod.snd).Nodup
  | [], _, _, hw, h0, hnd, h => by
    obtain rfl := h
    exact ⟨hw, h0, hnd⟩
  | _ :: _, _, _, hw, h0, hnd, ⟨hstep, hne, h⟩ => by
    obtain ⟨hw', h0', hnd'⟩ := eraseStep_inv hw h0 hnd hstep hne
    rw [List.foldl_cons]
    exact foldl_eraseStep_inv hw' h0' hnd' h

/-- **Loop erasure keeps color-annotated walks** and makes their labels, with `z₀ = 0`,
pairwise distinct. -/
theorem isColoredWalk_loopErase {F : Label n → Color → Label n} {p : List (Color × Label n)}
    {e : Label n} (h : IsColoredWalk F 0 p e) :
    IsColoredWalk F 0 (loopErase p) e ∧ (0 :: (loopErase p).map Prod.snd).Nodup := by
  obtain ⟨hw, h0, hnd⟩ :=
    foldl_eraseStep_inv (path := []) (c := 0) (by simp [IsColoredWalk]) (by simp)
      List.nodup_nil h
  refine ⟨hw, ?_⟩
  rw [loopErase, List.map_reverse, List.nodup_cons, List.mem_reverse, List.nodup_reverse]
  exact ⟨h0, hnd⟩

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

/-- The noninitial labels of a color-annotated walk from `a` to `e`, preceded by `a`, end at
`e`. -/
theorem getLast_of_isColoredWalk {F : Label n → Color → Label n} :
    ∀ {a e : Label n} {p : List (Color × Label n)}, IsColoredWalk F a p e →
      ∀ h : a :: p.map Prod.snd ≠ [], (a :: p.map Prod.snd).getLast h = e
  | _, _, [], h, _ => h
  | _, _, _ :: _, ⟨_, _, h⟩, _ => by
    simp only [List.map_cons, List.getLast_cons_cons]
    exact getLast_of_isColoredWalk h _

/-- Every step of a color-annotated walk is an answer of `F`: item 3(a) of Algorithm 3.9. -/
theorem zip_of_isColoredWalk {F : Label n → Color → Label n} :
    ∀ {a e : Label n} {p : List (Color × Label n)}, IsColoredWalk F a p e →
      ∀ s ∈ (a :: p.map Prod.snd).zip p, F s.1 s.2.1 = s.2.2
  | _, _, [], _, s, hs => by simp at hs
  | _, _, _ :: _, ⟨hF, _, h⟩, s, hs => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hF
    · exact zip_of_isColoredWalk h s hs

/-- For a neighbor function that is an involution for each color, every noninitial label of a
color-annotated walk moves under some color. -/
theorem exists_ne_of_isColoredWalk {F : Label n → Color → Label n}
    (hF : ∀ l α, F (F l α) α = l) :
    ∀ {a e : Label n} {p : List (Color × Label n)}, IsColoredWalk F a p e →
      ∀ z ∈ p.map Prod.snd, ∃ α, F z α ≠ z
  | _, _, [], _, z, hz => by simp at hz
  | a, _, s :: _, ⟨hs, hne, h⟩, z, hz => by
    rw [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨s.1, by rw [← hs, hF, hs]; exact hne.symm⟩
    · exact exists_ne_of_isColoredWalk hF h z hz

/-- For a neighbor function that is an involution for each color, every noninitial label of a
walk moves under some color. -/
theorem exists_ne_of_isWalk {F : Label n → Color → Label n} (hF : ∀ l α, F (F l α) α = l) :
    ∀ {a e : Label n} {zs : List (Label n)}, IsWalk F a zs e → ∀ z ∈ zs, ∃ α, F z α ≠ z
  | _, _, [], _, z, hz => absurd hz List.not_mem_nil
  | a, _, _ :: _, ⟨⟨α, hα⟩, hne, h⟩, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨α, by rw [← hα, hF, hα]; exact hne.symm⟩
    · exact exists_ne_of_isWalk hF h z hz

/-- One tree has at most `M` vertices: `2^{n+1} − 1 ≤ 2^{2n}` for `n ≥ 1`. -/
theorem treeSize_le_labelMax (hn : 1 ≤ n) : treeSize n ≤ labelMax n := by
  have h : 2 ^ (n + 1) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold treeSize labelMax
  generalize 2 ^ (n + 1) = a at h ⊢
  generalize 2 ^ (2 * n) = c at h ⊢
  omega

/-- The structural indices are labels: `2^{n+2} − 2 ≤ 2^{2n} + 1` for `n ≥ 2`. -/
theorem two_mul_treeSize_le (hn : 2 ≤ n) : 2 * treeSize n ≤ labelMax n + 1 := by
  have h1 : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  unfold treeSize labelMax
  generalize 2 ^ (n + 1) = a at h2 ⊢
  generalize 2 ^ (n + 2) = b at h1 h2
  generalize 2 ^ (2 * n) = c at h1 ⊢
  omega

/-- For `n ≥ 2` a structural vertex is its own index as a label. -/
theorem val_svLabel (hn : 2 ≤ n) (v : SVert n) : (svLabel v : ℕ) = v :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (two_mul_treeSize_le hn))

/-- For `n ≥ 2` distinct structural vertices have distinct labels. -/
theorem svLabel_injective (hn : 2 ≤ n) : Function.Injective (svLabel (n := n)) := fun v w h =>
  Fin.ext (by rw [← val_svLabel hn v, ← val_svLabel hn w, h])

/-- For `n ≥ 2` the label of a structural vertex reads back as the vertex. -/
theorem labelSV?_svLabel (hn : 2 ≤ n) (v : SVert n) : labelSV? (svLabel v) = some v := by
  have h : (svLabel v : ℕ) < 2 * treeSize n := by rw [val_svLabel hn]; exact v.isLt
  simp only [labelSV?, h, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (val_svLabel hn v)

/-- **The exit label is not the entrance label** (`n ≥ 1`). -/
theorem exitLabel_ne_zero (hn : 1 ≤ n) (σ : WTInput n ℓ) : exitLabel σ ≠ 0 := by
  intro h
  have h' : svLabel (SVert.exit : SVert n) = 0 := σ.1.1.injective (h.trans σ.1.2.symm)
  have hv := congrArg Fin.val h'
  have hlt : treeSize n < labelMax n + 1 := Nat.lt_succ_of_le (treeSize_le_labelMax hn)
  simp only [svLabel, SVert.exit, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hv
  have := one_le_treeSize n
  omega

private theorem exit_not_inT1 : ¬ (SVert.exit : SVert n).InT1 := lt_irrefl (treeSize n)

private theorem exit_loc : (SVert.exit : SVert n).loc = 0 := by
  rw [SVert.loc, ite_eq_right exit_not_inT1]
  exact Nat.sub_self _

private theorem exit_isRoot : (SVert.exit : SVert n).IsRoot := exit_loc

private theorem exit_parentColor : (SVert.exit : SVert n).parentColor = 0 := by
  rw [SVert.parentColor, exit_loc, locColor]

private theorem exit_parent? : (SVert.exit : SVert n).parent? = none := by
  simp [SVert.parent?, exit_loc]

private theorem exit_not_isLeaf (hn : 1 ≤ n) : ¬ (SVert.exit : SVert n).IsLeaf := by
  simp only [SVert.IsLeaf, SVert.depth, exit_loc, zero_add, Nat.log_one_right]
  omega

/-- The exit is the tail of no permuted edge. -/
private theorem exit_not_mem_edgeSet (b : EdgeClass ℓ) :
    (SVert.exit : SVert n) ∉ edgeSet n ℓ b := by
  rcases b with ⟨k, α⟩ | α
  · simp [edgeSet, exit_isRoot]
  · simp [edgeSet, exit_not_inT1]

/-- The children of the exit are not the exit. -/
private theorem exit_child_ne (hn : 1 ≤ n) (r : Bool) :
    (SVert.exit : SVert n).child r ≠ SVert.exit := by
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu : 2 * (SVert.exit : SVert n).loc + 1 + (if r then 1 else 0) < treeSize n := by
    rw [exit_loc]
    unfold treeSize
    split <;> omega
  intro h
  have hv := congrArg Fin.val h
  simp only [SVert.child, SVert.atLoc, hu, ↓reduceDIte, exit_not_inT1, ↓reduceIte] at hv
  simp only [SVert.exit] at hv
  omega

/-- **The exit has exactly the two moving colors `1, 2`**: the missing color `0` fixes it, and a
child edge leads to a different vertex. -/
theorem nbSV_exit_ne_iff (hn : 1 ≤ n) (σe : EdgePerm n ℓ) (α : Color) :
    nbSV σe SVert.exit α ≠ SVert.exit ↔ α ≠ 0 := by
  by_cases hα : α = 0
  · subst hα
    simp [nbSV, exit_parentColor, exit_parent?]
  · simp only [hα, ne_eq, not_false_eq_true, iff_true]
    have hpc : α ≠ (SVert.exit : SVert n).parentColor := by rw [exit_parentColor]; exact hα
    unfold nbSV
    rw [ite_eq_right hpc, ite_eq_right (exit_not_isLeaf hn)]
    have hu := exit_child_ne hn (decide (α = (SVert.exit : SVert n).parentColor + 2))
    generalize (SVert.exit : SVert n).child (decide (α = SVert.exit.parentColor + 2)) = u at hu ⊢
    dsimp only
    split
    · exact hu
    · rename_i b _
      unfold permApplyInv
      split
      · intro h
        exact exit_not_mem_edgeSet b (h ▸ ((σe b).symm _).2)
      · exact hu

/-- **The exit label has exactly the two moving colors `1, 2`** (`n ≥ 2`). -/
theorem nbLabel_exitLabel_ne_iff (hn : 2 ≤ n) (σ : WTInput n ℓ) (α : Color) :
    nbLabel σ (exitLabel σ) α ≠ exitLabel σ ↔ α ≠ 0 := by
  simp only [nbLabel, exitLabel, Equiv.symm_apply_apply, nbIdx, labelSV?_svLabel hn, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, (svLabel_injective hn).eq_iff]
  exact nbSV_exit_ne_iff (by omega) σ.2 α

/-- Item 3(b) of Algorithm 3.9 holds at the exit label (`n ≥ 2`). -/
theorem card_filter_nbLabel_exitLabel (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Finset.univ.filter fun α => nbLabel σ (exitLabel σ) α ≠ exitLabel σ).card = 2 := by
  rw [Finset.filter_congr fun α _ => nbLabel_exitLabel_ne_iff hn σ α]
  decide

/-- **Algorithm 3.9 accepts every successful path** [WT26, after Algorithm 3.9]: for every input
`σ`, a color-annotated walk from the entrance to the exit with pairwise distinct labels is
accepted, whatever the query budget `q`. -/
theorem verAccept_of_isColoredWalk (hn : 2 ≤ n) (σ : WTInput n ℓ) (q : ℕ)
    {p : List (Color × Label n)} (hp : IsColoredWalk (nbLabel σ) 0 p (exitLabel σ))
    (hnd : (0 :: p.map Prod.snd).Nodup) :
    VerAccept (nbLabel σ) q p := by
  refine ⟨⟨fun h => ?_, hnd⟩, fun _ => ⟨zip_of_isColoredWalk hp, ?_⟩, fun _ z hz => ?_⟩
  · rw [List.map_eq_nil_iff] at h
    subst h
    exact exitLabel_ne_zero (by omega) σ (Eq.symm hp)
  · rw [endLabel, getLast_of_isColoredWalk hp]
    exact card_filter_nbLabel_exitLabel hn σ
  · exact exists_ne_of_isColoredWalk (nbLabel_nbLabel hn σ) hp z (List.mem_of_mem_take hz)

/-- **The relaxed test accepts every successful long path**: for every input `σ`, a label-only
walk from the entrance to the exit with pairwise distinct labels and more than `2q + 1` steps
passes `LongAccept`. -/
theorem longAccept_of_isWalk (hn : 2 ≤ n) (σ : WTInput n ℓ) (q : ℕ) {zs : List (Label n)}
    (hz : IsWalk (nbLabel σ) 0 zs (exitLabel σ)) (hnd : (0 :: zs).Nodup)
    (hlong : 2 * q + 1 < zs.length) :
    LongAccept (nbLabel σ) q zs := by
  refine ⟨⟨List.ne_nil_of_length_pos (by omega), hnd⟩, hlong, fun z hz' => ?_⟩
  exact exists_ne_of_isWalk (nbLabel_nbLabel hn σ) hz z (List.mem_of_mem_take hz')

/-! ### The verifiers as algorithms -/

section Relation

variable {ι κ W O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]

/-- The success probability depends only on the extension of the relation. -/
theorem wordSuccessProb_congr_pred (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    {G G' : O → Prop} [DecidablePred G] [DecidablePred G'] (h : ∀ o, G o ↔ G' o) :
    wordSuccessProb A q x G = wordSuccessProb A q x G' := by
  unfold wordSuccessProb
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun b _ => if_congr (h _) rfl rfl

/-- The success probability is monotone in the relation. -/
theorem wordSuccessProb_mono_pred (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    {G G' : O → Prop} [DecidablePred G] [DecidablePred G'] (h : ∀ o, G o → G' o) :
    wordSuccessProb A q x G ≤ wordSuccessProb A q x G' := by
  unfold wordSuccessProb
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hG : G (A.readout b)
  · rw [ite_eq_left hG, ite_eq_left (h _ hG)]
  · rw [ite_eq_right hG]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

end Relation

/-- The label of an answer word (`0` for a word above `M`, which is not the answer to a label
query). -/
def answerLabel (w : Word n) : Label n := (wordLabel? w).getD 0

/-- The answer to a label query decodes to the answered label. -/
theorem answerLabel_labelWord (l : Label n) : answerLabel (labelWord l) = l := by
  simp [answerLabel, wordLabel?_labelWord]

/-- The oracle answers the word of a label at the word of a label. -/
theorem oracleOf_labelWord (F : Label n → Color → Label n) (z : Label n) (α : Color) :
    oracleOf F (labelWord z, α) = labelWord (F z α) := by
  simp [oracleOf, wordLabel?_labelWord]

/-- Looking up a key of `l` in the list of pairs `(k, f k)`. -/
private theorem lookup_zip_map {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) (k : α) :
    ∀ l : List α, k ∈ l → (l.zip (l.map f)).lookup k = some (f k)
  | [], h => absurd h List.not_mem_nil
  | k' :: l, h => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp
    · have hl : k ∈ l := (List.mem_cons.mp h).resolve_left hk
      rw [beq_false_of_ne hk]
      exact lookup_zip_map f k l hl

/-- **The answer table** of a list of queries and their answers: at `(z, α)`, the label answered
to the first query `(labelWord z, α)` of the list, and `z` if that query was not made. -/
def answerTable (qs : List (Query n)) (ans : List (Word n)) (z : Label n) (α : Color) :
    Label n :=
  match (qs.zip ans).lookup (labelWord z, α) with
  | some w => answerLabel w
  | none => z

/-- The answer table of the true answers is the oracle function at every queried point. -/
theorem answerTable_map_oracleOf (F : Label n → Color → Label n) {qs : List (Query n)}
    {z : Label n} {α : Color} (h : (labelWord z, α) ∈ qs) :
    answerTable qs (qs.map (oracleOf F)) z α = F z α := by
  rw [answerTable, lookup_zip_map _ _ _ h, oracleOf_labelWord]
  exact answerLabel_labelWord _

/-- The three queries `(z, α)` at a label `z`. -/
def colorQueries (z : Label n) : List (Query n) := List.ofFn fun α : Color => (labelWord z, α)

/-- Every color is queried at `z`. -/
theorem mem_colorQueries (z : Label n) (α : Color) : (labelWord z, α) ∈ colorQueries z :=
  List.mem_ofFn.mpr ⟨α, rfl⟩

/-- The three queries at each label of a list. -/
def labelQueries (zs : List (Label n)) : List (Query n) := zs.flatMap colorQueries

/-- Three queries per label. -/
theorem length_labelQueries (zs : List (Label n)) : (labelQueries zs).length = 3 * zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [labelQueries, List.flatMap_cons, List.length_append, ← labelQueries, ih, colorQueries,
      List.length_ofFn, List.length_cons]
    ring

/-- Every color is queried at each label of the list. -/
theorem mem_labelQueries {zs : List (Label n)} {z : Label n} (hz : z ∈ zs) (α : Color) :
    (labelWord z, α) ∈ labelQueries zs :=
  List.mem_flatMap.mpr ⟨z, hz, mem_colorQueries z α⟩

/-- The step queries `(z_{i−1}, α_i)` of item 3 of Algorithm 3.9. -/
def stepQueries (p : List (Color × Label n)) : List (Query n) :=
  ((pathLabels p).zip p).map fun s => (labelWord s.1, s.2.1)

/-- **The queries of Algorithm 3.9** on the output `p`: the steps and the three colors at the
end label if `m ≤ 2q + 1` (item 3), the three colors at each of the first `2q + 1` noninitial
labels otherwise (item 4). -/
def verifierQueries (q : ℕ) (p : List (Color × Label n)) : List (Query n) :=
  if p.length ≤ 2 * q + 1 then stepQueries p ++ colorQueries (endLabel p)
  else labelQueries ((p.map Prod.snd).take (2 * q + 1))

/-- Algorithm 3.9 makes at most `6q + 3` queries (for `q ≥ 1`). -/
theorem length_verifierQueries_le {q : ℕ} (hq : 1 ≤ q) (p : List (Color × Label n)) :
    (verifierQueries q p).length ≤ 6 * q + 3 := by
  unfold verifierQueries
  split_ifs with hp
  · rw [List.length_append, stepQueries, List.length_map, List.length_zip, pathLabels,
      List.length_cons, List.length_map, colorQueries, List.length_ofFn]
    omega
  · rw [length_labelQueries, List.length_take]
    omega

/-- **Algorithm 3.9 reads `F` only at its queries.** -/
theorem verAccept_congr {F F' : Label n → Color → Label n} {q : ℕ} {p : List (Color × Label n)}
    (h : ∀ z α, (labelWord z, α) ∈ verifierQueries q p → F' z α = F z α) :
    VerAccept F' q p ↔ VerAccept F q p := by
  by_cases hp : p.length ≤ 2 * q + 1
  · have hq : ∀ z α, (labelWord z, α) ∈ stepQueries p ++ colorQueries (endLabel p) →
        F' z α = F z α := fun z α hz => h z α (by rw [verifierQueries, ite_eq_left hp]; exact hz)
    have h1 : ∀ s ∈ (pathLabels p).zip p, F' s.1 s.2.1 = F s.1 s.2.1 := fun s hs =>
      hq _ _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    have h2 : ∀ α, F' (endLabel p) α = F (endLabel p) α := fun α =>
      hq _ _ (List.mem_append_right _ (mem_colorQueries _ α))
    have hS : ShortTest F' p ↔ ShortTest F p := by
      simp only [ShortTest, h2]
      exact and_congr_left' (forall₂_congr fun s hs => by rw [h1 s hs])
    have hl : ¬ 2 * q + 1 < p.length := by omega
    exact ⟨fun ⟨hc, hs, _⟩ => ⟨hc, fun _ => hS.mp (hs hp), fun h' => absurd h' hl⟩,
      fun ⟨hc, hs, _⟩ => ⟨hc, fun _ => hS.mpr (hs hp), fun h' => absurd h' hl⟩⟩
  · have h3 : ∀ z ∈ (p.map Prod.snd).take (2 * q + 1), ∀ α, F' z α = F z α := fun z hz α =>
      h z α (by rw [verifierQueries, ite_eq_right hp]; exact mem_labelQueries hz α)
    have hL : LongTest F' q (p.map Prod.snd) ↔ LongTest F q (p.map Prod.snd) :=
      forall₂_congr fun z hz => by simp only [h3 z hz]
    have hl : 2 * q + 1 < p.length := by omega
    exact ⟨fun ⟨hc, _, hs⟩ => ⟨hc, fun h' => absurd h' hp, fun _ => hL.mp (hs hl)⟩,
      fun ⟨hc, _, hs⟩ => ⟨hc, fun h' => absurd h' hp, fun _ => hL.mpr (hs hl)⟩⟩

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
  obtain ⟨W', _, _, V, hV⟩ := exists_postQuery A q (6 * q + 3) (verifierQueries q)
    (length_verifierQueries_le hq)
    (fun p ans => decide (VerAccept (answerTable (verifierQueries q p) ans) q p))
  refine ⟨W', _, _, V, fun F => ?_⟩
  rw [show 7 * q + 3 = q + (6 * q + 3) by omega, hV]
  exact wordSuccessProb_congr_pred A q (oracleOf F) fun p => by
    rw [decide_eq_true_iff]
    exact verAccept_congr fun z α hz => answerTable_map_oracleOf F hz

/-- The queries of the relaxed long-output test: the three colors at each of the first `2q + 1`
labels. -/
def longQueries (q : ℕ) (zs : List (Label n)) : List (Query n) :=
  labelQueries (zs.take (2 * q + 1))

/-- The relaxed long-output test makes at most `6q + 3` queries. -/
theorem length_longQueries_le (q : ℕ) (zs : List (Label n)) :
    (longQueries q zs).length ≤ 6 * q + 3 := by
  rw [longQueries, length_labelQueries, List.length_take]
  omega

/-- **The relaxed long-output test reads `F` only at its queries.** -/
theorem longAccept_congr {F F' : Label n → Color → Label n} {q : ℕ} {zs : List (Label n)}
    (h : ∀ z α, (labelWord z, α) ∈ longQueries q zs → F' z α = F z α) :
    LongAccept F' q zs ↔ LongAccept F q zs := by
  have hL : LongTest F' q zs ↔ LongTest F q zs :=
    forall₂_congr fun z hz => by simp only [h z _ (mem_labelQueries hz _)]
  exact and_congr_right' (and_congr_right' hL)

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
  obtain ⟨W', _, _, V, hV⟩ := exists_postQuery A q (6 * q + 3) (longQueries q)
    (length_longQueries_le q)
    (fun zs ans => decide (LongAccept (answerTable (longQueries q zs) ans) q zs))
  refine ⟨W', _, _, V, fun F => ?_⟩
  rw [show 7 * q + 3 = q + (6 * q + 3) by omega, hV]
  exact wordSuccessProb_congr_pred A q (oracleOf F) fun zs => by
    rw [decide_eq_true_iff]
    exact longAccept_congr fun z α hz => answerTable_map_oracleOf F hz

/-- The first color leading from `z` to `z'` along `F` (`2` if neither `0` nor `1` does). -/
def stepColor (F : Label n → Color → Label n) (z z' : Label n) : Color :=
  if F z 0 = z' then 0 else if F z 1 = z' then 1 else 2

/-- If some color leads from `z` to `z'`, the first one does. -/
theorem stepColor_spec {F : Label n → Color → Label n} {z z' : Label n}
    (h : ∃ α, F z α = z') : F z (stepColor F z z') = z' := by
  obtain ⟨α, hα⟩ := h
  unfold stepColor
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases α <;> simp_all

/-- **Color recovery**: the color-annotated output read from the labels `z, z₁, …, z_m` with
the neighbor function `F`, each step annotated with its first color. -/
def recolor (F : Label n → Color → Label n) : Label n → List (Label n) → List (Color × Label n)
  | _, [] => []
  | z, z' :: zs => (stepColor F z z', z') :: recolor F z' zs

/-- A label walk `z → e` becomes a color-annotated walk `z → e` when the colors are recovered
with a neighbor function `G` agreeing with `F` at every label of the walk but the last. -/
theorem isColoredWalk_recolor {F G : Label n → Color → Label n} {zs : List (Label n)}
    {z e : Label n} (h : IsWalk F z zs e) (hG : ∀ y ∈ (z :: zs).dropLast, ∀ α, G y α = F y α) :
    IsColoredWalk F z (recolor G z zs) e := by
  induction zs generalizing z with
  | nil => exact h
  | cons z' zs ih =>
    obtain ⟨hs, hne, hw⟩ := h
    have hz : ∀ α, G z α = F z α := hG z (by simp)
    have hc : stepColor G z z' = stepColor F z z' := by simp only [stepColor, hz]
    refine ⟨?_, hne, ih hw fun y hy α => hG y ?_ α⟩
    · change F z (stepColor G z z') = z'
      rw [hc]
      exact stepColor_spec hs
    · rw [List.dropLast_cons_cons]
      exact List.mem_cons_of_mem _ hy

/-- The queries of color recovery: the three colors at each of the first `2q + 1` labels among
`z₀ = 0, z₁, …, z_{m−1}`. -/
def recoveryQueries (q : ℕ) (zs : List (Label n)) : List (Query n) :=
  labelQueries (((0 : Label n) :: zs).dropLast.take (2 * q + 1))

/-- Color recovery makes at most `6q + 3` queries. -/
theorem length_recoveryQueries_le (q : ℕ) (zs : List (Label n)) :
    (recoveryQueries q zs).length ≤ 6 * q + 3 := by
  rw [recoveryQueries, length_labelQueries, List.length_take]
  omega

/-- Color recovery from the true answers turns a short label walk from `0` into a
color-annotated walk. -/
theorem isColoredWalk_recolor_answerTable {F : Label n → Color → Label n} {q : ℕ}
    {zs : List (Label n)} {e : Label n} (h : IsWalk F 0 zs e) (hlen : zs.length ≤ 2 * q + 1) :
    IsColoredWalk F 0
      (recolor (answerTable (recoveryQueries q zs) ((recoveryQueries q zs).map (oracleOf F))) 0
        zs) e := by
  refine isColoredWalk_recolor h fun y hy α => answerTable_map_oracleOf F ?_
  have hlen' : (((0 : Label n) :: zs).dropLast).length ≤ 2 * q + 1 := by
    rw [List.length_dropLast, List.length_cons]
    omega
  rw [recoveryQueries, List.take_of_length_le hlen']
  exact mem_labelQueries hy α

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
  obtain ⟨W', _, _, A', hA'⟩ := exists_postQuery A q (6 * q + 3) (recoveryQueries q)
    (length_recoveryQueries_le q)
    (fun zs ans => recolor (answerTable (recoveryQueries q zs) ans) 0 zs)
  refine ⟨W', _, _, A', fun F e => ?_⟩
  rw [show 7 * q + 3 = q + (6 * q + 3) by omega, hA']
  exact wordSuccessProb_mono_pred A q (oracleOf F) fun zs hzs =>
    isColoredWalk_recolor_answerTable hzs.1 hzs.2

end QuantumQueryProblems.WeldedTrees
