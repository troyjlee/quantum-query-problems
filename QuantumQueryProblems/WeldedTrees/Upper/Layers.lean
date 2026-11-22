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

* **No parallel edges** at positive height `n ≥ 1`: two colors at a label never lead to the same
  other label (`eq_of_nbLabel_eq`). So at positive height the neighbor sets `nbrSet` of the
  adjacency list have the degrees of the graph. (At height `0` two colors may join the roots.)
* **Columns and layers:** neighbors lie in adjacent columns (`col_of_mem_nbrSet`); labels outside
  the columns are isolated (`nbrSet_eq_empty`); at positive height a vertex of column `c` has
  `upDeg n c` distinct neighbors in column `c + 1` and `downDeg n c` in column `c − 1`
  (`card_nbrSet_up`, `card_nbrSet_down`); column `c ≤ 2n + 1` has `2^{min(c, 2n+1−c)}` labels
  (`card_column`, every height); and at positive height the layer between columns `c` and `c + 1`,
  `c ≤ 2n`, has `2^{min(c+1, 2n+1−c)}` edges (`card_layer`).
* **The exit test:** at positive height the exit is the only label `u ≠ 0` whose port `1` is a
  label and whose port `2` is `none` (`exitTest_iff`).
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

All statements are proved (milestone UB3). The proofs go through helpers stated for any entrance
(`IsColumnFn n F entr ext col`): degrees from the colored counts (`card_up_gen`, `card_down_gen`,
`card_nbrSet_gen`), column sizes from the incidence count (`column_incidence`, `card_column_gen`),
and the walk invariant `WalkGood` (`walk_of_walkGood`; every leaf is reached, `exists_nbPair_gen`;
injectivity by counting, `nbEnd_injOn_gen`). The exit side follows from the entrance side through
the reflected column function `reflectCol` (`IsColumnFn.reflect`). The proofs of no parallel edges,
the column sizes, Hall's condition, the distance bound and simplicity are adapted from the probes of
the UB3 statement review.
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

/-! ### Helpers: neighbor sets, colored degrees, column sizes, reflection

These hold for any entrance `entr` and exit `ext`, so that the statements about the exit side
follow from those about the entrance side through the reflected column function `reflectCol`. -/

section Helpers

variable {F : Label n → Color → Label n} {entr ext : Label n} {col : Label n → Option ℕ}

/-- Membership in a neighbor set, unfolded. -/
theorem mem_nbrSet_iff {u w : Label n} : w ∈ nbrSet F u ↔ w ≠ u ∧ ∃ α, F u α = w := by
  simp [nbrSet, Finset.mem_erase, Finset.mem_image]

/-- Neighbor sets are symmetric when every color is an involution. -/
theorem mem_nbrSet_comm (hinv : ∀ l α, F (F l α) α = l) {u w : Label n} :
    w ∈ nbrSet F u ↔ u ∈ nbrSet F w := by
  suffices h : ∀ {x y : Label n}, y ∈ nbrSet F x → x ∈ nbrSet F y from ⟨h, h⟩
  intro x y hxy
  obtain ⟨hne, α, rfl⟩ := mem_nbrSet_iff.mp hxy
  exact mem_nbrSet_iff.mpr ⟨hne.symm, α, hinv x α⟩

/-- The colors at `u` leading to another label of column `j`. -/
def colorsTo (F : Label n → Color → Label n) (col : Label n → Option ℕ) (j : ℕ) (u : Label n) :
    Finset Color :=
  Finset.univ.filter fun α => F u α ≠ u ∧ col (F u α) = some j

/-- The neighbors of `u` in column `j` are the images of the colors leading there. -/
theorem filter_nbrSet_eq_image (u : Label n) (j : ℕ) :
    (nbrSet F u).filter (fun w => col w = some j) = (colorsTo F col j u).image (F u) := by
  ext w
  simp only [Finset.mem_filter, mem_nbrSet_iff, colorsTo, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hne, α, rfl⟩, hc⟩
    exact ⟨α, ⟨hne, hc⟩, rfl⟩
  · rintro ⟨α, ⟨hne, hc⟩, rfl⟩
    exact ⟨⟨hne, α, rfl⟩, hc⟩

/-- Without parallel edges, neighbors in a column are counted by colors. -/
theorem card_filter_nbrSet (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (u : Label n)
    (j : ℕ) :
    ((nbrSet F u).filter fun w => col w = some j).card = (colorsTo F col j u).card := by
  rw [filter_nbrSet_eq_image]
  apply Finset.card_image_of_injOn
  intro α hα β _ h
  exact hnp u α β (Finset.mem_filter.mp hα).2.1 h

/-- Neighbors lie in adjacent columns (any entrance). -/
theorem col_of_mem_nbrSet_gen (hcol : IsColumnFn n F entr ext col) {u w : Label n} {c : ℕ}
    (hu : col u = some c) (hw : w ∈ nbrSet F u) :
    col w = some (c + 1) ∨ (1 ≤ c ∧ col w = some (c - 1)) := by
  obtain ⟨hne, α, rfl⟩ := mem_nbrSet_iff.mp hw
  rcases hcol.2.2.2.2.1 _ c α hu hne with h | ⟨d, hd, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by rw [show c - 1 = d by omega]; exact hd⟩

/-- Labels outside the columns are isolated (any entrance). -/
theorem nbrSet_eq_empty_gen (hcol : IsColumnFn n F entr ext col) {u : Label n}
    (hu : col u = none) : nbrSet F u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hne, α, rfl⟩ := mem_nbrSet_iff.mp hw
  exact hne (hcol.2.2.2.1 u α hu)

/-- Up-degrees, without parallel edges (any entrance). -/
theorem card_up_gen (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {u : Label n} {c : ℕ} (hu : col u = some c) :
    ((nbrSet F u).filter fun w => col w = some (c + 1)).card = upDeg n c := by
  rw [card_filter_nbrSet hnp]
  exact (hcol.2.2.2.2.2.1 u c hu).1

/-- Down-degrees, without parallel edges (any entrance). -/
theorem card_down_gen (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {u : Label n} {c : ℕ} (hu : col u = some c)
    (hc : 1 ≤ c) :
    ((nbrSet F u).filter fun w => col w = some (c - 1)).card = downDeg n c := by
  rw [card_filter_nbrSet hnp, ← (hcol.2.2.2.2.2.1 u c hu).2]
  congr 1
  ext α
  simp only [colorsTo, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, c - 1, h2, by omega⟩
  · rintro ⟨h1, c', h2, h3⟩
    exact ⟨h1, by rw [show c - 1 = c' by omega]; exact h2⟩

/-- The degree of a vertex of column `c`: `upDeg n c + downDeg n c` (any entrance). -/
theorem card_nbrSet_gen (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {u : Label n} {c : ℕ} (hu : col u = some c) :
    (nbrSet F u).card = upDeg n c + downDeg n c := by
  rw [← Finset.card_filter_add_card_filter_not (fun w => col w = some (c + 1)),
    card_up_gen hnp hcol hu]
  congr 1
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [show downDeg n 0 = 0 by simp [downDeg], Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hnot
    rcases col_of_mem_nbrSet_gen hcol hu hw with h | ⟨h, _⟩
    · exact hnot h
    · omega
  · rw [← card_down_gen hnp hcol hu hc]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hnot⟩
      exact ⟨hw, ((col_of_mem_nbrSet_gen hcol hu hw).resolve_left hnot).2⟩
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun h' => ?_⟩
      rw [h] at h'
      have := Option.some.inj h'
      omega

/-- The swap of the two endpoints of a colored edge. -/
def flipArc (F : Label n → Color → Label n) (p : Σ _ : Label n, Color) : Σ _ : Label n, Color :=
  ⟨F p.1 p.2, p.2⟩

theorem flipArc_flipArc (hinv : ∀ l α, F (F l α) α = l) (p : Σ _ : Label n, Color) :
    flipArc F (flipArc F p) = p := by
  cases p
  simp [flipArc, hinv]

/-- **The incidence count** between columns `c` and `c + 1`:
`|S_c| · upDeg n c = |S_{c+1}| · downDeg n (c + 1)` (colored edges, any entrance). -/
theorem column_incidence (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F entr ext col)
    (c : ℕ) :
    (Finset.univ.filter fun l => col l = some c).card * upDeg n c =
      (Finset.univ.filter fun l => col l = some (c + 1)).card * downDeg n (c + 1) := by
  let arcs (i j : ℕ) := (Finset.univ.filter fun l => col l = some i).sigma (colorsTo F col j)
  have swap (i j : ℕ) : Set.MapsTo (flipArc F) (arcs i j) (arcs j i) := by
    rintro ⟨u, a⟩ hp
    simp only [arcs, Finset.mem_coe, Finset.mem_sigma, colorsTo, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    simpa only [arcs, Finset.mem_coe, Finset.mem_sigma, colorsTo, Finset.mem_filter,
      Finset.mem_univ, true_and, flipArc, hinv] using And.intro hp.2.2 (And.intro hp.2.1.symm hp.1)
  have h := Finset.card_nbij' (flipArc F) (flipArc F) (swap c (c + 1)) (swap (c + 1) c)
    (fun p _ => flipArc_flipArc hinv p) (fun p _ => flipArc_flipArc hinv p)
  have deg := hcol.2.2.2.2.2.1
  calc
    _ = (arcs c (c + 1)).card := by
      rw [Finset.card_sigma]
      exact (Finset.sum_const_nat (fun u hu => (deg u c (Finset.mem_filter.mp hu).2).1)).symm
    _ = (arcs (c + 1) c).card := h
    _ = _ := by
      rw [Finset.card_sigma]
      refine Finset.sum_const_nat (fun u hu => ?_)
      simpa [colorsTo] using (deg u (c + 1) (Finset.mem_filter.mp hu).2).2

/-- **Column sizes** (any entrance): column `c ≤ 2n + 1` has `2^{min(c, 2n+1−c)}` labels. -/
theorem card_column_gen (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F entr ext col) :
    ∀ c, c ≤ 2 * n + 1 →
      (Finset.univ.filter fun l => col l = some c).card = 2 ^ min c (2 * n + 1 - c) := by
  intro c
  induction c with
  | zero =>
    intro _
    have uniqueRoot : (Finset.univ.filter fun l => col l = some 0) = {entr} := by
      ext u
      simp [hcol.1]
    simp [uniqueRoot]
  | succ c ih =>
    intro htop
    have h := column_incidence hinv hcol c
    rw [ih (by omega)] at h
    by_cases hleft : c < n
    · have hmin : min c (2 * n + 1 - c) = c := by omega
      have hmin' : min (c + 1) (2 * n + 1 - (c + 1)) = c + 1 := by omega
      simp only [hmin, upDeg, ite_eq_left (show c ≤ n by omega), downDeg, Nat.succ_ne_zero,
        ite_false, ite_eq_left (show c + 1 ≤ n by omega), Nat.mul_one] at h
      rw [hmin', pow_succ]
      exact h.symm
    · by_cases hm : c = n
      · subst c
        have hmin : min n (2 * n + 1 - n) = n := by omega
        have hmin' : min (n + 1) (2 * n + 1 - (n + 1)) = n := by omega
        simp only [hmin, upDeg, le_refl, ite_true, downDeg, Nat.succ_ne_zero, ite_false,
          Nat.not_succ_le_self] at h
        rw [hmin']
        omega
      · have hmin : min c (2 * n + 1 - c) = 2 * n + 1 - c := by omega
        have hmin' : min (c + 1) (2 * n + 1 - (c + 1)) = 2 * n + 1 - (c + 1) := by omega
        have hexp : 2 * n + 1 - c = (2 * n + 1 - (c + 1)) + 1 := by omega
        rw [hmin, hexp, pow_succ] at h
        simp only [upDeg, ite_eq_right (show ¬ c ≤ n by omega),
          ite_eq_left (show c ≤ 2 * n by omega), downDeg, Nat.succ_ne_zero, ite_false,
          ite_eq_right (show ¬ c + 1 ≤ n by omega), Nat.mul_one] at h
        rw [hmin']
        omega

end Helpers

/-! #### Reflection of the columns -/

section Reflect

variable {F : Label n → Color → Label n} {entr ext : Label n} {col : Label n → Option ℕ}

/-- **The reflected column function** `c ↦ 2n + 1 − c`: it turns a column function with entrance
`entr` and exit `ext` into one with entrance `ext` and exit `entr` (`IsColumnFn.reflect`). -/
def reflectCol (n : ℕ) (col : Label n → Option ℕ) : Label n → Option ℕ :=
  fun l => (col l).map (2 * n + 1 - ·)

theorem reflectCol_eq_some (hcol : IsColumnFn n F entr ext col) {l : Label n} {k : ℕ} :
    reflectCol n col l = some k ↔ k ≤ 2 * n + 1 ∧ col l = some (2 * n + 1 - k) := by
  unfold reflectCol
  cases h : col l with
  | none => simp
  | some c =>
    have hc := hcol.2.2.1 l c h
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨by omega, by omega⟩
    · rintro ⟨hk, hck⟩
      omega

theorem reflectCol_eq_none {l : Label n} : reflectCol n col l = none ↔ col l = none := by
  simp [reflectCol]

theorem upDeg_reflect {c : ℕ} (hc : c ≤ 2 * n + 1) : upDeg n (2 * n + 1 - c) = downDeg n c := by
  unfold upDeg downDeg
  split_ifs <;> omega

theorem downDeg_reflect {c : ℕ} (hc : c ≤ 2 * n + 1) :
    downDeg n (2 * n + 1 - c) = upDeg n c := by
  unfold upDeg downDeg
  split_ifs <;> omega

/-- **Reflecting the columns** swaps the entrance and the exit. -/
theorem IsColumnFn.reflect (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F entr ext col) :
    IsColumnFn n F ext entr (reflectCol n col) := by
  have hb := hcol.2.2.1
  refine ⟨fun l => ?_, fun l => ?_, fun l k h => ((reflectCol_eq_some hcol).mp h).1,
    fun l α h => hcol.2.2.2.1 l α (reflectCol_eq_none.mp h), ?_, ?_, ?_⟩
  · rw [reflectCol_eq_some hcol, Nat.sub_zero]
    exact ⟨fun h => (hcol.2.1 l).mp h.2, fun h => ⟨by omega, (hcol.2.1 l).mpr h⟩⟩
  · rw [reflectCol_eq_some hcol, Nat.sub_self]
    exact ⟨fun h => (hcol.1 l).mp h.2, fun h => ⟨le_rfl, (hcol.1 l).mpr h⟩⟩
  · intro l k α hl hne
    obtain ⟨hk, hc⟩ := (reflectCol_eq_some hcol).mp hl
    rcases hcol.2.2.2.2.1 l _ α hc hne with h | ⟨d, hd, hdc⟩
    · have := hb _ _ h
      right
      exact ⟨k - 1, (reflectCol_eq_some hcol).mpr ⟨by omega, by rw [h]; congr 1; omega⟩,
        by omega⟩
    · left
      exact (reflectCol_eq_some hcol).mpr ⟨by omega, by rw [hd]; congr 1; omega⟩
  · intro l k hl
    obtain ⟨hk, hc⟩ := (reflectCol_eq_some hcol).mp hl
    have deg := hcol.2.2.2.2.2.1 l _ hc
    rw [upDeg_reflect hk, downDeg_reflect hk] at deg
    constructor
    · rw [← deg.2]
      congr 1
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hne => ?_
      rw [reflectCol_eq_some hcol]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨2 * n + 1 - (k + 1), h2, by omega⟩
      · rintro ⟨c', h2, h3⟩
        exact ⟨by omega, by rw [h2]; congr 1; omega⟩
    · rw [← deg.1]
      congr 1
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hne => ?_
      constructor
      · rintro ⟨c', h2, h3⟩
        obtain ⟨hc', h2'⟩ := (reflectCol_eq_some hcol).mp h2
        rw [h2']
        congr 1
        omega
      · intro h2
        have := hb _ _ h2
        refine ⟨k - 1, (reflectCol_eq_some hcol).mpr ⟨by omega, ?_⟩, ?_⟩
        · rw [h2]
          congr 1
          omega
        · have := hcol.2.2.2.2.1 l _ α hc hne
          omega
  · intro l l' hl hl'
    have hcn : ∀ x, (reflectCol n col x = some n ∨ reflectCol n col x = some (n + 1)) ↔
        (col x = some n ∨ col x = some (n + 1)) := by
      intro x
      rw [reflectCol_eq_some hcol, reflectCol_eq_some hcol,
        show 2 * n + 1 - n = n + 1 by omega, show 2 * n + 1 - (n + 1) = n by omega]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr ⟨by omega, h⟩
        · exact Or.inl ⟨by omega, h⟩
    have hg : (SimpleGraph.fromRel fun a b => reflectCol n col a = some n ∧
        reflectCol n col b = some (n + 1) ∧ ∃ α, F a α = b) =
        SimpleGraph.fromRel fun a b => col a = some n ∧ col b = some (n + 1) ∧ ∃ α, F a α = b := by
      have key : ∀ a b, (reflectCol n col a = some n ∧ reflectCol n col b = some (n + 1) ∧
          ∃ α, F a α = b) ↔ (col b = some n ∧ col a = some (n + 1) ∧ ∃ α, F b α = a) := by
        intro a b
        rw [reflectCol_eq_some hcol, reflectCol_eq_some hcol,
          show 2 * n + 1 - n = n + 1 by omega, show 2 * n + 1 - (n + 1) = n by omega]
        constructor
        · rintro ⟨⟨_, ha⟩, ⟨_, hb'⟩, α, rfl⟩
          exact ⟨hb', ha, α, hinv a α⟩
        · rintro ⟨hb', ha, α, rfl⟩
          exact ⟨⟨by omega, ha⟩, ⟨by omega, hb'⟩, α, hinv b α⟩
      ext a b
      simp only [SimpleGraph.fromRel_adj, key]
      tauto
    rw [hg]
    exact hcol.2.2.2.2.2.2 l l' ((hcn l).mp hl) ((hcn l').mp hl')

end Reflect

/-! ### No parallel edges -/

section NoParallel

variable {F : Label n → Color → Label n} {entr ext : Label n} {col : Label n → Option ℕ}

private theorem ne_of_col {u v : Label n} {i j : ℕ} (hu : col u = some i) (hv : col v = some j)
    (hij : i ≠ j) : u ≠ v := by
  rintro rfl
  exact hij (Option.some.inj (hu.symm.trans hv))

private theorem mem_colorsTo {u v : Label n} {j : ℕ} {a : Color} (hvu : v ≠ u)
    (hv : col v = some j) (ha : F u a = v) : a ∈ colorsTo F col j u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ hvu, ha ▸ hv⟩

private theorem eq_or_eq_of_card_two {s : Finset Color} {a b : Color} (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (hs : s.card = 2) {d : Color} (hd : d ∈ s) : d = a ∨ d = b := by
  have hsub : ({a, b} : Finset Color) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.mp hx]; exact hb
  have he := Finset.eq_of_subset_of_card_le hsub (by simp [hs, hab])
  rwa [← he, Finset.mem_insert, Finset.mem_singleton] at hd

/-- Two colors from column `c` to the same label of column `c + 1` are equal (positive height;
proof adapted from the UB3 statement review). Below the weld a vertex has one parent edge, and
above it one parent edge toward the exit (in the tree rooted at the exit); at the weld a double
edge would be a whole weld component, while column `n` has `2^n ≥ 2` labels. -/
private theorem forward_unique (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F entr ext col) {c : ℕ} {u v : Label n} {a b : Color}
    (hu : col u = some c) (hv : col v = some (c + 1)) (ha : F u a = v) (hb : F u b = v) :
    a = b := by
  have hne := ne_of_col hu hv (by omega)
  have ra : F v a = u := ha ▸ hinv u a
  have rb : F v b = u := hb ▸ hinv u b
  have au := mem_colorsTo hne.symm hv ha
  have bu := mem_colorsTo hne.symm hv hb
  have av := mem_colorsTo hne hu ra
  have bv := mem_colorsTo hne hu rb
  have deg := hcol.2.2.2.2.2.1
  have up : (colorsTo F col (c + 1) u).card = upDeg n c := (deg u c hu).1
  have down : (colorsTo F col c v).card = downDeg n (c + 1) := by
    simpa [colorsTo] using (deg v (c + 1) hv).2
  rcases lt_trichotomy c n with h | rfl | h
  · exact Finset.card_le_one_iff.mp (down.trans_le (by simp [downDeg, show c + 1 ≤ n by omega]))
      av bv
  · by_contra hab
    have zu : (colorsTo F col (c + 1) u).card = 2 := by simpa [upDeg] using up
    have zv : (colorsTo F col c v).card = 2 := by simpa [downDeg] using down
    have leftClosed {y : Label c} (hy : col y = some (c + 1)) (h : ∃ d, F u d = y) : y = v := by
      obtain ⟨d, hd⟩ := h
      rcases eq_or_eq_of_card_two hab au bu zu
          (mem_colorsTo (ne_of_col hu hy (by omega)).symm hy hd) with rfl | rfl
      · exact hd.symm.trans ha
      · exact hd.symm.trans hb
    have rightClosed {y : Label c} (hy : col y = some c) (h : ∃ d, F y d = v) : y = u := by
      obtain ⟨d, hd⟩ := h
      have rd : F v d = y := hd ▸ hinv y d
      rcases eq_or_eq_of_card_two hab av bv zv
          (mem_colorsTo (ne_of_col hy hv (by omega)) hy rd) with rfl | rfl
      · exact rd.symm.trans ra
      · exact rd.symm.trans rb
    let G := SimpleGraph.fromRel fun x y => col x = some c ∧ col y = some (c + 1) ∧ ∃ d, F x d = y
    have closed {x y} (hx : x = u ∨ x = v) (hxy : G.Adj x y) : y = u ∨ y = v := by
      rcases hx with rfl | rfl <;> rcases (SimpleGraph.fromRel_adj ..).mp hxy with ⟨_, h | h⟩
      · exact .inr (leftClosed h.2.1 h.2.2)
      · have impossible := Option.some.inj (hu.symm.trans h.2.1); omega
      · have impossible := Option.some.inj (hv.symm.trans h.1); omega
      · exact .inl (rightClosed h.1 h.2.2)
    have reach {w} (hw : G.Reachable u w) : w = u ∨ w = v := by
      have h := (G.reachable_iff_reflTransGen u w).mp hw
      clear hw
      induction h with
      | refl => exact .inl rfl
      | tail _ hlast ih => exact closed ih hlast
    have singleton : (Finset.univ.filter fun l => col l = some c) ⊆ {u} := by
      intro w hw
      have cw := (Finset.mem_filter.mp hw).2
      rcases reach (hcol.2.2.2.2.2.2 u w (.inl hu) (.inl cw)) with h | h
      · simp [h]
      · exact (ne_of_col cw hv (by omega) h).elim
    have bound := Finset.card_le_card singleton
    have card := card_column_gen hinv hcol c (by omega)
    rw [show min c (2 * c + 1 - c) = c by omega] at card
    have large : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hn
    simp at bound
    omega
  · have small : upDeg n c ≤ 1 := by unfold upDeg; split_ifs <;> omega
    exact Finset.card_le_one_iff.mp (up.trans_le small) au bu

end NoParallel

/-- **No parallel edges at positive height**: two colors leading from `l` to the same other label
are equal. -/
theorem eq_of_nbLabel_eq (hn : 1 ≤ n) {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) {l : Label n} {α β : Color} (hα : F l α ≠ l)
    (hαβ : F l α = F l β) : α = β := by
  obtain ⟨hinv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  cases hl : col l with
  | none => exact (hα (hcol.2.2.2.1 l α hl)).elim
  | some c =>
    rcases hcol.2.2.2.2.1 l c α hl hα with hv | ⟨d, hd, rfl⟩
    · exact forward_unique hn hinv hcol hl hv rfl hαβ.symm
    · exact forward_unique hn hinv hcol hd hl (hinv l α) (by rw [hαβ]; exact hinv l β)

/-! ### Columns, degrees and layers -/

variable {F : Label n → Color → Label n} {e : Label n} {col : Label n → Option ℕ}

/-- Labels outside the columns have no neighbors. -/
theorem nbrSet_eq_empty (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : col u = none) :
    nbrSet F u = ∅ :=
  nbrSet_eq_empty_gen hcol hu

/-- **Neighbors lie in adjacent columns.** -/
theorem col_of_mem_nbrSet (hcol : IsColumnFn n F 0 e col) {u w : Label n} {c : ℕ}
    (hu : col u = some c) (hw : w ∈ nbrSet F u) :
    col w = some (c + 1) ∨ (1 ≤ c ∧ col w = some (c - 1)) :=
  col_of_mem_nbrSet_gen hcol hu hw

/-- **Up-degrees**: a vertex of column `c` has `upDeg n c` neighbors in column `c + 1`. -/
theorem card_nbrSet_up (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} {c : ℕ} (hu : col u = some c) :
    ((nbrSet F u).filter fun w => col w = some (c + 1)).card = upDeg n c :=
  card_up_gen (fun _ _ _ h h' => eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h') hcol hu

/-- **Down-degrees**: a vertex of column `c ≥ 1` has `downDeg n c` neighbors in column `c − 1`. -/
theorem card_nbrSet_down (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} {c : ℕ} (hu : col u = some c) (hc : 1 ≤ c) :
    ((nbrSet F u).filter fun w => col w = some (c - 1)).card = downDeg n c :=
  card_down_gen (fun _ _ _ h h' => eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h') hcol hu hc

/-- **Column sizes**: column `c ≤ 2n + 1` has `2^{min(c, 2n+1−c)}` labels. -/
theorem card_column (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col) {c : ℕ}
    (hc : c ≤ 2 * n + 1) :
    (Finset.univ.filter fun l => col l = some c).card = 2 ^ min c (2 * n + 1 - c) :=
  card_column_gen hinv hcol c hc

/-- **Layer sizes**: the layer between columns `c` and `c + 1` (`c ≤ 2n`) has
`2^{min(c+1, 2n+1−c)}` edges, counted as pairs `(u, w)` with `u` in column `c`. -/
theorem card_layer (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {c : ℕ} (hc : c ≤ 2 * n) :
    (Finset.univ.filter fun p : Label n × Label n =>
      col p.1 = some c ∧ col p.2 = some (c + 1) ∧ p.2 ∈ nbrSet F p.1).card =
      2 ^ min (c + 1) (2 * n + 1 - c) := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := Finset.univ.filter fun l => col l = some c)
    (fun p hp => by simpa using (Finset.mem_filter.mp hp).2.1)]
  rw [Finset.sum_const_nat (m := upDeg n c) (fun u hu => ?_)]
  · rw [card_column_gen hinv hcol c (by omega)]
    unfold upDeg
    split_ifs with h1
    · rcases Nat.lt_or_ge c n with h | h
      · rw [show min c (2 * n + 1 - c) = c by omega,
          show min (c + 1) (2 * n + 1 - c) = c + 1 by omega, pow_succ]
      · rw [show min c (2 * n + 1 - c) = c by omega,
          show min (c + 1) (2 * n + 1 - c) = c + 1 by omega, pow_succ]
    · rw [show min c (2 * n + 1 - c) = 2 * n + 1 - c by omega,
        show min (c + 1) (2 * n + 1 - c) = 2 * n + 1 - c by omega, mul_one]
  · have hcu : col u = some c := (Finset.mem_filter.mp hu).2
    rw [← card_up_gen hnp hcol hcu]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨_, h2, h3⟩, rfl⟩ := hp
      exact ⟨h3, h2⟩
    · intro p hp q hq h
      simp only [Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · intro w hw
      simp only [Finset.mem_filter] at hw
      exact ⟨(u, w), by simp [hcu, hw.1, hw.2], rfl⟩

/-! ### The exit test -/

/-- **The exit test**: on a valid instance of positive height, the exit is the only label `u ≠ 0`
whose port `1` holds a label and whose port `2` is `none` (the roots have two neighbors, the other
vertices three, the other labels none). -/
theorem exitTest_iff (hn : 1 ≤ n) (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    (u ≠ 0 ∧ adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none) ↔ u = e := by
  obtain ⟨hinv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn hF h h'
  have hports : (adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none) ↔ (nbrSet F u).card = 2 := by
    change (((nbrSet F u).sort (· ≤ ·))[1]? ≠ none ∧ ((nbrSet F u).sort (· ≤ ·))[2]? = none) ↔ _
    simp only [ne_eq, List.getElem?_eq_none_iff, Finset.length_sort]
    omega
  have he : col e = some (2 * n + 1) := (hcol.2.1 e).mpr rfl
  have h0 : col 0 = some 0 := (hcol.1 0).mpr rfl
  have hcard : (nbrSet F u).card = 2 ↔ u = 0 ∨ u = e := by
    cases hu : col u with
    | none =>
      rw [nbrSet_eq_empty_gen hcol hu, Finset.card_empty]
      constructor
      · intro h
        omega
      · rintro (rfl | rfl)
        · rw [h0] at hu; exact absurd hu (by simp)
        · rw [he] at hu; exact absurd hu (by simp)
    | some c =>
      have hc := hcol.2.2.1 u c hu
      rw [card_nbrSet_gen hnp hcol hu]
      constructor
      · intro h
        have hc' : c = 0 ∨ c = 2 * n + 1 := by
          unfold upDeg downDeg at h
          split_ifs at h <;> omega
        rcases hc' with rfl | rfl
        · exact Or.inl ((hcol.1 u).mp hu)
        · exact Or.inr ((hcol.2.1 u).mp hu)
      · rintro (rfl | rfl)
        · rw [h0] at hu
          cases hu
          simp [upDeg, downDeg]
        · rw [he] at hu
          cases hu
          simp only [upDeg, downDeg, show ¬ (2 * n + 1 ≤ n) by omega,
            show ¬ (2 * n + 1 ≤ 2 * n) by omega, show 2 * n + 1 ≠ 0 by omega, ite_false]
  rw [hports, hcard]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact absurd h hne
    · exact h
  · rintro rfl
    refine ⟨fun h => ?_, Or.inr rfl⟩
    rw [h, h0] at he
    simp at he

/-! ### Distance -/

/-- **Every walk from the entrance to the exit has at least `2n + 1` labels**: each step changes
the column by exactly one. -/
theorem two_mul_add_one_le_length (hF : IsWeldedTrees n F 0 e) {p : List (Label n)}
    (hp : IsWalk F 0 p e) : 2 * n + 1 ≤ p.length := by
  obtain ⟨_, col, hcol⟩ := isWeldedTrees_iff.mp hF
  -- each step changes the column by one, so after `k` steps the column is at most `k`
  have bound : ∀ (q : List (Label n)) {u w : Label n} {c : ℕ}, col u = some c → IsWalk F u q w →
      ∃ d, col w = some d ∧ d ≤ c + q.length := by
    intro q
    induction q with
    | nil => intro u w c hc hq; exact ⟨c, (show u = w from hq) ▸ hc, by simp⟩
    | cons v vs ih =>
      intro u w c hc hq
      obtain ⟨⟨a, ha⟩, hne, htail⟩ := hq
      have hmem : v ∈ nbrSet F u := mem_nbrSet_iff.mpr ⟨hne, a, ha⟩
      rcases col_of_mem_nbrSet_gen hcol hc hmem with h | ⟨_, h⟩ <;>
        obtain ⟨d, hd, hle⟩ := ih h htail <;> exact ⟨d, hd, by simp; omega⟩
  obtain ⟨d, hd, hle⟩ := bound p ((hcol.1 0).2 rfl) hp
  have : d = 2 * n + 1 := Option.some.inj (hd.symm.trans ((hcol.2.1 e).2 rfl))
  omega

/-- **A walk with `2n + 1` labels is shortest.** -/
theorem isShortestWalk_of_length (hF : IsWeldedTrees n F 0 e) {p : List (Label n)}
    (hp : IsWalk F 0 p e) (hl : p.length = 2 * n + 1) : IsShortestWalk F 0 p e :=
  ⟨hp, fun _ hp' => hl ▸ two_mul_add_one_le_length hF hp'⟩

/-- **A shortest walk visits no label twice**, its start included (`IsWalk` lists omit it). -/
theorem IsShortestWalk.nodup {F : Label n → Color → Label n} {z e : Label n}
    {p : List (Label n)} (h : IsShortestWalk F z p e) : (z :: p).Nodup := by
  -- a walk through a label `x` has a strictly shorter suffix walk from `x`
  have suffix : ∀ {u x : Label n} {q : List (Label n)}, IsWalk F u q e → x ∈ q →
      ∃ q', IsWalk F x q' e ∧ q'.length < q.length := by
    intro u x q hq hx
    induction q generalizing u with
    | nil => simp at hx
    | cons v vs ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨vs, hq.2.2, by simp⟩
      · obtain ⟨q', hq', hlt⟩ := ih hq.2.2 hm
        exact ⟨q', hq', Nat.lt_trans hlt (by simp)⟩
  induction p generalizing z with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨he, hne, ht⟩ := h.isWalk
    have shortTail : IsShortestWalk F x xs e :=
      ⟨ht, fun q hq => Nat.le_of_succ_le_succ (h.2 (x :: q) ⟨he, hne, hq⟩)⟩
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih shortTail⟩
    obtain ⟨q, hq, hlt⟩ := suffix h.1 hm
    exact Nat.not_lt_of_le (h.2 q hq) hlt

/-! ### Nonbacktracking walks -/

/-- **One nonbacktracking step** from `cur`, having come from `prev`: among the neighbors of `cur`
other than `prev`, sorted increasingly, the one at index `0` (`b = false`) or `1` (`b = true`), and
`cur` itself when that index is absent (for instance `true` with a single candidate). Starting at
a root `r`, the previous label is taken to be `r` itself. On the root-to-leaf prefixes of a valid
instance there are always exactly two candidates. -/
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

/-! #### The walk recursions agree -/

/-- `nbPair` along a concatenation. -/
theorem nbPair_append (F : Label n → Color → Label n) (s : Label n × Label n) (a b : List Bool) :
    nbPair F s (a ++ b) = nbPair F (nbPair F s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (s.2, nbStep F s.1 s.2 x)

/-- `nbWalkFrom` along a concatenation. -/
theorem nbWalkFrom_append (F : Label n → Color → Label n) (p u : Label n) (a b : List Bool) :
    nbWalkFrom F p u (a ++ b) =
      nbWalkFrom F p u a ++ nbWalkFrom F (nbPair F (p, u) a).1 (nbPair F (p, u) a).2 b := by
  induction a generalizing p u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, nbWalkFrom, nbPair, ih]

/-- The last label of `nbWalkFrom` is the current label of `nbPair`. -/
theorem getLastD_nbWalkFrom (F : Label n → Color → Label n) (p u : Label n) (bs : List Bool) :
    (nbWalkFrom F p u bs).getLastD u = (nbPair F (p, u) bs).2 := by
  induction bs generalizing p u with
  | nil => rfl
  | cons b bs ih =>
    simpa only [nbWalkFrom, nbPair, List.getLastD_cons] using ih u (nbStep F p u b)

/-- `nbWalkFrom` has one label per bit. -/
theorem length_nbWalkFrom (F : Label n → Color → Label n) (p u : Label n) (bs : List Bool) :
    (nbWalkFrom F p u bs).length = bs.length := by
  induction bs generalizing p u with
  | nil => rfl
  | cons b bs ih => simp [nbWalkFrom, ih]

/-- The first `k` labels of `nbWalkFrom` are the labels along the first `k` bits. -/
theorem take_nbWalkFrom (F : Label n → Color → Label n) (p u : Label n) (bs : List Bool)
    (k : ℕ) : (nbWalkFrom F p u bs).take k = nbWalkFrom F p u (bs.take k) := by
  induction bs generalizing p u k with
  | nil => simp [nbWalkFrom]
  | cons b bs ih => cases k <;> simp [nbWalkFrom, ih]

/-- A walk has one label per bit. -/
theorem length_nbWalk (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) :
    (nbWalk F r bs).length = bs.length :=
  length_nbWalkFrom F r r bs

/-- The last label of the walk (the root for the empty walk) is its end `nbEnd`. -/
theorem getLastD_nbWalk (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) :
    (nbWalk F r bs).getLastD r = nbEnd F r bs :=
  getLastD_nbWalkFrom F r r bs

/-- The label before the last one of the walk (the root if there is none) is `nbParent`. -/
theorem dropLast_getLastD_nbWalk (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) :
    (nbWalk F r bs).dropLast.getLastD r = nbParent F r bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b _ =>
    simp only [nbWalk, nbWalkFrom_append, nbWalkFrom, List.dropLast_concat, nbParent,
      nbPair_append, nbPair]
    exact getLastD_nbWalkFrom F r r a

/-- The first `k` labels of a walk are the walk along the first `k` bits. -/
theorem take_nbWalk (F : Label n → Color → Label n) (r : Label n) (bs : List Bool) (k : ℕ) :
    (nbWalk F r bs).take k = nbWalk F r (bs.take k) :=
  take_nbWalkFrom F r r bs k

/-! #### Walk invariants (any entrance) -/

section WalkHelpers

variable {F : Label n → Color → Label n} {entr ext : Label n} {col : Label n → Option ℕ}

/-- **The invariant of a nonbacktracking walk** from the entrance after `k` steps: the current label
is in column `k`, and the previous one is the current one (`k = 0`) or a neighbor in column
`k − 1`. -/
def WalkGood (F : Label n → Color → Label n) (col : Label n → Option ℕ) (k : ℕ)
    (prev cur : Label n) : Prop :=
  col cur = some k ∧
    ((k = 0 ∧ prev = cur) ∨ (1 ≤ k ∧ col prev = some (k - 1) ∧ prev ∈ nbrSet F cur))

theorem walkGood_start (hcol : IsColumnFn n F entr ext col) : WalkGood F col 0 entr entr :=
  ⟨(hcol.1 entr).mpr rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Up to column `n`, the candidates of a nonbacktracking step are the neighbors in the next
column. -/
theorem erase_eq_filter_of_walkGood (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {k : ℕ} {prev cur : Label n}
    (hg : WalkGood F col k prev cur) (hk : k ≤ n) :
    (nbrSet F cur).erase prev = (nbrSet F cur).filter fun w => col w = some (k + 1) := by
  obtain ⟨hc, ⟨rfl, rfl⟩ | ⟨hk1, hp, hpm⟩⟩ := hg
  · rw [Finset.erase_eq_of_notMem (by simp [nbrSet])]
    symm
    rw [Finset.filter_eq_self]
    intro w hw
    rcases col_of_mem_nbrSet_gen hcol hc hw with h | ⟨h, _⟩
    · exact h
    · omega
  · have hdown : ∀ w ∈ nbrSet F cur, col w = some (k - 1) → w = prev := by
      intro w hw hcw
      have hcard := card_down_gen hnp hcol hc hk1
      rw [show downDeg n k = 1 by unfold downDeg; split_ifs <;> omega] at hcard
      exact Finset.card_le_one.mp hcard.le w (Finset.mem_filter.mpr ⟨hw, hcw⟩) prev
        (Finset.mem_filter.mpr ⟨hpm, hp⟩)
    ext w
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hw⟩
      refine ⟨hw, ?_⟩
      rcases col_of_mem_nbrSet_gen hcol hc hw with h | ⟨_, h⟩
      · exact h
      · exact absurd (hdown w hw h) hne
    · rintro ⟨hw, h⟩
      refine ⟨fun hwp => ?_, hw⟩
      rw [hwp, hp] at h
      have := Option.some.inj h
      omega

/-- Up to column `n`, a vertex has exactly two neighbors in the next column. -/
theorem card_filter_up_of_le (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {cur : Label n} {k : ℕ} (hc : col cur = some k)
    (hk : k ≤ n) : ((nbrSet F cur).filter fun w => col w = some (k + 1)).card = 2 := by
  rw [card_up_gen hnp hcol hc]
  simp [upDeg, hk]

/-- A nonbacktracking step up to column `n` goes to a neighbor in the next column. -/
theorem nbStep_mem_of_walkGood (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β)
    (hcol : IsColumnFn n F entr ext col) {k : ℕ} {prev cur : Label n}
    (hg : WalkGood F col k prev cur) (hk : k ≤ n) (b : Bool) :
    nbStep F prev cur b ∈ (nbrSet F cur).filter fun w => col w = some (k + 1) := by
  have hcard := card_filter_up_of_le hnp hcol hg.1 hk
  unfold nbStep
  rw [erase_eq_filter_of_walkGood hnp hcol hg hk]
  have hlen : (((nbrSet F cur).filter fun w => col w = some (k + 1)).sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort, hcard]
  have hi : (if b then 1 else 0) <
      (((nbrSet F cur).filter fun w => col w = some (k + 1)).sort (· ≤ ·)).length := by
    rw [hlen]
    split_ifs <;> omega
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)

/-- The invariant is kept by a step up to column `n`. -/
theorem walkGood_step (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col)
    {k : ℕ} {prev cur : Label n} (hg : WalkGood F col k prev cur) (hk : k ≤ n) (b : Bool) :
    WalkGood F col (k + 1) cur (nbStep F prev cur b) := by
  obtain ⟨hw, hcw⟩ := Finset.mem_filter.mp (nbStep_mem_of_walkGood hnp hcol hg hk b)
  exact ⟨hcw, Or.inr ⟨by omega, by simpa using hg.1, (mem_nbrSet_comm hinv).mp hw⟩⟩

/-- **The walk invariant**: from a good state after `k` steps, a nonbacktracking walk with
`k + |bs| ≤ n` is a walk to its end, and the final state is good after `k + |bs|` steps. -/
theorem walk_of_walkGood (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col) :
    ∀ (bs : List Bool) {k : ℕ} {prev cur : Label n}, WalkGood F col k prev cur →
      k + bs.length ≤ n →
      IsWalk F cur (nbWalkFrom F prev cur bs) (nbPair F (prev, cur) bs).2 ∧
        WalkGood F col (k + bs.length) (nbPair F (prev, cur) bs).1 (nbPair F (prev, cur) bs).2 := by
  intro bs
  induction bs with
  | nil =>
    intro k prev cur hg _
    exact ⟨rfl, hg⟩
  | cons b bs ih =>
    intro k prev cur hg hk
    simp only [List.length_cons] at hk
    have hk' : k ≤ n := by omega
    obtain ⟨hw, -⟩ := Finset.mem_filter.mp (nbStep_mem_of_walkGood hnp hcol hg hk' b)
    obtain ⟨hne, α, hα⟩ := mem_nbrSet_iff.mp hw
    obtain ⟨hwalk, hgood⟩ := ih (walkGood_step hinv hnp hcol hg hk' b) (by omega)
    refine ⟨⟨⟨α, hα⟩, hne, hwalk⟩, ?_⟩
    rw [List.length_cons, show k + (bs.length + 1) = k + 1 + bs.length by omega]
    exact hgood

/-- Nonbacktracking walks of at most `n` steps from the entrance (any entrance). -/
theorem isWalk_nbWalk_gen (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col)
    (bs : List Bool) (hbs : bs.length ≤ n) :
    IsWalk F entr (nbWalk F entr bs) (nbEnd F entr bs) ∧
      col (nbEnd F entr bs) = some bs.length := by
  obtain ⟨h1, h2⟩ :=
    walk_of_walkGood hinv hnp hcol bs (walkGood_start hcol) (by simpa using hbs)
  exact ⟨h1, by simpa [nbEnd] using h2.1⟩

/-- The neighbors of the end of a walk of at most `n` steps, other than its parent, are its
neighbors in the next column (any entrance). -/
theorem erase_nbParent_gen (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col)
    (bs : List Bool) (hbs : bs.length ≤ n) :
    (nbrSet F (nbEnd F entr bs)).erase (nbParent F entr bs) =
      (nbrSet F (nbEnd F entr bs)).filter fun w => col w = some (bs.length + 1) := by
  have h := (walk_of_walkGood hinv hnp hcol bs (walkGood_start hcol) (by simpa using hbs)).2
  rw [Nat.zero_add] at h
  exact erase_eq_filter_of_walkGood hnp hcol h hbs

/-- Every label of column `j ≤ n` is the end of a walk of `j` steps (any entrance). -/
theorem exists_nbPair_gen (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col) :
    ∀ j ≤ n, ∀ x, col x = some j →
      ∃ bs : List Bool, bs.length = j ∧ (nbPair F (entr, entr) bs).2 = x := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    exact ⟨[], rfl, ((hcol.1 x).mp hx).symm⟩
  | succ j ih =>
    intro hj x hx
    have hcard := card_down_gen hnp hcol hx (by omega)
    rw [show downDeg n (j + 1) = 1 by unfold downDeg; split_ifs <;> omega,
      Nat.add_sub_cancel] at hcard
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨hyx, hyc⟩ := Finset.mem_filter.mp hy
    obtain ⟨bs', hlen, hend⟩ := ih (by omega) y hyc
    have hg := (walk_of_walkGood hinv hnp hcol bs' (walkGood_start hcol) (by omega)).2
    rw [Nat.zero_add, hlen] at hg
    have hs := erase_eq_filter_of_walkGood hnp hcol hg (by omega)
    set s := nbPair F (entr, entr) bs' with hsdef
    have hxmem : x ∈ (nbrSet F s.2).filter fun w => col w = some (j + 1) := by
      rw [hend]
      exact Finset.mem_filter.mpr ⟨(mem_nbrSet_comm hinv).mp hyx, hx⟩
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxmem)
    refine ⟨bs' ++ [decide (i = 1)], by simp [hlen], ?_⟩
    rw [nbPair_append]
    change nbStep F s.1 s.2 (decide (i = 1)) = x
    unfold nbStep
    rw [hs]
    have hlen2 :
        (((nbrSet F s.2).filter fun w => col w = some (j + 1)).sort (· ≤ ·)).length = 2 := by
      rw [Finset.length_sort, card_filter_up_of_le hnp hcol hg.1 (by omega)]
    have hidx : (if decide (i = 1) then 1 else 0) = i := by
      by_cases h1 : i = 1
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
        omega
    simp only [hidx, List.getElem?_eq_getElem hi, Option.getD_some, hix]

/-- Bit lists of length `m` are the lists `List.ofFn f`. -/
theorem mem_image_ofFn_iff {m : ℕ} {bs : List Bool} :
    bs ∈ (Finset.univ : Finset (Fin m → Bool)).image List.ofFn ↔ bs.length = m := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst h
    exact Finset.mem_image.mpr ⟨fun i => bs[i], Finset.mem_univ _, List.ofFn_getElem⟩

/-- Ends of walks of `n` steps are distinct, by counting: the ends cover column `n`, which has
`2^n` labels, as many as there are bit lists of length `n` (any entrance). -/
theorem nbEnd_injOn_gen (hinv : ∀ l α, F (F l α) α = l)
    (hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β) (hcol : IsColumnFn n F entr ext col)
    (hcard : (Finset.univ.filter fun l => col l = some n).card = 2 ^ n) :
    Set.InjOn (nbEnd F entr) {bs : List Bool | bs.length = n} := by
  have key := Finset.injOn_of_surjOn_of_card_le
    (s := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn)
    (t := Finset.univ.filter fun l => col l = some n) (nbEnd F entr) ?maps ?surj ?card
  · intro a ha b hb h
    exact key (mem_image_ofFn_iff.mpr ha) (mem_image_ofFn_iff.mpr hb) h
  case maps =>
    intro bs hbs
    have hl := mem_image_ofFn_iff.mp hbs
    have h := (isWalk_nbWalk_gen hinv hnp hcol bs hl.le).2
    rw [hl] at h
    simp [h]
  case surj =>
    intro x hx
    have hxc : col x = some n := by simpa using hx
    obtain ⟨bs, hl, he⟩ := exists_nbPair_gen hinv hnp hcol n le_rfl x hxc
    exact ⟨bs, mem_image_ofFn_iff.mpr hl, he⟩
  case card =>
    rw [hcard, Finset.card_image_of_injective _ List.ofFn_injective]
    simp

end WalkHelpers

/-! #### Walks on valid instances -/

/-- **Left walks**: on a valid instance, a nonbacktracking walk of at most `n` steps from the
entrance is a walk to its end, which lies in the column equal to its length. -/
theorem isWalk_nbWalk_entrance (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length ≤ n) :
    IsWalk F 0 (nbWalk F 0 bs) (nbEnd F 0 bs) ∧ col (nbEnd F 0 bs) = some bs.length := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  exact isWalk_nbWalk_gen hinv hnp hcol bs hbs

/-- **Right walks**: on a valid instance, a nonbacktracking walk of at most `n` steps from the exit
is a walk to its end, which lies in column `2n + 1` minus its length. -/
theorem isWalk_nbWalk_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length ≤ n) :
    IsWalk F e (nbWalk F e bs) (nbEnd F e bs) ∧
      col (nbEnd F e bs) = some (2 * n + 1 - bs.length) := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  obtain ⟨h1, h2⟩ := isWalk_nbWalk_gen hinv hnp (hcol.reflect hinv) bs hbs
  exact ⟨h1, ((reflectCol_eq_some hcol).mp h2).2⟩

/-- Different bit lists of length `n` lead from the entrance to different leaves. -/
theorem nbEnd_entrance_injOn (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    Set.InjOn (nbEnd F 0) {bs : List Bool | bs.length = n} := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  refine nbEnd_injOn_gen hinv hnp hcol ?_
  rw [card_column_gen hinv hcol n (by omega), show min n (2 * n + 1 - n) = n by omega]

/-- Different bit lists of length `n` lead from the exit to different leaves. -/
theorem nbEnd_exit_injOn (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    Set.InjOn (nbEnd F e) {bs : List Bool | bs.length = n} := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  refine nbEnd_injOn_gen hinv hnp (hcol.reflect hinv) ?_
  rw [card_column_gen hinv (hcol.reflect hinv) n (by omega),
    show min n (2 * n + 1 - n) = n by omega]

/-- Every label of column `n` is the end of a left walk of `n` steps. -/
theorem exists_nbEnd_entrance (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {x : Label n} (hx : col x = some n) :
    ∃ bs : List Bool, bs.length = n ∧ nbEnd F 0 bs = x := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  exact exists_nbPair_gen hinv hnp hcol n le_rfl x hx

/-- Every label of column `n + 1` is the end of a right walk of `n` steps. -/
theorem exists_nbEnd_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {y : Label n} (hy : col y = some (n + 1)) :
    ∃ bs : List Bool, bs.length = n ∧ nbEnd F e bs = y := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  refine exists_nbPair_gen hinv hnp (hcol.reflect hinv) n le_rfl y ?_
  exact (reflectCol_eq_some hcol).mpr ⟨by omega, by rw [hy]; congr 1; omega⟩

/-- **The weld neighbors of a right leaf**: the neighbors of the end of a right walk of `n` steps,
other than the label before it, are its neighbors in column `n`. -/
theorem nbrSet_erase_nbParent_exit (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (bs : List Bool) (hbs : bs.length = n) :
    (nbrSet F (nbEnd F e bs)).erase (nbParent F e bs) =
      (nbrSet F (nbEnd F e bs)).filter fun x => col x = some n := by
  have hnp : ∀ l α β, F l α ≠ l → F l α = F l β → α = β := fun _ _ _ h h' =>
    eq_of_nbLabel_eq hn ⟨hinv, col, hcol⟩ h h'
  rw [erase_nbParent_gen hinv hnp (hcol.reflect hinv) bs hbs.le, hbs]
  refine Finset.filter_congr fun x _ => ?_
  rw [reflectCol_eq_some hcol, show 2 * n + 1 - (n + 1) = n by omega]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-! ### The weld and the assembled path -/

/-- **Hall's condition for the weld**: a set `S` of labels of column `n` has at least `|S|`
neighbors in column `n + 1`. -/
theorem card_le_card_weldNbrs (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (S : Finset (Label n)) (hS : ∀ x ∈ S, col x = some n) :
    S.card ≤ (Finset.univ.filter fun y => col y = some (n + 1) ∧ ∃ x ∈ S, x ∈ nbrSet F y).card := by
  -- double counting of the weld colors (adapted from the UB3 statement review); `hn` is not needed
  have _ := hn
  let t := Finset.univ.filter fun y => col y = some (n + 1) ∧ ∃ x ∈ S, x ∈ nbrSet F y
  let l := S.sigma (colorsTo F col (n + 1))
  let r := t.sigma (colorsTo F col n)
  have embed : Set.MapsTo (flipArc F) l r := by
    rintro ⟨x, a⟩ hp
    obtain ⟨hx, ha⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hne, hy⟩ := (Finset.mem_filter.mp ha).2
    have back : x ∈ nbrSet F (F x a) := mem_nbrSet_iff.mpr ⟨hne.symm, a, hinv x a⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, x, hx, back⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change F (F x a) a ≠ F x a; rw [hinv]; exact hne.symm,
        by change col (F (F x a) a) = some n; rw [hinv]; exact hS x hx⟩⟩
  have bound := Finset.card_le_card_of_injOn (flipArc F) embed
    ((show Function.Involutive (flipArc F) from flipArc_flipArc hinv).injective.injOn)
  have lc : l.card = S.card * 2 := by
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro u hu
    simpa [colorsTo, upDeg] using (hcol.2.2.2.2.2.1 u n (hS u hu)).1
  have rc : r.card = t.card * 2 := by
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro u hu
    simpa [colorsTo, downDeg] using (hcol.2.2.2.2.2.1 u (n + 1) (Finset.mem_filter.mp hu).2.1).2
  change S.card ≤ t.card
  omega

/-- **A reversed walk**: a walk from `a` to `b` along `p`, read backwards, is a walk from `b` to
`a` (the colors are involutions). -/
theorem isWalk_reverse {F : Label n → Color → Label n} (hinv : ∀ l α, F (F l α) α = l)
    {a b : Label n} {p : List (Label n)} (h : IsWalk F a p b) :
    IsWalk F b ((a :: p).reverse.tail) a := by
  induction p generalizing a with
  | nil => exact (show a = b from h).symm
  | cons c q ih =>
    obtain ⟨⟨α, hα⟩, hne, hq⟩ := h
    rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp)]
    exact isWalk_append_iff.mpr ⟨c, ih hq, ⟨α, by rw [← hα]; exact hinv a α⟩, hne.symm, rfl⟩

/-- **The assembled path**: if the end of a left walk of `n` steps is a neighbor of the end of a
right walk of `n` steps, the left walk followed by the reversed right walk (`L ++ (e :: R).reverse`)
is a shortest walk from the entrance to the exit. -/
theorem isShortestWalk_splice (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {bl br : List Bool} (hl : bl.length = n)
    (hr : br.length = n) (hx : nbEnd F 0 bl ∈ nbrSet F (nbEnd F e br)) :
    IsShortestWalk F 0 (nbWalk F 0 bl ++ (e :: nbWalk F e br).reverse) e := by
  have hF : IsWeldedTrees n F 0 e := ⟨hinv, col, hcol⟩
  obtain ⟨hL, -⟩ := isWalk_nbWalk_entrance hn hinv hcol bl hl.le
  obtain ⟨hR, -⟩ := isWalk_nbWalk_exit hn hinv hcol br hr.le
  set R := nbWalk F e br with hRdef
  have hRne : R ≠ [] := by
    intro h
    have := length_nbWalk F e br
    rw [← hRdef, h, hr] at this
    simp at this
    omega
  -- `(e :: R).reverse` starts with the end `y` of `R`
  have hhead : (e :: R).reverse = nbEnd F e br :: (e :: R).reverse.tail := by
    have hlast : (e :: R).getLast (List.cons_ne_nil _ _) = nbEnd F e br := by
      rw [List.getLast_cons hRne, ← getLastD_nbWalk F e br, ← hRdef,
        List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hRne, Option.getD_some]
    rw [← hlast]
    conv_lhs => rw [← List.cons_head_tail (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil e R))]
    rw [List.head_reverse]
  have hwalk : IsWalk F 0 (nbWalk F 0 bl ++ (e :: R).reverse) e := by
    refine isWalk_append_iff.mpr ⟨nbEnd F 0 bl, hL, ?_⟩
    rw [hhead]
    obtain ⟨hne, α, hα⟩ := mem_nbrSet_iff.mp ((mem_nbrSet_comm hinv).mp hx)
    exact ⟨⟨α, hα⟩, hne, isWalk_reverse hinv hR⟩
  refine isShortestWalk_of_length hF hwalk ?_
  simp only [List.length_append, List.length_reverse, List.length_cons, length_nbWalk, hl,
    hRdef, hr]
  omega

end QuantumQueryProblems.WeldedTrees.Upper
