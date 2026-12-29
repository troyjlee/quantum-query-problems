import QuantumQueryProblems.FourCycle.Lower.RectangleSums

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The families of a fixed query (manuscript §8, `lem:partition`)

Fix a queried slot `e = (u, v)`. The unordered pairs of slots of a rectangle, recorded together
with their rectangle, are organized into admissible families (first slot in the star of a first
vertex, second slot in the star of a second vertex, both vertices of the rectangle):

* **Through `e`** (`𝒜`): for `C = rows {u, r} × cols {v, b} ∋ e`, the three pairs of the other
  slots `a = (u, b)`, `a' = (r, v)`, `a'' = (r, b)` are recorded as `(a, a')`, `(a, a'')`,
  `(a', a'')` — three families with first/second vertices `(u, v)`, `(u, b)`, `(v, r)`.
* **One endpoint** (`𝓑_u ∪ 𝓑_v`): at most `8n` families following the manuscript's table
  `tab:families` and its transpose.

All rectangles appearing in the families are instances of one constructor `rectOf hn u r b c`
(rows `{u, r}`, columns `{b, c}`); off the family domains (where `u = r` or `b = c`) it is an
arbitrary default rectangle, which no family sum ever sees.

The file provides the families, their admissibility, and the coverage inequalities that turn
sums over rectangles into sums over the families, ready for the family theorems of
`FamilyBound.lean`, `FamilySecondSum.lean` and `QueryBound.lean`.
-/

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset

/-! ## A generic covering-sum transfer

If every index of `s` is the image under `f` of some index of `t`, and the summand is
nonnegative, then the sum over `s` is at most the composed sum over `t`: indices of `t` may be
dropped, split or reused. This is the only reindexing tool the partition needs. -/

/-- **Covering sums.** Nonnegative sums can be transferred along a surjection `f : t → s`
allowing multiplicities: `∑_{x ∈ s} g x ≤ ∑_{y ∈ t} g (f y)`. -/
lemma sum_le_sum_comp_of_covers {ι κ : Type} [DecidableEq ι]
    (t : Finset κ) (f : κ → ι) (s : Finset ι) (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x ∈ s, ∃ y ∈ t, f y = x) :
    ∑ x ∈ s, g x ≤ ∑ y ∈ t, g (f y) := by
  classical
  choose W hW using hs
  have hinj : Set.InjOn (fun p : {x // x ∈ s} => W p.1 p.2) ↑s.attach := by
    intro p _ q _ heq
    apply Subtype.ext
    have hb : W p.1 p.2 = W q.1 q.2 := heq
    rw [← (hW p.1 p.2).2, ← (hW q.1 q.2).2, hb]
  have himg : s.attach.image (fun p => W p.1 p.2) ⊆ t := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (hW p.1 p.2).1
  calc ∑ x ∈ s, g x = ∑ p ∈ s.attach, g p.1 := (Finset.sum_attach s g).symm
    _ = ∑ p ∈ s.attach, g (f (W p.1 p.2)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact congrArg g ((hW p.1 p.2).2).symm
    _ = ∑ y ∈ s.attach.image (fun p => W p.1 p.2), g (f y) :=
        (Finset.sum_image (f := fun y => g (f y)) hinj).symm
    _ ≤ ∑ y ∈ t, g (f y) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun y _ _ => hg (f y)

/-! ## Rectangle helpers -/

/-- Two rectangles with the same rows and the same columns are equal. -/
theorem Rect.eq_of_rows_cols {α β : Type} {C C' : Rect α β}
    (hr : C.rows = C'.rows) (hc : C.cols = C'.cols) : C = C' :=
  Prod.ext (Subtype.ext hr) (Subtype.ext hc)

/-- A two-element finset containing `x` is `{x, y}` for some `y ≠ x`. -/
lemma exists_other_of_card_two {α : Type} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) {x : α} (hx : x ∈ s) : ∃ y, y ≠ x ∧ s = {x, y} := by
  have h1 : (s.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hx, hs]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
  have hymem : y ∈ s.erase x := by rw [hy]; exact Finset.mem_singleton.mpr rfl
  refine ⟨y, Finset.ne_of_mem_erase hymem, ?_⟩
  rw [← Finset.insert_erase hx, hy]

/-- For `n ≥ 2` there are two distinct elements of `Fin n`. -/
private lemma fin_two_exists {n : ℕ} (hn : 2 ≤ n) : ∃ a b : Fin n, a ≠ b :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    intro h
    have h2 : (⟨0, by omega⟩ : Fin n).val = (⟨1, by omega⟩ : Fin n).val := congrArg Fin.val h
    simp at h2⟩

/-- The rectangle type is nonempty for `n ≥ 2`. -/
private lemma rect_nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (Rect (Fin n) (Fin n)) := by
  obtain ⟨a, b, hab⟩ := fin_two_exists hn
  exact ⟨Rect.mk' hab hab⟩

/-- **The rectangle of every query family**: rows `{u, r}`, columns `{b, c}`. On the degenerate
pairs (`u = r` or `b = c`, outside all family domains) this is an arbitrary default rectangle,
which no family sum ever sees. -/
noncomputable def rectOf {n : ℕ} (hn : 2 ≤ n) (u r b c : Fin n) : Rect (Fin n) (Fin n) :=
  if h : u ≠ r ∧ b ≠ c then Rect.mk' h.1 h.2 else Classical.choice (rect_nonempty hn)

theorem rectOf_eq {n : ℕ} (hn : 2 ≤ n) {u r b c : Fin n} (hu : u ≠ r) (hb : b ≠ c) :
    rectOf hn u r b c = Rect.mk' hu hb := by
  unfold rectOf
  split
  · next h => exact Rect.eq_of_rows_cols rfl rfl
  · next h => exact absurd ⟨hu, hb⟩ h

theorem rectOf_rows {n : ℕ} (hn : 2 ≤ n) {u r b c : Fin n} (hu : u ≠ r) (hb : b ≠ c) :
    (rectOf hn u r b c).rows = {u, r} := by
  rw [rectOf_eq hn hu hb]; rfl

theorem rectOf_cols {n : ℕ} (hn : 2 ≤ n) {u r b c : Fin n} (hu : u ≠ r) (hb : b ≠ c) :
    (rectOf hn u r b c).cols = {b, c} := by
  rw [rectOf_eq hn hu hb]; rfl

/-! ## The through-`e` families

Fix `e = (u, v)`. A rectangle through `e` has rows `{u, r}` and columns `{v, b}` with `r ≠ u`
and `b ≠ v`; its other slots are `a = (u, b)`, `a' = (r, v)` and `a'' = (r, b)`. The three
unordered pairs of `C.edges \ {e}` are recorded by three families:

* **Family 1** (the cross pairs `(a, a')`): first slots `famA u v`, second slots `famA' u v`,
  vertices `.inl u` / `.inr v`, rectangles `famC1` (rows `{u, j.1}`, columns `{v, i.2}`).
* **Family 2** (the same-column pairs `(a, a'')`): first slots `famA u v`, second slots
  `famS2 u v i` (column `i.2`), vertices `.inl u` / `.inr i.2`, rectangles `famC1`.
* **Family 3** (the same-row pairs `(a', a'')`): first slots `famA' u v`, second slots
  `famS3 u v i` (row `i.1`), vertices `.inr v` / `.inl i.1`, rectangles `famC3`
  (rows `{u, i.1}`, columns `{v, j.2}`).
-/

section Through

variable {n : ℕ}

/-- The `a`-slots `(u, b)` with `b ≠ v`: first slots of families 1 and 2. -/
def famA (u v : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 = u ∧ i.2 ≠ v

/-- The `a'`-slots `(r, v)` with `r ≠ u`: first slots of family 3, second slots of family 1. -/
def famA' (u v : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 ≠ u ∧ i.2 = v

/-- Second slots of family 2: the `a''`-slots `(r, i.2)` with `r ≠ u` (column matching `i`). -/
def famS2 (u _v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 ≠ u ∧ j.2 = i.2

/-- Second slots of family 3: the `a''`-slots `(i.1, b)` with `b ≠ v` (row matching `i`). -/
def famS3 (_u v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 = i.1 ∧ j.2 ≠ v

/-- The rectangle of families 1 and 2: rows `{u, j.1}`, columns `{v, i.2}`. -/
noncomputable def famC1 (hn : 2 ≤ n) (u v : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn u j.1 v i.2

/-- The rectangle of family 3: rows `{u, i.1}`, columns `{v, j.2}`. -/
noncomputable def famC3 (hn : 2 ≤ n) (u v : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn u i.1 v j.2

@[simp] theorem mem_famA (u v : Fin n) {i : Fin n × Fin n} :
    i ∈ famA u v ↔ i.1 = u ∧ i.2 ≠ v := by
  simp [famA]

@[simp] theorem mem_famA' (u v : Fin n) {i : Fin n × Fin n} :
    i ∈ famA' u v ↔ i.1 ≠ u ∧ i.2 = v := by
  simp [famA']

@[simp] theorem mem_famS2 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ famS2 u v i ↔ j.1 ≠ u ∧ j.2 = i.2 := by
  simp [famS2]

@[simp] theorem mem_famS3 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ famS3 u v i ↔ j.1 = i.1 ∧ j.2 ≠ v := by
  simp [famS3]

theorem famC1_rows (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n} (hj : j.1 ≠ u)
    (hi : i.2 ≠ v) : (famC1 hn u v i j).rows = {u, j.1} :=
  rectOf_rows hn (Ne.symm hj) (Ne.symm hi)

theorem famC1_cols (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n} (hj : j.1 ≠ u)
    (hi : i.2 ≠ v) : (famC1 hn u v i j).cols = {v, i.2} :=
  rectOf_cols hn (Ne.symm hj) (Ne.symm hi)

theorem famC3_rows (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n} (hi : i.1 ≠ u)
    (hj : j.2 ≠ v) : (famC3 hn u v i j).rows = {u, i.1} :=
  rectOf_rows hn (Ne.symm hi) (Ne.symm hj)

theorem famC3_cols (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n} (hi : i.1 ≠ u)
    (hj : j.2 ≠ v) : (famC3 hn u v i j).cols = {v, j.2} :=
  rectOf_cols hn (Ne.symm hi) (Ne.symm hj)

/-! ### Admissibility of the three through-`e` families

The family theorems of `FamilyBound.lean`, `FamilySecondSum.lean` and `QueryBound.lean` apply
to a family given by first slots `B ⊆ star w`, second slots `S i ⊆ star (v i)` and rectangles
`C i j` containing both vertices. This section packages those hypotheses for the three
through-`e` families, together with the distinctness of the two slots of every recorded pair
and their avoidance of the queried slot `e = (u, v)`. -/

/-- Two pairs with equal components are equal. -/
theorem eq_of_fst_eq_snd {n : ℕ} {k i : Fin n × Fin n}
    (h1 : k.1 = i.1) (h2 : k.2 = i.2) : k = i := Prod.ext h1 h2

private lemma inl_mem_rectVerts_of_rows {n : ℕ} {C : Rect (Fin n) (Fin n)} {x : Fin n}
    (hx : x ∈ C.rows) : (Sum.inl x : Vert n) ∈ rectVerts C := by
  rw [rectVerts, Finset.inl_mem_disjSum]
  exact hx

private lemma inr_mem_rectVerts_of_cols {n : ℕ} {C : Rect (Fin n) (Fin n)} {y : Fin n}
    (hy : y ∈ C.cols) : (Sum.inr y : Vert n) ∈ rectVerts C := by
  rw [rectVerts, Finset.inr_mem_disjSum]
  exact hy

/-- The first slots of families 1 and 2 lie in the row star of `u`. -/
theorem famA_sub_star (u v : Fin n) : famA u v ⊆ star (Sum.inl u : Vert n) := by
  intro i hi
  exact mem_star_inl.mpr ((mem_famA u v).mp hi).1

/-- The second slots of family 1 (and first slots of family 3) lie in the column star of `v`. -/
theorem famA'_sub_star (u v : Fin n) : famA' u v ⊆ star (Sum.inr v : Vert n) :=
  fun _ hi => mem_star_inr.mpr ((mem_famA' u v).mp hi).2

/-- The second slots of family 2 lie in the column star of the first slot's column. -/
theorem famS2_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    famS2 u v i ⊆ star (Sum.inr i.2 : Vert n) :=
  fun _ hj => mem_star_inr.mpr ((mem_famS2 u v i).mp hj).2

/-- The second slots of family 3 lie in the row star of the first slot's row. -/
theorem famS3_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    famS3 u v i ⊆ star (Sum.inl i.1 : Vert n) :=
  fun _ hj => mem_star_inl.mpr ((mem_famS3 u v i).mp hj).1

/-- The vertices of the family-1 and family-2 rectangles: `u` is a row, `v` a column. -/
theorem mem_rows_famC1 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hj : j.1 ≠ u) (hi : i.2 ≠ v) : u ∈ (famC1 hn u v i j).rows := by
  rw [famC1_rows hn hj hi]; exact Finset.mem_insert_self _ _

theorem mem_cols_famC1 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hj : j.1 ≠ u) (hi : i.2 ≠ v) : v ∈ (famC1 hn u v i j).cols := by
  rw [famC1_cols hn hj hi]; exact Finset.mem_insert_self _ _

theorem mem_cols_famC1' (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hj : j.1 ≠ u) (hi : i.2 ≠ v) : i.2 ∈ (famC1 hn u v i j).cols := by
  rw [famC1_cols hn hj hi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The vertices of the family-3 rectangles: `u` is a row, `v` a column. -/
theorem mem_rows_famC3 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hi : i.1 ≠ u) (hj : j.2 ≠ v) : u ∈ (famC3 hn u v i j).rows := by
  rw [famC3_rows hn hi hj]; exact Finset.mem_insert_self _ _

theorem mem_rows_famC3' (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hi : i.1 ≠ u) (hj : j.2 ≠ v) : i.1 ∈ (famC3 hn u v i j).rows := by
  rw [famC3_rows hn hi hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem mem_cols_famC3 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hi : i.1 ≠ u) (hj : j.2 ≠ v) : v ∈ (famC3 hn u v i j).cols := by
  rw [famC3_cols hn hi hj]; exact Finset.mem_insert_self _ _

/-- The queried slot is an edge of every family-1/2 rectangle. -/
theorem mem_edges_famC1 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hj : j.1 ≠ u) (hi : i.2 ≠ v) : (u, v) ∈ (famC1 hn u v i j).edges :=
  Rect.mem_edges.mpr ⟨mem_rows_famC1 hn hj hi, mem_cols_famC1 hn hj hi⟩

/-- **The slots of the through-`e` parametrization**: for `i ∈ famA u v` and `j ∈ famA' u v`
the three slots `i`, `j` and `(j.1, i.2)` are pairwise distinct and differ from `e = (u, v)`. -/
theorem fam_slots_ne (u v : Fin n) {i j : Fin n × Fin n}
    (hi : i ∈ famA u v) (hj : j ∈ famA' u v) :
    i ≠ j ∧ i ≠ (j.1, i.2) ∧ j ≠ (j.1, i.2)
      ∧ i ≠ (u, v) ∧ j ≠ (u, v) ∧ (j.1, i.2) ≠ (u, v) := by
  obtain ⟨hi1, hi2⟩ := (mem_famA u v).mp hi
  obtain ⟨hj1, hj2⟩ := (mem_famA' u v).mp hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hf : i.1 = j.1 := congrArg Prod.fst h
    rw [hi1] at hf
    exact hj1 hf.symm
  · intro h
    have hf : i.1 = j.1 := by rw [h]
    rw [hi1] at hf
    exact hj1 hf.symm
  · intro h
    have hs : j.2 = i.2 := by rw [h]
    rw [hj2] at hs
    exact hi2 hs.symm
  · intro h
    exact hi2 (congrArg Prod.snd h)
  · intro h
    exact hj1 (congrArg Prod.fst h)
  · intro h
    exact hj1 (congrArg Prod.fst h)

/-- **Family 1 admissibility**: first slots `famA u v`, second slots `famA' u v`, rectangle
`famC1`, vertices `.inl u` and `.inr v`. -/
theorem fam1_adm (hn : 2 ≤ n) (u v : Fin n) : ∀ i ∈ famA u v,
    famA' u v ⊆ star (Sum.inr v : Vert n)
      ∧ ∀ j ∈ famA' u v, (Sum.inl u : Vert n) ∈ rectVerts (famC1 hn u v i j)
        ∧ (Sum.inr v : Vert n) ∈ rectVerts (famC1 hn u v i j) := by
  intro i hi
  obtain ⟨_, hi2⟩ := (mem_famA u v).mp hi
  refine ⟨famA'_sub_star u v, fun j hj => ?_⟩
  obtain ⟨hj1, hj2⟩ := (mem_famA' u v).mp hj
  exact ⟨inl_mem_rectVerts_of_rows (mem_rows_famC1 hn hj1 hi2),
    inr_mem_rectVerts_of_cols (mem_cols_famC1 hn hj1 hi2)⟩

/-- **Family 2 admissibility**: first slots `famA u v`, second slots `famS2 u v i`, rectangle
`famC1`, vertices `.inl u` and `.inr i.2`. -/
theorem fam2_adm (hn : 2 ≤ n) (u v : Fin n) : ∀ i ∈ famA u v,
    famS2 u v i ⊆ star (Sum.inr i.2 : Vert n)
      ∧ ∀ j ∈ famS2 u v i, (Sum.inl u : Vert n) ∈ rectVerts (famC1 hn u v i j)
        ∧ (Sum.inr i.2 : Vert n) ∈ rectVerts (famC1 hn u v i j) := by
  intro i hi
  obtain ⟨_, hi2⟩ := (mem_famA u v).mp hi
  refine ⟨famS2_sub_star u v i, fun j hj => ?_⟩
  obtain ⟨hj1, hj2⟩ := (mem_famS2 u v i).mp hj
  exact ⟨inl_mem_rectVerts_of_rows (mem_rows_famC1 hn hj1 hi2),
    inr_mem_rectVerts_of_cols (mem_cols_famC1' hn hj1 hi2)⟩

/-- **Family 3 admissibility**: first slots `famA' u v`, second slots `famS3 u v i`, rectangle
`famC3`, vertices `.inr v` and `.inl i.1`. -/
theorem fam3_adm (hn : 2 ≤ n) (u v : Fin n) : ∀ i ∈ famA' u v,
    famS3 u v i ⊆ star (Sum.inl i.1 : Vert n)
      ∧ ∀ j ∈ famS3 u v i, (Sum.inr v : Vert n) ∈ rectVerts (famC3 hn u v i j)
        ∧ (Sum.inl i.1 : Vert n) ∈ rectVerts (famC3 hn u v i j) := by
  intro i hi
  obtain ⟨hi1, _⟩ := (mem_famA' u v).mp hi
  refine ⟨famS3_sub_star u v i, fun j hj => ?_⟩
  obtain ⟨_, hj2⟩ := (mem_famS3 u v i).mp hj
  exact ⟨inr_mem_rectVerts_of_cols (mem_cols_famC3 hn hi1 hj2),
    inl_mem_rectVerts_of_rows (mem_rows_famC3' hn hi1 hj2)⟩

/-- The two slots of every recorded pair are distinct (families 1, 2 and 3). -/
theorem fam1_ne (u v : Fin n) : ∀ i ∈ famA u v, ∀ j ∈ famA' u v, i ≠ j :=
  fun _ hi _ hj => (fam_slots_ne u v hi hj).1

theorem fam2_ne (u v : Fin n) : ∀ i ∈ famA u v, ∀ j ∈ famS2 u v i, i ≠ j := by
  intro i hi j hj
  obtain ⟨hi1, _⟩ := (mem_famA u v).mp hi
  obtain ⟨hj1, _⟩ := (mem_famS2 u v i).mp hj
  intro h
  have hf : i.1 = j.1 := congrArg Prod.fst h
  rw [hi1] at hf
  exact hj1 hf.symm

theorem fam3_ne (u v : Fin n) : ∀ i ∈ famA' u v, ∀ j ∈ famS3 u v i, i ≠ j := by
  intro i hi j hj
  obtain ⟨_, hi2⟩ := (mem_famA' u v).mp hi
  obtain ⟨_, hj2⟩ := (mem_famS3 u v i).mp hj
  intro h
  exact hj2 ((congrArg Prod.snd h).symm.trans hi2)

/-- Every recorded slot differs from the queried slot `e = (u, v)`. -/
theorem famA_ne_e (u v : Fin n) : ∀ i ∈ famA u v, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_famA u v).mp hi).2 (congrArg Prod.snd h)

theorem famA'_ne_e (u v : Fin n) : ∀ i ∈ famA' u v, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_famA' u v).mp hi).1 (congrArg Prod.fst h)

theorem famS2_ne_e (u v : Fin n) (i : Fin n × Fin n) : ∀ j ∈ famS2 u v i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_famS2 u v i).mp hj).1 (congrArg Prod.fst h)

theorem famS3_ne_e (u v : Fin n) (i : Fin n × Fin n) : ∀ j ∈ famS3 u v i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_famS3 u v i).mp hj).2 (congrArg Prod.snd h)

end Through

end QuantumQueryProblems.FourCycle.Improved
