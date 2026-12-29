import QuantumQueryProblems.FourCycle.Improved.Partition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The one-endpoint families of a fixed query (manuscript §8, `lem:partition` (b))

Fix the queried slot `e = (u, v)`. A rectangle of `𝓑_u` (`oneEndRow u v`) has rows `{u, r}` with
`r ≠ u` and columns `{b, c}` with `b ≠ c` and `v ∉ {b, c}`; its four slots are

  `A = (u, b)`, `B = (u, c)`, `D = (r, b)`, `E = (r, c)`.

The manuscript's table `tab:families` records the six unordered pairs of these slots in six rows,
each row a family for each value of one fixed parameter. Rows three and four share their
first-slot set, and so do rows five and six; the six rows give four templates for `𝓑_u`:

* **`T1`** (`oeB1`, `oeS1`, `oeC1`): the row-`u` pairs `(A, B)`; fixed parameter `r ≠ u`;
  both vertices `inl u`; rectangle `rows {u, r}, cols {i.2, j.2}`.
* **`T2`** (`oeB2`, `oeS2`, `oeC1`): the row-`r` pairs `(D, E)`; fixed parameter `r ≠ u`;
  both vertices `inl r`; the same rectangle map as `T1`.
* **`T3`** (`oeB3`, `oeS3`, `oeC3`): the same-column pairs `(A, D)` and `(B, E)`; fixed
  parameter `x` (the other column); vertices `inl u` / `inr i.2`;
  rectangle `rows {u, j.1}, cols {x, i.2}`.
* **`T4`** (`oeB3`, `oeS4`, `oeC4`): the diagonal pairs `(A, E)` and `(B, D)`; fixed
  parameter `x`; vertices `inl u` / `inr x`;
  rectangle `rows {u, j.1}, cols {i.2, j.2}`.

The transposed templates `T5`–`T8` (`oeB5`…`oeC8`) do the same for `𝓑_v` (`oneEndCol u v`),
whose rectangles have columns `{v, w}` with `w ≠ v` and rows avoiding `u`; the row/column roles
and the vertices `inl`/`inr` are exchanged. In total at most `8n` admissible families record all
pairs of slots of all one-endpoint rectangles, and no recorded slot equals `e`.

The file provides the families, their membership, admissibility, distinctness and `e`-avoidance
lemmas, the edge structure of the anchor rectangles (`oeC1`, `oeC5`), and the coverage lemmas
presenting every rectangle of `oneEndRow u v` (resp. `oneEndCol u v`) as `oeC1 hn u r i j`
(resp. `oeC5 hn v w i j`), ready for the family theorems of `FamilyBound.lean`,
`FamilySecondSum.lean` and `QueryBound.lean`.
-/

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset

/-! ## Rectangle helpers

Private copies of the vertex-membership helpers of `Partition.lean` (private there), the
symmetry of `rectOf` in its two columns (used when regrouping sums onto the templates), and a
reparametrization lemma for nonnegative sums. -/

private lemma inl_mem_rectVerts_of_rows' {n : ℕ} {C : Rect (Fin n) (Fin n)} {x : Fin n}
    (hx : x ∈ C.rows) : (Sum.inl x : Vert n) ∈ rectVerts C := by
  rw [rectVerts, Finset.inl_mem_disjSum]
  exact hx

private lemma inr_mem_rectVerts_of_cols' {n : ℕ} {C : Rect (Fin n) (Fin n)} {y : Fin n}
    (hy : y ∈ C.cols) : (Sum.inr y : Vert n) ∈ rectVerts C := by
  rw [rectVerts, Finset.inr_mem_disjSum]
  exact hy

/-- `rectOf` is symmetric in its two column arguments. -/
theorem rectOf_comm {n : ℕ} (hn : 2 ≤ n) {u r b c : Fin n} (hu : u ≠ r) (hb : b ≠ c) :
    rectOf hn u r b c = rectOf hn u r c b := by
  have hcols : ({b, c} : Finset (Fin n)) = {c, b} := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [rectOf_eq hn hu hb, rectOf_eq hn hu (Ne.symm hb)]
  exact Rect.eq_of_rows_cols rfl hcols

/-- **Reparametrization of nonnegative sums.** If `φ` maps `t` injectively into `s`, then
`∑_{y ∈ t} G (φ y) ≤ ∑_{x ∈ s} G x`: the terms of `t` reappear on the right, possibly with
multiplicities and possibly together with further nonnegative terms. -/
private lemma sum_le_sum_of_mapsTo {ι κ : Type} [DecidableEq κ]
    (t : Finset ι) (φ : ι → κ) (s : Finset κ) (G : κ → ℝ) (hnn : ∀ x, 0 ≤ G x)
    (hmaps : ∀ y ∈ t, φ y ∈ s) (hinj : Set.InjOn φ ↑t) :
    ∑ y ∈ t, G (φ y) ≤ ∑ x ∈ s, G x := by
  have hsub : t.image φ ⊆ s := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hmaps y hy
  calc ∑ y ∈ t, G (φ y) = ∑ x ∈ t.image φ, G x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ s, G x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnn x

/-! ## The row templates (`𝓑_u`) -/

section Row

variable {n : ℕ}

/-- **`T1` first slots**: the slots of row `u` outside column `v` (the `A`-slots). -/
def oeB1 (u v : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 = u ∧ i.2 ≠ v

/-- **`T1` second slots**: the slots of row `u` outside column `v` and outside the first slot's
column (the `B`-slots of the pair `(A, B)`). -/
def oeS1 (u v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 = u ∧ j.2 ≠ v ∧ j.2 ≠ i.2

/-- **`T1`/`T2` rectangle**: rows `{u, r}`, columns `{i.2, j.2}`. -/
noncomputable def oeC1 (hn : 2 ≤ n) (u r : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn u r i.2 j.2

/-- **`T2` first slots**: the slots of row `r` (the `D`-slots). -/
def oeB2 (r : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 = r

/-- **`T2` second slots**: the slots of row `r` outside the first slot's column (the
`E`-slots of the pair `(D, E)`). -/
def oeS2 (r : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 = r ∧ j.2 ≠ i.2

/-- **`T3`/`T4` first slots**: the slots of row `u` outside columns `v` and `x`. -/
def oeB3 (u v x : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 = u ∧ i.2 ≠ v ∧ i.2 ≠ x

/-- **`T3` second slots**: the slots of the first slot's column outside row `u` — exactly
`famS2 u v i` (the `D`-slots of the pair `(A, D)`). -/
def oeS3 (u v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  famS2 u v i

/-- **`T3` rectangle**: rows `{u, j.1}`, columns `{x, i.2}`. -/
noncomputable def oeC3 (hn : 2 ≤ n) (u x : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn u j.1 x i.2

/-- **`T4` second slots**: the slots of column `x` outside row `u` (the `E`-slots of the
diagonal pair `(A, E)`). -/
def oeS4 (u x : Fin n) (_i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 ≠ u ∧ j.2 = x

/-- **`T4` rectangle**: rows `{u, j.1}`, columns `{i.2, j.2}`. -/
noncomputable def oeC4 (hn : 2 ≤ n) (u _x : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn u j.1 i.2 j.2

@[simp] theorem mem_oeB1 (u v : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB1 u v ↔ i.1 = u ∧ i.2 ≠ v := by simp [oeB1]

@[simp] theorem mem_oeS1 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS1 u v i ↔ j.1 = u ∧ j.2 ≠ v ∧ j.2 ≠ i.2 := by simp [oeS1]

@[simp] theorem mem_oeB2 (r : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB2 r ↔ i.1 = r := by simp [oeB2]

@[simp] theorem mem_oeS2 (r : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS2 r i ↔ j.1 = r ∧ j.2 ≠ i.2 := by simp [oeS2]

@[simp] theorem mem_oeB3 (u v x : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB3 u v x ↔ i.1 = u ∧ i.2 ≠ v ∧ i.2 ≠ x := by simp [oeB3]

@[simp] theorem mem_oeS3 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS3 u v i ↔ j.1 ≠ u ∧ j.2 = i.2 := by simp [oeS3]

@[simp] theorem mem_oeS4 (u x : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS4 u x i ↔ j.1 ≠ u ∧ j.2 = x := by simp [oeS4]

theorem oeC1_rows (hn : 2 ≤ n) {u r : Fin n} (hu : u ≠ r) {i j : Fin n × Fin n}
    (hij : i.2 ≠ j.2) : (oeC1 hn u r i j).rows = {u, r} :=
  rectOf_rows hn hu hij

theorem oeC1_cols (hn : 2 ≤ n) {u r : Fin n} (hu : u ≠ r) {i j : Fin n × Fin n}
    (hij : i.2 ≠ j.2) : (oeC1 hn u r i j).cols = {i.2, j.2} :=
  rectOf_cols hn hu hij

theorem oeC3_rows (hn : 2 ≤ n) {u x : Fin n} {i j : Fin n × Fin n} (hj : u ≠ j.1)
    (hi : x ≠ i.2) : (oeC3 hn u x i j).rows = {u, j.1} :=
  rectOf_rows hn hj hi

theorem oeC3_cols (hn : 2 ≤ n) {u x : Fin n} {i j : Fin n × Fin n} (hj : u ≠ j.1)
    (hi : x ≠ i.2) : (oeC3 hn u x i j).cols = {x, i.2} :=
  rectOf_cols hn hj hi

theorem oeC4_rows (hn : 2 ≤ n) {u x : Fin n} {i j : Fin n × Fin n} (hj : u ≠ j.1)
    (hi : i.2 ≠ j.2) : (oeC4 hn u x i j).rows = {u, j.1} :=
  rectOf_rows hn hj hi

theorem oeC4_cols (hn : 2 ≤ n) {u x : Fin n} {i j : Fin n × Fin n} (hj : u ≠ j.1)
    (hi : i.2 ≠ j.2) : (oeC4 hn u x i j).cols = {i.2, j.2} :=
  rectOf_cols hn hj hi

/-! ### Admissibility, distinctness and `e`-avoidance of the row templates -/

/-- The first slots of `T1` lie in the row star of `u`. -/
theorem oeB1_sub_star (u v : Fin n) : oeB1 u v ⊆ star (Sum.inl u : Vert n) :=
  fun _ hi => mem_star_inl.mpr ((mem_oeB1 u v).mp hi).1

/-- The second slots of `T1` lie in the row star of `u`. -/
theorem oeS1_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    oeS1 u v i ⊆ star (Sum.inl u : Vert n) :=
  fun _ hj => mem_star_inl.mpr ((mem_oeS1 u v i).mp hj).1

/-- The first slots of `T2` lie in the row star of `r`. -/
theorem oeB2_sub_star (r : Fin n) : oeB2 r ⊆ star (Sum.inl r : Vert n) :=
  fun _ hi => mem_star_inl.mpr ((mem_oeB2 r).mp hi)

/-- The second slots of `T2` lie in the row star of `r`. -/
theorem oeS2_sub_star (r : Fin n) (i : Fin n × Fin n) :
    oeS2 r i ⊆ star (Sum.inl r : Vert n) :=
  fun _ hj => mem_star_inl.mpr ((mem_oeS2 r i).mp hj).1

/-- The first slots of `T3`/`T4` lie in the row star of `u`. -/
theorem oeB3_sub_star (u v x : Fin n) : oeB3 u v x ⊆ star (Sum.inl u : Vert n) :=
  fun _ hi => mem_star_inl.mpr ((mem_oeB3 u v x).mp hi).1

/-- The second slots of `T3` lie in the column star of the first slot's column. -/
theorem oeS3_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    oeS3 u v i ⊆ star (Sum.inr i.2 : Vert n) :=
  famS2_sub_star u v i

/-- The second slots of `T4` lie in the column star of `x`. -/
theorem oeS4_sub_star (u x : Fin n) (i : Fin n × Fin n) :
    oeS4 u x i ⊆ star (Sum.inr x : Vert n) :=
  fun _ hj => mem_star_inr.mpr ((mem_oeS4 u x i).mp hj).2

/-- **`T1` admissibility**: first vertex `inl u`, second vertex `inl u`. -/
theorem oeT1_adm (hn : 2 ≤ n) (u v r : Fin n) (hr : u ≠ r) : ∀ i ∈ oeB1 u v,
    oeS1 u v i ⊆ star (Sum.inl u : Vert n) ∧ ∀ j ∈ oeS1 u v i,
      (Sum.inl u : Vert n) ∈ rectVerts (oeC1 hn u r i j) := by
  intro i hi
  refine ⟨oeS1_sub_star u v i, fun j hj => ?_⟩
  have hij : i.2 ≠ j.2 := fun h => ((mem_oeS1 u v i).mp hj).2.2 h.symm
  exact inl_mem_rectVerts_of_rows' (by
    rw [oeC1_rows hn hr hij]; exact Finset.mem_insert_self _ _)

/-- **`T2` admissibility**: first vertex `inl r`, second vertex `inl r`. -/
theorem oeT2_adm (hn : 2 ≤ n) (u r : Fin n) (hr : u ≠ r) : ∀ i ∈ oeB2 r,
    oeS2 r i ⊆ star (Sum.inl r : Vert n) ∧ ∀ j ∈ oeS2 r i,
      (Sum.inl r : Vert n) ∈ rectVerts (oeC1 hn u r i j) := by
  intro i hi
  refine ⟨oeS2_sub_star r i, fun j hj => ?_⟩
  have hij : i.2 ≠ j.2 := fun h => ((mem_oeS2 r i).mp hj).2 h.symm
  exact inl_mem_rectVerts_of_rows' (by
    rw [oeC1_rows hn hr hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- **`T3` admissibility**: first vertex `inl u`, second vertex `inr i.2`. -/
theorem oeT3_adm (hn : 2 ≤ n) (u v x : Fin n) : ∀ i ∈ oeB3 u v x,
    oeS3 u v i ⊆ star (Sum.inr i.2 : Vert n) ∧ ∀ j ∈ oeS3 u v i,
      (Sum.inl u : Vert n) ∈ rectVerts (oeC3 hn u x i j)
        ∧ (Sum.inr i.2 : Vert n) ∈ rectVerts (oeC3 hn u x i j) := by
  intro i hi
  refine ⟨oeS3_sub_star u v i, fun j hj => ?_⟩
  obtain ⟨hj1, -⟩ := (mem_oeS3 u v i).mp hj
  have hix : x ≠ i.2 := Ne.symm ((mem_oeB3 u v x).mp hi).2.2
  have huji : u ≠ j.1 := fun h => hj1 h.symm
  exact ⟨inl_mem_rectVerts_of_rows' (by
      rw [oeC3_rows hn huji hix]; exact Finset.mem_insert_self _ _),
    inr_mem_rectVerts_of_cols' (by
      rw [oeC3_cols hn huji hix]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- **`T4` admissibility**: first vertex `inl u`, second vertex `inr x`. -/
theorem oeT4_adm (hn : 2 ≤ n) (u v x : Fin n) : ∀ i ∈ oeB3 u v x,
    oeS4 u x i ⊆ star (Sum.inr x : Vert n) ∧ ∀ j ∈ oeS4 u x i,
      (Sum.inl u : Vert n) ∈ rectVerts (oeC4 hn u x i j)
        ∧ (Sum.inr x : Vert n) ∈ rectVerts (oeC4 hn u x i j) := by
  intro i hi
  refine ⟨oeS4_sub_star u x i, fun j hj => ?_⟩
  obtain ⟨hj1, hj2⟩ := (mem_oeS4 u x i).mp hj
  have hix : i.2 ≠ x := ((mem_oeB3 u v x).mp hi).2.2
  have hij : i.2 ≠ j.2 := fun h => hix (h.trans hj2)
  have huji : u ≠ j.1 := fun h => hj1 h.symm
  refine ⟨inl_mem_rectVerts_of_rows' (by
      rw [oeC4_rows hn huji hij]; exact Finset.mem_insert_self _ _),
    inr_mem_rectVerts_of_cols' ?_⟩
  rw [oeC4_cols hn huji hij, ← hj2]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The two slots of a `T1` pair are distinct. -/
theorem oeT1_ne (u v : Fin n) : ∀ i ∈ oeB1 u v, ∀ j ∈ oeS1 u v i, i ≠ j := by
  intro i _ j hj
  exact fun h => ((mem_oeS1 u v i).mp hj).2.2 (congrArg Prod.snd h).symm

/-- The two slots of a `T2` pair are distinct. -/
theorem oeT2_ne (r : Fin n) : ∀ i ∈ oeB2 r, ∀ j ∈ oeS2 r i, i ≠ j := by
  intro i _ j hj
  exact fun h => ((mem_oeS2 r i).mp hj).2 (congrArg Prod.snd h).symm

/-- The two slots of a `T3` pair are distinct. -/
theorem oeT3_ne (u v x : Fin n) : ∀ i ∈ oeB3 u v x, ∀ j ∈ oeS3 u v i, i ≠ j := by
  intro i hi j hj
  refine fun h => ?_
  have hf : i.1 = j.1 := congrArg Prod.fst h
  rw [((mem_oeB3 u v x).mp hi).1] at hf
  exact ((mem_oeS3 u v i).mp hj).1 hf.symm

/-- The two slots of a `T4` pair are distinct. -/
theorem oeT4_ne (u v x : Fin n) : ∀ i ∈ oeB3 u v x, ∀ j ∈ oeS4 u x i, i ≠ j := by
  intro i hi j hj
  refine fun h => ?_
  have h2 : i.2 = j.2 := congrArg Prod.snd h
  rw [((mem_oeS4 u x i).mp hj).2] at h2
  exact ((mem_oeB3 u v x).mp hi).2.2 h2

/-- Every recorded slot of `T1` differs from `e = (u, v)`. -/
theorem oeB1_ne_e (u v : Fin n) : ∀ i ∈ oeB1 u v, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_oeB1 u v).mp hi).2 (congrArg Prod.snd h)

theorem oeS1_ne_e (u v : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS1 u v i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_oeS1 u v i).mp hj).2.1 (congrArg Prod.snd h)

/-- Every recorded slot of `T2` differs from `e = (u, v)` (the parameter row differs from `u`). -/
theorem oeT2_ne_e (u v r : Fin n) (hr : r ≠ u) : ∀ i ∈ oeB2 r, i ≠ (u, v) := by
  intro i hi
  exact fun h => hr (((mem_oeB2 r).mp hi).symm.trans (congrArg Prod.fst h))

theorem oeT2_ne_e' (u v r : Fin n) (hr : r ≠ u) (i : Fin n × Fin n) :
    ∀ j ∈ oeS2 r i, j ≠ (u, v) := by
  intro j hj
  exact fun h => hr (((mem_oeS2 r i).mp hj).1.symm.trans (congrArg Prod.fst h))

/-- Every recorded slot of `T3`/`T4` differs from `e = (u, v)`. -/
theorem oeB3_ne_e (u v x : Fin n) : ∀ i ∈ oeB3 u v x, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_oeB3 u v x).mp hi).2.1 (congrArg Prod.snd h)

theorem oeS3_ne_e (u v : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS3 u v i, j ≠ (u, v) :=
  famS2_ne_e u v i

theorem oeS4_ne_e (u v x : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS4 u x i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_oeS4 u x i).mp hj).1 (congrArg Prod.fst h)

/-! ### The anchor rectangles of the row class

For the per-block bound, every rectangle of `𝓑_u` is presented as `oeC1 hn u r i j` with
`i ∈ oeB1 u v`, `j ∈ oeS1 u v i` and `r ≠ u`; its four slots are then `i`, `j`, `(r, i.2)` and
`(r, j.2)`. -/

/-- **The four slots of a `T1` rectangle.** For `i ∈ oeB1 u v`, `j ∈ oeS1 u v i` and `r ≠ u`
the rectangle `oeC1 hn u r i j` has rows `{u, r}` and columns `{i.2, j.2}`, so its edges are
exactly `i`, `j`, `(r, i.2)` and `(r, j.2)`. -/
theorem edges_oeC1 (hn : 2 ≤ n) {u v r : Fin n} (hr : r ≠ u) {i j : Fin n × Fin n}
    (hi : i ∈ oeB1 u v) (hj : j ∈ oeS1 u v i) :
    (oeC1 hn u r i j).edges = {i, j, (r, i.2), (r, j.2)} := by
  have hi1 : i.1 = u := ((mem_oeB1 u v).mp hi).1
  have hj1 : j.1 = u := ((mem_oeS1 u v i).mp hj).1
  have hij : i.2 ≠ j.2 := fun h => ((mem_oeS1 u v i).mp hj).2.2 h.symm
  have hu : u ≠ r := Ne.symm hr
  ext x
  simp only [Rect.mem_edges, oeC1_rows hn hu hij, oeC1_cols hn hu hij,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (Prod.ext (h1.trans hi1.symm) h2)
    · exact Or.inr (Or.inl (Prod.ext (h1.trans hj1.symm) h2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
  · rintro (h | h | h | h)
    · exact ⟨Or.inl (by rw [h]; exact hi1), Or.inl (by rw [h])⟩
    · exact ⟨Or.inl (by rw [h]; exact hj1), Or.inr (by rw [h])⟩
    · exact ⟨Or.inr (by simp [h]), Or.inl (by simp [h])⟩
    · exact ⟨Or.inr (by simp [h]), Or.inr (by simp [h])⟩

/-- **The slots of a `T1` rectangle are pairwise distinct and avoid `e`.** -/
theorem oeC1_slots_ne {u v r : Fin n} (hr : r ≠ u) {i j : Fin n × Fin n}
    (hi : i ∈ oeB1 u v) (hj : j ∈ oeS1 u v i) :
    i ≠ j ∧ i ≠ (r, i.2) ∧ i ≠ (r, j.2) ∧ j ≠ (r, i.2) ∧ j ≠ (r, j.2)
      ∧ (r, i.2) ≠ (r, j.2)
      ∧ i ≠ (u, v) ∧ j ≠ (u, v) ∧ (r, i.2) ≠ (u, v) ∧ (r, j.2) ≠ (u, v) := by
  obtain ⟨hi1, hi2⟩ := (mem_oeB1 u v).mp hi
  obtain ⟨hj1, hj2, hj3⟩ := (mem_oeS1 u v i).mp hj
  exact ⟨fun h => hj3 (congrArg Prod.snd h).symm,
    fun h => hr ((congrArg Prod.fst h).symm.trans hi1),
    fun h => hr ((congrArg Prod.fst h).symm.trans hi1),
    fun h => hr ((congrArg Prod.fst h).symm.trans hj1),
    fun h => hr ((congrArg Prod.fst h).symm.trans hj1),
    fun h => hj3 (congrArg Prod.snd h).symm,
    fun h => hi2 (congrArg Prod.snd h),
    fun h => hj2 (congrArg Prod.snd h),
    fun h => hr (congrArg Prod.fst h),
    fun h => hr (congrArg Prod.fst h)⟩

/-- **The queried slot is not an edge of any `𝓑_u` rectangle.** -/
theorem notMem_edges_oeC1 (hn : 2 ≤ n) {u v r : Fin n} (hr : r ≠ u) {i j : Fin n × Fin n}
    (hi : i ∈ oeB1 u v) (hj : j ∈ oeS1 u v i) :
    (u, v) ∉ (oeC1 hn u r i j).edges := by
  rw [edges_oeC1 hn hr hi hj]
  intro h
  have hne := oeC1_slots_ne hr hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact hne.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.2.2 h.symm

/-- **Coverage of `𝓑_u` by the `T1` rectangles**: every rectangle containing the row `u` and
avoiding the column `v` is `oeC1 hn u r i j` for some `r ≠ u`, `i ∈ oeB1 u v` and
`j ∈ oeS1 u v i`. -/
theorem exists_oeC1_of_mem_oneEndRow (hn : 2 ≤ n) {u v : Fin n}
    {C : Rect (Fin n) (Fin n)} (hmem : C ∈ oneEndRow u v) :
    ∃ r i j, r ≠ u ∧ i ∈ oeB1 u v ∧ j ∈ oeS1 u v i ∧ C = oeC1 hn u r i j := by
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨hu, hv⟩ := hmem
  obtain ⟨r, hr, hru⟩ := exists_other_of_card_two C.1.2 hu
  obtain ⟨a₁, a₂, b₁, b₂, -, hb, -, hcols⟩ := C.exists_eq
  have hb1 : b₁ ≠ v := by
    intro h
    exact hv (by rw [hcols]; simp [h])
  have hb2 : b₂ ≠ v := by
    intro h
    exact hv (by rw [hcols]; simp [h])
  refine ⟨r, (u, b₁), (u, b₂), hr, (mem_oeB1 u v).mpr ⟨rfl, hb1⟩,
    (mem_oeS1 u v (u, b₁)).mpr ⟨rfl, hb2, fun h => hb h.symm⟩, ?_⟩
  have hur : u ≠ r := Ne.symm hr
  show C = rectOf hn u r b₁ b₂
  rw [rectOf_eq hn hur hb]
  exact Rect.eq_of_rows_cols hru hcols

end Row

/-! ## The column templates (`𝓑_v`) -/

section Col

variable {n : ℕ}

/-- **`T5` first slots**: the slots of column `v` outside row `u` (the `F`-slots). -/
def oeB5 (u v : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 ≠ u ∧ i.2 = v

/-- **`T5` second slots**: the slots of column `v` outside row `u` and outside the first
slot's row (the `G`-slots of the pair `(F, G)`). -/
def oeS5 (u v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.1 ≠ u ∧ j.2 = v ∧ j.1 ≠ i.1

/-- **`T5`/`T6` rectangle**: rows `{i.1, j.1}`, columns `{v, w}`. -/
noncomputable def oeC5 (hn : 2 ≤ n) (v w : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn i.1 j.1 v w

/-- **`T6` first slots**: the slots of column `w` (the `H`-slots). -/
def oeB6 (w : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.2 = w

/-- **`T6` second slots**: the slots of column `w` outside the first slot's row (the
`I`-slots of the pair `(H, I)`). -/
def oeS6 (w : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.2 = w ∧ j.1 ≠ i.1

/-- **`T7`/`T8` first slots**: the slots of column `v` outside rows `u` and `x`. -/
def oeB7 (u v x : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.1 ≠ u ∧ i.2 = v ∧ i.1 ≠ x

/-- **`T7` second slots**: the slots of the first slot's row outside column `v` — exactly
`famS3 u v i` (the `H`-slots of the pair `(F, H)`). -/
def oeS7 (u v : Fin n) (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  famS3 u v i

/-- **`T7` rectangle**: rows `{x, i.1}`, columns `{v, j.2}`. -/
noncomputable def oeC7 (hn : 2 ≤ n) (v x : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn x i.1 v j.2

/-- **`T8` second slots**: the slots of row `x` outside column `v` (the `I`-slots of the
diagonal pair `(F, I)`). -/
def oeS8 (v x : Fin n) (_i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun j => j.2 ≠ v ∧ j.1 = x

/-- **`T8` rectangle**: rows `{i.1, x}`, columns `{i.2, j.2}`. -/
noncomputable def oeC8 (hn : 2 ≤ n) (_v x : Fin n) (i j : Fin n × Fin n) :
    Rect (Fin n) (Fin n) :=
  rectOf hn i.1 x i.2 j.2

@[simp] theorem mem_oeB5 (u v : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB5 u v ↔ i.1 ≠ u ∧ i.2 = v := by simp [oeB5]

@[simp] theorem mem_oeS5 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS5 u v i ↔ j.1 ≠ u ∧ j.2 = v ∧ j.1 ≠ i.1 := by simp [oeS5]

@[simp] theorem mem_oeB6 (w : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB6 w ↔ i.2 = w := by simp [oeB6]

@[simp] theorem mem_oeS6 (w : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS6 w i ↔ j.2 = w ∧ j.1 ≠ i.1 := by simp [oeS6]

@[simp] theorem mem_oeB7 (u v x : Fin n) {i : Fin n × Fin n} :
    i ∈ oeB7 u v x ↔ i.1 ≠ u ∧ i.2 = v ∧ i.1 ≠ x := by simp [oeB7]

@[simp] theorem mem_oeS7 (u v : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS7 u v i ↔ j.1 = i.1 ∧ j.2 ≠ v := by simp [oeS7]

@[simp] theorem mem_oeS8 (v x : Fin n) (i : Fin n × Fin n) {j : Fin n × Fin n} :
    j ∈ oeS8 v x i ↔ j.2 ≠ v ∧ j.1 = x := by simp [oeS8]

theorem oeC5_rows (hn : 2 ≤ n) {v w : Fin n} (hv : v ≠ w) {i j : Fin n × Fin n}
    (hij : i.1 ≠ j.1) : (oeC5 hn v w i j).rows = {i.1, j.1} :=
  rectOf_rows hn hij hv

theorem oeC5_cols (hn : 2 ≤ n) {v w : Fin n} (hv : v ≠ w) {i j : Fin n × Fin n}
    (hij : i.1 ≠ j.1) : (oeC5 hn v w i j).cols = {v, w} :=
  rectOf_cols hn hij hv

theorem oeC7_rows (hn : 2 ≤ n) {v x : Fin n} {i j : Fin n × Fin n} (hx : x ≠ i.1)
    (hj : v ≠ j.2) : (oeC7 hn v x i j).rows = {x, i.1} :=
  rectOf_rows hn hx hj

theorem oeC7_cols (hn : 2 ≤ n) {v x : Fin n} {i j : Fin n × Fin n} (hx : x ≠ i.1)
    (hj : v ≠ j.2) : (oeC7 hn v x i j).cols = {v, j.2} :=
  rectOf_cols hn hx hj

theorem oeC8_rows (hn : 2 ≤ n) {v x : Fin n} {i j : Fin n × Fin n} (hi : i.1 ≠ x)
    (hij : i.2 ≠ j.2) : (oeC8 hn v x i j).rows = {i.1, x} :=
  rectOf_rows hn hi hij

theorem oeC8_cols (hn : 2 ≤ n) {v x : Fin n} {i j : Fin n × Fin n} (hi : i.1 ≠ x)
    (hij : i.2 ≠ j.2) : (oeC8 hn v x i j).cols = {i.2, j.2} :=
  rectOf_cols hn hi hij

/-! ### Admissibility, distinctness and `e`-avoidance of the column templates -/

theorem oeB5_sub_star (u v : Fin n) : oeB5 u v ⊆ star (Sum.inr v : Vert n) :=
  fun _ hi => mem_star_inr.mpr ((mem_oeB5 u v).mp hi).2

theorem oeS5_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    oeS5 u v i ⊆ star (Sum.inr v : Vert n) :=
  fun _ hj => mem_star_inr.mpr ((mem_oeS5 u v i).mp hj).2.1

theorem oeB6_sub_star (w : Fin n) : oeB6 w ⊆ star (Sum.inr w : Vert n) :=
  fun _ hi => mem_star_inr.mpr ((mem_oeB6 w).mp hi)

theorem oeS6_sub_star (w : Fin n) (i : Fin n × Fin n) :
    oeS6 w i ⊆ star (Sum.inr w : Vert n) :=
  fun _ hj => mem_star_inr.mpr ((mem_oeS6 w i).mp hj).1

theorem oeB7_sub_star (u v x : Fin n) : oeB7 u v x ⊆ star (Sum.inr v : Vert n) :=
  fun _ hi => mem_star_inr.mpr ((mem_oeB7 u v x).mp hi).2.1

theorem oeS7_sub_star (u v : Fin n) (i : Fin n × Fin n) :
    oeS7 u v i ⊆ star (Sum.inl i.1 : Vert n) :=
  famS3_sub_star u v i

theorem oeS8_sub_star (v x : Fin n) (i : Fin n × Fin n) :
    oeS8 v x i ⊆ star (Sum.inl x : Vert n) :=
  fun _ hj => mem_star_inl.mpr ((mem_oeS8 v x i).mp hj).2

/-- **`T5` admissibility**: first vertex `inr v`, second vertex `inr v`. -/
theorem oeT5_adm (hn : 2 ≤ n) (u v w : Fin n) (hw : v ≠ w) : ∀ i ∈ oeB5 u v,
    oeS5 u v i ⊆ star (Sum.inr v : Vert n) ∧ ∀ j ∈ oeS5 u v i,
      (Sum.inr v : Vert n) ∈ rectVerts (oeC5 hn v w i j) := by
  intro i hi
  refine ⟨oeS5_sub_star u v i, fun j hj => ?_⟩
  have hij : i.1 ≠ j.1 := fun h => ((mem_oeS5 u v i).mp hj).2.2 h.symm
  exact inr_mem_rectVerts_of_cols' (by
    rw [oeC5_cols hn hw hij]; exact Finset.mem_insert_self _ _)

/-- **`T6` admissibility**: first vertex `inr w`, second vertex `inr w`. -/
theorem oeT6_adm (hn : 2 ≤ n) (_u v w : Fin n) (hw : v ≠ w) : ∀ i ∈ oeB6 w,
    oeS6 w i ⊆ star (Sum.inr w : Vert n) ∧ ∀ j ∈ oeS6 w i,
      (Sum.inr w : Vert n) ∈ rectVerts (oeC5 hn v w i j) := by
  intro i hi
  refine ⟨oeS6_sub_star w i, fun j hj => ?_⟩
  have hij : i.1 ≠ j.1 := fun h => ((mem_oeS6 w i).mp hj).2 h.symm
  exact inr_mem_rectVerts_of_cols' (by
    rw [oeC5_cols hn hw hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- **`T7` admissibility**: first vertex `inr v`, second vertex `inl i.1`. -/
theorem oeT7_adm (hn : 2 ≤ n) (u v x : Fin n) : ∀ i ∈ oeB7 u v x,
    oeS7 u v i ⊆ star (Sum.inl i.1 : Vert n) ∧ ∀ j ∈ oeS7 u v i,
      (Sum.inr v : Vert n) ∈ rectVerts (oeC7 hn v x i j)
        ∧ (Sum.inl i.1 : Vert n) ∈ rectVerts (oeC7 hn v x i j) := by
  intro i hi
  refine ⟨oeS7_sub_star u v i, fun j hj => ?_⟩
  obtain ⟨-, hj2⟩ := (mem_oeS7 u v i).mp hj
  have hxi : x ≠ i.1 := Ne.symm ((mem_oeB7 u v x).mp hi).2.2
  have hvj : v ≠ j.2 := fun h => hj2 h.symm
  exact ⟨inr_mem_rectVerts_of_cols' (by
      rw [oeC7_cols hn hxi hvj]; exact Finset.mem_insert_self _ _),
    inl_mem_rectVerts_of_rows' (by
      rw [oeC7_rows hn hxi hvj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- **`T8` admissibility**: first vertex `inr v`, second vertex `inl x`. -/
theorem oeT8_adm (hn : 2 ≤ n) (u v x : Fin n) : ∀ i ∈ oeB7 u v x,
    oeS8 v x i ⊆ star (Sum.inl x : Vert n) ∧ ∀ j ∈ oeS8 v x i,
      (Sum.inr v : Vert n) ∈ rectVerts (oeC8 hn v x i j)
        ∧ (Sum.inl x : Vert n) ∈ rectVerts (oeC8 hn v x i j) := by
  intro i hi
  refine ⟨oeS8_sub_star v x i, fun j hj => ?_⟩
  obtain ⟨hj2, -⟩ := (mem_oeS8 v x i).mp hj
  have hix : i.1 ≠ x := ((mem_oeB7 u v x).mp hi).2.2
  have hiv : i.2 = v := ((mem_oeB7 u v x).mp hi).2.1
  have hvj : i.2 ≠ j.2 := fun h => hj2 (h.symm.trans hiv)
  refine ⟨inr_mem_rectVerts_of_cols' ?_, inl_mem_rectVerts_of_rows' (by
      rw [oeC8_rows hn hix hvj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  rw [oeC8_cols hn hix hvj, ← hiv]
  exact Finset.mem_insert_self _ _

/-- The two slots of a `T5` pair are distinct. -/
theorem oeT5_ne (u v : Fin n) : ∀ i ∈ oeB5 u v, ∀ j ∈ oeS5 u v i, i ≠ j := by
  intro i _ j hj
  exact fun h => ((mem_oeS5 u v i).mp hj).2.2 (congrArg Prod.fst h).symm

/-- The two slots of a `T6` pair are distinct. -/
theorem oeT6_ne (w : Fin n) : ∀ i ∈ oeB6 w, ∀ j ∈ oeS6 w i, i ≠ j := by
  intro i _ j hj
  exact fun h => ((mem_oeS6 w i).mp hj).2 (congrArg Prod.fst h).symm

/-- The two slots of a `T7` pair are distinct. -/
theorem oeT7_ne (u v x : Fin n) : ∀ i ∈ oeB7 u v x, ∀ j ∈ oeS7 u v i, i ≠ j := by
  intro i hi j hj
  refine fun h => ?_
  have hs : j.2 = i.2 := (congrArg Prod.snd h).symm
  rw [((mem_oeB7 u v x).mp hi).2.1] at hs
  exact ((mem_oeS7 u v i).mp hj).2 hs

/-- The two slots of a `T8` pair are distinct. -/
theorem oeT8_ne (u v x : Fin n) : ∀ i ∈ oeB7 u v x, ∀ j ∈ oeS8 v x i, i ≠ j := by
  intro i hi j hj
  refine fun h => ?_
  have hf : i.1 = j.1 := congrArg Prod.fst h
  rw [((mem_oeS8 v x i).mp hj).2] at hf
  exact ((mem_oeB7 u v x).mp hi).2.2 hf

/-- Every recorded slot of `T5` differs from `e = (u, v)`. -/
theorem oeT5_ne_e (u v : Fin n) : ∀ i ∈ oeB5 u v, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_oeB5 u v).mp hi).1 (congrArg Prod.fst h)

theorem oeS5_ne_e (u v : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS5 u v i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_oeS5 u v i).mp hj).1 (congrArg Prod.fst h)

/-- Every recorded slot of `T6` differs from `e = (u, v)` (the parameter column differs from
`v`). -/
theorem oeT6_ne_e (u v w : Fin n) (hw : w ≠ v) : ∀ i ∈ oeB6 w, i ≠ (u, v) := by
  intro i hi
  exact fun h => hw (((mem_oeB6 w).mp hi).symm.trans (congrArg Prod.snd h))

theorem oeT6_ne_e' (u v w : Fin n) (hw : w ≠ v) (i : Fin n × Fin n) :
    ∀ j ∈ oeS6 w i, j ≠ (u, v) := by
  intro j hj
  exact fun h => hw (((mem_oeS6 w i).mp hj).1.symm.trans (congrArg Prod.snd h))

/-- Every recorded slot of `T7`/`T8` differs from `e = (u, v)`. -/
theorem oeB7_ne_e (u v x : Fin n) : ∀ i ∈ oeB7 u v x, i ≠ (u, v) := by
  intro i hi
  exact fun h => ((mem_oeB7 u v x).mp hi).1 (congrArg Prod.fst h)

theorem oeS7_ne_e (u v : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS7 u v i, j ≠ (u, v) :=
  famS3_ne_e u v i

theorem oeS8_ne_e (u v x : Fin n) (i : Fin n × Fin n) :
    ∀ j ∈ oeS8 v x i, j ≠ (u, v) := by
  intro j hj
  exact fun h => ((mem_oeS8 v x i).mp hj).1 (congrArg Prod.snd h)

/-! ### The anchor rectangles of the column class -/

/-- **The four slots of a `T5` rectangle.** For `i ∈ oeB5 u v`, `j ∈ oeS5 u v i` and `w ≠ v`
the rectangle `oeC5 hn v w i j` has rows `{i.1, j.1}` and columns `{v, w}`, so its edges are
exactly `i`, `j`, `(i.1, w)` and `(j.1, w)`. -/
theorem edges_oeC5 (hn : 2 ≤ n) {u v w : Fin n} (hw : w ≠ v) {i j : Fin n × Fin n}
    (hi : i ∈ oeB5 u v) (hj : j ∈ oeS5 u v i) :
    (oeC5 hn v w i j).edges = {i, j, (i.1, w), (j.1, w)} := by
  have hi2 : i.2 = v := ((mem_oeB5 u v).mp hi).2
  have hj2 : j.2 = v := ((mem_oeS5 u v i).mp hj).2.1
  have hij : i.1 ≠ j.1 := fun h => ((mem_oeS5 u v i).mp hj).2.2 h.symm
  have hv : v ≠ w := Ne.symm hw
  ext x
  simp only [Rect.mem_edges, oeC5_rows hn hv hij, oeC5_cols hn hv hij,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (Prod.ext h1 (h2.trans hi2.symm))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inl (Prod.ext h1 (h2.trans hj2.symm)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
  · rintro (h | h | h | h)
    · exact ⟨Or.inl (by rw [h]), Or.inl (by rw [h]; exact hi2)⟩
    · exact ⟨Or.inr (by rw [h]), Or.inl (by rw [h]; exact hj2)⟩
    · exact ⟨Or.inl (by simp [h]), Or.inr (by simp [h])⟩
    · exact ⟨Or.inr (by simp [h]), Or.inr (by simp [h])⟩

/-- **The slots of a `T5` rectangle are pairwise distinct and avoid `e`.** -/
theorem oeC5_slots_ne {u v w : Fin n} (hw : w ≠ v) {i j : Fin n × Fin n}
    (hi : i ∈ oeB5 u v) (hj : j ∈ oeS5 u v i) :
    i ≠ j ∧ i ≠ (i.1, w) ∧ i ≠ (j.1, w) ∧ j ≠ (i.1, w) ∧ j ≠ (j.1, w)
      ∧ (i.1, w) ≠ (j.1, w)
      ∧ i ≠ (u, v) ∧ j ≠ (u, v) ∧ (i.1, w) ≠ (u, v) ∧ (j.1, w) ≠ (u, v) := by
  obtain ⟨hi1, hi2⟩ := (mem_oeB5 u v).mp hi
  obtain ⟨hj1, hj2, hj3⟩ := (mem_oeS5 u v i).mp hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hf : j.1 = i.1 := by rw [← h]
    exact hj3 hf
  · intro h
    have hs : i.2 = w := by rw [h]
    exact hw (hs.symm.trans hi2)
  · intro h
    have hf : i.1 = j.1 := by rw [h]
    exact hj3 hf.symm
  · intro h
    have hf : j.1 = i.1 := by rw [h]
    exact hj3 hf
  · intro h
    have hs : j.2 = w := by rw [h]
    exact hw (hs.symm.trans hj2)
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hj3 h.1.symm
  · intro h
    exact hi1 (congrArg Prod.fst h)
  · intro h
    exact hj1 (congrArg Prod.fst h)
  · intro h
    exact hw (congrArg Prod.snd h)
  · intro h
    exact hw (congrArg Prod.snd h)

/-- **The queried slot is not an edge of any `𝓑_v` rectangle.** -/
theorem notMem_edges_oeC5 (hn : 2 ≤ n) {u v w : Fin n} (hw : w ≠ v) {i j : Fin n × Fin n}
    (hi : i ∈ oeB5 u v) (hj : j ∈ oeS5 u v i) :
    (u, v) ∉ (oeC5 hn v w i j).edges := by
  rw [edges_oeC5 hn hw hi hj]
  intro h
  have hne := oeC5_slots_ne hw hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact hne.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.2.1 h.symm
  · exact hne.2.2.2.2.2.2.2.2.2 h.symm

/-- **Coverage of `𝓑_v` by the `T5` rectangles**: every rectangle containing the column `v`
and avoiding the row `u` is `oeC5 hn v w i j` for some `w ≠ v`, `i ∈ oeB5 u v` and
`j ∈ oeS5 u v i`. -/
theorem exists_oeC5_of_mem_oneEndCol (hn : 2 ≤ n) {u v : Fin n}
    {C : Rect (Fin n) (Fin n)} (hmem : C ∈ oneEndCol u v) :
    ∃ w i j, w ≠ v ∧ i ∈ oeB5 u v ∧ j ∈ oeS5 u v i ∧ C = oeC5 hn v w i j := by
  simp only [oneEndCol, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨hv, hu⟩ := hmem
  obtain ⟨w, hw, hcw⟩ := exists_other_of_card_two C.2.2 hv
  obtain ⟨a₁, a₂, b₁, b₂, ha, -, hrows, -⟩ := C.exists_eq
  have ha1 : a₁ ≠ u := by
    intro h
    exact hu (by rw [hrows]; simp [h])
  have ha2 : a₂ ≠ u := by
    intro h
    exact hu (by rw [hrows]; simp [h])
  refine ⟨w, (a₁, v), (a₂, v), hw, (mem_oeB5 u v).mpr ⟨ha1, rfl⟩,
    (mem_oeS5 u v (a₁, v)).mpr ⟨ha2, rfl, fun h => ha h.symm⟩, ?_⟩
  have hvw : v ≠ w := Ne.symm hw
  show C = rectOf hn a₁ a₂ v w
  rw [rectOf_eq hn ha hvw]
  exact Rect.eq_of_rows_cols hrows hcw

end Col

end QuantumQueryProblems.FourCycle.Improved
