import QuantumQueryProblems.GraphCollision.Lower.Cancellation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cases of Lemma 6.9: the query error, planted pair by planted pair

[CGKLPZ26, Section 6.2, proof of Lemma 6.9]. The query error
`E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` (`queryErr`) stacks one block per planted pair `e = (a, ℓ)`
(`errBlock`, `queryErr_eq_stackRows`). Each block falls into one of six exhaustive cases, by the
position of the queried vertex `v` relative to `e`. The cases state which terms vanish (the zero
contributions, by Lemma 6.3 and the local query formulas of Lemma 6.5) and what remains:

| query `v` | block of `E_v` | lemma |
|---|---|---|
| the point `a` | `C (I − Π⁻_a)` (the `B` part vanishes) | `errBlock_planted_point` |
| a point `u ∈ ℓ \ {a}` | `−B_pt Π⁻_u − g Π⁻_u`, with (6.9) | `errBlock_point_on_line` |
| a point `u ∉ ℓ` | `Π⁺_u C − C Π⁻_u` (the `B` part vanishes) | `errBlock_point_off_line` |
| the line `ℓ` | `B_pt + (g z) Z_ℓᵀ`, by (6.8) | `errBlock_planted_line` |
| a line `h ∈ N(a) \ {ℓ}` | `−C Π⁻_h` (the `B` part vanishes) | `errBlock_line_through` |
| a line `h ∉ N(a)` | `0` | `errBlock_line_off` |

For a point `u ∉ ℓ`, the row `(S, T)` also vanishes unless adding `u` covers a new line through
`a`: a line through `u` and `a` outside `N(S \ {u})` (`errBlock_point_off_line_row_eq_zero`).

Collecting the blocks of each kind over all planted pairs splits `E_v` into named contributions,
each the subject of one case of the counting (`QueryCount`):
- a point query `u`: `E_u = errPtPlanted + errPtRemoval + errPtEmpty + errPtNonempty + errPtOff`
  (`queryErr_point_eq`);
- a line query `h`: `E_h = errLnPlanted + errLnNonempty + errLnEmpty + errLnThrough`
  (`queryErr_line_eq`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The blocks of the query error -/

/-- **The query error, block `e`** [CGKLPZ26, Section 6.2]:
`Π⁺_v B^e + Π⁺_v C^e − (B^e + C^e) Π⁻_v`. -/
def errBlock (r p : ℝ) (e : IncEdge F) (v : IncVertex F) : Matrix (PosIdx e) (NegIdx F) ℝ :=
  posProjBlock r p e v * (plantB r p e + corrC e) - (plantB r p e + corrC e) * negProj F r p v

/-- Stacking commutes with sums of blocks. -/
private theorem qc_stackRows_add (M N : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ) :
    stackRows M + stackRows N = stackRows fun e => M e + N e := by
  ext x i
  rfl

/-- Stacking commutes with differences of blocks. -/
private theorem qc_stackRows_sub (M N : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ) :
    stackRows M - stackRows N = stackRows fun e => M e - N e := by
  ext x i
  rfl

/-- Stacking commutes with multiplication on the right. -/
private theorem qc_stackRows_mul (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ)
    (N : Matrix (NegIdx F) (NegIdx F) ℝ) :
    stackRows M * N = stackRows fun e => M e * N := by
  ext x i
  rfl

/-- A block-diagonal matrix acts on a stack block by block. -/
private theorem qc_blockDiagonal'_mul_stackRows
    (P : ∀ e : IncEdge F, Matrix (PosIdx e) (PosIdx e) ℝ)
    (M : ∀ e : IncEdge F, Matrix (PosIdx e) (NegIdx F) ℝ) :
    blockDiagonal' P * stackRows M = stackRows fun e => P e * M e := by
  ext ⟨e, j⟩ i
  simp only [Matrix.mul_apply, stackRows, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single e]
  · simp only [blockDiagonal'_apply_eq]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [blockDiagonal'_apply_ne P j j' (Ne.symm he'), zero_mul]
  · intro he
    exact absurd (Finset.mem_univ e) he

/-- `E_v` stacks the blocks `errBlock e v`. -/
theorem queryErr_eq_stackRows (r p : ℝ) (v : IncVertex F) :
    queryErr F r p v = stackRows fun e => errBlock r p e v := by
  rw [queryErr, posProj, qc_stackRows_add, qc_blockDiagonal'_mul_stackRows, qc_stackRows_mul,
    qc_stackRows_sub]
  rfl

/-- `u` is a point of the planted line `ℓ` other than the planted point `a`. -/
def OnLine (e : IncEdge F) (u : F × F) : Prop := u ∈ pointsOn e.1.2 ∧ u ≠ e.1.1

instance (e : IncEdge F) (u : F × F) : Decidable (OnLine e u) := by
  unfold OnLine; infer_instance

/-! ## The six cases, with the zero contributions -/

/-- `B_pt Π⁻_ℓ = 0`: every column `(S ∪ {a}, T)` read by `B_pt` has `ℓ ∈ N(S ∪ {a})`, where the
column of `Π⁻_ℓ` vanishes. -/
private theorem qc_plantPt_mul_negProj_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) :
    plantPt p e * negProj F r p (Sum.inr e.1.2) = 0 := by
  ext j i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [negProj_line_apply hr0 hr1 hp0 hp1]
  simp only [plantPt, Matrix.of_apply]
  by_cases hk : k.1.1 = insert e.1.1 j.1.1 ∧ k.1.2 = j.1.2
  · have hl : e.1.2 ∈ lineNbhd k.1.1 :=
      mem_lineNbhd.2 ⟨e.1.1, hk.1 ▸ Finset.mem_insert_self _ _, e.2⟩
    have hc : ¬ (e.1.2 ∉ lineNbhd i.1.1 ∧ k.1.1 = i.1.1 ∧
        k.1.2.erase e.1.2 = i.1.2.erase e.1.2) := fun hc => hc.1 (hc.2.1 ▸ hl)
    rw [ite_eq_right hc, mul_zero]
  · rw [ite_eq_right hk, mul_zero, zero_mul]

/-- `insert a` is injective on the sets avoiding `a`. -/
private theorem qc_insert_inj {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (hs : a ∉ s)
    (ht : a ∉ t) : insert a s = insert a t ↔ s = t :=
  ⟨fun h => by rw [← Finset.erase_insert hs, h, Finset.erase_insert ht], fun h => h ▸ rfl⟩

/-- The planted line is not among the lines of a positive index. -/
private theorem qc_line_notMem (e : IncEdge F) (j : PosIdx e) : e.1.2 ∉ j.1.2 := fun hm =>
  Finset.disjoint_left.1 j.2.2 hm (Finset.mem_union_left _ (mem_linesThrough.2 e.2))

/-- The planted line is not covered by the point set of a positive index. -/
private theorem qc_line_notMem_lineNbhd (e : IncEdge F) (j : PosIdx e) :
    e.1.2 ∉ lineNbhd j.1.1 := fun hm => by
  obtain ⟨u, hu, hinc⟩ := mem_lineNbhd.1 hm
  exact Finset.disjoint_left.1 j.2.1 hu (mem_pointsOn.2 hinc)

/-- The column of `C` read by the positive row `(S, T)`: the negative index `(S, T ∪ {ℓ})`. -/
private def qc_corrIdx (e : IncEdge F) (j : PosIdx e) : NegIdx F :=
  ⟨(j.1.1, insert e.1.2 j.1.2), Finset.disjoint_insert_left.2
    ⟨qc_line_notMem_lineNbhd e j, (Finset.disjoint_union_right.1 j.2.2).2⟩⟩

/-- The point set of `qc_corrIdx`. -/
private theorem qc_corrIdx_fst (e : IncEdge F) (j : PosIdx e) : (qc_corrIdx e j).1.1 = j.1.1 :=
  rfl

/-- The line set of `qc_corrIdx`. -/
private theorem qc_corrIdx_snd (e : IncEdge F) (j : PosIdx e) :
    (qc_corrIdx e j).1.2 = insert e.1.2 j.1.2 :=
  rfl

/-- Distinct positive rows read distinct columns of `C`. -/
private theorem qc_corrIdx_injective (e : IncEdge F) : Function.Injective (qc_corrIdx e) := by
  intro j j' hjj
  have h1 : j.1.1 = j'.1.1 := congrArg (fun i : NegIdx F => i.1.1) hjj
  have h2 : insert e.1.2 j.1.2 = insert e.1.2 j'.1.2 :=
    congrArg (fun i : NegIdx F => i.1.2) hjj
  exact Subtype.ext (Prod.ext h1
    ((qc_insert_inj (qc_line_notMem e j) (qc_line_notMem e j')).1 h2))

/-- The entries of `C` through `qc_corrIdx`. -/
private theorem qc_corrC_apply (e : IncEdge F) (j : PosIdx e) (i : NegIdx F) :
    corrC e j i = if i = qc_corrIdx e j then 1 else 0 := by
  have hiff : (i.1.1 = j.1.1 ∧ i.1.2 = insert e.1.2 j.1.2) ↔ i = qc_corrIdx e j := by
    rw [Subtype.ext_iff, Prod.ext_iff]
    rfl
  simp only [corrC, Matrix.of_apply, hiff]

/-- `C N` reads the row `qc_corrIdx e j` of `N`. -/
private theorem qc_corrC_mul_apply {n : Type*} [Fintype n] (e : IncEdge F)
    (N : Matrix (NegIdx F) n ℝ) (j : PosIdx e) (i : n) :
    (corrC e * N) j i = N (qc_corrIdx e j) i := by
  simp only [Matrix.mul_apply, qc_corrC_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Adding a line `l ≠ h` does not change the coefficient of the line query `h`. -/
private theorem qc_lineCoef_insert (r : ℝ) (T : Finset (F × F)) {h l : F × F} (hne : h ≠ l) :
    lineCoef r (insert l T) h = lineCoef r T h := by
  simp only [lineCoef, Finset.mem_insert, hne, false_or]

/-- For a line `h ∉ N(a)`, the positive projection `Π⁺_h` is the negative one `Π⁻_h` read
through `(S, T) ↦ (S, T ∪ {ℓ})`. -/
private theorem qc_posProjBlock_line_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∉ linesThrough e.1.1) (j j' : PosIdx e) :
    posProjBlock r p e (Sum.inr h) j j' =
      negProj F r p (Sum.inr h) (qc_corrIdx e j) (qc_corrIdx e j') := by
  have hlh : e.1.2 ≠ h := fun h' => hh (h' ▸ mem_linesThrough.2 e.2)
  have e1 : (insert e.1.2 j.1.2).erase h = (insert e.1.2 j'.1.2).erase h ↔
      j.1.2.erase h = j'.1.2.erase h := by
    rw [Finset.erase_insert_of_ne hlh, Finset.erase_insert_of_ne hlh]
    exact qc_insert_inj (fun hm => qc_line_notMem e j (Finset.mem_of_mem_erase hm))
      (fun hm => qc_line_notMem e j' (Finset.mem_of_mem_erase hm))
  rw [posProjBlock_line_apply hr0 hr1 hp0 hp1 e hh, negProj_line_apply hr0 hr1 hp0 hp1]
  simp only [qc_corrIdx_fst, qc_corrIdx_snd, e1, (qc_corrIdx_injective e).eq_iff,
    qc_lineCoef_insert r _ (Ne.symm hlh)]

/-- **Removing `ℓ` commutes with a line query `h ∉ N(a)`**: `Π⁺_h C = C Π⁻_h`. -/
private theorem qc_posProjBlock_line_mul_corrC {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (e : IncEdge F) {h : F × F} (hh : h ∉ linesThrough e.1.1) :
    posProjBlock r p e (Sum.inr h) * corrC e = corrC e * negProj F r p (Sum.inr h) := by
  ext j i
  rw [qc_corrC_mul_apply, Matrix.mul_apply]
  by_cases hi : ∃ j₀, i = qc_corrIdx e j₀
  · obtain ⟨j₀, rfl⟩ := hi
    rw [Finset.sum_eq_single j₀]
    · rw [qc_corrC_apply, ite_eq_left rfl, mul_one,
        qc_posProjBlock_line_eq hr0 hr1 hp0 hp1 e hh]
    · intro j' _ hj'
      rw [qc_corrC_apply, ite_eq_right fun hc => hj' (qc_corrIdx_injective e hc).symm, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  · rw [Finset.sum_eq_zero fun j' _ => by
      rw [qc_corrC_apply, ite_eq_right fun hc => hi ⟨j', hc⟩, mul_zero]]
    rw [negProj_line_apply hr0 hr1 hp0 hp1, qc_corrIdx_fst, qc_corrIdx_snd]
    symm
    refine ite_eq_right fun hc => hi ?_
    obtain ⟨hhS, hS, hT⟩ := hc
    have hlh : e.1.2 ≠ h := fun h' => hh (h' ▸ mem_linesThrough.2 e.2)
    have hli : e.1.2 ∈ i.1.2 := by
      have : e.1.2 ∈ (insert e.1.2 j.1.2).erase h :=
        Finset.mem_erase.2 ⟨hlh, Finset.mem_insert_self _ _⟩
      exact Finset.mem_of_mem_erase (hT ▸ this)
    have hdisj : Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) := by
      refine Finset.disjoint_left.2 fun x hx hxN => ?_
      obtain ⟨hxl, hxi⟩ := Finset.mem_erase.1 hx
      by_cases hxh : x = h
      · subst hxh
        rcases Finset.mem_union.1 hxN with hxa | hxS
        · exact hh hxa
        · exact hhS hxS
      · have hxj : x ∈ j.1.2 := by
          have : x ∈ (insert e.1.2 j.1.2).erase h := hT ▸ Finset.mem_erase.2 ⟨hxh, hxi⟩
          exact (Finset.mem_insert.1 (Finset.mem_of_mem_erase this)).resolve_left hxl
        exact Finset.disjoint_left.1 j.2.2 hxj (hS ▸ hxN)
    refine ⟨⟨(i.1.1, i.1.2.erase e.1.2), hS ▸ j.2.1, hdisj⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl (Finset.insert_erase hli).symm)

/-- **Query to the planted point** [CGKLPZ26, Lemma 6.9]: planting preserves `x_a` and
`Π⁺_a = I`, so the `B` part vanishes and the block is `C (I − Π⁻_a)`. -/
theorem errBlock_planted_point {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) :
    errBlock r p e (Sum.inl e.1.1) = corrC e * (1 - negProj F r p (Sum.inl e.1.1)) := by
  have hB := posProjBlock_mul_plantB hr0 hr1 hp0 hp1 hbal e (v := Sum.inl e.1.1)
    ⟨Sum.inl_ne_inr, fun u _ hua h => hua (Sum.inl_injective h).symm⟩
  rw [posProjBlock_planted_point hr0 hr1 hp0 hp1, Matrix.one_mul] at hB
  rw [errBlock, posProjBlock_planted_point hr0 hr1 hp0 hp1, Matrix.one_mul, Matrix.add_mul, ← hB,
    Matrix.mul_sub, Matrix.mul_one]
  abel

/-- **Query to another point on the planted line** [CGKLPZ26, Lemma 6.9]: `Π⁺_u = 0`, so the
block is `−(B + C) Π⁻_u = −B_pt Π⁻_u − g Π⁻_u`, and (6.9) splits `g Π⁻_u` into the nonempty and
empty parts of `g z`. -/
theorem errBlock_point_on_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (e : IncEdge F) {u : F × F} (hu : OnLine e u) :
    errBlock r p e (Sum.inl u) =
      -(plantPt p e * negProj F r p (Sum.inl u)) -
        √p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ) -
        √p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ) := by
  have hg := plantSub_add_corrC_mul_negProj_point hr0 hr1 hp0 hp1 e hu.1 hu.2
  have hsplit : (plantSub r p e + plantPt p e + corrC e) * negProj F r p (Sum.inl u) =
      plantPt p e * negProj F r p (Sum.inl u) +
        (plantSub r p e + corrC e) * negProj F r p (Sum.inl u) := by
    simp only [Matrix.add_mul]
    abel
  rw [errBlock, posProjBlock_point_on_line hr0 hr1 hp0 hp1 e hu.1 hu.2, Matrix.zero_mul,
    plantB_eq_add, hsplit, hg, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

/-- **Query to a point off the planted line** [CGKLPZ26, Lemma 6.9]: planting preserves `x_u`, so
the `B` part vanishes and only the correction remains. -/
theorem errBlock_point_off_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    errBlock r p e (Sum.inl u) =
      posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u) := by
  have hB := posProjBlock_mul_plantB hr0 hr1 hp0 hp1 hbal e (v := Sum.inl u)
    ⟨Sum.inl_ne_inr, fun u' hu' _ h => hu (by rw [Sum.inl_injective h]; exact hu')⟩
  rw [errBlock, Matrix.mul_add, Matrix.add_mul, hB]
  abel

/-- `ℓ` is a line through `a`. -/
private theorem qo_l_mem (e : IncEdge F) : e.1.2 ∈ linesThrough e.1.1 :=
  mem_linesThrough.2 e.2

/-- For `u ∉ ℓ`, the line `ℓ` does not pass through `u`. -/
private theorem qo_l_notMem {e : IncEdge F} {u : F × F} (hu : u ∉ pointsOn e.1.2) :
    e.1.2 ∉ linesThrough u :=
  fun h => hu (mem_pointsOn.2 (mem_linesThrough.1 h))

/-- A positive index contains no line through `a`, in particular not `ℓ`. -/
private theorem qo_l_notMem_pos {e : IncEdge F} (j : PosIdx e) : e.1.2 ∉ j.1.2 :=
  fun h => disjoint_left.1 j.2.2 h (mem_union_left _ (qo_l_mem e))

/-- A point set avoiding `ℓ` does not cover `ℓ`. -/
private theorem qo_l_notMem_lineNbhd {e : IncEdge F} {S : Finset (F × F)}
    (hS : Disjoint S (pointsOn e.1.2)) : e.1.2 ∉ lineNbhd S := by
  rw [mem_lineNbhd]
  rintro ⟨v, hv, hvl⟩
  exact disjoint_left.1 hS hv (mem_pointsOn.2 hvl)

/-- `N(·)` is monotone. -/
private theorem qo_lineNbhd_mono {S S' : Finset (F × F)} (h : S' ⊆ S) :
    lineNbhd S' ⊆ lineNbhd S :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- `N(u) ⊆ N(S)` for `u ∈ S`. -/
private theorem qo_linesThrough_subset {S : Finset (F × F)} {u : F × F} (h : u ∈ S) :
    linesThrough u ⊆ lineNbhd S :=
  subset_biUnion_of_mem _ h

/-- The free lines through `u` of the positive block, `F⁺ = N(u) \ (N(S) ∪ N(a))`, lie in those
of the negative block, `F⁻ = N(u) \ N(S)`. -/
private theorem qo_F_subset (e : IncEdge F) (u : F × F) (S : Finset (F × F)) :
    linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1) ⊆ linesThrough u \ (lineNbhd S ∪ ∅) :=
  sdiff_subset_sdiff subset_rfl (union_subset_union_right (empty_subset _))

/-- If every line through `u` and `a` is covered by `S`, then `F⁺ = F⁻`. -/
private theorem qo_F_eq {e : IncEdge F} {u : F × F} {S : Finset (F × F)}
    (hS : linesThrough u ∩ linesThrough e.1.1 ⊆ lineNbhd S) :
    linesThrough u \ (lineNbhd S ∪ linesThrough e.1.1) = linesThrough u \ (lineNbhd S ∪ ∅) := by
  refine subset_antisymm (qo_F_subset e u S) fun x hx => ?_
  simp only [mem_sdiff, mem_union, notMem_empty, or_false] at hx
  simp only [mem_sdiff, mem_union, not_or]
  exact ⟨hx.1, hx.2, fun hxa => hx.2 (hS (mem_inter.2 ⟨hx.1, hxa⟩))⟩

/-- `(X C)(b, i)` reads `X` at the positive index `(S_i, T_i \ {ℓ})`, if it exists. -/
private theorem qo_mul_corrC_apply {m : Type*} (e : IncEdge F) (X : Matrix m (PosIdx e) ℝ)
    (Φ : m → Finset (F × F) → Finset (F × F) → ℝ) (hX : ∀ b j, X b j = Φ b j.1.1 j.1.2)
    (b : m) (i : NegIdx F) :
    (X * corrC e) b i =
      if e.1.2 ∈ i.1.2 ∧ Disjoint i.1.1 (pointsOn e.1.2) ∧
          Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) then
        Φ b i.1.1 (i.1.2.erase e.1.2)
      else 0 := by
  rw [mul_apply]
  split_ifs with hc
  · rw [sum_eq_single ⟨(i.1.1, i.1.2.erase e.1.2), hc.2⟩]
    · simp only [corrC, of_apply, hX, insert_erase hc.1]
      simp
    · intro j _ hj
      simp only [corrC, of_apply]
      refine mul_eq_zero_of_right _
        (ite_eq_right fun h => hj (Subtype.ext (Prod.ext h.1.symm ?_)))
      change j.1.2 = i.1.2.erase e.1.2
      rw [h.2, erase_insert (qo_l_notMem_pos j)]
    · simp
  · refine sum_eq_zero fun j _ => ?_
    simp only [corrC, of_apply]
    refine mul_eq_zero_of_right _ (ite_eq_right fun h => hc ?_)
    rw [h.1, h.2, erase_insert (qo_l_notMem_pos j)]
    exact ⟨mem_insert_self _ _, j.2⟩

/-- A nested indicator vanishes if its two conditions are incompatible. -/
private theorem qo_ite_ite_eq_zero {P Q : Prop} [Decidable P] [Decidable Q] {x : ℝ}
    (h : P → Q → False) : (if P then (if Q then x else 0) else 0) = 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_right (h hP)]
  · rw [ite_eq_right hP]

/-- `m⁺` at `(S, T)` equals `m⁻` at `(S, T')` when `T, T'` share their lines through `u` and every
line through `u` and `a` is covered by `S \ {u}` (so `F⁺ = F⁻`). -/
private theorem qo_pointCoef_eq {r p : ℝ} {e : IncEdge F} {u : F × F} {S T T' : Finset (F × F)}
    (hS : linesThrough u ∩ linesThrough e.1.1 ⊆ lineNbhd (S.erase u))
    (hT : T ∩ linesThrough u = T' ∩ linesThrough u) :
    pointCoef r p (linesThrough e.1.1) u S T = pointCoef r p ∅ u S T' := by
  unfold pointCoef
  by_cases huS : u ∈ S
  · rw [ite_eq_left huS, ite_eq_left huS]
  · rw [erase_eq_of_notMem huS] at hS
    rw [ite_eq_right huS, ite_eq_right huS, qo_F_eq hS, hT]

/-- **Query to a point off the planted line, no new covered line** [CGKLPZ26, Lemma 6.9]: if every
line through `u` and `a` already lies in `N(S \ {u})`, the local query formulas agree before and
after removing `ℓ`, and the row `(S, T)` of the block vanishes. -/
theorem errBlock_point_off_line_row_eq_zero {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {u : F × F} (hu : u ∉ pointsOn e.1.2) (j : PosIdx e)
    (hj : linesThrough u ∩ linesThrough e.1.1 ⊆ lineNbhd (j.1.1.erase u)) (i : NegIdx F) :
    errBlock r p e (Sum.inl u) j i = 0 := by
  have hlu := qo_l_notMem hu
  rw [errBlock_point_off_line hr0 hr1 hp0 hp1 hbal e hu, Matrix.sub_apply,
    qo_mul_corrC_apply e (posProjBlock r p e (Sum.inl u)) (fun j S T =>
      if j.1.1.erase u = S.erase u ∧ j.1.2 \ linesThrough u = T \ linesThrough u then
        pointCoef r p (linesThrough e.1.1) u j.1.1 j.1.2 *
          pointCoef r p (linesThrough e.1.1) u S T
      else 0) (posProjBlock_point_apply hr0 hr1 hp0 hp1 e hu),
    qc_corrC_mul_apply, negProj_point_apply hr0 hr1 hp0 hp1]
  simp only [qc_corrIdx, insert_sdiff_of_notMem _ hlu]
  by_cases h2 : j.1.1.erase u = i.1.1.erase u ∧
      insert e.1.2 (j.1.2 \ linesThrough u) = i.1.2 \ linesThrough u
  · have hlTi : e.1.2 ∈ i.1.2 := (mem_sdiff.1 (h2.2 ▸ mem_insert_self _ _)).1
    have hlT : e.1.2 ∉ j.1.2 \ linesThrough u := fun h => qo_l_notMem_pos j (mem_sdiff.1 h).1
    have hTe : j.1.2 \ linesThrough u = i.1.2.erase e.1.2 \ linesThrough u := by
      rw [erase_sdiff_comm, ← h2.2, erase_insert hlT]
    have hS' : linesThrough u ∩ linesThrough e.1.1 ⊆ lineNbhd (i.1.1.erase u) := by
      rw [← h2.1]
      exact hj
    have hout : e.1.2 ∈ i.1.2 ∧ Disjoint i.1.1 (pointsOn e.1.2) ∧
        Disjoint (i.1.2.erase e.1.2) (linesThrough e.1.1 ∪ lineNbhd i.1.1) := by
      refine ⟨hlTi, disjoint_left.2 fun x hx hxl => ?_, disjoint_left.2 fun x hx hxN => ?_⟩
      · have hxu : x ≠ u := by
          rintro rfl
          exact hu hxl
        have hxj : x ∈ j.1.1.erase u := by
          rw [h2.1]
          exact mem_erase.2 ⟨hxu, hx⟩
        exact disjoint_left.1 j.2.1 (mem_erase.1 hxj).2 hxl
      · obtain ⟨hxl, hxT⟩ := mem_erase.1 hx
        rcases mem_union.1 hxN with hxa | hxS
        · by_cases hxu : x ∈ linesThrough u
          · exact disjoint_left.1 i.2 hxT
              (qo_lineNbhd_mono (erase_subset _ _) (hS' (mem_inter.2 ⟨hxu, hxa⟩)))
          · have hx' : x ∈ insert e.1.2 (j.1.2 \ linesThrough u) := by
              rw [h2.2]
              exact mem_sdiff.2 ⟨hxT, hxu⟩
            rcases mem_insert.1 hx' with h | h
            · exact hxl h
            · exact disjoint_left.1 j.2.2 (mem_sdiff.1 h).1 (mem_union_left _ hxa)
        · exact disjoint_left.1 i.2 hxT hxS
    have hKe : i.1.2.erase e.1.2 ∩ linesThrough u = i.1.2 ∩ linesThrough u := by
      rw [erase_inter, erase_eq_of_notMem fun h => hlu (mem_inter.1 h).2]
    rw [ite_eq_left hout, ite_eq_left ⟨h2.1, hTe⟩, ite_eq_left h2,
      qo_pointCoef_eq hj (insert_inter_of_notMem hlu).symm, qo_pointCoef_eq hS' hKe, sub_self]
  · have h0 : ∀ h1 : e.1.2 ∈ i.1.2, j.1.2 \ linesThrough u = i.1.2.erase e.1.2 \ linesThrough u →
        insert e.1.2 (j.1.2 \ linesThrough u) = i.1.2 \ linesThrough u := fun h1 h3 => by
      rw [h3, erase_sdiff_comm, insert_erase (mem_sdiff.2 ⟨h1, hlu⟩)]
    rw [ite_eq_right h2, qo_ite_ite_eq_zero fun h1 h3 => h2 ⟨h3.1, h0 h1.1 h3.2⟩, sub_zero]

/-- **Query to the planted line** [CGKLPZ26, Lemma 6.9]: `Π⁺_ℓ = I` and `B_pt Π⁻_ℓ = 0`, so the
block is `B_pt + g (I − Π⁻_ℓ) = B_pt + (g z) Z_ℓᵀ` by (6.8). -/
theorem errBlock_planted_line {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (e : IncEdge F) :
    errBlock r p e (Sum.inr e.1.2) =
      plantPt p e + (contractNonempty r p e + contractEmpty r p e) * (lineLift r e.1.2)ᵀ := by
  have hpt := qc_plantPt_mul_negProj_line hr0 hr1 hp0 hp1 e
  have hg := plantSub_add_corrC_mul_one_sub_negProj_line hr0 hr1 hp0 hp1 e
  have hsplit : plantSub r p e + plantPt p e + corrC e -
      (plantSub r p e + plantPt p e + corrC e) * negProj F r p (Sum.inr e.1.2) =
      plantPt p e - plantPt p e * negProj F r p (Sum.inr e.1.2) +
        (plantSub r p e + corrC e) * (1 - negProj F r p (Sum.inr e.1.2)) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [errBlock, posProjBlock_planted_line hr0 hr1 hp0 hp1, Matrix.one_mul, plantB_eq_add, hsplit,
    hpt, hg, sub_zero]

/-- **Query to another line through the planted point** [CGKLPZ26, Lemma 6.9]: `Π⁺_h = 0` and
planting preserves `x_h`, so `B Π⁻_h = 0` and the block is `−C Π⁻_h`. -/
theorem errBlock_line_through {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F)
    {h : F × F} (hh : h ∈ linesThrough e.1.1) (hhl : h ≠ e.1.2) :
    errBlock r p e (Sum.inr h) = -(corrC e * negProj F r p (Sum.inr h)) := by
  have hB := posProjBlock_mul_plantB hr0 hr1 hp0 hp1 hbal e (v := Sum.inr h)
    ⟨fun h' => hhl (Sum.inr_injective h'), fun _ _ _ h' => Sum.inr_ne_inl h'⟩
  rw [posProjBlock_line_through hr0 hr1 hp0 hp1 e hh hhl, Matrix.zero_mul] at hB
  rw [errBlock, posProjBlock_line_through hr0 hr1 hp0 hp1 e hh hhl, Matrix.zero_mul,
    Matrix.add_mul, ← hB, zero_add, zero_sub]

/-- **Query to a line not through the planted point** [CGKLPZ26, Lemma 6.9]: planting preserves
`x_h`, and removing the index `ℓ` leaves the local projection of `h` unchanged; both
contributions vanish. -/
theorem errBlock_line_off {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (e : IncEdge F) {h : F × F}
    (hh : h ∉ linesThrough e.1.1) :
    errBlock r p e (Sum.inr h) = 0 := by
  have hhl : h ≠ e.1.2 := fun h' => hh (h' ▸ mem_linesThrough.2 e.2)
  have hB := posProjBlock_mul_plantB hr0 hr1 hp0 hp1 hbal e (v := Sum.inr h)
    ⟨fun h' => hhl (Sum.inr_injective h'), fun _ _ _ h' => Sum.inr_ne_inl h'⟩
  rw [errBlock, Matrix.mul_add, Matrix.add_mul, hB,
    qc_posProjBlock_line_mul_corrC hr0 hr1 hp0 hp1 e hh, sub_self]

/-! ## The contributions -/

/-- **Endpoint contraction at the planted point**: the pairs with `a = u`, `C (I − Π⁻_u)`. -/
def errPtPlanted (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.1 = u then corrC e * (1 - negProj F r p (Sum.inl u)) else 0

/-- **Point removal under a query on the planted line**: the pairs with `u ∈ ℓ \ {a}`,
`−B_pt Π⁻_u`. -/
def errPtRemoval (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if OnLine e u then -(plantPt p e * negProj F r p (Sum.inl u)) else 0

/-- **The empty part of (6.8) under a query on the planted line**: the pairs with `u ∈ ℓ \ {a}`,
`−√p (grouping) (ϵ_∅ e_∅) M_uᵀ`. -/
def errPtEmpty (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if OnLine e u then -(√p • (rowShift r e u * contractEmpty r p e * (pointLift r p u)ᵀ))
    else 0

/-- **The nonempty part of (6.8) under a query on the planted line**: the pairs with
`u ∈ ℓ \ {a}`, `−√p (grouping) (√p (z_H − r̄^{|H|/2} e_∅)) M_uᵀ`. -/
def errPtNonempty (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if OnLine e u then -(√p • (rowShift r e u * contractNonempty r p e * (pointLift r p u)ᵀ))
    else 0

/-- **The correction under a query off the planted line**: the pairs with `u ∉ ℓ`,
`Π⁺_u C − C Π⁻_u`. -/
def errPtOff (r p : ℝ) (u : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if u ∉ pointsOn e.1.2 then
      posProjBlock r p e (Sum.inl u) * corrC e - corrC e * negProj F r p (Sum.inl u)
    else 0

/-- **Endpoint contraction at the planted line**: the pairs with `ℓ = h`, `B_pt`. -/
def errLnPlanted (p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then plantPt p e else 0

/-- **The nonempty part of (6.8) under a query to the planted line**: the pairs with `ℓ = h`. -/
def errLnNonempty (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then contractNonempty r p e * (lineLift r h)ᵀ else 0

/-- **The empty part of (6.8) under a query to the planted line**: the pairs with `ℓ = h`. -/
def errLnEmpty (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e => if e.1.2 = h then contractEmpty r p e * (lineLift r h)ᵀ else 0

/-- **Line removal under a query to another line through the planted point**: the pairs with
`h ∈ N(a) \ {ℓ}`, `−C Π⁻_h`. -/
def errLnThrough (r p : ℝ) (h : F × F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  stackRows fun e =>
    if h ∈ linesThrough e.1.1 ∧ h ≠ e.1.2 then -(corrC e * negProj F r p (Sum.inr h)) else 0

/-- **The contributions to a point query** [CGKLPZ26, proof of Lemma 6.9]. -/
theorem queryErr_point_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (u : F × F) :
    queryErr F r p (Sum.inl u) =
      errPtPlanted r p u + errPtRemoval r p u + errPtEmpty r p u + errPtNonempty r p u +
        errPtOff r p u := by
  rw [queryErr_eq_stackRows]
  simp only [errPtPlanted, errPtRemoval, errPtEmpty, errPtNonempty, errPtOff, qc_stackRows_add]
  congr 1
  funext e
  by_cases ha : e.1.1 = u
  · subst ha
    have hOL : ¬ OnLine e e.1.1 := fun h => h.2 rfl
    have hon : e.1.1 ∈ pointsOn e.1.2 := mem_pointsOn.2 e.2
    simp only [hOL, hon, not_true_eq_false, ↓reduceIte, add_zero]
    exact errBlock_planted_point hr0 hr1 hp0 hp1 hbal e
  · by_cases hon : u ∈ pointsOn e.1.2
    · have hOL : OnLine e u := ⟨hon, Ne.symm ha⟩
      simp only [ha, hOL, hon, not_true_eq_false, ↓reduceIte, zero_add, add_zero]
      rw [errBlock_point_on_line hr0 hr1 hp0 hp1 e hOL]
      abel
    · have hOL : ¬ OnLine e u := fun h => hon h.1
      simp only [ha, hOL, hon, not_false_eq_true, ↓reduceIte, zero_add]
      exact errBlock_point_off_line hr0 hr1 hp0 hp1 hbal e hon

/-- **The contributions to a line query** [CGKLPZ26, proof of Lemma 6.9]. -/
theorem queryErr_line_eq {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hbal : p * (1 - r) ^ (Fintype.card F - 1) = r) (h : F × F) :
    queryErr F r p (Sum.inr h) =
      errLnPlanted p h + errLnNonempty r p h + errLnEmpty r p h + errLnThrough r p h := by
  rw [queryErr_eq_stackRows]
  simp only [errLnPlanted, errLnNonempty, errLnEmpty, errLnThrough, qc_stackRows_add]
  congr 1
  funext e
  by_cases hl : e.1.2 = h
  · subst hl
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
    rw [errBlock_planted_line hr0 hr1 hp0 hp1 e, Matrix.add_mul, add_assoc]
  · by_cases hN : h ∈ linesThrough e.1.1
    · have hhl : h ≠ e.1.2 := Ne.symm hl
      simp only [hl, hN, hhl, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      exact errBlock_line_through hr0 hr1 hp0 hp1 hbal e hN hhl
    · simp only [hl, hN, false_and, ↓reduceIte, add_zero]
      exact errBlock_line_off hr0 hr1 hp0 hp1 hbal e hN

end

end QuantumQueryProblems.GraphCollision.Lower
