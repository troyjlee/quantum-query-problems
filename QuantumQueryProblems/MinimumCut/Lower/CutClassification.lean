import QuantumQueryProblems.MinimumCut.Lower.HardGraph
import QuantumQueryProblems.MinimumCut.Lower.Counting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cuts of the hard graphs

[AL, proof of Theorem 29 and Lemma 30]. Three shores of `G_M` are distinguished:
`L ∪ X ∪ Y` (`shoreLXY`), `K` (`shoreK`) and `L ∪ X ∪ Y ∪ K` (`shoreLXYK`). Their cuts weigh
`2|M|`, `bτ/2` and `2|M| + bτ/2` (`cutWeight_shoreLXY`, `cutWeight_shoreK`,
`cutWeight_shoreLXYK`, for even `b`). The edges of the cut of `L ∪ X ∪ Y` are the weight-`1` edges
`xᵢ aⱼ` and `yⱼ bᵢ` with `M(i, j) = 1`; so `M` is recovered from them by reading the pairs
`xᵢ aⱼ` (`edgeDecode_cutEdges_shoreLXY`).

**Lemma 30** (`lemma_30`): every other shore weighs at least `(b − 1)τ`. Here "other" is up to
complement, which the paper leaves implicit: `S` and `Sᶜ` are excluded together. A shore that
splits a block separates two vertices of a weight-`τ` clique of size `b`; a union of whole blocks
that is not one of the six shores above (or their complements) separates `L` from `X` or `Y`, or
`R` from `A` or `B`, through `b²` weight-`τ` edges.

**The minimum cuts under the promises of Theorem 29** (`4 ∣ b`, `1 ≤ τ < b`, `k = bτ/4`):

* if `|M| = k + 1`, the minimum-cut shores are exactly `K` and its complement, and
  `λ(G_M) = bτ/2` (`isMinShore_iff_of_hw_succ`, `minCut_of_hw_succ`);
* if `|M| = k − 1`, they are exactly `L ∪ X ∪ Y` and its complement, and `λ(G_M) = bτ/2 − 2`
  (`isMinShore_iff_of_hw_pred`, `minCut_of_hw_pred`);
* if `4α|M| < bτ` with `α ≥ 1` (for instance `|M| = ⌊bτ/(4α)⌋ − 1`), the `α`-approximate
  minimum-cut shores are exactly `L ∪ X ∪ Y` and its complement
  (`isApproxMinShore_iff_of_hw`).

## Main definitions

* `shoreLXY b`, `shoreK b`, `shoreLXYK b`.
* `edgeDecode b E`: the pairs `(i, j)` with `xᵢ aⱼ ∈ E`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset

variable {b τ : ℕ}

/-- The shore `L ∪ X ∪ Y`. -/
def shoreLXY (b : ℕ) : Finset (Fin (7 * b)) :=
  univ.filter fun v => blk v = .L ∨ blk v = .X ∨ blk v = .Y

/-- The shore `K`. -/
def shoreK (b : ℕ) : Finset (Fin (7 * b)) := univ.filter fun v => blk v = .K

/-- The shore `L ∪ X ∪ Y ∪ K`. -/
def shoreLXYK (b : ℕ) : Finset (Fin (7 * b)) := shoreLXY b ∪ shoreK b

/-- **Decoding the cut edges**: the pairs `(i, j)` whose edge `xᵢ aⱼ` is listed. -/
def edgeDecode (b : ℕ) (E : Finset (Sym2 (Fin (7 * b)))) : Finset (Fin b × Fin b) :=
  univ.filter fun p => s(vtx b .X p.1, vtx b .A p.2) ∈ E

private lemma hardGraph_w (M : Fin b × Fin b → Bool) : (hardGraph b τ M).w = hardW b τ M := rfl

private lemma hardW_vtx (M : Fin b × Fin b → Bool) {P Q : Block} {i j : Fin b}
    (h : vtx b P i ≠ vtx b Q j) :
    hardW b τ M (vtx b P i) (vtx b Q j) = blockW b τ M P i Q j := by
  simp only [hardW, h, ↓reduceIte, blk_vtx, idx_vtx]

private lemma vtx_ne {P Q : Block} (h : P ≠ Q) (i j : Fin b) : vtx b P i ≠ vtx b Q j := by
  intro e
  apply h
  rw [← blk_vtx (b := b) P i, e, blk_vtx]

private lemma blockW_self (M : Fin b × Fin b → Bool) (P : Block) (i j : Fin b) :
    blockW b τ M P i P j = τ := by
  cases P <;> rfl

/-- Reindexing a sum over a union of blocks. -/
private lemma sum_blocks (s : Finset Block) (f : Fin (7 * b) → ℚ) :
    ∑ u ∈ univ.filter (fun v => blk v ∈ s), f u = ∑ P ∈ s, ∑ i : Fin b, f (vtx b P i) := by
  rw [← Finset.sum_product' (f := fun P i => f (vtx b P i))]
  symm
  apply Finset.sum_nbij' (fun p => vtx b p.1 p.2) (fun v => (blk v, idx v))
  · intro p hp
    simp only [mem_product, mem_univ, and_true] at hp
    simp [blk_vtx, hp]
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp [hv]
  · intro p _
    simp [blk_vtx, idx_vtx]
  · intro v _
    exact vtx_blk_idx v
  · intro p _
    rfl

private lemma cutWeight_blocks (M : Fin b × Fin b → Bool) (s t : Finset Block)
    (hst : ∀ P, P ∈ t ↔ P ∉ s) :
    cutWeight (hardGraph b τ M) (univ.filter fun v => blk v ∈ s) =
      ∑ P ∈ s, ∑ Q ∈ t, ∑ i : Fin b, ∑ j : Fin b, blockW b τ M P i Q j := by
  have hc : (univ.filter fun v : Fin (7 * b) => blk v ∈ s)ᶜ =
      univ.filter fun v => blk v ∈ t := by
    ext v
    simp [hst]
  rw [cutWeight, hc, hardGraph_w, sum_blocks]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_blocks]
  refine sum_congr rfl fun Q hQ => ?_
  have hPQ : P ≠ Q := by
    rintro rfl
    exact (hst P).1 hQ hP
  exact sum_congr rfl fun j _ => hardW_vtx M (vtx_ne hPQ i j)

private lemma sum_XA (M : Fin b × Fin b → Bool) :
    ∑ i : Fin b, ∑ j : Fin b, blockW b τ M .X i .A j = hw M := by
  have h : ∀ i j, blockW b τ M .X i .A j = if M (i, j) = true then 1 else 0 := fun _ _ => rfl
  simp only [h]
  rw [← Fintype.sum_prod_type' (f := fun i j => if M (i, j) = true then (1 : ℚ) else 0)]
  rw [Finset.sum_boole]
  rfl

private lemma sum_YB (M : Fin b × Fin b → Bool) :
    ∑ i : Fin b, ∑ j : Fin b, blockW b τ M .Y i .B j = hw M := by
  have h : ∀ i j, blockW b τ M .Y i .B j = blockW b τ M .X j .A i := fun _ _ => rfl
  simp only [h]
  rw [sum_comm, sum_XA]

private lemma card_half (hb : 2 ∣ b) :
    ((range b).filter fun i => 2 * i < b).card = b / 2 := by
  have : (range b).filter (fun i => 2 * i < b) = range (b / 2) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

private lemma sum_RK (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    ∑ i : Fin b, ∑ j : Fin b, blockW b τ M .R i .K j = ((b / 2 : ℕ) : ℚ) * τ := by
  have h : ∀ i j : Fin b, blockW b τ M .R i .K j =
      if i = j then (if 2 * (i : ℕ) < b then (τ : ℚ) else 0) else 0 := by
    intro i j
    change (if i = j ∧ 2 * (i : ℕ) < b then (τ : ℚ) else 0) = _
    rw [ite_and]
  simp only [h, sum_ite_eq, mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun i => if 2 * i < b then (τ : ℚ) else 0) b,
    ← sum_filter, sum_const, card_half hb, nsmul_eq_mul]

private lemma sum_KR (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    ∑ i : Fin b, ∑ j : Fin b, blockW b τ M .K i .R j = ((b / 2 : ℕ) : ℚ) * τ := by
  have h : ∀ i j, blockW b τ M .K i .R j = blockW b τ M .R j .K i := fun i j => blockW_symm ..
  simp only [h]
  rw [sum_comm, sum_RK hb]

private lemma half_eq (hb : 2 ∣ b) : ((b / 2 : ℕ) : ℚ) * τ = b * τ / 2 := by
  obtain ⟨c, rfl⟩ := hb
  rw [Nat.mul_div_cancel_left c two_pos]
  push_cast
  ring

/-- **The cut of `L ∪ X ∪ Y`** weighs `2|M|` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreLXY (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreLXY b) = 2 * hw M := by
  have e : shoreLXY b = univ.filter fun v => blk v ∈ ({.L, .X, .Y} : Finset Block) := by
    ext v
    simp [shoreLXY]
  rw [e, cutWeight_blocks M _ {.A, .B, .R, .K} (by intro P; cases P <;> simp)]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, not_false_eq_true, or_self,
    sum_singleton]
  rw [sum_XA, sum_YB]
  simp only [blockW, sum_const_zero]
  ring

/-- **The cut of `K`** weighs `bτ/2`, for even `b` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreK (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreK b) = b * τ / 2 := by
  have e : shoreK b = univ.filter fun v => blk v ∈ ({.K} : Finset Block) := by
    ext v
    simp [shoreK]
  rw [e, cutWeight_blocks M _ {.X, .Y, .A, .B, .L, .R} (by intro P; cases P <;> simp)]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, not_false_eq_true, or_self,
    sum_singleton]
  rw [sum_KR hb, ← half_eq hb]
  simp only [blockW, sum_const_zero]
  ring

/-- **The cut of `L ∪ X ∪ Y ∪ K`** weighs `2|M| + bτ/2`, for even `b` [AL, proof of Theorem 29]. -/
theorem cutWeight_shoreLXYK (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    cutWeight (hardGraph b τ M) (shoreLXYK b) = 2 * hw M + b * τ / 2 := by
  have e : shoreLXYK b = univ.filter fun v => blk v ∈ ({.L, .X, .Y, .K} : Finset Block) := by
    ext v
    simp [shoreLXYK, shoreLXY, shoreK, or_assoc]
  rw [e, cutWeight_blocks M _ {.A, .B, .R} (by intro P; cases P <;> simp)]
  simp only [sum_insert, mem_insert, mem_singleton, reduceCtorEq, not_false_eq_true, or_self,
    sum_singleton]
  rw [sum_XA, sum_YB, sum_KR hb, ← half_eq hb]
  simp only [blockW, sum_const_zero]
  ring

/-- **The cut edges of `L ∪ X ∪ Y` encode `M`**: the listed pairs `xᵢ aⱼ` are exactly the ones of
`M` [AL, proof of Theorem 29]. -/
theorem edgeDecode_cutEdges_shoreLXY (M : Fin b × Fin b → Bool) :
    edgeDecode b (cutEdges (hardGraph b τ M) (shoreLXY b)) = ones M := by
  ext p
  have hne : vtx b .X p.1 ≠ vtx b .A p.2 := vtx_ne (by decide) _ _
  have hw : (hardGraph b τ M).w (vtx b .X p.1) (vtx b .A p.2) =
      if M p = true then 1 else 0 := by
    rw [hardGraph_w, hardW_vtx M hne]
    rfl
  simp only [edgeDecode, ones, cutEdges, WGraph.edges, mem_filter, mem_univ, true_and,
    WGraph.wPair_mk, hw]
  constructor
  · rintro ⟨h, -⟩
    by_contra hp
    simp [hp] at h
  · intro hp
    refine ⟨by simp [hp], vtx b .X p.1, ?_, vtx b .A p.2, ?_, rfl⟩
    · simp [shoreLXY, blk_vtx]
    · simp [shoreLXY, blk_vtx]

private lemma sum_le_cutWeight {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    {S A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ Sᶜ) :
    ∑ u ∈ A, ∑ v ∈ B, G.w u v ≤ cutWeight G S := by
  unfold cutWeight
  calc ∑ u ∈ A, ∑ v ∈ B, G.w u v ≤ ∑ u ∈ A, ∑ v ∈ Sᶜ, G.w u v :=
        sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hB fun v _ _ => G.nonneg u v
    _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v :=
        sum_le_sum_of_subset_of_nonneg hA fun u _ _ => sum_nonneg fun v _ => G.nonneg u v

private def vtxEmb (b : ℕ) (P : Block) : Fin b ↪ Fin (7 * b) :=
  ⟨vtx b P, fun i j h => by rw [← idx_vtx (b := b) P i, h, idx_vtx]⟩

private lemma mem_vtxEmb {P : Block} {u : Fin (7 * b)} :
    u ∈ univ.map (vtxEmb b P) ↔ ∃ i, vtx b P i = u := by
  simp only [mem_map, mem_univ, true_and]
  rfl

private lemma sum_const_rect {V : Type} {A B : Finset V} (F : V → V → ℚ) (c : ℚ)
    (h : ∀ u ∈ A, ∀ v ∈ B, F u v = c) :
    ∑ u ∈ A, ∑ v ∈ B, F u v = A.card * B.card * c := by
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => h u hu v hv]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- A shore that splits a block cuts at least `(b − 1)τ`. -/
private lemma ge_of_split (M : Fin b × Fin b → Bool) {S : Finset (Fin (7 * b))} (P : Block)
    (i j : Fin b) (hi : vtx b P i ∈ S) (hj : vtx b P j ∉ S) :
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) S := by
  set A := (univ.map (vtxEmb b P)).filter (· ∈ S) with hAdef
  set B := (univ.map (vtxEmb b P)).filter (· ∉ S) with hBdef
  have hA : A ⊆ S := fun u hu => (mem_filter.1 hu).2
  have hB : B ⊆ Sᶜ := fun u hu => mem_compl.2 (mem_filter.1 hu).2
  have hsum := sum_le_cutWeight (hardGraph b τ M) hA hB
  have hval : ∑ u ∈ A, ∑ v ∈ B, (hardGraph b τ M).w u v = A.card * B.card * τ := by
    apply sum_const_rect
    intro u hu v hv
    rw [hAdef, mem_filter, mem_vtxEmb] at hu
    rw [hBdef, mem_filter, mem_vtxEmb] at hv
    obtain ⟨⟨i', rfl⟩, hu⟩ := hu
    obtain ⟨⟨j', rfl⟩, hv⟩ := hv
    have hne : vtx b P i' ≠ vtx b P j' := fun e => hv (e ▸ hu)
    rw [hardGraph_w, hardW_vtx M hne, blockW_self]
  have hcard : A.card + B.card = b := by
    rw [hAdef, hBdef, card_filter_add_card_filter_not]
    simp
  have hA1 : 1 ≤ A.card := card_pos.2 ⟨vtx b P i, by rw [hAdef, mem_filter, mem_vtxEmb]; simp [hi]⟩
  have hB1 : 1 ≤ B.card := card_pos.2 ⟨vtx b P j, by rw [hBdef, mem_filter, mem_vtxEmb]; simp [hj]⟩
  rw [hval] at hsum
  have hle : ((b : ℚ) - 1) ≤ A.card * B.card := by
    have h1 : (b : ℚ) = A.card + B.card := by exact_mod_cast hcard.symm
    have h2 : (1 : ℚ) ≤ A.card := by exact_mod_cast hA1
    have h3 : (1 : ℚ) ≤ B.card := by exact_mod_cast hB1
    nlinarith
  calc ((b : ℚ) - 1) * τ ≤ A.card * B.card * τ :=
        mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg τ)
    _ ≤ _ := hsum

/-- Two whole blocks joined by weight-`τ` edges on different sides cut at least `(b − 1)τ`. -/
private lemma ge_of_pair (M : Fin b × Fin b → Bool) {S : Finset (Fin (7 * b))} (P Q : Block)
    (hPQ : ∀ i j, blockW b τ M P i Q j = τ) (hP : ∀ i, vtx b P i ∈ S)
    (hQ : ∀ j, vtx b Q j ∉ S) :
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) S := by
  have hA : univ.map (vtxEmb b P) ⊆ S := by
    intro u hu
    obtain ⟨i, rfl⟩ := mem_vtxEmb.1 hu
    exact hP i
  have hB : univ.map (vtxEmb b Q) ⊆ Sᶜ := by
    intro u hu
    obtain ⟨j, rfl⟩ := mem_vtxEmb.1 hu
    exact mem_compl.2 (hQ j)
  have hsum := sum_le_cutWeight (hardGraph b τ M) hA hB
  rw [sum_const_rect _ (τ : ℚ)] at hsum
  · simp only [card_map, card_univ, Fintype.card_fin] at hsum
    have hτ : (0 : ℚ) ≤ τ := Nat.cast_nonneg τ
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    nlinarith [mul_nonneg (sq_nonneg ((b : ℚ) - 1)) hτ, mul_nonneg hb hτ]
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := mem_vtxEmb.1 hu
    obtain ⟨j, rfl⟩ := mem_vtxEmb.1 hv
    have hne : vtx b P i ≠ vtx b Q j := fun e => hQ j (e ▸ hP i)
    rw [hardGraph_w, hardW_vtx M hne, hPQ]

private lemma ge_of_bits (M : Fin b × Fin b → Bool) {S : Finset (Fin (7 * b))}
    (inS : Block → Prop) (hS : ∀ v, v ∈ S ↔ inS (blk v)) (P Q : Block)
    (hPQ : ∀ i j, blockW b τ M P i Q j = τ) (h : ¬(inS P ↔ inS Q)) :
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) S := by
  have mem : ∀ Z i, vtx b Z i ∈ S ↔ inS Z := fun Z i => by rw [hS, blk_vtx]
  by_cases hp : inS P
  · have hq : ¬inS Q := fun hq => h ⟨fun _ => hq, fun _ => hp⟩
    exact ge_of_pair M P Q hPQ (fun i => (mem P i).2 hp) (fun j hj => hq ((mem Q j).1 hj))
  · have hq : inS Q := by
      by_contra hq
      exact h ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩
    exact ge_of_pair M Q P (fun i j => by rw [blockW_symm]; exact hPQ j i)
      (fun i => (mem Q i).2 hq) (fun j hj => hp ((mem P j).1 hj))

/-- **Lemma 30** [AL]: every shore other than `L ∪ X ∪ Y`, `K` and `L ∪ X ∪ Y ∪ K`, and other than
their complements, has cut weight at least `(b − 1)τ`. -/
theorem lemma_30 (M : Fin b × Fin b → Bool) {S : Finset (Fin (7 * b))} (hS : IsShore S)
    (h₁ : S ≠ shoreLXY b ∧ Sᶜ ≠ shoreLXY b) (h₂ : S ≠ shoreK b ∧ Sᶜ ≠ shoreK b)
    (h₃ : S ≠ shoreLXYK b ∧ Sᶜ ≠ shoreLXYK b) :
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) S := by
  by_cases hsplit : ∃ P i j, vtx b P i ∈ S ∧ vtx b P j ∉ S
  · obtain ⟨P, i, j, hi, hj⟩ := hsplit
    exact ge_of_split M P i j hi hj
  push Not at hsplit
  obtain ⟨v₀, -⟩ := hS.1
  have hb : 0 < b := by have := v₀.isLt; omega
  obtain ⟨inS, hinS⟩ : ∃ f : Block → Prop, ∀ P, f P ↔ vtx b P ⟨0, hb⟩ ∈ S :=
    ⟨_, fun _ => Iff.rfl⟩
  have hSv : ∀ v, v ∈ S ↔ inS (blk v) := by
    intro v
    rw [hinS]
    constructor
    · intro hv
      rw [← vtx_blk_idx v] at hv
      exact hsplit _ _ _ hv
    · intro hv
      rw [← vtx_blk_idx v]
      exact hsplit _ _ _ hv
  by_cases hLX : inS .L ↔ inS .X
  swap
  · exact ge_of_bits M inS hSv .L .X (fun _ _ => rfl) hLX
  by_cases hLY : inS .L ↔ inS .Y
  swap
  · exact ge_of_bits M inS hSv .L .Y (fun _ _ => rfl) hLY
  by_cases hRA : inS .R ↔ inS .A
  swap
  · exact ge_of_bits M inS hSv .R .A (fun _ _ => rfl) hRA
  by_cases hRB : inS .R ↔ inS .B
  swap
  · exact ge_of_bits M inS hSv .R .B (fun _ _ => rfl) hRB
  exfalso
  have key : ∀ v, v ∈ S ↔ ((blk v = .L ∨ blk v = .X ∨ blk v = .Y) ∧ inS .L) ∨
      ((blk v = .R ∨ blk v = .A ∨ blk v = .B) ∧ inS .R) ∨ (blk v = .K ∧ inS .K) := by
    intro v
    rw [hSv]
    generalize blk v = P
    cases P <;> simp <;> tauto
  by_cases hL : inS .L <;> by_cases hR : inS .R <;> by_cases hK : inS .K
  · obtain ⟨v, hv⟩ := hS.2
    rw [mem_compl, key] at hv
    apply hv
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₂.2
    ext v
    rw [mem_compl, key]
    simp only [shoreK, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₃.1
    ext v
    rw [key]
    simp only [shoreLXYK, shoreLXY, shoreK, mem_union, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₁.1
    ext v
    rw [key]
    simp only [shoreLXY, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₁.2
    ext v
    rw [mem_compl, key]
    simp only [shoreLXY, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₃.2
    ext v
    rw [mem_compl, key]
    simp only [shoreLXYK, shoreLXY, shoreK, mem_union, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · apply h₂.1
    ext v
    rw [key]
    simp only [shoreK, mem_filter, mem_univ, true_and]
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]
  · obtain ⟨v, hv⟩ := hS.1
    rw [key] at hv
    revert hv
    generalize blk v = P
    cases P <;> simp [hL, hR, hK]

private lemma isShore_compl' {S : Finset (Fin (7 * b))} (h : IsShore S) : IsShore Sᶜ :=
  ⟨h.2, by rw [compl_compl]; exact h.1⟩

private lemma isShore_shoreK (hb : 0 < b) : IsShore (shoreK b) :=
  ⟨⟨vtx b .K ⟨0, hb⟩, by simp [shoreK, blk_vtx]⟩, ⟨vtx b .L ⟨0, hb⟩, by simp [shoreK, blk_vtx]⟩⟩

private lemma isShore_shoreLXY (hb : 0 < b) : IsShore (shoreLXY b) :=
  ⟨⟨vtx b .L ⟨0, hb⟩, by simp [shoreLXY, blk_vtx]⟩,
    ⟨vtx b .K ⟨0, hb⟩, by simp [shoreLXY, blk_vtx]⟩⟩

/-- Every shore is one of the three distinguished ones (up to complement) or cuts `≥ (b − 1)τ`. -/
private lemma classify (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) {T : Finset (Fin (7 * b))}
    (hT : IsShore T) :
    ((T = shoreLXY b ∨ T = (shoreLXY b)ᶜ) ∧ cutWeight (hardGraph b τ M) T = 2 * hw M) ∨
    ((T = shoreK b ∨ T = (shoreK b)ᶜ) ∧ cutWeight (hardGraph b τ M) T = b * τ / 2) ∨
    cutWeight (hardGraph b τ M) T = 2 * hw M + b * τ / 2 ∨
    ((b : ℚ) - 1) * τ ≤ cutWeight (hardGraph b τ M) T := by
  have hc : ∀ X : Finset (Fin (7 * b)), (T = X ∨ Tᶜ = X) →
      (T = X ∨ T = Xᶜ) ∧ cutWeight (hardGraph b τ M) T = cutWeight (hardGraph b τ M) X := by
    rintro X (rfl | rfl)
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (compl_compl T).symm, (cutWeight_compl _ _).symm⟩
  by_cases h₁ : T = shoreLXY b ∨ Tᶜ = shoreLXY b
  · obtain ⟨h, e⟩ := hc _ h₁
    exact Or.inl ⟨h, e.trans (cutWeight_shoreLXY M)⟩
  by_cases h₂ : T = shoreK b ∨ Tᶜ = shoreK b
  · obtain ⟨h, e⟩ := hc _ h₂
    exact Or.inr (Or.inl ⟨h, e.trans (cutWeight_shoreK hb M)⟩)
  by_cases h₃ : T = shoreLXYK b ∨ Tᶜ = shoreLXYK b
  · obtain ⟨-, e⟩ := hc _ h₃
    exact Or.inr (Or.inr (Or.inl (e.trans (cutWeight_shoreLXYK hb M))))
  push Not at h₁ h₂ h₃
  exact Or.inr (Or.inr (Or.inr (lemma_30 M hT h₁ h₂ h₃)))

private lemma four_le (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) : (4 : ℚ) ≤ b := by
  have : 4 ≤ b := Nat.le_of_dvd (by omega) hb
  exact_mod_cast this

private lemma hw_succ_cast (hb : 4 ∣ b) {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 + 1) :
    (hw M : ℚ) = b * τ / 4 + 1 := by
  obtain ⟨c, rfl⟩ := hb
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)] at hM
  rw [hM]
  push_cast
  ring

private lemma hw_pred_cast (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) {M : Fin b × Fin b → Bool}
    (hM : hw M = b * τ / 4 - 1) : (hw M : ℚ) = b * τ / 4 - 1 := by
  obtain ⟨c, rfl⟩ := hb
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)] at hM
  have hc : 1 ≤ c * τ := Nat.mul_pos (by omega) (by omega)
  have h : hw M + 1 = c * τ := by rw [hM]; exact Nat.sub_add_cancel hc
  have h' : (hw M : ℚ) + 1 = c * τ := by exact_mod_cast h
  push_cast
  linarith

/-- **The minimum cut for `|M| = bτ/4 + 1`** [AL, proof of Theorem 29]: the minimum-cut shores are
exactly `K` and its complement. -/
theorem isMinShore_iff_of_hw_succ (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 + 1) (S : Finset (Fin (7 * b))) :
    IsMinShore (hardGraph b τ M) S ↔ S = shoreK b ∨ S = (shoreK b)ᶜ := by
  have h2 : 2 ∣ b := dvd_trans ⟨2, rfl⟩ hb
  have hb0 : 0 < b := by omega
  have hb4 := four_le hb hτ hτb
  have hMq := hw_succ_cast hb hM
  have hτq : (1 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hKw : cutWeight (hardGraph b τ M) (shoreK b) = b * τ / 2 := cutWeight_shoreK h2 M
  have hlow : ∀ T, IsShore T → (T = shoreK b ∨ T = (shoreK b)ᶜ) ∨
      (b : ℚ) * τ / 2 < cutWeight (hardGraph b τ M) T := by
    intro T hT
    rcases classify h2 M hT with ⟨-, e⟩ | ⟨h, -⟩ | e | e
    · right
      rw [e, hMq]
      linarith
    · left
      exact h
    · right
      rw [e, hMq]
      nlinarith
    · right
      nlinarith
  constructor
  · intro hS
    rcases hlow S hS.1 with h | h
    · exact h
    · have := hS.2 _ (isShore_shoreK hb0)
      rw [hKw] at this
      linarith
  · intro h
    have hSw : cutWeight (hardGraph b τ M) S = b * τ / 2 := by
      rcases h with rfl | rfl
      · exact hKw
      · rw [cutWeight_compl, hKw]
    refine ⟨?_, fun T hT => ?_⟩
    · rcases h with rfl | rfl
      · exact isShore_shoreK hb0
      · exact isShore_compl' (isShore_shoreK hb0)
    · rcases hlow T hT with (rfl | rfl) | h
      · rw [hSw, hKw]
      · rw [hSw, cutWeight_compl, hKw]
      · rw [hSw]
        exact h.le

/-- **The minimum cut value for `|M| = bτ/4 + 1`** is `bτ/2`. -/
theorem minCut_of_hw_succ (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 + 1) :
    minCut (hardGraph b τ M) = b * τ / 2 := by
  have hmin := (isMinShore_iff_of_hw_succ hb hτ hτb hM (shoreK b)).2 (Or.inl rfl)
  rw [← ((isMinShore_iff _ _).1 hmin).2, cutWeight_shoreK (dvd_trans ⟨2, rfl⟩ hb)]

/-- **The minimum cut for `|M| = bτ/4 − 1`** [AL, proof of Theorem 29]: the minimum-cut shores are
exactly `L ∪ X ∪ Y` and its complement. -/
theorem isMinShore_iff_of_hw_pred (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 - 1) (S : Finset (Fin (7 * b))) :
    IsMinShore (hardGraph b τ M) S ↔ S = shoreLXY b ∨ S = (shoreLXY b)ᶜ := by
  have h2 : 2 ∣ b := dvd_trans ⟨2, rfl⟩ hb
  have hb0 : 0 < b := by omega
  have hb4 := four_le hb hτ hτb
  have hMq := hw_pred_cast hb hτ hτb hM
  have hτq : (1 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hLw : cutWeight (hardGraph b τ M) (shoreLXY b) = b * τ / 2 - 2 := by
    rw [cutWeight_shoreLXY, hMq]
    ring
  have hlow : ∀ T, IsShore T → (T = shoreLXY b ∨ T = (shoreLXY b)ᶜ) ∨
      (b : ℚ) * τ / 2 - 2 < cutWeight (hardGraph b τ M) T := by
    intro T hT
    rcases classify h2 M hT with ⟨h, -⟩ | ⟨-, e⟩ | e | e
    · left
      exact h
    · right
      rw [e]
      linarith
    · right
      rw [e, hMq]
      nlinarith
    · right
      nlinarith
  constructor
  · intro hS
    rcases hlow S hS.1 with h | h
    · exact h
    · have := hS.2 _ (isShore_shoreLXY hb0)
      rw [hLw] at this
      linarith
  · intro h
    have hSw : cutWeight (hardGraph b τ M) S = b * τ / 2 - 2 := by
      rcases h with rfl | rfl
      · exact hLw
      · rw [cutWeight_compl, hLw]
    refine ⟨?_, fun T hT => ?_⟩
    · rcases h with rfl | rfl
      · exact isShore_shoreLXY hb0
      · exact isShore_compl' (isShore_shoreLXY hb0)
    · rcases hlow T hT with (rfl | rfl) | h
      · rw [hSw, hLw]
      · rw [hSw, cutWeight_compl, hLw]
      · rw [hSw]
        exact h.le

/-- **The minimum cut value for `|M| = bτ/4 − 1`** is `bτ/2 − 2`. -/
theorem minCut_of_hw_pred (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b)
    {M : Fin b × Fin b → Bool} (hM : hw M = b * τ / 4 - 1) :
    minCut (hardGraph b τ M) = b * τ / 2 - 2 := by
  have hmin := (isMinShore_iff_of_hw_pred hb hτ hτb hM (shoreLXY b)).2 (Or.inl rfl)
  rw [← ((isMinShore_iff _ _).1 hmin).2, cutWeight_shoreLXY, hw_pred_cast hb hτ hτb hM]
  ring

/-- **The approximate minimum cuts for `4α|M| < bτ`** [AL, proof of Theorem 29]: for `α ≥ 1` and
even `b ≥ 2`, the `α`-approximate minimum-cut shores are exactly `L ∪ X ∪ Y` and its
complement. -/
theorem isApproxMinShore_iff_of_hw (hb : 2 ∣ b) (hb2 : 2 ≤ b) {α : ℝ} (hα : 1 ≤ α)
    {M : Fin b × Fin b → Bool} (hM : 4 * α * hw M < b * τ) (S : Finset (Fin (7 * b))) :
    IsApproxMinShore (hardGraph b τ M) α S ↔ S = shoreLXY b ∨ S = (shoreLXY b)ᶜ := by
  have hb0 : 0 < b := by omega
  have hwR : (0 : ℝ) ≤ hw M := Nat.cast_nonneg _
  have hτR : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have key : 2 * α * hw M < b * τ / 2 := by linarith
  have h2 : 2 * (hw M : ℝ) ≤ 2 * α * hw M := by nlinarith
  have hbτ : (b : ℝ) * τ / 2 ≤ ((b : ℝ) - 1) * τ := by nlinarith
  have hlow : ∀ T, IsShore T → (T = shoreLXY b ∨ T = (shoreLXY b)ᶜ) ∨
      2 * α * hw M < (cutWeight (hardGraph b τ M) T : ℝ) := by
    intro T hT
    rcases classify hb M hT with ⟨h, -⟩ | ⟨-, e⟩ | e | e
    · left
      exact h
    · right
      rw [e]
      push_cast
      linarith
    · right
      rw [e]
      push_cast
      linarith
    · right
      have e' : ((b : ℝ) - 1) * τ ≤ (cutWeight (hardGraph b τ M) T : ℝ) := by exact_mod_cast e
      linarith
  have hLw : cutWeight (hardGraph b τ M) (shoreLXY b) = 2 * hw M := cutWeight_shoreLXY M
  have hmin : minCut (hardGraph b τ M) = 2 * hw M := by
    have hm : IsMinShore (hardGraph b τ M) (shoreLXY b) := by
      refine ⟨isShore_shoreLXY hb0, fun T hT => ?_⟩
      rcases hlow T hT with (rfl | rfl) | h
      · exact le_rfl
      · rw [cutWeight_compl]
      · rw [hLw]
        have : ((2 * hw M : ℚ) : ℝ) < (cutWeight (hardGraph b τ M) T : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this.le
    rw [← ((isMinShore_iff _ _).1 hm).2, hLw]
  constructor
  · rintro ⟨hS, hle⟩
    rcases hlow S hS with h | h
    · exact h
    · rw [hmin] at hle
      push_cast at hle
      linarith
  · intro h
    have hSw : cutWeight (hardGraph b τ M) S = 2 * hw M := by
      rcases h with rfl | rfl
      · exact hLw
      · rw [cutWeight_compl, hLw]
    refine ⟨?_, ?_⟩
    · rcases h with rfl | rfl
      · exact isShore_shoreLXY hb0
      · exact isShore_compl' (isShore_shoreLXY hb0)
    · rw [hSw, hmin]
      push_cast
      nlinarith

end QuantumQueryProblems.MinimumCut.Lower
