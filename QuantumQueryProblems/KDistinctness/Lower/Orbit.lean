import QuantumQueryProblems.KDistinctness.Lower.Highlighted

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Orbits of partitions and the collections of k-distinctness

[Bel26, Definition 5.1 and Section 6.1]. Belovs's collections are orbits of one partition under
the symmetric group on `[n]`, with the uniform distribution. Two partitions of `[n]` lie in the
same orbit iff they have the same block sizes, counted with multiplicity. So here an orbit is
the type of partitions with a given **profile** `P.profile`, the multiset of block sizes
(`ProfColl s`), and the orbit of `P₀` is `Orbit P₀ = ProfColl P₀.profile`. No group action is
needed.

**The k-distinctness collections** [Bel26, Section 6.1]. Let `P₀` be a partition with exactly
one block of size `k`, all blocks of size at most `k`, and at least `m` blocks of each size
`ℓ ∈ [1, k − 1]` (`IsKDPart k m P₀`). Then:

* `M_k` is the orbit of `P₀` (`Orbit P₀`). Its knowledge system is that of finding `k` equal
  elements (`kKnow`, in `AntiConcentration.lean`): the supersets of the unique `k`-block.
* For `ℓ ∈ [1, k − 1]`, `M_ℓ` (`HlColl P₀ k ℓ`) is the orbit of the highlighted partition
  `μ_ℓ` obtained from `P₀` by replacing its `k`-block with a highlighted `ℓ`-block and `k − ℓ`
  singletons. Its profile is `splitProfile P₀.profile k ℓ`. A type is a pair `(P, B)` of a
  partition with that profile and a block `B` of `P` of size `ℓ`, the highlighted block.
* For `ℓ ∈ [1, k − 1]`, `M◦_ℓ` (`UColl P₀ k ℓ`) is the orbit of `μ_ℓ` unhighlighted.

**Claim 6.5** is exact here. Splitting an element off the highlighted block, and merging a
non-highlighted singleton back, give
`(ℓ + 1)|M_{ℓ+1}| = (#{singletons of P₀} + k − ℓ)|M_ℓ|` (`succ_mul_card_hlColl`,
`mul_card_orbit`). Highlighting one of the `ℓ`-blocks gives `|M_ℓ| = b_ℓ |M◦_ℓ|`, with `b_ℓ`
the number of `ℓ`-blocks of `μ_ℓ` (`card_hlColl`).

**The strict problem** [Bel26, Definition 4.2]. An input `x ∈ Z_qⁿ` agrees to the partition into
its level sets (`levelPart x`). It is a strict input for the orbit of `P₀` when that partition
lies in the orbit (`IsStrictFor P₀ x`). The k-distinctness inputs promise exactly one `k`-subset
of equal elements (`IsUniqueKEqual k x`).

## Main definitions

* `Part.profile`, `Part.numBlocks`: the block sizes of a partition, and the number of blocks of
  a given size.
* `ProfColl s`, `Orbit P₀`, `orbitPart`: the orbit of a partition.
* `splitProfile`, `HlColl`, `hlCollPart`, `hlCollHl`, `UColl`: the collections `M_ℓ`, `M◦_ℓ`.
* `IsKDPart k m P₀`: the hard partition for k-distinctness.
* `levelPart`, `IsStrictFor`, `IsUniqueKEqual`: strict inputs.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist

variable {n q : ℕ} [NeZero q]

/-- Partitions have decidable equality, through their blocks. -/
instance : DecidableEq (Part n) := fun P Q =>
  decidable_of_iff (P.parts = Q.parts) ⟨fun h => Finpartition.ext h, fun h => h ▸ rfl⟩

/-- **The profile** of a partition: its block sizes, with multiplicity. -/
def Part.profile (P : Part n) : Multiset ℕ := P.parts.val.map Finset.card

/-- The number of blocks of size `ℓ`. -/
def Part.numBlocks (P : Part n) (ℓ : ℕ) : ℕ := (P.parts.filter fun B => B.card = ℓ).card

/-- The number of singleton indices is the number of blocks of size `1`. -/
theorem Part.card_singletons (P : Part n) : P.singletons.card = P.numBlocks 1 := by
  unfold Part.singletons Part.numBlocks
  rw [← card_image_of_injective _ singleton_injective]
  congr 1
  ext B
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨hd, card_singleton d⟩
  · rintro ⟨hB, hc⟩
    obtain ⟨d, rfl⟩ := card_eq_one.1 hc
    exact ⟨d, hB, rfl⟩

/-! ## Orbits -/

/-- **The partitions with profile `s`**: an orbit of the symmetric group on `[n]`
[Bel26, Definition 5.1]. -/
def ProfColl (n : ℕ) (s : Multiset ℕ) : Type := {P : Part n // P.profile = s}

instance (s : Multiset ℕ) : Fintype (ProfColl n s) := by unfold ProfColl; infer_instance

instance (s : Multiset ℕ) : DecidableEq (ProfColl n s) := by unfold ProfColl; infer_instance

/-- The partition of a type of an orbit. -/
def ProfColl.part {s : Multiset ℕ} (P : ProfColl n s) : Part n := P.1

/-- **The orbit of `P₀`** [Bel26, Definition 5.1]: the partitions with the block sizes of `P₀`. -/
abbrev Orbit (P₀ : Part n) : Type := ProfColl n P₀.profile

instance (P₀ : Part n) : Nonempty (Orbit P₀) := ⟨⟨P₀, rfl⟩⟩

/-- The partition of a type of the orbit of `P₀`. -/
abbrev orbitPart (P₀ : Part n) : Orbit P₀ → Part n := ProfColl.part

/-! ## The collections `M_ℓ` and `M◦_ℓ` -/

/-- **The profile of `μ_ℓ`** [Bel26, Section 6.1]: one block of size `k` replaced by a block of
size `ℓ` and `k − ℓ` singletons. -/
def splitProfile (s : Multiset ℕ) (k ℓ : ℕ) : Multiset ℕ :=
  s.erase k + {ℓ} + Multiset.replicate (k - ℓ) 1

/-- **The collection `M_ℓ`** [Bel26, Section 6.1]: the highlighted partitions `(P, B)` with the
profile of `μ_ℓ` and a highlighted block `B` of size `ℓ`. -/
def HlColl (P₀ : Part n) (k ℓ : ℕ) : Type :=
  {p : Part n × Finset (Fin n) //
    p.1.profile = splitProfile P₀.profile k ℓ ∧ p.2 ∈ p.1.parts ∧ p.2.card = ℓ}

instance (P₀ : Part n) (k ℓ : ℕ) : Fintype (HlColl P₀ k ℓ) := by unfold HlColl; infer_instance

instance (P₀ : Part n) (k ℓ : ℕ) : DecidableEq (HlColl P₀ k ℓ) := by
  unfold HlColl; infer_instance

/-- The partition of a type of `M_ℓ`. -/
def hlCollPart {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) : Part n := μ.1.1

/-- The highlighted block of a type of `M_ℓ`. -/
def hlCollHl {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) : Finset (Fin n) := μ.1.2

/-- **The collection `M◦_ℓ`** [Bel26, Section 6.1]: the orbit of `μ_ℓ`, unhighlighted. -/
abbrev UColl (P₀ : Part n) (k ℓ : ℕ) : Type := ProfColl n (splitProfile P₀.profile k ℓ)

/-! ## The hard partition -/

/-- **The hard partition for k-distinctness** [Bel26, Section 6.1]: exactly one block of size
`k`, every block of size at most `k`, and at least `m ≥ 1` blocks of each size `ℓ ∈ [1, k − 1]`.
[Bel26] takes `m = Ω(n)`. -/
structure IsKDPart (k m : ℕ) (P₀ : Part n) : Prop where
  two_le : 2 ≤ k
  pos : 0 < m
  numBlocks_k : P₀.numBlocks k = 1
  card_le : ∀ B ∈ P₀.parts, B.card ≤ k
  le_numBlocks : ∀ ℓ ∈ Icc 1 (k - 1), m ≤ P₀.numBlocks ℓ

/-- A finset splits into blocks of any prescribed positive sizes summing to its size. -/
private theorem prof_exists_finpartition {α : Type*} [DecidableEq α] (L : Multiset ℕ) :
    ∀ s : Finset α, (∀ a ∈ L, 0 < a) → L.sum = s.card →
      ∃ P : Finpartition s, P.parts.val.map Finset.card = L := by
  induction L using Multiset.induction_on with
  | empty =>
    intro s _ hs
    obtain rfl : s = ∅ := card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨⊥, by simp⟩
  | cons a L ih =>
    intro s hpos hs
    rw [Multiset.sum_cons] at hs
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show a ≤ s.card by omega)
    obtain ⟨P, hP⟩ := ih (s \ t) (fun b hb => hpos b (Multiset.mem_cons_of_mem hb))
      (by rw [card_sdiff_of_subset hts]; omega)
    have ht : t ≠ ⊥ := by
      rw [bot_eq_empty, ← nonempty_iff_ne_empty, ← card_pos, htc]
      exact hpos a (Multiset.mem_cons_self _ _)
    refine ⟨P.extend ht sdiff_disjoint (sdiff_union_of_subset hts), ?_⟩
    have hnot : t ∉ P.parts := fun h => ht (sdiff_disjoint.symm.eq_bot_of_le (P.le h))
    rw [Finpartition.extend_parts, insert_val_of_notMem hnot, Multiset.map_cons, hP, htc]

/-- A multiset of positive sizes summing to `n` is the profile of a partition of `[n]`. -/
private theorem prof_exists_part (L : Multiset ℕ) (hpos : ∀ a ∈ L, 0 < a) (hsum : L.sum = n) :
    ∃ P : Part n, P.profile = L :=
  prof_exists_finpartition L univ hpos (by rw [hsum, card_univ, Fintype.card_fin])

/-- The block sizes of a partition of `[n]` sum to `n`. -/
private theorem prof_sum_profile (P : Part n) : P.profile.sum = n := by
  rw [Part.profile, ← sum_eq_multiset_sum, P.sum_card_parts, card_univ, Fintype.card_fin]

/-- The block sizes of a partition are positive. -/
private theorem prof_pos_of_mem_profile {P : Part n} {a : ℕ} (ha : a ∈ P.profile) : 0 < a := by
  obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp ha
  exact card_pos.mpr (P.nonempty_of_mem_parts hB)

/-- The number of blocks of size `ℓ` is the multiplicity of `ℓ` in the profile. -/
theorem Part.count_profile (P : Part n) (ℓ : ℕ) :
    P.profile.count ℓ = P.numBlocks ℓ := by
  rw [Part.profile, Part.numBlocks, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

/-- The profile of `μ_ℓ` is the profile of a partition. -/
private theorem prof_exists_split {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) : ∃ P : Part n, P.profile = splitProfile P₀.profile k ℓ := by
  have hk : k ∈ P₀.profile := by
    rw [← Multiset.count_pos, Part.count_profile, h.numBlocks_k]
    exact one_pos
  apply prof_exists_part
  · intro a ha
    simp only [splitProfile, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_replicate] at ha
    rcases ha with (ha | rfl) | ⟨_, rfl⟩
    · exact prof_pos_of_mem_profile (Multiset.mem_of_mem_erase ha)
    · exact hℓ
    · exact one_pos
  · rw [splitProfile, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton,
      Multiset.sum_replicate, smul_eq_mul, mul_one]
    have h1 := prof_sum_profile P₀
    have h2 := Multiset.sum_erase hk
    omega

/-- The collections `M_ℓ` are nonempty. -/
theorem nonempty_hlColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) : Nonempty (HlColl P₀ k ℓ) := by
  obtain ⟨P, hP⟩ := prof_exists_split h hℓ hℓk
  have hmem : ℓ ∈ P.profile := by
    rw [hP, splitProfile]
    exact Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self ℓ))))
  obtain ⟨B, hB, hBc⟩ := Multiset.mem_map.mp hmem
  exact ⟨⟨(P, B), hP, hB, hBc⟩⟩

/-- The collections `M◦_ℓ` are nonempty. -/
theorem nonempty_uColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) : Nonempty (UColl P₀ k ℓ) := by
  obtain ⟨P, hP⟩ := prof_exists_split h hℓ hℓk
  exact ⟨⟨P, hP⟩⟩

/-! ## Strict inputs -/

/-! ## Splitting and merging blocks -/

/-- Each index lies in exactly one of the blocks `B \ {i}`, `{i}`, and the blocks of `P` other
than `B`. -/
private lemma splitParts_existsUnique {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (a : Fin n) :
    ∃! t, t ∈ insert (B.erase i) (insert {i} (P.parts.erase B)) ∧ a ∈ t := by
  obtain ⟨T, hT, haT⟩ := P.exists_mem (mem_univ a)
  by_cases hai : a = i
  · subst hai
    refine ⟨{a}, ⟨by simp, by simp⟩, ?_⟩
    rintro t ⟨ht, hat⟩
    simp only [mem_insert, mem_erase] at ht
    rcases ht with rfl | rfl | ⟨htB, ht⟩
    · simp at hat
    · rfl
    · exact absurd (P.eq_of_mem_parts ht hB hat hi) htB
  · by_cases haB : a ∈ B
    · refine ⟨B.erase i, ⟨mem_insert_self _ _, mem_erase.2 ⟨hai, haB⟩⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      simp only [mem_insert, mem_erase] at ht
      rcases ht with rfl | rfl | ⟨htB, ht⟩
      · rfl
      · exact absurd (mem_singleton.1 hat) hai
      · exact absurd (P.eq_of_mem_parts ht hB hat haB) htB
    · have hTB : T ≠ B := by rintro rfl; exact haB haT
      refine ⟨T, ⟨by simp [hT, hTB], haT⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      simp only [mem_insert, mem_erase] at ht
      rcases ht with rfl | rfl | ⟨htB, ht⟩
      · exact absurd (mem_of_mem_erase hat) haB
      · exact absurd (mem_singleton.1 hat ▸ hi) haB
      · exact P.eq_of_mem_parts ht hT hat haT

/-- **Splitting `i` off the block `B`** of `P` (of size at least `2`): the blocks `B \ {i}`,
`{i}`, and the blocks of `P` other than `B`. -/
def splitPart (P : Part n) {B : Finset (Fin n)} {i : Fin n} (hB : B ∈ P.parts)
    (hi : i ∈ B) (h2 : 2 ≤ B.card) : Part n :=
  Finpartition.ofExistsUnique (insert (B.erase i) (insert {i} (P.parts.erase B)))
    (fun _ _ => subset_univ _) (fun a _ => splitParts_existsUnique hB hi a) (by
      have hne : (B.erase i).Nonempty := by rw [← card_pos, card_erase_of_mem hi]; omega
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hne.ne_empty.symm, (singleton_ne_empty i).symm, fun h => P.empty_notMem_parts h.2⟩)

/-- The blocks of `splitPart`. -/
theorem splitPart_parts {P : Part n} {B : Finset (Fin n)} {i : Fin n} (hB : B ∈ P.parts)
    (hi : i ∈ B) (h2 : 2 ≤ B.card) :
    (splitPart P hB hi h2).parts = insert (B.erase i) (insert {i} (P.parts.erase B)) := rfl

/-- The singleton `{i}` is not a block when `i` lies in a block of size at least `2`. -/
private lemma split_singleton_notMem {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card) : ({i} : Finset (Fin n)) ∉ P.parts := by
  intro h
  have := P.eq_of_mem_parts h hB (mem_singleton_self i) hi
  rw [← this, card_singleton] at h2
  omega

/-- The rest `B \ {i}` of a block `B ∋ i` is not a block. -/
private lemma split_erase_notMem {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card) : B.erase i ∉ P.parts := by
  intro he
  obtain ⟨j, hj⟩ : (B.erase i).Nonempty := by rw [← card_pos, card_erase_of_mem hi]; omega
  have := P.eq_of_mem_parts he hB hj (mem_of_mem_erase hj)
  have hi' : i ∈ B.erase i := by rw [this]; exact hi
  exact notMem_erase i B hi'

/-- `{i}` is not among the blocks kept by `splitPart`. -/
private lemma split_singleton_notMem_erase {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card) :
    ({i} : Finset (Fin n)) ∉ P.parts.erase B :=
  fun h => split_singleton_notMem hB hi h2 (mem_of_mem_erase h)

/-- `B \ {i}` is not among the other blocks of `splitPart`. -/
private lemma split_erase_notMem_insert {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card) :
    B.erase i ∉ insert {i} (P.parts.erase B) := by
  rw [mem_insert, not_or]
  exact ⟨fun h => notMem_erase i B (h ▸ mem_singleton_self i),
    fun h => split_erase_notMem hB hi h2 (mem_of_mem_erase h)⟩

/-- The profile after splitting: `|B|` replaced by `|B| − 1` and `1`. -/
theorem profile_splitPart {P : Part n} {B : Finset (Fin n)} {i : Fin n} (hB : B ∈ P.parts)
    (hi : i ∈ B) (h2 : 2 ≤ B.card) :
    (splitPart P hB hi h2).profile = (B.card - 1) ::ₘ 1 ::ₘ P.profile.erase B.card := by
  have hB' : B ∈ P.parts.val := hB
  rw [Part.profile, Part.profile, splitPart_parts,
    insert_val_of_notMem (split_erase_notMem_insert hB hi h2),
    insert_val_of_notMem (split_singleton_notMem_erase hB hi h2), erase_val, Multiset.map_cons,
    Multiset.map_cons, Multiset.map_erase_of_mem _ _ hB', card_erase_of_mem hi, card_singleton]

/-- Each index lies in exactly one of the blocks `C ∪ {i}` and the blocks of `P` other than `C`
and `{i}`. -/
private lemma mergeParts_existsUnique {P : Part n} {C : Finset (Fin n)} {i : Fin n}
    (hC : C ∈ P.parts) (hi : {i} ∈ P.parts) (a : Fin n) :
    ∃! t, t ∈ insert (insert i C) ((P.parts.erase C).erase {i}) ∧ a ∈ t := by
  obtain ⟨T, hT, haT⟩ := P.exists_mem (mem_univ a)
  by_cases ha : a ∈ insert i C
  · refine ⟨insert i C, ⟨mem_insert_self _ _, ha⟩, ?_⟩
    rintro t ⟨ht, hat⟩
    simp only [mem_insert, mem_erase] at ht
    rcases ht with rfl | ⟨hti, htC, ht⟩
    · rfl
    · rcases mem_insert.1 ha with rfl | haC
      · exact absurd (P.eq_of_mem_parts ht hi hat (mem_singleton_self _)) hti
      · exact absurd (P.eq_of_mem_parts ht hC hat haC) htC
  · have hTC : T ≠ C := by rintro rfl; exact ha (mem_insert_of_mem haT)
    have hTi : T ≠ {i} := by rintro rfl; exact ha (mem_singleton.1 haT ▸ mem_insert_self _ _)
    refine ⟨T, ⟨by simp [hT, hTC, hTi], haT⟩, ?_⟩
    rintro t ⟨ht, hat⟩
    simp only [mem_insert, mem_erase] at ht
    rcases ht with rfl | ⟨-, -, ht⟩
    · exact absurd hat ha
    · exact P.eq_of_mem_parts ht hT hat haT

/-- **Merging the singleton block `{i}` into the block `C`** of `P`: the block `C ∪ {i}` and the
blocks of `P` other than `C` and `{i}`. -/
def mergePart (P : Part n) {C : Finset (Fin n)} {i : Fin n} (hC : C ∈ P.parts)
    (hi : {i} ∈ P.parts) : Part n :=
  Finpartition.ofExistsUnique (insert (insert i C) ((P.parts.erase C).erase {i}))
    (fun _ _ => subset_univ _) (fun a _ => mergeParts_existsUnique hC hi a) (by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨(insert_ne_empty i C).symm, fun h => P.empty_notMem_parts h.2.2⟩)

/-- The blocks of `mergePart`. -/
theorem mergePart_parts {P : Part n} {C : Finset (Fin n)} {i : Fin n} (hC : C ∈ P.parts)
    (hi : {i} ∈ P.parts) :
    (mergePart P hC hi).parts = insert (insert i C) ((P.parts.erase C).erase {i}) := rfl

/-- A singleton block `{i}` other than the block `C` is disjoint from it. -/
private lemma merge_notMem {P : Part n} {C : Finset (Fin n)} {i : Fin n} (hC : C ∈ P.parts)
    (hi : {i} ∈ P.parts) (hne : {i} ≠ C) : i ∉ C :=
  fun h => hne (P.eq_of_mem_parts hi hC (mem_singleton_self i) h)

/-- `C ∪ {i}` is not among the blocks kept by `mergePart`. -/
private lemma merge_insert_notMem {P : Part n} {C : Finset (Fin n)} {i : Fin n}
    (hi : {i} ∈ P.parts) : insert i C ∉ (P.parts.erase C).erase {i} := by
  intro h
  have h' := mem_of_mem_erase (mem_of_mem_erase h)
  exact ne_of_mem_erase h (P.eq_of_mem_parts h' hi (mem_insert_self i C) (mem_singleton_self i))

/-- The profile after merging: `|C|` and `1` replaced by `|C| + 1`. -/
theorem profile_mergePart {P : Part n} {C : Finset (Fin n)} {i : Fin n} (hC : C ∈ P.parts)
    (hi : {i} ∈ P.parts) (hne : {i} ≠ C) :
    (mergePart P hC hi).profile = (C.card + 1) ::ₘ (P.profile.erase C.card).erase 1 := by
  have hC' : C ∈ P.parts.val := hC
  have hi' : ({i} : Finset (Fin n)) ∈ P.parts.val.erase C := mem_erase_of_ne_of_mem hne hi
  rw [Part.profile, Part.profile, mergePart_parts,
    insert_val_of_notMem (merge_insert_notMem hi), erase_val, erase_val, Multiset.map_cons,
    Multiset.map_erase_of_mem _ _ hi', Multiset.map_erase_of_mem _ _ hC',
    card_insert_of_notMem (merge_notMem hC hi hne), card_singleton]

/-- Merging back undoes splitting. -/
theorem mergePart_splitPart {P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ P.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card)
    (hC : B.erase i ∈ (splitPart P hB hi h2).parts) (hi' : {i} ∈ (splitPart P hB hi h2).parts) :
    mergePart (splitPart P hB hi h2) hC hi' = P := by
  apply Finpartition.ext
  rw [mergePart_parts, splitPart_parts, insert_erase hi,
    erase_insert (split_erase_notMem_insert hB hi h2),
    erase_insert (split_singleton_notMem_erase hB hi h2), insert_erase hB]

/-- Splitting back undoes merging. -/
theorem splitPart_mergePart {P : Part n} {C : Finset (Fin n)} {i : Fin n}
    (hC : C ∈ P.parts) (hi : {i} ∈ P.parts) (hne : {i} ≠ C)
    (hB : insert i C ∈ (mergePart P hC hi).parts) (hi' : i ∈ insert i C)
    (h2 : 2 ≤ (insert i C).card) :
    splitPart (mergePart P hC hi) hB hi' h2 = P := by
  apply Finpartition.ext
  rw [splitPart_parts, mergePart_parts, erase_insert (merge_notMem hC hi hne),
    erase_insert (merge_insert_notMem hi), insert_erase (mem_erase_of_ne_of_mem hne hi),
    insert_erase hC]

/-- The profile of `M_ℓ` from that of `M_{ℓ+1}`: splitting `ℓ + 1` into `ℓ` and `1`. -/
theorem split_splitProfile {s : Multiset ℕ} {k ℓ : ℕ} (hℓk : ℓ + 1 ≤ k) :
    ℓ ::ₘ 1 ::ₘ (splitProfile s k (ℓ + 1)).erase (ℓ + 1) = splitProfile s k ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓk
  rw [splitProfile, splitProfile, show ℓ + 1 + d - (ℓ + 1) = d by omega,
    show ℓ + 1 + d - ℓ = d + 1 by omega, add_right_comm, add_comm _ {ℓ + 1},
    Multiset.singleton_add, Multiset.erase_cons_head]
  simp only [Multiset.replicate_succ, ← Multiset.singleton_add]
  abel

/-- The profile of `M_{ℓ+1}` from that of `M_ℓ`: merging `ℓ` and `1` into `ℓ + 1`. -/
theorem merge_splitProfile {s : Multiset ℕ} {k ℓ : ℕ} (hℓk : ℓ + 1 ≤ k) :
    (ℓ + 1) ::ₘ ((splitProfile s k ℓ).erase ℓ).erase 1 = splitProfile s k (ℓ + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓk
  rw [splitProfile, splitProfile, show ℓ + 1 + d - (ℓ + 1) = d by omega,
    show ℓ + 1 + d - ℓ = d + 1 by omega, Multiset.replicate_succ, add_right_comm,
    add_comm _ ({ℓ} : Multiset ℕ), Multiset.singleton_add, Multiset.erase_cons_head,
    Multiset.add_cons, Multiset.erase_cons_head]
  simp only [← Multiset.singleton_add]
  abel

/-- The pairs of a type of `M_{ℓ+1}` and an index of its highlighted block. -/
private abbrev SplitPairs (P₀ : Part n) (k ℓ : ℕ) : Type :=
  Σ μ : HlColl P₀ k (ℓ + 1), {i : Fin n // i ∈ μ.1.2}

/-- The pairs of a type of `M_ℓ` and one of its singleton blocks other than the highlighted
block. -/
private abbrev MergePairs (P₀ : Part n) (k ℓ : ℕ) : Type :=
  Σ μ : HlColl P₀ k ℓ, {i : Fin n // {i} ∈ μ.1.1.parts ∧ {i} ≠ μ.1.2}

/-- The split-off singleton is not the rest of the block. -/
private lemma split_singleton_ne_erase (i : Fin n) (B : Finset (Fin n)) :
    ({i} : Finset (Fin n)) ≠ B.erase i :=
  fun h => notMem_erase i B (h ▸ mem_singleton_self i)

/-- Splitting the index off the highlighted block, which stays highlighted. -/
private def splitPair {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (x : SplitPairs P₀ k ℓ) : MergePairs P₀ k ℓ :=
  ⟨⟨(splitPart x.1.1.1 x.1.2.2.1 x.2.2 (by rw [x.1.2.2.2]; omega), x.1.1.2.erase x.2.1), by
      refine ⟨?_, mem_insert_self _ _, ?_⟩
      · dsimp only
        rw [profile_splitPart, x.1.2.1, x.1.2.2.2, Nat.add_sub_cancel]
        exact split_splitProfile hℓk
      · dsimp only
        rw [card_erase_of_mem x.2.2, x.1.2.2.2, Nat.add_sub_cancel]⟩,
    ⟨x.2.1, mem_insert_of_mem (mem_insert_self _ _),
      split_singleton_ne_erase x.2.1 x.1.1.2⟩⟩

/-- Merging the singleton into the highlighted block, which stays highlighted. -/
private def mergePair {P₀ : Part n} {k ℓ : ℕ} (hℓk : ℓ + 1 ≤ k) (y : MergePairs P₀ k ℓ) :
    SplitPairs P₀ k ℓ :=
  ⟨⟨(mergePart y.1.1.1 y.1.2.2.1 y.2.2.1, insert y.2.1 y.1.1.2), by
      refine ⟨?_, mem_insert_self _ _, ?_⟩
      · dsimp only
        rw [profile_mergePart _ _ y.2.2.2, y.1.2.1, y.1.2.2.2]
        exact merge_splitProfile hℓk
      · dsimp only
        rw [card_insert_of_notMem (merge_notMem y.1.2.2.1 y.2.2.1 y.2.2.2), y.1.2.2.2]⟩,
    ⟨y.2.1, mem_insert_self _ _⟩⟩

/-- Splitting and merging are inverse bijections. -/
private def splitMergeEquiv {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) :
    SplitPairs P₀ k ℓ ≃ MergePairs P₀ k ℓ where
  toFun := splitPair hℓ hℓk
  invFun := mergePair hℓk
  left_inv x := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      apply Prod.ext
      · exact mergePart_splitPart x.1.2.2.1 x.2.2 (by rw [x.1.2.2.2]; omega) (mem_insert_self _ _)
          (mem_insert_of_mem (mem_insert_self _ _))
      · exact insert_erase x.2.2
    · rfl
  right_inv y := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      apply Prod.ext
      · exact splitPart_mergePart y.1.2.2.1 y.2.2.1 y.2.2.2 (mem_insert_self _ _)
          (mem_insert_self _ _) (by
            rw [card_insert_of_notMem (merge_notMem y.1.2.2.1 y.2.2.1 y.2.2.2), y.1.2.2.2]
            omega)
      · exact erase_insert (merge_notMem y.1.2.2.1 y.2.2.1 y.2.2.2)
    · rfl

/-- There are `(ℓ + 1)|M_{ℓ+1}|` pairs to split. -/
private lemma card_splitPairs (P₀ : Part n) (k ℓ : ℕ) :
    Fintype.card (SplitPairs P₀ k ℓ) = (ℓ + 1) * Fintype.card (HlColl P₀ k (ℓ + 1)) := by
  rw [Fintype.card_sigma, sum_congr rfl fun μ _ => (Fintype.card_coe μ.1.2).trans μ.2.2.2,
    sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The singleton blocks other than `C`. -/
private lemma merge_card_singletons (P : Part n) (C : Finset (Fin n)) :
    Fintype.card {i : Fin n // {i} ∈ P.parts ∧ {i} ≠ C} =
      ((P.parts.filter fun B => B.card = 1).erase C).card := by
  rw [Fintype.card_subtype, ← card_image_of_injective _ singleton_injective]
  congr 1
  ext B
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, card_eq_one]
  constructor
  · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
    exact ⟨hne, hi, i, rfl⟩
  · rintro ⟨hne, hB, i, rfl⟩
    exact ⟨i, ⟨hB, hne⟩, rfl⟩

/-- A type of `M_ℓ` has `s + k − ℓ` non-highlighted singletons, `s` the singletons of `P₀`. -/
private lemma card_mergeFiber {P₀ : Part n} {k ℓ : ℕ} (hk : 2 ≤ k) (hℓk : ℓ ≤ k)
    (μ : HlColl P₀ k ℓ) :
    Fintype.card {i : Fin n // {i} ∈ μ.1.1.parts ∧ {i} ≠ μ.1.2} = P₀.numBlocks 1 + k - ℓ := by
  have hcount : μ.1.1.numBlocks 1 = P₀.numBlocks 1 + (if 1 = ℓ then 1 else 0) + (k - ℓ) := by
    rw [← Part.count_profile, ← Part.count_profile, μ.2.1, splitProfile,
      Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne (by omega),
      Multiset.count_singleton, Multiset.count_replicate_self]
  rw [merge_card_singletons]
  rw [Part.numBlocks] at hcount
  by_cases hℓ1 : ℓ = 1
  · rw [card_erase_of_mem (mem_filter.2 ⟨μ.2.2.1, μ.2.2.2.trans hℓ1⟩)]
    simp only [hℓ1, ↓reduceIte] at hcount
    omega
  · have hC : μ.1.2 ∉ μ.1.1.parts.filter fun B => B.card = 1 :=
      fun h => hℓ1 (μ.2.2.2.symm.trans (mem_filter.1 h).2)
    rw [erase_eq_of_notMem hC]
    simp only [Ne.symm hℓ1, ↓reduceIte, add_zero] at hcount
    omega

/-- There are `(s + k − ℓ)|M_ℓ|` pairs to merge. -/
private lemma card_mergePairs {P₀ : Part n} {k ℓ : ℕ} (hk : 2 ≤ k) (hℓk : ℓ ≤ k) :
    Fintype.card (MergePairs P₀ k ℓ)
      = (P₀.numBlocks 1 + k - ℓ) * Fintype.card (HlColl P₀ k ℓ) := by
  rw [Fintype.card_sigma, sum_congr rfl fun μ _ => card_mergeFiber hk hℓk μ, sum_const,
    card_univ, smul_eq_mul, mul_comm]

/-- **Claim 6.5**, first part, for `ℓ + 1 ≤ k`. -/
private lemma split_succ_mul_card_hlColl {P₀ : Part n} {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k) :
    (ℓ + 1) * Fintype.card (HlColl P₀ k (ℓ + 1))
      = (P₀.numBlocks 1 + k - ℓ) * Fintype.card (HlColl P₀ k ℓ) := by
  rw [← card_splitPairs, Fintype.card_congr (splitMergeEquiv hℓ hℓk),
    card_mergePairs hk (by omega)]

/-- **Claim 6.5**, second part, with the orbit written out. -/
private lemma split_card_hlColl (P₀ : Part n) (k ℓ : ℕ) :
    Fintype.card (HlColl P₀ k ℓ) = (splitProfile P₀.profile k ℓ).count ℓ *
      Fintype.card (ProfColl n (splitProfile P₀.profile k ℓ)) := by
  let e : HlColl P₀ k ℓ ≃ Σ P : ProfColl n (splitProfile P₀.profile k ℓ),
      {B : Finset (Fin n) // B ∈ P.1.parts ∧ B.card = ℓ} :=
    { toFun := fun μ => ⟨⟨μ.1.1, μ.2.1⟩, μ.1.2, μ.2.2⟩
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfib (P : ProfColl n (splitProfile P₀.profile k ℓ)) :
      Fintype.card {B : Finset (Fin n) // B ∈ P.1.parts ∧ B.card = ℓ}
        = (splitProfile P₀.profile k ℓ).count ℓ := by
    rw [← congrArg (Multiset.count ℓ) P.2, Part.count_profile, Part.numBlocks,
      ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun B => by rw [mem_filter])
  rw [Fintype.card_congr e, Fintype.card_sigma, sum_congr rfl fun P _ => hfib P, sum_const,
    card_univ, smul_eq_mul, mul_comm]

/-- **Claim 6.5**, first part, exact: `(ℓ + 1)|M_{ℓ+1}| = (s + k − ℓ)|M_ℓ|` for the highlighted
collections, where `s` is the number of singletons of `P₀`, so `s + k − ℓ` is the number of
non-highlighted singletons of `μ_ℓ`. -/
theorem succ_mul_card_hlColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) :
    (ℓ + 1) * Fintype.card (HlColl P₀ k (ℓ + 1))
      = (P₀.numBlocks 1 + k - ℓ) * Fintype.card (HlColl P₀ k ℓ) := by
  exact split_succ_mul_card_hlColl h.two_le hℓ (by omega)

/-- **Claim 6.5**, first part, at the top: `k |M_k| = (s + 1)|M_{k−1}|`. -/
theorem mul_card_orbit {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    k * Fintype.card (Orbit P₀) = (P₀.numBlocks 1 + 1) * Fintype.card (HlColl P₀ k (k - 1)) := by
  have hk := h.two_le
  have h1 := split_succ_mul_card_hlColl (P₀ := P₀) hk (ℓ := k - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),
    show P₀.numBlocks 1 + k - (k - 1) = P₀.numBlocks 1 + 1 by omega] at h1
  have hmem : k ∈ P₀.profile := by
    rw [← Multiset.count_pos, Part.count_profile, h.numBlocks_k]
    exact one_pos
  have hs : splitProfile P₀.profile k k = P₀.profile := by
    rw [splitProfile, Nat.sub_self, Multiset.replicate_zero, add_zero, add_comm,
      Multiset.singleton_add, Multiset.cons_erase hmem]
  have hc := split_card_hlColl P₀ k k
  rw [hs, Part.count_profile, h.numBlocks_k, one_mul] at hc
  rw [← h1, hc]

/-- **Claim 6.5**, second part, exact: `|M_ℓ| = b_ℓ |M◦_ℓ|`, where `b_ℓ` is the number of blocks
of size `ℓ` of `μ_ℓ`. -/
theorem card_hlColl (P₀ : Part n) (k ℓ : ℕ) :
    Fintype.card (HlColl P₀ k ℓ)
      = (splitProfile P₀.profile k ℓ).count ℓ * Fintype.card (UColl P₀ k ℓ) := by
  exact split_card_hlColl P₀ k ℓ

/-- **A hard partition exists**: for `2k² ≤ n`, one `k`-block, `⌊n/k²⌋` blocks of each size
`ℓ ∈ [2, k − 1]` and singletons elsewhere give `IsKDPart k m P₀` with `n ≤ 2k²m`. -/
theorem exists_isKDPart {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    ∃ (m : ℕ) (P₀ : Part n), IsKDPart k m P₀ ∧ n ≤ 2 * k ^ 2 * m := by
  set m := n / k ^ 2
  obtain ⟨T, hT⟩ : ∃ T, ∑ j ∈ Ico 2 k, j = T := ⟨_, rfl⟩
  have hk2 : 0 < k ^ 2 := by positivity
  have hmk : m * k ^ 2 ≤ n := Nat.div_mul_le_self n (k ^ 2)
  have hlt : n < m * k ^ 2 + k ^ 2 := Nat.lt_div_mul_add hk2
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hlt
    omega
  have hn2 : n ≤ 2 * k ^ 2 * m := by nlinarith
  have hT2 : T * 2 + k ≤ k * k := by
    have h1 : ∑ j ∈ Ico 2 k, j ≤ ∑ j ∈ range k, j :=
      sum_le_sum_of_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
    rw [hT] at h1
    have h2 := sum_range_id_mul_two k
    rw [Nat.mul_sub_one] at h2
    have h3 := Nat.le_mul_self k
    omega
  have hmain : k + m * T + m ≤ n := by
    have ha := Nat.mul_le_mul_left m hT2
    have hb := Nat.mul_le_mul_left m hk
    have he := Nat.mul_le_mul_left k hk
    nlinarith
  set r := n - (k + m * T)
  set L : Multiset ℕ :=
    {k} + (Ico 2 k).val.bind (fun j => Multiset.replicate m j) + Multiset.replicate r 1 with hL
  have hmemL : ∀ a ∈ L, a = k ∨ (2 ≤ a ∧ a < k) ∨ a = 1 := by
    intro a ha
    simp only [hL, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_bind,
      Multiset.mem_replicate, Finset.mem_val, Finset.mem_Ico] at ha
    rcases ha with (rfl | ⟨j, hj, _, rfl⟩) | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr rfl)
  have hcount : ∀ ℓ, L.count ℓ =
      (if ℓ = k then 1 else 0) + (if 2 ≤ ℓ ∧ ℓ < k then m else 0) + (if 1 = ℓ then r else 0) := by
    intro ℓ
    simp only [hL, Multiset.count_add, Multiset.count_singleton, Multiset.count_bind,
      Multiset.count_replicate, ← sum_eq_multiset_sum, sum_ite_eq', mem_Ico]
  obtain ⟨P, hP⟩ := prof_exists_part (n := n) L
    (fun a ha => by rcases hmemL a ha with h | h | h <;> omega)
    (by
      rw [hL, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_bind,
        Multiset.sum_replicate, smul_eq_mul, mul_one]
      simp only [Multiset.sum_replicate, smul_eq_mul, ← sum_eq_multiset_sum]
      rw [← mul_sum, hT]
      omega)
  refine ⟨m, P, ⟨hk, hmpos, ?_, fun B hB => ?_, fun ℓ hℓ => ?_⟩, hn2⟩
  · rw [← Part.count_profile, hP, hcount]
    split_ifs <;> omega
  · have hBL : B.card ∈ L := by
      rw [← hP]
      exact Multiset.mem_map_of_mem _ hB
    rcases hmemL _ hBL with h | h | h <;> omega
  · rw [mem_Icc] at hℓ
    rw [← Part.count_profile, hP, hcount]
    split_ifs <;> omega

/-! ## Strict inputs -/

/-- **The level sets of an input**: the partition of `[n]` into the classes of `x i = x j`. An
input agrees to exactly this partition [Bel26, Section 4.1]. -/
def levelPart (x : Fin n → ZMod q) : Part n :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker x) (fun i j => decEq (x i) (x j))

/-- **The strict inputs for the orbit of `P₀`** [Bel26, Definition 4.2]: `x` agrees to a partition
in the orbit of `P₀`, that is, its level sets have the block sizes of `P₀`. -/
def IsStrictFor (P₀ : Part n) (x : Fin n → ZMod q) : Prop := (levelPart x).profile = P₀.profile

instance (P₀ : Part n) : DecidablePred (IsStrictFor (q := q) P₀) := fun x => by
  unfold IsStrictFor; infer_instance

/-- **Exactly one `k`-subset of equal elements** [Bel26, Definition 4.8]: the inputs of
k-distinctness with a unique `k`-tuple. For `k = 2` this is `IsUniqueCollision`. -/
def IsUniqueKEqual (k : ℕ) (x : Fin n → ZMod q) : Prop := (univ.filter (IsKEqual k x)).card = 1

instance (k : ℕ) : DecidablePred (IsUniqueKEqual (n := n) (q := q) k) := fun x => by
  unfold IsUniqueKEqual; infer_instance

/-- Two indices lie in the same level set iff the input agrees on them. -/
theorem mem_part_levelPart (x : Fin n → ZMod q) (i j : Fin n) :
    j ∈ (levelPart x).part i ↔ x i = x j :=
  @Finpartition.mem_part_ofSetoid_iff_rel _ _ i _ (Setoid.ker x) (fun a b => decEq (x a) (x b)) j

/-- The strict inputs for a hard partition have exactly one `k`-subset of equal elements. -/
theorem IsStrictFor.isUniqueKEqual {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    {x : Fin n → ZMod q} (hx : IsStrictFor P₀ x) : IsUniqueKEqual k x := by
  have hle : ∀ B ∈ (levelPart x).parts, B.card ≤ k := by
    intro B hB
    have hB' : B.card ∈ P₀.profile := hx ▸ Multiset.mem_map_of_mem _ hB
    obtain ⟨C, hC, hCB⟩ := Multiset.mem_map.mp hB'
    exact hCB ▸ h.card_le C hC
  have heq : univ.filter (IsKEqual k x) = (levelPart x).parts.filter (fun B => B.card = k) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, IsKEqual]
    constructor
    · rintro ⟨hrc, hr⟩
      obtain ⟨i, hi⟩ : r.Nonempty := by
        rw [← card_pos, hrc]
        exact lt_of_lt_of_le two_pos h.two_le
      have hsub : r ⊆ (levelPart x).part i := fun j hj =>
        (mem_part_levelPart x i j).mpr (hr i hi j hj)
      have hpm : (levelPart x).part i ∈ (levelPart x).parts :=
        (levelPart x).part_mem.mpr (mem_univ i)
      have hri := eq_of_subset_of_card_le hsub (hrc ▸ hle _ hpm)
      exact ⟨hri ▸ hpm, hrc⟩
    · rintro ⟨hB, hrc⟩
      refine ⟨hrc, fun i hi j hj => ?_⟩
      rw [← (levelPart x).part_eq_of_mem hB hi] at hj
      exact (mem_part_levelPart x i j).mp hj
  rw [IsUniqueKEqual, heq, ← Part.numBlocks, ← Part.count_profile, hx,
    Part.count_profile, h.numBlocks_k]

/-- Partitions of `[n]` with the same block of each index are equal. -/
theorem Part.ext_of_part {P Q : Part n} (h : ∀ i, P.part i = Q.part i) : P = Q := by
  have key : ∀ (R : Part n) (B : Finset (Fin n)), B ∈ R.parts ↔ ∃ i, R.part i = B :=
    fun R B => ⟨fun hB => let ⟨i, _, hi⟩ := R.part_surjOn hB; ⟨i, hi⟩,
      fun ⟨i, hi⟩ => hi ▸ R.part_mem.mpr (mem_univ i)⟩
  ext B
  rw [key P, key Q]
  simp only [h]

/-- There are strict inputs when the alphabet has at least `n` symbols. -/
theorem card_isStrictFor_pos (P₀ : Part n) (hq : n ≤ q) :
    0 < (univ.filter (IsStrictFor (q := q) P₀)).card := by
  obtain ⟨g⟩ : Nonempty (P₀.parts ↪ ZMod q) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, ZMod.card]
    exact (P₀.card_parts_le_card.trans (card_univ.trans (Fintype.card_fin n)).le).trans hq)
  have hlev : levelPart (liftBlocks P₀ g) = P₀ := by
    refine Part.ext_of_part fun i => ?_
    ext j
    rw [mem_part_levelPart, liftBlocks, liftBlocks, g.injective.eq_iff, Subtype.mk.injEq,
      P₀.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i), eq_comm]
  exact card_pos.mpr ⟨liftBlocks P₀ g, mem_filter.mpr ⟨mem_univ _, by rw [IsStrictFor, hlev]⟩⟩

/-! ## A hard partition -/

end QuantumQueryProblems.KDistinctness.Lower
