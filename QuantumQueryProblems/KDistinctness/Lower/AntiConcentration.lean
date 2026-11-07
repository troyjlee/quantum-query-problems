import QuantumQueryProblems.KDistinctness.Lower.Orbit
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Anti-concentration with singletons

[Bel26, Section 5.2, Theorem 5.4]. Finding `k` equal elements in the orbit of a partition `P₀`
with many singletons and bounded blocks. The knowledge system is that of [Bel26, Section 4.3]:
`S ∈ L⁺_μ` iff `S` meets some block of `μ` in at least `k` elements (`kKnow k part`). The valid
outputs are the `k`-subsets of a block (`KEqualOut k part`).

**Theorem 5.4** (`antiConc_singletons`). If every block of `P₀` has at most `b` elements, `P₀` has
at least `s` singletons and `t + k ≤ s`, then `Υ⁻X≤t` is `γ`-anti-concentrated with

    γ² = k · 2^b · n^{k−1} / C(s − t, k).

This is local alterations (`local_alterations`) with:
* `K = C(s − t, k)` labels: the `k`-sets `D` of singletons with value `0`;
* local constant `C = k`: identity (5.10) writes `β⁻[μ, τ]` as `∑_{J ≠ ρ} c_J β⁻[μ_J, τ_J]` with
  `c_J = ±1/C(k, |J ∩ D|)`, and `∑_{J ≠ ρ} c_J² = ∑_{i=1}^{k} C(k,i)²/C(k,i)² = k`;
* multiplicity `K' ≤ 2^b n^{k−1}`: from `(μ_J, τ_J)` the set `D` is fixed by at most `2^b` choices
  inside the block of `ρ ∩ J` and at most `n^{k−1}` choices of singletons.

[Bel26] states `γ = O(1/√n)` for `t ≤ cn/2`, `s ≥ cn` and blocks of size `O(1)`: here
`C(s − t, k) ≥ (s/(2k))^k`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **The knowledge system of finding `k` equal elements** [Bel26, Section 4.3]: `S ∈ L⁺_μ` iff
`S` meets some block of `part μ` in at least `k` elements. -/
def kKnow (k : ℕ) (part : M → Part n) : M → Set (Finset (Fin n)) :=
  fun μ => {S | ∃ B ∈ (part μ).parts, k ≤ (B ∩ S).card}

/-- For `k ≥ 1` it is a knowledge system [Bel26, Definition 3.16]. -/
theorem isKnowledgeSystem_kKnow {k : ℕ} (hk : 1 ≤ k) (part : M → Part n) :
    IsKnowledgeSystem (kKnow k part) := by
  refine ⟨fun μ h => ?_, fun μ S T hST hS => ?_⟩
  · obtain ⟨B, -, hB⟩ := h
    rw [inter_empty, card_empty] at hB
    omega
  · obtain ⟨B, hB, hBS⟩ := hS
    exact ⟨B, hB, hBS.trans (card_le_card (inter_subset_inter_left hST))⟩

/-! ## Permuting a partition -/

/-- A permutation of `[n]` acting on the subsets of `[n]`, as an order isomorphism. -/
private def permIso (π : Equiv.Perm (Fin n)) : Finset (Fin n) ≃o Finset (Fin n) :=
  (Equiv.finsetCongr π).toOrderIso (fun _ _ h => by simpa using h)
    (fun _ _ h => by simpa [Equiv.finsetCongr_symm] using h)

private lemma permIso_apply (π : Equiv.Perm (Fin n)) (C : Finset (Fin n)) :
    permIso π C = C.map π.toEmbedding := rfl

/-- The image `π(P)` of a partition under a permutation of `[n]`. -/
private def permPart (π : Equiv.Perm (Fin n)) (P : Part n) : Part n :=
  (P.map (permIso π)).copy (by simp [permIso_apply])

private lemma mem_permPart_parts {π : Equiv.Perm (Fin n)} {P : Part n} {B : Finset (Fin n)} :
    B ∈ (permPart π P).parts ↔ ∃ C ∈ P.parts, C.map π.toEmbedding = B := by
  simp only [permPart, Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]
  rfl

private lemma map_mem_permPart_parts (π : Equiv.Perm (Fin n)) {P : Part n} {C : Finset (Fin n)}
    (hC : C ∈ P.parts) : C.map π.toEmbedding ∈ (permPart π P).parts :=
  mem_permPart_parts.2 ⟨C, hC, rfl⟩

private lemma profile_permPart (π : Equiv.Perm (Fin n)) (P : Part n) :
    (permPart π P).profile = P.profile := by
  simp only [Part.profile, permPart, Finpartition.copy_parts, Finpartition.parts_map,
    Finset.map_val, Multiset.map_map]
  congr 1
  funext C
  simp [permIso_apply]

private lemma permPart_one (P : Part n) : permPart 1 P = P := by
  ext B
  rw [mem_permPart_parts]
  constructor
  · rintro ⟨C, hC, rfl⟩
    convert hC
    ext z
    simp [Equiv.Perm.one_def]
  · intro hB
    exact ⟨B, hB, by ext z; simp [Equiv.Perm.one_def]⟩

private lemma permPart_permPart {π : Equiv.Perm (Fin n)} (hπ : ∀ z, π (π z) = z) (P : Part n) :
    permPart π (permPart π P) = P := by
  ext B
  simp only [mem_permPart_parts]
  constructor
  · rintro ⟨C, ⟨C', hC', rfl⟩, rfl⟩
    rw [Finset.map_map]
    convert hC'
    ext z
    simp [hπ]
  · intro hB
    refine ⟨B.map π.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
    rw [Finset.map_map]
    ext z
    simp [hπ]

private lemma singleton_mem_permPart {π : Equiv.Perm (Fin n)} (hπ : ∀ z, π (π z) = z)
    {P : Part n} (e : Fin n) : {e} ∈ (permPart π P).parts ↔ {π e} ∈ P.parts := by
  rw [mem_permPart_parts]
  constructor
  · rintro ⟨C, hC, hCe⟩
    have : C = {π e} := by
      rw [← Finset.map_injective π.toEmbedding |>.eq_iff, hCe]
      simp [hπ]
    exact this ▸ hC
  · intro h
    exact ⟨_, h, by simp [hπ]⟩

/-! ## Swapping two disjoint sets of the same size -/

open Classical in
/-- The involution exchanging `X` and `Y` along a bijection, fixing everything else. -/
private noncomputable def swapFun (X Y : Finset (Fin n)) : Fin n → Fin n :=
  if h : X.card = Y.card then
    let e : X ≃ Y := Fintype.equivOfCardEq (by simpa using h)
    fun z => if hz : z ∈ X then (e ⟨z, hz⟩ : Fin n)
      else if hz' : z ∈ Y then (e.symm ⟨z, hz'⟩ : Fin n) else z
  else id

private lemma swapFun_involutive (X Y : Finset (Fin n)) (hXY : Disjoint X Y) :
    Function.Involutive (swapFun X Y) := by
  intro z
  unfold swapFun
  split_ifs with h
  · simp only
    by_cases hz : z ∈ X
    · have hy := (Fintype.equivOfCardEq (α := X) (β := Y) (by simpa using h) ⟨z, hz⟩).2
      have hyX : ((Fintype.equivOfCardEq (α := X) (β := Y) (by simpa using h) ⟨z, hz⟩ : Y) :
          Fin n) ∉ X := fun h' => Finset.disjoint_left.1 hXY h' hy
      simp [hz, hyX, hy]
    · by_cases hz' : z ∈ Y
      · have hx := ((Fintype.equivOfCardEq (α := X) (β := Y) (by simpa using h)).symm
          ⟨z, hz'⟩).2
        simp [hz, hz', hx]
      · simp [hz, hz']
  · rfl

open Classical in
/-- **The swap of `X` and `Y`**: for disjoint `X`, `Y` of the same size, an involution of `[n]`
exchanging them and fixing the other indices. -/
private noncomputable def swapPerm (X Y : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if h : Disjoint X Y then (swapFun_involutive X Y h).toPerm _ else 1

private lemma swapPerm_swapPerm (X Y : Finset (Fin n)) (z : Fin n) :
    swapPerm X Y (swapPerm X Y z) = z := by
  unfold swapPerm
  split_ifs with h
  · exact swapFun_involutive X Y h z
  · rfl

private lemma swapPerm_mem_left {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hc : X.card = Y.card) {z : Fin n} (hz : z ∈ X) : swapPerm X Y z ∈ Y := by
  simp only [swapPerm, hXY, dite_true, Function.Involutive.coe_toPerm, swapFun, hc, hz]
  simp

private lemma swapPerm_mem_right {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hc : X.card = Y.card) {z : Fin n} (hz : z ∈ Y) : swapPerm X Y z ∈ X := by
  have hzX : z ∉ X := fun h => Finset.disjoint_left.1 hXY h hz
  simp only [swapPerm, hXY, dite_true, Function.Involutive.coe_toPerm, swapFun, hc, hz, hzX]
  simp

private lemma swapPerm_of_notMem {X Y : Finset (Fin n)} {z : Fin n} (hX : z ∉ X) (hY : z ∉ Y) :
    swapPerm X Y z = z := by
  unfold swapPerm
  split_ifs with h
  · simp only [Function.Involutive.coe_toPerm, swapFun]
    split_ifs <;> simp [hX, hY]
  · rfl

/-! ## The coefficients `β⁻[μ, τ]` -/

/-- `σ ∈ S⁻[P, w]`: on every block `B` of `P`, the sum of `σ` is the value of `w` on `B`, and `σ`
has fewer than `k` nonzero entries in `B`. -/
private def kMem (P : Part n) (k : ℕ) (w σ : Fin n → ZMod q) : Prop :=
  ∀ B ∈ P.parts, (∀ i ∈ B, ∑ j ∈ B, σ j = w i) ∧ (B ∩ zsupp σ).card < k

private instance (P : Part n) (k : ℕ) (w : Fin n → ZMod q) : DecidablePred (kMem P k w) :=
  fun σ => by unfold kMem; infer_instance

/-- **The coefficient** `β⁻[μ, τ] = ∑_{σ ∈ S⁻[μ, τ]} α_σ`, with `τ` encoded by its lift `w`. -/
private noncomputable def kcoef (P₀ : Part n) (k : ℕ) (α : (Fin n → ZMod q) → ℂ)
    (a : Orbit P₀ × (Fin n → ZMod q)) : ℂ :=
  ∑ σ ∈ univ.filter (kMem a.1.1 k a.2), α σ

open Classical in
private lemma foldSq_eq_sum_lift (P : Part n) (F : Set (Finset (Fin n)))
    (α : (Fin n → ZMod q) → ℂ) :
    foldSq P F α = ∑ w : Fin n → ZMod q, Complex.normSq
      (∑ σ ∈ univ.filter (fun σ => liftBlocks P (blockSum P σ) = w ∧ zsupp σ ∈ F), α σ) := by
  set f : (Fin n → ZMod q) → ℝ := fun w => Complex.normSq
      (∑ σ ∈ univ.filter (fun σ => liftBlocks P (blockSum P σ) = w ∧ zsupp σ ∈ F), α σ)
    with hf
  have himg : ∑ w ∈ univ.image (liftBlocks P), f w = ∑ w, f w := by
    refine sum_subset (subset_univ _) fun w _ hw => ?_
    rw [hf]
    simp only
    rw [sum_eq_zero, map_zero]
    intro σ hσ
    exact absurd (mem_image.mpr ⟨_, mem_univ _, (mem_filter.mp hσ).2.1⟩) hw
  rw [← himg, sum_image fun x _ y _ h => liftBlocks_injective P h]
  unfold foldSq
  refine sum_congr rfl fun τ _ => ?_
  rw [hf]
  simp only [(liftBlocks_injective P).eq_iff]

private lemma liftBlocks_blockSum_eq_iff (P : Part n) (σ w : Fin n → ZMod q) :
    liftBlocks P (blockSum P σ) = w ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∑ j ∈ B, σ j = w i := by
  constructor
  · rintro rfl B hB i hi
    simp only [liftBlocks, blockSum]
    rw [P.part_eq_of_mem hB hi]
  · intro h
    funext i
    exact h _ (P.part_mem.2 (mem_univ i)) i (P.mem_part_self.2 (mem_univ i))

private lemma foldSq_eq_sum_kcoef (P₀ : Part n) (k : ℕ) (α : (Fin n → ZMod q) → ℂ)
    (μ : Orbit P₀) :
    foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ α
      = ∑ w, Complex.normSq (kcoef P₀ k α (μ, w)) := by
  rw [foldSq_eq_sum_lift]
  refine sum_congr rfl fun w _ => ?_
  unfold kcoef
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, kKnow, Set.mem_ofPred_eq,
    liftBlocks_blockSum_eq_iff, kMem, not_exists, not_and, not_le]
  constructor
  · rintro ⟨h1, h2⟩ B hB
    exact ⟨h1 B hB, h2 B hB⟩
  · intro h
    exact ⟨fun B hB => (h B hB).1, fun B hB => (h B hB).2⟩

/-! ## The strings of an alteration -/

private lemma kMem_permPart_iff {π : Equiv.Perm (Fin n)} (hπ : ∀ z, π (π z) = z) (P : Part n)
    (k : ℕ) (w σ : Fin n → ZMod q) :
    kMem (permPart π P) k (fun i => w (π i)) σ ↔
      ∀ C ∈ P.parts, (∀ c ∈ C, ∑ j ∈ C.map π.toEmbedding, σ j = w c) ∧
        (C.map π.toEmbedding ∩ zsupp σ).card < k := by
  unfold kMem
  constructor
  · intro h C hC
    obtain ⟨h1, h2⟩ := h _ (map_mem_permPart_parts π hC)
    refine ⟨fun c hc => ?_, h2⟩
    have := h1 (π c) (mem_map_of_mem _ hc)
    simpa [hπ] using this
  · intro h B hB
    obtain ⟨C, hC, rfl⟩ := mem_permPart_parts.1 hB
    obtain ⟨h1, h2⟩ := h C hC
    refine ⟨fun i hi => ?_, h2⟩
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hi
    simpa [hπ] using h1 c hc

/-- The blocks of `P` around `A` and the singletons `D`. -/
private lemma block_cases {P : Part n} {A D C : Finset (Fin n)} (hA : A ∈ P.parts)
    (hD : ∀ d ∈ D, {d} ∈ P.parts) (hC : C ∈ P.parts) :
    C = A ∨ (∃ d ∈ D, C = {d}) ∨ Disjoint C (A ∪ D) := by
  by_cases h1 : Disjoint C A
  · by_cases h2 : Disjoint C D
    · exact Or.inr (Or.inr (disjoint_union_right.2 ⟨h1, h2⟩))
    · obtain ⟨d, hdC, hdD⟩ := not_disjoint_iff.1 h2
      exact Or.inr (Or.inl ⟨d, hdD, P.eq_of_mem_parts hC (hD d hdD) hdC (mem_singleton_self d)⟩)
  · obtain ⟨a, haC, haA⟩ := not_disjoint_iff.1 h1
    exact Or.inl (P.eq_of_mem_parts hC hA haC haA)

/-- A block of size at least `2` is disjoint from the singletons. -/
private lemma disjoint_of_singletons {P : Part n} {A D : Finset (Fin n)} (hA : A ∈ P.parts)
    (hA2 : 2 ≤ A.card) (hD : ∀ d ∈ D, {d} ∈ P.parts) : Disjoint A D := by
  rw [disjoint_right]
  intro d hd hdA
  have := P.eq_of_mem_parts (hD d hd) hA (mem_singleton_self d) hdA
  rw [← this, card_singleton] at hA2
  omega

/-- The conditions shared by all alterations: the blocks away from `A ∪ D`, and the merged
block `A ∪ D` with the values of `A`. -/
private def kBase (P : Part n) (k : ℕ) (w : Fin n → ZMod q) (A D : Finset (Fin n))
    (σ : Fin n → ZMod q) : Prop :=
  (∀ C ∈ P.parts, Disjoint C (A ∪ D) → (∀ i ∈ C, ∑ j ∈ C, σ j = w i) ∧ (C ∩ zsupp σ).card < k)
    ∧ (∀ a ∈ A, ∑ j ∈ A ∪ D, σ j = w a) ∧ ((A ∪ D) ∩ zsupp σ).card < k

private instance (P : Part n) (k : ℕ) (w : Fin n → ZMod q) (A D : Finset (Fin n)) :
    DecidablePred (kBase P k w A D) :=
  fun σ => by unfold kBase; infer_instance

/-- **The strings of an alteration**: swapping `X ⊆ A` with `Y ⊆ D`, `σ ∈ S⁻[μ_J, τ_J]` iff `σ`
satisfies the shared conditions and vanishes on the swapped singletons. -/
private lemma kMem_swap_iff {P : Part n} {k : ℕ} {w σ : Fin n → ZMod q}
    {A D X Y : Finset (Fin n)} (hk : 2 ≤ k) (hA : A ∈ P.parts) (hA2 : 2 ≤ A.card)
    (hD : ∀ d ∈ D, {d} ∈ P.parts) (hwD : ∀ d ∈ D, w d = 0) (hX : X ⊆ A) (hY : Y ⊆ D)
    (hc : X.card = Y.card) :
    kMem (permPart (swapPerm X Y) P) k (fun i => w (swapPerm X Y i)) σ ↔
      kBase P k w A D σ ∧ ∀ d ∈ D, σ (swapPerm X Y d) = 0 := by
  set π := swapPerm X Y with hπdef
  have hπ : ∀ z, π (π z) = z := swapPerm_swapPerm X Y
  have hAD : Disjoint A D := disjoint_of_singletons hA hA2 hD
  have hXY : Disjoint X Y := disjoint_of_subset_left hX (disjoint_of_subset_right hY hAD)
  have hfix : ∀ z, z ∉ A ∪ D → π z = z := fun z hz =>
    swapPerm_of_notMem (fun h => hz (mem_union_left _ (hX h)))
      (fun h => hz (mem_union_right _ (hY h)))
  have hmapC : ∀ C : Finset (Fin n), Disjoint C (A ∪ D) → C.map π.toEmbedding = C := by
    intro C hC
    ext z
    simp only [mem_map_equiv]
    have hπs : π.symm z = π z := by rw [Equiv.symm_apply_eq, hπ]
    rw [hπs]
    by_cases hz : z ∈ A ∪ D
    · have hzC : z ∉ C := fun h => disjoint_left.1 hC h hz
      have hπz : π z ∈ A ∪ D := by
        by_cases hzX : z ∈ X
        · exact mem_union_right _ (hY (swapPerm_mem_left hXY hc hzX))
        · by_cases hzY : z ∈ Y
          · exact mem_union_left _ (hX (swapPerm_mem_right hXY hc hzY))
          · rw [swapPerm_of_notMem hzX hzY]; exact hz
      exact iff_of_false (fun h => disjoint_left.1 hC h hπz) hzC
    · rw [hfix z hz]
  have hmapAD : (A ∪ D).map π.toEmbedding = A ∪ D := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_map])
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    simp only [Equiv.coe_toEmbedding]
    by_cases hyX : y ∈ X
    · exact mem_union_right _ (hY (swapPerm_mem_left hXY hc hyX))
    · by_cases hyY : y ∈ Y
      · exact mem_union_left _ (hX (swapPerm_mem_right hXY hc hyY))
      · rw [swapPerm_of_notMem hyX hyY]; exact hy
  have hsplit : A ∪ D = A.map π.toEmbedding ∪ D.map π.toEmbedding := by
    rw [← map_union, hmapAD]
  have hdisjmap : Disjoint (A.map π.toEmbedding) (D.map π.toEmbedding) :=
    disjoint_map _ |>.2 hAD
  rw [kMem_permPart_iff hπ]
  have hDsum : (∀ d ∈ D, σ (π d) = 0) → ∑ j ∈ D.map π.toEmbedding, σ j = 0 := fun h => by
    rw [sum_map]; exact sum_eq_zero h
  have hDsupp : (∀ d ∈ D, σ (π d) = 0) → D.map π.toEmbedding ∩ zsupp σ = ∅ := fun h => by
    ext z
    simp only [mem_inter, mem_map, Equiv.coe_toEmbedding, zsupp, mem_filter, mem_univ,
      true_and, notMem_empty, iff_false, not_and, not_not]
    rintro ⟨d, hd, rfl⟩
    exact h d hd
  constructor
  · intro h
    have hD0 : ∀ d ∈ D, σ (π d) = 0 := by
      intro d hd
      have := (h {d} (hD d hd)).1 d (mem_singleton_self d)
      simpa [hwD d hd] using this
    refine ⟨⟨fun C hC hdisj => ?_, fun a ha => ?_, ?_⟩, hD0⟩
    · have := h C hC
      rwa [hmapC C hdisj] at this
    · rw [hsplit, sum_union hdisjmap, hDsum hD0, add_zero]
      exact (h A hA).1 a ha
    · rw [hsplit, union_inter_distrib_right, hDsupp hD0, union_empty]
      exact (h A hA).2
  · rintro ⟨⟨h1, h2, h3⟩, hD0⟩ C hC
    rcases block_cases hA hD hC with rfl | ⟨d, hd, rfl⟩ | hdisj
    · refine ⟨fun a ha => ?_, ?_⟩
      · have := h2 a ha
        rwa [hsplit, sum_union hdisjmap, hDsum hD0, add_zero] at this
      · have := h3
        rwa [hsplit, union_inter_distrib_right, hDsupp hD0, union_empty] at this
    · refine ⟨fun c hc => ?_, ?_⟩
      · rw [mem_singleton] at hc
        subst hc
        simp [hD0 c hd, hwD c hd]
      · calc ((({d} : Finset (Fin n)).map π.toEmbedding) ∩ zsupp σ).card
            ≤ (({d} : Finset (Fin n)).map π.toEmbedding).card := card_le_card inter_subset_left
          _ = 1 := by simp
          _ < k := by omega
    · rw [hmapC C hdisj]
      exact h1 C hC hdisj

/-- Vanishing on the swapped singletons, in terms of the support. -/
private lemma forall_swap_eq_zero_iff {A D X Y : Finset (Fin n)} (hAD : Disjoint A D)
    (hX : X ⊆ A) (hY : Y ⊆ D) (hc : X.card = Y.card) (σ : Fin n → ZMod q) :
    (∀ d ∈ D, σ (swapPerm X Y d) = 0) ↔ Disjoint X (zsupp σ) ∧ zsupp σ ∩ D ⊆ Y := by
  have hXY : Disjoint X Y := disjoint_of_subset_left hX (disjoint_of_subset_right hY hAD)
  have hXD : Disjoint X D := disjoint_of_subset_left hX hAD
  simp only [disjoint_left, subset_iff, mem_inter, zsupp, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun x hx hσ => hσ ?_, fun e ⟨hσ, he⟩ => ?_⟩
    · have := h _ (hY (swapPerm_mem_left hXY hc hx))
      rwa [swapPerm_swapPerm] at this
    · by_contra heY
      have heX : e ∉ X := fun h' => disjoint_left.1 hXD h' he
      have := h e he
      rw [swapPerm_of_notMem heX heY] at this
      exact hσ this
  · rintro ⟨h1, h2⟩ d hd
    by_cases hdY : d ∈ Y
    · by_contra hσ
      exact h1 (swapPerm_mem_right hXY hc hdY) hσ
    · have hdX : d ∉ X := fun h' => disjoint_left.1 hXD h' hd
      rw [swapPerm_of_notMem hdX hdY]
      by_contra hσ
      exact hdY (h2 ⟨hσ, hd⟩)

/-- The alternating sum `∑_i (−1)^i C(m, i − ℓ₂)` over `i ≥ ℓ₂` vanishes for `m ≥ 1`. -/
private lemma sum_neg_one_pow_ite_choose (k l₂ m : ℕ) (hm : 1 ≤ m) (hk : l₂ + m ≤ k) :
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (if l₂ ≤ i then (m.choose (i - l₂) : ℝ) else 0) = 0 := by
  rw [← sum_range_add_sum_Ico _ (by omega : l₂ ≤ k + 1), sum_Ico_eq_sum_range]
  have h1 : ∑ i ∈ range l₂, (-1 : ℝ) ^ i * (if l₂ ≤ i then (m.choose (i - l₂) : ℝ) else 0)
      = 0 := sum_eq_zero fun i hi => by
    rw [mem_range] at hi
    simp [show ¬ l₂ ≤ i by omega]
  rw [h1, zero_add]
  have h2 : ∀ j ∈ range (k + 1 - l₂), (-1 : ℝ) ^ (l₂ + j)
      * (if l₂ ≤ l₂ + j then (m.choose (l₂ + j - l₂) : ℝ) else 0)
      = (-1) ^ l₂ * ((-1) ^ j * (m.choose j : ℝ)) := fun j _ => by
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left, pow_add]
    ring
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 : k + 1 - l₂ = (m + 1) + (k - l₂ - m) := by omega
  rw [h3, sum_range_add]
  have h4 : ∑ x ∈ range (k - l₂ - m), (-1 : ℝ) ^ (m + 1 + x) * (m.choose (m + 1 + x) : ℝ) = 0 :=
    sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have h5 : ∑ i ∈ range (m + 1), ((-1 : ℤ) ^ i * (m.choose i : ℤ)) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have h6 : ∑ i ∈ range (m + 1), ((-1 : ℝ) ^ i * (m.choose i : ℝ)) = 0 := by
    exact_mod_cast h5
  rw [h4, h6, add_zero, mul_zero]

/-- **The binomial identity behind (5.10)** [Bel26, p. 34]: for `ℓ₁ + ℓ₂ < k`,
`∑_i (−1)^i C(k−ℓ₁, i) C(k−ℓ₂, i−ℓ₂) / C(k, i) = 0`. -/
private lemma sum_alt_choose (k l₁ l₂ : ℕ) (h : l₁ + l₂ < k) :
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i / (k.choose i : ℝ) *
      (((k - l₁).choose i : ℝ) * (if l₂ ≤ i then ((k - l₂).choose (i - l₂) : ℝ) else 0)) = 0 := by
  set m := k - l₁ - l₂ with hm
  have hterm : ∀ i ∈ range (k + 1), (-1 : ℝ) ^ i / (k.choose i : ℝ) *
      (((k - l₁).choose i : ℝ) * (if l₂ ≤ i then ((k - l₂).choose (i - l₂) : ℝ) else 0))
      = ((k - l₁).factorial * (k - l₂).factorial / (k.factorial * m.factorial) : ℝ)
        * ((-1) ^ i * if l₂ ≤ i then (m.choose (i - l₂) : ℝ) else 0) := by
    intro i hi
    rw [mem_range] at hi
    split_ifs with hl
    · by_cases hia : i ≤ k - l₁
      · rw [Nat.cast_choose ℝ (by omega : i ≤ k), Nat.cast_choose ℝ hia,
          Nat.cast_choose ℝ (by omega : i - l₂ ≤ k - l₂), Nat.cast_choose ℝ (by omega : i - l₂ ≤ m)]
        have e1 : k - l₁ - i = m - (i - l₂) := by omega
        have e2 : k - l₂ - (i - l₂) = k - i := by omega
        rw [e1, e2]
        field_simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k - l₁ < i),
          Nat.choose_eq_zero_of_lt (by omega : m < i - l₂)]
        simp
    · simp
  rw [sum_congr rfl hterm, ← mul_sum, sum_neg_one_pow_ite_choose k l₂ m (by omega) (by omega),
    mul_zero]

private lemma card_filter_powersetCard_disjoint (ρ C : Finset (Fin n)) (i : ℕ) :
    ((ρ.powersetCard i).filter (fun X => Disjoint X C)).card
      = (ρ.card - (C ∩ ρ).card).choose i := by
  have : (ρ.powersetCard i).filter (fun X => Disjoint X C) = (ρ \ C).powersetCard i := by
    ext X
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  rw [this, card_powersetCard, card_sdiff]

private lemma card_filter_powersetCard_superset (D C : Finset (Fin n)) (i : ℕ) :
    ((D.powersetCard i).filter (fun Y => C ∩ D ⊆ Y)).card
      = if (C ∩ D).card ≤ i then (D.card - (C ∩ D).card).choose (i - (C ∩ D).card) else 0 := by
  split_ifs with hl
  · rw [show D.card - (C ∩ D).card = (D \ C).card from card_sdiff.symm, ← card_powersetCard]
    refine card_nbij' (fun Y => Y \ C) (fun Y' => Y' ∪ (C ∩ D)) ?_ ?_ ?_ ?_
    · intro Y hY
      simp only [mem_coe, mem_filter, mem_powersetCard] at hY ⊢
      refine ⟨sdiff_subset_sdiff hY.1.1 le_rfl, ?_⟩
      have hCY : C ∩ Y = C ∩ D :=
        le_antisymm (inter_subset_inter_left hY.1.1) (subset_inter inter_subset_left hY.2)
      rw [card_sdiff, hCY, hY.1.2]
    · intro Y' hY'
      simp only [mem_coe, mem_filter, mem_powersetCard] at hY' ⊢
      have hdisj : Disjoint Y' (C ∩ D) :=
        disjoint_of_subset_left hY'.1 (disjoint_of_subset_right inter_subset_left sdiff_disjoint)
      refine ⟨⟨union_subset (hY'.1.trans sdiff_subset) inter_subset_right, ?_⟩,
        subset_union_right⟩
      rw [card_union_of_disjoint hdisj, hY'.2]
      omega
    · intro Y hY
      simp only [mem_coe, mem_filter, mem_powersetCard] at hY
      ext z
      have h1 := @hY.1.1 z
      have h2 := @hY.2 z
      simp only [mem_union, mem_sdiff, mem_inter] at h2 ⊢
      tauto
    · intro Y' hY'
      simp only [mem_coe, mem_powersetCard] at hY'
      ext z
      have h1 := @hY'.1 z
      simp only [mem_union, mem_sdiff, mem_inter] at h1 ⊢
      tauto
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro Y hY hsub
    rw [mem_powersetCard] at hY
    exact hl (hY.2 ▸ card_le_card hsub)

/-- **The counting identity behind (5.10)**: for disjoint `k`-sets `ρ`, `D` and a set `C`
meeting `ρ ∪ D` in fewer than `k` elements, the swaps `(X, Y)` with `C ⊆ (ρ \ X) ∪ Y`, weighted
by `(−1)^i / C(k, i)` with `i = |X| = |Y|`, sum to zero. -/
private lemma comb_identity {ρ D C : Finset (Fin n)} {k : ℕ} (hρ : ρ.card = k) (hD : D.card = k)
    (hdisj : Disjoint ρ D) (hC : (C ∩ (ρ ∪ D)).card < k) :
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i / (k.choose i : ℝ) *
      (((ρ.powersetCard i ×ˢ D.powersetCard i).filter
        (fun XY => Disjoint XY.1 C ∧ C ∩ D ⊆ XY.2)).card : ℝ) = 0 := by
  have hl : (C ∩ ρ).card + (C ∩ D).card < k := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hdisj)), ← inter_union_distrib_left]
    exact hC
  rw [← sum_alt_choose k _ _ hl]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_product (p := fun X => Disjoint X C) (q := fun Y => C ∩ D ⊆ Y), card_product,
    card_filter_powersetCard_disjoint, card_filter_powersetCard_superset, hρ, hD]
  push_cast
  split_ifs <;> simp

/-! ## Identity (5.10) and the local inequality -/

/-- The swaps `(X, Y)` of `i`-subsets `X ⊆ ρ` and `Y ⊆ D`. -/
private abbrev swapPairs (ρ D : Finset (Fin n)) (i : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  ρ.powersetCard i ×ˢ D.powersetCard i

/-- `β⁻[μ_J, τ_J]` for the swap `XY`, at the level of partitions. -/
private noncomputable def swapCoef (P : Part n) (k : ℕ) (w : Fin n → ZMod q)
    (α : (Fin n → ZMod q) → ℂ) (XY : Finset (Fin n) × Finset (Fin n)) : ℂ :=
  ∑ σ ∈ univ.filter
    (kMem (permPart (swapPerm XY.1 XY.2) P) k (fun i => w (swapPerm XY.1 XY.2 i))), α σ

/-- **Identity (5.10)** [Bel26, proof of Theorem 5.4]:
`∑_i ((−1)^i / C(k, i)) ∑_{|J ∩ D| = i} β⁻[μ_J, τ_J] = 0`, with `J = (ρ \ X) ∪ Y`. -/
private lemma sum_swapCoef_eq_zero {P : Part n} {k : ℕ} {w : Fin n → ZMod q}
    (α : (Fin n → ZMod q) → ℂ) {A ρ D : Finset (Fin n)} (hk : 2 ≤ k) (hA : A ∈ P.parts)
    (hρA : ρ ⊆ A) (hρ : ρ.card = k) (hD : ∀ d ∈ D, {d} ∈ P.parts) (hwD : ∀ d ∈ D, w d = 0)
    (hDk : D.card = k) :
    ∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
      ∑ XY ∈ swapPairs ρ D i, swapCoef P k w α XY = 0 := by
  have hA2 : 2 ≤ A.card := hk.trans (hρ ▸ card_le_card hρA)
  have hAD := disjoint_of_singletons hA hA2 hD
  have hρD : Disjoint ρ D := disjoint_of_subset_left hρA hAD
  have hcoef : ∀ i, ∀ XY ∈ swapPairs ρ D i, swapCoef P k w α XY
      = ∑ σ, if kBase P k w A D σ ∧ (Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2)
        then α σ else 0 := by
    intro i XY hXY
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hXY
    have hc : XY.1.card = XY.2.card := hXY.1.2.trans hXY.2.2.symm
    unfold swapCoef
    rw [sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    simp only [kMem_swap_iff hk hA hA2 hD hwD (hXY.1.1.trans hρA) hXY.2.1 hc,
      forall_swap_eq_zero_iff hAD (hXY.1.1.trans hρA) hXY.2.1 hc]
  have hσ : ∀ σ : Fin n → ZMod q, ∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
      ∑ XY ∈ swapPairs ρ D i, (if kBase P k w A D σ ∧
        (Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2) then α σ else 0) = 0 := by
    intro σ
    by_cases hb : kBase P k w A D σ
    · simp only [hb, true_and]
      have hC : (zsupp σ ∩ (ρ ∪ D)).card < k := by
        refine lt_of_le_of_lt (card_le_card ?_) hb.2.2
        rw [inter_comm]
        exact inter_subset_inter_right (union_subset_union hρA le_rfl)
      have h := comb_identity hρ hDk hρD hC
      have h' : ∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
          ((((ρ.powersetCard i ×ˢ D.powersetCard i).filter
            (fun XY => Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2)).card : ℂ)) = 0 := by
        exact_mod_cast h
      simp_rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc _ = (∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
            ((((ρ.powersetCard i ×ˢ D.powersetCard i).filter
              (fun XY => Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2)).card : ℂ))) * α σ := by
            rw [sum_mul]
            exact sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h', zero_mul]
    · simp [hb]
  calc _ = ∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
        ∑ XY ∈ swapPairs ρ D i, ∑ σ, (if kBase P k w A D σ ∧
          (Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2) then α σ else 0) :=
        sum_congr rfl fun i _ => by rw [sum_congr rfl (hcoef i)]
    _ = ∑ σ, ∑ i ∈ range (k + 1), ((-1 : ℂ) ^ i / (k.choose i : ℂ)) *
        ∑ XY ∈ swapPairs ρ D i, (if kBase P k w A D σ ∧
          (Disjoint XY.1 (zsupp σ) ∧ zsupp σ ∩ D ⊆ XY.2) then α σ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm, mul_sum]
    _ = 0 := sum_eq_zero fun σ _ => hσ σ

private lemma swapPerm_empty : swapPerm (∅ : Finset (Fin n)) ∅ = 1 :=
  Equiv.ext fun z => swapPerm_of_notMem (notMem_empty z) (notMem_empty z)

private lemma swapCoef_empty (P : Part n) (k : ℕ) (w : Fin n → ZMod q)
    (α : (Fin n → ZMod q) → ℂ) :
    swapCoef P k w α (∅, ∅) = ∑ σ ∈ univ.filter (kMem P k w), α σ := by
  simp only [swapCoef, swapPerm_empty, permPart_one, Equiv.Perm.coe_one, id_eq]

/-- The nontrivial swaps: `1 ≤ |X| = |Y| ≤ k`. -/
private abbrev swapSet (ρ D : Finset (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (range k).biUnion fun i => swapPairs ρ D (i + 1)

private lemma pairwiseDisjoint_swapPairs (ρ D : Finset (Fin n)) (k : ℕ) :
    ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => swapPairs ρ D (i + 1) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro XY h1 h2
  rw [mem_product, mem_powersetCard] at h1 h2
  exact hij (by omega)

private lemma mem_swapSet {ρ D : Finset (Fin n)} {k : ℕ}
    {XY : Finset (Fin n) × Finset (Fin n)} :
    XY ∈ swapSet ρ D k ↔ XY.1 ⊆ ρ ∧ XY.2 ⊆ D ∧ XY.1.card = XY.2.card ∧ 1 ≤ XY.1.card ∧
      XY.1.card ≤ k := by
  simp only [mem_biUnion, mem_range, mem_product, mem_powersetCard]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, by omega, by omega, by omega⟩
  · rintro ⟨h1, h3, h5, h6, h7⟩
    exact ⟨XY.1.card - 1, by omega, ⟨h1, by omega⟩, h3, by omega⟩

/-- Identity (5.10) solved for `β⁻[μ, τ]`. -/
private lemma swapCoef_add_sum_eq_zero {P : Part n} {k : ℕ} {w : Fin n → ZMod q}
    (α : (Fin n → ZMod q) → ℂ) {A ρ D : Finset (Fin n)} (hk : 2 ≤ k) (hA : A ∈ P.parts)
    (hρA : ρ ⊆ A) (hρ : ρ.card = k) (hD : ∀ d ∈ D, {d} ∈ P.parts) (hwD : ∀ d ∈ D, w d = 0)
    (hDk : D.card = k) :
    ∑ σ ∈ univ.filter (kMem P k w), α σ + ∑ XY ∈ swapSet ρ D k,
      ((((-1 : ℝ) ^ XY.1.card / (k.choose XY.1.card : ℝ) : ℝ) : ℂ) * swapCoef P k w α XY)
      = 0 := by
  have h := sum_swapCoef_eq_zero α hk hA hρA hρ hD hwD hDk
  rw [sum_range_succ', swapPairs, powersetCard_zero, powersetCard_zero,
    singleton_product_singleton, sum_singleton, swapCoef_empty] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one, one_mul] at h
  rw [sum_biUnion (pairwiseDisjoint_swapPairs ρ D k)]
  have hin : ∀ i ∈ range k, ∑ XY ∈ swapPairs ρ D (i + 1),
      ((((-1 : ℝ) ^ XY.1.card / (k.choose XY.1.card : ℝ) : ℝ) : ℂ) * swapCoef P k w α XY)
      = ((-1 : ℂ) ^ (i + 1) / (k.choose (i + 1) : ℂ)) *
        ∑ XY ∈ swapPairs ρ D (i + 1), swapCoef P k w α XY := by
    intro i _
    rw [mul_sum]
    refine sum_congr rfl fun XY hXY => ?_
    rw [mem_product, mem_powersetCard] at hXY
    rw [hXY.1.2]
    push_cast
    ring
  rw [sum_congr rfl hin]
  linear_combination h

/-- **Cauchy–Schwarz** with real weights. -/
private lemma normSq_sum_ofReal_mul_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, (c i : ℂ) * x i)
      ≤ (∑ i ∈ s, c i ^ 2) * ∑ i ∈ s, Complex.normSq (x i) := by
  have h1 : ‖∑ i ∈ s, (c i : ℂ) * x i‖ ≤ ∑ i ∈ s, |c i| * ‖x i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) (fun i => ‖x i‖)
  simp only [sq_abs] at h2
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ i ∈ s, (c i : ℂ) * x i‖ ^ 2 ≤ (∑ i ∈ s, |c i| * ‖x i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `∑_{J ≠ ρ} c_J² = ∑_{i=1}^{k} C(k,i)² / C(k,i)² = k`. -/
private lemma sum_sq_coef_swapSet {ρ D : Finset (Fin n)} {k : ℕ} (hρ : ρ.card = k)
    (hD : D.card = k) :
    ∑ XY ∈ swapSet ρ D k, ((-1 : ℝ) ^ XY.1.card / (k.choose XY.1.card : ℝ)) ^ 2 = k := by
  rw [sum_biUnion (pairwiseDisjoint_swapPairs ρ D k)]
  have h : ∀ i ∈ range k, ∑ XY ∈ swapPairs ρ D (i + 1),
      ((-1 : ℝ) ^ XY.1.card / (k.choose XY.1.card : ℝ)) ^ 2 = 1 := by
    intro i hi
    rw [mem_range] at hi
    have hc : (k.choose (i + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [sum_congr rfl (g := fun _ => (1 / (k.choose (i + 1) : ℝ)) ^ 2)]
    · rw [sum_const, card_product, card_powersetCard, card_powersetCard, hρ, hD, nsmul_eq_mul]
      push_cast
      field_simp
    · intro XY hXY
      rw [mem_product, mem_powersetCard] at hXY
      rw [hXY.1.2, div_pow, div_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow,
        one_pow]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- **The local inequality (5.4) with `C = k`** [Bel26, (5.11)]:
`|β⁻[μ, τ]|² ≤ k ∑_{J ≠ ρ} |β⁻[μ_J, τ_J]|²`. -/
private lemma normSq_le_sum_swapCoef {P : Part n} {k : ℕ} {w : Fin n → ZMod q}
    (α : (Fin n → ZMod q) → ℂ) {A ρ D : Finset (Fin n)} (hk : 2 ≤ k) (hA : A ∈ P.parts)
    (hρA : ρ ⊆ A) (hρ : ρ.card = k) (hD : ∀ d ∈ D, {d} ∈ P.parts) (hwD : ∀ d ∈ D, w d = 0)
    (hDk : D.card = k) :
    Complex.normSq (∑ σ ∈ univ.filter (kMem P k w), α σ)
      ≤ k * ∑ XY ∈ swapSet ρ D k, Complex.normSq (swapCoef P k w α XY) := by
  have h := swapCoef_add_sum_eq_zero α hk hA hρA hρ hD hwD hDk
  have h' : ∑ σ ∈ univ.filter (kMem P k w), α σ = ∑ XY ∈ swapSet ρ D k,
      (((-((-1 : ℝ) ^ XY.1.card / (k.choose XY.1.card : ℝ)) : ℝ) : ℂ) * swapCoef P k w α XY) := by
    rw [eq_neg_of_add_eq_zero_left h, ← sum_neg_distrib]
    refine sum_congr rfl fun XY _ => ?_
    push_cast
    ring
  rw [h']
  refine (normSq_sum_ofReal_mul_le _ _ _).trans (le_of_eq ?_)
  simp only [neg_sq]
  rw [sum_sq_coef_swapSet hρ hDk]

/-! ## Recovering a swap from the altered partition -/

/-- In the altered partition, the elements of `ρ ∪ D` outside singletons are exactly
`J = (ρ \ X) ∪ Y`. -/
private lemma filter_singleton_notMem_permPart {P : Part n} {A ρ D X Y : Finset (Fin n)}
    (hA : A ∈ P.parts) (hA2 : 2 ≤ A.card) (hρA : ρ ⊆ A) (hD : ∀ d ∈ D, {d} ∈ P.parts)
    (hX : X ⊆ ρ) (hY : Y ⊆ D) (hc : X.card = Y.card) :
    (ρ ∪ D).filter (fun e => {e} ∉ (permPart (swapPerm X Y) P).parts) = (ρ \ X) ∪ Y := by
  have hAD := disjoint_of_singletons hA hA2 hD
  have hρD : Disjoint ρ D := disjoint_of_subset_left hρA hAD
  have hXY : Disjoint X Y :=
    disjoint_of_subset_left (hX.trans hρA) (disjoint_of_subset_right hY hAD)
  have hnA : ∀ a ∈ A, {a} ∉ P.parts := fun a ha h => by
    have := P.eq_of_mem_parts h hA (mem_singleton_self a) ha
    rw [← this, card_singleton] at hA2
    omega
  ext e
  simp only [mem_filter, mem_union, mem_sdiff, singleton_mem_permPart (swapPerm_swapPerm X Y)]
  constructor
  · rintro ⟨he, hs⟩
    by_cases heY : e ∈ Y
    · exact Or.inr heY
    · left
      by_cases heX : e ∈ X
      · exact absurd (hD _ (hY (swapPerm_mem_left hXY hc heX))) hs
      · rw [swapPerm_of_notMem heX heY] at hs
        rcases he with he | he
        · exact ⟨he, heX⟩
        · exact absurd (hD e he) hs
  · rintro (⟨he, heX⟩ | heY)
    · have heY : e ∉ Y := fun h => disjoint_left.1 hρD he (hY h)
      refine ⟨Or.inl he, ?_⟩
      rw [swapPerm_of_notMem heX heY]
      exact hnA e (hρA he)
    · exact ⟨Or.inr (hY heY), hnA _ (hρA (hX (swapPerm_mem_right hXY hc heY)))⟩

/-- `J = (ρ \ X) ∪ Y` determines the swap `(X, Y)`. -/
private lemma eq_of_sdiff_union_eq {ρ D X Y X' Y' : Finset (Fin n)} (hρD : Disjoint ρ D)
    (hX : X ⊆ ρ) (hY : Y ⊆ D) (hX' : X' ⊆ ρ) (hY' : Y' ⊆ D)
    (h : (ρ \ X) ∪ Y = (ρ \ X') ∪ Y') : X = X' ∧ Y = Y' := by
  have e1 : ∀ X Y : Finset (Fin n), X ⊆ ρ → Y ⊆ D → ρ \ ((ρ \ X) ∪ Y) = X := by
    intro X Y hX hY
    ext e
    have h1 := @hX e
    have h2 := @hY e
    have h3 : e ∈ ρ → e ∉ D := fun h => disjoint_left.1 hρD h
    simp only [mem_sdiff, mem_union] at h3 ⊢
    tauto
  have e2 : ∀ X Y : Finset (Fin n), X ⊆ ρ → Y ⊆ D → ((ρ \ X) ∪ Y) ∩ D = Y := by
    intro X Y hX hY
    ext e
    have h2 := @hY e
    have h3 : e ∈ ρ → e ∉ D := fun h => disjoint_left.1 hρD h
    simp only [mem_inter, mem_sdiff, mem_union] at h3 ⊢
    tauto
  exact ⟨(e1 X Y hX hY).symm.trans (h ▸ e1 X' Y' hX' hY'),
    (e2 X Y hX hY).symm.trans (h ▸ e2 X' Y' hX' hY')⟩

/-- `J = (ρ \ X) ∪ Y` lies in the image `π(A)` of the block of `ρ`. -/
private lemma sdiff_union_subset_map {A ρ D X Y : Finset (Fin n)} (hAD : Disjoint A D)
    (hρA : ρ ⊆ A) (hX : X ⊆ ρ) (hY : Y ⊆ D) (hc : X.card = Y.card) :
    (ρ \ X) ∪ Y ⊆ A.map (swapPerm X Y).toEmbedding := by
  have hXY : Disjoint X Y :=
    disjoint_of_subset_left (hX.trans hρA) (disjoint_of_subset_right hY hAD)
  intro e he
  rw [mem_union, mem_sdiff] at he
  rw [mem_map_equiv, (swapPerm X Y).symm_apply_eq.2 (swapPerm_swapPerm X Y e).symm]
  rcases he with ⟨he, heX⟩ | heY
  · have heY : e ∉ Y := fun h => disjoint_left.1 hAD (hρA he) (hY h)
    rw [swapPerm_of_notMem heX heY]
    exact hρA he
  · exact hρA (hX (swapPerm_mem_right hXY hc heY))

/-! ## Alterations of pairs `(μ, τ)` -/

/-- **The alteration** `(μ_J, τ_J)` of `a = (μ, τ↑μ)` for the swap `XY`
[Bel26, proof of Theorem 5.4]: the partition and the lifted block values permuted by the swap. -/
private noncomputable def alt {P₀ : Part n} (XY : Finset (Fin n) × Finset (Fin n))
    (a : Orbit P₀ × (Fin n → ZMod q)) : Orbit P₀ × (Fin n → ZMod q) :=
  (⟨permPart (swapPerm XY.1 XY.2) a.1.1, (profile_permPart _ _).trans a.1.2⟩,
    fun i => a.2 (swapPerm XY.1 XY.2 i))

private lemma alt_alt {P₀ : Part n} (XY : Finset (Fin n) × Finset (Fin n))
    (a : Orbit P₀ × (Fin n → ZMod q)) : alt XY (alt XY a) = a := by
  obtain ⟨⟨μ, hμ⟩, w⟩ := a
  refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
  · exact permPart_permPart (swapPerm_swapPerm _ _) μ
  · simp only [alt, swapPerm_swapPerm]

/-- **The local inequality** for pairs `(μ, τ)`: `|β⁻[μ, τ]|² ≤ k ∑_{J ≠ ρ} |β⁻[μ_J, τ_J]|²`. -/
private lemma normSq_kcoef_le {P₀ : Part n} {k : ℕ} (α : (Fin n → ZMod q) → ℂ)
    {a : Orbit P₀ × (Fin n → ZMod q)} {A ρ D : Finset (Fin n)} (hk : 2 ≤ k)
    (hA : A ∈ a.1.1.parts) (hρA : ρ ⊆ A) (hρ : ρ.card = k) (hD : ∀ d ∈ D, {d} ∈ a.1.1.parts)
    (hwD : ∀ d ∈ D, a.2 d = 0) (hDk : D.card = k) :
    Complex.normSq (kcoef P₀ k α a)
      ≤ k * ∑ p ∈ (swapSet ρ D k).image (fun XY => alt XY a),
        Complex.normSq (kcoef P₀ k α p) := by
  have hA2 : 2 ≤ A.card := hk.trans (hρ ▸ card_le_card hρA)
  have hρD : Disjoint ρ D := disjoint_of_subset_left hρA (disjoint_of_singletons hA hA2 hD)
  rw [sum_image]
  · exact normSq_le_sum_swapCoef α hk hA hρA hρ hD hwD hDk
  · intro XY hXY XY' hXY' h
    have h1 : permPart (swapPerm XY.1 XY.2) a.1.1 = permPart (swapPerm XY'.1 XY'.2) a.1.1 :=
      congrArg (fun p : Orbit P₀ × (Fin n → ZMod q) => p.1.1) h
    rw [mem_coe, mem_swapSet] at hXY hXY'
    have r1 := filter_singleton_notMem_permPart hA hA2 hρA hD hXY.1 hXY.2.1 hXY.2.2.1
    have r2 := filter_singleton_notMem_permPart hA hA2 hρA hD hXY'.1 hXY'.2.1 hXY'.2.2.1
    rw [h1] at r1
    obtain ⟨hx, hy⟩ := eq_of_sdiff_union_eq hρD hXY.1 hXY.2.1 hXY'.1 hXY'.2.1 (r1.symm.trans r2)
    exact Prod.ext hx hy

/-! ## Labels and multiplicities -/

/-- **The labels** `Δ_{μ,τ}` of `a = (μ, τ↑μ)`: the `k`-sets of singletons of `μ` with value `0`. -/
private def labels {P₀ : Part n} (k : ℕ) (a : Orbit P₀ × (Fin n → ZMod q)) :
    Finset (Finset (Fin n)) :=
  (a.1.1.singletons.filter fun d => a.2 d = 0).powersetCard k

private lemma mem_labels {P₀ : Part n} {k : ℕ} {a : Orbit P₀ × (Fin n → ZMod q)}
    {D : Finset (Fin n)} :
    D ∈ labels k a ↔ D.card = k ∧ ∀ d ∈ D, {d} ∈ a.1.1.parts ∧ a.2 d = 0 := by
  rw [labels, mem_powersetCard, and_comm]
  simp [subset_iff, Part.singletons]

private lemma card_singletons (P : Part n) : P.singletons.card = P.numBlocks 1 := by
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

/-- The blocks of the partitions in the orbit of `P₀` have the sizes of the blocks of `P₀`. -/
private lemma card_le_of_mem_orbit {P₀ : Part n} {b : ℕ} (hb : ∀ B ∈ P₀.parts, B.card ≤ b)
    (μ : Orbit P₀) {B : Finset (Fin n)} (hB : B ∈ μ.1.parts) : B.card ≤ b := by
  have h : B.card ∈ μ.1.profile := Multiset.mem_map_of_mem _ hB
  rw [μ.2] at h
  obtain ⟨C, hC, hCB⟩ := Multiset.mem_map.1 h
  rw [← hCB]
  exact hb C hC

/-- **`K = C(s − t, k)`**: a pair with `β⁻[μ, τ] ≠ 0` has at least `C(s − t, k)` labels, since
`μ` has at least `s` singletons and at most `t` of them have a nonzero value. -/
private lemma choose_le_card_labels {P₀ : Part n} {k s t : ℕ} {α : (Fin n → ZMod q) → ℂ}
    (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) (hs : s ≤ P₀.numBlocks 1)
    {a : Orbit P₀ × (Fin n → ZMod q)} (ha : kcoef P₀ k α a ≠ 0) :
    ((s - t).choose k : ℝ) ≤ (labels k a).card := by
  obtain ⟨σ, hσ, hασ⟩ := exists_ne_zero_of_sum_ne_zero ha
  rw [mem_filter] at hσ
  have hσt : (zsupp σ).card ≤ t := by
    by_contra h
    exact hασ (hα σ (not_le.mp h))
  have hsub : a.1.1.singletons.filter (fun d => ¬ a.2 d = 0) ⊆ zsupp σ := by
    intro d hd
    simp only [mem_filter, Part.singletons, mem_univ, true_and] at hd
    have h1 := (hσ.2 {d} hd.1).1 d (mem_singleton_self d)
    rw [sum_singleton] at h1
    simp [zsupp, h1, hd.2]
  have hcard := card_filter_add_card_filter_not (s := a.1.1.singletons) (fun d => a.2 d = 0)
  have h1 := card_le_card hsub
  have h2 : s ≤ a.1.1.singletons.card := by
    rw [card_singletons, ← Part.count_profile, a.1.2, Part.count_profile]
    exact hs
  rw [labels, card_powersetCard]
  exact_mod_cast Nat.choose_le_choose k (by omega)

/-- Decoding an alteration `p ∈ N_{a,D}`: the swap, the original pair, the set `J`, and a block
of `p` containing `J`. -/
private lemma decode {P₀ : Part n} {k : ℕ} (hk : 2 ≤ k) {r D : Finset (Fin n)} (hr : r.card = k)
    {a p : Orbit P₀ × (Fin n → ZMod q)} (hrA : ∃ B ∈ a.1.1.parts, r ⊆ B)
    (hD : D ∈ labels k a) (hp : p ∈ (swapSet r D k).image (fun XY => alt XY a)) :
    Disjoint r D ∧ D.card = k ∧ ∃ XY ∈ swapSet r D k, a = alt XY p ∧
      (r ∪ D).filter (fun e => {e} ∉ p.1.1.parts) = (r \ XY.1) ∪ XY.2 ∧
      ∃ B ∈ p.1.1.parts, (r \ XY.1) ∪ XY.2 ⊆ B := by
  obtain ⟨A, hA, hrA⟩ := hrA
  rw [mem_labels] at hD
  have hA2 : 2 ≤ A.card := hk.trans (hr ▸ card_le_card hrA)
  have hDs : ∀ d ∈ D, {d} ∈ a.1.1.parts := fun d hd => (hD.2 d hd).1
  have hAD := disjoint_of_singletons hA hA2 hDs
  obtain ⟨XY, hXY, rfl⟩ := mem_image.1 hp
  have hXY' := mem_swapSet.1 hXY
  exact ⟨disjoint_of_subset_left hrA hAD, hD.1, XY, hXY, (alt_alt XY a).symm,
    filter_singleton_notMem_permPart hA hA2 hrA hDs hXY'.1 hXY'.2.1 hXY'.2.2.1,
    A.map (swapPerm XY.1 XY.2).toEmbedding, map_mem_permPart_parts _ hA,
    sdiff_union_subset_map hAD hrA hXY'.1 hXY'.2.1 hXY'.2.2.1⟩

/-- **The multiplicity `K' ≤ 2^b n^{k−1}`** [Bel26, proof of Theorem 5.4]: a pair `p` is an
alteration of at most `2^b n^{k−1}` pairs `(a, D)`. The label `D` determines `a`; if some element
of `ρ` lies in a non-singleton block `B₀` of `p`, then `D ∩ B₀` is a nonempty subset of `B₀` and
`D \ B₀` has `k − |D ∩ B₀| ≤ k − 1` elements; otherwise `D` is a subset of a block of `p`. -/
private lemma card_mult_le {P₀ : Part n} {k b : ℕ} (hk : 2 ≤ k)
    (hb : ∀ B ∈ P₀.parts, B.card ≤ b) {r : Finset (Fin n)} (hr : r.card = k)
    (Aset : Finset (Orbit P₀ × (Fin n → ZMod q))) (hAset : ∀ a ∈ Aset, ∃ B ∈ a.1.1.parts, r ⊆ B)
    (p : Orbit P₀ × (Fin n → ZMod q)) :
    (((Aset ×ˢ univ).filter (fun aD : (Orbit P₀ × (Fin n → ZMod q)) × Finset (Fin n) =>
        aD.2 ∈ labels k aD.1 ∧ p ∈ (swapSet r aD.2 k).image (fun XY => alt XY aD.1))).card : ℝ)
      ≤ 2 ^ b * (n : ℝ) ^ (k - 1) := by
  set F := (Aset ×ˢ univ).filter (fun aD : (Orbit P₀ × (Fin n → ZMod q)) × Finset (Fin n) =>
    aD.2 ∈ labels k aD.1 ∧ p ∈ (swapSet r aD.2 k).image (fun XY => alt XY aD.1)) with hF
  have hmem : ∀ aD ∈ F, Disjoint r aD.2 ∧ aD.2.card = k ∧ ∃ XY ∈ swapSet r aD.2 k,
      aD.1 = alt XY p ∧
      (r ∪ aD.2).filter (fun e => {e} ∉ p.1.1.parts) = (r \ XY.1) ∪ XY.2 ∧
      ∃ B ∈ p.1.1.parts, (r \ XY.1) ∪ XY.2 ⊆ B := by
    intro aD haD
    rw [hF, mem_filter, mem_product] at haD
    exact decode hk hr (hAset _ haD.1.1) haD.2.1 haD.2.2
  have hinj : Set.InjOn Prod.snd (F : Set ((Orbit P₀ × (Fin n → ZMod q)) × Finset (Fin n))) := by
    rintro ⟨a₁, D⟩ h₁ ⟨a₂, D'⟩ h₂ hDD
    simp only at hDD
    subst hDD
    obtain ⟨hρD, -, XY₁, hXY₁, ha₁, hJ₁, -⟩ := hmem _ h₁
    obtain ⟨-, -, XY₂, hXY₂, ha₂, hJ₂, -⟩ := hmem _ h₂
    simp only at hXY₁ hXY₂ ha₁ ha₂ hJ₁ hJ₂ hρD
    rw [mem_swapSet] at hXY₁ hXY₂
    obtain ⟨hx, hy⟩ :=
      eq_of_sdiff_union_eq hρD hXY₁.1 hXY₁.2.1 hXY₂.1 hXY₂.2.1 (hJ₁.symm.trans hJ₂)
    have : XY₁ = XY₂ := Prod.ext hx hy
    rw [ha₁, ha₂, this]
  by_cases hcase : ∃ a₀ ∈ r, {a₀} ∉ p.1.1.parts
  · obtain ⟨a₀, ha₀r, ha₀⟩ := hcase
    have hn : 1 ≤ n := a₀.pos
    set B₀ := p.1.1.part a₀ with hB₀
    have hB₀b : B₀.card ≤ b := card_le_of_mem_orbit hb p.1 (p.1.1.part_mem.2 (mem_univ a₀))
    set T := (B₀.powerset.filter Finset.Nonempty).biUnion
      (fun Y => ((univ : Finset (Fin n)).powersetCard (k - Y.card)).image (Y ∪ ·)) with hT
    have hmaps : Set.MapsTo Prod.snd
        (F : Set ((Orbit P₀ × (Fin n → ZMod q)) × Finset (Fin n))) (T : Set (Finset (Fin n))) := by
      rintro ⟨a, D⟩ haD
      obtain ⟨-, hDk, XY, hXY, -, hJ, B, hB, hJB⟩ := hmem _ haD
      simp only at hDk hXY hJ ⊢
      rw [mem_swapSet] at hXY
      have ha₀J : a₀ ∈ (r \ XY.1) ∪ XY.2 := by
        rw [← hJ, mem_filter]
        exact ⟨mem_union_left _ ha₀r, ha₀⟩
      have hBB₀ : B₀ = B := p.1.1.part_eq_of_mem hB (hJB ha₀J)
      have hY : XY.2 ⊆ D ∩ B₀ :=
        subset_inter hXY.2.1 (hBB₀ ▸ (subset_union_right.trans hJB))
      have hYne : XY.2.Nonempty := card_pos.1 (by omega)
      rw [mem_coe, mem_biUnion]
      refine ⟨D ∩ B₀, mem_filter.2 ⟨mem_powerset.2 inter_subset_right, hYne.mono hY⟩,
        mem_image.2 ⟨D \ B₀, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩⟩
      · rw [card_sdiff, inter_comm, hDk]
      · rw [union_comm]
        exact sdiff_union_inter D B₀
    have hTc : T.card ≤ 2 ^ b * n ^ (k - 1) := by
      have hY : ∀ Y ∈ B₀.powerset.filter Finset.Nonempty,
          (((univ : Finset (Fin n)).powersetCard (k - Y.card)).image (Y ∪ ·)).card
            ≤ n ^ (k - 1) := by
        intro Y hY
        rw [mem_filter, mem_powerset] at hY
        have := hY.2.card_pos
        calc _ ≤ ((univ : Finset (Fin n)).powersetCard (k - Y.card)).card := card_image_le
          _ = n.choose (k - Y.card) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
          _ ≤ n ^ (k - Y.card) := Nat.choose_le_pow _ _
          _ ≤ n ^ (k - 1) := Nat.pow_le_pow_right hn (by omega)
      calc T.card ≤ ∑ Y ∈ B₀.powerset.filter Finset.Nonempty,
            (((univ : Finset (Fin n)).powersetCard (k - Y.card)).image (Y ∪ ·)).card :=
            card_biUnion_le
        _ ≤ ∑ Y ∈ B₀.powerset.filter Finset.Nonempty, n ^ (k - 1) := sum_le_sum hY
        _ = (B₀.powerset.filter Finset.Nonempty).card * n ^ (k - 1) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ b * n ^ (k - 1) := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
            (by rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hB₀b))
    calc (F.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card_of_injOn Prod.snd hmaps hinj
      _ ≤ 2 ^ b * (n : ℝ) ^ (k - 1) := by exact_mod_cast hTc
  · push Not at hcase
    set T := p.1.1.parts.biUnion powerset with hT
    have hmaps : Set.MapsTo Prod.snd
        (F : Set ((Orbit P₀ × (Fin n → ZMod q)) × Finset (Fin n))) (T : Set (Finset (Fin n))) := by
      rintro ⟨a, D⟩ haD
      obtain ⟨-, hDk, XY, hXY, -, hJ, B, hB, hJB⟩ := hmem _ haD
      simp only at hDk hXY hJ ⊢
      rw [mem_swapSet] at hXY
      have hrX : r \ XY.1 = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        have : e ∈ (r ∪ D).filter (fun e => {e} ∉ p.1.1.parts) := by
          rw [hJ]
          exact mem_union_left _ he
        rw [mem_filter] at this
        exact this.2 (hcase e (mem_sdiff.1 he).1)
      have hX : XY.1 = r := le_antisymm hXY.1 (sdiff_eq_empty_iff_subset.1 hrX)
      have hYD : XY.2 = D :=
        eq_of_subset_of_card_le hXY.2.1 (by rw [hDk, ← hXY.2.2.1, hX, hr])
      rw [mem_coe, mem_biUnion]
      exact ⟨B, hB, mem_powerset.2 (hYD ▸ subset_union_right.trans hJB)⟩
    have hTc : T.card ≤ 2 ^ b * n ^ (k - 1) := by
      calc T.card ≤ ∑ B ∈ p.1.1.parts, B.powerset.card := card_biUnion_le
        _ ≤ ∑ B ∈ p.1.1.parts, 2 ^ b := sum_le_sum fun B hB => by
            rw [card_powerset]
            exact Nat.pow_le_pow_right (by norm_num) (card_le_of_mem_orbit hb p.1 hB)
        _ = p.1.1.parts.card * 2 ^ b := by rw [sum_const, smul_eq_mul]
        _ ≤ n * 2 ^ b := Nat.mul_le_mul_right _ (by simpa using p.1.1.card_parts_le_card)
        _ ≤ 2 ^ b * n ^ (k - 1) := by
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) n)
    calc (F.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card_of_injOn Prod.snd hmaps hinj
      _ ≤ 2 ^ b * (n : ℝ) ^ (k - 1) := by exact_mod_cast hTc

/-! ## Local alterations -/

/-- **Local alterations for Theorem 5.4**: if `α` vanishes on supports larger than `t`, then
`C(s − t, k) ∑_{μ ∈ M_ρ} ∑_τ |β⁻[μ, τ]|² ≤ k 2^b n^{k−1} ∑_{μ, τ} |β⁻[μ, τ]|²`. -/
private lemma choose_mul_sum_normSq_kcoef_le {P₀ : Part n} {k b s t : ℕ} (hk : 2 ≤ k)
    (hb : ∀ B ∈ P₀.parts, B.card ≤ b) (hs : s ≤ P₀.numBlocks 1) (α : (Fin n → ZMod q) → ℂ)
    (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) {r : Finset (Fin n)} (hr : r.card = k) :
    ((s - t).choose k : ℝ) * ∑ μ ∈ univ.filter (fun μ : Orbit P₀ => ∃ B ∈ μ.1.parts, r ⊆ B),
        ∑ w, Complex.normSq (kcoef P₀ k α (μ, w))
      ≤ k * (2 ^ b * (n : ℝ) ^ (k - 1)) * ∑ p, Complex.normSq (kcoef P₀ k α p) := by
  set Aset := univ.filter (fun a : Orbit P₀ × (Fin n → ZMod q) =>
    (∃ B ∈ a.1.1.parts, r ⊆ B) ∧ kcoef P₀ k α a ≠ 0) with hAset
  have hloc : ∀ a ∈ Aset, ∀ D ∈ labels k a, Complex.normSq (kcoef P₀ k α a)
      ≤ k * ∑ p ∈ (swapSet r D k).image (fun XY => alt XY a),
        Complex.normSq (kcoef P₀ k α p) := by
    intro a ha D hD
    rw [hAset, mem_filter] at ha
    obtain ⟨⟨A, hA, hrA⟩, -⟩ := ha.2
    rw [mem_labels] at hD
    exact normSq_kcoef_le α hk hA hrA hr (fun d hd => (hD.2 d hd).1)
      (fun d hd => (hD.2 d hd).2) hD.1
  have hK : ∀ a ∈ Aset, ((s - t).choose k : ℝ) ≤ (labels k a).card := fun a ha =>
    choose_le_card_labels hα hs (mem_filter.1 ha).2.2
  have hK' := card_mult_le hk hb hr Aset (fun a ha => (mem_filter.1 ha).2.1)
  have key := local_alterations (kcoef P₀ k α) Aset (labels k)
    (fun a D => (swapSet r D k).image (fun XY => alt XY a)) (Nat.cast_nonneg k) hloc hK hK'
  have hsumA : ∑ a ∈ Aset, Complex.normSq (kcoef P₀ k α a)
      = ∑ μ ∈ univ.filter (fun μ : Orbit P₀ => ∃ B ∈ μ.1.parts, r ⊆ B),
        ∑ w, Complex.normSq (kcoef P₀ k α (μ, w)) := by
    rw [hAset, sum_filter, Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs with hμ
    · refine sum_congr rfl fun w _ => ?_
      by_cases hβ : kcoef P₀ k α (μ, w) = 0 <;> simp [hμ, hβ]
    · exact sum_eq_zero fun w _ => by simp [hμ]
  rw [hsumA] at key
  exact key

/-- **Theorem 5.4 (anti-concentration with singletons)** [Bel26]: in the orbit of `P₀`, with
blocks of size at most `b`, at least `s` singletons and `t + k ≤ s`, the transferred
no-knowledge part of the records of size at most `t`, `Υ⁻X≤t`, is
`√(k 2^b n^{k−1} / C(s − t, k))`-anti-concentrated for finding `k` equal elements. -/
theorem antiConc_singletons (P₀ : Part n) {k b s t : ℕ} (hk : 2 ≤ k)
    (hb : ∀ B ∈ P₀.parts, B.card ≤ b) (hs : s ≤ P₀.numBlocks 1) (ht : t + k ≤ s) :
    (relaxedDist (orbitPart P₀) q).IsAntiConc (KEqualOut k (orbitPart P₀))
      (Real.sqrt (k * 2 ^ b * (n : ℝ) ^ (k - 1) / ((s - t).choose k : ℝ)))
      (LinearMap.range (Matrix.toLin'
        (knowOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
          (fun μ => (kKnow k (orbitPart P₀) μ)ᶜ) * (unifZ n q).recLe t))) := by
  have hγ : (0 : ℝ) ≤ k * 2 ^ b * (n : ℝ) ^ (k - 1) / ((s - t).choose k : ℝ) := by
    positivity
  have hc : (0 : ℝ) ≤ 1 / (Fintype.card (Orbit P₀) : ℝ) := by positivity
  intro φ hφ r
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hφ
  set X := knowOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
    (fun μ => (kKnow k (orbitPart P₀) μ)ᶜ) with hX
  set ϕ := (unifZ n q).recLe t *ᵥ v with hϕdef
  have hφ' : Matrix.toLin' (X * (unifZ n q).recLe t) v = X *ᵥ ϕ := by
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  have hϕ : (unifZ n q).recLe t *ᵥ ϕ = ϕ := by
    rw [hϕdef, Matrix.mulVec_mulVec, recLe_mul_recLe isFullProduct_uniform]
  have hα : ∀ σ, t < (zsupp σ).card → fourierCoeff ϕ σ = 0 :=
    fun σ hσ => fourierCoeff_eq_zero_of_recLe hϕ hσ
  rw [hφ']
  have hK : (0 : ℝ) < ((s - t).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hfull : qNormSq (X *ᵥ ϕ) = (1 / (Fintype.card (Orbit P₀) : ℝ))
      * ∑ μ, foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ (fourierCoeff ϕ) := by
    rw [← qNormSq_knowOp_mulVec (orbitPart P₀) _ univ ϕ]
    simp [hX]
  by_cases hr : r.card = k
  · set Mr := univ.filter (fun μ : Orbit P₀ => ∃ B ∈ μ.1.parts, r ⊆ B) with hMr
    have hmask : qNormSq (fun x : (relaxedDist (orbitPart P₀) q).Supp =>
        if KEqualOut k (orbitPart P₀) x.1 r then (X *ᵥ ϕ) x else 0)
        = qNormSq (fun ω : (relaxedDist (orbitPart P₀) q).Supp =>
          if rType ω.1 ∈ Mr then (X *ᵥ ϕ) ω else 0) := by
      have hiff : ∀ ω : (relaxedDist (orbitPart P₀) q).Supp,
          KEqualOut k (orbitPart P₀) ω.1 r ↔ rType ω.1 ∈ Mr := fun ω => by
        simp only [KEqualOut, hr, true_and, hMr, mem_filter, mem_univ]
        exact Iff.rfl
      refine congrArg qNormSq (funext fun ω => ?_)
      simp only [hiff ω]
    rw [hmask, qNormSq_knowOp_mulVec, hfull]
    have hmain : ∑ μ ∈ Mr, foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ (fourierCoeff ϕ)
        ≤ k * 2 ^ b * (n : ℝ) ^ (k - 1) / ((s - t).choose k : ℝ)
          * ∑ μ, foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ (fourierCoeff ϕ) := by
      have h := choose_mul_sum_normSq_kcoef_le hk hb hs (fourierCoeff ϕ) hα hr
      rw [Fintype.sum_prod_type] at h
      simp only [← foldSq_eq_sum_kcoef] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      linarith
    rw [← Real.sqrt_mul hγ]
    apply Real.sqrt_le_sqrt
    calc 1 / (Fintype.card (Orbit P₀) : ℝ) * ∑ μ ∈ Mr,
          foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ (fourierCoeff ϕ)
        ≤ 1 / (Fintype.card (Orbit P₀) : ℝ) * (k * 2 ^ b * (n : ℝ) ^ (k - 1)
          / ((s - t).choose k : ℝ)
          * ∑ μ, foldSq (orbitPart P₀ μ) (kKnow k (orbitPart P₀) μ)ᶜ (fourierCoeff ϕ)) :=
          mul_le_mul_of_nonneg_left hmain hc
      _ = _ := by ring
  · have hmask : qNormSq (fun x : (relaxedDist (orbitPart P₀) q).Supp =>
        if KEqualOut k (orbitPart P₀) x.1 r then (X *ᵥ ϕ) x else 0)
        = qNormSq (fun ω : (relaxedDist (orbitPart P₀) q).Supp =>
          if rType ω.1 ∈ (∅ : Finset (Orbit P₀)) then (X *ᵥ ϕ) ω else 0) := by
      refine congrArg qNormSq (funext fun ω => ?_)
      simp [KEqualOut, hr]
    rw [hmask, qNormSq_knowOp_mulVec, sum_empty, mul_zero, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QuantumQueryProblems.KDistinctness.Lower
