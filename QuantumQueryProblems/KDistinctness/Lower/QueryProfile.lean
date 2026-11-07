import QuantumQueryProblems.KDistinctness.Lower.Orbit

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The query profile

[Bel26, Sections 6.5 and 6.6]. For a highlighted collection, the **query profile** `Ξ` keeps the
part of a state whose index register holds an element of the highlighted block of the type
(`hlXi`, [Bel26, Definition 6.11]). Query gain happens only there (Claim 6.12,
`knowOp_boundary_eq_zero_of_not_hlXi`). With this, the library's refined query-gain bound
[Bel26, Lemma 6.13] (`FinDist.jNormSq_knowOp_jOracle_sub_le`) reads

    ‖Υ⁺ψ_{t+1}‖² − ‖Υ⁺ψ_t‖² ≤ 2‖ΞΥ⁺ψ'_t‖ (‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖) + (‖Ψ^∂ψ'_t‖ + ‖Ψ^∂ψ_{t+1}‖)².

**Lemma 6.14** (`jNormSq_xiMask_knowOp_le`): for the k-distinctness collections `M_ℓ` with
`1 ≤ ℓ ≤ k − 1`, the query profile of the knowledge is small on every algorithm state,
`‖ΞΥ⁺_ℓ ψ'_t‖² ≤ k 4^k / m`. Inclusion–exclusion over `J ⊆ B` writes `β⁺[μ, τ]` with `2^ℓ` terms
`β[μ_J, τ_J]`, `μ_J ∈ M◦_{|J|}`; each `(μ_j, τ_j)` arises from few `(μ, τ, J)`, and Claim 6.5
(exact) bounds `|M◦_j|/|M_ℓ|`. With `‖Υ◦_j ψ'_t‖ = 1` [Bel26, (3.30)] this gives
`2^ℓ · ℓ 2^ℓ / m ≤ k 4^k / m`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

variable {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]

/-- **The query profile** [Bel26, Definition 6.11]: on a relaxed input of type `μ`, the index
register values in the highlighted block `hl μ` (and not the idle value `none`). -/
def hlXi (part : M → Part n) (hl : M → Finset (Fin n)) (ω : (relaxedDist part q).Supp) :
    Option (Fin n) → Prop
  | none => False
  | some i => i ∈ hl (rType ω.1)

instance (part : M → Part n) (hl : M → Finset (Fin n)) (ω : (relaxedDist part q).Supp) :
    DecidablePred (hlXi part hl ω) := fun o => by
  cases o <;> unfold hlXi <;> infer_instance

/-- **Claim 6.12**: there is no query gain outside the query profile. If `i` is not in the
highlighted block of `μ`, the boundary `∂ᵢ` of the supersets of `hl μ` is empty. -/
theorem knowOp_boundary_eq_zero_of_not_hlXi (part : M → Part n) (hl : M → Finset (Fin n))
    (ω : (relaxedDist part q).Supp) (i : Fin n) (x : (unifZ n q).Supp)
    (h : ¬ hlXi part hl ω (some i)) :
    knowOp (unifZ n q) (relaxedDist part q) rRead rType (boundary (hlKnow hl) i) ω x = 0 := by
  have hi : i ∉ hl (rType ω.1) := h
  have hF : (unifZ n q).recIn (boundary (hlKnow hl) i (rType ω.1)) = 0 := by
    unfold recIn
    refine Finset.sum_eq_zero fun S hS => ?_
    exfalso
    classical
    obtain ⟨h1, h2⟩ := (mem_filter.1 hS).2
    exact h1 ((subset_insert_iff_of_notMem hi).1 h2)
  simp only [knowOp, hF, Matrix.mul_zero, Matrix.zero_apply]

/-! ## Splitting elements off a block -/

/-- The blocks that replace `B` when the elements of `K ⊆ B` are split off as singletons:
`B \ K` (when nonempty) and the singletons `{b}`, `b ∈ K`. -/
private def qpSplitParts (B K : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (insert (B \ K) (K.map ⟨singleton, singleton_injective⟩)).erase ∅

private lemma qp_mem_splitParts {B K C : Finset (Fin n)} :
    C ∈ qpSplitParts B K ↔ (C = B \ K ∧ C.Nonempty) ∨ ∃ b ∈ K, C = {b} := by
  simp only [qpSplitParts, mem_erase, mem_insert, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hne, rfl | ⟨b, hb, rfl⟩⟩
    · exact Or.inl ⟨rfl, nonempty_iff_ne_empty.2 hne⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨rfl, hne⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨nonempty_iff_ne_empty.1 hne, Or.inl rfl⟩
    · exact ⟨singleton_ne_empty b, Or.inr ⟨b, hb, rfl⟩⟩

/-- A nonempty part of `P` meeting the block `B` is `B`. -/
private lemma qp_eq_of_mem_of_mem {P : Part n} {B C : Finset (Fin n)} (hB : B ∈ P.parts)
    (hC : C ∈ P.parts) {a : Fin n} (haC : a ∈ C) (haB : a ∈ B) : C = B :=
  P.eq_of_mem_parts hC hB haC haB

private lemma qp_existsUnique {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) (a : Fin n) : ∃! t, t ∈ P.parts.erase B ∪ qpSplitParts B K ∧ a ∈ t := by
  by_cases haB : a ∈ B
  · by_cases haK : a ∈ K
    · refine ⟨{a}, ⟨mem_union_right _ (qp_mem_splitParts.2 (Or.inr ⟨a, haK, rfl⟩)),
        mem_singleton_self a⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨htB, htP⟩ := mem_erase.1 ht
        exact absurd (qp_eq_of_mem_of_mem hB htP hat haB) htB
      · rcases qp_mem_splitParts.1 ht with ⟨rfl, -⟩ | ⟨b, -, rfl⟩
        · exact absurd haK (mem_sdiff.1 hat).2
        · rw [mem_singleton.1 hat]
    · refine ⟨B \ K, ⟨mem_union_right _ (qp_mem_splitParts.2
        (Or.inl ⟨rfl, ⟨a, mem_sdiff.2 ⟨haB, haK⟩⟩⟩)), mem_sdiff.2 ⟨haB, haK⟩⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨htB, htP⟩ := mem_erase.1 ht
        exact absurd (qp_eq_of_mem_of_mem hB htP hat haB) htB
      · rcases qp_mem_splitParts.1 ht with ⟨rfl, -⟩ | ⟨b, hb, rfl⟩
        · rfl
        · exact absurd (mem_singleton.1 hat ▸ hb) haK
  · have hpa : P.part a ∈ P.parts := P.part_mem.2 (mem_univ a)
    have hapa : a ∈ P.part a := P.mem_part_self.2 (mem_univ a)
    have hne : P.part a ≠ B := fun he => haB (he ▸ hapa)
    refine ⟨P.part a, ⟨mem_union_left _ (mem_erase.2 ⟨hne, hpa⟩), hapa⟩, ?_⟩
    rintro t ⟨ht, hat⟩
    rcases mem_union.1 ht with ht | ht
    · exact (P.part_eq_of_mem (mem_erase.1 ht).2 hat).symm
    · rcases qp_mem_splitParts.1 ht with ⟨rfl, -⟩ | ⟨b, hb, rfl⟩
      · exact absurd (mem_sdiff.1 hat).1 haB
      · exact absurd (hK (mem_singleton.1 hat ▸ hb)) haB

private lemma qp_empty_notMem {P : Part n} {B K : Finset (Fin n)} :
    ∅ ∉ P.parts.erase B ∪ qpSplitParts B K := by
  intro h
  rcases mem_union.1 h with h | h
  · exact P.empty_notMem_parts (mem_erase.1 h).2
  · rcases qp_mem_splitParts.1 h with ⟨-, hne⟩ | ⟨b, -, hb⟩
    · exact not_nonempty_empty hne
    · exact singleton_ne_empty b hb.symm

/-- **Splitting `K ⊆ B` off the block `B`** of `P` into singletons (and `P` itself when `B` is
not a block or `K ⊄ B`). -/
private def qpRefine (P : Part n) (B K : Finset (Fin n)) : Part n :=
  if h : B ∈ P.parts ∧ K ⊆ B then
    Finpartition.ofExistsUnique (P.parts.erase B ∪ qpSplitParts B K) (fun _ _ => subset_univ _)
      (fun a _ => qp_existsUnique h.1 h.2 a) qp_empty_notMem
  else P

private lemma qp_refine_parts {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) : (qpRefine P B K).parts = P.parts.erase B ∪ qpSplitParts B K := by
  simp [qpRefine, hB, hK]

private lemma qp_mem_refine {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) {C : Finset (Fin n)} :
    C ∈ (qpRefine P B K).parts ↔
      (C ∈ P.parts ∧ C ≠ B) ∨ (C = B \ K ∧ C.Nonempty) ∨ ∃ b ∈ K, C = {b} := by
  rw [qp_refine_parts hB hK, mem_union, mem_erase, qp_mem_splitParts, and_comm]

/-- The parts of `P` other than `B` are not among the new blocks. -/
private lemma qp_disjoint_splitParts {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) : Disjoint (P.parts.erase B) (qpSplitParts B K) := by
  rw [disjoint_left]
  intro C hC hC'
  obtain ⟨hCB, hCP⟩ := mem_erase.1 hC
  have hsub : C ⊆ B := by
    rcases qp_mem_splitParts.1 hC' with ⟨rfl, -⟩ | ⟨b, hb, rfl⟩
    · exact sdiff_subset
    · exact singleton_subset_iff.2 (hK hb)
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hCP
  exact hCB (qp_eq_of_mem_of_mem hB hCP ha (hsub ha))

/-- `P` is determined by its refinement, `B` and `K`. -/
private lemma qp_refine_inj {P P' : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hB' : B ∈ P'.parts) (hK : K ⊆ B) (he : qpRefine P B K = qpRefine P' B K) : P = P' := by
  have h1 := congrArg Finpartition.parts he
  rw [qp_refine_parts hB hK, qp_refine_parts hB' hK] at h1
  have h2 : P.parts.erase B = P'.parts.erase B := by
    rw [← union_sdiff_cancel_right (qp_disjoint_splitParts hB hK), h1,
      union_sdiff_cancel_right (qp_disjoint_splitParts hB' hK)]
  apply Finpartition.ext
  rw [← insert_erase hB, ← insert_erase hB', h2]

/-! ## Profiles -/

private lemma qp_map_card_singletons (K : Finset (Fin n)) :
    (K.map ⟨singleton, singleton_injective⟩).val.map card = Multiset.replicate #K 1 := by
  rw [map_val, Multiset.map_map]
  have h : (card ∘ (⟨singleton, singleton_injective⟩ : Fin n ↪ Finset (Fin n))) = fun _ => 1 := by
    funext a
    simp
  rw [h, Multiset.map_const', card_def]

private lemma qp_map_card_splitParts {B K : Finset (Fin n)} (hK : K ⊆ B) :
    (qpSplitParts B K).val.map card =
      if K = B then Multiset.replicate #K 1 else #(B \ K) ::ₘ Multiset.replicate #K 1 := by
  have h0 : (∅ : Finset (Fin n)) ∉ K.map ⟨singleton, singleton_injective⟩ := by
    simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    exact fun b _ hb => singleton_ne_empty b hb
  split_ifs with hKB
  · subst hKB
    rw [qpSplitParts, sdiff_self, bot_eq_empty, erase_insert h0, qp_map_card_singletons]
  · have hne : (B \ K).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hKB (subset_antisymm hK h)
    have h1 : (∅ : Finset (Fin n)) ∉ insert (B \ K) (K.map ⟨singleton, singleton_injective⟩) := by
      rw [mem_insert, not_or]
      exact ⟨fun h => hne.ne_empty h.symm, h0⟩
    have h2 : B \ K ∉ K.map ⟨singleton, singleton_injective⟩ := by
      simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro b hb he
      have : b ∈ B \ K := he ▸ mem_singleton_self b
      exact (mem_sdiff.1 this).2 hb
    rw [qpSplitParts, erase_eq_of_notMem h1, insert_val_of_notMem h2, Multiset.map_cons,
      qp_map_card_singletons]

private lemma qp_profile_cons {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) :
    #B ::ₘ (qpRefine P B K).profile = P.profile + (qpSplitParts B K).val.map card := by
  unfold Part.profile
  rw [qp_refine_parts hB hK, ← disjUnion_eq_union _ _ (qp_disjoint_splitParts hB hK),
    disjUnion_val, Multiset.map_add]
  conv_rhs => rw [← insert_erase hB, insert_val_of_notMem (notMem_erase B _), Multiset.map_cons]
  rw [Multiset.cons_add]

/-- **The profile of a refinement**: splitting `K` off the `ℓ`-block of a partition with profile
`splitProfile s k ℓ` gives the profile `splitProfile s k (max (ℓ - |K|) 1)`. -/
private lemma qp_profile_refine {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) {s : Multiset ℕ} {k ℓ : ℕ} (hP : P.profile = splitProfile s k ℓ)
    (hBc : #B = ℓ) (hℓk : ℓ ≤ k) (hk : 1 ≤ k) :
    (qpRefine P B K).profile = splitProfile s k (max (ℓ - #K) 1) := by
  have h := qp_profile_cons hB hK
  rw [hP, hBc, qp_map_card_splitParts hK] at h
  rw [← Multiset.cons_inj_right ℓ, h]
  have hKc : #K ≤ ℓ := hBc ▸ card_le_card hK
  unfold splitProfile
  split_ifs with hKB
  · have hKl : #K = ℓ := by rw [hKB, hBc]
    have hm : max (ℓ - #K) 1 = 1 := by omega
    have hk' : k = (k - ℓ) + ℓ := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hm, hKl, add_assoc, ← Multiset.replicate_add, ← hk', ← Multiset.singleton_add]
    have hr : ({1} : Multiset ℕ) + Multiset.replicate (k - 1) 1 = Multiset.replicate k 1 := by
      rw [Multiset.singleton_add, ← Multiset.replicate_succ, ← hk1]
    rw [add_assoc (s.erase k) ({1} : Multiset ℕ), hr]
    abel
  · have hlt : #K < ℓ := by
      rw [← hBc]
      exact card_lt_card (ssubset_of_subset_of_ne hK hKB)
    have hm : max (ℓ - #K) 1 = ℓ - #K := by omega
    have hk' : k - (ℓ - #K) = (k - ℓ) + #K := by omega
    rw [hm, hk', Multiset.replicate_add, card_sdiff_of_subset hK, hBc, ← Multiset.singleton_add,
      ← Multiset.singleton_add]
    abel

private lemma qp_count_profile (Q : Part n) (j : ℕ) : Q.profile.count j = Q.numBlocks j := by
  unfold Part.profile Part.numBlocks
  rw [Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun B _ => eq_comm

private lemma qp_card_singletons (Q : Part n) : #Q.singletons = Q.numBlocks 1 := by
  unfold Part.singletons Part.numBlocks
  refine card_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact singleton_injective h
  · intro C hC
    obtain ⟨hCQ, hC1⟩ := mem_filter.1 hC
    obtain ⟨a, rfl⟩ := card_eq_one.1 hC1
    exact ⟨a, by simpa using hCQ, rfl⟩

private lemma qp_count_one_splitProfile (s : Multiset ℕ) {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    (splitProfile s k j).count 1 = s.count 1 + (k - j) := by
  have hk1 : (1 : ℕ) ≠ k := by omega
  have hj1 : (1 : ℕ) ≠ j := by omega
  simp only [splitProfile, Multiset.count_add, Multiset.count_erase_of_ne hk1,
    Multiset.count_singleton, hj1, ite_false, Multiset.count_replicate_self, add_zero]

private lemma qp_count_one_splitProfile_one (s : Multiset ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (splitProfile s k 1).count 1 = s.count 1 + k := by
  have hk1 : (1 : ℕ) ≠ k := by omega
  simp only [splitProfile, Multiset.count_add, Multiset.count_erase_of_ne hk1,
    Multiset.count_singleton_self, Multiset.count_replicate_self]
  omega

private lemma qp_le_count_splitProfile {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k - 1) : m ≤ (splitProfile P₀.profile k j).count j := by
  have hjk' : j ≠ k := by have := h.two_le; omega
  have h1 := h.le_numBlocks j (mem_Icc.2 ⟨hj, hjk⟩)
  rw [← qp_count_profile] at h1
  simp only [splitProfile, Multiset.count_add, Multiset.count_erase_of_ne hjk']
  omega

/-! ## Inclusion–exclusion over the highlighted block -/

/-- Block values of a partition `Q` (the refinement of `P`) from block values of `P`: `B \ K`
keeps the value of `B`, the singletons of `K` get `0`, the other blocks keep their values. -/
private def qpTau (P : Part n) {B : Finset (Fin n)} (hB : B ∈ P.parts) (K : Finset (Fin n))
    (Q : Part n) (τ : P.parts → ZMod q) : Q.parts → ZMod q := fun C =>
  if C.1 = B \ K then τ ⟨B, hB⟩ else if C.1 ⊆ B then 0
  else if hC : C.1 ∈ P.parts then τ ⟨C.1, hC⟩ else 0

private lemma qpTau_sdiff (P : Part n) {B : Finset (Fin n)} (hB : B ∈ P.parts)
    (K : Finset (Fin n)) {Q : Part n} (τ : P.parts → ZMod q) (hC : B \ K ∈ Q.parts) :
    qpTau P hB K Q τ ⟨B \ K, hC⟩ = τ ⟨B, hB⟩ := by
  simp [qpTau]

private lemma qpTau_single (P : Part n) {B : Finset (Fin n)} (hB : B ∈ P.parts)
    {K : Finset (Fin n)} (hK : K ⊆ B) {Q : Part n} (τ : P.parts → ZMod q) {b : Fin n}
    (hb : b ∈ K) (hC : {b} ∈ Q.parts) : qpTau P hB K Q τ ⟨{b}, hC⟩ = 0 := by
  have hne : ({b} : Finset (Fin n)) ≠ B \ K := fun he => by
    have : b ∈ B \ K := he ▸ mem_singleton_self b
    exact (mem_sdiff.1 this).2 hb
  simp [qpTau, hne, hK hb]

private lemma qpTau_old (P : Part n) {B : Finset (Fin n)} (hB : B ∈ P.parts)
    (K : Finset (Fin n)) {Q : Part n} (τ : P.parts → ZMod q) {C : Finset (Fin n)}
    (hCP : C ∈ P.parts) (hCB : C ≠ B) (hC : C ∈ Q.parts) :
    qpTau P hB K Q τ ⟨C, hC⟩ = τ ⟨C, hCP⟩ := by
  have hsub : ¬ C ⊆ B := fun h => by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hCP
    exact hCB (qp_eq_of_mem_of_mem hB hCP ha (h ha))
  have hne : C ≠ B \ K := fun he => hsub (he ▸ sdiff_subset)
  simp [qpTau, hne, hsub, hCP]

/-- **The strings vanishing on `K`**: `σ ∈ S[P, τ]` with `σ = 0` on `K` iff `σ ∈ S[Q, τ']` for
the refinement `Q` and `τ' = qpTau τ` (unless `K = B` and `τ(B) ≠ 0`). -/
private lemma qp_blockSum_iff {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) {τ : P.parts → ZMod q} (hτ : K ≠ B ∨ τ ⟨B, hB⟩ = 0) (σ : Fin n → ZMod q) :
    (blockSum P σ = τ ∧ ∀ b ∈ K, σ b = 0) ↔
      blockSum (qpRefine P B K) σ = qpTau P hB K (qpRefine P B K) τ := by
  constructor
  · rintro ⟨hP, hz⟩
    funext ⟨C, hC⟩
    rcases (qp_mem_refine hB hK).1 hC with ⟨hCP, hCB⟩ | ⟨rfl, -⟩ | ⟨b, hb, rfl⟩
    · rw [qpTau_old P hB K τ hCP hCB, ← hP]
      rfl
    · rw [qpTau_sdiff, ← hP]
      simp only [blockSum]
      rw [← sum_sdiff hK, sum_eq_zero hz, add_zero]
    · rw [qpTau_single P hB hK τ hb]
      simp [blockSum, hz b hb]
  · intro hQ
    have hz : ∀ b ∈ K, σ b = 0 := by
      intro b hb
      have hm : {b} ∈ (qpRefine P B K).parts :=
        (qp_mem_refine hB hK).2 (Or.inr (Or.inr ⟨b, hb, rfl⟩))
      have := congrFun hQ ⟨{b}, hm⟩
      rw [qpTau_single P hB hK τ hb] at this
      simpa [blockSum] using this
    refine ⟨?_, hz⟩
    funext ⟨C, hC⟩
    by_cases hCB : C = B
    · subst hCB
      simp only [blockSum]
      rw [← sum_sdiff hK, sum_eq_zero hz, add_zero]
      by_cases hne : (C \ K).Nonempty
      · have hm : C \ K ∈ (qpRefine P C K).parts :=
          (qp_mem_refine hB hK).2 (Or.inr (Or.inl ⟨rfl, hne⟩))
        have := congrFun hQ ⟨C \ K, hm⟩
        rw [qpTau_sdiff] at this
        exact this
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, sum_empty]
        have hKC : K = C := subset_antisymm hK (sdiff_eq_empty_iff_subset.1 hne)
        rcases hτ with h | h
        · exact absurd hKC h
        · exact h.symm
    · have hm : C ∈ (qpRefine P B K).parts := (qp_mem_refine hB hK).2 (Or.inl ⟨hC, hCB⟩)
      have := congrFun hQ ⟨C, hm⟩
      rw [qpTau_old P hB K τ hC hCB] at this
      exact this

private lemma qpTau_inj {P : Part n} {B K : Finset (Fin n)} (hB : B ∈ P.parts) (hK : K ⊆ B)
    {τ₁ τ₂ : P.parts → ZMod q} (h₁ : K ≠ B ∨ τ₁ ⟨B, hB⟩ = 0) (h₂ : K ≠ B ∨ τ₂ ⟨B, hB⟩ = 0)
    (he : qpTau P hB K (qpRefine P B K) τ₁ = qpTau P hB K (qpRefine P B K) τ₂) : τ₁ = τ₂ := by
  funext ⟨C, hC⟩
  by_cases hCB : C = B
  · subst hCB
    by_cases hKC : K = C
    · rcases h₁ with h₁ | h₁
      · exact absurd hKC h₁
      rcases h₂ with h₂ | h₂
      · exact absurd hKC h₂
      rw [h₁, h₂]
    · have hne : (C \ K).Nonempty := by
        rw [sdiff_nonempty]
        exact fun h => hKC (subset_antisymm hK h)
      have hm : C \ K ∈ (qpRefine P C K).parts :=
        (qp_mem_refine hB hK).2 (Or.inr (Or.inl ⟨rfl, hne⟩))
      have := congrFun he ⟨C \ K, hm⟩
      rwa [qpTau_sdiff, qpTau_sdiff] at this
  · have hm : C ∈ (qpRefine P B K).parts := (qp_mem_refine hB hK).2 (Or.inl ⟨hC, hCB⟩)
    have := congrFun he ⟨C, hm⟩
    rwa [qpTau_old P hB K τ₁ hC hCB, qpTau_old P hB K τ₂ hC hCB] at this

private lemma qp_foldSq_eq (P : Part n) (F : Set (Finset (Fin n))) [DecidablePred (· ∈ F)]
    (α : (Fin n → ZMod q) → ℂ) :
    foldSq P F α = ∑ τ : P.parts → ZMod q,
      Complex.normSq (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ F), α σ) := by
  unfold foldSq
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext σ
  simp

/-- The fold sums of the strings vanishing on `K ⊆ B` are at most the transfer fold sums of the
refinement. -/
private lemma qp_sum_le_foldSq_refine (P : Part n) {B K : Finset (Fin n)} (hB : B ∈ P.parts)
    (hK : K ⊆ B) (α : (Fin n → ZMod q) → ℂ) :
    ∑ τ : P.parts → ZMod q, Complex.normSq (∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
        (fun σ => ∀ b ∈ K, σ b = 0), α σ)
      ≤ foldSq (qpRefine P B K) Set.univ α := by
  classical
  have h0 : ∀ τ ∈ (univ : Finset (P.parts → ZMod q)),
      Complex.normSq (∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
        (fun σ => ∀ b ∈ K, σ b = 0), α σ) ≠ 0 → (K ≠ B ∨ τ ⟨B, hB⟩ = 0) := by
    intro τ _ hne
    by_contra hok
    push Not at hok
    obtain ⟨hKB, hτ⟩ := hok
    apply hne
    rw [sum_eq_zero, map_zero]
    intro σ hσ
    exfalso
    obtain ⟨hσ1, hz⟩ := mem_filter.1 hσ
    apply hτ
    rw [← (mem_filter.1 hσ1).2]
    exact sum_eq_zero fun b hb => hz b (hKB ▸ hb)
  rw [qp_foldSq_eq, ← sum_filter_of_ne h0]
  refine sum_le_sum_of_injOn (qpTau P hB K (qpRefine P B K)) ?_ (subset_univ _) ?_
    (fun _ _ _ => Complex.normSq_nonneg _)
  · intro τ₁ h₁ τ₂ h₂ he
    exact qpTau_inj hB hK (mem_filter.1 h₁).2 (mem_filter.1 h₂).2 he
  · intro τ hτ
    refine le_of_eq ?_
    congr 2
    ext σ
    simp only [mem_filter, mem_univ, true_and, Set.mem_univ, and_true]
    exact qp_blockSum_iff hB hK (mem_filter.1 hτ).2 σ

/-- Inclusion–exclusion: the strings with `B ⊆ supp σ`, as an alternating sum over the sets
`K ⊆ B` on which `σ` vanishes. -/
private lemma qp_incl_excl (s : Finset (Fin n → ZMod q)) (B : Finset (Fin n))
    (α : (Fin n → ZMod q) → ℂ) :
    ∑ σ ∈ s.filter (fun σ => B ⊆ zsupp σ), α σ
      = ∑ K ∈ B.powerset, (-1 : ℂ) ^ #K * ∑ σ ∈ s.filter (fun σ => ∀ b ∈ K, σ b = 0), α σ := by
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  set Z := B.filter (fun b => σ b = 0) with hZ
  have h1 : ∀ K ∈ B.powerset, (if ∀ b ∈ K, σ b = 0 then (-1 : ℂ) ^ #K * α σ else 0)
      = if K ∈ Z.powerset then (-1 : ℂ) ^ #K * α σ else 0 := by
    intro K hK
    have : (∀ b ∈ K, σ b = 0) ↔ K ∈ Z.powerset := by
      rw [mem_powerset]
      constructor
      · intro h b hb
        exact mem_filter.2 ⟨mem_powerset.1 hK hb, h b hb⟩
      · intro h b hb
        exact (mem_filter.1 (h hb)).2
    exact if_congr this rfl rfl
  rw [sum_congr rfl h1, sum_ite_mem, inter_eq_right.2 (powerset_mono.2 (filter_subset _ _)),
    ← sum_mul]
  have h2 : ∑ K ∈ Z.powerset, (-1 : ℂ) ^ #K = ((∑ K ∈ Z.powerset, (-1 : ℤ) ^ #K : ℤ) : ℂ) := by
    push_cast
    rfl
  have h3 : Z = ∅ ↔ B ⊆ zsupp σ := by
    rw [hZ, filter_eq_empty_iff]
    constructor
    · intro h b hb
      simpa [zsupp] using h hb
    · intro h b hb
      simpa [zsupp] using h hb
  rw [h2, sum_powerset_neg_one_pow_card]
  by_cases hB : B ⊆ zsupp σ
  · simp [hB, h3.2 hB]
  · have hZ' : Z ≠ ∅ := fun h => hB (h3.1 h)
    simp [hB, hZ']

private lemma qp_normSq_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, c i) ≤ #s * ∑ i ∈ s, Complex.normSq (c i) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ i ∈ s, c i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ #s * ∑ i ∈ s, ‖c i‖ ^ 2 := by
        have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖c i‖)
        simpa using h

/-- **Inclusion–exclusion for one highlighted type** [Bel26, (6.16)]:
`‖Υ⁺_μ ϕ‖² ≤ 2^{|B|} ∑_{K ⊆ B} ‖Υ_{μ_K} ϕ‖²`, where `μ_K` splits `K` off the highlighted block
`B` into singletons. -/
private lemma qp_foldSq_hl_le (P : Part n) {B : Finset (Fin n)} (hB : B ∈ P.parts)
    (α : (Fin n → ZMod q) → ℂ) :
    foldSq P {S | B ⊆ S} α ≤ 2 ^ #B * ∑ K ∈ B.powerset, foldSq (qpRefine P B K) Set.univ α := by
  classical
  rw [qp_foldSq_eq]
  have key : ∀ τ : P.parts → ZMod q, Complex.normSq
      (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ {S | B ⊆ S}), α σ)
      ≤ 2 ^ #B * ∑ K ∈ B.powerset, Complex.normSq
        (∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
          (fun σ => ∀ b ∈ K, σ b = 0), α σ) := by
    intro τ
    have h1 : univ.filter (fun σ => blockSum P σ = τ ∧ zsupp σ ∈ {S | B ⊆ S})
        = (univ.filter (fun σ => blockSum P σ = τ)).filter (fun σ => B ⊆ zsupp σ) := by
      rw [filter_filter]
      rfl
    rw [h1, qp_incl_excl]
    calc _ ≤ (#B.powerset : ℝ) * ∑ K ∈ B.powerset, Complex.normSq ((-1 : ℂ) ^ #K *
          ∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
            (fun σ => ∀ b ∈ K, σ b = 0), α σ) := qp_normSq_sum_le _ _
      _ = _ := by
        rw [card_powerset]
        push_cast
        congr 1
        refine sum_congr rfl fun K _ => ?_
        rw [Complex.normSq_mul, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow,
          one_mul]
  calc _ ≤ ∑ τ : P.parts → ZMod q, 2 ^ #B * ∑ K ∈ B.powerset, Complex.normSq
        (∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
          (fun σ => ∀ b ∈ K, σ b = 0), α σ) := sum_le_sum fun τ _ => key τ
    _ = 2 ^ #B * ∑ K ∈ B.powerset, ∑ τ : P.parts → ZMod q, Complex.normSq
        (∑ σ ∈ (univ.filter (fun σ => blockSum P σ = τ)).filter
          (fun σ => ∀ b ∈ K, σ b = 0), α σ) := by rw [← mul_sum, sum_comm]
    _ ≤ _ := by
      gcongr with K hK
      exact qp_sum_le_foldSq_refine P hB (mem_powerset.1 hK) α

/-! ## Counting the preimages of a refinement -/

/-- The pairs `(μ, K)` with `μ ∈ M_ℓ` highlighting `i` and `K ⊆ hl μ`. -/
private def qpX (P₀ : Part n) (k ℓ : ℕ) (i : Fin n) : Finset (HlColl P₀ k ℓ × Finset (Fin n)) :=
  (univ.filter (fun μ : HlColl P₀ k ℓ => i ∈ hlCollHl μ) ×ˢ univ).filter
    (fun x => x.2 ⊆ hlCollHl x.1)

/-- The refinement `μ_K` of the pair `(μ, K)`. -/
private def qpRf {P₀ : Part n} {k ℓ : ℕ} (x : HlColl P₀ k ℓ × Finset (Fin n)) : Part n :=
  qpRefine (hlCollPart x.1) (hlCollHl x.1) x.2

private lemma qp_mem_X {P₀ : Part n} {k ℓ : ℕ} {i : Fin n} {x : HlColl P₀ k ℓ × Finset (Fin n)} :
    x ∈ qpX P₀ k ℓ i ↔ i ∈ hlCollHl x.1 ∧ x.2 ⊆ hlCollHl x.1 := by
  simp [qpX]

private lemma qp_hl_mem {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) :
    hlCollHl μ ∈ (hlCollPart μ).parts := μ.2.2.1

private lemma qp_card_hl {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) : #(hlCollHl μ) = ℓ :=
  μ.2.2.2

/-- A pair `(μ, K)` with a given refinement is determined by `(hl μ, K)`. -/
private lemma qp_key_injOn {P₀ : Part n} {k ℓ : ℕ} (i : Fin n) (Q : Part n)
    (s : Finset (HlColl P₀ k ℓ × Finset (Fin n))) (hs : s ⊆ qpX P₀ k ℓ i) :
    Set.InjOn (fun x : HlColl P₀ k ℓ × Finset (Fin n) => (hlCollHl x.1, x.2))
      ↑(s.filter (fun x => qpRf x = Q)) := by
  intro x hx y hy he
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  have hxK := (qp_mem_X.1 (hs hx.1)).2
  have hR : qpRefine (hlCollPart x.1) (hlCollHl x.1) x.2
      = qpRefine (hlCollPart y.1) (hlCollHl x.1) x.2 := by
    have e := hx.2.trans hy.2.symm
    rw [qpRf, qpRf, ← h1, ← h2] at e
    exact e
  have hP := qp_refine_inj (qp_hl_mem x.1) (h1 ▸ qp_hl_mem y.1) hxK hR
  exact Prod.ext (Subtype.ext (Prod.ext hP h1)) h2

/-- The sets of size `r` in `T` containing `i`. -/
private lemma qp_card_filter_mem (T : Finset (Fin n)) (i : Fin n) (r : ℕ) :
    #((powersetCard r T).filter (fun K => i ∈ K))
      ≤ if 0 < r then (#T - 1).choose (r - 1) else 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp only [hr, ↓reduceIte]
    by_cases hiT : i ∈ T
    · calc _ ≤ #((powersetCard (r - 1) (T.erase i)).image (insert i)) := by
            refine card_le_card fun K hK => ?_
            obtain ⟨hK1, hiK⟩ := mem_filter.1 hK
            obtain ⟨hKT, hKc⟩ := mem_powersetCard.1 hK1
            refine mem_image.2 ⟨K.erase i, mem_powersetCard.2 ⟨erase_subset_erase i hKT, ?_⟩,
              insert_erase hiK⟩
            rw [card_erase_of_mem hiK, hKc]
        _ ≤ #(powersetCard (r - 1) (T.erase i)) := card_image_le
        _ = _ := by rw [card_powersetCard, card_erase_of_mem hiT]
    · have h0 : (powersetCard r T).filter (fun K => i ∈ K) = ∅ :=
        filter_eq_empty_iff.2 fun K hK hiK => hiT ((mem_powersetCard.1 hK).1 hiK)
      rw [h0, card_empty]
      exact Nat.zero_le _

/-- The elements of `K` are singletons of the refinement. -/
private lemma qp_mem_singletons_rf {P₀ : Part n} {k ℓ : ℕ} {i : Fin n}
    {x : HlColl P₀ k ℓ × Finset (Fin n)} (hx : x ∈ qpX P₀ k ℓ i) {b : Fin n} (hb : b ∈ x.2) :
    b ∈ (qpRf x).singletons := by
  have hm := (qp_mem_refine (qp_hl_mem x.1) (qp_mem_X.1 hx).2).2 (Or.inr (Or.inr ⟨b, hb, rfl⟩))
  unfold Part.singletons
  exact mem_filter.2 ⟨mem_univ _, hm⟩

/-- The rest `hl μ \ K` of the highlighted block is a block of the refinement. -/
private lemma qp_sdiff_mem_rf {P₀ : Part n} {k ℓ : ℕ} {i : Fin n}
    {x : HlColl P₀ k ℓ × Finset (Fin n)} (hx : x ∈ qpX P₀ k ℓ i)
    (hne : (hlCollHl x.1 \ x.2).Nonempty) : hlCollHl x.1 \ x.2 ∈ (qpRf x).parts :=
  (qp_mem_refine (qp_hl_mem x.1) (qp_mem_X.1 hx).2).2 (Or.inr (Or.inl ⟨rfl, hne⟩))

/-- **Preimages, `j ≥ 2`**: the pairs `(μ, K)` with `|hl μ \ K| = j` refining to `Q` are at most
`C(S, ℓ − j) + b_j C(S − 1, ℓ − j − 1)`, with `S` the singletons and `b_j` the `j`-blocks of `Q`:
either `i ∉ K` and `hl μ \ K` is the block of `i`, or `i ∈ K`. -/
private lemma qp_card_fiber_ge_two {P₀ : Part n} {k ℓ : ℕ} (i : Fin n) (Q : Part n) {j : ℕ}
    (hj : 2 ≤ j) :
    #(((qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j)).filter (fun x => qpRf x = Q))
      ≤ (#Q.singletons).choose (ℓ - j) + Q.numBlocks j *
        (if 0 < ℓ - j then (#Q.singletons - 1).choose (ℓ - j - 1) else 0) := by
  set T := Q.singletons
  set Img₁ := (powersetCard (ℓ - j) T).image (fun K => (Q.part i ∪ K, K))
  set Img₂ := ((Q.parts.filter (fun J => #J = j)) ×ˢ
    ((powersetCard (ℓ - j) T).filter (fun K => i ∈ K))).image (fun p => (p.1 ∪ p.2, p.2))
  have hsub : ((qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j)) ⊆ qpX P₀ k ℓ i :=
    filter_subset _ _
  calc _ ≤ #(Img₁ ∪ Img₂) := by
        refine card_le_card_of_injOn _ ?_ (qp_key_injOn i Q _ hsub)
        intro x hx
        rw [mem_coe, mem_filter, mem_filter] at hx
        obtain ⟨⟨hxX, hj'⟩, hQ⟩ := hx
        obtain ⟨hiB, hK⟩ := qp_mem_X.1 hxX
        have hKc : #x.2 ≤ ℓ := by
          have := card_le_card hK
          rwa [qp_card_hl] at this
        have hKl : #x.2 = ℓ - j := by omega
        have hBK : #(hlCollHl x.1 \ x.2) = j := by
          rw [card_sdiff_of_subset hK, qp_card_hl]
          omega
        have hne : (hlCollHl x.1 \ x.2).Nonempty := by
          rw [← card_pos, hBK]
          omega
        have hmem := qp_sdiff_mem_rf hxX hne
        rw [hQ] at hmem
        have hKT : x.2 ⊆ T := fun b hb => by
          have := qp_mem_singletons_rf hxX hb
          rwa [hQ] at this
        have hKP : x.2 ∈ powersetCard (ℓ - j) T := mem_powersetCard.2 ⟨hKT, hKl⟩
        have hB : hlCollHl x.1 \ x.2 ∪ x.2 = hlCollHl x.1 := sdiff_union_of_subset hK
        rw [coe_union, Set.mem_union]
        by_cases hiK : i ∈ x.2
        · right
          refine mem_coe.2 (mem_image.2 ⟨(hlCollHl x.1 \ x.2, x.2), ?_, ?_⟩)
          · exact mem_product.2 ⟨mem_filter.2 ⟨hmem, hBK⟩, mem_filter.2 ⟨hKP, hiK⟩⟩
          · simp only [hB]
        · left
          have hpart : Q.part i = hlCollHl x.1 \ x.2 :=
            Q.part_eq_of_mem hmem (mem_sdiff.2 ⟨hiB, hiK⟩)
          refine mem_coe.2 (mem_image.2 ⟨x.2, hKP, ?_⟩)
          simp only [hpart, hB]
    _ ≤ #Img₁ + #Img₂ := card_union_le _ _
    _ ≤ (#T).choose (ℓ - j) + Q.numBlocks j *
        (if 0 < ℓ - j then (#T - 1).choose (ℓ - j - 1) else 0) := by
        gcongr
        · exact card_image_le.trans (card_powersetCard _ _).le
        · refine card_image_le.trans ?_
          rw [card_product]
          exact Nat.mul_le_mul le_rfl (qp_card_filter_mem T i _)

/-- **Preimages, `j = 1`**: the pairs `(μ, K)` with `|hl μ \ K| ≤ 1` refining to `Q` are at
most `(ℓ + 1) C(S − 1, ℓ − 1)`: `hl μ` consists of singletons of `Q` and contains `i`, and
`K = hl μ` or `K = hl μ \ {a}`. -/
private lemma qp_card_fiber_one {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin n) (Q : Part n) :
    #(((qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = 1)).filter (fun x => qpRf x = Q))
      ≤ (ℓ + 1) * (#Q.singletons - 1).choose (ℓ - 1) := by
  set T := Q.singletons
  set Bs := (powersetCard ℓ T).filter (fun B => i ∈ B)
  set Img := Bs.biUnion (fun B => insert (B, B) (B.image (fun a => (B, B.erase a))))
  have hsub : ((qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = 1)) ⊆ qpX P₀ k ℓ i :=
    filter_subset _ _
  calc _ ≤ #Img := by
        refine card_le_card_of_injOn _ ?_ (qp_key_injOn i Q _ hsub)
        intro x hx
        rw [mem_coe, mem_filter, mem_filter] at hx
        obtain ⟨⟨hxX, hj'⟩, hQ⟩ := hx
        obtain ⟨hiB, hK⟩ := qp_mem_X.1 hxX
        have hle : #(hlCollHl x.1 \ x.2) ≤ 1 := by
          rw [card_sdiff_of_subset hK, qp_card_hl]
          omega
        have hBT : hlCollHl x.1 ⊆ T := by
          intro b hb
          by_cases hbK : b ∈ x.2
          · have := qp_mem_singletons_rf hxX hbK
            rwa [hQ] at this
          · have hbs : b ∈ hlCollHl x.1 \ x.2 := mem_sdiff.2 ⟨hb, hbK⟩
            have hmem := qp_sdiff_mem_rf hxX ⟨b, hbs⟩
            have he : hlCollHl x.1 \ x.2 = {b} :=
              eq_singleton_iff_unique_mem.2 ⟨hbs, fun c hc => card_le_one.1 hle c hc b hbs⟩
            rw [he, hQ] at hmem
            simpa [T, Part.singletons] using hmem
        have hBs : hlCollHl x.1 ∈ Bs :=
          mem_filter.2 ⟨mem_powersetCard.2 ⟨hBT, qp_card_hl x.1⟩, hiB⟩
        refine mem_coe.2 (mem_biUnion.2 ⟨hlCollHl x.1, hBs, ?_⟩)
        dsimp only
        by_cases hKB : x.2 = hlCollHl x.1
        · rw [hKB]
          exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_image.2 ?_)
          have hne : (hlCollHl x.1 \ x.2).Nonempty := by
            rw [sdiff_nonempty]
            exact fun h => hKB (subset_antisymm hK h)
          obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 hne))
          have haB : a ∈ hlCollHl x.1 \ x.2 := ha ▸ mem_singleton_self a
          refine ⟨a, (mem_sdiff.1 haB).1, ?_⟩
          refine Prod.ext rfl (ext fun c => ?_)
          simp only [mem_erase]
          constructor
          · rintro ⟨hca, hcB⟩
            by_contra hcK
            have : c ∈ hlCollHl x.1 \ x.2 := mem_sdiff.2 ⟨hcB, hcK⟩
            rw [ha] at this
            exact hca (mem_singleton.1 this)
          · intro hcK
            refine ⟨fun hca => (mem_sdiff.1 haB).2 (hca ▸ hcK), hK hcK⟩
    _ ≤ ∑ B ∈ Bs, #(insert (B, B) (B.image (fun a => (B, B.erase a)))) := card_biUnion_le
    _ ≤ ∑ _B ∈ Bs, (ℓ + 1) := by
        refine sum_le_sum fun B hB => ?_
        have hBc : #B = ℓ := (mem_powersetCard.1 (mem_filter.1 hB).1).2
        calc _ ≤ #(B.image (fun a => (B, B.erase a))) + 1 := card_insert_le _ _
          _ ≤ #B + 1 := by gcongr; exact card_image_le
          _ = ℓ + 1 := by rw [hBc]
    _ = #Bs * (ℓ + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ (#T - 1).choose (ℓ - 1) * (ℓ + 1) := by
        gcongr
        have := qp_card_filter_mem T i ℓ
        simpa [show 0 < ℓ by omega] using this
    _ = _ := mul_comm _ _

/-! ## Claim 6.5: the ratios `|M_ℓ| / |M_j|` -/

/-- From Claim 6.5: `|M_{j+d}| C(j + d, j) = |M_j| C(s + k − j, d)`, `s` the singletons of `P₀`. -/
private lemma qp_card_ratio {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {j : ℕ} (hj : 1 ≤ j) :
    ∀ d, j + d ≤ k - 1 → Fintype.card (HlColl P₀ k (j + d)) * (j + d).choose j
      = Fintype.card (HlColl P₀ k j) * (P₀.numBlocks 1 + k - j).choose d
  | 0, _ => by simp
  | d + 1, hd => by
      have ih := qp_card_ratio h hj d (by omega)
      have h65 := succ_mul_card_hlColl h (ℓ := j + d) (by omega) (by omega)
      have ha : (j + d + 1).choose j * (d + 1) = (j + d).choose j * (j + d + 1) := by
        rw [Nat.choose_mul_succ_eq, show j + d + 1 - j = d + 1 by omega]
      have hb : (P₀.numBlocks 1 + k - j).choose (d + 1) * (d + 1)
          = (P₀.numBlocks 1 + k - j).choose d * (P₀.numBlocks 1 + k - (j + d)) := by
        rw [Nat.choose_succ_right_eq, show P₀.numBlocks 1 + k - j - d
          = P₀.numBlocks 1 + k - (j + d) by omega]
      rw [← add_assoc]
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (j + d + 1) * (d + 1) by positivity)
      calc Fintype.card (HlColl P₀ k (j + d + 1)) * (j + d + 1).choose j * ((j + d + 1) * (d + 1))
          = ((j + d + 1) * Fintype.card (HlColl P₀ k (j + d + 1)))
            * ((j + d + 1).choose j * (d + 1)) := by ring
        _ = ((P₀.numBlocks 1 + k - (j + d)) * Fintype.card (HlColl P₀ k (j + d)))
            * ((j + d).choose j * (j + d + 1)) := by rw [h65, ha]
        _ = (P₀.numBlocks 1 + k - (j + d)) * (j + d + 1)
            * (Fintype.card (HlColl P₀ k (j + d)) * (j + d).choose j) := by ring
        _ = (P₀.numBlocks 1 + k - (j + d)) * (j + d + 1)
            * (Fintype.card (HlColl P₀ k j) * (P₀.numBlocks 1 + k - j).choose d) := by rw [ih]
        _ = Fintype.card (HlColl P₀ k j)
            * ((P₀.numBlocks 1 + k - j).choose d * (P₀.numBlocks 1 + k - (j + d)))
            * (j + d + 1) := by ring
        _ = Fintype.card (HlColl P₀ k j) * ((P₀.numBlocks 1 + k - j).choose (d + 1) * (d + 1))
            * (j + d + 1) := by rw [hb]
        _ = _ := by ring

/-! ## The multiplicities -/

/-- The multiplicity bound for the refinements in `M◦_j`: `(ℓ + 1) C(s + k − 1, ℓ − 1)` for
`j = 1`, and `C(s + k − j, ℓ − j) + b_j C(s + k − j − 1, ℓ − j − 1)` for `j ≥ 2`. -/
private def qpN (P₀ : Part n) (k ℓ j : ℕ) : ℕ :=
  if j = 1 then (ℓ + 1) * (P₀.numBlocks 1 + k - 1).choose (ℓ - 1)
  else (P₀.numBlocks 1 + k - j).choose (ℓ - j) + (splitProfile P₀.profile k j).count j *
    (if 0 < ℓ - j then (P₀.numBlocks 1 + k - j - 1).choose (ℓ - j - 1) else 0)

private lemma qp_card_fiber_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) (i : Fin n) {j : ℕ} (hj : j ∈ Icc 1 ℓ) {Q : Part n}
    (hQ : Q.profile = splitProfile P₀.profile k j) :
    #(((qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j)).filter (fun x => qpRf x = Q))
      ≤ qpN P₀ k ℓ j := by
  have hk := h.two_le
  obtain ⟨hj1, hjl⟩ := mem_Icc.1 hj
  have hS : #Q.singletons = Q.profile.count 1 := by rw [qp_card_singletons, qp_count_profile]
  have hs1 : P₀.profile.count 1 = P₀.numBlocks 1 := qp_count_profile P₀ 1
  unfold qpN
  by_cases hj1' : j = 1
  · subst hj1'
    simp only [↓reduceIte]
    have := qp_card_fiber_one (P₀ := P₀) (k := k) hℓ i Q
    rwa [hS, hQ, qp_count_one_splitProfile_one _ hk, hs1] at this
  · simp only [hj1', ↓reduceIte]
    have hj2 : 2 ≤ j := by omega
    have := qp_card_fiber_ge_two (P₀ := P₀) (k := k) (ℓ := ℓ) i Q hj2
    rw [hS, ← qp_count_profile Q j, hQ, qp_count_one_splitProfile _ hk hj2, hs1,
      show P₀.numBlocks 1 + (k - j) = P₀.numBlocks 1 + k - j by omega] at this
    exact this

private lemma qp_sum_profColl {s : Multiset ℕ} (f : Part n → ℝ) :
    ∑ μ' : ProfColl n s, f (ProfColl.part μ')
      = ∑ Q ∈ univ.filter (fun Q : Part n => Q.profile = s), f Q := by
  rw [← sum_image (s := univ) (g := ProfColl.part) (fun a _ b _ h => Subtype.ext h)]
  congr 1
  ext Q
  simp only [mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨μ, rfl⟩
    exact μ.2
  · intro hQ
    exact ⟨⟨Q, hQ⟩, rfl⟩

/-- **Local alterations for one `j`**: the refinements landing in `M◦_j` contribute at most
`qpN j` times the transfer fold sums of `M◦_j`. -/
private lemma qp_sum_fiber_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) (i : Fin n) (α : (Fin n → ZMod q) → ℂ) {j : ℕ}
    (hj : j ∈ Icc 1 ℓ) :
    ∑ x ∈ (qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j), foldSq (qpRf x) Set.univ α
      ≤ qpN P₀ k ℓ j * ∑ μ' : UColl P₀ k j, foldSq (ProfColl.part μ') Set.univ α := by
  have hk := h.two_le
  have hmaps : ∀ x ∈ (qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j),
      qpRf x ∈ univ.filter (fun Q : Part n => Q.profile = splitProfile P₀.profile k j) := by
    intro x hx
    obtain ⟨hxX, hjx⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hjx]
    exact qp_profile_refine (qp_hl_mem x.1) (qp_mem_X.1 hxX).2 x.1.2.1 (qp_card_hl x.1)
      (by omega) (by omega)
  rw [qp_sum_profColl (s := splitProfile P₀.profile k j) (fun Q => foldSq Q Set.univ α),
    ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  rw [sum_congr rfl (g := fun _ => foldSq Q Set.univ α) fun x hx => by
    rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  gcongr
  · exact zero_le_foldSq _ _ _
  · exact_mod_cast qp_card_fiber_le h hℓ hℓk i hj (mem_filter.1 hQ).2

/-- **One column** [Bel26, proof of Lemma 6.14]: for the queries to `i`, the fold sums of the
types of `M_ℓ` highlighting `i` are at most `2^ℓ ∑_j qpN j ∑_{μ' ∈ M◦_j} ‖Υ_{μ'} ϕ‖²`. -/
private lemma qp_column_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k - 1) (i : Fin n) (α : (Fin n → ZMod q) → ℂ) :
    ∑ μ ∈ univ.filter (fun μ : HlColl P₀ k ℓ => i ∈ hlCollHl μ),
        foldSq (hlCollPart μ) (hlKnow hlCollHl μ) α
      ≤ 2 ^ ℓ * ∑ j ∈ Icc 1 ℓ,
        (qpN P₀ k ℓ j : ℝ) * ∑ μ' : UColl P₀ k j, foldSq (ProfColl.part μ') Set.univ α := by
  have hprod : ∀ x : HlColl P₀ k ℓ × Finset (Fin n), x ∈ qpX P₀ k ℓ i ↔
      x.1 ∈ univ.filter (fun μ : HlColl P₀ k ℓ => i ∈ hlCollHl μ) ∧
        x.2 ∈ (hlCollHl x.1).powerset := by
    intro x
    rw [qp_mem_X, mem_filter, mem_powerset]
    simp only [mem_univ, true_and]
  calc _ ≤ ∑ μ ∈ univ.filter (fun μ : HlColl P₀ k ℓ => i ∈ hlCollHl μ), (2 : ℝ) ^ ℓ *
        ∑ K ∈ (hlCollHl μ).powerset, foldSq (qpRf (μ, K)) Set.univ α := by
        refine sum_le_sum fun μ _ => ?_
        have := qp_foldSq_hl_le (hlCollPart μ) (qp_hl_mem μ) α
        rw [qp_card_hl] at this
        exact this
    _ = 2 ^ ℓ * ∑ x ∈ qpX P₀ k ℓ i, foldSq (qpRf x) Set.univ α := by
        rw [← mul_sum, sum_finset_product (qpX P₀ k ℓ i) _ (fun μ => (hlCollHl μ).powerset) hprod]
    _ = 2 ^ ℓ * ∑ j ∈ Icc 1 ℓ, ∑ x ∈ (qpX P₀ k ℓ i).filter (fun x => max (ℓ - #x.2) 1 = j),
        foldSq (qpRf x) Set.univ α := by
        rw [sum_fiberwise_of_maps_to]
        intro x _
        exact mem_Icc.2 ⟨le_max_right _ _, by omega⟩
    _ ≤ _ := by
        gcongr with j hj
        exact qp_sum_fiber_le h hℓ hℓk i α hj

/-- **The arithmetic** [Bel26, proof of Lemma 6.14]: `m · qpN j · |M◦_j| ≤ C(ℓ, j)(ℓ + 1)|M_ℓ|`,
from Claim 6.5. -/
private lemma qp_arith {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓk : ℓ ≤ k - 1) {j : ℕ} (hj : j ∈ Icc 1 ℓ) :
    m * qpN P₀ k ℓ j * Fintype.card (UColl P₀ k j)
      ≤ ℓ.choose j * (ℓ + 1) * Fintype.card (HlColl P₀ k ℓ) := by
  have hk := h.two_le
  obtain ⟨hj1, hjl⟩ := mem_Icc.1 hj
  have hS : m ≤ P₀.numBlocks 1 := h.le_numBlocks 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
  have hratio := qp_card_ratio h hj1 (ℓ - j) (by omega)
  rw [show j + (ℓ - j) = ℓ by omega] at hratio
  have hcard := card_hlColl P₀ k j
  unfold qpN
  by_cases hj1' : j = 1
  · subst hj1'
    simp only [↓reduceIte]
    have hb : (splitProfile P₀.profile k 1).count 1 = P₀.numBlocks 1 + k := by
      rw [qp_count_one_splitProfile_one _ hk, qp_count_profile]
    rw [hb] at hcard
    calc m * ((ℓ + 1) * (P₀.numBlocks 1 + k - 1).choose (ℓ - 1)) * Fintype.card (UColl P₀ k 1)
        ≤ (P₀.numBlocks 1 + k) * ((ℓ + 1) * (P₀.numBlocks 1 + k - 1).choose (ℓ - 1))
          * Fintype.card (UColl P₀ k 1) := by gcongr; omega
      _ = (ℓ + 1) * (Fintype.card (HlColl P₀ k 1) * (P₀.numBlocks 1 + k - 1).choose (ℓ - 1)) := by
          rw [hcard]; ring
      _ = _ := by rw [← hratio]; ring
  · simp only [hj1', ↓reduceIte]
    set b := (splitProfile P₀.profile k j).count j
    set N := P₀.numBlocks 1 + k - j
    have hb : m ≤ b := qp_le_count_splitProfile h hj1 (by omega)
    have hX : m * (if 0 < ℓ - j then (N - 1).choose (ℓ - j - 1) else 0)
        ≤ (ℓ - j) * N.choose (ℓ - j) := by
      split_ifs with hr
      · obtain ⟨r, hr'⟩ : ∃ r, ℓ - j = r + 1 := ⟨ℓ - j - 1, by omega⟩
        obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        rw [hr', hN', show r + 1 - 1 = r by omega, show N' + 1 - 1 = N' by omega]
        have := Nat.add_one_mul_choose_eq N' r
        calc m * N'.choose r ≤ (N' + 1) * N'.choose r := by gcongr; omega
          _ = (r + 1) * (N' + 1).choose (r + 1) := by rw [this]; ring
      · simp
    calc m * (N.choose (ℓ - j) + b * (if 0 < ℓ - j then (N - 1).choose (ℓ - j - 1) else 0))
          * Fintype.card (UColl P₀ k j)
        = m * N.choose (ℓ - j) * Fintype.card (UColl P₀ k j)
          + b * (m * (if 0 < ℓ - j then (N - 1).choose (ℓ - j - 1) else 0))
            * Fintype.card (UColl P₀ k j) := by ring
      _ ≤ b * N.choose (ℓ - j) * Fintype.card (UColl P₀ k j)
          + b * ((ℓ - j) * N.choose (ℓ - j)) * Fintype.card (UColl P₀ k j) := by gcongr
      _ = (1 + (ℓ - j)) * (b * Fintype.card (UColl P₀ k j) * N.choose (ℓ - j)) := by ring
      _ ≤ (ℓ + 1) * (b * Fintype.card (UColl P₀ k j) * N.choose (ℓ - j)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [← hcard, ← hratio]; ring

/-! ## Lemma 6.14 -/

/-- **`‖Υ◦_j ψ'_t‖ = 1`** [Bel26, (3.30), (6.15)], in the Fourier basis. -/
private lemma qp_unit {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {O W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W)
    (t : ℕ) :
    ∑ p, ∑ μ' : UColl P₀ k j, foldSq (ProfColl.part μ') Set.univ
        (fourierCoeff fun x => (unifZ n q).jointZqState id A t x p)
      = Fintype.card (UColl P₀ k j) := by
  have := nonempty_uColl h hj1 hjk
  have h1 := jNormSq_knowOp_mul (ProfColl.part (n := n) (s := splitProfile P₀.profile k j))
    (fun _ => Set.univ) univ ((unifZ n q).jointZqState id A t)
  simp only [mem_univ, ↓reduceIte, knowOp_univ isFullProduct_uniform] at h1
  rw [xferOp_mul_jointZqState isFullProduct_uniform, jNormSq_jointZqState] at h1
  have hU : (0 : ℝ) < Fintype.card (UColl P₀ k j) := by exact_mod_cast Fintype.card_pos
  field_simp at h1
  linarith

/-- Lemma 6.14 for any joint vector `ψ` with `‖Υ◦_j ψ‖ = 1` for `j ∈ [1, ℓ]`. -/
private lemma qp_jNormSq_xiMask_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {W : Type} [Fintype W]
    [DecidableEq W] (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W))
    (hunit : ∀ j ∈ Icc 1 ℓ, ∑ p, ∑ μ' : UColl P₀ k j, foldSq (ProfColl.part μ') Set.univ
        (fourierCoeff fun x => ψ x p) = Fintype.card (UColl P₀ k j)) :
    jNormSq (xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
        (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
          rType (hlKnow hlCollHl) * ψ))
      ≤ k * 4 ^ k / m := by
  have hk := h.two_le
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hH : (0 : ℝ) < Fintype.card (HlColl P₀ k ℓ) := by exact_mod_cast Fintype.card_pos
  let F : ℕ → QBasis (Fin n) (ZMod q) W → ℝ := fun j p =>
    ∑ μ' : UColl P₀ k j, foldSq (ProfColl.part μ') Set.univ (fourierCoeff fun x => ψ x p)
  have hF0 : ∀ j p, 0 ≤ F j p := fun j p => sum_nonneg fun _ _ => zero_le_foldSq _ _ _
  have hcol : ∀ p : QBasis (Fin n) (ZMod q) W,
      qNormSq (fun ω => xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
        (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
          rType (hlKnow hlCollHl) * ψ) ω p)
      ≤ 1 / (Fintype.card (HlColl P₀ k ℓ) : ℝ)
        * (2 ^ ℓ * ∑ j ∈ Icc 1 ℓ, (qpN P₀ k ℓ j : ℝ) * F j p) := by
    rintro ⟨_ | i, c, w⟩
    · have h0 : (fun ω => xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
          (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
            rType (hlKnow hlCollHl) * ψ) ω (none, c, w)) = 0 := by
        funext ω
        simp [xiMask, hlXi]
      rw [h0]
      simp only [qNormSq, Pi.zero_apply, map_zero, sum_const_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hF0 j _)))
    · have h1 := qNormSq_knowOp_mulVec (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ))
        (hlKnow hlCollHl) (univ.filter (fun μ => i ∈ hlCollHl μ)) (fun x => ψ x (some i, c, w))
      have h2 : (fun ω => xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
          (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
            rType (hlKnow hlCollHl) * ψ) ω (some i, c, w))
          = fun ω => if rType ω.1 ∈ univ.filter (fun μ => i ∈ hlCollHl μ) then
            (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
              rType (hlKnow hlCollHl) *ᵥ fun x => ψ x (some i, c, w)) ω else 0 := by
        funext ω
        simp [xiMask, hlXi, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h2, h1]
      gcongr
      exact qp_column_le h hℓ hℓk i _
  have hfin : ∑ j ∈ Icc 1 ℓ, 2 ^ ℓ * (ℓ.choose j * (ℓ + 1)) ≤ k * 4 ^ k := by
    have h1 : ∑ j ∈ Icc 1 ℓ, ℓ.choose j ≤ 2 ^ ℓ := by
      rw [← Nat.sum_range_choose]
      exact sum_le_sum_of_subset fun j hj => mem_range.2 (by have := mem_Icc.1 hj; omega)
    calc ∑ j ∈ Icc 1 ℓ, 2 ^ ℓ * (ℓ.choose j * (ℓ + 1))
        = 2 ^ ℓ * (ℓ + 1) * ∑ j ∈ Icc 1 ℓ, ℓ.choose j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ 2 ^ ℓ * (ℓ + 1) * 2 ^ ℓ := by gcongr
      _ = (ℓ + 1) * 4 ^ ℓ := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
          ring
      _ ≤ k * 4 ^ k := by
          gcongr
          · omega
          · omega
  rw [jNormSq_eq_sum_qNormSq_col]
  calc _ ≤ ∑ p : QBasis (Fin n) (ZMod q) W, 1 / (Fintype.card (HlColl P₀ k ℓ) : ℝ)
        * (2 ^ ℓ * ∑ j ∈ Icc 1 ℓ, (qpN P₀ k ℓ j : ℝ) * F j p) := sum_le_sum fun p _ => hcol p
    _ = ∑ p : QBasis (Fin n) (ZMod q) W, ∑ j ∈ Icc 1 ℓ,
        (2 ^ ℓ * qpN P₀ k ℓ j / Fintype.card (HlColl P₀ k ℓ) : ℝ) * F j p := by
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ Icc 1 ℓ, (2 ^ ℓ * qpN P₀ k ℓ j / Fintype.card (HlColl P₀ k ℓ) : ℝ)
        * ∑ p : QBasis (Fin n) (ZMod q) W, F j p := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ = ∑ j ∈ Icc 1 ℓ, (2 ^ ℓ * qpN P₀ k ℓ j / Fintype.card (HlColl P₀ k ℓ) : ℝ)
        * Fintype.card (UColl P₀ k j) := sum_congr rfl fun j hj => by rw [hunit j hj]
    _ ≤ ∑ j ∈ Icc 1 ℓ, (2 ^ ℓ * (ℓ.choose j * (ℓ + 1)) : ℝ) / m := by
        refine sum_le_sum fun j hj => ?_
        have hc : (m : ℝ) * qpN P₀ k ℓ j * Fintype.card (UColl P₀ k j)
            ≤ ℓ.choose j * (ℓ + 1) * Fintype.card (HlColl P₀ k ℓ) := by
          exact_mod_cast qp_arith h hℓk hj
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hH hm]
        calc (2 : ℝ) ^ ℓ * qpN P₀ k ℓ j * Fintype.card (UColl P₀ k j) * m
            = 2 ^ ℓ * (m * qpN P₀ k ℓ j * Fintype.card (UColl P₀ k j)) := by ring
          _ ≤ 2 ^ ℓ * (ℓ.choose j * (ℓ + 1) * Fintype.card (HlColl P₀ k ℓ)) := by gcongr
          _ = _ := by ring
    _ = (∑ j ∈ Icc 1 ℓ, (2 ^ ℓ * (ℓ.choose j * (ℓ + 1)) : ℝ)) / m := (sum_div _ _ _).symm
    _ ≤ k * 4 ^ k / m := by
        gcongr
        exact_mod_cast hfin

/-- **Lemma 6.14** [Bel26]: for the collection `M_ℓ` with `1 ≤ ℓ ≤ k − 1`, after `t` phase
queries, `‖ΞΥ⁺_ℓ ψ'_t‖² ≤ k 4^k / m`. -/
theorem jNormSq_xiMask_knowOp_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNormSq (xiMask (hlXi (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl)
        (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
          rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t))
      ≤ k * 4 ^ k / m :=
  qp_jNormSq_xiMask_le h hℓ hℓk _ fun j hj =>
    qp_unit h (mem_Icc.1 hj).1 (by have := (mem_Icc.1 hj).2; omega) A t

end QuantumQueryProblems.KDistinctness.Lower
