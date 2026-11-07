import QuantumQueryProblems.KDistinctness.Lower.AntiConcentration
import QuantumQueryProblems.KDistinctness.Lower.QueryProfile
import QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness: the search lower bound

[Bel26, Sections 6.1, 6.6, Theorems 6.15 and 6.16]: finding the `k` equal elements in an input
`x ∈ Z_qⁿ` with exactly one `k`-subset of equal elements. For constant `k` and `q ≥ n²`, constant
success needs `Ω(n^{(3·2^{k−2}−1)/(2^k−1)}) = Ω(n^{3/4 − 1/(4(2^k−1))})` queries, even when the
number of `ℓ`-tuples of equal elements is known for every `ℓ < k`.

**The setting.** A hard partition `P₀` (`IsKDPart k m P₀`): one `k`-block, blocks of size at most
`k`, at least `m` blocks of each size `ℓ ∈ [1, k − 1]`. The collections (`Orbit.lean`):
`M_k = Orbit P₀` with the knowledge of finding `k` equal elements (`kKnow k`); `M_ℓ = HlColl P₀ k ℓ`
with the supersets of the highlighted block (`hlKnow hlCollHl`); `M◦_ℓ = UColl P₀ k ℓ`.

**The knowledge** (Theorem 6.15). Write `e_ℓ = 2 − 2^{1−ℓ}` and `D = k 2^{k+3}`. For `t ≤ m`:
* `‖Υ⁺₁ψ'_t‖² ≤ t/m` (`kd_knowOp_one_le`, (6.17), Lemma 6.8 with `s = #singletons of μ₁ ≥ m`);
* `‖Ψ^∂_{ℓ+1}ψ‖² ≤ (k/m)‖Υ⁺_ℓψ‖²` (`kd_gainOp_le`, `kd_gainOp_top_le`, Corollary 6.7: Lemma 6.6
  with `|M_ℓ|/|M_{ℓ+1}| = (ℓ+1)/(s + k − ℓ)` from Claim 6.5);
* `‖Υ⁺_ℓψ'_t‖² ≤ D^{ℓ−1} (t/m)^{e_ℓ}` for `1 ≤ ℓ ≤ k − 1` (`kd_knowledge_level`), by induction
  on `ℓ` with the refined query-gain bound [Bel26, Lemma 6.13] and Lemma 6.14
  (`jNormSq_xiMask_knowOp_le`);
* `‖Υ⁺_kψ'_t‖ ≤ D^k t^{2−2^{1−k}} / m^{3/2−2^{1−k}}` (`kd_knowledge`), by the knowledge bound
  [Bel26, Corollary 3.24], since the refined bound does not apply at the top level.

**The relaxed problem** (`kd_relaxed_zq`): the framework [Bel26, Lemma 3.18] with Theorem 5.4
(`antiConc_singletons`, `b = k`, `s = m`) and Theorem 6.15.

**The strict problem** (`strict_le_relaxed_zq`, [Bel26, Proposition 4.4]): for every partition
`P₀`, `k ≥ 1` and `q ≥ n²`, the average success over the strict inputs of the orbit of `P₀` is at
most twice the relaxed average.

**The endpoints** (Theorem 6.16), with explicit constants:
* for a hard partition with `m ≥ 4k` and `q ≥ n²`, the average success `σ` over its strict
  inputs satisfies `√σ ≤ √(2k(4k)^k n^{k−1}/m^k) + 2D^k t^{2−2^{1−k}}/m^{3/2−2^{1−k}}` with `t`
  phase queries (`theorem_6_16_profile_zq`), and `8D^k` in place of `2D^k` with `t` value
  queries (`theorem_6_16_profile_std`);
* success `2/3` on every strict input of a hard partition with `13k(4k)^k n^{k−1} ≤ m^k` needs
  `m^β/(5D^k)` phase or `m^β/(10D^k)` value queries, `β = (3·2^{k−2}−1)/(2^k−1)`
  (`theorem_6_16_profile_zq_two_thirds`, `theorem_6_16_profile_std_two_thirds`);
* **Theorem 6.16**: for `n ≥ (8k)^{3k}` and `q ≥ n²`, success `2/3` on every input with exactly
  one `k`-subset of equal elements needs `n^β/D^{k+1}` phase queries (`theorem_6_16_zq`) or
  `n^β/(2D^{k+1})` value queries (`theorem_6_16_std`); `β = 3/4 − 1/(4(2^k − 1))`
  (`kd_exponent_eq`).

The output is a subset of `[n]`; it is valid when it is a set of `k` equal elements
(`IsKEqual k`). On an input with exactly one such set, that set is the only valid output.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-! ## The knowledge (Theorem 6.15) -/

/-! ## Counting singletons -/

/-- A hard partition has at least `m` singletons. -/
private lemma kn_le_numBlocks_one {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    m ≤ P₀.numBlocks 1 :=
  h.le_numBlocks 1 (mem_Icc.2 ⟨le_rfl, by have := h.two_le; omega⟩)

/-- Every partition of `M◦₁` has at least `m` singletons. -/
private lemma kn_le_singletons_uColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (ν : UColl P₀ k 1) : m ≤ (ProfColl.part ν).singletons.card := by
  have hk := h.two_le
  rw [Part.card_singletons, ← Part.count_profile, ProfColl.part, ν.2, splitProfile,
    Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne (by omega),
    Part.count_profile]
  have := kn_le_numBlocks_one h
  omega

/-- **(6.17)** [Bel26, Lemma 6.8 for `M₁` and `M◦₁`]: after `t` phase queries,
`‖Υ⁺₁ψ'_t‖² ≤ t/m`. -/
theorem kd_knowOp_one_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k 1)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := 1)) q) rRead
        rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t)
      ≤ t / m := by
  have : Nonempty (UColl P₀ k 1) := nonempty_uColl h le_rfl (by have := h.two_le; omega)
  have hL := jNormSq_knowOp_singleton_le (ProfColl.part (s := splitProfile P₀.profile k 1))
    (hlCollPart (P₀ := P₀) (k := k) (ℓ := 1)) hlCollHl (fun μ => ⟨μ.1.1, μ.2.1⟩) h.pos
    (fun _ => rfl)
    (fun μ => by
      obtain ⟨a, ha⟩ := card_eq_one.1 μ.2.2.2
      exact ⟨a, ha, ha ▸ μ.2.2.1⟩)
    (fun ν a ha => ⟨⟨(ν.1, {a}), ν.2, ha, card_singleton a⟩, ⟨rfl, rfl⟩, by
      rintro μ ⟨h1, h2⟩
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val h1
      · exact h2⟩)
    (kn_le_singletons_uColl h) t ((unifZ n q).jointZqState id A t)
    (recLe_mul_jointZqState isFullProduct_uniform A t)
  rwa [xferOp_mul_jointZqState isFullProduct_uniform, jNormSq_jointZqState, mul_one] at hL

/-! ## Splitting an element off the highlighted block -/

/-- Splitting `i` off the block `B` determines the partition and the block, given `B \ {i}`. -/
private lemma kn_eq_of_splitPart_eq {Q Q' : Part n} {B B' : Finset (Fin n)} {i : Fin n}
    (hB : B ∈ Q.parts) (hi : i ∈ B) (h2 : 2 ≤ B.card) (hB' : B' ∈ Q'.parts) (hi' : i ∈ B')
    (h2' : 2 ≤ B'.card) (he : B.erase i = B'.erase i)
    (hs : splitPart Q hB hi h2 = splitPart Q' hB' hi' h2') : Q = Q' ∧ B = B' := by
  have hBB : B = B' := by rw [← insert_erase hi, ← insert_erase hi', he]
  subst hBB
  refine ⟨?_, rfl⟩
  have hC : B.erase i ∈ (splitPart Q hB hi h2).parts := by
    rw [splitPart_parts]; exact mem_insert_self _ _
  have hI : {i} ∈ (splitPart Q hB hi h2).parts := by
    rw [splitPart_parts]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hC' : B.erase i ∈ (splitPart Q' hB' hi' h2').parts := hs ▸ hC
  have hI' : {i} ∈ (splitPart Q' hB' hi' h2').parts := hs ▸ hI
  have key : ∀ (S S' : Part n), S = S' → ∀ (hC : B.erase i ∈ S.parts) (hI : {i} ∈ S.parts)
      (hC' : B.erase i ∈ S'.parts) (hI' : {i} ∈ S'.parts),
      mergePart S hC hI = mergePart S' hC' hI' := by
    rintro S _ rfl _ _ _ _
    rfl
  rw [← mergePart_splitPart hB hi h2 hC hI, ← mergePart_splitPart hB' hi' h2' hC' hI']
  exact key _ _ hs _ _ _ _

/-- The highlighted block of a type of `M_{ℓ+1}` has at least two elements. -/
private lemma kn_two_le_card {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (μ : HlColl P₀ k (ℓ + 1)) :
    2 ≤ μ.1.2.card := by
  rw [μ.2.2.2]; omega

/-- The profile of `M_{ℓ+1}` split at the highlighted block is the profile of `M_ℓ`. -/
private lemma kn_profile_split {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (μ : HlColl P₀ k (ℓ + 1)) {i : Fin n} (hi : i ∈ μ.1.2) :
    (splitPart μ.1.1 μ.2.2.1 hi (kn_two_le_card hℓ μ)).profile
      = splitProfile P₀.profile k ℓ := by
  rw [profile_splitPart, μ.2.2.2, μ.2.1, Nat.add_sub_cancel, split_splitProfile hℓk]

/-- Splitting `i` off the highlighted block of a type of `M_{ℓ+1}` gives a type of `M_ℓ`. -/
private def knSplit {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (μ : HlColl P₀ k (ℓ + 1)) {i : Fin n} (hi : i ∈ μ.1.2) : HlColl P₀ k ℓ :=
  ⟨(splitPart μ.1.1 μ.2.2.1 hi (kn_two_le_card hℓ μ), μ.1.2.erase i),
    kn_profile_split hℓ hℓk μ hi, by rw [splitPart_parts]; exact mem_insert_self _ _,
    by rw [card_erase_of_mem hi, μ.2.2.2, Nat.add_sub_cancel]⟩

/-- `knSplit` splits `i` off the highlighted block. -/
private lemma knSplit_spec {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (μ : HlColl P₀ k (ℓ + 1)) {i : Fin n} (hi : i ∈ μ.1.2) :
    IsSplitOff (hlCollPart μ) (hlCollHl μ) i (hlCollPart (knSplit hℓ hℓk μ hi))
      ∧ hlCollHl (knSplit hℓ hℓk μ hi) = (hlCollHl μ).erase i :=
  ⟨⟨μ.2.2.1, hi, kn_two_le_card hℓ μ, splitPart_parts μ.2.2.1 hi (kn_two_le_card hℓ μ)⟩, rfl⟩

/-- Splitting at the highlighted block of `M_{ℓ+1}`, and a default outside it. -/
private noncomputable def knSp {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    [Nonempty (HlColl P₀ k ℓ)] (μ : HlColl P₀ k (ℓ + 1)) (i : Fin n) : HlColl P₀ k ℓ :=
  if hi : i ∈ μ.1.2 then knSplit hℓ hℓk μ hi else Classical.arbitrary _

/-- `knSp` is `knSplit` on the highlighted block. -/
private lemma knSp_of_mem {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    [Nonempty (HlColl P₀ k ℓ)] (μ : HlColl P₀ k (ℓ + 1)) {i : Fin n} (hi : i ∈ μ.1.2) :
    knSp hℓ hℓk μ i = knSplit hℓ hℓk μ hi := by
  simp only [knSp, hi, ↓reduceDIte]

/-- Splitting `i` off the highlighted block is injective. -/
private lemma knSp_injOn {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    [Nonempty (HlColl P₀ k ℓ)] (i : Fin n) :
    Set.InjOn (fun μ => knSp hℓ hℓk μ i) {μ : HlColl P₀ k (ℓ + 1) | i ∈ hlCollHl μ} := by
  intro μ hμ μ' hμ' he
  have hi : i ∈ μ.1.2 := hμ
  have hi' : i ∈ μ'.1.2 := hμ'
  have he' : knSplit hℓ hℓk μ hi = knSplit hℓ hℓk μ' hi' := by
    rw [← knSp_of_mem hℓ hℓk μ hi, ← knSp_of_mem hℓ hℓk μ' hi']
    exact he
  have h1 : splitPart μ.1.1 μ.2.2.1 hi (kn_two_le_card hℓ μ)
      = splitPart μ'.1.1 μ'.2.2.1 hi' (kn_two_le_card hℓ μ') :=
    congrArg (fun ν : HlColl P₀ k ℓ => ν.1.1) he'
  have h2 : μ.1.2.erase i = μ'.1.2.erase i := congrArg (fun ν : HlColl P₀ k ℓ => ν.1.2) he'
  obtain ⟨hQQ, hBB⟩ := kn_eq_of_splitPart_eq _ _ _ _ _ _ h2 h1
  exact Subtype.ext (Prod.ext hQQ hBB)

/-- The ratio `|M_ℓ|/|M_{ℓ+1}| = (ℓ + 1)/(s + k − ℓ)` is at most `k/m`. -/
private lemma kn_card_ratio {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) :
    (Fintype.card (HlColl P₀ k ℓ) : ℝ) / Fintype.card (HlColl P₀ k (ℓ + 1)) ≤ k / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hc := succ_mul_card_hlColl h hℓ hℓk
  have hs := kn_le_numBlocks_one h
  have h2 : 0 < Fintype.card (HlColl P₀ k (ℓ + 1)) :=
    @Fintype.card_pos _ _ (nonempty_hlColl h (by omega) (by omega))
  have hN : Fintype.card (HlColl P₀ k ℓ) * m ≤ k * Fintype.card (HlColl P₀ k (ℓ + 1)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ℓ + 1 by omega)
    calc (ℓ + 1) * (Fintype.card (HlColl P₀ k ℓ) * m)
        = ((ℓ + 1) * m) * Fintype.card (HlColl P₀ k ℓ) := by ring
      _ ≤ (k * (P₀.numBlocks 1 + k - ℓ)) * Fintype.card (HlColl P₀ k ℓ) := by
          gcongr
          · omega
          · omega
      _ = (ℓ + 1) * (k * Fintype.card (HlColl P₀ k (ℓ + 1))) := by rw [mul_left_comm, hc]; ring
  rw [div_le_div_iff₀ (by exact_mod_cast h2) hm]
  exact_mod_cast hN

/-- **Corollary 6.7** [Bel26, Lemma 6.6 for `M_{ℓ+1}` and `M_ℓ`], for `ℓ + 1 ≤ k − 1`:
`‖Ψ^∂_{ℓ+1}ψ‖² ≤ (k/m)‖Υ⁺_ℓψ‖²`. -/
theorem kd_gainOp_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) [Nonempty (HlColl P₀ k (ℓ + 1))] [Nonempty (HlColl P₀ k ℓ)]
    {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1)) q)
        rRead rType (hlKnow hlCollHl) ψ)
      ≤ (k / m : ℝ) * jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead rType
          (hlKnow hlCollHl) * ψ) := by
  have hℓk' : ℓ + 1 ≤ k := by omega
  have hL := jNormSq_gainOp_le_of_isSplitOff (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1))
    hlCollHl (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) hlCollHl (knSp hℓ hℓk')
    (fun μ i hi => by
      rw [knSp_of_mem hℓ hℓk' μ hi]
      exact knSplit_spec hℓ hℓk' μ hi)
    (knSp_injOn hℓ hℓk')
    ψ
  exact hL.trans (mul_le_mul_of_nonneg_right (kn_card_ratio h hℓ hℓk) (jNormSq_nonneg _))

/-! ## The top level: the orbit of `P₀` -/

/-- The block of size `k` of a type of the orbit of `P₀` (unique for a hard `P₀`). -/
private def knTopHl (P₀ : Part n) (k : ℕ) (μ : Orbit P₀) : Finset (Fin n) :=
  ((orbitPart P₀ μ).parts.filter fun B => B.card = k).sup id

/-- A type of the orbit of a hard partition has exactly one block of size `k`. -/
private lemma kn_filter_eq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀) :
    ((orbitPart P₀ μ).parts.filter fun B => B.card = k) = {knTopHl P₀ k μ} := by
  have hc : ((orbitPart P₀ μ).parts.filter fun B => B.card = k).card = 1 := by
    have h1 := Part.count_profile (orbitPart P₀ μ) k
    rw [orbitPart, ProfColl.part, μ.2, Part.count_profile, h.numBlocks_k] at h1
    exact h1.symm
  obtain ⟨B, hB⟩ := card_eq_one.1 hc
  rw [knTopHl, hB, sup_singleton, id]

/-- The `k`-block is a block of size `k`. -/
private lemma knTopHl_mem_filter {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (μ : Orbit P₀) :
    knTopHl P₀ k μ ∈ (orbitPart P₀ μ).parts.filter fun B => B.card = k := by
  rw [kn_filter_eq h μ]
  exact mem_singleton_self _

/-- The `k`-block is a block. -/
private lemma knTopHl_mem {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀) :
    knTopHl P₀ k μ ∈ (orbitPart P₀ μ).parts :=
  (mem_filter.1 (knTopHl_mem_filter h μ)).1

/-- The `k`-block has `k` elements. -/
private lemma knTopHl_card {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀) :
    (knTopHl P₀ k μ).card = k :=
  (mem_filter.1 (knTopHl_mem_filter h μ)).2

/-- The `k`-block has at least two elements. -/
private lemma knTopHl_two_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀) :
    2 ≤ (knTopHl P₀ k μ).card := by
  rw [knTopHl_card h μ]; exact h.two_le

/-- The blocks of a type of the orbit of a hard partition have at most `k` elements. -/
private lemma kn_card_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀)
    {B : Finset (Fin n)} (hB : B ∈ (orbitPart P₀ μ).parts) : B.card ≤ k := by
  have hmem : B.card ∈ P₀.profile := by
    rw [← μ.2]
    exact Multiset.mem_map_of_mem _ hB
  obtain ⟨B', hB', he⟩ := Multiset.mem_map.1 hmem
  rw [← he]
  exact h.card_le B' hB'

/-- On the orbit of a hard partition, finding `k` equal elements is knowing the `k`-block. -/
private lemma kn_kKnow_eq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    kKnow k (orbitPart P₀) = hlKnow (knTopHl P₀ k) := by
  funext μ
  ext S
  simp only [kKnow, hlKnow, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, hk⟩
    have hBk := kn_card_le h μ hB
    have hsub : B ∩ S = B :=
      eq_of_subset_of_card_le inter_subset_left (hBk.trans hk)
    have hcard : B.card = k := le_antisymm hBk (hk.trans (card_le_card inter_subset_left))
    have hmem : B ∈ (orbitPart P₀ μ).parts.filter fun B => B.card = k := mem_filter.2 ⟨hB, hcard⟩
    rw [kn_filter_eq h μ, mem_singleton] at hmem
    rw [← hmem, ← hsub]
    exact inter_subset_right
  · intro hS
    refine ⟨knTopHl P₀ k μ, knTopHl_mem h μ, ?_⟩
    rw [inter_eq_left.2 hS, knTopHl_card h μ]

/-- The profile of the orbit split at the `k`-block is the profile of `M_{k−1}`. -/
private lemma kn_profile_top {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    (k - 1) ::ₘ 1 ::ₘ P₀.profile.erase k = splitProfile P₀.profile k (k - 1) := by
  have hk := h.two_le
  have hmem : k ∈ P₀.profile := by
    rw [← Multiset.count_pos, Part.count_profile, h.numBlocks_k]
    exact one_pos
  have hs : splitProfile P₀.profile k k = P₀.profile := by
    rw [splitProfile, Nat.sub_self, Multiset.replicate_zero, add_zero, add_comm,
      Multiset.singleton_add, Multiset.cons_erase hmem]
  have := split_splitProfile (s := P₀.profile) (k := k) (ℓ := k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k), hs] at this

/-- Splitting `i` off the `k`-block of a type of the orbit gives a type of `M_{k−1}`. -/
private def knTopSplit {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀) {i : Fin n}
    (hi : i ∈ knTopHl P₀ k μ) : HlColl P₀ k (k - 1) :=
  ⟨(splitPart (orbitPart P₀ μ) (knTopHl_mem h μ) hi (knTopHl_two_le h μ),
      (knTopHl P₀ k μ).erase i),
    by rw [profile_splitPart, knTopHl_card h μ, orbitPart, ProfColl.part, μ.2, kn_profile_top h],
    by rw [splitPart_parts]; exact mem_insert_self _ _,
    by rw [card_erase_of_mem hi, knTopHl_card h μ]⟩

/-- `knTopSplit` splits `i` off the `k`-block. -/
private lemma knTopSplit_spec {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (μ : Orbit P₀)
    {i : Fin n} (hi : i ∈ knTopHl P₀ k μ) :
    IsSplitOff (orbitPart P₀ μ) (knTopHl P₀ k μ) i (hlCollPart (knTopSplit h μ hi))
      ∧ hlCollHl (knTopSplit h μ hi) = (knTopHl P₀ k μ).erase i :=
  ⟨⟨knTopHl_mem h μ, hi, knTopHl_two_le h μ,
    splitPart_parts (knTopHl_mem h μ) hi (knTopHl_two_le h μ)⟩, rfl⟩

/-- Splitting at the `k`-block, and a default outside it. -/
private noncomputable def knTopSp {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k (k - 1))] (μ : Orbit P₀) (i : Fin n) : HlColl P₀ k (k - 1) :=
  if hi : i ∈ knTopHl P₀ k μ then knTopSplit h μ hi else Classical.arbitrary _

/-- `knTopSp` is `knTopSplit` on the `k`-block. -/
private lemma knTopSp_of_mem {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k (k - 1))] (μ : Orbit P₀) {i : Fin n} (hi : i ∈ knTopHl P₀ k μ) :
    knTopSp h μ i = knTopSplit h μ hi := by
  simp only [knTopSp, hi, ↓reduceDIte]

/-- Splitting `i` off the `k`-block is injective. -/
private lemma knTopSp_injOn {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k (k - 1))] (i : Fin n) :
    Set.InjOn (fun μ => knTopSp h μ i) {μ : Orbit P₀ | i ∈ knTopHl P₀ k μ} := by
  intro μ hμ μ' hμ' he
  have hi : i ∈ knTopHl P₀ k μ := hμ
  have hi' : i ∈ knTopHl P₀ k μ' := hμ'
  have he' : knTopSplit h μ hi = knTopSplit h μ' hi' := by
    rw [← knTopSp_of_mem h μ hi, ← knTopSp_of_mem h μ' hi']
    exact he
  have h1 : splitPart (orbitPart P₀ μ) (knTopHl_mem h μ) hi (knTopHl_two_le h μ)
      = splitPart (orbitPart P₀ μ') (knTopHl_mem h μ') hi' (knTopHl_two_le h μ') :=
    congrArg (fun ν : HlColl P₀ k (k - 1) => ν.1.1) he'
  have h2 : (knTopHl P₀ k μ).erase i = (knTopHl P₀ k μ').erase i :=
    congrArg (fun ν : HlColl P₀ k (k - 1) => ν.1.2) he'
  obtain ⟨hQQ, -⟩ := kn_eq_of_splitPart_eq _ _ _ _ _ _ h2 h1
  exact Subtype.ext hQQ

/-- The ratio `|M_{k−1}|/|M_k| = k/(s + 1)` is at most `k/m`. -/
private lemma kn_card_ratio_top {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    (Fintype.card (HlColl P₀ k (k - 1)) : ℝ) / Fintype.card (Orbit P₀) ≤ k / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hc := mul_card_orbit h
  have hs := kn_le_numBlocks_one h
  have h2 : 0 < Fintype.card (Orbit P₀) := Fintype.card_pos
  have hN : Fintype.card (HlColl P₀ k (k - 1)) * m ≤ k * Fintype.card (Orbit P₀) := by
    rw [hc, mul_comm]
    gcongr
    omega
  rw [div_le_div_iff₀ (by exact_mod_cast h2) hm]
  exact_mod_cast hN

/-- **Corollary 6.7** at the top [Bel26, Lemma 6.6 for `M_k` and `M_{k−1}`]:
`‖Ψ^∂_kψ‖² ≤ (k/m)‖Υ⁺_{k−1}ψ‖²`, where `M_k` has the knowledge of finding `k` equal elements. -/
theorem kd_gainOp_top_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k (k - 1))] {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
        (kKnow k (orbitPart P₀)) ψ)
      ≤ (k / m : ℝ) * jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := k - 1)) q) rRead rType
          (hlKnow hlCollHl) * ψ) := by
  rw [kn_kKnow_eq h]
  have hL := jNormSq_gainOp_le_of_isSplitOff (orbitPart P₀) (knTopHl P₀ k)
    (hlCollPart (P₀ := P₀) (k := k) (ℓ := k - 1)) hlCollHl (knTopSp h)
    (fun μ i hi => by
      rw [knTopSp_of_mem h μ hi]
      exact knTopSplit_spec h μ hi)
    (knTopSp_injOn h) ψ
  exact hL.trans (mul_le_mul_of_nonneg_right (kn_card_ratio_top h) (jNormSq_nonneg _))

/-! ## The phase-model joint states -/

/-- The joint state recursion (phase oracle): `ψ'_{t+1} = U_{t+1} O ψ'_t`. -/
private lemma kn_jointZqState_succ {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    (unifZ n q).jointZqState id A (t + 1)
      = wsOp (A.step (t + 1)) (jOracle phaseZqOracleMat
          (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q))
          ((unifZ n q).jointZqState id A t)) := by
  funext x
  simp only [FinDist.jointZqState, FinDist.ofWvec, wsOp, jOracle, zqState_succ,
    Matrix.mulVec_smul, id]

/-- An operator on the problem side does not see the algorithm's unitary:
`‖Bψ'_{t+1}‖ = ‖B O ψ'_t‖`. -/
private lemma kn_jNormSq_mul_succ {Y : Type} [Fintype Y] [DecidableEq Y] {O W : Type}
    [Fintype W] [DecidableEq W] (B : Matrix Y (unifZ n q).Supp ℂ)
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNormSq (B * (unifZ n q).jointZqState id A (t + 1))
      = jNormSq (B * jOracle phaseZqOracleMat (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q))
          ((unifZ n q).jointZqState id A t)) := by
  rw [kn_jointZqState_succ, mul_wsOp, jNormSq_wsOp_of_mem_unitaryGroup (A.step_unitary _)]

/-- No knowledge at the start. -/
private lemma kn_jNormSq_knowOp_zero {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (part : M → Part n) {L : M → Set (Finset (Fin n))} (hL : IsKnowledgeSystem L) {O W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) :
    jNormSq (knowOp (unifZ n q) (relaxedDist part q) rRead rType L
      * (unifZ n q).jointZqState id A 0) = 0 := by
  rw [knowOp_mul_ket_smul isFullProduct_uniform hL (A.step 0 *ᵥ A.init)
    ((unifZ n q).jointZqState id A 0) fun _ => rfl, ← jNorm_sq, jNorm_zero]
  norm_num

/-! ## The knowledge recursion -/

/-- From `g² ≤ s a` and `a ≤ C R²`: `g ≤ √s √C R`. -/
private lemma kn_le_of_sq_le {g s a C R : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (h : g ^ 2 ≤ s * a) (ha : a ≤ C * R ^ 2) :
    g ≤ Real.sqrt s * Real.sqrt C * R := by
  refine (sq_le_sq₀ hg (by positivity)).1 ?_
  calc g ^ 2 ≤ s * a := h
    _ ≤ s * (C * R ^ 2) := mul_le_mul_of_nonneg_left ha hs
    _ = (Real.sqrt s * Real.sqrt C * R) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hC]
        ring

/-- The arithmetic of one step of the knowledge recursion. -/
private lemma kn_step_arith {k : ℕ} {M C R Kn Kj x g₁ g₂ a b : ℝ} (hM : 0 < M) (hC : 1 ≤ C)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hinc : Kn - Kj ≤ 2 * x * (g₁ + g₂) + (g₁ + g₂) ^ 2)
    (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ k * 4 ^ k / M)
    (hg₁0 : 0 ≤ g₁) (hg₁ : g₁ ^ 2 ≤ k / M * a) (hg₂0 : 0 ≤ g₂) (hg₂ : g₂ ^ 2 ≤ k / M * b)
    (ha : a ≤ C * R ^ 2) (hb : b ≤ C * R ^ 2) :
    Kn ≤ Kj + k * 2 ^ (k + 3) * C * R / M := by
  have hkM : 0 ≤ (k : ℝ) / M := div_nonneg k.cast_nonneg hM.le
  set u := Real.sqrt ((k : ℝ) / M) with hu
  set c := Real.sqrt C with hc
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = k / M := Real.sq_sqrt hkM
  have hc1 : 1 ≤ c := Real.one_le_sqrt.2 hC
  have hc2 : c ^ 2 = C := Real.sq_sqrt (by linarith)
  have hcC : c ≤ C := by nlinarith
  have hg₁' : g₁ ≤ u * c * R := kn_le_of_sq_le hg₁0 hkM (by linarith) hR0 hg₁ ha
  have hg₂' : g₂ ≤ u * c * R := kn_le_of_sq_le hg₂0 hkM (by linarith) hR0 hg₂ hb
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx' : x ≤ 2 ^ k * u := by
    refine (sq_le_sq₀ hx0 (by positivity)).1 ?_
    rw [mul_pow, hu2, ← h4]
    calc x ^ 2 ≤ k * 4 ^ k / M := hx
      _ = 4 ^ k * (k / M) := by ring
  have hG : g₁ + g₂ ≤ 2 * (u * c * R) := by linarith
  have hG0 : 0 ≤ g₁ + g₂ := by linarith
  have hcR : c * R ≤ C * R := mul_le_mul_of_nonneg_right hcC hR0
  have hR2 : C * R ^ 2 ≤ C * R := by
    have : R ^ 2 ≤ R := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h2k : (4 : ℝ) ≤ 2 ^ (k + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hCR : 0 ≤ C * R := mul_nonneg (by linarith) hR0
  calc Kn ≤ Kj + (2 * x * (g₁ + g₂) + (g₁ + g₂) ^ 2) := by linarith
    _ ≤ Kj + (2 * (2 ^ k * u) * (2 * (u * c * R)) + (2 * (u * c * R)) ^ 2) := by
        gcongr
    _ = Kj + u ^ 2 * (2 ^ (k + 2) * (c * R) + 4 * (c ^ 2 * R ^ 2)) := by ring
    _ ≤ Kj + u ^ 2 * (2 ^ (k + 2) * (C * R) + 2 ^ (k + 2) * (C * R)) := by
        rw [hc2]
        gcongr
    _ = Kj + k * 2 ^ (k + 3) * C * R / M := by
        rw [hu2]
        field_simp
        ring

/-- The highlighted blocks of `M_ℓ`, `ℓ ≥ 1`, give a knowledge system. -/
private lemma kn_isKnowledgeSystem_hl {P₀ : Part n} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsKnowledgeSystem (hlKnow (hlCollHl (P₀ := P₀) (k := k) (ℓ := ℓ))) :=
  isKnowledgeSystem_hlKnow fun μ => card_pos.1 (by rw [hlCollHl, μ.2.2.2]; omega)

/-- **One step of the knowledge recursion** [Bel26, proof of Theorem 6.15]: if
`‖Υ⁺_ℓψ'_j‖², ‖Υ⁺_ℓψ'_{j+1}‖² ≤ C R²` with `C ≥ 1` and `0 ≤ R ≤ 1`, then the knowledge of
`M_{ℓ+1}` grows by at most `k 2^{k+3} C R / m` in the query `j + 1`, by the refined query-gain
bound (Lemma 6.13), Claim 6.12, Lemma 6.14 and Corollary 6.7. -/
private lemma kn_level_step {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) [Nonempty (HlColl P₀ k (ℓ + 1))] [Nonempty (HlColl P₀ k ℓ)]
    {O W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) {C R : ℝ}
    (hC : 1 ≤ C) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (j : ℕ)
    (hj : jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q)
        rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A j) ≤ C * R ^ 2)
    (hj1 : jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q)
        rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A (j + 1)) ≤ C * R ^ 2) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1)) q)
        rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A (j + 1))
      ≤ jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1)) q)
          rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A j)
        + k * 2 ^ (k + 3) * C * R / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have href := jNormSq_knowOp_jOracle_sub_le (ν := relaxedDist hlCollPart q) (read := rRead)
    (type := rType) isFullProduct_uniform (kn_isKnowledgeSystem_hl (P₀ := P₀) (k := k)
      (ℓ := ℓ + 1) (by omega)) isSectorLocal_phaseZqOracleMat
    phaseZqOracleMat_mem_unitaryGroup (hlXi hlCollPart hlCollHl)
    (fun ω i x hn => knowOp_boundary_eq_zero_of_not_hlXi _ _ ω i x hn)
    ((unifZ n q).jointZqState id A j)
  rw [← kn_jNormSq_mul_succ] at href
  have hx := jNormSq_xiMask_knowOp_le h (ℓ := ℓ + 1) (by omega) hℓk A j
  rw [← jNorm_sq] at hx
  have hg₁ := kd_gainOp_le h hℓ hℓk ((unifZ n q).jointZqState id A j)
  rw [← jNorm_sq] at hg₁
  have hg₂ := kd_gainOp_le h hℓ hℓk (jOracle phaseZqOracleMat
    (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q)) ((unifZ n q).jointZqState id A j))
  rw [← jNorm_sq, ← kn_jNormSq_mul_succ] at hg₂
  exact kn_step_arith hm hC hR0 hR1 href (jNorm_nonneg _) hx (jNorm_nonneg _) hg₁
    (jNorm_nonneg _) hg₂ hj hj1

/-- The exponents of the recursion: `1 + e_ℓ/2 = e_{ℓ+1}`, `e_ℓ = 2 − 2/2^ℓ`. -/
private lemma kn_exp_succ (ℓ : ℕ) : (1 : ℝ) + (2 - 2 / 2 ^ ℓ) / 2 = 2 - 2 / 2 ^ (ℓ + 1) := by
  rw [pow_succ]
  field_simp
  ring

/-- The exponents `e_ℓ = 2 − 2/2^ℓ` are nonnegative. -/
private lemma kn_exp_nonneg (ℓ : ℕ) : 0 ≤ (2 : ℝ) - 2 / 2 ^ ℓ := by
  have h1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2 : 2 / 2 ^ ℓ ≤ (2 : ℝ) := div_le_self (by norm_num) h1
  linarith

/-- `D = k 2^{k+3} ≥ 1`. -/
private lemma kn_one_le_D {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ k * 2 ^ (k + 3) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ 2 ^ (k + 3) := one_le_pow₀ (by norm_num)
  nlinarith

/-- The knowledge of `M_ℓ`, by induction on `ℓ`. -/
private lemma kn_level {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ℓ ≤ k - 1 → ∀ [Nonempty (HlColl P₀ k ℓ)] (t : ℕ), t ≤ m →
      jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q)
          rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t)
        ≤ (k * 2 ^ (k + 3) : ℝ) ^ (ℓ - 1) * ((t : ℝ) / m) ^ ((2 : ℝ) - 2 / 2 ^ ℓ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro _ _ t _
    refine (kd_knowOp_one_le h A t).trans (le_of_eq ?_)
    norm_num
  | succ ℓ hℓ ih =>
    intro hℓk _ t ht
    have : Nonempty (HlColl P₀ k ℓ) := nonempty_hlColl h hℓ (by omega)
    have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
    have hD1 := kn_one_le_D (k := k) (by have := h.two_le; omega)
    set D : ℝ := k * 2 ^ (k + 3) with hD
    set C : ℝ := D ^ (ℓ - 1) with hCdef
    set e : ℝ := 2 - 2 / 2 ^ ℓ with he
    set x : ℝ := (t : ℝ) / m with hx
    set R : ℝ := x ^ (e / 2) with hR
    have hC : 1 ≤ C := one_le_pow₀ hD1
    have he0 : 0 ≤ e := kn_exp_nonneg ℓ
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) hm.le
    have hR0 : 0 ≤ R := Real.rpow_nonneg hx0 _
    have hR1 : R ≤ 1 := Real.rpow_le_one hx0 hx1 (by linarith)
    have hR2 : R ^ 2 = x ^ e := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      norm_num
    have hb : ∀ j ≤ t,
        jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q)
          rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A j) ≤ C * R ^ 2 := by
      intro j hj
      refine (ih (by omega) j (hj.trans ht)).trans ?_
      rw [hR2]
      have hjt : (j : ℝ) / m ≤ x := by
        rw [hx]
        gcongr
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjt he0)
        (by linarith)
    have hsum : ∀ j ≤ t,
        jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1)) q)
          rRead rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A j)
          ≤ j * (D * C * R / m) := by
      intro j hj
      induction j with
      | zero =>
        rw [kn_jNormSq_knowOp_zero _ (kn_isKnowledgeSystem_hl (by omega))]
        simp
      | succ j ihj =>
        have h1 := kn_level_step h hℓ hℓk A hC hR0 hR1 j (hb j (by omega)) (hb (j + 1) hj)
        have h2 := ihj (by omega)
        push_cast
        linarith
    refine (hsum t le_rfl).trans (le_of_eq ?_)
    have hDC : D * C = D ^ (ℓ + 1 - 1) := by
      rw [hCdef, ← pow_succ', Nat.sub_add_cancel hℓ, Nat.add_sub_cancel]
    rw [← kn_exp_succ, Real.rpow_add' hx0 (by linarith), Real.rpow_one, ← hR, ← hDC, hx]
    field_simp

/-- **The knowledge of `M_ℓ`** [Bel26, proof of Theorem 6.15]: for `1 ≤ ℓ ≤ k − 1` and `t ≤ m`,
`‖Υ⁺_ℓψ'_t‖² ≤ (k 2^{k+3})^{ℓ−1} (t/m)^{2 − 2^{1−ℓ}}`. -/
theorem kd_knowledge_level {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) {t : ℕ} (ht : t ≤ m) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
        rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t)
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ (ℓ - 1) * ((t : ℝ) / m) ^ ((2 : ℝ) - 2 / 2 ^ ℓ) :=
  kn_level h A ℓ hℓ hℓk t ht

/-- The knowledge of `M_ℓ` at `j ≤ t ≤ m` is at most `D^{ℓ−1} ((t/m)^{e_ℓ/2})²`. -/
private lemma kn_level_le_sq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) {j t : ℕ} (hj : j ≤ t) (ht : t ≤ m) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
        rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A j)
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ (ℓ - 1)
        * (((t : ℝ) / m) ^ (((2 : ℝ) - 2 / 2 ^ ℓ) / 2)) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hx0 : (0 : ℝ) ≤ (t : ℝ) / m := by positivity
  have hsq : (((t : ℝ) / m) ^ (((2 : ℝ) - 2 / 2 ^ ℓ) / 2)) ^ 2
      = ((t : ℝ) / m) ^ ((2 : ℝ) - 2 / 2 ^ ℓ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  refine (kd_knowledge_level h hℓ hℓk A (hj.trans ht)).trans ?_
  rw [hsq]
  have hjt : (j : ℝ) / m ≤ (t : ℝ) / m := by gcongr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjt (kn_exp_nonneg ℓ))
    (by positivity)

/-- The final arithmetic of Theorem 6.15: with `C = D^{k−2}`, `e = e_{k−1}`,
`t · 2√(k/m)√C (t/m)^{e/2} ≤ D^k t^{2 − 2/2^k} / m^{3/2 − 2/2^k}`. -/
private lemma kn_top_arith {k m t : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    (t : ℝ) * (2 * (Real.sqrt ((k : ℝ) / m) * Real.sqrt ((k * 2 ^ (k + 3) : ℝ) ^ (k - 1 - 1))
        * (((t : ℝ) / m) ^ (((2 : ℝ) - 2 / 2 ^ (k - 1)) / 2))))
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  set D : ℝ := k * 2 ^ (k + 3) with hD
  set e : ℝ := (2 : ℝ) - 2 / 2 ^ (k - 1) with he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht' : (0 : ℝ) < t := by exact_mod_cast htp
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkD : (k : ℝ) ≤ D := by
    have : (1 : ℝ) ≤ 2 ^ (k + 3) := one_le_pow₀ (by norm_num)
    nlinarith
  have hD2 : (2 : ℝ) ≤ D := hk'.trans hkD
  have h2k : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have ha : (2 : ℝ) - 2 / 2 ^ k = 1 + e / 2 := by
    rw [he, h2k]
    field_simp
    ring
  have hb : (3 : ℝ) / 2 - 2 / 2 ^ k = 1 / 2 + e / 2 := by
    rw [he, h2k]
    field_simp
    ring
  -- the power of `t` and `m`
  have hpow : (t : ℝ) * (((t : ℝ) / m) ^ (e / 2)) / Real.sqrt m
      = (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
    rw [ha, hb, Real.rpow_add ht', Real.rpow_add hm', Real.rpow_one, Real.sqrt_eq_rpow,
      Real.div_rpow ht'.le hm'.le]
    field_simp
  -- the constant
  have hconst : 2 * Real.sqrt (k * D ^ (k - 1 - 1)) ≤ D ^ k := by
    have h1 : (k : ℝ) * D ^ (k - 1 - 1) ≤ D ^ (k - 1) := by
      calc (k : ℝ) * D ^ (k - 1 - 1) ≤ D * D ^ (k - 1 - 1) :=
            mul_le_mul_of_nonneg_right hkD (by positivity)
        _ = D ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : Real.sqrt (D ^ (k - 1)) ≤ D ^ (k - 1) := by
      have : (1 : ℝ) ≤ D ^ (k - 1) := one_le_pow₀ (by linarith)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc 2 * Real.sqrt (k * D ^ (k - 1 - 1)) ≤ 2 * D ^ (k - 1) := by
          gcongr
          exact (Real.sqrt_le_sqrt h1).trans h2
      _ ≤ D * D ^ (k - 1) := by gcongr
      _ = D ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsplit : Real.sqrt ((k : ℝ) / m) * Real.sqrt (D ^ (k - 1 - 1))
      = Real.sqrt (k * D ^ (k - 1 - 1)) / Real.sqrt m := by
    rw [Real.sqrt_div' _ hm'.le, Real.sqrt_mul (by positivity)]
    ring
  calc (t : ℝ) * (2 * (Real.sqrt ((k : ℝ) / m) * Real.sqrt (D ^ (k - 1 - 1))
        * (((t : ℝ) / m) ^ (e / 2))))
      = 2 * Real.sqrt (k * D ^ (k - 1 - 1))
          * ((t : ℝ) * (((t : ℝ) / m) ^ (e / 2)) / Real.sqrt m) := by
        rw [hsplit]
        ring
    _ ≤ D ^ k * ((t : ℝ) * (((t : ℝ) / m) ^ (e / 2)) / Real.sqrt m) := by
        gcongr
    _ = _ := by rw [hpow, mul_div_assoc]

/-- **k-distinctness, knowledge** [Bel26, Theorem 6.15]: for `t ≤ m` phase queries,
`‖Υ⁺_kψ'_t‖ ≤ (k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem kd_knowledge {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) {t : ℕ} (ht : t ≤ m) :
    jNorm (knowOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
        (kKnow k (orbitPart P₀)) * (unifZ n q).jointZqState id A t)
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  have hk := h.two_le
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have : Nonempty (HlColl P₀ k (k - 1)) := nonempty_hlColl h (by omega) (by omega)
  have hL : IsKnowledgeSystem (kKnow k (orbitPart P₀)) := by
    rw [kn_kKnow_eq h]
    exact isKnowledgeSystem_hlKnow fun μ => card_pos.1 (by rw [knTopHl_card h μ]; omega)
  refine (jNorm_knowOp_jointZqState_le isFullProduct_uniform hL A t).trans ?_
  set C : ℝ := (k * 2 ^ (k + 3) : ℝ) ^ (k - 1 - 1) with hC
  set R : ℝ := ((t : ℝ) / m) ^ (((2 : ℝ) - 2 / 2 ^ (k - 1)) / 2) with hR
  have hkm : (0 : ℝ) ≤ k / m := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hR0 : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hterm : ∀ j ∈ range t,
      jNorm (gainOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
          (kKnow k (orbitPart P₀)) ((unifZ n q).jointZqState id A j))
        + jNorm (gainOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
          (kKnow k (orbitPart P₀))
          (jOracle phaseZqOracleMat (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q))
            ((unifZ n q).jointZqState id A j)))
        ≤ 2 * (Real.sqrt ((k : ℝ) / m) * Real.sqrt C * R) := by
    intro j hj
    have hjt : j + 1 ≤ t := mem_range.1 hj
    have h1 := kd_gainOp_top_le h ((unifZ n q).jointZqState id A j)
    rw [← jNorm_sq] at h1
    have h2 := kd_gainOp_top_le h (jOracle phaseZqOracleMat
      (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q)) ((unifZ n q).jointZqState id A j))
    rw [← jNorm_sq, ← kn_jNormSq_mul_succ] at h2
    rw [two_mul]
    exact add_le_add
      (kn_le_of_sq_le (jNorm_nonneg _) hkm hC0 hR0 h1
        (kn_level_le_sq h (by omega) le_rfl A (by omega) ht))
      (kn_le_of_sq_le (jNorm_nonneg _) hkm hC0 hR0 h2
        (kn_level_le_sq h (by omega) le_rfl A hjt ht))
  calc _ ≤ ∑ _j ∈ range t, 2 * (Real.sqrt ((k : ℝ) / m) * Real.sqrt C * R) := sum_le_sum hterm
    _ = (t : ℝ) * (2 * (Real.sqrt ((k : ℝ) / m) * Real.sqrt C * R)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := kn_top_arith hk h.pos

/-! ## The relaxed and the strict problem -/

/-- **The relaxed problem** [Bel26, Lemma 3.18 with Theorems 5.4 and 6.15]: for `t + k ≤ m`, an
algorithm making `t` phase queries finds the `k`-block with average probability `σ` satisfying
`√σ ≤ √(k 2^k n^{k−1} / C(m − t, k)) + (k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem kd_relaxed_zq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) {t : ℕ} (ht : t + k ≤ m) :
    Real.sqrt ((relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
        (KEqualOut k (orbitPart P₀)))
      ≤ Real.sqrt (k * 2 ^ k * (n : ℝ) ^ (k - 1) / ((m - t).choose k : ℝ))
        + (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  have hk := h.two_le
  have hs : m ≤ P₀.numBlocks 1 := h.le_numBlocks 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
  exact sqrt_avgZqSuccessProb_le_of_knowledge isFullProduct_uniform rType
    (kKnow k (orbitPart P₀)) (KEqualOut k (orbitPart P₀)) A t (Real.sqrt_nonneg _)
    (antiConc_singletons P₀ hk h.card_le hs ht) (kd_knowledge h A (by omega))

/-! ## Level sets and strict inputs -/

/-- The level sets of the lift of injective block values are the blocks. -/
private theorem ep_levelPart_liftBlocks (P : Part n) {z : P.parts → ZMod q}
    (hz : Function.Injective z) : levelPart (liftBlocks P z) = P := by
  refine Part.ext_of_part fun i => Finset.ext fun j => ?_
  rw [mem_part_levelPart, liftBlocks, liftBlocks, hz.eq_iff, Subtype.mk.injEq,
    P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
  exact eq_comm

/-- An input is constant on its level sets. -/
private theorem ep_isBlockConst_levelPart (x : Fin n → ZMod q) : IsBlockConst (levelPart x) x :=
  fun i j hj => (mem_part_levelPart x i j).1 hj

/-- For `k ≥ 1`, a set of `k` equal elements is a `k`-subset of a level set. -/
private theorem ep_isKEqual_iff {k : ℕ} (hk : 1 ≤ k) (x : Fin n → ZMod q) (r : Finset (Fin n)) :
    IsKEqual k x r ↔ r.card = k ∧ ∃ B ∈ (levelPart x).parts, r ⊆ B := by
  refine and_congr_right fun hr => ⟨fun h => ?_, fun ⟨B, hB, hrB⟩ => ?_⟩
  · obtain ⟨i, hi⟩ : r.Nonempty := card_pos.1 (by omega)
    exact ⟨(levelPart x).part i, (levelPart x).part_mem.2 (mem_univ i),
      fun j hj => (mem_part_levelPart x i j).2 (h i hi j hj)⟩
  · intro i hi j hj
    have hi' : (levelPart x).part i = B := (levelPart x).part_eq_of_mem hB (hrB hi)
    exact (mem_part_levelPart x i j).1 (hi' ▸ hrB hj)

/-- Partitions with the same profile have the same number of blocks. -/
private theorem ep_card_parts_of_profile {P Q : Part n} (h : P.profile = Q.profile) :
    P.parts.card = Q.parts.card := by
  simpa [Part.profile] using congrArg Multiset.card h

/-- The types of the orbit of `P₀` have the profile of `P₀`. -/
private theorem ep_profile_orbitPart {P₀ : Part n} (μ : Orbit P₀) :
    (orbitPart P₀ μ).profile = P₀.profile :=
  μ.2

/-- **Counting the strict inputs**: lifting injective block values of the types of the orbit
gives at least `|Orbit P₀| · q(q−1)⋯(q−b+1)` strict inputs, `b` the number of blocks. -/
private theorem ep_card_orbit_mul_descFactorial_le (P₀ : Part n) :
    Fintype.card (Orbit P₀) * q.descFactorial P₀.parts.card
      ≤ (univ.filter (IsStrictFor (q := q) P₀)).card := by
  let φ : (Σ μ : Orbit P₀, ((orbitPart P₀ μ).parts ↪ ZMod q)) →
      {x : Fin n → ZMod q // IsStrictFor P₀ x} := fun p =>
    ⟨liftBlocks (orbitPart P₀ p.1) p.2, by
      rw [IsStrictFor, ep_levelPart_liftBlocks _ p.2.injective]
      exact ep_profile_orbitPart p.1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨μ, e⟩ ⟨μ', e'⟩ h
    have h' : liftBlocks (orbitPart P₀ μ) e = liftBlocks (orbitPart P₀ μ') e' :=
      congrArg Subtype.val h
    have hμ : μ = μ' := by
      apply Subtype.ext
      have := congrArg levelPart h'
      rwa [ep_levelPart_liftBlocks _ e.injective, ep_levelPart_liftBlocks _ e'.injective] at this
    subst hμ
    obtain rfl : e = e' := DFunLike.coe_injective (liftBlocks_injective _ h')
    rfl
  have h := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sigma, Fintype.card_subtype] at h
  refine le_of_eq_of_le ?_ h
  rw [← smul_eq_mul, ← card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fintype.card_embedding_eq, ZMod.card, Fintype.card_coe,
    ep_card_parts_of_profile (ep_profile_orbitPart μ)]

/-- The relaxed inputs whose type is the level-set partition of their string are the strict
inputs. -/
private theorem ep_sum_strict_eq (P₀ : Part n) (f : (Fin n → ZMod q) → ℝ) :
    ∑ ω ∈ univ.filter (fun ω : RInput (orbitPart P₀) q =>
        orbitPart P₀ (rType ω) = levelPart (rRead ω)), f (rRead ω)
      = ∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), f x := by
  refine Finset.sum_nbij rRead ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ω hω
    have h : orbitPart P₀ (rType ω) = levelPart (rRead ω) := (mem_filter.1 hω).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [IsStrictFor, ← h]
    exact ep_profile_orbitPart _
  · rintro ⟨⟨μ, x⟩, hx⟩ hω ⟨⟨μ', x'⟩, hx'⟩ hω' h
    simp only [rRead] at h
    subst h
    have h1 : orbitPart P₀ μ = levelPart x := (mem_filter.1 (mem_coe.1 hω)).2
    have h2 : orbitPart P₀ μ' = levelPart x := (mem_filter.1 (mem_coe.1 hω')).2
    obtain rfl : μ = μ' := Subtype.ext (h1.trans h2.symm)
    rfl
  · intro x hx
    have hx' : IsStrictFor P₀ x := (mem_filter.1 (mem_coe.1 hx)).2
    let μ : Orbit P₀ := ⟨levelPart x, hx'⟩
    let ω : RInput (orbitPart P₀) q := ⟨(μ, x), ep_isBlockConst_levelPart x⟩
    have hω : orbitPart P₀ (rType ω) = levelPart (rRead ω) := rfl
    have hmem : ω ∈ univ.filter (fun ω : RInput (orbitPart P₀) q =>
        orbitPart P₀ (rType ω) = levelPart (rRead ω)) := by
      rw [mem_filter]
      exact ⟨mem_univ _, hω⟩
    exact ⟨ω, hmem, rfl⟩

/-- On a relaxed input whose type is the level-set partition of its string, the relaxed and the
strict success probabilities agree. -/
private theorem ep_zqSuccessProbOn_eq {k : ℕ} (hk : 1 ≤ k) (P₀ : Part n) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (ω : RInput (orbitPart P₀) q) (hω : orbitPart P₀ (rType ω) = levelPart (rRead ω)) :
    zqSuccessProbOn A t rRead (KEqualOut k (orbitPart P₀)) ω
      = zqSuccessProbOn A t id (IsKEqual k) (rRead ω) := by
  refine goodProb_congr_iff _ (fun r => ?_) _
  rw [KEqualOut, hω, ep_isKEqual_iff hk]

/-- **From the strict to the relaxed problem** [Bel26, Proposition 4.4]: for every partition
`P₀`, `k ≥ 1` and `q ≥ n²`, the average success over the strict inputs of the orbit of `P₀` is at
most twice the average success on the relaxed problem. (For `k = 0` it fails: `IsKEqual 0`
accepts `∅`, while `KEqualOut 0` needs a block containing it, and for `n = 0` there is none.) -/
theorem strict_le_relaxed_zq (P₀ : Part n) {k : ℕ} (hk : 1 ≤ k) (hq : n ^ 2 ≤ q) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    (∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ)
      ≤ 2 * (relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
          (KEqualOut k (orbitPart P₀)) := by
  set S := univ.filter (IsStrictFor (q := q) P₀) with hS
  set g : RInput (orbitPart P₀) q → ℝ := zqSuccessProbOn A t rRead (KEqualOut k (orbitPart P₀))
    with hg
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => goodProb_nonneg _ _ _
  have hnq : n ≤ q := (Nat.le_self_pow two_ne_zero n).trans hq
  -- the strict sum is at most the relaxed sum
  have hsum : ∑ x ∈ S, zqSuccessProbOn A t id (IsKEqual k) x ≤ ∑ ω, g ω := by
    rw [hS, ← ep_sum_strict_eq]
    calc _ = ∑ ω ∈ univ.filter (fun ω : RInput (orbitPart P₀) q =>
          orbitPart P₀ (rType ω) = levelPart (rRead ω)), g ω := by
          refine Finset.sum_congr rfl fun ω hω => ?_
          rw [hg, ep_zqSuccessProbOn_eq hk P₀ A t ω (mem_filter.1 hω).2]
      _ ≤ ∑ ω, g ω := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun ω _ _ => hg0 ω
  -- the relaxed mass is uniform: `1/(|Orbit P₀| q^b)`
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card (Orbit P₀) = c := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Fintype.card_pos
  obtain ⟨b, hb⟩ : ∃ b, P₀.parts.card = b := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < (c : ℝ) * (q : ℝ) ^ b :=
    mul_pos (Nat.cast_pos.mpr hc0)
      (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) b)
  have havg : (relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
      (KEqualOut k (orbitPart P₀)) = (1 / ((c : ℝ) * (q : ℝ) ^ b)) * ∑ ω, g ω := by
    rw [FinDist.avgZqSuccessProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hm : (relaxedDist (orbitPart P₀) q).mass ω = 1 / ((Fintype.card (Orbit P₀) : ℝ)
        * (q : ℝ) ^ (orbitPart P₀ (rType ω)).parts.card) := rfl
    rw [hm, ep_card_parts_of_profile (ep_profile_orbitPart (rType ω)), hc, hb]
  -- the strict inputs are at least half of the relaxed ones: `|Orbit P₀| q^b ≤ 2 #S`
  have hcount : (c : ℝ) * (q : ℝ) ^ b ≤ 2 * (S.card : ℝ) := by
    have hbn : b ≤ n := by
      have := P₀.card_parts_le_card
      rwa [card_univ, Fintype.card_fin, hb] at this
    have h2 : q ^ b ≤ 2 * q.descFactorial b :=
      pow_le_two_mul_descFactorial ((Nat.pow_le_pow_left hbn 2).trans hq)
    have h1 := ep_card_orbit_mul_descFactorial_le (q := q) P₀
    rw [hc, hb] at h1
    have : c * q ^ b ≤ 2 * S.card :=
      calc c * q ^ b ≤ c * (2 * q.descFactorial b) := Nat.mul_le_mul_left _ h2
        _ = 2 * (c * q.descFactorial b) := by ring
        _ ≤ 2 * S.card := Nat.mul_le_mul_left _ h1
    exact_mod_cast this
  -- the denominator is positive
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_isStrictFor_pos P₀ hnq
  have hgs : 0 ≤ ∑ ω, g ω := Finset.sum_nonneg fun ω _ => hg0 ω
  rw [havg, div_le_iff₀ hpos]
  calc _ ≤ ∑ ω, g ω := hsum
    _ = (1 / ((c : ℝ) * (q : ℝ) ^ b) * ∑ ω, g ω) * ((c : ℝ) * (q : ℝ) ^ b) := by
        rw [one_div, mul_comm _ (∑ ω, g ω), mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one]
    _ ≤ (1 / ((c : ℝ) * (q : ℝ) ^ b) * ∑ ω, g ω) * (2 * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcount (mul_nonneg (one_div_nonneg.2 hNpos.le) hgs)
    _ = _ := by ring

/-! ## Theorem 6.16 -/

/-! ## Arithmetic for the endpoints -/

/-- `a^k ≤ k^k C(a, k)` for `k ≤ a`, that is, `C(a, k) ≥ (a/k)^k`. -/
private theorem ep_pow_le_pow_mul_choose {a k : ℕ} (h : k ≤ a) : a ^ k ≤ k ^ k * a.choose k := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  have hterm : ∀ i ∈ range k, a * (k - i) ≤ k * (a - i) := by
    intro i hi
    have hik : i < k := mem_range.1 hi
    obtain ⟨u, rfl⟩ : ∃ u, k = i + u := ⟨k - i, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, a = i + v := ⟨a - i, by omega⟩
    have huv : u ≤ v := by omega
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    nlinarith
  calc a ^ k * k.factorial = ∏ i ∈ range k, (a * (k - i)) := by
        rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Finset.prod_mul_distrib,
          prod_const, card_range]
    _ ≤ ∏ i ∈ range k, (k * (a - i)) := Finset.prod_le_prod hterm
    _ = k ^ k * a.choose k * k.factorial := by
        rw [Finset.prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
          Nat.descFactorial_eq_factorial_mul_choose]
        ring

/-- For `2t ≤ m` and `4k ≤ m`: `2^k m^k ≤ (4k)^k C(m − t, k)`, that is,
`C(m − t, k) ≥ (m/(2k))^k`. -/
private theorem ep_two_pow_mul_pow_le_choose {k m t : ℕ} (h2t : 2 * t ≤ m) (hm : 4 * k ≤ m) :
    2 ^ k * m ^ k ≤ (4 * k) ^ k * (m - t).choose k := by
  have h1 : (m - t) ^ k ≤ k ^ k * (m - t).choose k := ep_pow_le_pow_mul_choose (by omega)
  have h2 : m ^ k ≤ (2 * (m - t)) ^ k := Nat.pow_le_pow_left (by omega) k
  calc 2 ^ k * m ^ k ≤ 2 ^ k * (2 * (m - t)) ^ k := Nat.mul_le_mul_left _ h2
    _ = 2 ^ k * 2 ^ k * (m - t) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k * (k ^ k * (m - t).choose k) := Nat.mul_le_mul_left _ h1
    _ = (4 * k) ^ k * (m - t).choose k := by
        rw [show 4 * k = 2 * 2 * k by ring, mul_pow, mul_pow]
        ring

/-- For `k ≥ 2`, `2/2^k ≤ 1/2`. -/
private theorem ep_two_div_two_pow_le {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) / 2 ^ k ≤ 1 / 2 := by
  have h4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `D = k 2^{k+3}` satisfies `1 ≤ D` for `k ≥ 1`. -/
private theorem ep_one_le_D {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ k * 2 ^ (k + 3) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ 2 ^ (k + 3) := one_le_pow₀ (by norm_num)
  nlinarith

/-- **The exponent as a quotient**: `β = (3/2 − 2^{1−k})/(2 − 2^{1−k})`. -/
private theorem ep_beta_eq {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)
      = ((3 : ℝ) / 2 - 2 / 2 ^ k) / ((2 : ℝ) - 2 / 2 ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]
  have hX : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ j * 2 ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (2 : ℝ) - 2 / (2 ^ j * 2 ^ 2) ≠ 0 := by
    intro heq
    rw [sub_eq_zero, eq_comm, div_eq_iff (by positivity)] at heq
    nlinarith
  rw [div_eq_div_iff h1 h2]
  field_simp

/-- The exponent `β` lies in `[0, 1]`. -/
private theorem ep_beta_mem {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) ∧ (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) ≤ 1 := by
  rw [ep_beta_eq hk]
  have h := ep_two_div_two_pow_le hk
  have h0 : (0 : ℝ) ≤ 2 / 2 ^ k := by positivity
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-! ## Theorem 6.16 -/

/-- **Theorem 6.16** for a hard partition, phase oracle over `Z_q`. For `m ≥ 4k` and `q ≥ n²`,
every algorithm making `t` phase queries, on every finite workspace, finds the `k`-block with
average probability `σ`, over the strict inputs of the orbit of `P₀`, satisfying
`√σ ≤ √(2k(4k)^k n^{k−1}/m^k) + 2(k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem theorem_6_16_profile_zq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  have hk := h.two_le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd := ep_two_div_two_pow_le hk
  have hd0 : (0 : ℝ) ≤ 2 / 2 ^ k := by positivity
  have hD := ep_one_le_D (k := k) (by omega)
  have hDk : (0 : ℝ) < (k * 2 ^ (k + 3) : ℝ) ^ k := pow_pos (by linarith) k
  have hmf : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := Real.rpow_pos_of_pos hm0 _
  have hte : (0 : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) := Real.rpow_nonneg (Nat.cast_nonneg t) _
  have hfirst : 0 ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k) :=
    Real.sqrt_nonneg _
  by_cases h2t : 2 * t ≤ m
  · -- few queries: the relaxed bound
    have hrel := kd_relaxed_zq h A (t := t) (by omega)
    have hstrict := strict_le_relaxed_zq P₀ (k := k) (by omega) hq A t
    set δ := (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
      / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg hDk.le hte) hmf.le
    have hC : (0 : ℝ) < ((m - t).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hCk : (2 : ℝ) ^ k * (m : ℝ) ^ k ≤ (4 * k : ℝ) ^ k * ((m - t).choose k : ℝ) := by
      exact_mod_cast ep_two_pow_mul_pow_le_choose h2t hm
    have hγ : Real.sqrt 2 * Real.sqrt (k * 2 ^ k * (n : ℝ) ^ (k - 1) / ((m - t).choose k : ℝ))
        ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm0 k
      have hN : (0 : ℝ) ≤ 2 * k * (n : ℝ) ^ (k - 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hC hmk]
      have := mul_le_mul_of_nonneg_left hCk hN
      calc 2 * (k * 2 ^ k * (n : ℝ) ^ (k - 1)) * (m : ℝ) ^ k
          = 2 * k * (n : ℝ) ^ (k - 1) * (2 ^ k * (m : ℝ) ^ k) := by ring
        _ ≤ 2 * k * (n : ℝ) ^ (k - 1) * ((4 * k : ℝ) ^ k * ((m - t).choose k : ℝ)) := this
        _ = _ := by ring
    have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    calc _ ≤ Real.sqrt (2 * (relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
            (KEqualOut k (orbitPart P₀))) := Real.sqrt_le_sqrt hstrict
      _ = Real.sqrt 2 * Real.sqrt ((relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
            (KEqualOut k (orbitPart P₀))) := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 2 * (Real.sqrt (k * 2 ^ k * (n : ℝ) ^ (k - 1) / ((m - t).choose k : ℝ))
            + δ) := mul_le_mul_of_nonneg_left hrel (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * Real.sqrt (k * 2 ^ k * (n : ℝ) ^ (k - 1) / ((m - t).choose k : ℝ))
            + Real.sqrt 2 * δ := by ring
      _ ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k) + 2 * δ :=
          add_le_add hγ (mul_le_mul_of_nonneg_right hs2 hδ0)
      _ = _ := by rw [hδ]; ring
  · -- many queries: the second term is at least `1`
    push Not at h2t
    have havg1 : (∑ x ∈ univ.filter (IsStrictFor (q := q) P₀),
        zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ) ≤ 1 :=
      avg_le_one _ _ (fun _ => goodProb_le_one _ _ (zqState_isQState A _ t))
    -- `m^{e − 1/2} ≤ m^e ≤ (2t)^e = 2^e t^e ≤ 4 t^e`
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h2tR : (m : ℝ) ≤ 2 * t := by exact_mod_cast h2t.le
    have he0 : (0 : ℝ) ≤ (2 : ℝ) - 2 / 2 ^ k := by linarith
    have hmfe : (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) ≤ 4 * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) :=
      calc (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) ≤ (m : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
        _ ≤ (2 * t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) := Real.rpow_le_rpow hm0.le h2tR he0
        _ = (2 : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg t)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hte
        _ = 4 * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) := by norm_num
    have hD2 : (2 : ℝ) ≤ (k * 2 ^ (k + 3) : ℝ) ^ k := by
      have h16 : (16 : ℝ) ≤ k * 2 ^ (k + 3) := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have h8 : (8 : ℝ) ≤ 2 ^ (k + 3) := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      calc (2 : ℝ) ≤ (k * 2 ^ (k + 3) : ℝ) ^ 1 := by rw [pow_one]; linarith
        _ ≤ _ := pow_le_pow_right₀ hD (by omega)
    have hsec : 1 ≤ 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
        / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
      rw [le_div_iff₀ hmf, one_mul]
      nlinarith
    calc _ ≤ (1 : ℝ) := Real.sqrt_le_one.mpr havg1
      _ ≤ _ := by linarith

/-- `(2t)^e ≤ 4 t^e` for the exponent `e = 2 − 2^{1−k}`. -/
private theorem ep_two_mul_rpow_le {k : ℕ} (t : ℝ) (ht : 0 ≤ t) :
    (2 * t) ^ ((2 : ℝ) - 2 / 2 ^ k) ≤ 4 * t ^ ((2 : ℝ) - 2 / 2 ^ k) := by
  have hd0 : (0 : ℝ) ≤ 2 / 2 ^ k := by positivity
  rw [Real.mul_rpow (by norm_num) ht]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht _)
  calc (2 : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 := by norm_num

/-- **Theorem 6.16** for a hard partition, value oracle: the same with `8(k 2^{k+3})^k` in place
of `2(k 2^{k+3})^k`, through the simulation of the value oracle by two phase queries. -/
theorem theorem_6_16_profile_std {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), successProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 8 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  have hsim : ∀ x, successProbOn A t id (IsKEqual k) x
      = zqSuccessProbOn (A.simStdToZq t) (2 * t) id (IsKEqual k) x := fun x =>
    (zqSuccessProbOn_simStdToZq A t id (IsKEqual k) x).symm
  simp_rw [hsim]
  refine (theorem_6_16_profile_zq h hm hq (A.simStdToZq t) (2 * t)).trans ?_
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := h.two_le; omega)
  have hDk : (0 : ℝ) ≤ (k * 2 ^ (k + 3) : ℝ) ^ k := by positivity
  have hmf : (0 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := Real.rpow_pos_of_pos hm0 _
  refine add_le_add_right (div_le_div_of_nonneg_right ?_ hmf.le) _
  push_cast
  calc 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (2 * (t : ℝ)) ^ ((2 : ℝ) - 2 / 2 ^ k)
      ≤ 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (4 * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)) :=
        mul_le_mul_of_nonneg_left (ep_two_mul_rpow_le _ (Nat.cast_nonneg t)) (by positivity)
    _ = 8 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k) := by ring

/-- From `√(2/3) ≤ a + 2D^k t^e/m^{e−1/2}` with `a ≤ √(2/13)`, `D ≥ 1`: `m^β/(5D^k) ≤ t`. -/
private theorem ep_le_of_two_thirds {k : ℕ} (hk : 2 ≤ k) {m t a : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (ha : a ≤ Real.sqrt (2 / 13))
    (h : Real.sqrt (2 / 3) ≤ a + 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * t ^ ((2 : ℝ) - 2 / 2 ^ k)
      / m ^ ((3 : ℝ) / 2 - 2 / 2 ^ k)) :
    m ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k) ≤ t := by
  set e : ℝ := (2 : ℝ) - 2 / 2 ^ k with he
  set f : ℝ := (3 : ℝ) / 2 - 2 / 2 ^ k with hf
  set E : ℝ := 5 * (k * 2 ^ (k + 3) : ℝ) ^ k with hE
  have hd := ep_two_div_two_pow_le hk
  have hd0 : (0 : ℝ) ≤ 2 / 2 ^ k := by positivity
  have he1 : 1 ≤ e := by rw [he]; linarith
  have hD := ep_one_le_D (k := k) (by omega)
  have hDk : (1 : ℝ) ≤ (k * 2 ^ (k + 3) : ℝ) ^ k := one_le_pow₀ hD
  have hE1 : 1 ≤ E := by rw [hE]; linarith
  have hmf : 0 < m ^ f := Real.rpow_pos_of_pos hm _
  -- `√(2/13) < 0.393` and `0.816 < √(2/3)`
  have h13 : Real.sqrt (2 / 13) ≤ 0.393 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h3 : (0.816 : ℝ) ≤ Real.sqrt (2 / 3) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  -- so the second term is at least `0.4`, and `m^f/E ≤ t^e`
  have hsec : 0.4 ≤ 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * t ^ e / m ^ f := by linarith
  have hte : m ^ f / E ≤ t ^ e := by
    rw [le_div_iff₀ hmf] at hsec
    rw [div_le_iff₀ (by linarith), hE]
    nlinarith
  -- `β = f/e`, and `(m^{f/e}/E)^e = m^f/E^e ≤ m^f/E`
  rw [ep_beta_eq hk, ← he, ← hf]
  have he0 : 0 < e := by linarith
  rw [← Real.rpow_le_rpow_iff (by positivity) ht he0]
  calc (m ^ (f / e) / E) ^ e = m ^ f / E ^ e := by
        rw [Real.div_rpow (by positivity) (by linarith), ← Real.rpow_mul hm.le,
          div_mul_cancel₀ f he0.ne']
    _ ≤ m ^ f / E := by
        refine div_le_div_of_nonneg_left hmf.le (by linarith) ?_
        calc E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
          _ ≤ E ^ e := Real.rpow_le_rpow_of_exponent_le hE1 he1
    _ ≤ t ^ e := hte

/-- **Theorem 6.16** for a hard partition, phase oracle, constant success: if
`13k(4k)^k n^{k−1} ≤ m^k`, an algorithm that finds the `k`-block with probability at least `2/3`
on every strict input of the orbit of `P₀` makes at least `m^β/(5(k 2^{k+3})^k)` phase queries,
`β = (3·2^{k−2} − 1)/(2^k − 1)`. -/
theorem theorem_6_16_profile_zq_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t := by
  have hk := h.two_le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  -- the denominator is positive
  have hpos := card_isStrictFor_pos (q := q) P₀ ((Nat.le_self_pow two_ne_zero n).trans hq)
  have havg : 2 / 3 ≤ (∑ x ∈ univ.filter (IsStrictFor (q := q) P₀),
      zqSuccessProbOn A t id (IsKEqual k) x)
      / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    calc 2 / 3 * ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ)
        = ∑ _x ∈ univ.filter (IsStrictFor (q := q) P₀), (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx => hA x (Finset.mem_filter.mp hx).2
  have hprof := (Real.sqrt_le_sqrt havg).trans (theorem_6_16_profile_zq h hm hq A t)
  -- the first term is at most `√(2/13)`
  have hfirst : Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
      ≤ Real.sqrt (2 / 13) := by
    refine Real.sqrt_le_sqrt ?_
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm0 k
    have hnmR : 13 * (k : ℝ) * (4 * k) ^ k * (n : ℝ) ^ (k - 1) ≤ (m : ℝ) ^ k := by
      exact_mod_cast hnm
    rw [div_le_div_iff₀ hmk (by norm_num)]
    linarith
  exact ep_le_of_two_thirds hk hm0 (Nat.cast_nonneg t) hfirst hprof

/-- **Theorem 6.16** for a hard partition, value oracle, constant success: at least
`m^β/(10(k 2^{k+3})^k)` value queries. -/
theorem theorem_6_16_profile_std_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (10 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t := by
  have hA' : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn (A.simStdToZq t) (2 * t) id (IsKEqual k) x := fun x hx => by
    rw [zqSuccessProbOn_simStdToZq]
    exact hA x hx
  have h2 := theorem_6_16_profile_zq_two_thirds h hm hq hnm (A.simStdToZq t) (2 * t) hA'
  push_cast at h2
  calc (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (10 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      = (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))
          / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k) / 2 := by ring
    _ ≤ 2 * (t : ℝ) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
    _ = t := by ring

/-- `2k ≤ 2^k`. -/
private theorem ep_two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := Nat.lt_two_pow_self (n := k - 1)
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    omega

/-- **The hard partition is large enough**: for `n ≥ (8k)^{3k}` and `n ≤ 2k²m`, `m ≥ 4k` and
`13k(4k)^k n^{k−1} ≤ m^k`. -/
private theorem ep_hard_partition_bounds {k m : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n)
    (hnm : n ≤ 2 * k ^ 2 * m) :
    4 * k ≤ m ∧ 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k := by
  have h2k : 0 < 2 * k ^ 2 := by positivity
  -- `n ≥ 8k³`, so `m ≥ 4k`
  have h3 : (8 * k) ^ 3 ≤ n := (Nat.pow_le_pow_right (by omega) (by omega)).trans hn
  refine ⟨Nat.le_of_mul_le_mul_left (c := 2 * k ^ 2) ?_ h2k, ?_⟩
  · calc 2 * k ^ 2 * (4 * k) = 8 * k ^ 3 := by ring
      _ ≤ (8 * k) ^ 3 := by nlinarith [pow_pos (show 0 < k by omega) 3]
      _ ≤ n := h3
      _ ≤ 2 * k ^ 2 * m := hnm
  -- `n ≥ 13k (8k³)^k`, as `(8k)^{3k} = 64^k (8k³)^k` and `13k ≤ 64^k`
  have h64 : 13 * k ≤ 64 ^ k := by
    have h1 := ep_two_mul_le_two_pow k
    have h2 : 32 ≤ 32 ^ k := by
      calc 32 = 32 ^ 1 := by norm_num
        _ ≤ 32 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 64 ^ k = 2 ^ k * 32 ^ k := by rw [← mul_pow]; norm_num
    nlinarith
  have hn' : 13 * k * (4 * k) ^ k * (2 * k ^ 2) ^ k ≤ n := by
    calc 13 * k * (4 * k) ^ k * (2 * k ^ 2) ^ k = 13 * k * (8 * k ^ 3) ^ k := by
          rw [mul_assoc, ← mul_pow]; ring
      _ ≤ 64 ^ k * (8 * k ^ 3) ^ k := Nat.mul_le_mul_right _ h64
      _ = (8 * k) ^ (3 * k) := by rw [← mul_pow, pow_mul]; ring
      _ ≤ n := hn
  -- `(2k²)^k m^k ≥ n^k = n · n^{k−1}`
  have hpow : n ^ k ≤ (2 * k ^ 2) ^ k * m ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hnm k
  have hnk : n ^ k = n * n ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine Nat.le_of_mul_le_mul_left (c := (2 * k ^ 2) ^ k) ?_ (pow_pos h2k k)
  calc (2 * k ^ 2) ^ k * (13 * k * (4 * k) ^ k * n ^ (k - 1))
      = 13 * k * (4 * k) ^ k * (2 * k ^ 2) ^ k * n ^ (k - 1) := by ring
    _ ≤ n * n ^ (k - 1) := Nat.mul_le_mul_right _ hn'
    _ = n ^ k := hnk.symm
    _ ≤ (2 * k ^ 2) ^ k * m ^ k := hpow

/-- **Theorem 6.16 (k-distinctness lower bound)** [Bel26], phase oracle over `Z_q`. For `k ≥ 2`,
`n ≥ (8k)^{3k}` and `q ≥ n²`, an algorithm that finds the `k` equal elements with probability
at least `2/3` on every input with exactly one `k`-subset of equal elements makes at least
`n^β/(k 2^{k+3})^{k+1}` phase queries, `β = (3·2^{k−2} − 1)/(2^k − 1)`. -/
theorem theorem_6_16_zq {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
      ≤ t := by
  have h2k : 2 * k ^ 2 ≤ n := by
    calc 2 * k ^ 2 ≤ (8 * k) ^ 2 := by nlinarith
      _ ≤ (8 * k) ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n := hn
  obtain ⟨m, P₀, hP, hnm⟩ := exists_isKDPart hk h2k
  obtain ⟨hm4, hnm'⟩ := ep_hard_partition_bounds hk hn hnm
  have h1 := theorem_6_16_profile_zq_two_thirds hP hm4 hq hnm' A t
    fun x hx => hA x (IsStrictFor.isUniqueKEqual hP hx)
  refine le_trans ?_ h1
  -- `n^β ≤ (2k²m)^β ≤ 2k² m^β`, and `10k² ≤ D`
  set β : ℝ := (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) with hβ
  set D : ℝ := (k * 2 ^ (k + 3) : ℝ) with hD
  obtain ⟨hβ0, hβ1⟩ := ep_beta_mem hk
  have hD1 : 1 ≤ D := ep_one_le_D (by omega)
  have hDk : 0 < D ^ k := pow_pos (by linarith) k
  have hK : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  have hnmR : (n : ℝ) ≤ 2 * (k : ℝ) ^ 2 * m := by exact_mod_cast hnm
  have hmβ : (0 : ℝ) ≤ (m : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hnβ : (n : ℝ) ^ β ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) ^ β :=
    calc (n : ℝ) ^ β ≤ (2 * (k : ℝ) ^ 2 * m) ^ β := Real.rpow_le_rpow (Nat.cast_nonneg n) hnmR hβ0
      _ = (2 * (k : ℝ) ^ 2) ^ β * (m : ℝ) ^ β := Real.mul_rpow (by positivity) (Nat.cast_nonneg m)
      _ ≤ (2 * (k : ℝ) ^ 2) ^ (1 : ℝ) * (m : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK hβ1) hmβ
      _ = 2 * (k : ℝ) ^ 2 * (m : ℝ) ^ β := by rw [Real.rpow_one]
  have h10 : 10 * (k : ℝ) ^ 2 ≤ D := by
    have h := ep_two_mul_le_two_pow k
    have h' : 10 * k ^ 2 ≤ k * 2 ^ (k + 3) := by
      rw [pow_add]
      nlinarith
    rw [hD]
    exact_mod_cast h'
  rw [pow_succ, div_le_div_iff₀ (mul_pos hDk (by linarith)) (by positivity)]
  calc (n : ℝ) ^ β * (5 * D ^ k) ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) ^ β * (5 * D ^ k) :=
        mul_le_mul_of_nonneg_right hnβ (by positivity)
    _ = (m : ℝ) ^ β * D ^ k * (10 * (k : ℝ) ^ 2) := by ring
    _ ≤ (m : ℝ) ^ β * D ^ k * D := mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = (m : ℝ) ^ β * (D ^ k * D) := by ring

/-- **Theorem 6.16 (k-distinctness lower bound)** [Bel26], value oracle: at least
`n^β/(2(k 2^{k+3})^{k+1})` value queries. -/
theorem theorem_6_16_std {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t := by
  have hA' : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn (A.simStdToZq t) (2 * t) id (IsKEqual k) x := fun x hx => by
    rw [zqSuccessProbOn_simStdToZq]
    exact hA x hx
  have h2 := theorem_6_16_zq hk hn hq (A.simStdToZq t) (2 * t) hA'
  push_cast at h2
  calc (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      = (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))
          / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1) / 2 := by ring
    _ ≤ 2 * (t : ℝ) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
    _ = t := by ring

/-- **The exponent** of Theorem 6.16 in Belovs's two forms:
`(3·2^{k−2} − 1)/(2^k − 1) = 3/4 − 1/(4(2^k − 1))`. -/
theorem kd_exponent_eq {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) = 3 / 4 - 1 / (4 * (2 ^ k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]
  have hX : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h1 : (2 : ℝ) ^ j * 2 ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

end QuantumQueryProblems.KDistinctness.Lower
