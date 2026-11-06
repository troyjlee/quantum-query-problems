import QuantumQueryProblems.KDistinctness.Lower.Fourier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Highlighted collections and the query gain

[Bel26, Sections 6.1 and 6.2]. A highlighted collection is a finite type of types `M` with
partitions `part : M → Part n` and highlighted blocks `hl : M → Finset (Fin n)`; its knowledge
system is the supersets of the highlighted block (`hlKnow hl`). Belovs bounds the query gain of
one collection by the knowledge of another, obtained by splitting an element off the highlighted
block, and bounds the knowledge of a collection with a highlighted singleton by the norm of the
unhighlighted collection.

* **Claim 6.4** (`foldSq_boundary_le_of_isSplitOff`): if `P` is obtained from `Q` by splitting
  `i` off the highlighted block `B`, then `‖Υ^{∂i}_Q ϕ‖ ≤ ‖Υ⁺_P ϕ‖`. In the Fourier basis,
  `S^{∂i}[Q, τ] = S⁺[P, τ']` for an injective `τ ↦ τ'`.
* **Lemma 6.6** (`jNormSq_gainOp_le_of_isSplitOff`): if splitting `i` off the highlighted block
  maps the collection `M₂` injectively into `M₁`, then `‖Ψ^∂_{M₂} ψ‖² ≤ (|M₁|/|M₂|) ‖Υ⁺_{M₁} ψ‖²`
  for every joint vector `ψ`.
* **Lemma 6.8** (`jNormSq_knowOp_singleton_le`): if the highlighted collection `Mh` highlights
  each singleton of each partition of the collection `Mu` exactly once, and every partition of
  `Mu` has at least `s` singletons, then `‖Υ⁺_{Mh} ψ‖² ≤ (t/s) ‖Υ_{Mu} ψ‖²` for `ψ` with at most
  `t` records.

[Bel26] states these for orbits of a partition under the symmetric group, with the uniform
distribution on the orbit. Here the collections are arbitrary finite types with the uniform
distribution, and the counting that orbits provide is in the hypotheses.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-! ## Claim 6.4: splitting an element off the highlighted block -/

/-- Block values of `P` from block values of `Q`, when `P` is `Q` with `i` split off the block
`B`: `B \ {i}` takes the value of `B`, `{i}` (not a block of `Q`) takes `0`, and every other block
keeps its value. -/
private def splitVal (Q : Part n) {B : Finset (Fin n)} (hB : B ∈ Q.parts) (i : Fin n)
    (P : Part n) (τ : Q.parts → ZMod q) : P.parts → ZMod q := fun C =>
  if C.1 = B.erase i then τ ⟨B, hB⟩ else if hC : C.1 ∈ Q.parts then τ ⟨C.1, hC⟩ else 0

/-- The singleton `{i}` is not a block of `Q` when `i` lies in a block of size at least `2`. -/
private lemma singleton_notMem_of_isSplitOff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) : ({i} : Finset (Fin n)) ∉ Q.parts := by
  obtain ⟨hB, hiB, hcard, -⟩ := h
  intro hi
  have := Q.eq_of_mem_parts hi hB (mem_singleton_self i) hiB
  rw [← this, card_singleton] at hcard
  omega

/-- The rest `B \ {i}` of the split block is not a block of `Q`. -/
private lemma erase_notMem_of_isSplitOff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) : B.erase i ∉ Q.parts := by
  obtain ⟨hB, hiB, hcard, -⟩ := h
  intro he
  obtain ⟨j, hj⟩ : (B.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem hiB]; omega
  have := Q.eq_of_mem_parts he hB hj (mem_of_mem_erase hj)
  have hi : i ∈ B.erase i := by rw [this]; exact hiB
  simp at hi

/-- The blocks of `P`: `B \ {i}`, `{i}`, and the blocks of `Q` other than `B`. -/
private lemma mem_parts_of_isSplitOff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (C : Finset (Fin n)) :
    C ∈ P.parts ↔ C = B.erase i ∨ C = {i} ∨ (C ≠ B ∧ C ∈ Q.parts) := by
  rw [h.2.2.2]; simp

/-- `splitVal` on the block `B \ {i}`. -/
private lemma splitVal_erase {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (τ : Q.parts → ZMod q) (hC : B.erase i ∈ P.parts) :
    splitVal Q h.1 i P τ ⟨B.erase i, hC⟩ = τ ⟨B, h.1⟩ := by
  simp [splitVal]

/-- `splitVal` on the block `{i}`. -/
private lemma splitVal_singleton {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (τ : Q.parts → ZMod q) (hC : {i} ∈ P.parts) :
    splitVal Q h.1 i P τ ⟨{i}, hC⟩ = 0 := by
  have hne : ({i} : Finset (Fin n)) ≠ B.erase i := fun he => by
    have : i ∈ B.erase i := he ▸ mem_singleton_self i
    simp at this
  simp [splitVal, hne, singleton_notMem_of_isSplitOff h]

/-- `splitVal` on a block of `Q` other than `B`. -/
private lemma splitVal_of_mem {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (τ : Q.parts → ZMod q) {C : Finset (Fin n)} (hCQ : C ∈ Q.parts)
    (hC : C ∈ P.parts) : splitVal Q h.1 i P τ ⟨C, hC⟩ = τ ⟨C, hCQ⟩ := by
  have hne : C ≠ B.erase i := fun he => erase_notMem_of_isSplitOff h (he ▸ hCQ)
  simp [splitVal, hne, hCQ]

/-- `splitVal` is injective. -/
private lemma splitVal_injective {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) : Function.Injective (splitVal (q := q) Q h.1 i P) := by
  intro τ₁ τ₂ he
  funext ⟨C, hC⟩
  by_cases hCB : C = B
  · subst hCB
    have hm : C.erase i ∈ P.parts := (mem_parts_of_isSplitOff h _).2 (Or.inl rfl)
    have := congrFun he ⟨C.erase i, hm⟩
    rwa [splitVal_erase h, splitVal_erase h] at this
  · have hm : C ∈ P.parts := (mem_parts_of_isSplitOff h _).2 (Or.inr (Or.inr ⟨hCB, hC⟩))
    have := congrFun he ⟨C, hm⟩
    rwa [splitVal_of_mem h _ hC, splitVal_of_mem h _ hC] at this

/-- The support condition of `∂ᵢ` of the supersets of `B`: `σ i = 0` and `B \ {i} ⊆ supp σ`. -/
private lemma boundary_supp_iff {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B)
    (σ : Fin n → ZMod q) :
    (¬ B ⊆ zsupp σ ∧ B ⊆ insert i (zsupp σ)) ↔ (σ i = 0 ∧ B.erase i ⊆ zsupp σ) := by
  rw [subset_insert_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra h0
    refine h1 ?_
    rw [← insert_erase hiB]
    exact insert_subset (by simpa [zsupp] using h0) h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun h3 => ?_, h2⟩
    have := h3 hiB
    simp [zsupp, h1] at this

/-- **The strings of Claim 6.4**: `σ ∈ S^{∂i}[Q, τ]` iff `σ ∈ S⁺[P, τ']` for `τ' = splitVal τ`. -/
private lemma splitOff_iff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (τ : Q.parts → ZMod q) (σ : Fin n → ZMod q) :
    (blockSum Q σ = τ ∧ (¬ B ⊆ zsupp σ ∧ B ⊆ insert i (zsupp σ))) ↔
      (blockSum P σ = splitVal Q h.1 i P τ ∧ B.erase i ⊆ zsupp σ) := by
  have hB := h.1
  have hiB := h.2.1
  rw [boundary_supp_iff hiB]
  constructor
  · rintro ⟨hQ, hi, hsub⟩
    refine ⟨?_, hsub⟩
    funext ⟨C, hC⟩
    rcases (mem_parts_of_isSplitOff h C).1 hC with rfl | rfl | ⟨hCB, hCQ⟩
    · rw [splitVal_erase h, ← hQ]
      exact sum_erase B hi
    · rw [splitVal_singleton h]
      simpa [blockSum] using hi
    · rw [splitVal_of_mem h _ hCQ, ← hQ]
      rfl
  · rintro ⟨hP, hsub⟩
    have hi : σ i = 0 := by
      have hm : {i} ∈ P.parts := (mem_parts_of_isSplitOff h _).2 (Or.inr (Or.inl rfl))
      have := congrFun hP ⟨{i}, hm⟩
      rw [splitVal_singleton h] at this
      simpa [blockSum] using this
    refine ⟨?_, hi, hsub⟩
    funext ⟨C, hC⟩
    by_cases hCB : C = B
    · subst hCB
      have hm : C.erase i ∈ P.parts := (mem_parts_of_isSplitOff h _).2 (Or.inl rfl)
      have := congrFun hP ⟨C.erase i, hm⟩
      rw [splitVal_erase h] at this
      rw [← this]
      exact (sum_erase C hi).symm
    · have hm : C ∈ P.parts := (mem_parts_of_isSplitOff h _).2 (Or.inr (Or.inr ⟨hCB, hC⟩))
      have := congrFun hP ⟨C, hm⟩
      rw [splitVal_of_mem h _ hC] at this
      exact this

/-- `foldSq` is nonnegative. -/
theorem zero_le_foldSq (P : Part n) (F : Set (Finset (Fin n))) (α : (Fin n → ZMod q) → ℂ) :
    0 ≤ foldSq P F α := by
  unfold foldSq
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- **Claim 6.4**, per type: if `P` is obtained from `Q` by splitting `i` off its highlighted
block `B`, then `‖Υ^{∂i}_Q ϕ‖² ≤ ‖Υ⁺_P ϕ‖²`. Here `∂ᵢ` of the supersets of `B` consists of the
sets `S` with `B ⊄ S` and `B ⊆ S ∪ {i}`, and `P` highlights `B \ {i}`. -/
theorem foldSq_boundary_le_of_isSplitOff {Q P : Part n} {B : Finset (Fin n)} {i : Fin n}
    (h : IsSplitOff Q B i P) (α : (Fin n → ZMod q) → ℂ) :
    foldSq Q {S | ¬ B ⊆ S ∧ B ⊆ insert i S} α ≤ foldSq P {S | B.erase i ⊆ S} α := by
  classical
  unfold foldSq
  refine sum_le_sum_of_injOn (splitVal Q h.1 i P) (fun τ₁ _ τ₂ _ he => splitVal_injective h he)
    (subset_univ _) (fun τ _ => le_of_eq ?_) (fun _ _ _ => Complex.normSq_nonneg _)
  congr 2
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  exact splitOff_iff h τ σ

/-! ## Lemma 6.6: the query gain -/

/-- The squared norm of a joint vector is the sum of the squared norms of its columns. -/
private lemma jNormSq_eq_sum_col {X A : Type} [Fintype X] [Fintype A] (f : JVec X A) :
    jNormSq f = ∑ a, qNormSq (fun x => f x a) := by
  simp only [jNormSq, qNormSq]
  exact sum_comm

/-- `qNormSq_knowOp_mulVec` with all types. -/
private lemma qNormSq_knowOp_mulVec_univ {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (part : M → Part n) (F : M → Set (Finset (Fin n))) (ϕ : (unifZ n q).Supp → ℂ) :
    qNormSq (knowOp (unifZ n q) (relaxedDist part q) rRead rType F *ᵥ ϕ)
      = (1 / (Fintype.card M : ℝ)) * ∑ μ, foldSq (part μ) (F μ) (fourierCoeff ϕ) := by
  rw [← qNormSq_knowOp_mulVec part F univ ϕ]
  simp

/-- `foldSq` of an empty family vanishes. -/
private lemma foldSq_eq_zero_of_forall_notMem (P : Part n) {F : Set (Finset (Fin n))}
    (hF : ∀ S, S ∉ F) (α : (Fin n → ZMod q) → ℂ) : foldSq P F α = 0 := by
  classical
  unfold foldSq
  refine sum_eq_zero fun τ _ => ?_
  rw [sum_eq_zero fun σ hσ => absurd (mem_filter.1 hσ).2.2 (hF _), map_zero]


/-- **Lemma 6.6** [Bel26]: let `sp μ i` be the type of `M₁` obtained from `μ ∈ M₂` by splitting
`i` off its highlighted block, injective in `μ` for each `i`. Then the query gain of `M₂` is
bounded by the knowledge of `M₁`: `‖Ψ^∂_{M₂} ψ‖² ≤ (|M₁|/|M₂|) ‖Υ⁺_{M₁} ψ‖²`. -/
theorem jNormSq_gainOp_le_of_isSplitOff {M₂ M₁ : Type} [Fintype M₂] [DecidableEq M₂]
    [Nonempty M₂] [Fintype M₁] [DecidableEq M₁] [Nonempty M₁]
    (part₂ : M₂ → Part n) (hl₂ : M₂ → Finset (Fin n))
    (part₁ : M₁ → Part n) (hl₁ : M₁ → Finset (Fin n)) (sp : M₂ → Fin n → M₁)
    (hsp : ∀ μ i, i ∈ hl₂ μ →
      IsSplitOff (part₂ μ) (hl₂ μ) i (part₁ (sp μ i)) ∧ hl₁ (sp μ i) = (hl₂ μ).erase i)
    (hinj : ∀ i, Set.InjOn (fun μ => sp μ i) {μ | i ∈ hl₂ μ})
    {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist part₂ q) rRead rType (hlKnow hl₂) ψ)
      ≤ (Fintype.card M₁ / Fintype.card M₂ : ℝ)
        * jNormSq (knowOp (unifZ n q) (relaxedDist part₁ q) rRead rType (hlKnow hl₁) * ψ) := by
  classical
  -- the sum over the types, for the column of the queries to `i`
  have hsum : ∀ (i : Fin n) (α : (Fin n → ZMod q) → ℂ),
      ∑ μ, foldSq (part₂ μ) (boundary (hlKnow hl₂) i μ) α
        ≤ ∑ μ', foldSq (part₁ μ') (hlKnow hl₁ μ') α := by
    intro i α
    rw [← sum_filter_of_ne (p := fun μ => i ∈ hl₂ μ) ?_]
    · refine sum_le_sum_of_injOn (fun μ => sp μ i) ?_ (subset_univ _) ?_
        (fun _ _ _ => zero_le_foldSq _ _ _)
      · intro μ₁ hμ₁ μ₂ hμ₂ he
        exact hinj i (mem_filter.1 hμ₁).2 (mem_filter.1 hμ₂).2 he
      · intro μ hμ
        obtain ⟨hs, hhl⟩ := hsp μ i (mem_filter.1 hμ).2
        have e1 : boundary (hlKnow hl₂) i μ = {S | ¬ hl₂ μ ⊆ S ∧ hl₂ μ ⊆ insert i S} := rfl
        have e2 : hlKnow hl₁ (sp μ i) = {S | (hl₂ μ).erase i ⊆ S} := by
          rw [← hhl]; rfl
        rw [e1, e2]
        exact foldSq_boundary_le_of_isSplitOff hs α
    · intro μ _ hne
      by_contra hμ
      exact hne (foldSq_eq_zero_of_forall_notMem _
        (fun S hS => hS.1 ((subset_insert_iff_of_notMem hμ).1 hS.2)) α)
  have hM₁ : (0 : ℝ) < Fintype.card M₁ := by exact_mod_cast Fintype.card_pos
  have hM₂ : (0 : ℝ) < Fintype.card M₂ := by exact_mod_cast Fintype.card_pos
  rw [jNormSq_eq_sum_col, jNormSq_eq_sum_col, mul_sum]
  refine sum_le_sum fun p _ => ?_
  obtain ⟨o, b⟩ := p
  cases o with
  | none =>
    have h0 : (fun ω => gainOp (unifZ n q) (relaxedDist part₂ q) rRead rType (hlKnow hl₂) ψ ω
        (none, b)) = 0 := rfl
    rw [h0]
    simp only [qNormSq, Pi.zero_apply, map_zero, sum_const_zero]
    exact mul_nonneg (by positivity) (qNormSq_nonneg _)
  | some i =>
    have h1 : (fun ω => gainOp (unifZ n q) (relaxedDist part₂ q) rRead rType (hlKnow hl₂) ψ ω
        (some i, b)) = knowOp (unifZ n q) (relaxedDist part₂ q) rRead rType
          (boundary (hlKnow hl₂) i) *ᵥ fun x => ψ x (some i, b) := rfl
    have h2 : (fun ω => (knowOp (unifZ n q) (relaxedDist part₁ q) rRead rType (hlKnow hl₁) * ψ)
        ω (some i, b)) = knowOp (unifZ n q) (relaxedDist part₁ q) rRead rType (hlKnow hl₁) *ᵥ
          fun x => ψ x (some i, b) := by
      funext ω
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, h2, qNormSq_knowOp_mulVec_univ, qNormSq_knowOp_mulVec_univ]
    set α := fourierCoeff fun x => ψ x (some i, b)
    calc (1 / (Fintype.card M₂ : ℝ)) * ∑ μ, foldSq (part₂ μ) (boundary (hlKnow hl₂) i μ) α
        ≤ (1 / (Fintype.card M₂ : ℝ)) * ∑ μ', foldSq (part₁ μ') (hlKnow hl₁ μ') α :=
          mul_le_mul_of_nonneg_left (hsum i α) (by positivity)
      _ = _ := by field_simp

/-- If `{a}` is a block of `P`, the block sums of `σ` determine `σ a`. -/
theorem apply_eq_of_blockSum_eq_of_singleton_mem {P : Part n} {a : Fin n}
    (ha : ({a} : Finset (Fin n)) ∈ P.parts) {σ σ' : Fin n → ZMod q}
    (h : blockSum P σ = blockSum P σ') : σ a = σ' a := by
  simpa [blockSum] using congrFun h ⟨{a}, ha⟩

/-- Lemma 6.8 for one block-sum vector `τ`: if `α` vanishes on supports larger than `t`, then
summing over the singletons `a` of `P` the squared fiber sums restricted to `a ∈ supp σ` gives
at most `t` times the squared full fiber sum. -/
theorem sum_normSq_fiber_singletons_le (P : Part n) {t : ℕ} (α : (Fin n → ZMod q) → ℂ)
    (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) (τ : P.parts → ZMod q) :
    ∑ a ∈ P.singletons, Complex.normSq
        (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ a ∈ zsupp σ), α σ)
      ≤ t * Complex.normSq (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ), α σ) := by
  set fib := univ.filter (fun σ : Fin n → ZMod q => blockSum P σ = τ) with hfib
  have hsplit : ∀ a, ∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ a ∈ zsupp σ), α σ
      = ∑ σ ∈ fib, if a ∈ zsupp σ then α σ else 0 := by
    intro a
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hfull : ∀ a ∈ P.singletons, ∀ σ₀ ∈ fib,
      ∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ a ∈ zsupp σ), α σ
        = if a ∈ zsupp σ₀ then ∑ σ ∈ fib, α σ else 0 := by
    intro a ha σ₀ hσ₀
    have ha' : ({a} : Finset (Fin n)) ∈ P.parts := by simpa [Part.singletons] using ha
    have hiff : ∀ σ ∈ fib, (a ∈ zsupp σ ↔ a ∈ zsupp σ₀) := by
      intro σ hσ
      have hσ' : blockSum P σ = τ := (mem_filter.1 hσ).2
      have hσ₀' : blockSum P σ₀ = τ := (mem_filter.1 hσ₀).2
      have := apply_eq_of_blockSum_eq_of_singleton_mem ha' (hσ'.trans hσ₀'.symm)
      simp [zsupp, this]
    rw [hsplit]
    calc ∑ σ ∈ fib, (if a ∈ zsupp σ then α σ else 0)
        = ∑ σ ∈ fib, (if a ∈ zsupp σ₀ then α σ else 0) :=
          sum_congr rfl fun σ hσ => by simp only [hiff σ hσ]
      _ = _ := by split_ifs <;> simp
  have hzero : ∀ a, (∀ σ ∈ fib, a ∉ zsupp σ) →
      ∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ a ∈ zsupp σ), α σ = 0 := by
    intro a h
    rw [hsplit]
    exact sum_eq_zero fun σ hσ => by simp [h σ hσ]
  by_cases hβ : ∑ σ ∈ fib, α σ = 0
  · rw [hβ, map_zero, mul_zero]
    refine le_of_eq (sum_eq_zero fun a ha => ?_)
    by_cases h : ∃ σ₀ ∈ fib, a ∈ zsupp σ₀
    · obtain ⟨σ₀, hσ₀, -⟩ := h
      rw [hfull a ha σ₀ hσ₀, hβ]
      simp
    · push Not at h
      rw [hzero a h, map_zero]
  · obtain ⟨σ₀, hσ₀, hασ₀⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hcard : (zsupp σ₀).card ≤ t := by
      by_contra hc
      exact hασ₀ (hα σ₀ (by omega))
    calc ∑ a ∈ P.singletons, Complex.normSq
          (∑ σ ∈ univ.filter (fun σ => blockSum P σ = τ ∧ a ∈ zsupp σ), α σ)
        = ∑ a ∈ P.singletons,
            if a ∈ zsupp σ₀ then Complex.normSq (∑ σ ∈ fib, α σ) else 0 :=
          sum_congr rfl fun a ha => by rw [hfull a ha σ₀ hσ₀]; split_ifs <;> simp
      _ = ∑ a ∈ P.singletons ∩ zsupp σ₀, Complex.normSq (∑ σ ∈ fib, α σ) := sum_ite_mem _ _ _
      _ ≤ ∑ a ∈ zsupp σ₀, Complex.normSq (∑ σ ∈ fib, α σ) :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Complex.normSq_nonneg _
      _ = (zsupp σ₀).card * Complex.normSq (∑ σ ∈ fib, α σ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ t * Complex.normSq (∑ σ ∈ fib, α σ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Complex.normSq_nonneg _)

/-- Lemma 6.8 for one partition: if `α` vanishes on supports larger than `t`, then highlighting
each singleton of `P` in turn gives at most `t` times the transfer norm of `P`. -/
theorem sum_foldSq_singletons_le (P : Part n) {t : ℕ} (α : (Fin n → ZMod q) → ℂ)
    (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) :
    ∑ a ∈ P.singletons, foldSq P {S | {a} ⊆ S} α ≤ t * foldSq P Set.univ α := by
  unfold foldSq
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  simp only [Set.mem_ofPred_eq, singleton_subset_iff, Set.mem_univ, and_true]
  exact sum_normSq_fiber_singletons_le P α hα τ

/-- Summing over the types `μ` of `Mh` above `ν` is summing over the singletons of `partU ν`. -/
theorem sum_filter_unhl_eq_sum_singletons {Mu Mh : Type} [Fintype Mh] [DecidableEq Mu]
    (partU : Mu → Part n) (partH : Mh → Part n) (hlH : Mh → Finset (Fin n)) (unhl : Mh → Mu)
    (hpart : ∀ μ, partH μ = partU (unhl μ))
    (hhl : ∀ μ, ∃ a, hlH μ = {a} ∧ ({a} : Finset (Fin n)) ∈ (partH μ).parts)
    (hcover : ∀ ν a, ({a} : Finset (Fin n)) ∈ (partU ν).parts → ∃! μ, unhl μ = ν ∧ hlH μ = {a})
    {β : Type} [AddCommMonoid β] (f : Finset (Fin n) → β) (ν : Mu) :
    ∑ μ ∈ univ.filter (fun μ => unhl μ = ν), f (hlH μ) = ∑ a ∈ (partU ν).singletons, f {a} := by
  choose a ha hamem using hhl
  refine sum_bij (fun μ _ => a μ) ?_ ?_ ?_ ?_
  · intro μ hμ
    have hμ' : unhl μ = ν := (mem_filter.1 hμ).2
    have := hamem μ
    rw [hpart, hμ'] at this
    simpa [Part.singletons] using this
  · intro μ₁ hμ₁ μ₂ hμ₂ h
    have h1 : unhl μ₁ = ν := (mem_filter.1 hμ₁).2
    have h2 : unhl μ₂ = ν := (mem_filter.1 hμ₂).2
    have hm := hamem μ₁
    rw [hpart, h1] at hm
    exact (hcover ν (a μ₁) hm).unique ⟨h1, ha μ₁⟩ ⟨h2, by rw [ha μ₂, h]⟩
  · intro b hb
    have hb' : ({b} : Finset (Fin n)) ∈ (partU ν).parts := by simpa [Part.singletons] using hb
    obtain ⟨μ, ⟨h1, h2⟩, -⟩ := hcover ν b hb'
    refine ⟨μ, by simpa using h1, ?_⟩
    simpa using (ha μ).symm.trans h2
  · intro μ _
    rw [ha μ]

/-- Lemma 6.8 for one column: if `α` vanishes on supports larger than `t`, the highlighted
fold sums over `Mh` are at most `t` times the transfer fold sums over `Mu`. -/
theorem sum_foldSq_hlKnow_le_of_singleton {Mu Mh : Type} [Fintype Mu] [DecidableEq Mu]
    [Fintype Mh] (partU : Mu → Part n) (partH : Mh → Part n) (hlH : Mh → Finset (Fin n))
    (unhl : Mh → Mu) (hpart : ∀ μ, partH μ = partU (unhl μ))
    (hhl : ∀ μ, ∃ a, hlH μ = {a} ∧ ({a} : Finset (Fin n)) ∈ (partH μ).parts)
    (hcover : ∀ ν a, ({a} : Finset (Fin n)) ∈ (partU ν).parts → ∃! μ, unhl μ = ν ∧ hlH μ = {a})
    {t : ℕ} (α : (Fin n → ZMod q) → ℂ) (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) :
    ∑ μ, foldSq (partH μ) (hlKnow hlH μ) α ≤ t * ∑ ν, foldSq (partU ν) Set.univ α := by
  calc ∑ μ, foldSq (partH μ) (hlKnow hlH μ) α
      = ∑ ν, ∑ μ ∈ univ.filter (fun μ => unhl μ = ν), foldSq (partU ν) {S | hlH μ ⊆ S} α := by
        rw [← sum_fiberwise univ unhl (fun μ => foldSq (partH μ) (hlKnow hlH μ) α)]
        refine sum_congr rfl fun ν _ => sum_congr rfl fun μ hμ => ?_
        rw [hpart, (mem_filter.1 hμ).2]
        rfl
    _ = ∑ ν, ∑ a ∈ (partU ν).singletons, foldSq (partU ν) {S | {a} ⊆ S} α :=
        sum_congr rfl fun ν _ => sum_filter_unhl_eq_sum_singletons partU partH hlH unhl hpart hhl
          hcover (fun B => foldSq (partU ν) {S | B ⊆ S} α) ν
    _ ≤ ∑ ν, t * foldSq (partU ν) Set.univ α :=
        sum_le_sum fun ν _ => sum_foldSq_singletons_le _ α hα
    _ = _ := (mul_sum ..).symm

/-- Counting: if every partition of `Mu` has at least `s` singletons, `s |Mu| ≤ |Mh|`. -/
theorem mul_card_le_card_of_singletons {Mu Mh : Type} [Fintype Mu] [DecidableEq Mu]
    [Fintype Mh] (partU : Mu → Part n) (partH : Mh → Part n) (hlH : Mh → Finset (Fin n))
    (unhl : Mh → Mu) (hpart : ∀ μ, partH μ = partU (unhl μ))
    (hhl : ∀ μ, ∃ a, hlH μ = {a} ∧ ({a} : Finset (Fin n)) ∈ (partH μ).parts)
    (hcover : ∀ ν a, ({a} : Finset (Fin n)) ∈ (partU ν).parts → ∃! μ, unhl μ = ν ∧ hlH μ = {a})
    {s : ℕ} (hsing : ∀ ν, s ≤ (partU ν).singletons.card) :
    s * Fintype.card Mu ≤ Fintype.card Mh := by
  have hfib : ∀ ν, (univ.filter (fun μ => unhl μ = ν)).card = (partU ν).singletons.card := by
    intro ν
    simpa using sum_filter_unhl_eq_sum_singletons partU partH hlH unhl hpart hhl hcover
      (fun _ => (1 : ℕ)) ν
  calc s * Fintype.card Mu = ∑ _ν : Mu, s := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ ν, (partU ν).singletons.card := sum_le_sum fun ν _ => hsing ν
    _ = ∑ ν, (univ.filter (fun μ => unhl μ = ν)).card := by simp only [hfib]
    _ = Fintype.card Mh := by
        rw [← card_univ, card_eq_sum_card_fiberwise (f := unhl) (fun _ _ => mem_univ _)]

/-- **Lemma 6.8** [Bel26]: let the highlighted collection `Mh` consist of the partitions of `Mu`
(through `unhl`) with one singleton highlighted, each singleton of each partition exactly once,
and let every partition of `Mu` have at least `s > 0` singletons. Then for `ψ` with at most `t`
records, `‖Υ⁺_{Mh} ψ‖² ≤ (t/s) ‖Υ_{Mu} ψ‖²`. -/
theorem jNormSq_knowOp_singleton_le {Mu Mh : Type} [Fintype Mu] [DecidableEq Mu] [Nonempty Mu]
    [Fintype Mh] [DecidableEq Mh] [Nonempty Mh]
    (partU : Mu → Part n) (partH : Mh → Part n) (hlH : Mh → Finset (Fin n)) (unhl : Mh → Mu)
    {s : ℕ} (hs : 0 < s)
    (hpart : ∀ μ, partH μ = partU (unhl μ))
    (hhl : ∀ μ, ∃ a, hlH μ = {a} ∧ ({a} : Finset (Fin n)) ∈ (partH μ).parts)
    (hcover : ∀ ν a, ({a} : Finset (Fin n)) ∈ (partU ν).parts → ∃! μ, unhl μ = ν ∧ hlH μ = {a})
    (hsing : ∀ ν, s ≤ (partU ν).singletons.card)
    {B : Type} [Fintype B] (t : ℕ) (ψ : JVec (unifZ n q).Supp B)
    (hψ : (unifZ n q).recLe t * ψ = ψ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist partH q) rRead rType (hlKnow hlH) * ψ)
      ≤ (t / s : ℝ) * jNormSq (xferOp (unifZ n q) (relaxedDist partU q) rRead * ψ) := by
  have hcol : ∀ b, (unifZ n q).recLe t *ᵥ (fun x => ψ x b) = fun x => ψ x b := by
    intro b
    funext x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hψ x) b
  have h1 := jNormSq_knowOp_mul partH (hlKnow hlH) univ ψ
  have h2 := jNormSq_knowOp_mul partU (fun _ => Set.univ) univ ψ
  simp only [mem_univ, ↓reduceIte, knowOp_univ] at h1 h2
  rw [h1, h2]
  have hX : ∀ b, ∑ μ, foldSq (partH μ) (hlKnow hlH μ) (fourierCoeff fun x => ψ x b)
      ≤ t * ∑ ν, foldSq (partU ν) Set.univ (fourierCoeff fun x => ψ x b) := fun b =>
    sum_foldSq_hlKnow_le_of_singleton partU partH hlH unhl hpart hhl hcover _
      fun _ hσ => fourierCoeff_eq_zero_of_recLe (hcol b) hσ
  have hY : 0 ≤ ∑ b, ∑ ν, foldSq (partU ν) Set.univ (fourierCoeff fun x => ψ x b) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_foldSq _ _ _
  have hcard : (s : ℝ) * Fintype.card Mu ≤ Fintype.card Mh := by
    exact_mod_cast mul_card_le_card_of_singletons partU partH hlH unhl hpart hhl hcover hsing
  have hMu : (0 : ℝ) < Fintype.card Mu := by exact_mod_cast Fintype.card_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc 1 / (Fintype.card Mh : ℝ)
        * ∑ b, ∑ μ, foldSq (partH μ) (hlKnow hlH μ) (fourierCoeff fun x => ψ x b)
      ≤ 1 / (Fintype.card Mh : ℝ)
        * (t * ∑ b, ∑ ν, foldSq (partU ν) Set.univ (fourierCoeff fun x => ψ x b)) := by
        gcongr
        rw [mul_sum]
        exact sum_le_sum fun b _ => hX b
    _ ≤ 1 / ((s : ℝ) * Fintype.card Mu)
        * (t * ∑ b, ∑ ν, foldSq (partU ν) Set.univ (fourierCoeff fun x => ψ x b)) := by
        gcongr
    _ = (t / s : ℝ) * (1 / (Fintype.card Mu : ℝ)
        * ∑ b, ∑ ν, foldSq (partU ν) Set.univ (fourierCoeff fun x => ψ x b)) := by
        field_simp

end QuantumQueryProblems.KDistinctness.Lower
