import QuantumQueryProblems.KDistinctness.Upper.Assignment

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# k-distinctness upper bound: structure of assignments with `⋆`

Lemmas about `shown` and `assign` (`Assignment.lean`) used in the feasibility proof
(formalization plan, (F2) and (F3)).

* `mem_shown_iff`: the recursive definition by levels is the fixed point "an element shows iff
  it is at level `1`, or some shown element in a part its label reads from has the same value".
  Reading lowers the level by exactly one, so every argument below is an induction on the level.
* `shown_mono`: for a fixed input, a shown element stays shown when the labelled set is extended
  (`LSet.Sub`: every loaded element keeps its part).
* `mem_shown_before_iff`, `assign_before`: **prefix stability** (F2). The status of an element
  depends only on lower levels, so it is the same in `S` and in the part of `S` preceding any
  later element.
* `exists_first_disagreement`, `lowest_disagreement`: at the first element (in the order of `S`)
  where two assignments differ, the raw values differ and at least one of them is shown.
* `disagree_mono`: **monotonicity of disagreement** (F3). If two inputs disagree on `S`, they
  disagree on every extension of `S` (the shown value at the first disagreement stays shown).
  [Bel12] uses this in the proof of Lemma 9 and proves only the case of a prefix.
* `shown_update`: loading one new element `t₀` that shows, when no element of a part reading
  from its label has its value, adds `t₀` to the shown elements and changes nothing else.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-! ## Labels and levels -/

theorem Label.one_le_level (ℓ : Label k) : 1 ≤ ℓ.level := ℓ.2.1

theorem Label.level_lt (ℓ : Label k) : ℓ.level < k := ℓ.1.level.isLt

theorem Label.ReadsFrom.level_eq {ℓ ℓ' : Label k} (h : ℓ.ReadsFrom ℓ') :
    ℓ'.level + 1 = ℓ.level := h.1

namespace LSet

/-- `S'` **extends** `S`: every loaded element of `S` is loaded into the same part of `S'`. -/
def Sub (S S' : LSet n k) : Prop := ∀ t ℓ, S t = some ℓ → S' t = some ℓ

theorem Sub.refl (S : LSet n k) : S.Sub S := fun _ _ h => h

theorem Sub.trans {S S' S'' : LSet n k} (h : S.Sub S') (h' : S'.Sub S'') : S.Sub S'' :=
  fun t ℓ ht => h' t ℓ (h t ℓ ht)

theorem levelOf_of_eq_some {S : LSet n k} {t : Fin n} {ℓ : Label k} (h : S t = some ℓ) :
    S.levelOf t = ℓ.level := by
  unfold levelOf; rw [h]

theorem levelOf_of_eq_none {S : LSet n k} {t : Fin n} (h : S t = none) : S.levelOf t = 0 := by
  unfold levelOf; rw [h]

/-- The order of `S` is the order of the keys `levelOf t · n + t`. -/
theorem precedes_iff_key (S : LSet n k) (t j : Fin n) :
    S.Precedes t j ↔ S.levelOf t * n + t.val < S.levelOf j * n + j.val := by
  have ht := t.isLt
  have hj := j.isLt
  unfold Precedes
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · have : (S.levelOf t + 1) * n ≤ S.levelOf j * n := Nat.mul_le_mul_right n h
      rw [Nat.add_mul, one_mul] at this
      omega
    · rw [h1]; exact Nat.add_lt_add_left (Fin.lt_def.mp h2) _
  · intro h
    rcases lt_trichotomy (S.levelOf t) (S.levelOf j) with h1 | h1 | h1
    · exact Or.inl h1
    · rw [h1] at h
      exact Or.inr ⟨h1, Fin.lt_def.mpr (by omega)⟩
    · exfalso
      have : (S.levelOf j + 1) * n ≤ S.levelOf t * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, one_mul] at this
      omega

theorem precedes_of_levelOf_lt {S : LSet n k} {t j : Fin n} (h : S.levelOf t < S.levelOf j) :
    S.Precedes t j := Or.inl h

theorem before_apply (S : LSet n k) (j t : Fin n) :
    S.before j t = if S.Precedes t j then S t else none := rfl

theorem before_sub (S : LSet n k) (j : Fin n) : (S.before j).Sub S := by
  intro t ℓ h
  rw [before_apply] at h
  split_ifs at h
  · exact h

end LSet

/-! ## The fixed-point characterization of `shown` -/

theorem exists_of_mem_shownUpTo {z : Fin n → σ} {S : LSet n k} {m : ℕ} {t : Fin n}
    (h : t ∈ shownUpTo z S m) : ∃ ℓ, S t = some ℓ := by
  induction m with
  | zero => simp [shownUpTo] at h
  | succ m ih =>
    simp only [shownUpTo, mem_union, mem_filter, mem_univ, true_and] at h
    rcases h with h | ⟨ℓ, hℓ, -⟩
    · exact ih h
    · exact ⟨ℓ, hℓ⟩

theorem mem_shownUpTo_iff (z : Fin n → σ) (S : LSet n k) {t : Fin n} {ℓ : Label k}
    (ht : S t = some ℓ) (m : ℕ) :
    t ∈ shownUpTo z S m ↔ ℓ.level ≤ m ∧ (ℓ.level = 1 ∨ ∃ t' ∈ shownUpTo z S (ℓ.level - 1),
      ∃ ℓ' : Label k, S t' = some ℓ' ∧ ℓ.ReadsFrom ℓ' ∧ z t' = z t) := by
  have h1 := ℓ.one_le_level
  induction m with
  | zero =>
    simp only [shownUpTo, notMem_empty, false_iff, not_and]
    intro h; omega
  | succ m ih =>
    simp only [shownUpTo, mem_union, mem_filter, mem_univ, true_and, ih, ht, Option.some.injEq]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨ℓ₀, rfl, h2, h3⟩)
      · exact ⟨by omega, h3⟩
      · refine ⟨by omega, ?_⟩
        rcases h3 with h3 | h3
        · left; omega
        · right; rw [show ℓ.level - 1 = m by omega]; exact h3
    · rintro ⟨h2, h3⟩
      rcases Nat.lt_or_ge ℓ.level (m + 1) with h | h
      · left; exact ⟨by omega, h3⟩
      · right
        refine ⟨ℓ, rfl, by omega, ?_⟩
        rcases h3 with h3 | h3
        · left; omega
        · right; rw [show m = ℓ.level - 1 by omega]; exact h3

theorem mem_shownUpTo_iff_mem_shown (z : Fin n → σ) (S : LSet n k) {t : Fin n} {ℓ : Label k}
    (ht : S t = some ℓ) {m : ℕ} (hm : ℓ.level ≤ m) :
    t ∈ shownUpTo z S m ↔ t ∈ shown z S := by
  unfold shown
  rw [mem_shownUpTo_iff z S ht m, mem_shownUpTo_iff z S ht k]
  have := ℓ.level_lt
  constructor
  · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨-, h⟩; exact ⟨hm, h⟩

/-- **The fixed point**: an element shows iff it is loaded, and at level `1` or matched by a shown
element in a part its label reads from. -/
theorem mem_shown_iff (z : Fin n → σ) (S : LSet n k) (t : Fin n) :
    t ∈ shown z S ↔ ∃ ℓ : Label k, S t = some ℓ ∧ (ℓ.level = 1 ∨ ∃ t' ∈ shown z S,
      ∃ ℓ' : Label k, S t' = some ℓ' ∧ ℓ.ReadsFrom ℓ' ∧ z t' = z t) := by
  constructor
  · intro h
    obtain ⟨ℓ, hℓ⟩ := exists_of_mem_shownUpTo h
    refine ⟨ℓ, hℓ, ?_⟩
    have h' := (mem_shownUpTo_iff z S hℓ k).mp h
    rcases h'.2 with h2 | ⟨t', ht', ℓ', hS', hr, hz⟩
    · exact Or.inl h2
    · refine Or.inr ⟨t', ?_, ℓ', hS', hr, hz⟩
      exact (mem_shownUpTo_iff_mem_shown z S hS' (by have := hr.1; omega)).mp ht'
  · rintro ⟨ℓ, hℓ, h⟩
    unfold shown
    rw [mem_shownUpTo_iff z S hℓ k]
    refine ⟨ℓ.level_lt.le, ?_⟩
    rcases h with h | ⟨t', ht', ℓ', hS', hr, hz⟩
    · exact Or.inl h
    · refine Or.inr ⟨t', ?_, ℓ', hS', hr, hz⟩
      exact (mem_shownUpTo_iff_mem_shown z S hS' (by have := hr.1; omega)).mpr ht'

theorem exists_of_mem_shown {z : Fin n → σ} {S : LSet n k} {t : Fin n} (h : t ∈ shown z S) :
    ∃ ℓ, S t = some ℓ := by
  obtain ⟨ℓ, hℓ, -⟩ := (mem_shown_iff z S t).mp h
  exact ⟨ℓ, hℓ⟩

theorem mem_shown_of_level_one {z : Fin n → σ} {S : LSet n k} {t : Fin n} {ℓ : Label k}
    (ht : S t = some ℓ) (h1 : ℓ.level = 1) : t ∈ shown z S :=
  (mem_shown_iff z S t).mpr ⟨ℓ, ht, Or.inl h1⟩

/-- An element at level `≥ 2` shows iff it is matched by a shown element of a part it reads. -/
theorem mem_shown_iff_of_level_ne_one {z : Fin n → σ} {S : LSet n k} {t : Fin n} {ℓ : Label k}
    (ht : S t = some ℓ) (h1 : ℓ.level ≠ 1) :
    t ∈ shown z S ↔ ∃ t' ∈ shown z S, ∃ ℓ' : Label k, S t' = some ℓ' ∧ ℓ.ReadsFrom ℓ' ∧
      z t' = z t := by
  rw [mem_shown_iff]
  constructor
  · rintro ⟨ℓ₀, h₀, h⟩
    rw [ht, Option.some.injEq] at h₀
    subst h₀
    exact h.resolve_left h1
  · intro h
    exact ⟨ℓ, ht, Or.inr h⟩

/-- Strong induction on the level of a loaded element. -/
theorem induction_level {S : LSet n k} {P : Fin n → Prop}
    (h : ∀ t ℓ, S t = some ℓ → (∀ t' ℓ', S t' = some ℓ' → ℓ'.level < ℓ.level → P t') → P t) :
    ∀ t ℓ, S t = some ℓ → P t := by
  suffices ∀ m, ∀ t ℓ, S t = some ℓ → ℓ.level = m → P t from
    fun t ℓ ht => this _ t ℓ ht rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ℓ ht hm
    exact h t ℓ ht fun t' ℓ' ht' hlt => ih ℓ'.level (by omega) t' ℓ' ht' rfl

/-! ## Monotonicity and prefix stability -/

/-- **Shown values stay shown** under extension of the labelled set. -/
theorem shown_mono (z : Fin n → σ) {S S' : LSet n k} (h : S.Sub S') :
    shown z S ⊆ shown z S' := by
  intro t ht
  obtain ⟨ℓ, hℓ⟩ := exists_of_mem_shown ht
  revert ht
  refine induction_level (S := S) (P := fun t => t ∈ shown z S → t ∈ shown z S') ?_ t ℓ hℓ
  intro t ℓ hℓ ih ht
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := (mem_shown_iff z S t).mp ht
  rw [hℓ, Option.some.injEq] at hℓ₀
  subst hℓ₀
  rw [mem_shown_iff]
  refine ⟨ℓ, h t ℓ hℓ, ?_⟩
  rcases hc with h1 | ⟨t', ht', ℓ', hS', hr, hz⟩
  · exact Or.inl h1
  · exact Or.inr ⟨t', ih t' ℓ' hS' (by have := hr.1; omega) ht', ℓ', h t' ℓ' hS', hr, hz⟩

/-- **Prefix stability** (F2): an element preceding `j` has the same status in `S.before j` as
in `S`. -/
theorem mem_shown_before_iff (z : Fin n → σ) (S : LSet n k) {j t : Fin n}
    (ht : S.Precedes t j) : t ∈ shown z (S.before j) ↔ t ∈ shown z S := by
  refine ⟨fun h => shown_mono z (S.before_sub j) h, fun h => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_of_mem_shown h
  revert ht h
  refine induction_level (S := S)
    (P := fun t => S.Precedes t j → t ∈ shown z S → t ∈ shown z (S.before j)) ?_ t ℓ hℓ
  intro t ℓ hℓ ih ht h
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := (mem_shown_iff z S t).mp h
  rw [hℓ, Option.some.injEq] at hℓ₀
  subst hℓ₀
  have hb : S.before j t = some ℓ := by rw [LSet.before_apply, ite_eq_left ht, hℓ]
  rw [mem_shown_iff]
  refine ⟨ℓ, hb, ?_⟩
  rcases hc with h1 | ⟨t', ht', ℓ', hS', hr, hz⟩
  · exact Or.inl h1
  · have hlt : ℓ'.level < ℓ.level := by have := hr.1; omega
    have hpre : S.Precedes t' j := by
      apply LSet.precedes_of_levelOf_lt
      rw [LSet.levelOf_of_eq_some hS']
      rcases ht with ht | ⟨ht, -⟩
      · rw [LSet.levelOf_of_eq_some hℓ] at ht; omega
      · rw [LSet.levelOf_of_eq_some hℓ] at ht; omega
    refine Or.inr ⟨t', ih t' ℓ' hS' hlt hpre ht', ℓ', ?_, hr, hz⟩
    rw [LSet.before_apply, ite_eq_left hpre, hS']

/-! ## Assignments -/

theorem assign_of_eq_none {z : Fin n → σ} {S : LSet n k} {t : Fin n} (h : S t = none) :
    assign z S t = none := by
  simp [assign, h]

theorem assign_of_eq_some {z : Fin n → σ} {S : LSet n k} {t : Fin n} {ℓ : Label k}
    (h : S t = some ℓ) :
    assign z S t = some (if t ∈ shown z S then some (z t) else none) := by
  simp [assign, h]

theorem assign_of_mem_shown {z : Fin n → σ} {S : LSet n k} {t : Fin n} (h : t ∈ shown z S) :
    assign z S t = some (some (z t)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_of_mem_shown h
  rw [assign_of_eq_some hℓ, ite_eq_left h]

/-- Two assignments agree at a loaded element iff it shows in both or in neither, with equal
values when it shows. -/
theorem assign_eq_iff {x y : Fin n → σ} {S : LSet n k} {t : Fin n} {ℓ : Label k}
    (h : S t = some ℓ) :
    assign x S t = assign y S t ↔
      (t ∈ shown x S ↔ t ∈ shown y S) ∧ (t ∈ shown x S → x t = y t) := by
  rw [assign_of_eq_some h, assign_of_eq_some h, Option.some.injEq]
  by_cases hx : t ∈ shown x S <;> by_cases hy : t ∈ shown y S <;> simp [hx, hy]

/-- Assignments on `S.before j`: the assignment on `S` at the elements preceding `j`, and
nothing elsewhere. -/
theorem assign_before (z : Fin n → σ) (S : LSet n k) (j t : Fin n) :
    assign z (S.before j) t = if S.Precedes t j then assign z S t else none := by
  split_ifs with ht
  · cases hS : S t with
    | none =>
      rw [assign_of_eq_none hS, assign_of_eq_none (by rw [LSet.before_apply, ite_eq_left ht, hS])]
    | some ℓ =>
      rw [assign_of_eq_some hS, assign_of_eq_some (by rw [LSet.before_apply, ite_eq_left ht, hS])]
      simp only [mem_shown_before_iff z S ht]
  · exact assign_of_eq_none (by rw [LSet.before_apply, ite_eq_right ht])

theorem assign_before_eq_iff (x y : Fin n → σ) (S : LSet n k) (j : Fin n) :
    assign x (S.before j) = assign y (S.before j) ↔
      ∀ t, S.Precedes t j → assign x S t = assign y S t := by
  constructor
  · intro h t ht
    have := congrFun h t
    rwa [assign_before, assign_before, ite_eq_left ht, ite_eq_left ht] at this
  · intro h
    funext t
    rw [assign_before, assign_before]
    split_ifs with ht
    · exact h t ht
    · rfl

/-! ## The first disagreement -/

/-- If two assignments differ, there is a first element of `S` (in its order) where they
differ. -/
theorem exists_first_disagreement {x y : Fin n → σ} {S : LSet n k}
    (h : assign x S ≠ assign y S) :
    ∃ t, assign x S t ≠ assign y S t ∧ ∀ t', S.Precedes t' t → assign x S t' = assign y S t' := by
  have hne : (univ.filter (fun t => assign x S t ≠ assign y S t)).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
    exact h (funext fun t => not_not.mp (hc (mem_univ t)))
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ (fun t => S.levelOf t * n + t.val) hne
  refine ⟨t, (mem_filter.mp ht).2, fun t' ht' => ?_⟩
  by_contra hc
  have := hmin t' (mem_filter.mpr ⟨mem_univ _, hc⟩)
  rw [LSet.precedes_iff_key] at ht'
  omega

/-- If the assignments agree below the level of `t`, the status of `t` is the same for `x` and
`y` when `x t = y t`. -/
theorem mem_shown_iff_of_agree_below {x y : Fin n → σ} {S : LSet n k} {t : Fin n} {ℓ : Label k}
    (ht : S t = some ℓ) (hxy : x t = y t)
    (hb : ∀ t', S.levelOf t' < ℓ.level → assign x S t' = assign y S t') :
    t ∈ shown x S ↔ t ∈ shown y S := by
  have key : ∀ t' ℓ', S t' = some ℓ' → ℓ.ReadsFrom ℓ' →
      (t' ∈ shown x S ↔ t' ∈ shown y S) ∧ (t' ∈ shown x S → x t' = y t') := fun t' ℓ' h' hr =>
    (assign_eq_iff h').mp (hb t' (by rw [LSet.levelOf_of_eq_some h']; have := hr.1; omega))
  by_cases h1 : ℓ.level = 1
  · exact ⟨fun _ => mem_shown_of_level_one ht h1, fun _ => mem_shown_of_level_one ht h1⟩
  rw [mem_shown_iff_of_level_ne_one ht h1, mem_shown_iff_of_level_ne_one ht h1]
  constructor
  · rintro ⟨t', ht', ℓ', hS', hr, hz⟩
    refine ⟨t', (key t' ℓ' hS' hr).1.mp ht', ℓ', hS', hr, ?_⟩
    rw [← (key t' ℓ' hS' hr).2 ht', hz, hxy]
  · rintro ⟨t', ht', ℓ', hS', hr, hz⟩
    have hx' := (key t' ℓ' hS' hr).1.mpr ht'
    refine ⟨t', hx', ℓ', hS', hr, ?_⟩
    rw [(key t' ℓ' hS' hr).2 hx', hz, hxy]

/-- **The lowest disagreement**: where two assignments first differ (all lower levels agreeing),
the element is loaded, its raw values differ, and it shows for at least one of the inputs. -/
theorem lowest_disagreement {x y : Fin n → σ} {S : LSet n k} {t : Fin n}
    (hne : assign x S t ≠ assign y S t)
    (hb : ∀ t', S.levelOf t' < S.levelOf t → assign x S t' = assign y S t') :
    (∃ ℓ, S t = some ℓ) ∧ x t ≠ y t ∧ (t ∈ shown x S ∨ t ∈ shown y S) := by
  cases hS : S t with
  | none => exact absurd (by rw [assign_of_eq_none hS, assign_of_eq_none hS]) hne
  | some ℓ =>
    rw [LSet.levelOf_of_eq_some hS] at hb
    have hxy : x t ≠ y t := by
      intro hxy
      apply hne
      rw [assign_eq_iff hS]
      have hiff := mem_shown_iff_of_agree_below hS hxy hb
      exact ⟨hiff, fun _ => hxy⟩
    refine ⟨⟨ℓ, rfl⟩, hxy, ?_⟩
    by_contra hc
    push Not at hc
    apply hne
    rw [assign_of_eq_some hS, assign_of_eq_some hS, ite_eq_right hc.1, ite_eq_right hc.2]

/-- **Monotonicity of disagreement** (F3): if `x` and `y` disagree on `S`, they disagree on every
extension of `S`. -/
theorem disagree_mono {x y : Fin n → σ} {S S' : LSet n k} (hS : S.Sub S')
    (h : assign x S ≠ assign y S) : assign x S' ≠ assign y S' := by
  obtain ⟨t, hne, hb⟩ := exists_first_disagreement h
  obtain ⟨⟨ℓ, hℓ⟩, hxy, hsh⟩ :=
    lowest_disagreement hne fun t' ht' => hb t' (LSet.precedes_of_levelOf_lt ht')
  have hℓ' := hS t ℓ hℓ
  intro heq
  have := congrFun heq t
  rw [assign_of_eq_some hℓ', assign_of_eq_some hℓ', Option.some.injEq] at this
  rcases hsh with hsx | hsy
  · rw [ite_eq_left (shown_mono x hS hsx)] at this
    split_ifs at this with h'
    · exact hxy (Option.some.inj this)
  · rw [ite_eq_left (shown_mono y hS hsy)] at this
    split_ifs at this with h'
    · exact hxy (Option.some.inj this)

/-! ## Loading one element -/

theorem sub_update {S : LSet n k} {t₀ : Fin n} (h₀ : S t₀ = none) (o : Option (Label k)) :
    S.Sub (Function.update S t₀ o) := by
  intro t ℓ ht
  have : t ≠ t₀ := by rintro rfl; rw [h₀] at ht; exact absurd ht (by simp)
  rw [Function.update_of_ne this, ht]

/-- **Loading one element.** If `t₀` is loaded into the part `κ` and shows, and no element of a
part reading from `κ` has the value of `t₀`, the shown elements are those of `S` and `t₀`. -/
theorem shown_update {z : Fin n → σ} {S : LSet n k} {t₀ : Fin n} {κ : Label k}
    (h₀ : S t₀ = none) (hsh : t₀ ∈ shown z (Function.update S t₀ (some κ)))
    (hno : ∀ t ℓ, S t = some ℓ → ℓ.ReadsFrom κ → z t ≠ z t₀) :
    shown z (Function.update S t₀ (some κ)) = insert t₀ (shown z S) := by
  set S' := Function.update S t₀ (some κ)
  apply Subset.antisymm
  · intro t ht
    rw [mem_insert]
    by_cases htt : t = t₀
    · exact Or.inl htt
    right
    obtain ⟨ℓ, hℓ⟩ := exists_of_mem_shown ht
    revert ht htt
    refine induction_level (S := S')
      (P := fun t => t ∈ shown z S' → ¬t = t₀ → t ∈ shown z S) ?_ t ℓ hℓ
    intro t ℓ hℓ ih ht htt
    have hSt : S t = some ℓ := by simpa [S', Function.update_of_ne htt] using hℓ
    obtain ⟨ℓ₀, hℓ₀, hc⟩ := (mem_shown_iff z S' t).mp ht
    rw [hℓ, Option.some.injEq] at hℓ₀
    subst hℓ₀
    rw [mem_shown_iff]
    refine ⟨ℓ, hSt, ?_⟩
    rcases hc with h1 | ⟨t', ht', ℓ', hS', hr, hz⟩
    · exact Or.inl h1
    · by_cases ht'0 : t' = t₀
      · subst ht'0
        have : ℓ' = κ := by
          simp only [S', Function.update_self, Option.some.injEq] at hS'
          exact hS'.symm
        subst this
        exact absurd hz.symm (hno t ℓ hSt hr)
      · have hS'' : S t' = some ℓ' := by simpa [S', Function.update_of_ne ht'0] using hS'
        exact Or.inr ⟨t', ih t' ℓ' hS' (by have := hr.1; omega) ht' ht'0, ℓ', hS'', hr, hz⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hsh
    · exact shown_mono z (sub_update h₀ _) ht

end QuantumQueryProblems.KDistinctness.Upper
