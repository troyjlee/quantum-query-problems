import QuantumQueryProblems.StockTrading.Blocks

/-!
# Cardinality of an agreement block
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

/-- A Boolean path with identical endpoint bits has an even transition count. -/
theorem changes_mod_two (h : Holdings n) :
    changes h % 2 = if h 0 = h (Fin.last n) then 0 else 1 := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    let tail : Holdings n := fun j => h j.succ
    have he : changes h = (if h 0 = h (0 : Fin (n + 1)).succ then 0 else 1) +
        changes tail := by
      simp only [changes, Fin.sum_univ_succ]
      rfl
    have ht := ih tail
    have hfirst : tail 0 = h (0 : Fin (n + 1)).succ := rfl
    have hlast : tail (Fin.last n) = h (Fin.last (n + 1)) := rfl
    rw [hfirst, hlast] at ht
    rw [he, Nat.add_mod, ht]
    generalize h 0 = b₀ at *
    generalize h (0 : Fin (n + 1)).succ = b₁ at *
    generalize h (Fin.last (n + 1)) = b₂ at *
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp

/-- A change in the number of transitions can only occur at an edge
whose two vertices differ in their agreement status. -/
private theorem diff_zero {h g : Holdings n} (i : Fin n)
    (he : (h i.castSucc = g i.castSucc) ↔ (h i.succ = g i.succ)) :
    edgeChange g i - edgeChange h i = 0 := by
  by_cases hl : h i.castSucc = g i.castSucc
  · simp [edgeChange, hl, he.mp hl]
  · have hr : h i.succ ≠ g i.succ := fun hv => hl (he.mpr hv)
    have hh := transition_eq_of_disagree hl hr
    by_cases hyd : h i.castSucc = h i.succ
    · simp [edgeChange, hyd, hh.mp hyd]
    · have hgd : g i.castSucc ≠ g i.succ := fun hv => hyd (hh.mpr hv)
      simp [edgeChange, hyd, hgd]

private theorem diff_abs_le_one (h g : Holdings n) (i : Fin n) :
    |edgeChange g i - edgeChange h i| ≤ 1 := by
  unfold edgeChange
  split <;> split <;> norm_num

/-- Each block has at most one entrance and at most one exit. -/
private theorem boundary_sum_le (h g : Holdings n) (a : Fin (n + 1)) :
    ∑ i : Fin n, |if block h g i.castSucc = a then edgeChange g i - edgeChange h i else 0| ≤ 2 := by
  classical
  let enter := Finset.univ.filter fun i : Fin n =>
    block h g i.castSucc = a ∧ h i.castSucc = g i.castSucc ∧ h i.succ ≠ g i.succ
  let exit := Finset.univ.filter fun i : Fin n =>
    block h g i.castSucc = a ∧ h i.castSucc ≠ g i.castSucc ∧ h i.succ = g i.succ
  have henter : enter.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hia := (block_eq_of_agree hi'.2.1).symm.trans hi'.1
    have hja := (block_eq_of_agree hj'.2.1).symm.trans hj'.1
    exact Fin.ext (show i.castSucc.val = j.castSucc.val from congrArg Fin.val (hia.trans hja.symm))
  have hexit : exit.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have hle : i.succ ≤ j.castSucc := show i.val + 1 ≤ j.val by omega
      have hl := le_block_of_agree hle hi'.2.2
      rw [hj'.1] at hl
      have hr := block_le h g i.castSucc
      rw [hi'.1] at hr
      have hl' : i.val + 1 ≤ a.val := hl
      have hr' : a.val ≤ i.val := hr
      omega
    · exact hij
    · have hle : j.succ ≤ i.castSucc := show j.val + 1 ≤ i.val by omega
      have hl := le_block_of_agree hle hj'.2.2
      rw [hi'.1] at hl
      have hr := block_le h g j.castSucc
      rw [hj'.1] at hr
      have hl' : j.val + 1 ≤ a.val := hl
      have hr' : a.val ≤ j.val := hr
      omega
  calc
    _ ≤ ∑ i : Fin n, ((if i ∈ enter then 1 else 0) + (if i ∈ exit then 1 else 0) : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases ha : block h g i.castSucc = a
      · by_cases hl : h i.castSucc = g i.castSucc <;> by_cases hr : h i.succ = g i.succ
        · simp [enter, exit, ha, hl, hr, diff_zero i (iff_of_true hl hr)]
        · simpa [enter, exit, ha, hl, hr] using diff_abs_le_one h g i
        · simpa [enter, exit, ha, hl, hr] using diff_abs_le_one h g i
        · simp [enter, exit, ha, hl, hr, diff_zero i (iff_of_false hl hr)]
      · simp [enter, exit, ha]
    _ = (enter.card : ℤ) + exit.card := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 2 := by omega

theorem blockChanges_abs_le_two (h g : Holdings n) (a : Fin (n + 1)) :
    |blockChanges h g a| ≤ 2 :=
  (Finset.abs_sum_le_sum_abs _ _).trans (boundary_sum_le h g a)

/-- The changes in trade count of a block are exactly half its changes in
transition count. For legal input schedules this is an integer in {-1,0,1}. -/
def blockDelta (h g : Holdings n) (a : Fin (n + 1)) : ℤ :=
  blockChanges h g a / 2

theorem blockDelta_twice {market : Fin n → Quote} {h g : Holdings n}
    (hh : Legal market h) (hg : Legal market g) (a : Fin (n + 1)) :
    2 * blockDelta h g a = blockChanges h g a := by
  have hs := legal_mix hh hg {a}
  have hc₁ : changes (mix h g {a}) % 2 = 0 := by
    simpa [hs.1, hs.2.1] using changes_mod_two (mix h g {a})
  have hc₂ : changes h % 2 = 0 := by
    simpa [hh.1, hh.2.1] using changes_mod_two h
  have hc := changes_mix h g {a}
  simp only [Finset.sum_singleton] at hc
  unfold blockDelta
  omega

theorem blockDelta_cases {market : Fin n → Quote} {h g : Holdings n}
    (hh : Legal market h) (hg : Legal market g) (a : Fin (n + 1)) :
    blockDelta h g a = -1 ∨ blockDelta h g a = 0 ∨ blockDelta h g a = 1 := by
  have hb := abs_le.mp (blockChanges_abs_le_two h g a)
  have ht := blockDelta_twice hh hg a
  omega

theorem changes_mix_delta {market : Fin n → Quote} {h g : Holdings n}
    (hh : Legal market h) (hg : Legal market g) (s : Finset (Fin (n + 1))) :
    (changes (mix h g s) : ℤ) - changes h = 2 * ∑ a ∈ s, blockDelta h g a := by
  rw [changes_mix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (blockDelta_twice hh hg a).symm

end QuantumQueryProblems.StockTrading
