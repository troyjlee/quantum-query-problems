import QuantumQueryProblems.StockTrading.QueryComponents

/-!
# Dyadic rectangles for raw stock intervals
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

def dyadicHalf (H d q : ℕ) : Finset (Fin (2 ^ H)) :=
  Finset.univ.filter fun i => i.val / 2 ^ d = q

def rectanglesAt (H : ℕ) (d : Fin H) : Finset ℕ :=
  Finset.range (2 ^ (H - (d.val + 1)))

theorem dyadicHalf_card (H d q : ℕ) : (dyadicHalf H d q).card ≤ 2 ^ d := by
  classical
  let f : {i // i ∈ dyadicHalf H d q} → Fin (2 ^ d) := fun i =>
    ⟨i.val.val % 2 ^ d, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hmod : i.val.val % 2 ^ d = j.val.val % 2 ^ d := congrArg Fin.val hij
    have hi : i.val.val / 2 ^ d = q := (Finset.mem_filter.mp i.property).2
    have hj : j.val.val / 2 ^ d = q := (Finset.mem_filter.mp j.property).2
    apply Subtype.ext
    apply Fin.ext
    have h₁ := Nat.mod_add_div i.val.val (2 ^ d)
    have h₂ := Nat.mod_add_div j.val.val (2 ^ d)
    rw [hi] at h₁
    rw [hj] at h₂
    omega
  simpa using Fintype.card_le_of_injective f hinj

theorem dyadic_rectangle_order {H d r : ℕ} {i j : Fin (2 ^ H)}
    (hi : i ∈ dyadicHalf H d (2 * r)) (hj : j ∈ dyadicHalf H d (2 * r + 1)) : i < j := by
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  by_contra! hn
  have hd := Nat.div_le_div_right (c := 2 ^ d) (show j.val ≤ i.val from hn)
  omega

/-- Every strictly ordered pair belongs to the rectangle at the first
dyadic scale at which the two indices share a parent. -/
theorem dyadic_rectangle_cover {H : ℕ} {i j : Fin (2 ^ H)} (hij : i < j) :
    ∃ d : Fin H, ∃ r ∈ rectanglesAt H d,
      i ∈ dyadicHalf H d.val (2 * r) ∧ j ∈ dyadicHalf H d.val (2 * r + 1) := by
  have hH : i.val / 2 ^ H = j.val / 2 ^ H := by
    rw [Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt]
  let ex : ∃ k : ℕ, i.val / 2 ^ k = j.val / 2 ^ k := ⟨H, hH⟩
  have htop := Nat.find_min' ex hH
  have he := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro hz
    rw [hz] at he
    simp only [pow_zero, Nat.div_one] at he
    exact (ne_of_lt hij) (Fin.ext he)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdh : d + 1 ≤ H := by omega
  have hne : i.val / 2 ^ d ≠ j.val / 2 ^ d :=
    Nat.find_min ex (by omega)
  have hdle := Nat.div_le_div_right (c := 2 ^ d) (show i.val ≤ j.val from hij.le)
  let r := i.val / 2 ^ (d + 1)
  have hrj : j.val / 2 ^ (d + 1) = r := by
    rw [hd] at he
    exact he.symm
  have hir : (i.val / 2 ^ d) / 2 = r := by
    simp [r, pow_succ, Nat.div_div_eq_div_mul]
  have hjr : (j.val / 2 ^ d) / 2 = r := by
    simpa [pow_succ, Nat.div_div_eq_div_mul] using hrj
  have hil : i.val / 2 ^ d = 2 * r := by omega
  have hjl : j.val / 2 ^ d = 2 * r + 1 := by omega
  have hp : 2 ^ (H - (d + 1)) * 2 ^ (d + 1) = (2 : ℕ)^H := by
    rw [← pow_add]
    congr 1
    omega
  have hr : r < 2 ^ (H - (d + 1)) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [hp]
    exact i.isLt
  exact ⟨⟨d, by omega⟩, r, Finset.mem_range.mpr hr,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩

section Dual

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def dyadicBest (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ) :
    (Fin (2 ^ H) → σ) → PairKey (Fin (2 ^ H)) :=
  layeredCrossingBest Finset.univ (rectanglesAt H)
    (fun d r => dyadicHalf H d.val (2 * r))
    (fun d r => dyadicHalf H d.val (2 * r + 1)) ol cl ov cv

/-- Raw interval: the witnessed dyadic maximum has cost O(sqrt(N log N)),
independent of price bit length. -/
theorem hasDual_dyadicBest (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ) :
    HasDual (dyadicBest H ol cl ov cv)
      (9216 * Real.sqrt (2 ^ H) * (24 * Real.sqrt ((H : ℝ) + 1))) := by
  unfold dyadicBest
  have h := hasDual_layeredCrossingBest (Finset.univ : Finset (Fin H)) (rectanglesAt H)
    (fun d r => dyadicHalf H d.val (2 * r)) (fun d r => dyadicHalf H d.val (2 * r + 1))
    ol cl ov cv (C := 9216 * Real.sqrt (2 ^ H))
    (fun d => 384 * Real.sqrt (2 ^ d.val)) (by positivity) (by intro d _; positivity)
    (by
      intro d _ r _
      have hp : (1 : ℝ) ≤ 2 ^ d.val := one_le_pow₀ (by norm_num)
      have hx (q : ℕ) : Real.sqrt ((dyadicHalf H d.val q).card + 1) ≤
          2 * Real.sqrt (2 ^ d.val) := by
        have hcard : ((dyadicHalf H d.val q).card : ℝ) ≤ 2 ^ d.val := by
          exact_mod_cast dyadicHalf_card H d.val q
        have hh := Real.sqrt_le_sqrt (show ((dyadicHalf H d.val q).card : ℝ) + 1 ≤
            4 * 2 ^ d.val by linarith)
        simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using hh
      linarith [hx (2 * r), hx (2 * r + 1)])
    (by
      intro d _
      let k := H - (d.val + 1)
      have hsum : d.val + (1 + k) = H := by
        dsimp [k]
        have hd := d.isLt
        omega
      have hk : ((rectanglesAt H d).card : ℝ) + 1 ≤ 2 ^ (1 + k) := by
        have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        simp only [rectanglesAt, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]
        change (2 : ℝ) ^ k + 1 ≤ 2 ^ (1 + k)
        rw [pow_add, pow_one]
        linarith
      have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk)
        (Real.sqrt_nonneg ((2 : ℝ)^d.val))
      have he : Real.sqrt (2 ^ d.val) * Real.sqrt (2 ^ (1 + k)) =
          Real.sqrt ((2 : ℝ)^H) := by
        rw [← Real.sqrt_mul (by positivity), ← pow_add, hsum]
      rw [he] at hm
      nlinarith only [hm])
  simpa using h

end Dual

end QuantumQueryProblems.StockTrading
