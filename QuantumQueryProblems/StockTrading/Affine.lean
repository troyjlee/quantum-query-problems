import QuantumQueryProblems.StockTrading.Eligibility

/-!
# Affine updates to price keys
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

/-- Initially the signed prefix equals the raw doubled midpoint price. -/
theorem signedPrefix_idle (market : Fin n → Quote) (i : Fin n) :
    signedPrefix market (fun _ => false) i = mid (market i) := by
  let indicator := fun v : Fin (n + 1) => if v ≤ i.castSucc then (1 : ℤ) else 0
  have he (v : Fin (n + 1)) :
      (if v ≤ i.castSucc then (1 - 2 * held false) *
        (rightMid market v - leftMid market v) else 0) =
        indicator v * rightMid market v - indicator v * leftMid market v := by
    by_cases hv : v ≤ i.castSucc <;> simp [indicator, hv, held]
  unfold signedPrefix
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : indicator (Fin.last n) * rightMid market (Fin.last n) = 0 := by simp
  have hzero : indicator 0 * leftMid market 0 = 0 := by simp
  rw [hlast, hzero, add_zero, zero_add, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n, if j = i then mid (market i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with hj | rfl | hj
      · have hjs : j.succ ≤ i.castSucc := show j.val + 1 ≤ i.val from hj
        have hjc : j.castSucc ≤ i.castSucc := hj.le
        simp [indicator, hjs, hjc, hj.ne]
      · have hns : ¬j.succ ≤ j.castSucc := by
          change ¬j.val + 1 ≤ j.val
          omega
        simp [indicator, hns]
      · have hnc : ¬j.castSucc ≤ i.castSucc := not_le_of_gt hj
        have hns : ¬j.succ ≤ i.castSucc := by
          change ¬j.val + 1 ≤ i.val
          have hj' : i.val < j.val := hj
          omega
        simp [indicator, hnc, hns, hj.ne']
    _ = _ := by simp

/-- For a price prefix clipped at i and a flip ending at b, the overlap is the
range from a to the smaller of i and b. -/
private theorem prefix_flip_diff (market : Fin n → Quote) (h : Holdings n) (a b i : Fin n) :
    signedPrefix market (dayFlip h a b) i - signedPrefix market h i =
      -2 * ∑ v : Fin (n + 1),
        if a.castSucc < v ∧ v < b.succ ∧ v ≤ i.castSucc then
          (1 - 2 * held (h v)) * (rightMid market v - leftMid market v) else 0 := by
  unfold signedPrefix
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hi : v ≤ i.castSucc <;> by_cases hv : a.castSucc < v ∧ v < b.succ
  · obtain ⟨ha, hb⟩ := hv
    cases hh : h v <;> simp [flip, ha, hb, hi, held, hh] <;> ring
  · simp [flip, hv, hi]
  · simp [hi]
  · simp [hi]

theorem signedPrefix_dayFlip_before (market : Fin n → Quote) (h : Holdings n)
    (a b i : Fin n) (hia : i ≤ a) :
    signedPrefix market (dayFlip h a b) i = signedPrefix market h i := by
  have he := prefix_flip_diff market h a b i
  have hx (v : Fin (n + 1)) : ¬(a.castSucc < v ∧ v < b.succ ∧ v ≤ i.castSucc) := by
    intro hv
    exact (not_lt_of_ge (hv.2.2.trans (show i.castSucc ≤ a.castSucc from hia))) hv.1
  simp only [hx, ite_false, Finset.sum_const_zero, mul_zero, sub_eq_zero] at he
  exact he

theorem signedPrefix_dayFlip_inside (market : Fin n → Quote) (h : Holdings n)
    {a b i : Fin n} (hai : a ≤ i) (hib : i ≤ b) :
    signedPrefix market (dayFlip h a b) i =
      2 * signedPrefix market h a - signedPrefix market h i := by
  have he := prefix_flip_diff market h a b i
  have hx (v : Fin (n + 1)) : (a.castSucc < v ∧ v < b.succ ∧ v ≤ i.castSucc) ↔
      (a.castSucc < v ∧ v < i.succ) := by
    have hh : i.castSucc ≤ b.castSucc := hib
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hh ⊢
    omega
  simp_rw [hx] at he
  rw [← signedPrefix_sub market h hai] at he
  linarith

theorem signedPrefix_dayFlip_after (market : Fin n → Quote) (h : Holdings n)
    {a b i : Fin n} (hab : a ≤ b) (hbi : b ≤ i) :
    signedPrefix market (dayFlip h a b) i =
      signedPrefix market h i + 2 * (signedPrefix market h a - signedPrefix market h b) := by
  have he := prefix_flip_diff market h a b i
  have hx (v : Fin (n + 1)) : (a.castSucc < v ∧ v < b.succ ∧ v ≤ i.castSucc) ↔
      (a.castSucc < v ∧ v < b.succ) := by
    have hh : b.castSucc ≤ i.castSucc := hbi
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hh ⊢
    omega
  simp_rw [hx] at he
  rw [← signedPrefix_sub market h hab] at he
  linarith

end QuantumQueryProblems.StockTrading
