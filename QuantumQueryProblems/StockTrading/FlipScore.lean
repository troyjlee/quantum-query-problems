import QuantumQueryProblems.StockTrading.Concavity

/-!
# Score and count of an interval flip

Work in doubled monetary units so the midpoint and the spread remain integers.
The gain of an augmenting flip is one ordered-pair score in the signed prefix.
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

/-- Complement the overnight holdings after day a through the night before day b. -/
abbrev dayFlip (h : Holdings n) (a b : Fin n) : Holdings n :=
  flip h a.castSucc b.succ

theorem dayFlip_left (h : Holdings n) (a b i : Fin n) :
    dayFlip h a b i.castSucc = if a < i ∧ i ≤ b then !h i.castSucc else h i.castSucc := by
  have he : (a.castSucc < i.castSucc ∧ i.castSucc < b.succ) ↔ a < i ∧ i ≤ b := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [flip, he]

theorem dayFlip_right (h : Holdings n) (a b i : Fin n) :
    dayFlip h a b i.succ = if a ≤ i ∧ i < b then !h i.succ else h i.succ := by
  have he : (a.castSucc < i.succ ∧ i.succ < b.succ) ↔ a ≤ i ∧ i < b := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [flip, he]

private theorem change_not_left (x y : Bool) :
    (if (!x) = y then (0 : ℤ) else 1) = 1 - (if x = y then 0 else 1) := by
  cases x <;> cases y <;> decide

private theorem change_not_right (x y : Bool) :
    (if x = (!y) then (0 : ℤ) else 1) = 1 - (if x = y then 0 else 1) := by
  cases x <;> cases y <;> decide

theorem edgeChange_dayFlip (h : Holdings n) {a b : Fin n} (hab : a < b) (i : Fin n) :
    edgeChange (dayFlip h a b) i - edgeChange h i =
      if i = a then 1 - 2 * edgeChange h a
      else if i = b then 1 - 2 * edgeChange h b else 0 := by
  rcases lt_trichotomy i a with hia | rfl | hai
  · have hib := hia.trans hab
    simp [edgeChange, dayFlip_left, dayFlip_right, hia.ne, hib.ne,
      not_lt_of_ge hia.le, not_le_of_gt hia]
  · simp only [edgeChange, dayFlip_left, dayFlip_right, lt_irrefl, false_and, le_rfl,
      true_and, hab, ite_false, ite_true, change_not_right]
    ring
  · rcases lt_trichotomy i b with hib | rfl | hbi
    · simp [edgeChange, dayFlip_left, dayFlip_right, hai, hai.le, hib, hib.le, hai.ne', hib.ne]
    · simp only [edgeChange, dayFlip_left, dayFlip_right, hab, le_rfl, and_self,
        ite_true, lt_irrefl, and_false, ite_false, hab.ne', change_not_left]
      ring
    · simp [edgeChange, dayFlip_left, dayFlip_right, hbi.ne', (hab.trans hbi).ne',
        not_le_of_gt hbi, not_lt_of_ge hbi.le]

theorem weighted_change_dayFlip (h : Holdings n) {a b : Fin n} (hab : a < b)
    (w : Fin n → ℤ) :
    (∑ i : Fin n, w i * (edgeChange (dayFlip h a b) i - edgeChange h i)) =
      w a * (1 - 2 * edgeChange h a) + w b * (1 - 2 * edgeChange h b) := by
  have he (i : Fin n) :
      w i * (edgeChange (dayFlip h a b) i - edgeChange h i) =
        (if i = a then w a * (1 - 2 * edgeChange h a) else 0) +
        (if i = b then w b * (1 - 2 * edgeChange h b) else 0) := by
    rw [edgeChange_dayFlip h hab]
    by_cases hia : i = a
    · subst i
      simp [hab.ne]
    · by_cases hib : i = b
      · subst i
        simp [hab.ne']
      · simp [hia, hib]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

theorem changes_dayFlip (h : Holdings n) {a b : Fin n} (hab : a < b) :
    (changes (dayFlip h a b) : ℤ) - changes h =
      2 - 2 * (edgeChange h a + edgeChange h b) := by
  rw [int_changes, int_changes, ← Finset.sum_sub_distrib]
  have he := weighted_change_dayFlip h hab (fun _ => 1)
  simp only [one_mul] at he
  rw [he]
  ring

theorem changes_dayFlip_add_two_iff (h : Holdings n) {a b : Fin n} (hab : a < b) :
    changes (dayFlip h a b) = changes h + 2 ↔
      h a.castSucc = h a.succ ∧ h b.castSucc = h b.succ := by
  have hc := changes_dayFlip h hab
  by_cases ha : h a.castSucc = h a.succ <;> by_cases hb : h b.castSucc = h b.succ <;>
    simp only [edgeChange, ha, hb, ite_true, ite_false, and_true, and_false,
      iff_true, iff_false] at hc ⊢ <;> omega

/-- Doubled midpoint price, and the spread correction in doubled units. -/
def mid (q : Quote) : ℤ := q.buy + q.sell

def spread (q : Quote) : ℤ := q.sell - q.buy

def held (b : Bool) : ℤ := if b then 1 else 0

/-- The midpoint on the right of a vertex (zero past the last day). -/
def rightMid (market : Fin n → Quote) (v : Fin (n + 1)) : ℤ :=
  if hv : v.val < n then mid (market ⟨v.val, hv⟩) else 0

/-- The midpoint on the left of a vertex (zero before the first day). -/
def leftMid (market : Fin n → Quote) (v : Fin (n + 1)) : ℤ :=
  if hv : v.val - 1 < n ∧ 0 < v.val then mid (market ⟨v.val - 1, hv.1⟩) else 0

@[simp] theorem rightMid_castSucc (market : Fin n → Quote) (i : Fin n) :
    rightMid market i.castSucc = mid (market i) := by
  simp [rightMid, i.isLt]

@[simp] theorem leftMid_succ (market : Fin n → Quote) (i : Fin n) :
    leftMid market i.succ = mid (market i) := by
  simp [leftMid, i.isLt]

@[simp] theorem leftMid_zero (market : Fin n → Quote) : leftMid market 0 = 0 := by
  simp [leftMid]

@[simp] theorem rightMid_last (market : Fin n → Quote) : rightMid market (Fin.last n) = 0 := by
  simp [rightMid]

private theorem edge_mid_spread (market : Fin n → Quote) (h : Holdings n) (i : Fin n) :
    2 * edgeGain market h i =
      (held (h i.castSucc) - held (h i.succ)) * mid (market i) +
        spread (market i) * edgeChange h i := by
  unfold edgeGain edgeChange mid spread
  cases h i.castSucc <;> cases h i.succ <;> simp [Quote.reward, held] <;> ring

theorem gain_mid_spread (market : Fin n → Quote) (h : Holdings n) :
    2 * gain market h =
      (∑ v : Fin (n + 1), held (h v) * (rightMid market v - leftMid market v)) +
        ∑ i : Fin n, spread (market i) * edgeChange h i := by
  have hr : (∑ v : Fin (n + 1), held (h v) * rightMid market v) =
      ∑ i : Fin n, held (h i.castSucc) * mid (market i) := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hl : (∑ v : Fin (n + 1), held (h v) * leftMid market v) =
      ∑ i : Fin n, held (h i.succ) * mid (market i) := by
    rw [Fin.sum_univ_succ]
    simp
  change 2 * (∑ i : Fin n, edgeGain market h i) = _
  rw [Finset.mul_sum]
  simp_rw [edge_mid_spread, Finset.sum_add_distrib, sub_mul, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hr, hl]

/-- The prefix takes all vertex increments up to and including the day address.
A constant shift has no effect on an ordered-pair gain. -/
def signedPrefix (market : Fin n → Quote) (h : Holdings n) (i : Fin n) : ℤ :=
  ∑ v : Fin (n + 1), if v ≤ i.castSucc then
    (1 - 2 * held (h v)) * (rightMid market v - leftMid market v) else 0

theorem signedPrefix_sub (market : Fin n → Quote) (h : Holdings n)
    {a b : Fin n} (hab : a ≤ b) :
    signedPrefix market h b - signedPrefix market h a =
      ∑ v : Fin (n + 1), if a.castSucc < v ∧ v < b.succ then
        (1 - 2 * held (h v)) * (rightMid market v - leftMid market v) else 0 := by
  unfold signedPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hab' : a.castSucc ≤ b.castSucc := hab
  have hsucc : v < b.succ ↔ v ≤ b.castSucc := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  by_cases ha : v ≤ a.castSucc
  · have hb := ha.trans hab'
    simp [ha, hb, not_lt_of_ge ha]
  · by_cases hb : v ≤ b.castSucc <;> simp [ha, hb, hsucc, lt_of_not_ge ha]

theorem gain_dayFlip (market : Fin n → Quote) (h : Holdings n)
    {a b : Fin n} (hab : a < b) :
    2 * (gain market (dayFlip h a b) - gain market h) =
      signedPrefix market h b - signedPrefix market h a +
        spread (market a) * (1 - 2 * edgeChange h a) +
        spread (market b) * (1 - 2 * edgeChange h b) := by
  rw [mul_sub, gain_mid_spread, gain_mid_spread]
  have hmid :
      (∑ v : Fin (n + 1), held (dayFlip h a b v) * (rightMid market v - leftMid market v)) -
        (∑ v : Fin (n + 1), held (h v) * (rightMid market v - leftMid market v)) =
          signedPrefix market h b - signedPrefix market h a := by
    rw [← Finset.sum_sub_distrib, signedPrefix_sub market h hab.le]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : a.castSucc < v ∧ v < b.succ
    · simp only [flip, hv]
      cases h v <;> simp [held]
    · simp [flip, hv]
  have hs :
      (∑ i : Fin n, spread (market i) * edgeChange (dayFlip h a b) i) -
        (∑ i : Fin n, spread (market i) * edgeChange h i) =
      spread (market a) * (1 - 2 * edgeChange h a) +
        spread (market b) * (1 - 2 * edgeChange h b) := by
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using weighted_change_dayFlip h hab (fun i => spread (market i))
  linarith

/-- An augmenting flip is scored by a difference of two endpoint keys. -/
theorem gain_dayFlip_of_augment (market : Fin n → Quote) (h : Holdings n)
    {a b : Fin n} (hab : a < b) (hc : changes (dayFlip h a b) = changes h + 2) :
    2 * (gain market (dayFlip h a b) - gain market h) =
      (signedPrefix market h b + spread (market b)) -
        (signedPrefix market h a - spread (market a)) := by
  obtain ⟨ha, hb⟩ := (changes_dayFlip_add_two_iff h hab).mp hc
  rw [gain_dayFlip market h hab]
  simp only [edgeChange, ha, hb, ite_true]
  ring

end QuantumQueryProblems.StockTrading
