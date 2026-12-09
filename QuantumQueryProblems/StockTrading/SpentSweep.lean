import QuantumQueryProblems.StockTrading.OrderedPair

/-!
# Recovering current coordinates from an immutable raw cache

Only days where the holding changes affect the offset. A query-free sweep
may keep raw interval summaries immutable and rebuild current keys using
the spent days in order.
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

def holdingSign (b : Bool) : ℤ := 1 - 2 * held b

theorem holdingSign_neg (b : Bool) : holdingSign (!b) = -holdingSign b := by
  cases b <;> decide

/-- Offset increment from this day's change in the holding sign. -/
def spentIncrement (market : Fin n → Quote) (h : Holdings n) (d : Fin n) : ℤ :=
  (holdingSign (h d.castSucc) - holdingSign (h d.succ)) * mid (market d)

theorem spentIncrement_eq (market : Fin n → Quote) (h : Holdings n) (d : Fin n) :
    spentIncrement market h d =
      if h d.castSucc = h d.succ then 0
      else 2 * holdingSign (h d.castSucc) * mid (market d) := by
  unfold spentIncrement
  cases h d.castSucc <;> cases h d.succ <;> simp [holdingSign, held] <;> ring

def spentOffset (market : Fin n → Quote) (h : Holdings n) (i : Fin n) : ℤ :=
  ∑ d : Fin n, if d < i then spentIncrement market h d else 0

/-- The current signed prefix equals the raw midpoint at this day with
the sign before the day and the offset contributed by previous transitions. -/
theorem signedPrefix_spentOffset (market : Fin n → Quote) (h : Holdings n) (i : Fin n) :
    signedPrefix market h i =
      holdingSign (h i.castSucc) * mid (market i) + spentOffset market h i := by
  let f := fun v : Fin (n + 1) =>
    if v ≤ i.castSucc then holdingSign (h v) else 0
  have he (v : Fin (n + 1)) :
      (if v ≤ i.castSucc then (1 - 2 * held (h v)) *
        (rightMid market v - leftMid market v) else 0) =
        f v * rightMid market v - f v * leftMid market v := by
    by_cases hv : v ≤ i.castSucc <;> simp [f, hv, holdingSign, mul_sub]
  unfold signedPrefix
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : f (Fin.last n) * rightMid market (Fin.last n) = 0 := by simp
  have hzero : f 0 * leftMid market 0 = 0 := by simp
  rw [hlast, hzero, add_zero, zero_add, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin n,
          ((if j = i then holdingSign (h i.castSucc) * mid (market i) else 0) +
           (if j < i then spentIncrement market h j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with hj | rfl | hj
      · have hjs : j.succ ≤ i.castSucc := show j.val + 1 ≤ i.val from hj
        have hjc : j.castSucc ≤ i.castSucc := hj.le
        simp [f, hjs, hjc, hj.ne, hj, spentIncrement, sub_mul]
      · have hns : ¬j.succ ≤ j.castSucc := by
          change ¬j.val + 1 ≤ j.val
          omega
        simp [f, hns]
      · have hnc : ¬j.castSucc ≤ i.castSucc := not_le_of_gt hj
        have hns : ¬j.succ ≤ i.castSucc := by
          change ¬j.val + 1 ≤ i.val
          have hj' : i.val < j.val := hj
          omega
        simp [f, hnc, hns, hj.ne', not_lt_of_ge hj.le]
    _ = _ := by simp [Finset.sum_add_distrib, spentOffset]

/-- Consecutive day addresses advance the offset by exactly one day increment. -/
theorem spentOffset_step (market : Fin n → Quote) (h : Holdings n) {i j : Fin n}
    (hj : j.val = i.val + 1) :
    spentOffset market h j = spentOffset market h i + spentIncrement market h i := by
  have he (d : Fin n) :
      (if d < j then spentIncrement market h d else 0) =
        (if d < i then spentIncrement market h d else 0) +
          (if d = i then spentIncrement market h i else 0) := by
    rcases lt_trichotomy d i with hdi | rfl | hid
    · have hdj : d < j := show d.val < j.val by have hh : d.val < i.val := hdi; omega
      simp [hdi, hdj, hdi.ne]
    · have hdj : d < j := show d.val < j.val by omega
      simp [hdj]
    · have hdj : ¬d < j := by
        change ¬d.val < j.val
        have hh : i.val < d.val := hid
        omega
      simp [hdj, not_lt_of_ge hid.le, hid.ne']
  simp [spentOffset, he, Finset.sum_add_distrib]

/-- On any interval with no transitions, the raw-midpoint offset is constant. -/
theorem spentOffset_eq_of_no_transitions (market : Fin n → Quote) (h : Holdings n)
    {a b : Fin n} (hab : a ≤ b)
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ) :
    spentOffset market h a = spentOffset market h b := by
  unfold spentOffset
  apply Finset.sum_congr rfl
  intro d _
  by_cases ha : d < a
  · simp [ha, ha.trans_le hab]
  · by_cases hb : d < b
    · have hh := hclear d (le_of_not_gt ha) hb
      simp [ha, hb, spentIncrement_eq, hh]
    · simp [ha, hb]

/-- A legal transition is reversible exactly when both direction flags
are enabled. This lets a spent leaf keep its barrier without updating it. -/
theorem reversible_on_transition {market : Fin n → Quote} {h : Holdings n}
    (hh : Legal market h) (d : Fin n) (hd : h d.castSucc ≠ h d.succ) :
    reversible market h d ↔ (market d).canBuy = true ∧ (market d).canSell = true := by
  have he := hh.2.2 d
  unfold reversible
  generalize h d.castSucc = x at hd he ⊢
  generalize h d.succ = y at hd he ⊢
  cases x <;> cases y <;> simp_all [Quote.allows]

/-- Offsets depend only on quotes at previously selected transition dates. -/
theorem spentOffset_congr {market market' : Fin n → Quote} (h : Holdings n) (i : Fin n)
    (hm : ∀ d : Fin n, d < i → h d.castSucc ≠ h d.succ → market d = market' d) :
    spentOffset market h i = spentOffset market' h i := by
  unfold spentOffset
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d < i
  · by_cases he : h d.castSucc = h d.succ
    · simp [spentIncrement_eq, hd, he]
    · simp [spentIncrement, hd, hm d hd he]
  · simp [hd]

private theorem held_constant_on_clear (h : Holdings n) {a b : Fin n}
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ) :
    ∀ i : Fin n, a ≤ i → i ≤ b → h i.castSucc = h a.castSucc := by
  have aux (j : ℕ) (hj : a.val ≤ j) :
      ∀ (hjn : j < n), j ≤ b.val → h (Fin.castSucc ⟨j, hjn⟩) = h a.castSucc := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro _ _
      rfl
    | succ j haj ih =>
      intro hjn hjb
      let d : Fin n := ⟨j, by omega⟩
      have hd : d.succ = Fin.castSucc ⟨j + 1, hjn⟩ := Fin.ext rfl
      rw [← hd, ← hclear d haj (show j < b.val by omega)]
      exact ih d.isLt (by omega)
  intro i hai hib
  exact aux i.val hai i.isLt hib

/-- One affine map applies across a transition-free tile. No tag or
transformed quote has to be stored in that tile's cache. -/
theorem signedPrefix_on_clear (market : Fin n → Quote) (h : Holdings n)
    {a b i : Fin n} (hai : a ≤ i) (hib : i ≤ b)
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ) :
    signedPrefix market h i =
      holdingSign (h a.castSucc) * mid (market i) + spentOffset market h a := by
  have ho := spentOffset_eq_of_no_transitions market h hai
    (fun d hd hdi => hclear d hd (hdi.trans_le hib))
  rw [signedPrefix_spentOffset, held_constant_on_clear h hclear i hai hib, ← ho]

/-- At a nontransition, whether a day can start or end a flip is determined
by the holding before that day and the original direction flags. -/
theorem clear_roles {market : Fin n → Quote} {h : Holdings n} (i : Fin n)
    (hi : h i.castSucc = h i.succ) :
    (leftAllowed market h i ↔
      (if h i.castSucc then (market i).canSell else (market i).canBuy) = true) ∧
    (rightAllowed market h i ↔
      (if h i.castSucc then (market i).canBuy else (market i).canSell) = true) := by
  unfold leftAllowed rightAllowed
  rw [← hi]
  cases h i.castSucc <;> simp [Quote.allows]

/-- The static raw roles and prices suffice to obtain the current endpoint
keys, with a role swap exactly in the holding case. -/
theorem clear_tile_keys (market : Fin n → Quote) (h : Holdings n)
    {a b i : Fin n} (hai : a ≤ i) (hib : i ≤ b)
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ) :
    let C := spentOffset market h a
    (lowKey market h i =
      if h a.castSucc then C - 2 * (market i).sell else C + 2 * (market i).buy) ∧
    (highKey market h i =
      if h a.castSucc then C - 2 * (market i).buy else C + 2 * (market i).sell) := by
  dsimp only
  unfold lowKey highKey
  rw [signedPrefix_on_clear market h hai hib hclear]
  cases h a.castSucc <;> simp [holdingSign, held, mid, spread] <;> constructor <;> ring

/-- Days where the Boolean holding changes, i.e. spent flip endpoints. -/
def spentDays (h : Holdings n) : Finset (Fin n) :=
  Finset.univ.filter fun i => h i.castSucc ≠ h i.succ

theorem mem_spentDays (h : Holdings n) (i : Fin n) :
    i ∈ spentDays h ↔ edgeChange h i = 1 := by
  by_cases hi : h i.castSucc = h i.succ <;> simp [spentDays, edgeChange, hi]

/-- A successful augmentation inserts both spent endpoints and removes none. -/
theorem spentDays_dayFlip {market : Fin n → Quote} {h : Holdings n} {a b : Fin n}
    (he : Eligible market h a b) :
    spentDays (dayFlip h a b) = insert a (insert b (spentDays h)) := by
  ext i
  have hc := edgeChange_dayFlip h he.1 i
  rw [mem_spentDays]
  by_cases hi : i = a
  · subst i
    simp only [edgeChange, he.2.1, ite_true, mul_zero, sub_zero] at hc
    simpa [edgeChange] using hc
  · by_cases hj : i = b
    · subst i
      simp only [edgeChange, he.2.2.1, hi, ite_true, ite_false, mul_zero, sub_zero] at hc
      simpa [edgeChange] using hc
    · simp only [hi, hj, ite_false, sub_eq_zero] at hc
      simp [hi, hj, hc, mem_spentDays]

end QuantumQueryProblems.StockTrading
