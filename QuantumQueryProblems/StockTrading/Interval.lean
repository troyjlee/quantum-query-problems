import QuantumQueryProblems.StockTrading.Optimality

/-!
# Optimal interval flips
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

theorem block_agrees {h g : Holdings n} (hzero : h 0 = g 0) (v : Fin (n + 1)) :
    h (block h g v) = g (block h g v) := by
  unfold block
  apply Finset.sup_mem {j | h j = g j} hzero
  · intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rwa [sup_eq_right.mpr hxy]
    · rwa [sup_eq_left.mpr hyx]
  · intro j hj
    exact (Finset.mem_filter.mp hj).2.2

/-- First agreement strictly to the right, with the last vertex as a default. -/
def nextAgreement (h g : Holdings n) (a : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun j => a < j ∧ h j = g j).inf id

theorem nextAgreement_le {h g : Holdings n} {a v : Fin (n + 1)}
    (hav : a < v) (hv : h v = g v) : nextAgreement h g a ≤ v :=
  Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hv⟩)

theorem lt_nextAgreement {h g : Holdings n} {a : Fin (n + 1)}
    (ha : a < Fin.last n) : a < nextAgreement h g a := by
  unfold nextAgreement
  apply Finset.inf_mem {j | a < j} ha
  · intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rwa [inf_eq_left.mpr hxy]
    · rwa [inf_eq_right.mpr hyx]
  · intro j hj
    exact (Finset.mem_filter.mp hj).2.1

theorem block_eq_iff_inside {h g : Holdings n} {a v : Fin (n + 1)}
    (hzero : h 0 = g 0) (hlast : h (Fin.last n) = g (Fin.last n))
    (ha : h a = g a) (hv : h v ≠ g v) :
    block h g v = a ↔ a < v ∧ v < nextAgreement h g a := by
  constructor
  · intro he
    have hav₀ := block_le h g v
    rw [he] at hav₀
    have hav : a < v := lt_of_le_of_ne hav₀ (fun h => hv (h ▸ ha))
    have han : a < Fin.last n := hav.trans_le (Fin.le_last v)
    refine ⟨hav, lt_of_not_ge fun hn => ?_⟩
    have hnagree : h (nextAgreement h g a) = g (nextAgreement h g a) := by
      unfold nextAgreement
      apply Finset.inf_mem {j | h j = g j} hlast
      · intro x hx y hy
        rcases le_total x y with hxy | hyx
        · rwa [inf_eq_left.mpr hxy]
        · rwa [inf_eq_right.mpr hyx]
      · intro j hj
        exact (Finset.mem_filter.mp hj).2.2
    have hk := le_block_of_agree hn hnagree
    rw [he] at hk
    exact (not_lt_of_ge hk) (lt_nextAgreement han)
  · rintro ⟨hav, hvn⟩
    have hle := le_block_of_agree hav.le ha
    refine le_antisymm (le_of_not_gt fun hh => ?_) hle
    have hnext := nextAgreement_le hh (block_agrees hzero v)
    exact (not_lt_of_ge (hnext.trans (block_le h g v))) hvn

/-- Complement the holding strictly between the two boundary vertices. -/
def flip (h : Holdings n) (a b : Fin (n + 1)) : Holdings n :=
  fun v => if a < v ∧ v < b then !h v else h v

theorem mix_singleton_eq_flip {h g : Holdings n} {a : Fin (n + 1)}
    (hzero : h 0 = g 0) (hlast : h (Fin.last n) = g (Fin.last n)) (ha : h a = g a) :
    mix h g {a} = flip h a (nextAgreement h g a) := by
  funext v
  by_cases hv : h v = g v
  · have hnot : ¬(a < v ∧ v < nextAgreement h g a) :=
      fun he => (not_lt_of_ge (nextAgreement_le he.1 hv)) he.2
    simp [mix, flip, hv, hnot]
  · have hb := block_eq_iff_inside hzero hlast ha hv
    have hg : g v = !h v := by
      revert hv
      cases h v <;> cases g v <;> simp
    simp [mix, flip, hb, hg]

/-- For any two feasible exact optima at consecutive budgets, an optimum at
the higher budget is obtained by complementing one interval of the lower optimum. -/
theorem exists_optimal_interval_flip {market : Fin n → Quote} {k : ℕ} {h g : Holdings n}
    (hh : OptimalAt market k h) (hg : OptimalAt market (k + 1) g) :
    ∃ a b : Fin (n + 1), a < b ∧ OptimalAt market (k + 1) (flip h a b) := by
  obtain ⟨a, _, hopt⟩ := exists_optimal_block hh hg
  have hzero := hh.1.1.trans hg.1.1.symm
  have hlast := hh.1.2.1.trans hg.1.2.1.symm
  have hne : mix h g {a} ≠ h := by
    intro he
    have hc := hopt.2.1
    rw [he, hh.2.1] at hc
    omega
  have ha : h a = g a := by
    by_contra hn
    apply hne
    funext v
    have hnot : block h g v ≠ a := by
      intro he
      exact hn (he ▸ block_agrees hzero v)
    simp [mix, hnot]
  have hflip := mix_singleton_eq_flip hzero hlast ha
  rw [hflip] at hopt
  refine ⟨a, nextAgreement h g a, lt_of_not_ge fun he => ?_, hopt⟩
  apply hne
  rw [hflip]
  funext v
  have hnot : ¬(a < v ∧ v < nextAgreement h g a) :=
    fun hv => (not_lt_of_ge he) (hv.1.trans hv.2)
  simp [flip, hnot]

end QuantumQueryProblems.StockTrading
