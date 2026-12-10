import QuantumQueryProblems.StockTrading.Interval

/-!
# From feasible budgets to optima and concavity
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

/-- A feasible exact budget has an optimizer in the finite space of holdings. -/
theorem exists_optimalAt {market : Fin n → Quote} {k : ℕ}
    (hf : ∃ h : Holdings n, Legal market h ∧ changes h = 2 * k) :
    ∃ h : Holdings n, OptimalAt market k h := by
  classical
  let s := Finset.univ.filter fun h : Holdings n => Legal market h ∧ changes h = 2 * k
  obtain ⟨h, hh, hc⟩ := hf
  have hs : s.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh, hc⟩⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image s (gain market) hs
  have hg' := (Finset.mem_filter.mp hg).2
  exact ⟨g, hg'.1, hg'.2, fun w hw hcnt =>
    hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hcnt⟩)⟩

/-- The best legal flip increasing the trade count is globally optimal, not
merely optimal among flips. -/
theorem optimalAt_of_best_flip {market : Fin n → Quote} {k : ℕ} {h : Holdings n}
    (hh : OptimalAt market k h)
    (hf : ∃ g : Holdings n, Legal market g ∧ changes g = 2 * (k + 1))
    {a b : Fin (n + 1)} (hle : Legal market (flip h a b))
    (hc : changes (flip h a b) = 2 * (k + 1))
    (hbest : ∀ u v : Fin (n + 1), u < v → Legal market (flip h u v) →
      changes (flip h u v) = 2 * (k + 1) →
      gain market (flip h u v) ≤ gain market (flip h a b)) :
    OptimalAt market (k + 1) (flip h a b) := by
  obtain ⟨g, hg⟩ := exists_optimalAt hf
  obtain ⟨u, v, huv, ho⟩ := exists_optimal_interval_flip hh hg
  exact ⟨hle, hc, fun w hw hwc => (ho.2.2 w hw hwc).trans
    (hbest u v huv ho.1 ho.2.1)⟩

/-- Two budgets two apart can be balanced into two midpoint schedules,
preserving their combined gain. No optimality hypothesis is needed. -/
theorem balance_two {market : Fin n → Quote} {k : ℕ} {h g : Holdings n}
    (hh : Legal market h) (hg : Legal market g)
    (hc₁ : changes h = 2 * k) (hc₂ : changes g = 2 * (k + 2)) :
    ∃ u v : Holdings n, Legal market u ∧ Legal market v ∧
      changes u = 2 * (k + 1) ∧ changes v = 2 * (k + 1) ∧
      gain market u + gain market v = gain market h + gain market g := by
  classical
  have htotal := changes_mix_delta hh hg Finset.univ
  rw [mix_univ, hc₁, hc₂] at htotal
  have hsum : ∑ a : Fin (n + 1), blockDelta h g a = 2 := by omega
  have hpos : ∃ a : Fin (n + 1), blockDelta h g a = 1 := by
    by_contra! ha
    have hnonpos : ∑ a : Fin (n + 1), blockDelta h g a ≤ 0 := by
      apply Finset.sum_nonpos
      intro a _
      rcases blockDelta_cases hh hg a with hneg | hz | hp
      · omega
      · omega
      · exact (ha a hp).elim
    omega
  obtain ⟨a, ha⟩ := hpos
  let s : Finset (Fin (n + 1)) := Finset.univ.erase a
  have hs : (∑ b ∈ s, blockDelta h g b) + blockDelta h g a = 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a), hsum]
  have hcu := changes_mix_delta hh hg {a}
  rw [Finset.sum_singleton, ha, hc₁] at hcu
  have hcv := changes_mix_delta hh hg s
  rw [hc₁] at hcv
  have hgu := gain_mix market h g {a}
  rw [Finset.sum_singleton] at hgu
  have hgv := gain_mix market h g s
  have hga := gain_mix market h g Finset.univ
  rw [mix_univ] at hga
  have hprofit : (∑ b ∈ s, blockGain market h g b) + blockGain market h g a =
      ∑ b : Fin (n + 1), blockGain market h g b :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  refine ⟨mix h g {a}, mix h g s, legal_mix hh hg {a}, legal_mix hh hg s, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Midpoint concavity for exact feasible trade budgets. -/
theorem optimalAt_midpoint_concave {market : Fin n → Quote} {k : ℕ} {h m g : Holdings n}
    (hh : OptimalAt market k h) (hm : OptimalAt market (k + 1) m)
    (hg : OptimalAt market (k + 2) g) :
    gain market h + gain market g ≤ 2 * gain market m := by
  obtain ⟨u, v, hu, hv, hcu, hcv, hgain⟩ := balance_two hh.1 hg.1 hh.2.1 hg.2.1
  have h₁ := hm.2.2 u hu hcu
  have h₂ := hm.2.2 v hv hcv
  omega

end QuantumQueryProblems.StockTrading
