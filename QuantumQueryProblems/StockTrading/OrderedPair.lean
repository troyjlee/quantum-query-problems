import QuantumQueryProblems.StockTrading.Affine

/-!
# Optimal augmentation as an ordered-pair maximum
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

def lowKey (market : Fin n → Quote) (h : Holdings n) (a : Fin n) : ℤ :=
  signedPrefix market h a - spread (market a)

def highKey (market : Fin n → Quote) (h : Holdings n) (b : Fin n) : ℤ :=
  signedPrefix market h b + spread (market b)

def pairScore (market : Fin n → Quote) (h : Holdings n) (a b : Fin n) : ℤ :=
  highKey market h b - lowKey market h a

theorem exists_optimal_dayFlip {market : Fin n → Quote} {k : ℕ} {h : Holdings n}
    (hh : OptimalAt market k h)
    (hf : ∃ g : Holdings n, Legal market g ∧ changes g = 2 * (k + 1)) :
    ∃ a b : Fin n, Eligible market h a b ∧ OptimalAt market (k + 1) (dayFlip h a b) := by
  obtain ⟨g, hg⟩ := exists_optimalAt hf
  obtain ⟨u, v, huv, ho⟩ := exists_optimal_interval_flip hh hg
  have hn : u.val + 1 < v.val := by
    by_contra hshort
    have he : flip h u v = h := by
      funext j
      have hj : ¬(u < j ∧ j < v) := by
        simp only [Fin.lt_def]
        omega
      simp [flip, hj]
    have hc := ho.2.1
    rw [he, hh.2.1] at hc
    omega
  let a : Fin n := ⟨u.val, by have hv := v.isLt; omega⟩
  let b : Fin n := ⟨v.val - 1, by have hv := v.isLt; omega⟩
  have ha : a.castSucc = u := Fin.ext rfl
  have hb : b.succ = v := Fin.ext (show v.val - 1 + 1 = v.val by omega)
  have hab : a < b := show u.val < v.val - 1 by omega
  have he : dayFlip h a b = flip h u v := by
    change flip h a.castSucc b.succ = flip h u v
    rw [ha, hb]
  rw [← he] at ho
  have hc : changes (dayFlip h a b) = changes h + 2 := by
    rw [ho.2.1, hh.2.1]
    omega
  exact ⟨a, b, (eligible_iff market hh.1 a b).mpr ⟨hab, ho.1, hc⟩, ho⟩

/-- Maximizing the signed-prefix ordered-pair score implements the verified
exact-budget augmentation. The hypothesis is only over eligible pairs. -/
theorem optimalAt_of_best_pair {market : Fin n → Quote} {k : ℕ} {h : Holdings n}
    (hh : OptimalAt market k h)
    (hf : ∃ g : Holdings n, Legal market g ∧ changes g = 2 * (k + 1))
    {a b : Fin n} (he : Eligible market h a b)
    (hbest : ∀ u v : Fin n, Eligible market h u v →
      pairScore market h u v ≤ pairScore market h a b) :
    OptimalAt market (k + 1) (dayFlip h a b) := by
  obtain ⟨u, v, huv, ho⟩ := exists_optimal_dayFlip hh hf
  obtain ⟨hab, hl, hc⟩ := (eligible_iff market hh.1 a b).mp he
  obtain ⟨huv', _, hcu⟩ := (eligible_iff market hh.1 u v).mp huv
  have hs := hbest u v huv
  have h₁ := gain_dayFlip_of_augment market h hab hc
  have h₂ := gain_dayFlip_of_augment market h huv' hcu
  change pairScore market h u v ≤ pairScore market h a b at hs
  unfold pairScore highKey lowKey at hs
  refine ⟨hl, by rw [hc, hh.2.1]; omega, ?_⟩
  intro w hw hwc
  have hwo := ho.2.2 w hw hwc
  omega

end QuantumQueryProblems.StockTrading
