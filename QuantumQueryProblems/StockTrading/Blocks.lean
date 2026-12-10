import QuantumQueryProblems.StockTrading.Augmentation

/-!
# Independent agreement blocks
-/

namespace QuantumQueryProblems.StockTrading

open scoped BigOperators

variable {n : ℕ}

/-- Label a vertex by the last agreement vertex at or before it. -/
def block (h g : Holdings n) (v : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun j => j ≤ v ∧ h j = g j).sup id

theorem block_le (h g : Holdings n) (v : Fin (n + 1)) : block h g v ≤ v := by
  apply Finset.sup_le
  intro j hj
  exact (Finset.mem_filter.mp hj).2.1

theorem le_block_of_agree {h g : Holdings n} {u v : Fin (n + 1)}
    (hle : u ≤ v) (heq : h u = g u) : u ≤ block h g v :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, heq⟩)

theorem block_eq_of_agree {h g : Holdings n} {v : Fin (n + 1)}
    (hv : h v = g v) : block h g v = v :=
  le_antisymm (block_le h g v) (le_block_of_agree le_rfl hv)

theorem block_succ_of_disagree {h g : Holdings n} (i : Fin n)
    (hi : h i.succ ≠ g i.succ) : block h g i.succ = block h g i.castSucc := by
  unfold block
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, heq⟩
    have hj : j ≠ i.succ := fun he => hi (he ▸ heq)
    have hh : j.val ≠ i.val + 1 := fun he => hj (Fin.ext he)
    have hl : j.val ≤ i.val + 1 := hle
    exact ⟨show j.val ≤ i.val by omega, heq⟩
  · rintro ⟨hle, heq⟩
    exact ⟨show j.val ≤ i.val + 1 by exact Nat.le.step hle, heq⟩

/-- Select any set of blocks of the second holding, leaving the rest unchanged. -/
def mix (h g : Holdings n) (s : Finset (Fin (n + 1))) : Holdings n :=
  fun j => if block h g j ∈ s then g j else h j

/-- A day's entire edge comes from the schedule selected by its left block. -/
theorem mix_edge (h g : Holdings n) (s : Finset (Fin (n + 1))) (i : Fin n) :
    (mix h g s i.castSucc, mix h g s i.succ) =
      if block h g i.castSucc ∈ s then (g i.castSucc, g i.succ)
      else (h i.castSucc, h i.succ) := by
  by_cases hi : h i.succ = g i.succ
  · by_cases hs : block h g i.castSucc ∈ s <;> simp [mix, hi, hs]
  · by_cases hs : block h g i.castSucc ∈ s <;>
      simp [mix, block_succ_of_disagree i hi, hs]

theorem legal_mix {market : Fin n → Quote} {h g : Holdings n}
    (hh : Legal market h) (hg : Legal market g) (s : Finset (Fin (n + 1))) :
    Legal market (mix h g s) := by
  refine ⟨by simp [mix, hh.1, hg.1], by simp [mix, hh.2.1, hg.2.1], ?_⟩
  intro i
  have hw := mix_edge h g s i
  split at hw
  · exact (congrArg (fun z : Bool × Bool => (market i).allows z.1 z.2) hw).trans (hg.2.2 i)
  · exact (congrArg (fun z : Bool × Bool => (market i).allows z.1 z.2) hw).trans (hh.2.2 i)

/-- Integer indicator of a holding transition. -/
def edgeChange (h : Holdings n) (i : Fin n) : ℤ :=
  if h i.castSucc = h i.succ then 0 else 1

def edgeGain (market : Fin n → Quote) (h : Holdings n) (i : Fin n) : ℤ :=
  (market i).reward (h i.castSucc) (h i.succ)

def blockChanges (h g : Holdings n) (a : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, if block h g i.castSucc = a then edgeChange g i - edgeChange h i else 0

def blockGain (market : Fin n → Quote) (h g : Holdings n) (a : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, if block h g i.castSucc = a then
    edgeGain market g i - edgeGain market h i else 0

private theorem sum_select {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : Finset α) (label : ι → α) (f : ι → ℤ) :
    (∑ a ∈ s, ∑ i : ι, if label i = a then f i else 0) =
      ∑ i : ι, if label i ∈ s then f i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem gain_mix (market : Fin n → Quote) (h g : Holdings n) (s : Finset (Fin (n + 1))) :
    gain market (mix h g s) - gain market h = ∑ a ∈ s, blockGain market h g a := by
  unfold blockGain
  rw [sum_select]
  unfold gain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (fun z : Bool × Bool => (market i).reward z.1 z.2) (mix_edge h g s i)
  by_cases hi : block h g i.castSucc ∈ s <;> simp only [hi, ite_true, ite_false, edgeGain] at he ⊢
  · rw [he]
  · rw [he, sub_self]

theorem int_changes (h : Holdings n) : (changes h : ℤ) = ∑ i : Fin n, edgeChange h i := by
  unfold changes
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp [edgeChange, apply_ite]

theorem changes_mix (h g : Holdings n) (s : Finset (Fin (n + 1))) :
    (changes (mix h g s) : ℤ) - changes h = ∑ a ∈ s, blockChanges h g a := by
  unfold blockChanges
  rw [sum_select, int_changes, int_changes, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (fun z : Bool × Bool => if z.1 = z.2 then (0 : ℤ) else 1)
    (mix_edge h g s i)
  by_cases hi : block h g i.castSucc ∈ s <;> simp only [hi, ite_true, ite_false, edgeChange] at he ⊢
  · rw [he]
  · rw [he, sub_self]

@[simp] theorem mix_univ (h g : Holdings n) : mix h g Finset.univ = g := by
  funext i
  simp [mix]

end QuantumQueryProblems.StockTrading
