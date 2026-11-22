import QuantumQueryProblems.MinimumSTCut.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Source-attached unit-leaf padding -/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut

variable {m n : ℕ}

/-- Append new vertices, each joined only to the public source by a unit-weight edge. -/
def padGraph (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m) : WGraph (Fin n) where
  w u v := if hu : u.val < m then
      if hv : v.val < m then G.w ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if u = Fin.castLE hm s then 1 else 0
    else if hv : v.val < m then if v = Fin.castLE hm s then 1 else 0 else 0
  symm u v := by
    split_ifs <;> simp_all [G.symm]
  loopless u := by
    split_ifs <;> simp_all [G.loopless]
  nonneg u v := by
    split_ifs <;> first | exact G.nonneg _ _ | norm_num

@[simp] theorem padGraph_w_old (hm : m ≤ n) (G : WGraph (Fin m)) (s u v : Fin m) :
    (padGraph hm G s).w (Fin.castLE hm u) (Fin.castLE hm v) = G.w u v := by
  simp [padGraph, u.isLt, v.isLt]

@[simp] theorem padGraph_w_old_new (hm : m ≤ n) (G : WGraph (Fin m)) (s u : Fin m)
    (v : Fin n) (hv : m ≤ v.val) :
    (padGraph hm G s).w (Fin.castLE hm u) v = if u = s then 1 else 0 := by
  simp [padGraph, u.isLt, show ¬ v.val < m by omega, Fin.castLE_inj]

@[simp] theorem padGraph_w_new_old (hm : m ≤ n) (G : WGraph (Fin m)) (s v : Fin m)
    (u : Fin n) (hu : m ≤ u.val) :
    (padGraph hm G s).w u (Fin.castLE hm v) = if v = s then 1 else 0 := by
  rw [(padGraph hm G s).symm]
  exact padGraph_w_old_new hm G s v u hu

@[simp] theorem padGraph_w_new_new (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m)
    (u v : Fin n) (hu : m ≤ u.val) (hv : m ≤ v.val) :
    (padGraph hm G s).w u v = 0 := by
  simp [padGraph, show ¬ u.val < m by omega, show ¬ v.val < m by omega]

/-- Restrict a padded shore to the original vertices. -/
def padRestrict (hm : m ≤ n) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun u => Fin.castLE hm u ∈ S

@[simp] theorem mem_padRestrict (hm : m ≤ n) (S : Finset (Fin n)) (u : Fin m) :
    u ∈ padRestrict hm S ↔ Fin.castLE hm u ∈ S := by simp [padRestrict]

/-- Lift a source shore by placing every new leaf with the source. -/
def padLift (_hm : m ≤ n) (S : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter fun u => if h : u.val < m then (⟨u.val, h⟩ : Fin m) ∈ S else True

@[simp] theorem mem_padLift_old (hm : m ≤ n) (S : Finset (Fin m)) (u : Fin m) :
    Fin.castLE hm u ∈ padLift hm S ↔ u ∈ S := by simp [padLift, u.isLt]

@[simp] theorem mem_padLift_new (hm : m ≤ n) (S : Finset (Fin m))
    (u : Fin n) (hu : m ≤ u.val) : u ∈ padLift hm S := by
  simp [padLift, show ¬ u.val < m by omega]

theorem padGraph_weight_bounds (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m)
    {τ : ℚ} (hτ : 1 ≤ τ)
    (hG : ∀ u v, 0 < G.w u v → 1 ≤ G.w u v ∧ G.w u v ≤ τ) :
    ∀ u v, 0 < (padGraph hm G s).w u v →
      1 ≤ (padGraph hm G s).w u v ∧ (padGraph hm G s).w u v ≤ τ := by
  intro u v
  simp only [padGraph]
  split_ifs <;> first | exact hG _ _ | simp_all

/-- Padding introduces only zero and unit weights in addition to original weights. -/
theorem padGraph_w_cases (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m) (u v : Fin n) :
    (padGraph hm G s).w u v = 0 ∨ (padGraph hm G s).w u v = 1 ∨
      ∃ a b, (padGraph hm G s).w u v = G.w a b := by
  simp only [padGraph]
  split_ifs <;> first | exact Or.inr (Or.inr ⟨_, _, rfl⟩) | simp

theorem isSTShore_padRestrict (hm : m ≤ n) {s t : Fin m} {S : Finset (Fin n)}
    (hS : IsSTShore (Fin.castLE hm s) (Fin.castLE hm t) S) :
    IsSTShore s t (padRestrict hm S) := by
  simpa [IsSTShore] using hS

theorem isSTShore_padLift (hm : m ≤ n) {s t : Fin m} {S : Finset (Fin m)}
    (hS : IsSTShore s t S) :
    IsSTShore (Fin.castLE hm s) (Fin.castLE hm t) (padLift hm S) := by
  simpa [IsSTShore] using hS

/-- Restriction can only remove crossing unit-leaf edges. -/
theorem cutWeight_padRestrict_le (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m)
    (S : Finset (Fin n)) : cutWeight G (padRestrict hm S) ≤ cutWeight (padGraph hm G s) S := by
  unfold cutWeight
  rw [← sum_product', ← sum_product']
  refine sum_le_sum_of_injOn
    (fun p : Fin m × Fin m => (Fin.castLE hm p.1, Fin.castLE hm p.2)) ?_ ?_ ?_ ?_
  · intro a _ b _ h
    apply Prod.ext
    · exact (Fin.castLE_inj (hmn := hm)).mp (congrArg (fun p : Fin n × Fin n => p.1) h)
    · exact (Fin.castLE_inj (hmn := hm)).mp (congrArg (fun p : Fin n × Fin n => p.2) h)
  · intro b hb
    rcases mem_image.mp hb with ⟨a, ha, rfl⟩
    simpa using ha
  · intro a _
    simp
  · intro a _ _
    exact (padGraph hm G s).nonneg _ _

/-- Lifting a source shore places all leaf edges inside that shore, preserving its cost. -/
theorem cutWeight_padLift (hm : m ≤ n) (G : WGraph (Fin m)) (s : Fin m)
    (S : Finset (Fin m)) (hs : s ∈ S) :
    cutWeight (padGraph hm G s) (padLift hm S) = cutWeight G S := by
  symm
  unfold cutWeight
  rw [← sum_product', ← sum_product']
  refine sum_bij_ne_zero
    (fun p _ _ => (Fin.castLE hm p.1, Fin.castLE hm p.2)) ?_ ?_ ?_ ?_
  · intro a ha _
    simpa using ha
  · intro a _ _ b _ _ h
    apply Prod.ext
    · exact (Fin.castLE_inj (hmn := hm)).mp (congrArg (fun p : Fin n × Fin n => p.1) h)
    · exact (Fin.castLE_inj (hmn := hm)).mp (congrArg (fun p : Fin n × Fin n => p.2) h)
  · rintro ⟨u, v⟩ huv hne
    have huS := (mem_product.mp huv).1
    have hvS := mem_compl.mp (mem_product.mp huv).2
    have hv : v.val < m := by
      by_contra hv
      exact hvS (mem_padLift_new hm S v (by omega))
    have hu : u.val < m := by
      by_contra hu
      have hvs : v ≠ Fin.castLE hm s := by
        intro h
        subst v
        exact hvS ((mem_padLift_old hm S s).mpr hs)
      apply hne
      simp [padGraph, hu, hv, hvs]
    let a : Fin m := ⟨u.val, hu⟩
    let b : Fin m := ⟨v.val, hv⟩
    have hau : Fin.castLE hm a = u := Fin.ext rfl
    have hbv : Fin.castLE hm b = v := Fin.ext rfl
    have hab : (a, b) ∈ S ×ˢ Sᶜ := by
      rw [mem_product, mem_compl]
      constructor
      · exact (mem_padLift_old hm S a).mp (hau.symm ▸ huS)
      · intro hb
        exact hvS (hbv ▸ (mem_padLift_old hm S b).mpr hb)
    have hn : G.w a b ≠ 0 := by
      rw [← padGraph_w_old hm G s a b, hau, hbv]
      exact hne
    exact ⟨(a, b), hab, hn, Prod.ext hau hbv⟩
  · intro a _ _
    simp

/-- Unit leaves attached to the source do not change the exact terminal-cut value. -/
theorem stMinCut_padGraph (hm : m ≤ n) (G : WGraph (Fin m)) {s t : Fin m}
    (hst : s ≠ t) :
    stMinCut (padGraph hm G s) (Fin.castLE hm s) (Fin.castLE hm t) = stMinCut G s t := by
  have hst' : Fin.castLE hm s ≠ Fin.castLE hm t := fun h => hst (Fin.castLE_inj.mp h)
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_isMinSTShore G hst
    calc
      stMinCut (padGraph hm G s) (Fin.castLE hm s) (Fin.castLE hm t)
          ≤ cutWeight (padGraph hm G s) (padLift hm S) := stMinCut_le (isSTShore_padLift hm hS.1)
      _ = cutWeight G S := cutWeight_padLift hm G s S hS.1.1
      _ = stMinCut G s t := (isMinSTShore_iff.mp hS).2
  · apply le_stMinCut hst'
    intro S hS
    exact (stMinCut_le (G := G) (isSTShore_padRestrict hm hS)).trans
      (cutWeight_padRestrict_le hm G s S)

/-- Every optimal padded shore restricts to an optimal original shore. -/
theorem isMinSTShore_padRestrict (hm : m ≤ n) {G : WGraph (Fin m)} {s t : Fin m}
    {S : Finset (Fin n)}
    (hS : IsMinSTShore (padGraph hm G s) (Fin.castLE hm s) (Fin.castLE hm t) S) :
    IsMinSTShore G s t (padRestrict hm S) := by
  refine ⟨isSTShore_padRestrict hm hS.1, ?_⟩
  intro T hT
  calc
    cutWeight G (padRestrict hm S) ≤ cutWeight (padGraph hm G s) S :=
      cutWeight_padRestrict_le hm G s S
    _ ≤ cutWeight (padGraph hm G s) (padLift hm T) := hS.2 _ (isSTShore_padLift hm hT)
    _ = cutWeight G T := cutWeight_padLift hm G s T hT.1

/-- Lifting an original optimum gives an optimum on the padded graph. -/
theorem isMinSTShore_padLift (hm : m ≤ n) {G : WGraph (Fin m)} {s t : Fin m}
    {S : Finset (Fin m)} (hS : IsMinSTShore G s t S) :
    IsMinSTShore (padGraph hm G s) (Fin.castLE hm s) (Fin.castLE hm t) (padLift hm S) := by
  refine ⟨isSTShore_padLift hm hS.1, ?_⟩
  intro T hT
  rw [cutWeight_padLift hm G s S hS.1.1]
  exact (hS.2 _ (isSTShore_padRestrict hm hT)).trans (cutWeight_padRestrict_le hm G s T)

private theorem sum_castLE_of_zero_new (hm : m ≤ n) (f : Fin n → ℚ)
    (hf : ∀ u, m ≤ u.val → f u = 0) :
    (∑ u, f u) = ∑ u : Fin m, f (Fin.castLE hm u) := by
  symm
  refine sum_bij_ne_zero (fun u _ _ => Fin.castLE hm u) (by simp) ?_ ?_ (by simp)
  · intro a _ _ b _ _ h
    exact Fin.castLE_inj.mp h
  · intro u _ hu
    have hlt : u.val < m := by
      by_contra h
      exact hu (hf u (by omega))
    let v : Fin m := ⟨u.val, hlt⟩
    have hv : Fin.castLE hm v = u := Fin.ext rfl
    exact ⟨v, mem_univ v, hv.symm ▸ hu, hv⟩

/-- Source-leaf padding preserves input-independence of all weighted degrees. -/
theorem weightedDegree_padGraph_congr (hm : m ≤ n) (s : Fin m)
    {G G' : WGraph (Fin m)}
    (hdeg : ∀ v, (∑ u, G.w v u) = ∑ u, G'.w v u) (v : Fin n) :
    (∑ u, (padGraph hm G s).w v u) = ∑ u, (padGraph hm G' s).w v u := by
  by_cases hv : v.val < m
  · let a : Fin m := ⟨v.val, hv⟩
    have ha : Fin.castLE hm a = v := Fin.ext rfl
    rw [← ha]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    rw [sum_castLE_of_zero_new hm _ (by
      intro u hu
      rw [padGraph_w_old_new hm G s a u hu, padGraph_w_old_new hm G' s a u hu]
      exact sub_self _)]
    simp only [padGraph_w_old, sum_sub_distrib, hdeg, sub_self]
  · apply sum_congr rfl
    intro u _
    simp [padGraph, hv]

end QuantumQueryProblems.MinimumSTCut.Lower
