import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.PositiveLeverage

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ground one coordinate per positive-weight component

Parallel records and zero weights are allowed. Connectedness refers only to
strictly positive records. On the remaining vertex coordinates the Laplacian
is positive definite, even when the Laplacian in ambient coordinates is singular.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open Finset Matrix
open scoped Matrix BigOperators ENNReal

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Endpoints in the same component of the support of positive records. -/
def RecordsConnected (w : I → ℝ) (s t : I → V) : V → V → Prop :=
  Relation.EqvGen (fun u v => ∃ i, 0 < w i ∧ s i = u ∧ t i = v)

/-- One chosen representative for each positive-weight component. -/
noncomputable def componentRoot (w : I → ℝ) (s t : I → V) (v : V) : V :=
  (Quotient.mk (Relation.EqvGen.setoid (fun u v => ∃ i, 0 < w i ∧ s i = u ∧ t i = v)) v).out

theorem componentRoot_eq {w : I → ℝ} {s t : I → V} {u v : V}
    (h : RecordsConnected w s t u v) : componentRoot w s t u = componentRoot w s t v :=
  congrArg Quotient.out (Quotient.sound h)

theorem recordsConnected_componentRoot (w : I → ℝ) (s t : I → V) (v : V) :
    RecordsConnected w s t v (componentRoot w s t v) := by
  let S := Relation.EqvGen.setoid (fun u v => ∃ i, 0 < w i ∧ s i = u ∧ t i = v)
  exact @Quotient.exact _ S v (Quotient.mk S v).out (Quotient.out_eq (Quotient.mk S v)).symm

theorem recordsConnected_endpoint {w : I → ℝ} (s t : I → V) (i : I) (hi : 0 < w i) :
    RecordsConnected w s t (s i) (t i) :=
  Relation.EqvGen.rel _ _ ⟨i, hi, rfl, rfl⟩

theorem recordsConnected_preserves {w : I → ℝ} {s t : I → V} (x : V → ℝ)
    (hx : ∀ i, 0 < w i → x (s i) = x (t i))
    {u v : V} (h : RecordsConnected w s t u v) : x u = x v := by
  induction h with
  | rel a b h =>
    obtain ⟨i, hi, rfl, rfl⟩ := h
    exact hx i hi
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The retained coordinates when setting the public roots to zero. -/
abbrev Grounded (root : V → V) := { v : V // v ≠ root v }

/-- Lift a grounded potential by setting its missing (root) coordinates to zero. -/
def liftGrounded (root : V → V) (x : Grounded root → ℝ) (v : V) : ℝ :=
  if h : v = root v then 0 else x ⟨v, h⟩

/-- Subtract the common root potential in each component. -/
def groundPotential (root : V → V) (x : V → ℝ) (v : Grounded root) : ℝ :=
  x v - x (root v)

@[simp] theorem liftGrounded_groundPotential (root : V → V) (x : V → ℝ) (v : V) :
    liftGrounded root (groundPotential root x) v = x v - x (root v) := by
  by_cases h : v = root v
  · rw [liftGrounded, dite_eq_left h, ← h, sub_self]
  · simp [liftGrounded, groundPotential, h]

@[simp] theorem liftGrounded_apply_grounded (root : V → V) (x : Grounded root → ℝ)
    (v : Grounded root) : liftGrounded root x v = x v := by
  simp [liftGrounded, v.property]

def incidence (u v : V) : V → ℝ := Pi.single u 1 - Pi.single v 1

@[simp] theorem incidence_dot (u v : V) (x : V → ℝ) :
    incidence u v ⬝ᵥ x = x u - x v := by
  simp [incidence, sub_dotProduct, single_dotProduct]

private def groundIndicator (root : V → V) (v : V) : Grounded root → ℝ :=
  if h : v = root v then 0 else Pi.single ⟨v, h⟩ 1

def groundedIncidence (root : V → V) (u v : V) : Grounded root → ℝ :=
  groundIndicator root u - groundIndicator root v

@[simp] theorem groundedIncidence_dot (root : V → V) (u v : V) (x : Grounded root → ℝ) :
    groundedIncidence root u v ⬝ᵥ x = liftGrounded root x u - liftGrounded root x v := by
  unfold groundedIncidence
  rw [sub_dotProduct]
  congr 1 <;> unfold groundIndicator liftGrounded <;> split <;> simp [single_dotProduct]

noncomputable def groundedGram (w : I → ℝ) (s t : I → V) :
    Matrix (Grounded (componentRoot w s t)) (Grounded (componentRoot w s t)) ℝ :=
  recordGram w (fun i => groundedIncidence (componentRoot w s t) (s i) (t i))

/-- Zero energy forces a grounded potential to be zero on every component. -/
theorem groundedGram_posDef (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V) :
    (groundedGram w s t).PosDef := by
  let r := componentRoot w s t
  have hr (v : V) : r (r v) = r v :=
    (componentRoot_eq (recordsConnected_componentRoot w s t v)).symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (recordGram_posSemidef w hw _).1 ?_
  intro x hx
  rw [star_trivial, groundedGram, recordGram_energy]
  let y := liftGrounded r x
  have hnonneg (i : I) :
      0 ≤ w i * (y (s i) - y (t i)) ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
  simp only [groundedIncidence_dot]
  change 0 < ∑ i, w i * (y (s i) - y (t i)) ^ 2
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnonneg i)
  intro h
  have hz := (Fintype.sum_eq_zero_iff_of_nonneg hnonneg).mp h.symm
  have he (i : I) (hi : 0 < w i) : y (s i) = y (t i) := by
    have h0 : w i * (y (s i) - y (t i)) ^ 2 = 0 := congrFun hz i
    have h1 := (mul_eq_zero.mp h0).resolve_left hi.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h1)
  apply hx
  funext v
  have hh := recordsConnected_preserves y he (recordsConnected_componentRoot w s t v)
  have hroot : y (r v) = 0 := by simp [y, liftGrounded, hr v]
  exact (liftGrounded_apply_grounded r x v).symm.trans (hh.trans hroot)

/-- Ground and lift without changing any energies of sampled positive records. -/
theorem groundedGram_lift_energy (w : I → ℝ) (s t : I → V)
    (x : Grounded (componentRoot w s t) → ℝ) :
    x ⬝ᵥ groundedGram w s t *ᵥ x =
      liftGrounded (componentRoot w s t) x ⬝ᵥ
        recordGram w (fun i => incidence (s i) (t i)) *ᵥ liftGrounded (componentRoot w s t) x := by
  simp [groundedGram, recordGram_energy]

theorem groundedGram_ground_energy (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V)
    (x : V → ℝ) :
    groundPotential (componentRoot w s t) x ⬝ᵥ
      groundedGram w s t *ᵥ groundPotential (componentRoot w s t) x =
      x ⬝ᵥ recordGram w (fun i => incidence (s i) (t i)) *ᵥ x := by
  simp only [groundedGram, recordGram_energy, groundedIncidence_dot, incidence_dot,
    liftGrounded_groundPotential]
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with hzero | hpos
  · simp [← hzero]
  · rw [componentRoot_eq (recordsConnected_endpoint s t i hpos)]
    ring

theorem recordsConnected_iff_componentRoot_eq {w : I → ℝ} {s t : I → V} {u v : V} :
    RecordsConnected w s t u v ↔ componentRoot w s t u = componentRoot w s t v := by
  refine ⟨componentRoot_eq, fun h => ?_⟩
  have hu := recordsConnected_componentRoot w s t u
  have hv := recordsConnected_componentRoot w s t v
  rw [h] at hu
  exact Relation.EqvGen.trans _ _ _ hu (Relation.EqvGen.symm _ _ hv)

/-- A same-component query record has the same ratio in ambient and grounded
coordinates. This holds for a record not present in the sample. -/
theorem energyRatioScore_eq_grounded (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V)
    (a : ℝ) {u v : V} (huv : RecordsConnected w s t u v) :
    energyRatioScore (recordGram w (fun i => incidence (s i) (t i))) a (incidence u v) =
    energyRatioScore (groundedGram w s t) a (groundedIncidence (componentRoot w s t) u v) := by
  let r := componentRoot w s t
  unfold energyRatioScore
  apply le_antisymm
  · refine iSup_le fun x => ?_
    have h := le_iSup (fun y =>
      ENNReal.ofReal (a * (groundedIncidence r u v ⬝ᵥ y) ^ 2) /
        ENNReal.ofReal (y ⬝ᵥ groundedGram w s t *ᵥ y)) (groundPotential r x)
    have hr : r u = r v := componentRoot_eq huv
    have he : x u - x (r u) - (x v - x (r v)) = x u - x v := by rw [hr]; ring
    rw [groundedGram_ground_energy w hw s t, groundedIncidence_dot, liftGrounded_groundPotential,
      liftGrounded_groundPotential, he] at h
    simpa only [incidence_dot] using h
  · refine iSup_le fun x => ?_
    have h := le_iSup (fun y =>
      ENNReal.ofReal (a * (incidence u v ⬝ᵥ y) ^ 2) /
        ENNReal.ofReal (y ⬝ᵥ recordGram w (fun i => incidence (s i) (t i)) *ᵥ y))
      (liftGrounded r x)
    rw [groundedGram_lift_energy w s t, groundedIncidence_dot]
    simpa only [incidence_dot] using h

/-- In particular the analytic score is computed by a grounded linear solve. -/
theorem energyRatioScore_eq_grounded_inv (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s t : I → V)
    {a : ℝ} (ha : 0 ≤ a) {u v : V} (huv : RecordsConnected w s t u v) :
    let G := groundedGram w s t
    let b := groundedIncidence (componentRoot w s t) u v
    energyRatioScore (recordGram w (fun i => incidence (s i) (t i))) a (incidence u v) =
      ENNReal.ofReal (a * (b ⬝ᵥ G⁻¹ *ᵥ b)) := by
  dsimp only
  rw [energyRatioScore_eq_grounded w hw s t a huv]
  exact energyRatioScore_eq_inv _ (groundedGram_posDef w hw s t) ha _

/-- Positive query records joining two sampled components saturate the clipped score. -/
theorem clippedEnergyScore_eq_one_of_disconnected (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : I → V) {a : ℝ} (ha : 0 < a) {u v : V}
    (huv : ¬ RecordsConnected w s t u v) :
    clippedEnergyScore (recordGram w (fun i => incidence (s i) (t i))) a (incidence u v) = 1 := by
  let r := componentRoot w s t
  let x (q : V) : ℝ := if r q = r u then 1 else 0
  have hne : r v ≠ r u := fun h => huv (recordsConnected_iff_componentRoot_eq.mpr h.symm)
  have hx : incidence u v ⬝ᵥ x = 1 := by simp [x, hne]
  have hzero : x ⬝ᵥ recordGram w (fun i => incidence (s i) (t i)) *ᵥ x = 0 := by
    rw [recordGram_energy]
    apply sum_eq_zero
    intro i _
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    · have hr : r (s i) = r (t i) := componentRoot_eq (recordsConnected_endpoint s t i h)
      simp [x, hr]
  have htop : energyRatioScore (recordGram w (fun i => incidence (s i) (t i))) a
      (incidence u v) = ⊤ := by
    apply top_unique
    have h := le_iSup (fun y =>
      ENNReal.ofReal (a * (incidence u v ⬝ᵥ y) ^ 2) /
        ENNReal.ofReal (y ⬝ᵥ recordGram w (fun i => incidence (s i) (t i)) *ᵥ y)) x
    unfold energyRatioScore
    have ha' : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
    simpa only [hx, one_pow, mul_one, hzero, ENNReal.ofReal_zero, ENNReal.div_zero ha'] using h
  simp [clippedEnergyScore, htop]

/-- Exact sample-score sum on the retained coordinates; in particular it is
at most the ambient dimension, including singular and zero matrices. -/
theorem sum_energyRatioScore_incidence {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s t : I → V) :
    (∑ i, energyRatioScore (recordGram w (fun j => incidence (s j) (t j))) (w i)
      (incidence (s i) (t i))) = Fintype.card (Grounded (componentRoot w s t)) := by
  rw [← sum_energyRatioScore_recordGram w hw
    (fun i => groundedIncidence (componentRoot w s t) (s i) (t i)) (groundedGram_posDef w hw s t)]
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  · exact energyRatioScore_eq_grounded w hw s t _ (recordsConnected_endpoint s t i h)

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
