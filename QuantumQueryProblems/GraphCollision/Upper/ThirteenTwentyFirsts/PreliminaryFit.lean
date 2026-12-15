import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.FrozenPairs

set_option linter.style.header false

/-!
# The exceptional-row measurement and preliminary least squares

The measurement recording the exceptional rows must also certify the
energy on the frozen sets. The first fit returns a feasible support, so
large predicted columns can be deferred in the cubic branch.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths QuantumQueryComplexity Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {h F r K δ D τ ε : ℝ}

def EnergyCut (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (r h F K : ℝ) (x : V → Bool) (Y : Finset V) :=
  Y ⊆ A ∧ (Y.card : ℝ) * F ≤ r * K ∧
    ∀ i ∈ A, i ∉ Y → smallEnergy G A x h i ≤ 4 * F

theorem cut_rows (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hh : 0 < h) (hF : 0 < F) (hK : 0 ≤ K) (hv : h ^ 2 * F ≤ (F / 104) ^ 2) (hε : 0 < ε)
    (hen : ∀ i ∈ A, ∑ j ∈ A, rowCodegree G i j ^ 2 ≤ K) :
    Procedure (sharpEstimateBudget (Fintype.card V) A.card r (h ^ 2 * F) (F / 104) ε)
      ε (fun x => ((A ∩ marked x).card : ℝ) ≤ r) (EnergyCut G A r h F K) := by
  classical
  obtain ⟨O,fo,de,z,P,hP,hs⟩ := exists_weightedEstimates (clipped G h) A r
    (by positivity) (by positivity) hv hε
  let S := fun o => A.filter fun u => 2 * F < z o u
  refine Procedure.of_success hP S fun x hx => ?_
  let scale := fun i => 1 + smallEnergy G A x h i / F
  refine le_trans (hs x scale hx fun u _ => scaled_split G A x u h hF (by positivity)) ?_
  refine sum_le_sum fun o _ => ?_
  split_ifs with hgood hbad
  · exact le_rfl
  · exfalso
    apply hbad
    have hz (u : V) (hu : u ∈ A) :
        |z o u - smallEnergy G A x h u| ≤ (F + smallEnergy G A x h u) / 4 := by
      refine (hgood u hu).trans (le_of_eq ?_)
      unfold scale smallEnergy
      field_simp
      ring
    refine ⟨filter_subset _ _,?_,?_⟩
    · calc
        _ = ∑ _u ∈ S o, F := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ S o, smallEnergy G A x h u := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨ha,hz'⟩ := mem_filter.mp hu
          linarith [(abs_le.mp (hz u ha)).2]
        _ ≤ ∑ u ∈ A, smallEnergy G A x h u := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun u _ _ => smallEnergy_nonneg G A x h u)
        _ ≤ _ := (smallEnergy_total G A x h hen).trans (mul_le_mul_of_nonneg_right hx hK)
    · intro u hu hn
      have hle : z o u ≤ 2 * F := le_of_not_gt fun he => hn (mem_filter.mpr ⟨hu,he⟩)
      linarith [(abs_le.mp (hz u hu)).1]
  · exact hP.nonneg x o
  · exact le_rfl

def Preview (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (r τ D E : ℝ) (x : V → Bool) (S : Finset V) :=
  ((S ∩ A).card : ℝ) ≤ A.card * r ∧
  ∑ u ∈ B, (prediction G (A ∩ marked x) u - prediction G S u) ^ 2 ≤ E ∧
  PredictionGood G A B S x τ D E

theorem restrict_count (bip : Sides G A B) (T : Finset V) {u : V} (hu : u ∈ B) :
    prediction G (A ∩ T) u = prediction G T u := by
  have hs : G.neighborFinset u ⊆ A :=
    fun _ hv => bip.col hu ((G.mem_neighborFinset _ _).mp hv)
  unfold prediction nbrCount
  rw [← inter_assoc,inter_eq_left.mpr hs]

theorem preview (bip : Sides G A B) (hr : 0 ≤ r) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hδ : 0 < δ) (hF : 0 < F) (hv : 4 * F ≤ δ ^ 2) (hε : 0 < ε) :
    Procedure (sharpEstimateBudget (Fintype.card V) A.card (A.card * r) (4 * F) δ ε) ε
      (fun x => ¬HasCollision G x ∧ ((A ∩ marked x).card : ℝ) ≤ A.card * r ∧
        ∀ u ∈ A, RowSplit G A x δ (4 * F) u)
      (Preview G A B r τ D (errorCap A.card r δ)) := by
  classical
  obtain ⟨O,_,_,z,P,hP,hgood⟩ :=
    exists_estimateSums_sharp G A (A.card * r) hδ (by positivity) hv hε
  refine Procedure.of_success_if hP (fun i => psiMin G B A 0 (A.card * r) (z i))
    (fun x i => ∀ v ∈ A, |z i v - coefSum G v (A ∩ marked x)| ≤ 26 * δ)
    (fun x hx => (hgood x hx.2.1 hx.2.2).trans (sum_le_sum fun _ _ => by
      split_ifs <;> exact le_rfl)) ?_
  intro x hx i hi
  have spec := psiMin_spec G B A (le_refl 0) (by positivity : 0 ≤ A.card * r) (z i)
  refine ⟨spec.1.2.2,?_,bip.predictionGood x (z i) hr hτ hD hd hx.1 hx.2.1 hi⟩
  have hfit := oneSide_sqErr_le G B A bip.disj.symm (fun u v h => (bip.bip u v h).symm)
    x (z i) hx.2.1 (fun v hv => by rw [bip.sumErr_eq x (z i) hv]; exact hi v hv) spec
  refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) hfit
  rw [restrict_count bip _ hu,sub_sq_comm]
  rfl

theorem preliminary_fit (bip : Sides G A B)
    (hr : 0 ≤ r) (hτ : 0 < τ) (hD : 0 ≤ D) (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hh : 0 < h) (hF : 0 < F) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hv : h ^ 2 * F ≤ (F / 104) ^ 2) (hv' : 4 * F ≤ δ ^ 2)
    (hen : ∀ i ∈ A, ∑ j ∈ A, rowCodegree G i j ^ 2 ≤ K)
    (htail : ∀ i ∈ A, ∑ j ∈ A with h ≤ rowCodegree G i j, rowCodegree G i j ≤ δ)
    (hε : 0 < ε) :
    Procedure (sharpEstimateBudget (Fintype.card V) A.card (A.card * r) (h ^ 2 * F)
        (F / 104) ε + sharpEstimateBudget (Fintype.card V) A.card (A.card * r) (4 * F) δ ε)
      (ε + ε) (fun x => Thin G A B x ∧ ((A ∩ marked x).card : ℝ) ≤ A.card * r)
      (fun x (o : Finset V × Finset V) => ¬HasCollision G x →
        EnergyCut G A (A.card * r) h F K x o.1 ∧
        Preview (isolate G o.1) A B r τ D (errorCap A.card r δ) x o.2) := by
  classical
  have first := cut_rows (r := A.card * r) G A hh hF hK hv hε hen
  refine Procedure.bind (first.guard hε.le _ (fun x => ¬HasCollision G x)
    (fun _ hx _ => hx.2)) hε.le fun Y => ?_
  have sub : isolate G Y ≤ G := fun _ _ e => e.1
  have second := preview (bip.mono sub) hr hτ hD (fun i hi => (Nat.cast_le.mpr
    (SimpleGraph.degree_le_of_le sub)).trans (hd i hi)) hδ hF hv' hε
  refine Procedure.map (second.guard hε.le _ (fun x => ¬HasCollision G x)
    (fun x hx hn => ⟨noCollision_mono sub hn,hx.1.2,
      rowSplit_of_smallEnergy G A x Y (by positivity) htail (hx.2 hn).2.2⟩))
    (fun S => (Y,S)) ?_
  exact fun _ hx _ hy hn => ⟨hx.2 hn,hy hn⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
