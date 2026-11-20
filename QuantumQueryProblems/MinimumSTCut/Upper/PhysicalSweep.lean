import QuantumQueryProblems.MinimumSTCut.Upper.SweepAcquisition
import QuantumQueryProblems.MinimumSTCut.Upper.SweepBudget
import QuantumQueryProblems.MinimumSTCut.Upper.SweepDriver
import QuantumQueryProblems.MinimumSTCut.Upper.SweepSketch

set_option linter.style.header false
set_option linter.style.openClassical false

/-! The band sweep with its actual sparse spectral and acquisition programs. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open MinimumCut QuantumQueryComplexity

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def sweepGrid (n : ℕ) : ℕ := max 1 (n ^ 2)

instance sweepGrid_neZero (n : ℕ) : NeZero (sweepGrid n) :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩

noncomputable def physicalSweepOps (code : ℚ → C) (dec : C → ℚ) (s : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (K : ℕ) (hnK : n ≤ K) :
    SweepOps n C (SweepSketchRecord n C (sweepGrid n)) (SweepSketchState n C (sweepGrid n))
      (CodedBank (Fin n) C) where
  sketch B P := sweepSketchProg dec s d hd B P K (sweepEta n)
  sketchData := decodeSweepSketch dec s d K
  acquisition j B P Q := sweepAcqProg code dec d hd B P Q j K (sweepTries n) (sweepTries_pos n)
  delta A := A.decode dec
  sketchCap := bandCountBase n * sweepSketchBudget n K
  acquisitionCap := sweepAcqCost d K (sweepTries n)
  grant := sweepAcqCap d K
  sketchBudget B P := sweepSketchProg_budget dec s d hd B P K hnK (sweepEta_pos n)
  acquisitionBudget j B P Q :=
    sweepAcqProg_budget_le code dec d hd B P Q j K (sweepTries n) (sweepTries_pos n)

theorem physicalSweepOps_stepCost (code : ℚ → C) (dec : C → ℚ) (s : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (K : ℕ) (hnK : n ≤ K) :
    (physicalSweepOps code dec s d hd K hnK).stepCost ≤
      bandCountBase n * sweepBucketBudget n K := by
  unfold SweepOps.stepCost physicalSweepOps sweepBucketBudget
  dsimp only
  rw [Nat.mul_add, Nat.add_assoc]
  apply Nat.add_le_add_left
  exact sweepAcqCost_with_peel_le d K (sweepTries n) s.isLt.pos
    (s.isLt.pos.trans_le hnK) (sweepTries_pos n)

open scoped Classical in
theorem physicalSweepOps_correct (code : ℚ → C) (dec : C → ℚ) (s : Fin n) (K : ℕ) (hnK : n ≤ K)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n) :
    (physicalSweepOps code dec s G.deg hd K hnK).Correct G nb code K
      ((bandCountBase n : ℝ) * sweepEta n)
      ((bandCountBase n : ℝ) * (1 / 2 : ℝ) ^ sweepTries n) := by
  classical
  constructor
  · intro B P
    have hb := sweepSketchProg_failure_le (L := sweepGrid n) G nb hnb code dec hdec s hd B P K
      (sweepEta_pos n) (le_max_right _ _)
    refine le_trans ?_ (show failureMass (arrayRead code G nb)
        ((physicalSweepOps code dec s G.deg hd K hnK).sketch B P)
        (SweepSketchGood G nb hnb dec s B P K) ≤ _ from by (convert hb using 2; rfl))
    unfold failureMass
    apply Finset.sum_le_sum
    intro R _
    by_cases h : SweepSketchGood G nb hnb dec s B P K R
    · have hg := decodeSweepSketch_good G nb hnb dec s B P K R h
      simp [h, physicalSweepOps, hg]
    · rw [ite_eq_right h]
      split
      · exact Prog.law_nonneg _ _ _
      · exact le_rfl
  · intro j B P Q hcap
    exact sweepAcqProg_failure_le code dec hnb hdec hd B P Q j K (sweepTries n)
      (sweepTries_pos n) hcap
  · intro j B P Q z U D M hExact hCredit hpos
    have hh := sweepAcqProg_support code dec hnb hdec hd B P Q j K (sweepTries n)
      (sweepTries_pos n) z hExact U hCredit (by (convert hpos using 2; rfl))
    exact ⟨hh.1, hh.2.2⟩

noncomputable def physicalSweepBody (code : ℚ → C) (dec : C → ℚ) (s t : Fin n) (hst : s ≠ t)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (K : ℕ) (hnK : n ≤ K) :
    SweepProg n C (JointSTAnswer n C) :=
  sweepRounds (physicalSweepOps code dec s d hd K hnK) code dec s t hst K d
    (2 * bandCountBase n) 0 0 Finset.univ emptySweepBank (initialSweepPartition n)

theorem physicalSweepBody_budget (code : ℚ → C) (dec : C → ℚ) (s t : Fin n) (hst : s ≠ t)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (K : ℕ) (hnK : n ≤ K) :
    (physicalSweepBody code dec s t hst d hd K hnK).budget ≤ sweepBodyBudget n K := by
  unfold physicalSweepBody
  apply (sweepRounds_budget _ code dec s t hst K d hd _ 0 0 _ _ _).trans
  unfold sweepBodyBudget
  rw [Nat.zero_add]
  calc
    _ ≤ (2 * bandCountBase n) * (bandCountBase n * sweepBucketBudget n K) :=
      Nat.mul_le_mul_left _ (physicalSweepOps_stepCost code dec s d hd K hnK)
    _ = _ := by ring

theorem physicalSweepBody_failure (code : ℚ → C) (dec : C → ℚ) (s t : Fin n) (hst : s ≠ t)
    (K : ℕ) (hnK : n ≤ K) (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hw : SweepWeights G) (hsc : cutWeight G {s} ≤ K) (htc : cutWeight G {t} ≤ K)
    (hd : ∀ v, G.deg v ≤ n) :
    failureMass (arrayRead code G nb) (physicalSweepBody code dec s t hst G.deg hd K hnK)
      (SweepAnswerGood dec G s t) ≤ 1 / 3 := by
  classical
  let εs := (bandCountBase n : ℝ) * sweepEta n
  let εa := (bandCountBase n : ℝ) * (1 / 2 : ℝ) ^ sweepTries n
  have hes : 0 ≤ εs := mul_nonneg (by positivity) (sweepEta_pos n).le
  have hea : 0 ≤ εa := by unfold εa; positivity
  have hh := sweepRounds_failure_le (physicalSweepOps code dec s G.deg hd K hnK)
    code dec s t hst K (s.isLt.pos.trans_le hnK) G nb hnb hdec hw hsc htc
    εs εa hes hea (physicalSweepOps_correct code dec s K hnK G nb hnb hdec hd)
    (2 * bandCountBase n) 0 0 Finset.univ emptySweepBank (initialSweepPartition n) 0
    (Nat.zero_add _) (sweepInvariant_initial G hst)
  apply hh.trans
  have hb := sweep_error_le_third n
  unfold sweepRoundError at hb
  simpa [εs, εa, mul_add] using hb

end QuantumQueryProblems.MinimumSTCut.Upper
