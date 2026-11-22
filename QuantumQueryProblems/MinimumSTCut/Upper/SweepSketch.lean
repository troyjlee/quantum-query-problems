import QuantumQueryProblems.MinimumSTCut.Upper.BucketSamplerBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! Run every physical degree-bucket sampler and decode its finite table offline. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut QuantumQueryComplexity Spectral
open scoped BigOperators

variable {n L : ℕ} {C : Type} [Fintype C] [DecidableEq C]

abbrev SweepSketchRecord (n : ℕ) (C : Type) (L : ℕ) :=
  (ArrayQuery n × BucketLetter n C) × Fin (L + 1)

abbrev SweepSketchState (n : ℕ) (C : Type) (L : ℕ) :=
  Fin (bandCountBase n) → Option (PhysicalSketchCode n C L)

local instance : DecidableEq (PhysicalSketchCode n C L) := Finset.decidableEq

/-- Missing bucket replies can be detected without a query or a graph predicate. -/
def sweepSketchComplete (R : SweepSketchState n C L) : Prop :=
  ∀ i, (R i).isSome

instance (R : SweepSketchState n C L) : Decidable (sweepSketchComplete R) := by
  unfold sweepSketchComplete
  infer_instance

def sweepSketchCodeAt (R : SweepSketchState n C L) (i : ℕ) : PhysicalSketchCode n C L :=
  if hi : i < bandCountBase n then (R ⟨i, hi⟩).getD ∅ else ∅

/-- Total offline decoding, including on missing or inaccurate outcomes.
Zero-weight records are dropped before the deterministic cut sweep. -/
def decodeSweepSketch (dec : C → ℚ) (z : Fin n) (d : Fin n → ℕ) (K : ℕ)
    (R : SweepSketchState n C L) : GraphLayerData (Fin n) ℕ (SweepSketchRecord n C L) :=
  physicalLayerData d K (fun i => bucketAccuracy K (2 ^ i))
    (fun i => positiveSketch (bucketLetterWeight dec) (sweepSketchCodeAt R i))
    (fun _ r => bucketLetterSrc z r.1.2) (fun _ r => bucketLetterDst z r.1.2)
    (fun _ r => rationalSketchWeight (bucketLetterWeight dec) r)

def SweepSketchPrefixGood (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K j : ℕ) (R : SweepSketchState n C L) : Prop :=
  ∀ i : Fin (bandCountBase n), i.val < j →
    PhysicalBucketGood G nb hnb dec z B old (2 ^ i.val) (bucketAccuracy K (2 ^ i.val)) (R i)

/-- Full (graph-relative) success, distinct from the query-free completeness check. -/
def SweepSketchGood (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) (R : SweepSketchState n C L) : Prop :=
  SweepSketchPrefixGood G nb hnb dec z B old K (bandCountBase n) R

theorem SweepSketchGood.complete (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) (R : SweepSketchState n C L) (hR : SweepSketchGood G nb hnb dec z B old K R) :
    sweepSketchComplete R := by
  intro i
  have h := hR i i.isLt
  cases hi : R i with
  | none =>
    rw [hi] at h
    exact False.elim h
  | some A => rfl

theorem decodeSweepSketch_good (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) (R : SweepSketchState n C L) (hR : SweepSketchGood G nb hnb dec z B old K R) :
    (decodeSweepSketch dec z G.deg K R).Good G B old K := by
  let w : BucketLetter n C → ℚ := bucketLetterWeight dec
  let s := bucketLetterSrc (C := C) z
  let t := bucketLetterDst (C := C) z
  let sketch (i : ℕ) := positiveSketch w (sweepSketchCodeAt R i)
  change (physicalLayerData G.deg (K : ℚ) (fun i => bucketAccuracy K (2 ^ i)) sketch
    (fun _ r => s r.1.2) (fun _ r => t r.1.2) (fun _ r => rationalSketchWeight w r)).Good G B old _
  refine physicalLayerData_good G nb hnb B old (Nat.cast_nonneg _) _ _ _ _ _
    (fun i _ => bucketAccuracy_le K (2 ^ i)) ?_ ?_ ?_ ?_
  · intro i _
    exact bucketAccuracy_sq K (2 ^ i) (by positivity)
  · intro _ r
    exact rationalSketchWeight_nonneg w (bucketLetterWeight_nonneg dec) r
  · intro i e he
    exact positiveSketch_loopless w s t (bucketLetterWeight_loopless dec z) _ e he
  · intro i hi y
    let j : Fin (bandCountBase n) := ⟨i, hi⟩
    have hg := hR j hi
    have hAt : sweepSketchCodeAt R i = (R j).getD ∅ := by
      simp [sweepSketchCodeAt, hi, j]
    cases hj : R j with
    | none =>
      rw [hj] at hg
      exact False.elim hg
    | some A =>
      rw [hj] at hg
      have heq : layerForm (sketch i) (fun r => s r.1.2) (fun r => t r.1.2)
          (rationalSketchWeight w) y y = rationalSketchEnergy w s t A y := by
        simp [layerForm, rationalSketchEnergy, sketch, hAt, hj, pow_two, mul_assoc]
      rw [heq]
      exact hg y

/-- Run bucket i and write its returned finite code without modifying other buckets. -/
noncomputable def sweepSketchStage [NeZero L] (dec : C → ℚ) (z : Fin n) (d : Fin n → ℕ)
    (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (K : ℕ)
    (η : ℝ) (i : ℕ) (R : SweepSketchState n C L) :
    Prog (ArrayQuery n) (ArrayAnswer n C) (SweepSketchState n C L) :=
  if hi : i < bandCountBase n then
    seqProg (fun a => .ret (Function.update R ⟨i, hi⟩ a))
      (physicalBucketSketch dec z d hd B old (2 ^ i) (bucketAccuracy K (2 ^ i) : ℚ) η)
  else .ret R

noncomputable def sweepSketchProg [NeZero L] (dec : C → ℚ) (z : Fin n) (d : Fin n → ℕ)
    (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (K : ℕ) (η : ℝ) :
    Prog (ArrayQuery n) (ArrayAnswer n C) (SweepSketchState n C L) :=
  runStages (sweepSketchStage dec z d hd B old K η) 0 (bandCountBase n) (fun _ => none)

theorem sweepSketchProg_budget [NeZero L] (dec : C → ℚ) (z : Fin n) (d : Fin n → ℕ)
    (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) (hnK : n ≤ K) {η : ℝ} (hη : 0 < η) :
    (sweepSketchProg (L := L) dec z d hd B old K η).budget ≤
      bandCountBase n * bucketSketchBudget n K (n ^ 2) η := by
  unfold sweepSketchProg
  have hstage (i : ℕ) (R : SweepSketchState n C L) :
      (sweepSketchStage dec z d hd B old K η i R).budget ≤ bucketSketchBudget n K (n ^ 2) η := by
    unfold sweepSketchStage
    split
    · rename_i hi
      have hpow : 2 ^ i < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp hi
      have hb := physicalBucketSketch_budget_uniform (L := L) dec z d hd B old
        (2 ^ i) K (hpow.le.trans hnK) hη
      exact (seqProg_budget_le _ _ (C := 0) (fun _ => le_rfl)).trans (by simpa using hb)
    · exact Nat.zero_le _
  simpa [nsmul_eq_mul] using runStages_budget_le (sweepSketchStage dec z d hd B old K η)
    (fun _ => bucketSketchBudget n K (n ^ 2) η) hstage 0 (bandCountBase n)
    (fun _ => none)

private theorem prefixGood_update (G : WGraph (Fin n)) (nb : NbrTable n)
    (hnb : IsNbrTable G nb) (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (K i : ℕ) (hi : i < bandCountBase n)
    (R : SweepSketchState n C L) (a : Option (PhysicalSketchCode n C L))
    (hr : SweepSketchPrefixGood G nb hnb dec z B old K i R)
    (ha : PhysicalBucketGood G nb hnb dec z B old (2 ^ i) (bucketAccuracy K (2 ^ i)) a) :
    SweepSketchPrefixGood G nb hnb dec z B old K (i + 1) (Function.update R ⟨i, hi⟩ a) := by
  intro j hj
  by_cases he : j = ⟨i, hi⟩
  · subst j
    simpa only [Function.update_self] using ha
  · rw [Function.update_of_ne he]
    apply hr
    have hn : j.val ≠ i := fun hh => he (Fin.ext hh)
    omega

/-- The actual joint outcome is good except with the sum of the per-bucket failure bounds. -/
theorem sweepSketchProg_failure_le [NeZero L] (G : WGraph (Fin n)) (nb : NbrTable n)
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ v u, 0 < G.w v u → dec (code (G.w v u)) = G.w v u)
    (z : Fin n) (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) {η : ℝ} (hη : 0 < η) (hL : n ^ 2 ≤ L) :
    failureMass (arrayRead code G nb) (sweepSketchProg (L := L) dec z G.deg hd B old K η)
      (SweepSketchGood G nb hnb dec z B old K) ≤ (bandCountBase n : ℝ) * η := by
  classical
  let x := arrayRead code G nb
  let good := SweepSketchPrefixGood (L := L) G nb hnb dec z B old K
  let stage := sweepSketchStage (L := L) dec z G.deg hd B old K η
  have hs (i : ℕ) (R : SweepSketchState n C L) (hr : good i R) :
      failureMass x (stage i R) (good (i + 1)) ≤ η := by
    unfold stage sweepSketchStage
    split
    · rename_i hi
      let a := bucketAccuracy K (2 ^ i)
      have hh : a ≤ (1 / 2 : ℚ) := (bucketAccuracy_le K _).trans (by norm_num [sweepAccuracy])
      have hs := physicalBucketSketch_rational_failure_le (L := L) G nb hnb code dec hdec
        z hd B old (2 ^ i) (bucketAccuracy_pos K _) hh hη
        ((bucketSlot_card_le_square G.deg hd _).trans hL)
      rw [failureMass_readout_eq]
      refine le_trans ?_ hs
      apply Finset.sum_le_sum
      intro o _
      by_cases ho : PhysicalBucketGood G nb hnb dec z B old (2 ^ i) a o
      · have hgo := prefixGood_update G nb hnb dec z B old K i hi R o hr ho
        rw [ite_eq_left hgo, ite_eq_left ho]
      · rw [ite_eq_right ho]
        split
        · exact Prog.law_nonneg _ _ _
        · exact le_rfl
    · rename_i hi
      have hrg : good (i + 1) R := by
        intro j hj
        exact hr j (by have hm := j.isLt; omega)
      rw [failureMass_ret _ _ _ hrg]
      exact hη.le
  have hg0 : good 0 (fun _ => none) := by
    intro i hi
    exact (Nat.not_lt_zero i.val hi).elim
  have h := runStages_failure_le stage good (fun _ => η) x (fun _ => hη.le)
    hs 0 (bandCountBase n) (fun _ => none) hg0
  unfold SweepSketchGood
  simpa only [Nat.zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    good, stage, x, sweepSketchProg] using h

/-- Allocation of a public total sketch error to each sampled layer. -/
noncomputable def sweepSketchAllowance (n : ℕ) (η : ℝ) : ℝ :=
  η / ((max 1 (bandCountBase n) : ℕ) : ℝ)

theorem sweepSketchAllowance_pos (n : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < sweepSketchAllowance n η := by
  unfold sweepSketchAllowance
  exact div_pos hη (by positivity)

theorem sweepSketchAllowance_mul_le (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (bandCountBase n : ℝ) * sweepSketchAllowance n η ≤ η := by
  let c := (max 1 (bandCountBase n) : ℕ)
  have hc : (0 : ℝ) < c := by
    exact_mod_cast (show 0 < c from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hn : (bandCountBase n : ℝ) ≤ c := by exact_mod_cast (le_max_right 1 (bandCountBase n))
  change _ * (η / (c : ℝ)) ≤ _
  calc
    _ ≤ (c : ℝ) * (η / (c : ℝ)) := mul_le_mul_of_nonneg_right hn (div_nonneg hη hc.le)
    _ = η := by field_simp

/-- Form suitable for a downstream deterministic readout: the table is complete
and its offline decoding obeys the exact success hypothesis, with allocated
joint error. Neither test of the graph-relative success nor new queries is used. -/
theorem sweepSketchProg_decoded_failure_le [NeZero L]
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ v u, 0 < G.w v u → dec (code (G.w v u)) = G.w v u)
    (z : Fin n) (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    (K : ℕ) {η : ℝ} (hη : 0 < η) (hL : n ^ 2 ≤ L) :
    failureMass (arrayRead code G nb)
      (sweepSketchProg (L := L) dec z G.deg hd B old K (sweepSketchAllowance n η))
      (fun R => sweepSketchComplete R ∧ (decodeSweepSketch dec z G.deg K R).Good G B old K)
        ≤ η := by
  classical
  have hs := sweepSketchProg_failure_le (L := L) G nb hnb code dec hdec z hd B old K
    (sweepSketchAllowance_pos n hη) hL
  have hsum := hs.trans (sweepSketchAllowance_mul_le n hη.le)
  refine le_trans ?_ hsum
  apply Finset.sum_le_sum
  intro R _
  dsimp only
  by_cases h : SweepSketchGood G nb hnb dec z B old K R
  · have hh := And.intro (SweepSketchGood.complete G nb hnb dec z B old K R h)
      (decodeSweepSketch_good G nb hnb dec z B old K R h)
    rw [ite_eq_left h, ite_eq_left hh]
  · rw [ite_eq_right h]
    split
    · exact Prog.law_nonneg _ _ _
    · exact le_rfl

end QuantumQueryProblems.MinimumSTCut.Upper
