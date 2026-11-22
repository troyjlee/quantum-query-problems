import QuantumQueryProblems.MinimumSTCut.Upper.SweepOffline
import QuantumQueryProblems.MinimumSTCut.Upper.AcquisitionBudget
import QuantumQueryProblems.MinimumSTCut.Upper.SweepProgram

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Adaptive composition of the physical cut sweep. Its only stochastic
subroutines are the finite sketch and acquisition stages. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut QuantumQueryComplexity

variable {n : ℕ} {C F S A : Type} [Fintype C] [DecidableEq C]

abbrev SweepProg (n : ℕ) (C : Type) [Fintype C] [DecidableEq C] :=
  Prog (ArrayQuery n) (ArrayAnswer n C)

/-- The outer program can use rational internal state without encoding it as a
measurement outcome. Only the two subroutine outputs and the readout are finite. -/
structure SweepOps (n : ℕ) (C F S A : Type) [Fintype C] [DecidableEq C] where
  sketch : EdgeBank (Fin n) → Partition (Fin n) → SweepProg n C S
  sketchData : S → GraphLayerData (Fin n) ℕ F
  acquisition : ℕ → EdgeBank (Fin n) → Partition (Fin n) → Partition (Fin n) → SweepProg n C A
  delta : A → EdgeBank (Fin n)
  sketchCap : ℕ
  acquisitionCap : ℕ
  grant : ℕ
  sketchBudget : ∀ B P, (sketch B P).budget ≤ sketchCap
  acquisitionBudget : ∀ j B P Q, (acquisition j B P Q).budget ≤ acquisitionCap

def SweepOps.stepCost (ops : SweepOps n C F S A) : ℕ :=
  ops.sketchCap + ops.acquisitionCap + 6 * ops.grant

/-- Any credit not spent by one peel is passed to all later peels. -/
theorem peelClosure_budget_le_remaining {O : Type}
    (dec : C → ℚ) (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (k : Option (Finset (Fin n) × EdgeBank (Fin n) × ℕ) → SweepProg n C O)
    (b : ℕ) (h0 : (k none).budget ≤ b)
    (hk : ∀ U B c, (k (some (U, B, c))).budget ≤ c + b)
    (fuel c : ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) :
    (peelClosure dec d k fuel c U B).budget ≤ c + b := by
  classical
  induction fuel generalizing c U B with
  | zero =>
    unfold peelClosure
    split
    · exact h0.trans (Nat.le_add_left _ _)
    · exact hk _ _ _
  | succ f ih =>
    unfold peelClosure
    split
    · rename_i h
      let v := (peelEligible d U B).min' h
      change (if d v ≤ c then peelRowProg v (d v) (fun r =>
        peelClosure dec d k f (c - d v) (U.erase v) (mergeBank B (peelDelta dec v r)))
        else k none).budget ≤ c + b
      split
      · rename_i hv
        have hle := peelRowProg_budget_le v (hd v) _ (fun r => ih (c - d v) (U.erase v)
          (mergeBank B (peelDelta dec v r)))
        exact hle.trans (by omega)
      · exact h0.trans (Nat.le_add_left _ _)
    · exact hk _ _ _

noncomputable def sweepRounds (ops : SweepOps n C F S A) (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (K : ℕ) (d : Fin n → ℕ) :
    ℕ → ℕ → ℕ → Finset (Fin n) → EdgeBank (Fin n) → Partition (Fin n) →
      SweepProg n C (JointSTAnswer n C)
  | 0, _, _, _, B, P => .ret (finishSweep code B P s t hst)
  | fuel + 1, j, c, U, B, P =>
    peelClosure dec d (fun o => match o with
      | none => .ret (∅, ∅)
      | some (U', B', c') =>
        seqProg (fun sketch =>
          let Q := sweepNextPartition (ops.sketchData sketch) B' P s t hst K
          seqProg (fun acq => sweepRounds ops code dec s t hst K d fuel (j + 1)
            (c' + 6 * ops.grant) U' (mergeBank B' (ops.delta acq)) Q)
            (ops.acquisition j B' P Q))
          (ops.sketch B' P)) n c U B

theorem sweepRounds_budget (ops : SweepOps n C F S A) (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (K : ℕ) (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (fuel j c : ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) (P : Partition (Fin n)) :
    (sweepRounds ops code dec s t hst K d fuel j c U B P).budget ≤
      c + fuel * ops.stepCost := by
  induction fuel generalizing j c U B P with
  | zero => simp [sweepRounds, Prog.budget]
  | succ f ih =>
    unfold sweepRounds
    apply peelClosure_budget_le_remaining dec d hd
    · exact Nat.zero_le _
    · intro U' B' c'
      let R := c' + 6 * ops.grant + f * ops.stepCost
      let next := fun sketch =>
        let Q := sweepNextPartition (ops.sketchData sketch) B' P s t hst K
        seqProg (fun a => sweepRounds ops code dec s t hst K d f (j + 1)
          (c' + 6 * ops.grant) U' (mergeBank B' (ops.delta a)) Q) (ops.acquisition j B' P Q)
      have hb := seqProg_budget_le (ops.sketch B' P) next (C := ops.acquisitionCap + R)
        (fun sketch => by
          let Q := sweepNextPartition (ops.sketchData sketch) B' P s t hst K
          exact (seqProg_budget_le (ops.acquisition j B' P Q)
            (fun a => sweepRounds ops code dec s t hst K d f (j + 1)
              (c' + 6 * ops.grant) U' (mergeBank B' (ops.delta a)) Q)
            (C := R) (fun a => ih (j + 1) (c' + 6 * ops.grant) U'
              (mergeBank B' (ops.delta a)) Q)).trans
            (Nat.add_le_add_right (ops.acquisitionBudget j B' P Q) R))
      apply hb.trans
      apply (Nat.add_le_add_right (ops.sketchBudget B' P) _).trans
      rw [Nat.succ_mul]
      simp only [R, SweepOps.stepCost]
      omega

/-- Mathematical warranty exposed by the two finite subroutines on a
valid physical oracle. Bounds for all histories live in `SweepOps` itself. -/
structure SweepOps.Correct [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (ops : SweepOps n C F S A) (G : WGraph (Fin n)) (nb : NbrTable n) (code : ℚ → C)
    (K : ℕ) (εs εa : ℝ) : Prop where
  sketchGood : ∀ B P,
    failureMass (arrayRead code G nb) (ops.sketch B P)
      (fun z => (ops.sketchData z).Good G B P K) ≤ εs
  acquisitionGood : ∀ j B P Q,
    (∀ b < bandCountBase n, (bandMarks G B P Q j (2 ^ b)).card ≤
      QuantumQueryProblems.MinimumSTCut.Upper.acquisitionCap n K
        (Fintype.card (BucketSlot G.deg (2 ^ b))) (2 ^ b)) →
    failureMass (arrayRead code G nb) (ops.acquisition j B P Q)
      (fun z => ∀ b < bandCountBase n, ∀ e ∈ bandMarks G B P Q j (2 ^ b),
          ((ops.delta z).record e).isSome) ≤ εa
  acquisitionSafe : ∀ j B P Q z R D M, B.ExactFor G →
    PeelingCredit D (liveIncidences (bankIncidences B) R).card M →
    0 < (ops.acquisition j B P Q).law (arrayRead code G nb) z →
    (mergeBank B (ops.delta z)).ExactFor G ∧
      PeelingCredit D (liveIncidences (bankIncidences (mergeBank B (ops.delta z))) R).card
        (M + ops.grant)

structure SweepInvariant (G : WGraph (Fin n)) (s t : Fin n) (j : ℕ)
    (U : Finset (Fin n)) (B : EdgeBank (Fin n)) (P : Partition (Fin n)) (c M : ℕ) : Prop where
  exactBank : B.ExactFor G
  coveredRows : RowsCovered G B U
  sourceAtom : Respects P {s}
  sinkAtom : Respects P {t}
  optimum : ∃ T, IsMinSTShore G s t T ∧ Respects P T
  coveredPrefix : CoveredBefore G B P j
  credit : ∃ D, D + c = 6 * M ∧
    PeelingCredit D (liveIncidences (bankIncidences B) Uᶜ).card M

theorem sweepInvariant_initial (G : WGraph (Fin n)) {s t : Fin n} (hst : s ≠ t) :
    SweepInvariant G s t 0 univ emptySweepBank (initialSweepPartition n) 0 0 := by
  refine ⟨emptySweepBank_exact G, ?_, initialSweepPartition_respects _,
    initialSweepPartition_respects _, ?_, coveredBefore_zero _ _ _, ?_⟩
  · simp [RowsCovered]
  · obtain ⟨T, hT⟩ := exists_isMinSTShore G hst
    exact ⟨T, hT, initialSweepPartition_respects _⟩
  · refine ⟨0, rfl, ?_⟩
    simp [PeelingCredit, liveIncidences, bankIncidences, EdgeBank.graph, emptySweepBank]

def SweepAnswerGood (dec : C → ℚ) (G : WGraph (Fin n)) (s t : Fin n)
    (o : JointSTAnswer n C) : Prop :=
  IsMinSTShore G s t o.1 ∧ IsValueOutput (decodeCutValue dec) G s t o.2

/-- The actual law of the adaptive sweep, not a bound conditional on a
complete history. Only successful sketch and acquisition outputs need
to preserve the graph invariant; every branch has a hard budget. -/
theorem sweepRounds_failure_le [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (ops : SweepOps n C F S A) (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (K : ℕ) (hK : 0 < K)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hw : SweepWeights G) (hsc : cutWeight G {s} ≤ K) (htc : cutWeight G {t} ≤ K)
    (εs εa : ℝ) (hes : 0 ≤ εs) (hea : 0 ≤ εa)
    (hop : ops.Correct G nb code K εs εa)
    (fuel j c : ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) (P : Partition (Fin n))
    (M : ℕ) (hj : j + fuel = 2 * bandCountBase n)
    (hi : SweepInvariant G s t j U B P c M) :
    failureMass (arrayRead code G nb) (sweepRounds ops code dec s t hst K G.deg fuel j c U B P)
      (SweepAnswerGood dec G s t) ≤ (fuel : ℝ) * (εs + εa) := by
  classical
  let x := arrayRead code G nb
  let good := SweepAnswerGood dec G s t
  induction fuel generalizing j c U B P M with
  | zero =>
    have hj' : j = 2 * bandCountBase n := by omega
    have hc := coveredBefore_final hw (hj' ▸ hi.coveredPrefix)
    obtain ⟨T, ht, hp⟩ := hi.optimum
    have hg : good (finishSweep code B P s t hst) :=
      finishSweep_correct code dec hdec hst hi.sourceAtom hi.exactBank hc ht hp
    change failureMass x (.ret _) good ≤ _
    rw [failureMass_ret x _ good hg]
    simp
  | succ fuel ih =>
    obtain ⟨D, hD, hcred⟩ := hi.credit
    have hU : U.card ≤ n := by simpa using Finset.card_le_univ U
    obtain ⟨U', B', c', D', hr, _, hExt, hExact, hRows, hFixed, hCredit, hAccount⟩ :=
      peelResult_valid code dec hnb hdec n c D M U B hU hD hi.exactBank hi.coveredRows hcred
    have hpre : CoveredBefore G B' P j := coverage_mono hi.coveredPrefix hExt
    have hstrict := peel_fixedPoint_strict hExact hRows hFixed P
    let next (z : S) := sweepNextPartition (ops.sketchData z) B' P s t hst K
    let rest (z : S) (a : A) := sweepRounds ops code dec s t hst K G.deg fuel (j + 1)
      (c' + 6 * ops.grant) U' (mergeBank B' (ops.delta a)) (next z)
    let afterSketch (z : S) := seqProg (rest z) (ops.acquisition j B' P (next z))
    let tail := seqProg afterSketch (ops.sketch B' P)
    have hl (o : JointSTAnswer n C) :
        (sweepRounds ops code dec s t hst K G.deg (fuel + 1) j c U B P).law x o =
          tail.law x o := by
      rw [sweepRounds, peelClosure_law, hr]
    have heq : failureMass x (sweepRounds ops code dec s t hst K G.deg
        (fuel + 1) j c U B P) good = failureMass x tail good := by
      unfold failureMass
      simp only [hl]
    change failureMass x (sweepRounds ops code dec s t hst K G.deg (fuel + 1) j c U B P)
      good ≤ _
    rw [heq]
    have hsub (z : S) (hsz : (ops.sketchData z).Good G B' P K) :
        failureMass x (afterSketch z) good ≤ εa + (fuel : ℝ) * (εs + εa) := by
      let Q := next z
      let NGood (a : A) := ∀ b < bandCountBase n, ∀ e ∈ bandMarks G B' P Q j (2 ^ b),
          ((ops.delta a).record e).isSome
      have hq : Coarsens Q P := successful_nextAtoms_coarsens _ _ hi.sourceAtom hi.sinkAtom
      have hterm := sweepNextPartition_terminals (ops.sketchData z) B' P s t hst K
      have hRef := sweepReference_minimum (ops.sketchData z) B' P s t hst hi.sourceAtom
      have hn : ∀ b < bandCountBase n, (bandMarks G B' P Q j (2 ^ b)).card ≤
          acquisitionCap n K (Fintype.card (BucketSlot G.deg (2 ^ b))) (2 ^ b) := by
        intro b hb
        rw [acquisitionCap_eq_floor]
        exact successful_physical_band_no_overflow (ops.sketchData z) G nb hnb B' hExact
          P s t hst hi.sourceAtom hi.sinkAtom hw (by exact_mod_cast hK) hsc htc hsz _
          hRef (by omega) (Nat.pow_pos (by decide)) hpre hstrict
      have hopti : ∃ T, IsMinSTShore G s t T ∧ Respects Q T := by
        obtain ⟨T, ht, hp⟩ := hi.optimum
        have hc : cutWeight G T ≤ 2 * (K : ℚ) :=
          (ht.2 {s} (isSTShore_singleton hst)).trans (hsc.trans (by
            have hk : (0 : ℚ) ≤ K := by positivity
            linarith))
        exact ⟨T, ht, successful_nextAtoms_preserves_optimum _ G B' P
          (by exact_mod_cast hK) hsz hExact hRef ht hp hc⟩
      have hcont (a : A) (ha : NGood a) (hpos : 0 < (ops.acquisition j B' P Q).law x a) :
          failureMass x (rest z a) good ≤ (fuel : ℝ) * (εs + εa) := by
        obtain ⟨hE, hC⟩ := hop.acquisitionSafe j B' P Q a U'ᶜ D' M hExact hAccount hpos
        have hmerge : SweepInvariant G s t (j + 1) U' (mergeBank B' (ops.delta a)) Q
            (c' + 6 * ops.grant) (M + ops.grant) := by
          refine ⟨hE, ?_, hterm.1, hterm.2, hopti,
            coveredBefore_merge_buckets hq hpre ha, ?_⟩
          · intro v hv u hu
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hRows v hv u hu)
            exact Option.isSome_iff_exists.mpr ⟨a, mergeBank_extends _ _ _ _ ha⟩
          · exact ⟨D', by omega, hC⟩
        exact ih (j + 1) (c' + 6 * ops.grant) U' _ Q (M + ops.grant) (by omega) hmerge
      refine (failureMass_seq_le_support x (ops.acquisition j B' P Q) (rest z)
        (by positivity) hcont).trans ?_
      have hh := hop.acquisitionGood j B' P Q hn
      change failureMass x (ops.acquisition j B' P Q) NGood ≤ εa at hh
      linarith only [hh]
    have htail := failureMass_seq_le x (ops.sketch B' P) afterSketch
      (G := fun z => (ops.sketchData z).Good G B' P K) (H := good) (by positivity) hsub
    change failureMass x tail good ≤ _
    refine htail.trans ?_
    have hh := hop.sketchGood B' P
    push_cast
    linarith only [hh]

end QuantumQueryProblems.MinimumSTCut.Upper
