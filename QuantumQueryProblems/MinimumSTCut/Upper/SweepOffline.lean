import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalSketch
import QuantumQueryProblems.MinimumSTCut.Upper.PeelTranscript
import QuantumQueryProblems.MinimumSTCut.Upper.ReadAll

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! Query-free partition decisions and the finite exact joint readout. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def emptySweepBank : EdgeBank (Fin n) where
  record _ := none
  nonneg _ _ := by simp
  loopless _ := by simp

theorem emptySweepBank_exact (G : WGraph (Fin n)) : emptySweepBank.ExactFor G := by
  intro e a h
  simp [emptySweepBank] at h

noncomputable def initialSweepPartition (n : ℕ) : Partition (Fin n) :=
  MinimumCut.atoms (univ : Finset (Finset (Fin n)))

theorem initialSweepPartition_respects (S : Finset (Fin n)) :
    Respects (initialSweepPartition n) S :=
  MinimumCut.Upper.AL.atomise_respects (mem_univ S)

noncomputable def sweepReference {F : Type} (M : GraphLayerData (Fin n) ℕ F)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (s t : Fin n) (hst : s ≠ t) :
    Finset (Fin n) := by
  classical
  exact if hs : Respects old {s} then
    (exists_sketchMinimum (M.sketchedCost B) ⟨isSTShore_singleton hst, hs⟩).choose
  else {s}

theorem sweepReference_minimum {F : Type} (M : GraphLayerData (Fin n) ℕ F)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (s t : Fin n) (hst : s ≠ t)
    (hs : Respects old {s}) :
    IsSketchMinimum (M.sketchedCost B) old s t (sweepReference M B old s t hst) := by
  unfold sweepReference
  rw [dite_eq_left hs]
  exact (exists_sketchMinimum (M.sketchedCost B) ⟨isSTShore_singleton hst, hs⟩).choose_spec

noncomputable def sweepNextPartition {F : Type} (M : GraphLayerData (Fin n) ℕ F)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (s t : Fin n) (hst : s ≠ t) (K : ℚ) :
    Partition (Fin n) :=
  nextAtoms (retainedCuts M B old s t K (sweepReference M B old s t hst)) s t

theorem sweepNextPartition_terminals {F : Type} (M : GraphLayerData (Fin n) ℕ F)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) (s t : Fin n) (hst : s ≠ t) (K : ℚ) :
    Respects (sweepNextPartition M B old s t hst K) {s} ∧
      Respects (sweepNextPartition M B old s t hst K) {t} := by
  refine ⟨MinimumCut.Upper.AL.atomise_respects (mem_insert_self _ _), ?_⟩
  exact MinimumCut.Upper.AL.atomise_respects (mem_insert_of_mem (mem_insert_self _ _))

/-- Final offline minimization and finite value encoding. -/
noncomputable def finishSweep (code : ℚ → C) (B : EdgeBank (Fin n)) (P : Partition (Fin n))
    (s t : Fin n) (hst : s ≠ t) : JointSTAnswer n C := by
  classical
  exact if hs : Respects P {s} then
    let S := (EdgeBank.exists_bankMinimum (B := B)
      (P := P) (S₀ := {s}) (isSTShore_singleton hst) hs).choose
    (S, valueCodeOf code B.graph S)
  else (∅, ∅)

theorem finishSweep_correct (code : ℚ → C) (dec : C → ℚ) {G : WGraph (Fin n)}
    (hdec : ∀ v u, 0 < G.w v u → dec (code (G.w v u)) = G.w v u)
    {B : EdgeBank (Fin n)} {P : Partition (Fin n)} {s t : Fin n} (hst : s ≠ t)
    (hs : Respects P {s}) (hB : B.ExactFor G) (hcov : B.Covers G P)
    {T : Finset (Fin n)} (hT : IsMinSTShore G s t T) (hTres : Respects P T) :
    let o := finishSweep code B P s t hst
    IsMinSTShore G s t o.1 ∧ IsValueOutput (decodeCutValue dec) G s t o.2 := by
  dsimp only
  unfold finishSweep
  rw [dite_eq_left hs]
  let H := EdgeBank.exists_bankMinimum (B := B) (P := P) (S₀ := {s})
    (isSTShore_singleton hst) hs
  let S := H.choose
  have hm : B.BankMinimum P s t S := H.choose_spec
  have hc := EdgeBank.bankMinimum_correct hB hcov hT hTres hm
  have hdc : ∀ v u, 0 < B.graph.w v u → dec (code (B.graph.w v u)) = B.graph.w v u := by
    intro v u hp
    change 0 < (B.record s(v,u)).getD 0 at hp
    change dec (code ((B.record s(v,u)).getD 0)) = (B.record s(v,u)).getD 0
    cases he : B.record s(v,u) with
    | none => simp [he] at hp
    | some a =>
      have heq : G.w v u = a := hB _ _ he
      have ha : 0 < a := by simpa [he] using hp
      change dec (code a) = a
      rw [← heq]
      exact hdec v u (heq.symm ▸ ha)
  exact ⟨hc.1, (decode_valueCodeOf code dec B.graph hdc S).trans hc.2⟩

theorem coverage_mono {G : WGraph (Fin n)} {B B' : EdgeBank (Fin n)}
    {P : Partition (Fin n)} {j : ℕ} (h : CoveredBefore G B P j) (hE : BankExtends B' B) :
    CoveredBefore G B' P j := by
  intro e he hj
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h e he hj)
  exact Option.isSome_iff_exists.mpr ⟨a, hE _ _ ha⟩

end QuantumQueryProblems.MinimumSTCut.Upper
