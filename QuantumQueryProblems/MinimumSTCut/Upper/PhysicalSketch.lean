import QuantumQueryProblems.MinimumSTCut.Upper.AddressAlphabet
import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalEnergy
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.TunedSampler
import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RationalEnergy

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! Query and decode a spectral sketch on an actual residual degree bucket. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut QuantumQueryComplexity Spectral

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

abbrev BucketLetter (n : ℕ) (C : Type) := Option (Fin n × Fin n × C)

noncomputable def residualBucketLetter (dec : C → ℚ) (d : Fin n → ℕ)
    (B : EdgeBank (Fin n)) (old : Partition (Fin n)) :
    ArrayQuery n → ArrayAnswer n C → BucketLetter n C
  | .inl _, _ => none
  | .inr (v, _), a => slotMask dec d (sketchKeep B old) v a

def bucketLetterSrc (z : Fin n) : BucketLetter n C → Fin n
  | none => z
  | some (v, _, _) => v

def bucketLetterDst (z : Fin n) : BucketLetter n C → Fin n
  | none => z
  | some (_, u, _) => u

def bucketLetterWeight (dec : C → ℚ) : BucketLetter n C → ℚ
  | none => 0
  | some (v, u, c) => if v = u then 0 else max 0 (dec c)

theorem bucketLetterWeight_nonneg (dec : C → ℚ) (a : BucketLetter n C) :
    0 ≤ bucketLetterWeight dec a := by
  cases a with
  | none => simp [bucketLetterWeight]
  | some a =>
    rcases a with ⟨v, u, c⟩
    by_cases h : v = u <;> simp [bucketLetterWeight, h]

theorem bucketLetterWeight_loopless (dec : C → ℚ) (z : Fin n) (a : BucketLetter n C)
    (ha : 0 < bucketLetterWeight dec a) :
    bucketLetterSrc z a ≠ bucketLetterDst z a := by
  cases a with
  | none => simp [bucketLetterWeight] at ha
  | some a =>
    rcases a with ⟨v, u, c⟩
    intro h
    have he : v = u := h
    simp [bucketLetterWeight, he] at ha

noncomputable def bucketEnumEmbed (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (h : ℕ) :
    Fin (Fintype.card (BucketSlot d h)) ↪ ArrayQuery n :=
  (Fintype.equivFin (BucketSlot d h)).symm.toEmbedding.trans
    ⟨bucketQuery d hd, by
      intro a b hab
      exact bucketToArraySlot_injective d hd h (Subtype.ext (Sum.inr.inj hab))⟩

abbrev PhysicalSketchCode (n : ℕ) (C : Type) (L : ℕ) :=
  SketchCode (ArrayQuery n) (BucketLetter n C) L

local instance physicalSketchCodeDecidableEq (L : ℕ) :
    DecidableEq (PhysicalSketchCode n C L) := Finset.decidableEq

noncomputable def physicalBucketSketch {L : ℕ} [NeZero L] (dec : C → ℚ) (z : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) (ε η : ℝ) :
    Prog (ArrayQuery n) (ArrayAnswer n C) (Option (PhysicalSketchCode n C L)) :=
  (tunedSampler ε η (fun a => (bucketLetterWeight dec a : ℝ)) (bucketLetterSrc z)
    (bucketLetterDst z) _ (bucketEnumEmbed d hd h)).mapAlphabetAt
    (residualBucketLetter dec d B old)

theorem physicalBucketSketch_budget {L : ℕ} [NeZero L] (dec : C → ℚ) (z : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η) :
    let N := Fintype.card (BucketSlot d h)
    (physicalBucketSketch (L := L) dec z d hd B old h ε η).budget ≤
      2 * min N (tunedSamplerQueryBound n N ε η) := by
  unfold physicalBucketSketch
  apply (Prog.mapAlphabetAt_budget _ _).trans
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_fin] using tunedSampler_budget hε hhalf hη
    (fun (a : BucketLetter n C) => (bucketLetterWeight dec a : ℝ)) (bucketLetterSrc z)
    (bucketLetterDst z) _ (bucketEnumEmbed d hd h)

theorem physicalBucketSketch_failure_le {L : ℕ} [NeZero L] (dec : C → ℚ) (z : Fin n)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η)
    (hL : Fintype.card (BucketSlot d h) ≤ L) (x : ArrayQuery n → ArrayAnswer n C) :
    let xm := fun i => residualBucketLetter dec d B old i (x i)
    failureMass x (physicalBucketSketch (L := L) dec z d hd B old h ε η)
      (GoodSketch xm (bucketEnumEmbed d hd h) (fun a => (bucketLetterWeight dec a : ℝ))
      (bucketLetterSrc z) (bucketLetterDst z) ε) ≤ η := by
  classical
  unfold physicalBucketSketch failureMass
  simp_rw [Prog.mapAlphabetAt_law]
  have ht := tunedSampler_failure_le (L := L) hε hhalf hη
    (fun i => residualBucketLetter dec d B old i (x i))
    (fun a => (bucketLetterWeight dec a : ℝ)) (bucketLetterSrc z) (bucketLetterDst z)
    (fun a => by exact_mod_cast bucketLetterWeight_nonneg dec a)
    (fun a ha => bucketLetterWeight_loopless dec z a (by exact_mod_cast ha))
    _ (bucketEnumEmbed d hd h) hL
  unfold failureMass at ht
  exact ht

theorem rationalInputEnergy_eq_paddedSlotForm (G : WGraph (Fin n)) (nb : NbrTable n)
    (hnb : IsNbrTable G nb) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ v u, 0 < G.w v u → dec (code (G.w v u)) = G.w v u)
    (z : Fin n) (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) (y : Fin n → ℚ) :
    rationalInputEnergy (fun i => residualBucketLetter dec G.deg B old i (arrayRead code G nb i))
      (bucketEnumEmbed G.deg hd h) (bucketLetterWeight dec)
      (bucketLetterSrc z) (bucketLetterDst z) y =
    paddedSlotForm hnb h (fun e => e ∈ residualEdges G B old) y y := by
  classical
  unfold rationalInputEnergy paddedSlotForm
  apply Fintype.sum_equiv (Fintype.equivFin (BucketSlot G.deg h)).symm
  intro i
  let a := (Fintype.equivFin (BucketSlot G.deg h)).symm i
  let u := graphNeighbor hnb a
  let v := a.1.val
  have hp : 0 < G.w v u := (mem_filter.mp (graphNeighbor_mem hnb a)).2
  have hne : v ≠ u := by
    intro he
    have hz := G.loopless v
    rw [← he, hz] at hp
    exact (lt_irrefl _ hp)
  have hslot : bucketQuery G.deg hd a = .inr (graphSlot a).val := by
    rfl
  have heq : (bucketEnumEmbed G.deg hd h) i = .inr (graphSlot a).val := hslot
  have hm := slotMask_arrayRead hnb code dec hdec (sketchKeep B old) a
  let E := fun l => bucketLetterWeight dec l *
    (y (bucketLetterSrc z l) - y (bucketLetterDst z l)) ^ 2
  change E (residualBucketLetter dec G.deg B old (bucketEnumEmbed G.deg hd h i)
    (arrayRead code G nb (bucketEnumEmbed G.deg hd h i))) = _
  rw [heq]
  change E (slotMask dec G.deg (sketchKeep B old) v
    (arrayRead code G nb (.inr (graphSlot a).val))) = _
  change slotMask dec G.deg (sketchKeep B old) v
    (arrayRead code G nb (.inr (graphSlot a).val)) = _ at hm
  rw [hm]
  change E (if Owns G.deg v u ∧ sketchKeep B old v u (G.w v u) = true then
    some (v, u, code (G.w v u)) else none) = _
  have hkeep : sketchKeep B old v u (G.w v u) = true ↔ slotEdge hnb a ∈ residualEdges G B old :=
    sketchKeep_spec G B old v u hp
  by_cases hc : Owns G.deg v u ∧ slotEdge hnb a ∈ residualEdges G B old
  · have hc' : Owns G.deg v u ∧ sketchKeep B old v u (G.w v u) = true :=
      ⟨hc.1, hkeep.mpr hc.2⟩
    rw [ite_eq_left hc', ite_eq_left hc]
    simp [E, bucketLetterWeight, bucketLetterSrc, bucketLetterDst, hne, hdec v u hp,
      max_eq_right hp.le, v, u, a, pow_two, mul_assoc]
  · have hc' : ¬ (Owns G.deg v u ∧ sketchKeep B old v u (G.w v u) = true) :=
      fun hh => hc ⟨hh.1, hkeep.mp hh.2⟩
    rw [ite_eq_right hc', ite_eq_right hc]
    simp [E, bucketLetterWeight]

/-- A bucket-level success relation over the rational slot energy. -/
def PhysicalBucketGood {L : ℕ} (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (dec : C → ℚ) (z : Fin n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) (ε : ℚ) :
    Option (PhysicalSketchCode n C L) → Prop
  | none => False
  | some R => ∀ y : Fin n → ℚ,
    let f := paddedSlotForm hnb h (fun e => e ∈ residualEdges G B old) y y
    |rationalSketchEnergy (bucketLetterWeight dec) (bucketLetterSrc z)
      (bucketLetterDst z) R y - f| ≤ ε * f

theorem physicalBucketSketch_rational_failure_le {L : ℕ} [NeZero L]
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb)
    (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ v u, 0 < G.w v u → dec (code (G.w v u)) = G.w v u)
    (z : Fin n) (hd : ∀ v, G.deg v ≤ n) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (h : ℕ) {ε : ℚ} {η : ℝ}
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hη : 0 < η)
    (hL : Fintype.card (BucketSlot G.deg h) ≤ L) :
    failureMass (arrayRead code G nb)
      (physicalBucketSketch (L := L) dec z G.deg hd B old h ε η)
      (PhysicalBucketGood G nb hnb dec z B old h ε) ≤ η := by
  classical
  let x := arrayRead code G nb
  let xm := fun i => residualBucketLetter dec G.deg B old i (x i)
  let p := physicalBucketSketch (L := L) dec z G.deg hd B old h ε η
  let good := GoodSketch (L := L) xm (bucketEnumEmbed G.deg hd h)
    (fun a => (bucketLetterWeight dec a : ℝ)) (bucketLetterSrc z) (bucketLetterDst z) ε
  have hhR : (ε : ℝ) ≤ 1 / 2 := by
    have ht : (2 : ℚ) * ε ≤ 1 := by linarith
    have htr : (2 : ℝ) * (ε : ℝ) ≤ 1 := by exact_mod_cast ht
    linarith
  have hb : failureMass x p good ≤ η :=
    physicalBucketSketch_failure_le dec z G.deg hd B old h (ε := (ε : ℝ))
      (by exact_mod_cast hε) hhR hη hL x
  refine le_trans ?_ hb
  apply Finset.sum_le_sum
  intro out _
  change (if PhysicalBucketGood G nb hnb dec z B old h ε out then 0 else p.law x out) ≤
    (if good out then 0 else p.law x out)
  by_cases go : good out
  · have hgood : PhysicalBucketGood G nb hnb dec z B old h ε out := by
      cases out with
      | none => exact go
      | some R =>
        intro y
        have hr := goodSketch_rationalEnergy xm (bucketEnumEmbed G.deg hd h)
          (bucketLetterWeight dec) (bucketLetterWeight_nonneg dec)
          (bucketLetterSrc z) (bucketLetterDst z) ε R go y
        rwa [rationalInputEnergy_eq_paddedSlotForm G nb hnb code dec hdec z hd B old h y] at hr
    simp [go, hgood]
  · rw [ite_eq_right go]
    split
    · exact p.law_nonneg x out
    · exact le_rfl

end QuantumQueryProblems.MinimumSTCut.Upper
