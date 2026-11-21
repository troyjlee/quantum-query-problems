import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.LevelProgram
import QuantumQueryProblems.MinimumSTCut.Upper.SweepProgram

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite sampler outputs and exact bottom reads

The code of a retained letter stores its physical address and its public-denominator
numerator. Its weighted matrix representation is decoded only in a continuation.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumSTCut.Upper
open Matrix Finset
open scoped Matrix BigOperators

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype V] [DecidableEq V]

abbrev SketchCode (ι σ : Type) (L : ℕ) := Finset ((ι × σ) × Fin (L + 1))

/-- The physical address is retained to keep parallel records distinct. -/
noncomputable def decodeSketch (L : ℕ) (w : σ → ℝ) (s t : σ → V)
    (R : SketchCode ι σ L) : Matrix V V ℝ :=
  ∑ r ∈ R, weightedRankOne (w r.1.2 / ((r.2.val : ℝ) / L))
    (incidence (s r.1.2) (t r.1.2))

noncomputable def packSketch {n L : ℕ} (φ : Fin n ↪ ι)
    (k : σ → Fin (L + 1)) (R : Finset (Fin n × σ)) : SketchCode ι σ L :=
  R.image (fun r => ((φ r.1, r.2), k r.2))

private theorem packSketch_injective {n L : ℕ} (φ : Fin n ↪ ι) (k : σ → Fin (L + 1)) :
    Function.Injective (fun r : Fin n × σ => ((φ r.1, r.2), k r.2)) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  exact Prod.ext (φ.injective (congrArg (fun r : ι × σ => r.1) h₁))
    (congrArg (fun r : ι × σ => r.2) h₁)

theorem decode_packSketch {n L : ℕ} (φ : Fin n ↪ ι) (k : σ → Fin (L + 1))
    (w : σ → ℝ) (s t : σ → V) (R : Finset (Fin n × σ)) :
    decodeSketch L w s t (packSketch φ k R) =
      ∑ r ∈ R, weightedRankOne (w r.2 / (((k r.2).val : ℝ) / L))
        (incidence (s r.2) (t r.2)) := by
  unfold decodeSketch packSketch
  rw [Finset.sum_image (fun _ _ _ _ h => packSketch_injective φ k h)]

/-- Numerator determined by one record and the previous explicit sketch. -/
noncomputable def levelNumer (L : ℕ) (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (v : σ) : Fin (L + 1) :=
  ⟨roundedNumerator L α (sketchScore H (w v) (incidence (s v) (t v))),
    Nat.lt_succ_of_le (roundedNumerator_le ..)⟩

theorem decode_packLevel {n L : ℕ} (φ : Fin n ↪ ι) (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (R : Finset (Fin n × σ)) :
    decodeSketch L w s t (packSketch φ (levelNumer L α H w s t) R) =
      decodeLevelGram (L := L) α H w s t R :=
  decode_packSketch φ _ w s t R

/-- Exact reading through a public map, interpreting the local table with a
query-free decoder. The map need not be onto the physical address space. -/
theorem realizes_readLocal {n : ℕ} {O : Type} [DecidableEq O]
    (φ : Fin n → ι) (dec : QRec (Fin n) σ → O) :
    Realizes (id : (ι → σ) → ι → σ) n
      (fun x a => if a = dec (fun i => some (x (φ i))) then (1 : ℝ) else 0) := by
  have h : Realizes (id : (Fin n → σ) → Fin n → σ) n
      (fun x a => if a = dec (fun i => some (x i)) then (1 : ℝ) else 0) := by
    refine ⟨_, inferInstance, inferInstance, readAllAlg dec, fun x a => ?_⟩
    simp only [id_eq]
    rw [QAlg.prob, readAllAlg_state, recAt_of_card_le x (by simp), qProb_qBasis]
    simp [eq_comm]
  exact h.reindex φ

/-- Collect all local rows at exact (probability-one) weight. -/
noncomputable def fullSketchCode {n L : ℕ} (φ : Fin n ↪ ι) (r : QRec (Fin n) σ) :
    SketchCode ι σ L :=
  (univ : Finset (Fin n)).biUnion fun i =>
    match r i with
    | none => ∅
    | some v => {((φ i, v), Fin.last L)}

theorem fullSketchCode_complete {n L : ℕ} (φ : Fin n ↪ ι) (x : ι → σ) :
    fullSketchCode (L := L) φ (fun i => some (x (φ i))) =
      univ.image (fun i => ((φ i, x (φ i)), Fin.last L)) := by
  ext r
  simp [fullSketchCode, eq_comm]

theorem decode_fullSketchCode {n L : ℕ} [NeZero L] (φ : Fin n ↪ ι)
    (w : σ → ℝ) (s t : σ → V) (x : ι → σ) :
    decodeSketch L w s t (fullSketchCode φ (fun i => some (x (φ i)))) =
      recordGram (fun i => w (x (φ i))) (fun i => incidence (s (x (φ i))) (t (x (φ i)))) := by
  unfold decodeSketch
  rw [fullSketchCode_complete]
  have hi : Function.Injective (fun i : Fin n => ((φ i, x (φ i)), Fin.last L)) := by
    intro a b h
    exact φ.injective (congrArg (fun r => r.1.1) h)
  rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
  unfold recordGram
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp [Fin.val_last, hL]

noncomputable def fullSketchProg {n L : ℕ} (φ : Fin n ↪ ι) :
    Prog ι σ (Option (SketchCode ι σ L)) :=
  .call _ n _ (realizes_readLocal φ (fun x => some (fullSketchCode φ x))) .ret

theorem fullSketchProg_budget {n L : ℕ} (φ : Fin n ↪ ι) :
    (fullSketchProg (σ := σ) (L := L) φ).budget = n := by
  simp [fullSketchProg, Prog.budget_call, Prog.budget]

theorem fullSketchProg_law {n L : ℕ} (φ : Fin n ↪ ι) (x : ι → σ)
    (o : Option (SketchCode ι σ L)) :
    (fullSketchProg φ).law x o
      = if o = some (fullSketchCode φ (fun i => some (x (φ i)))) then 1 else 0 := by
  classical
  simp only [fullSketchProg, Prog.law_call, Prog.law, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (some (fullSketchCode φ (fun i => some (x (φ i)))))]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
