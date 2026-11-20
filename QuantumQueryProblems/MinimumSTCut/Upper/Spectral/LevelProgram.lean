import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SketchConcentration
import QuantumQueryProblems.MinimumSTCut.Upper.CheckedEnum
import QuantumQueryProblems.MinimumSTCut.Upper.PublicSeed

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A single sketch stage as an actual capped query program

The child sketch is public to this stage, and the independent fresh coins become
part of its finite output. Marking sees only one original record at a time.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumSTCut.Upper
open Finset Matrix
open scoped BigOperators Matrix

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype V] [DecidableEq V]

noncomputable def sketchMark {n L : ℕ} (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (coin : Fin n → Fin L) (i : Fin n) (v : σ) : Bool :=
  decide ((coin i).val < roundedNumerator L α (sketchScore H (w v) (incidence (s v) (t v))))

theorem sketchMark_markedSet_card {n L : ℕ} (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (coin : Fin n → Fin L) (x : Fin n → σ) :
    (markedSet (sketchMark α H w s t coin) x).card =
      freshMarkCount (sketchNumerators L α (w ∘ x) (s ∘ x) (t ∘ x) H) coin := by
  unfold markedSet freshMarkCount
  rfl

/-- Obtain the weighted sketch from the checked letters, with no further queries. -/
noncomputable def decodeLevelGram {n L : ℕ} (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (R : Finset (Fin n × σ)) : Matrix V V ℝ :=
  ∑ r ∈ R, weightedRankOne
    (w r.2 / ((roundedNumerator L α (sketchScore H (w r.2) (incidence (s r.2) (t r.2))) : ℝ) / L))
    (incidence (s r.2) (t r.2))

/-- On the exact enumeration outcome, the decoder is the actual Bernoulli graph
sketch, not merely a set of marked indices. -/
theorem decodeLevelGram_eq_bernoulli_of_enumUpTo {n L : ℕ} (α : ℝ) (H : Matrix V V ℝ)
    (w : σ → ℝ) (s t : σ → V) (coin : Fin n → Fin L) (x : Fin n → σ)
    (cap : ℕ) (R : Finset (Fin n × σ))
    (hr : enumUpTo (sketchMark α H w s t coin) cap x = some R) :
    decodeLevelGram (L := L) α H w s t R =
      recordGram (fun i => bernoulliCoefficient (w (x i))
        (sketchNumerators L α (w ∘ x) (s ∘ x) (t ∘ x) H i) (coin i))
      (fun i => incidence (s (x i)) (t (x i))) := by
  unfold enumUpTo at hr
  split at hr
  · obtain ⟨rfl⟩ := Option.some.inj hr
    unfold decodeLevelGram
    rw [Finset.sum_image (fun i _ j _ h => congrArg Prod.fst h)]
    unfold markedSet recordGram
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sketchMark, sketchNumerators, Function.comp_apply, bernoulliCoefficient]
    by_cases hc : (coin i).val <
      roundedNumerator L α (sketchScore H (w (x i)) (incidence (s (x i)) (t (x i))))
    all_goals simp [hc]
  · simp at hr

private noncomputable def tagProg {R C : Type} (c : C) (p : Prog ι σ R) : Prog ι σ (C × R) := by
  induction p with
  | ret r => exact .ret (c, r)
  | call B q P hP k ih => exact .call B q P hP ih

private theorem tagProg_budget {R C : Type} (c : C) (p : Prog ι σ R) :
    (tagProg c p).budget = p.budget := by
  induction p with
  | ret r => rfl
  | call B q P hP k ih =>
    change q + univ.sup (fun o => (tagProg c (k o)).budget) =
      q + univ.sup (fun o => (k o).budget)
    simp only [ih]

private theorem tagProg_law {R C : Type} [DecidableEq R] [DecidableEq C]
    (c c' : C) (p : Prog ι σ R) (x : ι → σ) (r : R) :
    (tagProg c p).law x (c', r) = if c' = c then p.law x r else 0 := by
  induction p with
  | ret r' =>
    by_cases hc : c' = c <;> simp [tagProg, Prog.law, hc]
  | call B q P hP k ih =>
    change (∑ b, P x b * (tagProg c (k b)).law x (c', r)) =
      if c' = c then (∑ b, P x b * (k b).law x r) else 0
    simp only [ih]
    by_cases hc : c' = c <;> simp [hc]

/-- One actual, fresh-coin, checked enumeration stage. The uniform coin
probability appears explicitly in the law lower bound and soundness applies
even on error branches. All stages have the same hard cap. -/
theorem exists_sketch_level_prog {n L : ℕ} [NeZero L] (φ : Fin n → ι)
    (α : ℝ) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V)
    (cap repeats : ℕ) (hrep : 1 ≤ repeats) :
    ∃ p : Prog ι σ ((Fin n → Fin L) × Option (Finset (Fin n × σ))),
      p.budget ≤ 4 * repeats * enumBudget n cap + cap ∧
      (∀ x coin, (1 - (1 / 2 : ℝ) ^ repeats) / Fintype.card (Fin n → Fin L) ≤
        p.law x (coin, enumUpTo (sketchMark α H w s t coin) cap (x ∘ φ))) ∧
      (∀ x coin R, 0 < p.law x (coin, some R) →
        EnumSound φ (sketchMark α H w s t coin) cap x R) := by
  classical
  let C := Fin n → Fin L
  let R := Option (Finset (Fin n × σ))
  choose q hb hgood hs using fun coin : C =>
    exists_checked_enum_prog φ (sketchMark α H w s t coin) cap repeats hrep
  let p : Prog ι σ (C × R) := publicUniform (fun coin => tagProg coin (q coin))
  have hlaw (x : ι → σ) (coin : C) (y : R) :
      p.law x (coin, y) = (q coin).law x y / Fintype.card C := by
    unfold p
    rw [publicUniform_law]
    simp only [tagProg_law]
    congr 1
    rw [Finset.sum_eq_single coin]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  refine ⟨p, ?_, ?_, ?_⟩
  · change (publicUniform _).budget ≤ _
    rw [publicUniform_budget]
    apply Finset.sup_le
    intro coin _
    rw [tagProg_budget]
    simpa only [Fintype.card_fin] using hb coin
  · intro x coin
    rw [hlaw]
    exact div_le_div_of_nonneg_right (hgood coin x) (Nat.cast_nonneg _)
  · intro x coin R' h
    rw [hlaw] at h
    apply hs coin x R'
    by_contra hno
    have hz := le_antisymm (le_of_not_gt hno) (Prog.law_nonneg x (q coin) (some R'))
    simp [hz] at h

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
