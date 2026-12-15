import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketSchedule

set_option linter.style.header false

/-!
# Isolating exceptional rows in one dense bucket

The squared codegree bound for all rows and the mark count on the original
input bound the number of exceptional rows. Every remaining row then meets
the variance promise for sampling from filtered marks.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace Bucket

variable {F : Filter V} {g η θ a : ℝ}

private theorem energy_condition (hp : 128 ≤ P) (hθ : 1 ≤ θ) (hη : 0 < η) :
    (2 * η / θ) ^ 2 * energy η θ P ≤ (energy η θ P / 104) ^ 2 := by
  have hp1 : 1 ≤ P := by linarith
  have he : 4 * 104 ^ 2 ≤ P ^ 430 * θ := calc
    _ ≤ (128 : ℝ) ^ 3 := by norm_num
    _ ≤ P ^ 3 := by gcongr
    _ ≤ P ^ 430 := pow_le_pow_right₀ hp1 (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hθ
  unfold energy
  field_simp
  linarith only [he]

private theorem exceptional_budget (hp : 128 ≤ P) (hθ : 0 < θ)
    (ha : 0 < a) (hs : 0 < s) (hη : 0 < η) :
    marks a s P * (P ^ 10 * η ^ 2 / (s ^ 2 * θ)) ≤ a / P ^ 412 * energy η θ P := by
  have hp1 : 1 ≤ P := by linarith
  unfold marks energy
  field_simp
  exact one_le_pow₀ hp1

theorem Frame.energy_cut (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hen : ∀ i ∈ A, ∑ j ∈ A, rowCodegree H i j ^ 2 ≤
      P ^ 10 * ActiveVolume.tolerance A.card B.card m s t g ^ 2 / (s ^ 2 * (A.card * s / t))) :
    Procedure (sharpEstimateBudget (Fintype.card V) A.card (marks A.card s P)
      ((2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t)) ^ 2 *
        energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P)
      (energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P / 104) ε)
      ε (fun x => ((A ∩ marked x).card : ℝ) ≤ marks A.card s P)
      (fun x (Y : Finset V) => Y ⊆ A ∧ (Y.card : ℝ) ≤ A.card / P ^ 412 ∧ ∀ i ∈ A, i ∉ Y →
        smallEnergy H A x (2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t)) i ≤
          4 * energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P) := by
  have hp := o.pos
  have hη := c.tol_pos
  have hθ := c.theta_pos
  have d := (c.dense.budget c.group).2
  have hcond := energy_condition o.large (d.floor.trans d.mask) hη
  have hE : 0 < energy (ActiveVolume.tolerance A.card B.card m s t g) (A.card * s / t) P := by
    unfold energy
    positivity
  have cut := cut_rows (r := marks A.card s P) H A (by positivity) hE
    (by positivity) hcond o.error hen
  refine cut.weaken (fun _ => id) ?_ le_rfl le_rfl
  rintro x _ Y ⟨hY,hy,hrest⟩
  exact ⟨hY,le_of_mul_le_mul_right (hy.trans
    (exceptional_budget o.large hθ c.dense.ha c.dense.hs hη)) hE,hrest⟩

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
