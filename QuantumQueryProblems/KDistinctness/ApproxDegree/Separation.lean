import QuantumQueryProblems.KDistinctness.ApproxDegree.Degree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option linter.style.header false

/-! # Separation on a finite list space

Separating the ball of uniform error ε from the low-degree subspace
gives normalized dual witnesses on actual inputs.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Finset

noncomputable section

variable {α J : Type} [Fintype α] {d : ℕ} {ε : ℝ}

def space (v : J → α → ℝ) (d : ℕ) : Submodule ℝ (α → ℝ) where
  carrier := {f | Low v d f}
  add_mem' := fun hf hg => Low.add hf hg
  zero_mem' := Low.const d 0
  smul_mem' := fun r _ hf => Low.scale hf r

theorem finite_dual (v : J → α → ℝ) (f : α → ℝ) (he : 0 ≤ ε)
    (h : ∀ g, Low v d g → ¬∀ x, |g x - f x| ≤ ε) :
    ∃ w : α → ℝ, (∑ x, |w x|) = 1 ∧ ε < ∑ x, w x * f x ∧
      ∀ g, Low v d g → ∑ x, w x * g x = 0 := by
  classical
  let S := space v d
  have hball (g : α → ℝ) : g ∈ Metric.closedBall f ε ↔ ∀ x, |g x - f x| ≤ ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg he]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hd : Disjoint (S : Set (α → ℝ)) (Metric.closedBall f ε) :=
    Set.disjoint_left.mpr fun _ hg hg' => h _ hg ((hball _).mp hg')
  obtain ⟨F, a, b, ha, hab, hb⟩ := geometric_hahn_banach_closed_compact
    S.convex S.closed_of_finiteDimensional (convex_closedBall f ε) (isCompact_closedBall _ _) hd
  have zero (g : α → ℝ) (hg : Low v d g) : F g = 0 := by
    by_contra hne
    have hu := ha _ (S.smul_mem (a / F g) hg)
    rw [F.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hu
    exact lt_irrefl _ hu
  let e (i j : α) : ℝ := if i = j then 1 else 0
  let c (i : α) := F (e i)
  have rep (g : α → ℝ) : ∑ i, c i * g i = F g := by
    have hrep : (∑ i, g i • e i) = g := by
      ext x
      simp [Finset.sum_apply, e]
    conv_rhs => rw [← hrep, map_sum]
    exact sum_congr rfl fun i _ => by rw [F.map_smul, smul_eq_mul, mul_comm]
  let g (x : α) := f x - if 0 ≤ c x then ε else -ε
  have hg : g ∈ Metric.closedBall f ε := by
    rw [hball]
    intro x
    unfold g
    split <;> rw [abs_le] <;> constructor <;> linarith
  let m := ∑ i, |c i|
  have corr : ε * m < ∑ i, c i * f i := by
    have hf : 0 < F g := by
      have hz := ha _ S.zero_mem
      rw [map_zero] at hz
      exact (hz.trans hab).trans (hb g hg)
    rw [← rep] at hf
    rw [← sub_pos, show m = ∑ i, |c i| by rfl, mul_sum, ← sum_sub_distrib]
    convert hf using 1
    apply sum_congr rfl
    intro i _
    unfold g
    split
    next hpos => rw [abs_of_nonneg hpos]; ring
    next hneg => rw [abs_of_neg (lt_of_not_ge hneg)]; ring
  have hm : 0 < m := by
    have hn : 0 ≤ m := sum_nonneg fun _ _ => abs_nonneg _
    by_contra! hle
    have hcz (i : α) : c i = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm ((single_le_sum (f := fun j => |c j|)
        (fun _ _ => abs_nonneg _) (mem_univ i)).trans hle) (abs_nonneg _)
    rw [le_antisymm hle hn] at corr
    simp [hcz] at corr
  refine ⟨fun i => c i / m, ?_, ?_, ?_⟩
  · simp only [abs_div, abs_of_pos hm, ← sum_div]
    exact div_self hm.ne'
  · simp only [div_mul_eq_mul_div, ← sum_div]
    exact (lt_div_iff₀ hm).mpr corr
  · intro g hg'
    simp only [div_mul_eq_mul_div, ← sum_div, rep, zero g hg', zero_div]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
