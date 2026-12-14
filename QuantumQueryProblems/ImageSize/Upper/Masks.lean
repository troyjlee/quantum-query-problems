import QuantumQueryProblems.ImageSize.Upper.Recover
import QuantumQueryProblems.ImageSize.Restrictions

set_option linter.style.header false

/-! # Independent masks of the labels

An approximant for every mask gives approximants to every power of the
geometric node indexed by the number of bad labels. We use this once
with absent labels and once with present labels as the bad set.
-/

namespace QuantumQueryProblems.ImageSize.Upper

open Real Finset Surjectivity.Upper Surjectivity.SmallError
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R d B : ℕ} {ε p : ℝ}

private def chance (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p

private def weight (p : ℝ) (m : Fin R → Bool) : ℝ := ∏ a, chance p (m a)

private theorem mass (p : ℝ) (R : ℕ) : ∑ m : Fin R → Bool, weight p m = 1 := by
  rw [show (∑ m : Fin R → Bool, weight p m) =
      ∏ _a : Fin R, ∑ b, chance p b from
        (Fintype.prod_sum (κ := fun _ : Fin R => Bool) (fun _ b => chance p b)).symm]
  simp [chance]

private theorem weight_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (m : Fin R → Bool) :
    0 ≤ weight p m := by
  apply prod_nonneg
  intro a _
  unfold chance
  split
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

/-- The mask avoids every bad label. -/
def avoids (bad m : Fin R → Bool) : ℝ :=
  if ∀ a, m a = true → bad a = false then 1 else 0

/-- The chance of avoiding all bad labels is the exclusion probability
raised to the number of bad labels. -/
theorem mask_identity (bad : Fin R → Bool) (p : ℝ) :
    ∑ m, weight p m * avoids bad m = p ^ #{a | bad a = true} := by
  let f (a : Fin R) (b : Bool) := chance p b * (if b = true → bad a = false then 1 else 0)
  have he (m : Fin R → Bool) : weight p m * avoids bad m = ∏ a, f a (m a) := by
    simp only [f, prod_mul_distrib, prod_boole, mem_univ, forall_true_left, weight, avoids]
  have hs (a : Fin R) : ∑ b, f a b = if bad a = true then p else 1 := by
    cases ha : bad a <;> simp [f, chance, ha]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : Fin R => Bool) f]
  simp_rw [hs]
  rw [← prod_filter, prod_const]

/-- The common degree and error for all masks are preserved under averaging. -/
theorem mask_powers {α ι : Type} {v : ι → α → ℝ} {s : α → ℕ}
    (bad : α → Fin R → Bool) (hs : ∀ x, #{a | bad x a = true} = s x)
    (h : ∀ m, ∃ f, Low v d f ∧ ∀ x, |f x - avoids (bad x) m| ≤ ε)
    (B j : ℕ) :
    Powers v (fun x => node B (s x)) d j ε := by
  intro k _
  let p := node B k
  choose f hf ha using h
  refine ⟨_, Low.sum (s := univ) (p := fun m x => weight p m * f m x)
    (fun m _ => (hf m).scale _), fun x => ?_⟩
  have he : node B (s x) ^ k = ∑ m, weight p m * avoids (bad x) m := by
    rw [mask_identity, hs, node_pow]
  rw [he, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ m : Fin R → Bool, weight p m * ε)
  · apply sum_le_sum
    intro m _
    have hn : 0 ≤ weight p m := weight_nonneg (node_mem B k) m
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (ha m x) hn
  · rw [← sum_mul, mass, one_mul]

private theorem occurrence_low (a : Fin R) :
    Low ind 1 (fun x : Fin N → Fin R => (occ x a : ℝ)) := by
  have h := Low.sum (v := ind) (s := univ) (p := fun i : Fin N => ind (i, a))
    (fun i _ => Low.coord _ _)
  simpa [occ, ind, bit] using h

private theorem selected_size (m : Fin R → Bool) (x : Fin N → Fin R) :
    ∑ a : {i // m i = true}, occ x a.val ≤ N := by
  rw [← sum_subtype (univ.filter (fun i => m i = true)) (by simp) (occ x)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
    (sum_occ x).le

/-- Require the selected labels. Use a padding symbol in a surjectivity
instance of length N+1, even if the selected set is empty. -/
theorem require_mask (he : 0 ≤ ε)
    (hd : ∀ q ≤ R + 1, Surjectivity.approxDegree (N + 1) q ε ≤ d)
    (m : Fin R → Bool) :
    ∃ f, Low ind d f ∧ ∀ x : Fin N → Fin R,
      |f x - avoids (fun i => decide (occ x i = 0)) m| ≤ ε := by
  let S := {i // m i = true}
  let a := fun (x : Fin N → Fin R) (i : S) => occ x i.val
  obtain ⟨p, hp, ha⟩ := Surjectivity.Lower.count_approximation (ι := S) (N + 1) rfl he
  have hs : Fintype.card S ≤ R := by
    simpa using Fintype.card_subtype_le (fun i => m i = true)
  refine ⟨_, (hp.comp a (fun i => occurrence_low i.val)).mono
    (hd _ (Nat.succ_le_succ hs)), fun x => ?_⟩
  have h := ha (a x) (Nat.lt_succ_of_le (selected_size m x))
  have hiff : (∀ i, 0 < a x i) ↔ ∀ i, m i = true → decide (occ x i = 0) = false := by
    simp [a, S, Subtype.forall, Nat.pos_iff_ne_zero]
  simpa only [Surjectivity.Lower.full_eq, hiff, avoids] using h

/-- Forbid the selected labels. The number of positions using them is
a single linear form, so an approximant on two labels suffices. -/
theorem forbid_mask (he : 0 ≤ ε) (hd : Surjectivity.approxDegree (N + 1) 2 ε ≤ d)
    (m : Fin R → Bool) :
    ∃ f, Low ind d f ∧ ∀ x : Fin N → Fin R,
      |f x - avoids (fun i => decide (occ x i ≠ 0)) m| ≤ ε := by
  let S := {i // m i = true}
  let a := fun (x : Fin N → Fin R) (_ : Unit) => ∑ i : S, occ x i.val
  obtain ⟨p, hp, ha⟩ := Surjectivity.Lower.count_approximation (ι := Unit) (N + 1)
    (show 2 = Fintype.card Unit + 1 by simp) he
  have hc (u : Unit) : Low ind 1 (fun x => coord u (a x)) := by
    simp only [a, coord, Nat.cast_sum]
    exact Low.sum (p := fun (i : S) (x : Fin N → Fin R) => (occ x i.val : ℝ))
      (fun i _ => occurrence_low _)
  refine ⟨_, ((Low.const _ 1).sub (hp.comp a hc)).mono hd, fun x => ?_⟩
  have h := ha (a x) (by simpa [size, a, S] using Nat.lt_succ_of_le (selected_size m x))
  have hiff : (∀ i, m i = true → decide (occ x i ≠ 0) = false) ↔ a x () = 0 := by
    simp [a, S, sum_eq_zero_iff, Subtype.forall]
  simp only [avoids, hiff]
  rw [Surjectivity.Lower.full_eq] at h
  have hunit : (∀ i, 0 < a x i) ↔ 0 < a x () :=
    ⟨fun h => h (), fun h u => by cases u; exact h⟩
  simp only [hunit] at h
  by_cases hz : a x () = 0
  · simp [hz, abs_le] at h ⊢
    constructor <;> linarith
  · have hp' := Nat.pos_of_ne_zero hz
    simp [hz, hp', abs_le] at h ⊢
    constructor <;> linarith

end
end QuantumQueryProblems.ImageSize.Upper
