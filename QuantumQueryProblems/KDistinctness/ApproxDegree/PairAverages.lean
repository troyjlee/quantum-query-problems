import Mathlib.Data.Nat.Choose.Cast
import QuantumQueryProblems.KDistinctness.ApproxDegree.PairLaw
import QuantumQueryProblems.KDistinctness.ApproxDegree.Singleton

set_option linter.style.header false

/-! # Averages on lists with zero or one equal pair

Averaging a test over the permutations of positions and labels preserves
its uniform mean at each fixed pair count. At pair counts zero and one,
the power sums are determined by the pair count alone.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree

open Finset

noncomputable section

variable {N R d t : ℕ}

/-- The number of unordered pairs of distinct positions with the same label. -/
def pairCount (y : Fin N → Fin R) : ℕ :=
  ∑ a, Nat.choose #{i | y i = a} 2

/-- Uniform mean of a list test over the lists with exactly t equal pairs. -/
def meanOnPairs (t : ℕ) (p : (Fin N → Fin R) → ℝ) : ℝ :=
  Internal.average (fun y : {y : Fin N → Fin R // pairCount y = t} => p y)

namespace Internal

def counts (y : Fin N → Fin R) (a : Fin R) := #{i | y i = a}

theorem freq_counts (y : Fin N → Fin R) (a : Fin R) :
    freq y a = (counts y a : ℝ) := by simp [freq, bit, counts]

private theorem counts_sum (y : Fin N → Fin R) :
    ∑ a, (counts y a : ℝ) = N := by
  simp only [← freq_counts, freq]
  rw [sum_comm]
  simp [bit]

private theorem counts_perm (y : Fin N → Fin R)
    (τ : Equiv.Perm (Fin R)) (σ : Equiv.Perm (Fin N)) :
    counts (τ.symm ∘ y ∘ σ) = counts y ∘ τ := by
  ext a
  apply Nat.cast_injective (R := ℝ)
  rw [Function.comp_apply, ← freq_counts, ← freq_counts, ← freq_comp y σ]
  simp [freq, bit, Equiv.symm_apply_eq]

theorem pairCount_zero_iff (y : Fin N → Fin R) :
    pairCount y = 0 ↔ ∀ a, counts y a < 2 := by
  simp [pairCount, counts, Nat.choose_eq_zero_iff]

theorem counts_le_two {y : Fin N → Fin R} (hy : pairCount y ≤ 1) (a : Fin R) :
    counts y a ≤ 2 := by
  have ha : (counts y a).choose 2 ≤ pairCount y :=
    single_le_sum (f := fun i => (counts y i).choose 2) (fun _ _ => Nat.zero_le _) (mem_univ a)
  by_contra! h
  exact (by decide : ¬(3 : ℕ).choose 2 ≤ 1) ((Nat.choose_le_choose 2 h).trans (ha.trans hy))

private theorem counts_power {y : Fin N → Fin R} (hy : pairCount y ≤ 1)
    (j : ℕ) (hj : 0 < j) :
    ∑ a, (counts y a : ℝ) ^ j = N + (pairCount y : ℝ) * (2 ^ j - 2) := by
  have he (u : ℕ) (hu : u ≤ 2) :
      (u : ℝ) ^ j = u + (u.choose 2 : ℝ) * (2 ^ j - 2) := by
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
      norm_num [hj.ne', Nat.choose_two_right]
  change _ = N + ((∑ a, (counts y a).choose 2 : ℕ) : ℝ) * _
  rw [sum_congr rfl (fun i _ => he _ (counts_le_two hy i)), sum_add_distrib, counts_sum,
    ← sum_mul, Nat.cast_sum]

private theorem list_of_counts (m : Fin R → ℕ) (hs : size m = N) :
    ∃ y : Fin N → Fin R, counts y = m := by
  obtain ⟨y, hy⟩ := realize_counts m hs
  refine ⟨y, funext fun a => ?_⟩
  exact Nat.cast_injective (R := ℝ) ((freq_counts y a).symm.trans (hy a))

theorem pairClass_nonempty (hN : 2 ≤ N) (hR : N ≤ R) (ht : t ≤ 1) :
    Nonempty {y : Fin N → Fin R // pairCount y = t} := by
  obtain ⟨m, hm, hs, _⟩ := complete_singletons hR (x := fun _ : Fin 1 => t + 1)
    (by simpa [size] using (show t + 1 ≤ N by omega))
  obtain ⟨y, hc⟩ := list_of_counts m hs
  refine ⟨y, Nat.cast_injective (R := ℝ) ?_⟩
  have h := hm 2 (by decide)
  have hsum := counts_sum y
  rw [hc] at hsum
  change ((∑ a, (counts y a).choose 2 : ℕ) : ℝ) = _
  simp only [hc, Nat.cast_sum, Nat.cast_choose_two, mul_sub, mul_one, ← sq, div_eq_mul_inv]
  rw [← sum_mul, sum_sub_distrib, hsum, h]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> norm_num

private def symmMean (p : (Fin N → Fin R) → ℝ) (y : Fin N → Fin R) :=
  average fun τ : Equiv.Perm (Fin R) =>
    average fun σ : Equiv.Perm (Fin N) => p (τ.symm ∘ y ∘ σ)

private theorem avg_swap {A C : Type} [Fintype A] [Fintype C] (f : A → C → ℝ) :
    average (fun i => average (f i)) = average (fun j => average (fun i => f i j)) := by
  simp only [average, ← mul_sum]
  rw [sum_comm, mul_left_comm]

private theorem avg_const {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  simp [average]

private theorem mean_symm (p : (Fin N → Fin R) → ℝ) (t : ℕ) :
    meanOnPairs t (symmMean p) = meanOnPairs t p := by
  let S := {y : Fin N → Fin R // pairCount y = t}
  have he (τ : Equiv.Perm (Fin R)) (σ : Equiv.Perm (Fin N)) :
      average (fun y : S => p (τ.symm ∘ y.val ∘ σ)) = meanOnPairs t p := by
    let e : S ≃ S := (σ.symm.arrowCongr τ.symm).subtypeEquiv (by
      intro y
      change pairCount y = t ↔ pairCount (τ.symm ∘ y ∘ σ) = t
      have h : pairCount (τ.symm ∘ y ∘ σ) = pairCount y := by
        change (∑ a, (counts (τ.symm ∘ y ∘ σ) a).choose 2) = _
        rw [counts_perm]
        exact Equiv.sum_comp τ (fun a => (counts y a).choose 2)
      rw [h])
    unfold meanOnPairs average
    exact congrArg (_ * ·) (Equiv.sum_comp e (fun y : S => p y))
  have hτ (τ : Equiv.Perm (Fin R)) :
      average (fun y : S => average (fun σ : Equiv.Perm (Fin N) => p (τ.symm ∘ y.val ∘ σ))) =
        meanOnPairs t p := by
    rw [avg_swap]
    simp only [he, avg_const]
  change average (fun y : S => symmMean p y) = _
  unfold symmMean
  rw [avg_swap]
  simp only [hτ, avg_const]

/-- The same count polynomial represents the position average of every list. -/
private theorem position_average {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p) :
    ∃ g, Low coord d g ∧ ∀ y, g (counts y) = average (fun σ : Equiv.Perm (Fin N) => p (y ∘ σ)) := by
  let v (a : Fin R) (y : Fin N → Fin R) := coord a (counts y)
  obtain ⟨f, hf, ef⟩ := avg_low ind v (fun _ => True) id (fun y σ => y ∘ σ)
    (fun a => ⟨_, Low.coord v a, fun y _ => (freq_counts y a).symm⟩)
    (fun ia => Or.inr ⟨ia.1, ia.2, 0, fun y σ => by simp [ind]⟩) hp
  suffices ∃ g, Low coord d g ∧ ∀ y, g (counts y) = f y by
    obtain ⟨g, hg, eg⟩ := this
    exact ⟨g, hg, fun y => (eg y).trans (ef y trivial)⟩
  clear hp ef
  induction hf with
  | const => exact ⟨_, Low.const .., fun _ => rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨q, hq, eq⟩ := ih'
    exact ⟨_, hg.add hq, fun y => by rw [eg, eq]⟩
  | step i _ ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨_, hg.step i, fun y => by rw [eg]⟩

private theorem completed_average (n : ℕ) {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p) :
    ∃ f, Low (coord (ι := Fin n)) d f ∧ ∀ x y, Matches N x (counts y) → f x = symmMean p y := by
  obtain ⟨g, hg, eg⟩ := position_average hp
  obtain ⟨f, hf, ef⟩ := average_singletons N n hg
  refine ⟨f, hf, fun x y h => ?_⟩
  rw [ef x _ h, symmMean]
  congr 1
  ext τ
  have e : counts (τ.symm ∘ y) = counts y ∘ τ := counts_perm y τ 1
  rw [← e, eg]
  rfl

/-- A bound on the original list test transfers to the completed polynomial.
Its endpoint values are the two uniform list averages, with no sign assumption. -/
theorem reduce_pair_means (n : ℕ) (hN : 2 ≤ N) (hR : N ≤ R) {B : ℕ} (hB : 1 ≤ B)
    {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p) {M : ℝ}
    (hb : ∀ y, (∀ a, counts y a ≤ B) → |p y| ≤ M) :
    ∃ f, Low (coord (ι := Fin n)) d f ∧ PairValues f (meanOnPairs 0 p) (meanOnPairs 1 p) ∧
      ∀ x, size x ≤ N → (∀ i, x i ≤ B) → |f x| ≤ M := by
  obtain ⟨f, hf, ef⟩ := completed_average n hp
  have hv (t : ℕ) (ht : t ≤ 1) (x : Fin n → ℕ)
      (hx : ∀ j : ℕ, 0 < j → ∑ i, ((x i : ℝ) ^ j - x i) = t * (2 ^ j - 2)) :
      f x = meanOnPairs t p := by
    have := pairClass_nonempty hN hR ht
    have he (y : {y : Fin N → Fin R // pairCount y = t}) : symmMean p y = f x := by
      refine (ef x y ?_).symm
      intro j hj
      rw [counts_power (y.property.le.trans ht) j hj, y.property, hx j hj]
    rw [← mean_symm, meanOnPairs]
    simp only [he, avg_const]
  refine ⟨f, hf, ⟨fun x hx => hv 0 (by decide) x (by simpa using hx),
    fun x hx => hv 1 le_rfl x (by simpa using hx)⟩, ?_⟩
  intro x hx h
  obtain ⟨m, hm, hs, hc⟩ := complete_singletons hR hx
  obtain ⟨y, he⟩ := list_of_counts m hs
  rw [ef x y (by rwa [he]), symmMean, ← sub_zero (average _)]
  apply average_error
  intro τ
  apply average_error
  intro σ
  rw [sub_zero]
  exact hb _ (by rw [counts_perm, he]; exact fun i => (hc B hB).mpr h (τ i))

end Internal
end
end QuantumQueryProblems.KDistinctness.ApproxDegree
