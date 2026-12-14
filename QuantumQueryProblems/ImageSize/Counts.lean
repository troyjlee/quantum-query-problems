import QuantumQueryProblems.ImageSize.Basic

set_option linter.style.header false

/-! # Position symmetrization for arbitrary image-size profiles

Any family of lists specified by affine multiplicities induces an approximant
of the same degree. The affine formulas need hold only on the valid parameters.
-/

namespace QuantumQueryProblems.ImageSize

open Finset Function Surjectivity.Upper
open QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {N R d : ℕ} {g : ℕ → Bool} {ε : ℝ} {ι : Type} [Fintype ι]

/-- How many coordinates of a count vector are zero. -/
def zeros (a : ι → ℕ) : ℕ := ∑ i, if a i = 0 then 1 else 0

@[simp] theorem zeros_occ (x : Fin N → Fin R) : zeros (occ x) = missing x := by
  simp [zeros, missing]

theorem zeros_sum {κ : Type} [Fintype κ] (a : ι → ℕ) (b : κ → ℕ) :
    zeros (Sum.elim a b) = zeros a + zeros b := by
  unfold zeros
  rw [Fintype.sum_sum_type]
  rfl

private theorem missing_of_freq [DecidableEq ι] (e : ι ≃ Fin R) (x : Fin N → ι)
    (a : ι → ℕ) (h : ∀ i, freq x i = a i) :
    missing (e ∘ x) = zeros a := by
  rw [← zeros_occ]
  unfold zeros
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro i
  have hocc : occ (e ∘ x) (e i) = a i := by
    apply Nat.cast_injective (R := ℝ)
    rw [← h i]
    simp [occ, freq, bit, comp_apply]
  rw [hocc]

/-- A reduction by counts. The active parameters form an arbitrary domain s.
On that domain the counts a have total N and agree with affine functions of v. -/
theorem reduce_counts {J U : Type} (v : J → U → ℝ) (s : U → Prop)
    (a : U → ι → ℕ) (hR : Fintype.card ι = R) (hpos : 0 < R)
    (hs : ∀ x, s x → size (a x) = N)
    (hc : ∀ i, ∃ f, Low v 1 f ∧ ∀ x, s x → f x = (a x i : ℝ))
    (he : 0 ≤ ε) (g : ℕ → Bool) :
    ∃ f, Low v (approxDegree N R g ε) f ∧
      ∀ x, s x → |f x - QuantumQueryComplexity.bit (g (zeros (a x)))| ≤ ε := by
  classical
  let e : ι ≃ Fin R := Fintype.equivOfCardEq (by simp [hR])
  obtain ⟨p, hp, ha⟩ := approxDegree_low N R g he
  have hr (x : U) : ∃ y : Fin N → ι, s x → ∀ i, freq y i = a x i := by
    by_cases hx : s x
    · obtain ⟨y, hy⟩ := realize_counts (a x) (hs x hx)
      exact ⟨y, fun _ => hy⟩
    exact ⟨fun _ => e.symm ⟨0, hpos⟩, fun h => (hx h).elim⟩
  choose y hy using hr
  have hfreq (i : ι) : ∃ f, Low v 1 f ∧ ∀ x, s x → f x = freq (y x) i := by
    obtain ⟨f, hf, hi⟩ := hc i
    exact ⟨f, hf, fun x hx => (hi x hx).trans (hy x hx i).symm⟩
  obtain ⟨f, hf, ef⟩ := avg_low ind v s y (fun x σ => e ∘ y x ∘ σ) hfreq
    (fun j => Or.inr ⟨j.1, e.symm j.2, 0, fun _ _ => by
      simp [ind, bit, e.eq_symm_apply]⟩) hp
  refine ⟨f, hf, fun x hx => ?_⟩
  rw [ef x hx]
  apply average_error
  intro σ
  have hm := missing_of_freq e (y x ∘ σ) (a x)
    (fun i => (freq_comp _ _ _).trans (hy x hx i))
  simpa only [profile, hm] using ha (e ∘ y x ∘ σ)

/-- Attach l singleton labels and t permanently missing labels. -/
def freeze (l t : ℕ) (a : ι → ℕ) : ι ⊕ Fin l ⊕ Fin t → ℕ :=
  Sum.elim a (Sum.elim (fun _ => 1) (fun _ => 0))

@[simp] theorem freeze_zeros (l t : ℕ) (a : ι → ℕ) :
    zeros (freeze l t a) = zeros a + t := by
  rw [freeze, zeros_sum, zeros_sum]
  simp [zeros]

@[simp] theorem freeze_size (l t : ℕ) (a : ι → ℕ) :
    size (freeze l t a) = size a + l := by
  simp [size, freeze, Fintype.sum_sum_type]

/-- The count simplex used by the centered Bernstein argument. One label
absorbs all unassigned positions and is required to have positive count. -/
theorem simplex (N l t : ℕ) (hR : R = Fintype.card ι + (l + t) + 1)
    (he : 0 ≤ ε) (g : ℕ → Bool) :
    ∃ f : (ι → ℕ) → ℝ, Low coord (approxDegree N R g ε) f ∧
      ∀ a, size a + l < N →
        |f a - QuantumQueryComplexity.bit (g (t + zeros a))| ≤ ε := by
  let a := fun x : ι → ℕ => Sum.elim (freeze l t x) (fun _ : Unit => N - (size x + l))
  have hs (x : ι → ℕ) (hx : size x + l < N) : size (a x) = N := by
    simp only [a, size, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simpa [size, freeze, Fintype.sum_sum_type] using Nat.add_sub_of_le hx.le
  have hc (i : (ι ⊕ Fin l ⊕ Fin t) ⊕ Unit) :
      ∃ f, Low coord 1 f ∧ ∀ x, size x + l < N → f x = (a x i : ℝ) := by
    rcases i with ((i | i | i) | i)
    · exact ⟨_, Low.coord _ i, fun _ _ => rfl⟩
    · exact ⟨_, Low.const 1 ((1 : ℕ) : ℝ), fun _ _ => rfl⟩
    · exact ⟨_, Low.const 1 ((0 : ℕ) : ℝ), fun _ _ => rfl⟩
    · have ht := Low.sum (s := univ) (p := coord (ι := ι)) (fun i _ => Low.coord _ i)
      refine ⟨_, (Low.const 1 (N : ℝ)).sub (ht.add (Low.const 1 l)), fun x hx => ?_⟩
      change _ = ((N - (size x + l) : ℕ) : ℝ)
      rw [Nat.cast_sub hx.le]
      simp [size, coord]
  obtain ⟨f, hf, ha⟩ := reduce_counts coord (fun x => size x + l < N) a
    (by simp [hR]) (by omega : 0 < R) hs hc he g
  refine ⟨f, hf, fun x hx => ?_⟩
  have hz : zeros (a x) = t + zeros x := by
    dsimp only [a]
    rw [zeros_sum, freeze_zeros]
    have hp : N - (size x + l) ≠ 0 := by omega
    simp [zeros, hp]
    omega
  simpa only [hz] using ha x hx

end
end QuantumQueryProblems.ImageSize
