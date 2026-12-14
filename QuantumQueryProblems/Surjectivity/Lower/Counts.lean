import QuantumQueryProblems.Surjectivity.Basic

set_option linter.style.header false

/-! # From a list approximant to a polynomial on the integer simplex

Keep a single padding label. Its multiplicity is affine in the other counts
whenever they fit. The count polynomial exists on every vector, but its error
is only asserted on the simplex.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset Function QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {ι : Type} [Fintype ι] {N R d : ℕ} {ε : ℝ}

/-- Indicator of a label occurring at least once. -/
def present (t : ℕ) : ℝ := if 0 < t then 1 else 0

/-- All unpadded labels must occur. -/
def full (x : ι → ℕ) : ℝ := ∏ i, present (x i)

/-- The product of the presence indicators tests all labels at once. -/
theorem full_eq (x : ι → ℕ) :
    full x = if ∀ i, 0 < x i then 1 else 0 := by
  simp [full, present, prod_boole]

/-- The all-present indicator takes values in the unit interval. -/
theorem full_mem (x : ι → ℕ) : full x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [full_eq]
  split <;> simp

/-- The all-present test factors over disjoint sets of labels. -/
theorem full_sum {κ : Type} [Fintype κ] (x : ι → ℕ) (y : κ → ℕ) :
    full (Sum.elim x y) = full x * full y := by
  simp [full, Fintype.prod_sum_type]

private theorem surjective_iff_pos {A : Type} [DecidableEq A] (y : Fin N → A) :
    Surjective y ↔ ∀ a, 0 < freq y a := by
  simp [Surjective, freq, bit, sum_boole, card_pos, Finset.Nonempty]

private def padded (N : ℕ) (x : ι → ℕ) : ι ⊕ Unit → ℕ :=
  Sum.elim x (fun _ => N - size x)

private theorem padded_size (x : ι → ℕ) (hx : size x < N) :
    size (padded N x) = N := by
  simp only [size, padded, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simpa [size] using Nat.add_sub_of_le hx.le

private theorem padded_pos (x : ι → ℕ) (hx : size x < N) :
    (∀ j, 0 < padded N x j) ↔ ∀ i, 0 < x i := by
  constructor
  · exact fun h i => h (.inl i)
  · rintro h (i | u)
    · exact h i
    · exact Nat.sub_pos_of_lt hx

/-- The reduction of Section 1 with an arbitrary indexing type for the R-1
unreserved labels. This allows the next stage to use two disjoint count blocks. -/
theorem reduce_counts (hR : R = Fintype.card ι + 1)
    {p : (Fin N → Fin R) → ℝ} (hp : Low ind d p)
    (ha : ∀ y, |p y - QuantumQueryComplexity.bit (surjFun y)| ≤ ε) :
    ∃ f : (ι → ℕ) → ℝ, Low coord d f ∧
      ∀ x, size x < N → |f x - full x| ≤ ε := by
  classical
  let e : (ι ⊕ Unit) ≃ Fin R := Fintype.equivOfCardEq (by simp [hR])
  let q := fun y : Fin N → ι ⊕ Unit => p (e ∘ y)
  have hq : Low ind d q := by
    apply hp.comp (fun y : Fin N → ι ⊕ Unit => e ∘ y)
    intro j
    convert Low.coord (ind (I := Fin N) (A := ι ⊕ Unit)) (j.1, e.symm j.2) using 1
    funext y
    simp [ind, bit, e.eq_symm_apply]
  have hr (x : ι → ℕ) : ∃ y : Fin N → ι ⊕ Unit,
      size x < N → ∀ a, freq y a = padded N x a := by
    by_cases h : size x < N
    · obtain ⟨y, hy⟩ := realize_counts (padded N x) (padded_size x h)
      exact ⟨y, fun _ => hy⟩
    exact ⟨fun _ => Sum.inr (), fun he => (h he).elim⟩
  choose y hy using hr
  have hc (a : ι ⊕ Unit) :
      ∃ g, Low coord 1 g ∧ ∀ x, size x < N → g x = freq (y x) a := by
    cases a with
    | inl i => exact ⟨_, Low.coord _ i, fun x hx => (hy x hx (.inl i)).symm⟩
    | inr u =>
      have ht := Low.sum (s := univ) (p := coord (ι := ι)) (fun i _ => Low.coord _ i)
      refine ⟨_, (Low.const 1 (N : ℝ)).sub ht, ?_⟩
      intro x hx
      rw [hy x hx]
      change _ = ((N - size x : ℕ) : ℝ)
      rw [Nat.cast_sub hx.le]
      simp [size, coord]
  obtain ⟨f, hf, ef⟩ := avg_low ind coord (fun x => size x < N) y
    (fun x σ => y x ∘ σ) hc
    (fun j => Or.inr ⟨j.1, j.2, 0, fun _ _ => by simp [ind]⟩) hq
  refine ⟨f, hf, ?_⟩
  intro x hx
  rw [ef x hx]
  apply average_error
  intro σ
  have hs : Surjective (e ∘ y x ∘ σ) ↔ ∀ i, 0 < x i := by
    rw [Equiv.comp_surjective, surjective_iff_pos, ← padded_pos x hx]
    simp only [freq_comp, hy x hx, Nat.cast_pos]
  have he : QuantumQueryComplexity.bit (surjFun (e ∘ y x ∘ σ)) = full x := by
    simp only [QuantumQueryComplexity.bit, surjFun_eq_true, hs, full_eq]
  simpa only [q, he] using ha (e ∘ y x ∘ σ)

/-- The count reduction starting from the actual minimum degree. -/
theorem count_approximation (N : ℕ) (hR : R = Fintype.card ι + 1) (he : 0 ≤ ε) :
    ∃ f : (ι → ℕ) → ℝ, Low coord (approxDegree N R ε) f ∧
      ∀ x, size x < N → |f x - full x| ≤ ε := by
  obtain ⟨p, hp, ha⟩ := approxDegree_low N R he
  exact reduce_counts hR hp ha

end
end QuantumQueryProblems.Surjectivity.Lower
