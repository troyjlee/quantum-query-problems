import QuantumQueryComplexity.Quantum.DualAlgorithm
import QuantumQueryComplexity.Quantum.ProductRun

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Rectangular dual certificates for a promise test

A filtered factorization only has to be designed from negative to positive inputs.
The reverse orientation uses the transposed vectors in an orthogonal summand.
This gives the full promise dual, including the zero constraints on same-output pairs.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed

open QuantumQueryComplexity Finset

variable {V X Y : Type} [Fintype V]

/-- A name for the inner product in a finite coordinate space. -/
def dot {K : Type} [Fintype K] (a b : K → ℝ) : ℝ := ∑ k, a k * b k

/-- A filtered factorization of a rectangular matrix on a pair of input domains. -/
def Factor (l : X → V → Bool) (r : Y → V → Bool) (M : X → Y → ℝ) (c : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (u : X → V → K → ℝ) (v : Y → V → K → ℝ),
    (∀ x y, (∑ i, if l x i = r y i then 0 else dot (u x i) (v y i)) = M x y) ∧
    (∀ x, ∑ i, dot (u x i) (u x i) ≤ c) ∧
    (∀ y, ∑ i, dot (v y i) (v y i) ≤ c)

variable {l : X → V → Bool} {r : Y → V → Bool} {M N : X → Y → ℝ} {c d : ℝ}

lemma Factor.congr (h : Factor l r M c) (heq : ∀ x y, M x y = N x y) :
    Factor l r N c := by
  rwa [show N = M from (funext fun x => funext (heq x)).symm]

lemma Factor.add (h : Factor l r M c) (g : Factor l r N d) :
    Factor l r (fun x y => M x y + N x y) (c + d) := by
  obtain ⟨K, _, u, v, h1, h2, h3⟩ := h
  obtain ⟨L, _, u', v', g1, g2, g3⟩ := g
  refine ⟨K ⊕ L, inferInstance, fun x i => Sum.elim (u x i) (u' x i),
    fun y i => Sum.elim (v y i) (v' y i), ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [← h1, ← g1, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : l x i = r y i <;> simp [hi, dot, Fintype.sum_sum_type]
  · intro x
    simpa only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
      using add_le_add (h2 x) (g2 x)
  · intro y
    simpa only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
      using add_le_add (h3 y) (g3 y)

variable {K : Type} [Fintype K]

lemma dot_mul (a b : ℝ) (u v : K → ℝ) :
    dot (fun k => a * u k) (fun k => b * v k) = a * b * dot u v := by
  rw [dot, dot, mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma dot_prod {L : Type} [Fintype L] (u v : K → ℝ) (u' v' : L → ℝ) :
    dot (fun k : K × L => u k.1 * u' k.2) (fun k => v k.1 * v' k.2) =
      dot u v * dot u' v' := by
  simp only [dot, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private lemma vec_zero_of_mass_le_zero (u : V → K → ℝ)
    (h : ∑ i, dot (u i) (u i) ≤ 0) (i : V) (k : K) : u i k = 0 := by
  have h₁ : dot (u i) (u i) ≤ 0 :=
    (single_le_sum (f := fun j => dot (u j) (u j))
      (fun j _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i)).trans h
  have h₂ : u i k * u i k ≤ 0 :=
    (single_le_sum (f := fun j => u i j * u i j)
      (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans h₁
  nlinarith [sq_nonneg (u i k)]

/-- Balance two possibly different squared norm bounds. The zero cases allow empty graphs. -/
lemma Factor.balance (u : X → V → K → ℝ) (v : Y → V → K → ℝ)
    (hf : ∀ x y, (∑ i, if l x i = r y i then 0 else dot (u x i) (v y i)) = M x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, ∑ i, dot (u x i) (u x i) ≤ a)
    (hv : ∀ y, ∑ i, dot (v y i) (v y i) ≤ b) :
    Factor l r M (Real.sqrt (a * b)) := by
  have zero : (∀ x y, M x y = 0) → Factor l r M (Real.sqrt (a * b)) := by
    intro h
    refine ⟨Empty, inferInstance, fun _ _ _ => 0, fun _ _ _ => 0, ?_, ?_, ?_⟩
    · simp [dot, h]
    · intro x
      simp [dot]
    · intro y
      simp [dot]
  rcases ha.eq_or_lt with h | ha
  · apply zero
    intro x y
    rw [← hf]
    have hz := vec_zero_of_mass_le_zero (u x) ((hu x).trans_eq h.symm)
    simp [dot, hz]
  rcases hb.eq_or_lt with h | hb
  · apply zero
    intro x y
    rw [← hf]
    have hz := vec_zero_of_mass_le_zero (v y) ((hv y).trans_eq h.symm)
    simp [dot, hz]
  let s := Real.sqrt (Real.sqrt (a * b) / a)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s * s = Real.sqrt (a * b) / a := Real.mul_self_sqrt (by positivity)
  refine ⟨K, inferInstance, fun x i k => s * u x i k, fun y i k => s⁻¹ * v y i k, ?_, ?_, ?_⟩
  · intro x y
    simpa only [dot_mul, mul_inv_cancel₀ hs.ne', one_mul] using hf x y
  · intro x
    simp only [dot_mul, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hu x) (mul_self_nonneg s)).trans_eq ?_
    rw [hs2, div_mul_cancel₀ _ ha.ne']
  · intro y
    simp only [dot_mul, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hv y) (mul_self_nonneg s⁻¹)).trans_eq ?_
    rw [← mul_inv, hs2, inv_div]
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ a * b by positivity)]

/-- Filter only the coordinates in the intersection of two input-dependent supports. -/
lemma Factor.support [DecidableEq V] (s : X → Finset V) (t : Y → Finset V)
    (u : X → V → K → ℝ) (v : Y → V → K → ℝ)
    (hf : ∀ x y, (∑ i ∈ s x ∩ t y,
      if l x i = r y i then 0 else dot (u x i) (v y i)) = M x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, ∑ i ∈ s x, dot (u x i) (u x i) ≤ a)
    (hv : ∀ y, ∑ i ∈ t y, dot (v y i) (v y i) ≤ b) :
    Factor l r M (Real.sqrt (a * b)) := by
  refine Factor.balance (fun x i k => if i ∈ s x then u x i k else 0)
    (fun y i k => if i ∈ t y then v y i k else 0) ?_ ha hb ?_ ?_
  · intro x y
    rw [← hf x y, ← sum_ite_mem_eq (s x ∩ t y)]
    apply sum_congr rfl
    intro i _
    by_cases hs : i ∈ s x <;> by_cases ht : i ∈ t y <;> simp [dot, hs, ht]
  · intro x
    refine le_trans (le_of_eq ?_) (hu x)
    rw [← sum_ite_mem_eq (s x)]
    apply sum_congr rfl
    intro i _
    by_cases hs : i ∈ s x <;> simp [dot, hs]
  · intro y
    refine le_trans (le_of_eq ?_) (hv y)
    rw [← sum_ite_mem_eq (t y)]
    apply sum_congr rfl
    intro i _
    by_cases ht : i ∈ t y <;> simp [dot, ht]

/-- Swap the two domains and transpose the filtered factorization. -/
lemma Factor.transpose (h : Factor l r M c) :
    Factor r l (fun y x => M x y) c := by
  obtain ⟨K, _, u, v, hf, hu, hv⟩ := h
  refine ⟨K, inferInstance, v, u, ?_, hv, hu⟩
  intro y x
  simpa only [dot, eq_comm, mul_comm] using hf x y

/-- A rectangular factorization of the all-ones matrix gives a full Boolean promise dual. -/
theorem Factor.hasDualOn [Fintype X] [Fintype Y] (h : Factor l r (fun _ _ => 1) c) :
    HasDualOn (Sum.elim l r) (Sum.elim (fun _ => false) (fun _ => true)) c := by
  obtain ⟨K, _, u, v, hf, hu, hv⟩ := h
  let U : X ⊕ Y → V → K ⊕ K → ℝ :=
    Sum.elim (fun x i => Sum.elim (u x i) (fun _ => 0))
      (fun y i => Sum.elim (fun _ => 0) (v y i))
  let W : X ⊕ Y → V → K ⊕ K → ℝ :=
    Sum.elim (fun x i => Sum.elim (fun _ => 0) (u x i))
      (fun y i => Sum.elim (v y i) (fun _ => 0))
  refine ⟨K ⊕ K, inferInstance, ⟨U, W, ?_⟩, ?_⟩
  · rintro (x | y) (x' | y') <;>
      simp only [U, W, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, mul_zero, zero_mul,
        sum_const_zero, add_zero, zero_add, ite_self, ite_true, Bool.false_eq_true,
        Bool.true_eq_false, ite_false]
    · exact hf x y'
    · simpa only [dot, eq_comm, mul_comm] using hf x' y
  · constructor <;> rintro (x | y) <;>
      simp only [U, W, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, zero_mul,
        sum_const_zero, add_zero, zero_add] <;> first | exact hu x | exact hv y

/-- Operational extraction on the original input space. -/
theorem Factor.realizes [DecidableEq V] [Fintype X] [Fintype Y]
    (h : Factor l r (fun _ _ => 1) c) (hc : 0 ≤ c) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) ⌊8192 * (1 + c)⌋₊ P ∧
      (∀ x, 1 - 1 / 16 ≤ P (l x) false) ∧ (∀ y, 1 - 1 / 16 ≤ P (r y) true) := by
  obtain ⟨W, _, _, A, hA⟩ := exists_alg_of_hasDualOn h.hasDualOn hc
  exact ⟨fun x b => A.prob x _ b, ⟨W, inferInstance, inferInstance, A, fun _ _ => rfl⟩,
    fun x => hA (.inl x), fun y => hA (.inr y)⟩

/-- Extraction with exponential error reduction. -/
theorem Factor.realizesAmplified [DecidableEq V] [Fintype X] [Fintype Y]
    (h : Factor l r (fun _ _ => 1) c) (hc : 0 ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (4 * s * ⌊8192 * (1 + c)⌋₊) P ∧
      (∀ x, 1 - (1 / 2) ^ s ≤ P (l x) false) ∧
      (∀ y, 1 - (1 / 2) ^ s ≤ P (r y) true) := by
  obtain ⟨W, _, _, A, hA⟩ := exists_alg_amplify (exists_alg_of_hasDualOn h.hasDualOn hc) hs
  exact ⟨fun x b => A.prob x _ b, ⟨W, inferInstance, inferInstance, A, fun _ _ => rfl⟩,
    fun x => hA (.inl x), fun y => hA (.inr y)⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed
