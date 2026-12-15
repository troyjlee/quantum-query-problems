import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedGraph

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Substituting local predicates into the signed dual

For each virtual bit we telescope over the first physical disagreement on its
public list. Orthogonal Boolean coordinates remove the contribution of pairs
that agree on the virtual bit. Only the three terms charged to rows need this
substitution. A column term may be charged to the original oracle directly.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ActiveVolume

open QuantumQueryComplexity Finset FiveEighths FiveEighths.Signed

variable {V X Y : Type} [Fintype V] [DecidableEq V]

/-- The bit at i can be determined from at most B physical bits, chosen publicly. -/
structure Local (F : (V → Bool) → V → Bool) (B : ℝ) where
  support : V → Finset V
  small : ∀ i, ((support i).card : ℝ) ≤ B
  apply_eq : ∀ i x y, (∀ j ∈ support i, x j = y j) → F x i = F y i

noncomputable section

private def dir (b : Bool) (a : Bool) : ℝ := if a = b then 1 else 0

private lemma dir_dot (b c : Bool) : dot (dir b) (dir c) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [dot, dir]

private def tag (S : Finset V) (before : V → Finset V) (x : V → Bool) (b : Bool)
    (j : V) (k : (V → Option Bool) × Bool) : ℝ :=
  if j ∈ S then vec 1 (before j) x k.1 * dir b k.2 else 0

private lemma tag_dot (S : Finset V) (before : V → Finset V) (x y : V → Bool)
    (b c : Bool) (j : V) :
    dot (tag S before x b j) (tag S before y c j) =
      if j ∈ S then mask 1 (before j) x y * (if b = c then 1 else 0) else 0 := by
  by_cases hj : j ∈ S
  · unfold tag
    simp only [ite_eq_left hj, dot_prod, dir_dot, vec_dot zero_lt_one le_rfl]
  · simp [tag, dot, hj]

private lemma tag_mass (S : Finset V) (before : V → Finset V) (x : V → Bool) (b : Bool) :
    ∑ j, dot (tag S before x b j) (tag S before x b j) = (S.card : ℝ) := by
  simp [tag_dot, mask]

variable {F : (V → Bool) → V → Bool} {B : ℝ}

private lemma tag_cross (d : Local F B) (i : V) (before : V → Finset V)
    (hb : ∀ f : V → ℝ, ∑ j ∈ d.support i, (1 - f j) * ∏ k ∈ before j, f k =
        1 - ∏ j ∈ d.support i, f j)
    (x y : V → Bool) :
    (∑ j, if x j = y j then 0 else
      dot (tag (d.support i) before x (F x i) j) (tag (d.support i) before y (!(F y i)) j)) =
        if F x i = F y i then 0 else 1 := by
  by_cases h : F x i = F y i
  · simp [tag_dot, h]
  have h' : F x i = !(F y i) := by revert h; cases F x i <;> cases F y i <;> simp
  have hx : ∃ j ∈ d.support i, x j ≠ y j := by
    by_contra! e
    exact h (d.apply_eq i x y e)
  obtain ⟨j, hj, hne⟩ := hx
  let f : V → ℝ := fun k => if x k = y k then 1 else 0
  have hp : ∏ j ∈ d.support i, f j = 0 := prod_eq_zero hj (by simp [f, hne])
  rw [ite_eq_right h]
  have e := hb f
  rw [hp, sub_zero] at e
  refine Eq.trans ?_ e
  rw [← sum_ite_mem_eq (d.support i)]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : x k = y k <;> simp [tag_dot, hk, h', mask, f]

variable {K : Type} [Fintype K]

private def liftVec (d : Local F B) (before : V → V → Finset V) (x z : V → Bool)
    (u : V → K → ℝ) (j : V) (k : V × K × (V → Option Bool) × Bool) : ℝ :=
  u k.1 k.2.1 * tag (d.support k.1) (before k.1) x (z k.1) j k.2.2

private lemma lift_dot (d : Local F B) (before : V → V → Finset V) (x y z w : V → Bool)
    (u v : V → K → ℝ) (j : V) :
    dot (liftVec d before x z u j) (liftVec d before y w v j) =
    ∑ i, dot (u i) (v i) * dot (tag (d.support i) (before i) x (z i) j)
      (tag (d.support i) (before i) y (w i) j) := by
  rw [dot, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => dot_prod (u i) (v i)
    (tag (d.support i) (before i) x (z i) j) (tag (d.support i) (before i) y (w i) j)

private lemma lift_mass (d : Local F B) (hB : 0 ≤ B) (before : V → V → Finset V)
    (x z : V → Bool) (u : V → K → ℝ) {c : ℝ} (h : ∑ i, dot (u i) (u i) ≤ c) :
    ∑ j, dot (liftVec d before x z u j) (liftVec d before x z u j) ≤ B * c := by
  simp only [lift_dot]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hB)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, tag_mass, mul_comm]
  exact mul_le_mul_of_nonneg_right (d.small i) (sum_nonneg fun _ _ => mul_self_nonneg _)

/-- A public list of B queries per virtual bit multiplies factor costs by B. -/
theorem Local.substitute (d : Local F B) (hB : 0 ≤ B)
    {l : X → V → Bool} {r : Y → V → Bool} {M : X → Y → ℝ} {c : ℝ}
    (h : Factor (fun x => F (l x)) (fun y => F (r y)) M c) :
    Factor l r M (B * c) := by
  obtain ⟨K, _, u, v, h₁, h₂, h₃⟩ := h
  choose before hb using fun i => exists_before (d.support i)
  refine ⟨V × K × (V → Option Bool) × Bool, inferInstance,
    fun x => liftVec d before (l x) (F (l x)) (u x),
    fun y => liftVec d before (r y) (fun i => !(F (r y) i)) (v y), ?_,
    fun x => lift_mass d hB _ _ _ _ (h₂ x), fun y => lift_mass d hB _ _ _ _ (h₃ y)⟩
  intro x y
  dsimp only
  have dis (a : Prop) [Decidable a] (w : V → ℝ) :
      (if a then 0 else ∑ i, w i) = ∑ i, if a then 0 else w i := by
    by_cases ha : a <;> simp [ha]
  simp only [lift_dot, dis]
  rw [sum_comm, ← h₁]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (dot (u x i) (v y i) * ·) (tag_cross d i _ (hb i) (l x) (r y))
  simpa only [mul_sum, mul_ite, mul_zero, mul_one] using e


/-- The column contribution is unchanged, including when B is large. -/
theorem Local.factor (e : Local F B) (hB : 0 ≤ B)
    {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}
    (fixed : ∀ x, ∀ i ∈ C, x i = F x i)
    {l : X → V → Bool} {r : Y → V → Bool} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (w : ∀ y, Hit G A C (F (r y))) (d : V → ℝ) {R D T L : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hT : 0 < T) (hL : 0 ≤ L)
    (hdegree : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) (hd : ∀ u ∈ C, T ≤ d u)
    (hl : ∀ x, ((markedIn A (F (l x))).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (F (r y))).card : ℝ) ≤ R)
    (hneg : ∀ x, ¬ HasCollision G (F (l x)))
    (hres : ∀ x, residual G A C d (F (l x)) ≤ L) :
    Factor l r (fun _ _ => 1)
      (B * (2 * p * Real.sqrt (A.card * R) + Real.sqrt A.card +
        Real.sqrt (R * D / (p * T ^ 2))) + Real.sqrt L) := by
  have h₀ := complement_factor hp hp' A (fun x => F (l x)) (fun y => F (r y)) hR hl hr
  have h₁ := row_factor hp hp' (fun x => F (l x)) w
  have h₂ := neighbor_factor (l := fun x => F (l x)) hp hp' w d hR hD hT hdegree hd hl
  have h₃ := column_factor l r (l := fun x => F (l x)) (r := fun y => F (r y))
    (fun x => fixed (l x)) (fun y => fixed (r y)) hp hp' w d hL hneg hres
  refine ((e.substitute hB (l := l) (r := r) ((h₀.add h₁).add h₂)).add h₃).congr
    fun x y => ?_
  by_cases h : F (l x) (w y).row = true
  · simp only [ite_eq_left h]
    ring
  · simp [h]

end

end QuantumQueryProblems.GraphCollision.Upper.ActiveVolume
