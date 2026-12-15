import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split

set_option linter.style.header false

/-!
# The cubic fit on a bipartite graph

The minimizer depends only on the public graph, row cap and gradient estimates.
The bound uses the error on two row sets, each of size at most the row cap.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def prediction (S : Finset V) (u : V) : ℝ := nbrCount G S u

def quadraticGradient (B M : Finset V) (i : V) : ℝ :=
  ∑ u ∈ B, if G.Adj u i then prediction G M u ^ 2 else 0

def cubicObjective (B : Finset V) (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ B, prediction G S u ^ 3 - 3 * ∑ i ∈ S, w i

def weightedError (B M S : Finset V) : ℝ :=
  ∑ u ∈ B, prediction G M u * (prediction G S u - prediction G M u) ^ 2

/-- Accuracy on every small row support. This does not require a uniform
coordinate bound on the gradient error. -/
def GradientGood (A B : Finset V) (r δ : ℝ) (w : V → ℝ) (x : V → Bool) : Prop :=
  ∀ I ⊆ A, (I.card : ℝ) ≤ r →
    ∑ i ∈ I, |w i - quadraticGradient G B (A ∩ marked x) i| ≤ δ

def IsCubicMin (A B : Finset V) (r : ℝ) (w : V → ℝ) (S : Finset V) : Prop :=
  S ⊆ A ∧ (S.card : ℝ) ≤ r ∧
    ∀ M ⊆ A, (M.card : ℝ) ≤ r → cubicObjective G B w S ≤ cubicObjective G B w M

open Classical in
def cubicMin (A B : Finset V) (r : ℝ) (w : V → ℝ) : Finset V :=
  if h : ∃ S, IsCubicMin G A B r w S then h.choose else ∅

theorem cubicMin_spec (A B : Finset V) {r : ℝ} (hr : 0 ≤ r) (w : V → ℝ) :
    IsCubicMin G A B r w (cubicMin G A B r w) := by
  classical
  let F := A.powerset.filter (fun I => (I.card : ℝ) ≤ r)
  have hF (I : Finset V) : I ∈ F ↔ I ⊆ A ∧ (I.card : ℝ) ≤ r := by
    simp [F]
  have h0 : F.Nonempty := ⟨∅,(hF ∅).mpr ⟨empty_subset _, by simpa using hr⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image F (cubicObjective G B w) h0
  have he : ∃ S, IsCubicMin G A B r w S :=
    ⟨S,((hF S).mp hS).1, ((hF S).mp hS).2,fun M hM hc => hmin M ((hF M).mpr ⟨hM,hc⟩)⟩
  rw [cubicMin, dite_eq_left he]
  exact he.choose_spec

theorem prediction_nonneg (M : Finset V) (u : V) : 0 ≤ prediction G M u :=
  Nat.cast_nonneg _

theorem prediction_eq (A B : Finset V) (bip : FiveEighths.Sides G A B)
    (x : V → Bool) {u : V} (hu : u ∈ B) :
    prediction G (A ∩ marked x) u = (nbrCount G (marked x) u : ℝ) := by
  unfold prediction nbrCount
  have h : G.neighborFinset u ⊆ A := fun v hv => bip.col hu (by simpa using hv)
  rw [← inter_assoc, inter_eq_left.mpr h]

theorem sum_quadraticGradient (B M I : Finset V) :
    ∑ i ∈ I, quadraticGradient G B M i =
      ∑ u ∈ B, prediction G I u * prediction G M u ^ 2 := by
  unfold quadraticGradient
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : I.filter (fun i => G.Adj u i) = G.neighborFinset u ∩ I := by
    ext i
    simp [and_comm]
  rw [h]
  rfl

theorem cubic_comparison (B M S : Finset V) (w : V → ℝ)
    (hmin : cubicObjective G B w S ≤ cubicObjective G B w M) :
    2 * weightedError G B M S ≤
      3 * ((∑ i ∈ S, (w i - quadraticGradient G B M i)) -
        ∑ i ∈ M, (w i - quadraticGradient G B M i)) := by
  have h : 2 * weightedError G B M S ≤
      (∑ u ∈ B, prediction G S u ^ 3) - (∑ u ∈ B, prediction G M u ^ 3) -
      3 * ((∑ i ∈ S, quadraticGradient G B M i) - ∑ i ∈ M, quadraticGradient G B M i) := by
    rw [sum_quadraticGradient, sum_quadraticGradient, weightedError,
      ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => ?_
    nlinarith only [mul_nonneg (prediction_nonneg G S u)
      (sq_nonneg (prediction G S u - prediction G M u))]
  unfold cubicObjective at hmin
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith only [h,hmin]

theorem weightedError_le (A B : Finset V) {r δ : ℝ} (hr : 0 ≤ r) (w : V → ℝ)
    (x : V → Bool) (hx : ((A ∩ marked x).card : ℝ) ≤ r)
    (hw : GradientGood G A B r δ w x) :
    weightedError G B (A ∩ marked x) (cubicMin G A B r w) ≤ 3 * δ := by
  have hm := cubicMin_spec G A B hr w
  have he := cubic_comparison G B (A ∩ marked x) _ w
    (hm.2.2 _ inter_subset_left hx)
  have h1 := (abs_sum_le_sum_abs _ _).trans (hw _ hm.1 hm.2.1)
  have h2 := (abs_sum_le_sum_abs _ _).trans (hw _ inter_subset_left hx)
  linarith only [he,(abs_le.mp h1).2,(abs_le.mp h2).1]

/-- A threshold argument avoiding fractional powers in the low-volume estimate. -/
lemma low_term {k z τ : ℝ} (hk : 0 ≤ k) (hz : z ≤ τ) (ht : 0 < τ) :
    k ≤ 2 * τ + k * (z - k) ^ 2 / τ ^ 2 := by
  rcases le_total k (2 * τ) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have h' : τ ^ 2 ≤ (z - k) ^ 2 := by
    rw [← neg_sq (z - k), neg_sub]
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  have h'' : k ≤ k * (z - k) ^ 2 / τ ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left h' hk)
  exact h''.trans (le_add_of_nonneg_left (by positivity))

theorem low_volume {A B : Finset V} (bip : FiveEighths.Sides G A B)
    (x : V → Bool) (S : Finset V) {τ : ℝ} (ht : 0 < τ) :
    (markedVol (isolate G (B \ lowSet G S B τ)) A x : ℝ) ≤
      2 * B.card * τ + weightedError G B (A ∩ marked x) S / τ ^ 2 := by
  apply (bip.vol_low x _).trans
  calc
    _ ≤ ∑ u ∈ lowSet G S B τ, (2 * τ + prediction G (A ∩ marked x) u *
          (prediction G S u - prediction G (A ∩ marked x) u) ^ 2 / τ ^ 2) := by
      refine sum_le_sum fun u hu => ?_
      have h := mem_filter.mp hu
      rw [← prediction_eq G A B bip x h.1]
      exact low_term (prediction_nonneg _ _ _) h.2 ht
    _ ≤ ∑ u ∈ B, (2 * τ + prediction G (A ∩ marked x) u *
          (prediction G S u - prediction G (A ∩ marked x) u) ^ 2 / τ ^ 2) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => ?_
      have := prediction_nonneg G (A ∩ marked x) u
      positivity
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, weightedError]
      ring

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
