import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceLocal

set_option linter.style.header false

/-!
# Moments of the independent product estimator

Two independent draws of a random vector give an unbiased estimate of
the squared norm of its mean. Its variance is determined by the within-batch
covariances, with no independence between columns assumed.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset

variable {V Ω : Type} [Fintype Ω]

def avg (p : Ω → ℝ) (f : Ω → ℝ) := ∑ i, p i * f i

def twice (p : Ω → ℝ) (w : Ω × Ω) := p w.1 * p w.2

theorem avg_sum (p : Ω → ℝ) (U : Finset V) (f : V → Ω → ℝ) :
    avg p (fun i => ∑ u ∈ U, f u i) = ∑ u ∈ U, avg p (f u) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

theorem avg_sub (p : Ω → ℝ) (f g : Ω → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_add (p : Ω → ℝ) (f g : Ω → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_const {p : Ω → ℝ} (hp : ∑ i, p i = 1) (a : ℝ) :
    avg p (fun _ => a) = a := by rw [avg,← sum_mul,hp,one_mul]

theorem avg_mul_right (p : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => f i * a) = avg p f * a := by simp [avg,sum_mul,mul_assoc]

theorem avg_mul_left (p : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => a * f i) = a * avg p f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_twice (p : Ω → ℝ) (f g : Ω → ℝ) :
    avg (twice p) (fun i => f i.1 * g i.2) = avg p f * avg p g := by
  rw [avg,Fintype.sum_prod_type,avg,avg,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold twice; ring

theorem twice_mass {p : Ω → ℝ} (hp : ∑ i, p i = 1) : ∑ i, twice p i = 1 := by
  simp [twice,Fintype.sum_prod_type,← mul_sum,hp]

theorem avg_centered_sq {p : Ω → ℝ} (hp : ∑ i, p i = 1) {f : Ω → ℝ} {a : ℝ}
    (h : avg p f = a) :
    avg p (fun i => (f i - a) ^ 2) = avg p (fun i => f i ^ 2) - a ^ 2 := by
  simp_rw [sub_sq]
  rw [avg_add,avg_sub,avg_mul_right,avg_mul_left,h,avg_const hp]
  ring

def batch (U : Finset V) (F : V → Ω → ℝ) (i : Ω × Ω) : ℝ :=
  ∑ u ∈ U, F u i.1 * F u i.2

theorem batch_mean (p : Ω → ℝ) (U : Finset V) {F : V → Ω → ℝ} {f : V → ℝ}
    (hf : ∀ u, avg p (F u) = f u) :
    avg (twice p) (batch U F) = ∑ u ∈ U, f u ^ 2 := by
  unfold batch
  rw [avg_sum (twice p) U (fun u i => F u i.1 * F u i.2)]
  refine sum_congr rfl fun u _ => ?_
  rw [avg_twice,hf,sq]

lemma batch_second (p : Ω → ℝ) (U : Finset V) (F : V → Ω → ℝ) :
    avg (twice p) (fun i => batch U F i ^ 2) =
      ∑ u ∈ U, ∑ v ∈ U, (avg p (fun i => F u i * F v i)) ^ 2 := by
  have h (i : Ω × Ω) : batch U F i ^ 2 =
      ∑ u ∈ U, ∑ v ∈ U, F u i.1 * F v i.1 * (F u i.2 * F v i.2) := by
    rw [batch,sq,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [avg_sum (twice p) U
    (fun u i => ∑ v ∈ U, F u i.1 * F v i.1 * (F u i.2 * F v i.2))]
  refine sum_congr rfl fun u _ => ?_
  rw [avg_sum (twice p) U (fun v i => F u i.1 * F v i.1 * (F u i.2 * F v i.2))]
  refine sum_congr rfl fun v _ => ?_
  rw [avg_twice p (fun i => F u i * F v i) (fun i => F u i * F v i),sq]

theorem batch_variance {p : Ω → ℝ} (hp : ∑ i, p i = 1) (U : Finset V)
    {F : V → Ω → ℝ} {f : V → ℝ} {ρ : ℝ} {s : V → V → ℝ}
    (hf : ∀ u, avg p (F u) = f u)
    (hc : ∀ u v, avg p (fun i => F u i * F v i) = f u * f v + ρ * s u v) :
    avg (twice p) (fun i => (batch U F i - ∑ u ∈ U, f u ^ 2) ^ 2) =
      2 * ρ * form U s f + ρ ^ 2 * (∑ u ∈ U, ∑ v ∈ U, s u v ^ 2) := by
  rw [avg_centered_sq (twice_mass hp) (batch_mean p U hf),batch_second,
    sq (∑ u ∈ U, f u ^ 2),sum_mul_sum,form,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rw [hc]; ring

theorem Local.batch_bound {p : Ω → ℝ} {U : Finset V} {s c : V → V → ℝ}
    {θ M H A B h P Z ρ R : ℝ} {f y : V → ℝ}
    (loc : Local U s c f y θ M H A B h P Z)
    (hp : ∑ i, p i = 1) {F : V → Ω → ℝ}
    (hf : ∀ u, avg p (F u) = f u)
    (hc : ∀ u v, avg p (fun i => F u i * F v i) = f u * f v + ρ * s u v)
    (hr : 0 ≤ ρ) (hR : 1 ≤ R) (hr' : R * ρ ≤ θ) :
    R * avg (twice p) (fun i => (batch U F i - ∑ u ∈ U, f u ^ 2) ^ 2) ≤
      100 * P * (h * (h + ∑ u ∈ U, y u ^ 2)) +
        4 * globalPart U c θ A B (split θ M h) y := by
  rw [batch_variance hp U hf hc]
  refine le_trans ?_ (loc.variance_bound hr hR hr')
  gcongr
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) (loc.pos u v)

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
