import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceForm

set_option linter.style.header false

/-!
# The two terms in the local variance

One graph-wide error term is kept separate. All remaining terms are
bounded in terms of the local preliminary squared error.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset

variable {V : Type} {U : Finset V} {s c : V → V → ℝ} {θ M H A B h P L Z : ℝ}

/-- The overlap matrix is a Gram matrix. -/
def Positive (U : Finset V) (s : V → V → ℝ) : Prop :=
  ∀ f, 0 ≤ form U s f

theorem positive_gram {I : Type} (U : Finset V) (J : Finset I) (X : I → V → ℝ) :
    Positive U (fun u v => ∑ j ∈ J, X j u * X j v) := by
  intro f
  have he : form U (fun u v => ∑ j ∈ J, X j u * X j v) f =
      ∑ j ∈ J, (∑ u ∈ U, X j u * f u) ^ 2 := by
    simp only [form,sum_mul]
    conv_rhs =>
      enter [2,j]
      rw [sq, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => by ring
  rw [he]
  positivity

lemma form_center {f y : V → ℝ} (pos : ∀ u v, 0 ≤ s u v) (psd : Positive U s)
    (mass : ∑ u ∈ U, ∑ v ∈ U, s u v ≤ 5 * M) (hf : ∀ u ∈ U, |f u| ≤ 2 * Z + y u) :
    form U s (fun u => |f u|) ≤ 40 * Z ^ 2 * M + 2 * form U s y := by
  have first : form U s (fun u => |f u|) ≤ form U s (fun u => 2 * Z + y u) := by
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf _ hu) (hf _ hv) (abs_nonneg _) ((abs_nonneg _).trans (hf _ hu)))
        (pos _ _)
  have second : form U s (fun u => 2 * Z + y u) + form U s (fun u => 2 * Z - y u) =
      8 * Z ^ 2 * (∑ u ∈ U, ∑ v ∈ U, s u v) + 2 * form U s y := by
    unfold form
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  linarith only [first,second,psd (fun u => 2 * Z - y u),
    mul_le_mul_of_nonneg_left mass (sq_nonneg Z)]

lemma squares_bound {y : V → ℝ} (hl : 0 < L) (hz : 0 ≤ Z)
    (pos : ∀ u v, 0 ≤ s u v) (hs : ∀ u v, s u v ≤ c u v)
    (mass : ∑ u ∈ U, ∑ v ∈ U, s u v ≤ 5 * M)
    (hy : ∀ u ∈ U, ∀ v ∈ U, s u v ≤ Z + y u) :
    ∑ u ∈ U, ∑ v ∈ U, s u v ^ 2 ≤
      (L + 2 * Z) * (5 * M) + 4 * pairs U c L y := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left mass
    (by positivity : 0 ≤ L + 2 * Z)) le_rfl)
  rw [pairs, mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  split
  · rcases le_total (s u v) (2 * Z) with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left h (pos u v),sq_nonneg (y u),
        mul_nonneg hl.le (pos u v)]
    · have hx : s u v ≤ 2 * y u := by linarith [hy u hu v hv]
      have hb := pow_le_pow_left₀ (pos u v) hx 2
      linarith only [mul_nonneg (show 0 ≤ L + 2 * Z by positivity) (pos u v),hb]
  next h =>
    have hx := (hs u v).trans (le_of_not_ge h)
    linarith only [mul_le_mul_of_nonneg_right hx (pos u v),mul_nonneg hz (pos u v)]

/-- All the per-row hypotheses. The same residual y is used for both the
centered estimate and the uncentered estimate after further row deletions. -/
structure Local (U : Finset V) (s c : V → V → ℝ) (f y : V → ℝ)
    (θ M H A B h P Z : ℝ) : Prop where
  scales : Bounds θ M H A B h
  hp : 1 ≤ P
  hz : 0 ≤ Z
  hz1 : Z ≤ P * H
  hz2 : Z ^ 2 ≤ P * H ^ 2
  pos : ∀ u v, 0 ≤ s u v
  sym : ∀ u v, s u v = s v u
  csym : ∀ u v, c u v = c v u
  hs : ∀ u v, s u v ≤ c u v
  psd : Positive U s
  mass : ∑ u ∈ U, ∑ v ∈ U, s u v ≤ 5 * M
  t : Tail U c (split θ M h) P A B
  hf : ∀ u ∈ U, |f u| ≤ 2 * Z + y u
  hy : ∀ u ∈ U, ∀ v ∈ U, s u v ≤ Z + y u

namespace Local

variable {f y : V → ℝ} (loc : Local U s c f y θ M H A B h P Z)
include loc

theorem first :
    θ * form U s (fun u => |f u|) ≤
      40 * P * h ^ 2 + 10 * P * h * ∑ u ∈ U, y u ^ 2 := by
  have hθ := loc.scales.θ_pos
  have hM := loc.scales.M_pos
  have hP := loc.hp
  have h₁ := form_center loc.pos loc.psd loc.mass loc.hf
  have h₂ := loc.scales.form_bound loc.hp loc.t loc.sym loc.csym loc.pos loc.hs loc.mass y
  have h₃ : θ * Z ^ 2 * M ≤ P * h ^ 2 := by
    calc
      _ ≤ θ * (P * H ^ 2) * M := by gcongr; exact loc.hz2
      _ = P * (θ * H ^ 2 * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left loc.scales.low_pair (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ hθ.le,h₂,h₃]

theorem second :
    θ ^ 2 * (∑ u ∈ U, ∑ v ∈ U, s u v ^ 2) ≤
      15 * P * h ^ 2 + 4 * P * h * (∑ u ∈ U, y u ^ 2) +
      4 * globalPart U c θ A B (split θ M h) y := by
  have hM := loc.scales.M_pos
  have hP := loc.hp
  have h₁ := squares_bound loc.scales.split_pos loc.hz loc.pos loc.hs loc.mass loc.hy
  have h₂ := loc.scales.local_part (by positivity : 0 ≤ P) (by positivity)
    (loc.t.count y)
  have h₃ : θ ^ 2 * Z * M ≤ P * h ^ 2 := by
    calc
      _ ≤ θ ^ 2 * (P * H) * M := by gcongr; exact loc.hz1
      _ = P * (θ ^ 2 * H * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left loc.scales.hm (by positivity)
  unfold globalPart
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg θ),h₂,h₃,loc.scales.split_eq,
    le_mul_of_one_le_left (sq_nonneg h) hP]

/-- Deterministic bound for the variance of the product of independent estimates.
The parameter ρ is the inverse sample rate minus one. -/
theorem variance_bound {ρ R : ℝ} (hr : 0 ≤ ρ) (hR : 1 ≤ R) (hr' : R * ρ ≤ θ) :
    R * (2 * ρ * form U s (fun u => |f u|) +
      ρ ^ 2 * (∑ u ∈ U, ∑ v ∈ U, s u v ^ 2)) ≤
      100 * P * (h * (h + ∑ u ∈ U, y u ^ 2)) + 4 * globalPart U c θ A B (split θ M h) y := by
  have h1 := mul_le_mul_of_nonneg_right hr' (loc.psd (fun u => |f u|))
  have h2 : R * ρ ^ 2 ≤ θ ^ 2 := by
    calc
      _ ≤ R ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right
        (le_self_pow₀ hR (by decide)) (sq_nonneg _)
      _ = (R * ρ) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr' 2
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ ∑ u ∈ U, ∑ v ∈ U, s u v ^ 2)
  have hp := loc.hp
  have hh := loc.scales.h_pos
  linarith only [h1,h3,loc.first,loc.second,
    show 0 ≤ P * h ^ 2 by positivity,
    show 0 ≤ P * h * ∑ u ∈ U, y u ^ 2 by positivity]

end Local

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
