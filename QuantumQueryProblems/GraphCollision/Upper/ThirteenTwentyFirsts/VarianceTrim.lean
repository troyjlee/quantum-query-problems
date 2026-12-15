import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceGraph
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicBudget

set_option linter.style.header false

/-!
# Row removal and total error on small supports

The exceptional sets are selected using the centered estimate alone.
Cauchy–Schwarz then gives a single bound valid for all possible supports.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset

variable {V : Type}

/-- Coordinate error scale, used in both rounds. -/
def proxy (h U W : ℝ) := h + U + Real.sqrt W

def badRows (A : Finset V) (h : ℝ) (est : V → ℝ) := A.filter fun i => 2 * h < est i

/-- The first fit need only control two global sums. -/
structure Control (A : Finset V) (U W : V → ℝ) (a r h E : ℝ) : Prop where
  hu : ∀ i ∈ A, 0 ≤ U i
  hw : ∀ i ∈ A, 0 ≤ W i
  ha : (A.card : ℝ) ≤ a
  hr : 0 ≤ r
  hh : 0 < h
  he : 1 ≤ E
  hr' : r ≤ a * E
  su : ∑ i ∈ A, U i ≤ a * h / E
  sw : ∑ i ∈ A, W i ≤ r * h ^ 2 / E

variable {A I : Finset V} {U W est : V → ℝ} {a r h E F : ℝ}

namespace Control

variable (ctl : Control A U W a r h E)
include ctl

theorem sum_sqrt (hi : I ⊆ A) :
    (∑ i ∈ I, Real.sqrt (W i)) ^ 2 ≤ I.card * (r * h ^ 2 / E) := by
  have cs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => Real.sqrt (W i))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_congr rfl (fun i hi' => Real.sq_sqrt (ctl.hw i (hi hi')))]
  exact (sum_le_sum_of_subset_of_nonneg hi (fun i hai _ => ctl.hw i hai)).trans ctl.sw

theorem sum_sqrt_all :
    ∑ i ∈ A, Real.sqrt (W i) ≤ a * h := by
  have ha := (Nat.cast_nonneg A.card).trans ctl.ha
  have hh := ctl.hh
  have he := ctl.he
  have hr := ctl.hr
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ A.card * (r * h ^ 2 / E) := ctl.sum_sqrt (Subset.refl _)
    _ ≤ a * (a * E * h ^ 2 / E) := by
      have := ctl.ha
      have := ctl.hr'
      gcongr
    _ = _ := by field_simp

theorem sum_sqrt_small (hi : I ⊆ A) (hir : (I.card : ℝ) ≤ r) :
    ∑ i ∈ I, Real.sqrt (W i) ≤ r * h := by
  have hh := ctl.hh
  have he := ctl.he
  have hr := ctl.hr
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ I.card * (r * h ^ 2 / E) := ctl.sum_sqrt hi
    _ ≤ r * (r * h ^ 2) := mul_le_mul hir (div_le_self (by positivity) he)
      (by positivity) hr
    _ = _ := by ring

theorem proxy_sum :
    ∑ i ∈ A, proxy h (U i) (W i) ≤ 3 * (a * h) := by
  have h1 := mul_le_mul_of_nonneg_right ctl.ha ctl.hh.le
  have h2 := ctl.su.trans (div_le_self
    (mul_nonneg ((Nat.cast_nonneg A.card).trans ctl.ha) ctl.hh.le) ctl.he)
  simp only [proxy,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h1,h2,ctl.sum_sqrt_all]

theorem count_bad (hf : 4 * E ≤ F)
    (herr : ∀ i ∈ A, F * |est i - U i| ≤ proxy h (U i) (W i)) :
    ((badRows A h est).card : ℝ) ≤ a / E := by
  let X := badRows A h est
  have hx : X ⊆ A := filter_subset _ _
  have hh := ctl.hh
  have he := ctl.he
  have hf' : 0 < F := by linarith
  have ha := (Nat.cast_nonneg A.card).trans ctl.ha
  have h1 : (X.card : ℝ) * (2 * h) ≤ ∑ i ∈ X, (U i + proxy h (U i) (W i) / F) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    have h2 := (mem_filter.mp hi).2
    have he' : |est i - U i| ≤ proxy h (U i) (W i) / F :=
      (le_div_iff₀ hf').mpr (by rw [mul_comm]; exact herr i (hx hi))
    linarith only [h2, (abs_le.mp he').2]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * h)
  calc
    _ ≤ ∑ i ∈ X, (U i + proxy h (U i) (W i) / F) := h1
    _ ≤ ∑ i ∈ A, (U i + proxy h (U i) (W i) / F) := by
      refine sum_le_sum_of_subset_of_nonneg hx fun i hi _ => ?_
      have := ctl.hu i hi
      unfold proxy
      positivity
    _ ≤ a * h / E + 3 * (a * h) / (4 * E) := by
      rw [sum_add_distrib,← sum_div]
      exact add_le_add ctl.su (div_le_div₀ (by positivity) ctl.proxy_sum (by positivity) hf)
    _ ≤ _ := by field_simp; nlinarith

theorem proxy_after_cut (hf : 4 * E ≤ F)
    (herr : ∀ i ∈ A, F * |est i - U i| ≤ proxy h (U i) (W i))
    (hi : I ⊆ A) (hir : (I.card : ℝ) ≤ r)
    (hkeep : ∀ i ∈ I, est i ≤ 2 * h) :
    ∑ i ∈ I, proxy h (U i) (W i) ≤ 7 * (r * h) := by
  have hbound (i : V) (hmem : i ∈ I) : U i ≤ 4 * h + Real.sqrt (W i) := by
    have hc := herr i (hi hmem)
    have h4 : 4 ≤ F := by linarith [ctl.he]
    have hd := mul_le_mul_of_nonneg_right h4 (abs_nonneg (est i - U i))
    unfold proxy at hc
    linarith only [hc,hd,hkeep i hmem,neg_le_abs (est i - U i),
      ctl.hh,Real.sqrt_nonneg (W i)]
  have h1 := sum_le_sum hbound
  simp only [proxy,sum_add_distrib,sum_const,nsmul_eq_mul] at h1 ⊢
  linarith only [h1,ctl.sum_sqrt_small hi hir,mul_le_mul_of_nonneg_right hir ctl.hh.le]

end Control

variable [Fintype V] [DecidableEq V]

theorem gradient_good {G : SimpleGraph V} [DecidableRel G.Adj] {A' B : Finset V}
    {x : V → Bool} {w : V → ℝ}
    (ctl : Control A U W a r h E) (hf : 4 * E ≤ F)
    (herr : ∀ i ∈ A, F * |est i - U i| ≤ proxy h (U i) (W i))
    (ha' : A' ⊆ A) (hkeep : ∀ i ∈ A', est i ≤ 2 * h)
    (herr' : ∀ i ∈ A', F * |w i - quadraticGradient G B (A' ∩ marked x) i| ≤
      proxy h (U i) (W i)) :
    GradientGood G A' B r (7 * (r * h) / F) w x := by
  intro I hi hir
  have hf' : 0 < F := by linarith [ctl.he]
  rw [le_div_iff₀ hf',mul_comm,mul_sum]
  exact (sum_le_sum fun i hmem => herr' i (hi hmem)).trans
    (ctl.proxy_after_cut hf herr (hi.trans ha') hir (fun i hmem => hkeep i (hi hmem)))

theorem scaled_gradient {b m s t P : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {w : V → ℝ} {x : V → Bool}
    (hp : 1 ≤ P) (hf : 7 * P ^ 41 ≤ F)
    (hh : 0 ≤ cubicTolerance a b m s t) (ha : 0 ≤ a)
    (hw : GradientGood G A B (rowCap a s P) (7 * (rowCap a s P * cubicTolerance a b m s t) / F)
      w x) :
    GradientGood G A B (rowCap a s P) (gradientTolerance a b m s t P) w x := by
  intro I hi hir
  refine (hw I hi hir).trans ?_
  unfold gradientTolerance rowCap
  calc
    _ ≤ 7 * (P * (a * s ^ 2) * cubicTolerance a b m s t) / (7 * P ^ 41) := by gcongr
    _ = _ := by field_simp

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
