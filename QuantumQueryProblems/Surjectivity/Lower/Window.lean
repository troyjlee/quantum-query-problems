import QuantumQueryProblems.Surjectivity.Lower.Laws

set_option linter.style.header false

/-! # Checking the two retention parameters

For small totals the two signs give valid probabilities. For totals that
might overflow, even the smaller deletion probability suffices. At the
mean, the minus branch has zero deletion probability.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {m n N L : ℕ} {t a M c C : ℝ}

/-- Arithmetic conditions on the two sizes, the cutoff and the deletion
parameters. If all totals through L fit, one may take c = 0. -/
structure Window (N n L : ℕ) (t a c : ℝ) : Prop where
  nonneg : 0 ≤ t
  shift : 0 < a
  coeff : 0 ≤ c
  cap : c * (4 * (L + 2 * a)) ≤ 1
  cost : n * c ≤ 16
  space : L + n < N ∨
    (80 + n ≤ N ∧ 8 * a ≤ (N : ℝ) - n ∧
      t * (L + (n : ℝ)) ≤ ((N : ℝ) - n) / 2 ∧ 16 ≤ n * c)

/-- First retention parameter, with the sum of square roots. -/
def plus (a M c : ℝ) (x : Fin m → ℕ) : ℝ :=
  1 - c * (sqrt (size x + a) + sqrt (M + a)) ^ 2

/-- Second retention parameter, with the difference of square roots. -/
def minus (a M c : ℝ) (x : Fin m → ℕ) : ℝ :=
  1 - c * (sqrt (size x + a) - sqrt (M + a)) ^ 2

/-- The minus retention parameter never exceeds one, even above the cutoff. -/
theorem minus_le_one (hc : 0 ≤ c) (x : Fin m → ℕ) : minus a M c x ≤ 1 :=
  sub_le_self _ (mul_nonneg hc (sq_nonneg _))

/-- Uniformly through the cutoff L, both parameters satisfy the alternative
used for the conditional overflow estimate. -/
theorem window_fits (h : Window N n L t a c) (hM : 0 ≤ M) (hMa : M ≤ a) (m : ℕ) :
    FitsPair N n L t (plus (m := m) a M c) (minus a M c) := by
  intro x hx
  let T := size x
  let u := sqrt (T + a)
  let v := sqrt (M + a)
  have ha := h.shift
  have hc := h.coeff
  have hT : (T : ℝ) ≤ L := by exact_mod_cast hx
  have hu : u ^ 2 = T + a := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = M + a := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ u * v := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hbound (w : ℝ) (hw : (u - v) ^ 2 ≤ w ^ 2) (hw' : w ^ 2 ≤ (u + v) ^ 2) :
      Fits N n T t (1 - c * w ^ 2) := by
    constructor
    · have hh : w ^ 2 ≤ 4 * (L + 2 * a) := by
        nlinarith [sq_nonneg (u - v)]
      exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hh hc).trans h.cap),
        sub_le_self _ (mul_nonneg hc (sq_nonneg _))⟩
    by_cases hf : T + n < N
    · exact Or.inl hf
    right
    have hx' : T ≤ L := hx
    obtain ⟨h80, h8, ht, h16⟩ := h.space.resolve_left (by omega)
    have hn : (N : ℝ) ≤ T + (n : ℝ) := by exact_mod_cast le_of_not_gt hf
    have hvu : 2 * v ≤ u := by
      nlinarith [show 0 ≤ u by exact sqrt_nonneg _, show 0 ≤ v by exact sqrt_nonneg _]
    have hlow : (T : ℝ) ≤ 4 * w ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ u - 2 * v by linarith)
        (show 0 ≤ 3 * u - 2 * v by linarith [show 0 ≤ u by exact sqrt_nonneg _])]
    refine ⟨by omega, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hT h.nonneg]
    · linarith [mul_le_mul_of_nonneg_right h16 (sq_nonneg w)]
  have hle : (u - v) ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  exact ⟨hbound _ hle le_rfl, hbound _ le_rfl hle⟩

private theorem minus_cost (ha : 0 < a) (hM : 0 ≤ M) (hcost : n * c ≤ 16)
    (x : Fin m → ℕ) :
    n * (1 - minus a M c x) ≤ 16 / a * ((size x : ℝ) - M) ^ 2 := by
  let u := sqrt (size x + a)
  let v := sqrt (M + a)
  have hu : u ^ 2 = size x + a := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = M + a := Real.sq_sqrt (by positivity)
  have hl : a ≤ (u + v) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ u by exact sqrt_nonneg _)
      (show 0 ≤ v by exact sqrt_nonneg _), Nat.cast_nonneg (α := ℝ) (size x)]
  have he : ((size x : ℝ) - M) ^ 2 = (u + v) ^ 2 * (u - v) ^ 2 := by
    rw [← mul_pow, show (u + v) * (u - v) = (size x : ℝ) - M by nlinarith]
  change n * (1 - (1 - c * (u - v) ^ 2)) ≤ _
  rw [sub_sub_cancel, ← mul_assoc, he]
  apply (mul_le_mul_of_nonneg_right hcost (sq_nonneg _)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-- A bound on the tilted second moment controls the expected number of
deletions under the minus branch. The inequality holds even beyond L. -/
theorem expected_loss {μ : NL} (hp : Positive μ) (hm : μ 1 = 1)
    (hb : μ (tilted t) ≤ C) (h : Window N n L t a c) (hsmall : m * C ≤ a / 640) :
    iid μ m (fun x => n * (1 - minus a (m * mean μ) c x)) ≤ 1 / 40 := by
  have hmean : 0 ≤ mean μ := hp _ (fun i => Nat.cast_nonneg i)
  apply ((iid_pos hp m).mono (minus_cost h.shift (by positivity : 0 ≤ m * mean μ) h.cost)).trans
  rw [escale]
  have ha := h.shift
  apply (mul_le_mul_of_nonneg_left ((iid_variance_le hp hm h.nonneg hb m).trans hsmall)
    (by positivity : 0 ≤ 16 / a)).trans
  exact le_of_eq (by field_simp; ring)

end
end QuantumQueryProblems.Surjectivity.Lower
