import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedGraph

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The signed test of columns with high predictions

For a graph with row set `A` and column set `B`, fix predictions `d u ≥ T` of the
number of marked row neighbors of each column. Suppose the number of row marks is at
most `r`, and the column degrees are bounded by `D`. A positive input need only have
one marked column with a unique marked row neighbor. On negative inputs assume a bound
`E` on the **sum** of squared prediction errors, and a bound `θ` on the true counts.

The signed certificate then costs at most

    2 p √(a r) + √a + √(r D / (p T²)) + √(9 (b + θ E / T²)),

where `p` is the agreement-mask sampling rate, `a = |A|` and `b = |B|`.
In the five-eighths algorithm one takes `p = 1 / θ` when `θ > 1`.

The two public tests give actual quantum algorithms with fixed query budgets, even on
inputs outside these promises. No check of the true prediction error is used.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Signed

private lemma residual_term {k d T θ : ℝ} (hk : k = 0 ∨ 1 ≤ k) (hθ : 0 ≤ θ)
    (hT : 0 < T) (hd : T ≤ d) (hcap : k ≤ θ) :
    k * (1 - (k - 1) / d) ^ 2 ≤ 9 * (1 + θ / T ^ 2 * (d - k) ^ 2) := by
  rcases hk with rfl | hk
  · rw [zero_mul]
    positivity
  have hd' := hT.trans_le hd
  have hk' : 0 ≤ k := by linarith
  rw [show 1 - (k - 1) / d = (d - k + 1) / d by field_simp; ring,
    div_pow, ← mul_div_assoc]
  by_cases hclose : 4 * (d - k) ^ 2 < 1
  · have hdiff : d - k + 1 ≤ 3 / 2 := by
      nlinarith [sq_nonneg (d - k - 1 / 2)]
    have hlower : 1 / 2 ≤ d - k + 1 := by
      nlinarith [sq_nonneg (d - k + 1 / 2)]
    have hk2 : k ≤ 2 * d := by linarith
    have hd2 : 1 / 2 ≤ d := by linarith
    have hnear : k * (d - k + 1) ^ 2 / d ^ 2 ≤ 9 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (d - k + 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hdiff 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hk', mul_le_mul_of_nonneg_right hd2 hd'.le]
    have hnn : 0 ≤ θ / T ^ 2 * (d - k) ^ 2 := by positivity
    linarith
  · have hsq : (d - k + 1) ^ 2 ≤ 9 * (d - k) ^ 2 := by
      nlinarith [sq_nonneg (d - k - 1 / 2)]
    calc
      _ ≤ θ * (9 * (d - k) ^ 2) / T ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul hcap hsq (sq_nonneg _) hθ)
          (by positivity) (pow_le_pow_left₀ hT.le hd 2)
      _ = 9 * (θ / T ^ 2 * (d - k) ^ 2) := by ring
      _ ≤ _ := by linarith

/-- Convert a squared prediction-error bound to the weighted residual promise. -/
theorem residual_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (d : V → ℝ) (x : V → Bool) {T θ E : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    (hd : ∀ u ∈ B, T ≤ d u)
    (hcap : ∀ u ∈ B, ((markedNbrs G A x u).card : ℝ) ≤ θ)
    (herr : ∑ u ∈ B, (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2 ≤ E) :
    residual G A B d x ≤ 9 * (B.card + θ * E / T ^ 2) := by
  unfold residual
  calc
    _ ≤ ∑ u ∈ B, 9 * (1 + θ / T ^ 2 * (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2) := by
      refine sum_le_sum fun u hu => residual_term ?_ hθ hT (hd u hu) (hcap u hu)
      rcases Nat.eq_zero_or_pos (markedNbrs G A x u).card with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by exact_mod_cast h)
    _ = 9 * (B.card + θ / T ^ 2 *
        ∑ u ∈ B, (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
    _ ≤ 9 * (B.card + θ / T ^ 2 * E) := by gcongr
    _ = _ := by ring

end Signed

/-- Public cost for the signed certificate. -/
noncomputable def signedCost (a b : ℕ) (r D T θ E p : ℝ) : ℝ :=
  2 * p * Real.sqrt (a * r) + Real.sqrt a +
    Real.sqrt (r * D / (p * T ^ 2)) + Real.sqrt (9 * (b + θ * E / T ^ 2))

/-- Fixed budget of the test at error `1/16`. -/
noncomputable def signedTestBudget (a b : ℕ) (r D T θ E p : ℝ) : ℕ :=
  ⌊8192 * (1 + signedCost a b r D T θ E p)⌋₊

namespace Signed

/-- Negative inputs for the public test. -/
def Negative (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (d : V → ℝ)
    (r θ E : ℝ) (x : V → Bool) : Prop :=
  ¬ HasCollision G x ∧ ((markedIn A x).card : ℝ) ≤ r ∧
    (∀ u ∈ B, ((markedNbrs G A x u).card : ℝ) ≤ θ) ∧
    ∑ u ∈ B, (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2 ≤ E

/-- Positive inputs for the public test. -/
def Positive (G : SimpleGraph V) (A B : Finset V) (r : ℝ) (x : V → Bool) : Prop :=
  signedPositive G A B x ∧ ((markedIn A x).card : ℝ) ≤ r

/-- The two-sided certificate, with all predictions fixed by the public transcript. -/
theorem signedFactor (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (d : V → ℝ) {r D T θ E p : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hT : 0 < T)
    (hθ : 0 ≤ θ) (hE : 0 ≤ E) (hp : 0 < p) (hp' : p ≤ 1)
    (hdegree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) (hd : ∀ u ∈ B, T ≤ d u) :
    Factor (fun x : {x // Negative G A B d r θ E x} => x.1)
      (fun y : {y // Positive G A B r y} => y.1) (fun _ _ => 1)
      (signedCost A.card B.card r D T θ E p) := by
  exact factor hp hp' (fun y => hitOfPositive y.2.1) d hr hD hT (by positivity)
    hdegree hd (fun x => x.2.2.1) (fun y => y.2.2) (fun x => x.2.1)
    (fun x => residual_le G A B d x.1 hT hθ hd x.2.2.2.1 x.2.2.2.2)

end Signed

/-- Quantum test for a graph of columns with high predicted neighbor counts.
The predictions need only be accurate on negative inputs. -/
theorem exists_signedTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (d : V → ℝ) {r D T θ E p : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hT : 0 < T)
    (hθ : 0 ≤ θ) (hE : 0 ≤ E) (hp : 0 < p) (hp' : p ≤ 1)
    (hdegree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) (hd : ∀ u ∈ B, T ≤ d u) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (signedTestBudget A.card B.card r D T θ E p) P ∧
      (∀ x, signedPositive G A B x → ((markedIn A x).card : ℝ) ≤ r →
        1 - 1 / 16 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → ((markedIn A x).card : ℝ) ≤ r →
        (∀ u ∈ B, ((markedNbrs G A x u).card : ℝ) ≤ θ) →
        (∑ u ∈ B, (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2) ≤ E →
        1 - 1 / 16 ≤ P x false) := by
  classical
  have h := Signed.signedFactor G A B d hr hD hT hθ hE hp hp' hdegree hd
  obtain ⟨P, hP, hn, hy⟩ := h.realizes (by unfold signedCost; positivity)
  exact ⟨P, hP, fun x hx hxr => hy ⟨x, hx, hxr⟩,
    fun x hx hxr hxt hxe => hn ⟨x, hx, hxr, hxt, hxe⟩⟩

/-- Amplified version with error `2⁻ˢ` at a fixed budget. -/
theorem exists_signedTest_amplified (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (d : V → ℝ) {r D T θ E p : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hT : 0 < T)
    (hθ : 0 ≤ θ) (hE : 0 ≤ E) (hp : 0 < p) (hp' : p ≤ 1)
    (hdegree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) (hd : ∀ u ∈ B, T ≤ d u)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (4 * s * signedTestBudget A.card B.card r D T θ E p) P ∧
      (∀ x, signedPositive G A B x → ((markedIn A x).card : ℝ) ≤ r →
        1 - (1 / 2) ^ s ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → ((markedIn A x).card : ℝ) ≤ r →
        (∀ u ∈ B, ((markedNbrs G A x u).card : ℝ) ≤ θ) →
        (∑ u ∈ B, (d u - ((markedNbrs G A x u).card : ℝ)) ^ 2) ≤ E →
        1 - (1 / 2) ^ s ≤ P x false) := by
  classical
  have h := Signed.signedFactor G A B d hr hD hT hθ hE hp hp' hdegree hd
  obtain ⟨P, hP, hn, hy⟩ := h.realizesAmplified (by unfold signedCost; positivity) hs
  exact ⟨P, hP, fun x hx hxr => hy ⟨x, hx, hxr⟩,
    fun x hx hxr hxt hxe => hn ⟨x, hx, hxr, hxt, hxe⟩⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
