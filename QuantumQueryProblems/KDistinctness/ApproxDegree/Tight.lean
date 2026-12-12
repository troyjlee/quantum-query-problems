import QuantumQueryProblems.KDistinctness.ApproxDegree.Lower
import QuantumQueryProblems.KDistinctness.Upper.Restriction
import QuantumQueryComplexity.Quantum.AlphabetPolynomialMethod
import QuantumQueryComplexity.Quantum.Plurality

set_option linter.style.header false

/-! # Tight approximate degree of unrestricted k-distinctness

The total decision algorithm from QuantumQueryProblems approximates a Boolean
function that is true on collisions. Our signed target takes the value −1 there.
Amplifying before the affine change of output gives any fixed positive error.
Both bounds use the same real polynomials in the full-value indicators.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree

open Internal QuantumQueryComplexity QuantumQueryProblems.KDistinctness.Upper

noncomputable section

variable {N R k s : ℕ} {ε : ℝ}

/-- The one-hot inputs to the polynomial method are precisely our indicator vectors. -/
theorem eval_ind_oneHot (p : MvPolynomial (Fin N × Fin R) ℝ) (x : Fin N → Fin R) :
    MvPolynomial.eval (fun j => ind j x) p = evalBool p (oneHot x) := by
  simp [evalBool, oneHot, QuantumQueryComplexity.bit, ind, Internal.bit]

/-- The Boolean target is true exactly on the negative side of the signed target. -/
theorem signK_kdFun (hk : 1 ≤ k) (x : Fin N → Fin R) :
    signK k x = 1 - 2 * QuantumQueryComplexity.bit (kdFun k x) := by
  rw [signK_eq]
  cases hx : kdFun k x with
  | false =>
    rw [ite_eq_left (card_filter_lt_of_kdFun_eq_false hx)]
    simp
  | true =>
    obtain ⟨i, hi⟩ := exists_le_card_of_kdFun_eq_true hk hx
    rw [ite_eq_right (fun h => hi.not_gt (h (x i)))]
    norm_num

/-- Translating a one-hot polynomial for the collision bit to the signed convention
doubles the error and never increases the degree. -/
theorem signed_of_oneHot (hk : 1 ≤ k) {p : MvPolynomial (Fin N × Fin R) ℝ}
    (ha : OneHotApproximatesOn p id (kdFun k) ε) :
    (1 - MvPolynomial.C 2 * p).totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => ind j x) (1 - MvPolynomial.C 2 * p) - signK k x| ≤ 2 * ε := by
  constructor
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  intro x
  rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_ind_oneHot, signK_kdFun hk]
  have he := abs_le.mp (ha x)
  simp only [id_eq] at he
  rw [abs_le]
  constructor <;> linarith

/-- A value-query algorithm gives a bounded signed polynomial on every list.
Passing from a bit to a sign doubles the absolute error. -/
theorem signed_polynomial_of_algorithm (hk : 1 ≤ k) {t : ℕ} {W : Type} [Fintype W]
    [DecidableEq W] {A : QAlg (Fin N) (Fin R) Bool W}
    (h : ComputesWithErrorOn A t id (kdFun k) ε) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ 2 * t ∧
      ∀ x : Fin N → Fin R, |MvPolynomial.eval (fun j => ind j x) p - signK k x| ≤ 2 * ε ∧
        |MvPolynomial.eval (fun j => ind j x) p| ≤ 1 := by
  obtain ⟨p, hp, ha, hb⟩ := h.exists_approx_polynomial_oneHot
  obtain ⟨hd, he⟩ := signed_of_oneHot hk ha
  refine ⟨_, hd.trans hp, fun x => ⟨he x, ?_⟩⟩
  rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, eval_ind_oneHot, abs_le]
  obtain ⟨hl, hu⟩ := hb x
  constructor <;> linarith

/-- Explicit degree and error after 2s independent runs. The alphabet is arbitrary. -/
theorem k_distinctness_upper_polynomial (hk : 2 ≤ k) (hs : 1 ≤ s) (N R : ℕ) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ 4 * s * totalBudget k N ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => ind j x) p - signK k x| ≤ 2 * (8 / 9 : ℝ) ^ s ∧
        |MvPolynomial.eval (fun j => ind j x) p| ≤ 1 := by
  obtain ⟨W, hW, hW', A, hA⟩ :=
    amplify_plurality (theorem_8_fin hk N (Fin R)) (2 * s - 1)
  rw [show 2 * s - 1 + 1 = 2 * s by omega,
      show (2 * s - 1 + 2) / 2 = s by omega, pow_mul, ← div_pow,
      show (1 + 1 / 3 : ℝ) ^ 2 / 2 = 8 / 9 by norm_num] at hA
  obtain ⟨p, hd, ha⟩ := signed_polynomial_of_algorithm (by omega : 1 ≤ k) hA
  refine ⟨p, hd.trans ?_, ha⟩
  exact le_of_eq (by ring)

/-- The exponent in the query bound agrees with the one from the lower bound. -/
theorem beta_eq (hk : 2 ≤ k) :
    beta k = 1 - 2 ^ (k - 2) / (2 ^ k - 1) := by
  have h : (2 : ℝ) ^ k = 4 * 2 ^ (k - 2) := by
    calc
      (2 : ℝ) ^ k = 2 ^ (2 + (k - 2)) := by rw [Nat.add_sub_of_le hk]
      _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; norm_num
  have hpos : 0 < (2 : ℝ) ^ k - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  unfold beta
  field_simp
  linarith

/-- For any fixed positive signed error the degree bound is uniform in the alphabet. -/
theorem k_distinctness_upper (hk : 2 ≤ k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ R : ℕ,
      (approxDegreeK k N R ε : ℝ) ≤ C * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (8 / 9 : ℝ) < 1)
  let s := j + 1
  have hs : 1 ≤ s := Nat.succ_pos _
  have herr : 2 * (8 / 9 : ℝ) ^ s ≤ ε := by
    have ht := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by norm_num : (8 / 9 : ℝ) ≤ 1) (Nat.le_succ j)
    have h : (8 / 9 : ℝ) ^ s < ε / 2 := ht.trans_lt hj
    linarith only [h]
  have hc : 0 < totalConst k := by
    have : 0 < k := by omega
    unfold totalConst dualConst
    positivity
  refine ⟨4 * s * (totalConst k + 1), by positivity, ?_⟩
  intro N hN R
  obtain ⟨p, hp, ha⟩ := k_distinctness_upper_polynomial hk hs N R
  have hd : approxDegreeK k N R ε ≤ 4 * s * totalBudget k N :=
    Nat.sInf_le ⟨p, hp, fun x => (ha x).1.trans herr⟩
  have hb : (1 : ℝ) ≤ (N : ℝ) ^ beta k :=
    Real.one_le_rpow (by exact_mod_cast hN) (betaExp_pos hk).le
  have hceil : (totalBudget k N : ℝ) ≤ (totalConst k + 1) * (N : ℝ) ^ beta k := by
    unfold totalBudget
    have ht := Nat.ceil_lt_add_one (show 0 ≤ totalConst k * (N : ℝ) ^ beta k by positivity)
    linarith
  rw [← beta_eq hk, mul_assoc]
  exact (Nat.cast_le.mpr hd).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hceil (by positivity))

/-- Two-sided bounds for positive constant signed error. The constants are
independent of the list length N and the alphabet size R. -/
theorem k_distinctness_tight (hk : 3 ≤ k) (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, k ≤ N → ∀ R : ℕ, N ≤ R →
      c * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ approxDegreeK k N R ε ∧
      (approxDegreeK k N R ε : ℝ) ≤ C * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) := by
  obtain ⟨c, hc, hl⟩ := k_distinctness_approxDegree hk he.le he'
  obtain ⟨C, hC, hu⟩ := k_distinctness_upper (by omega : 2 ≤ k) he
  exact ⟨c, C, hc, hC, fun N hN R hR => ⟨hl N hN R hR, hu N (by omega) R⟩⟩

end
end QuantumQueryProblems.KDistinctness.ApproxDegree
