import QuantumQueryProblems.Collision.Symmetrize
import QuantumQueryComplexity.Polynomial.IntegerGrid
import QuantumQueryComplexity.Quantum.Solvable
import Mathlib.Analysis.Polynomial.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The collision lower bound

S. Kutin, *Quantum lower bound for the collision problem with small range*, Theory of Computing 1
(2005) 29–36, Theorem 1.1 for two-to-one inputs, in degree form (`degree_lower`) and for
bounded-error quantum query complexity (`qQuery_lower`, `queries_lower`). The range must have at
least `n` values and `n` must be even (otherwise there is no two-to-one input).

**Kutin's argument.** Let `p` have total degree `d`, values in `[0, 1]` at every input, at most
`1/3` on one-to-one inputs and at least `2/3` on two-to-one inputs. Let `R` be its
symmetrization (`exists_symm_polynomial`) and `Q(m, a, b) = R(m, a, b)`. At the valid triples,
`0 ≤ Q ≤ 1`, `Q(m, 1, 1) ≤ 1/3` and `Q(m, 2, 2) ≥ 2/3`. Let `M = 2⌊n/4⌋`. Each univariate
restriction of `R` to a line has degree at most `d`.

* **Case I, `Q(M, 1, 2) ≥ 1/2`.** `g(x) = Q(M, 1, x)` has `g(2) - g(1) ≥ 1/6`. Let `k` be the least
  positive integer with `|g(k)| ≥ 5`; it exists because a nonconstant polynomial is unbounded on
  `ℕ`, and `k ≥ 3`. The endpoint form of Paturi's theorem (`sq_natDegree_ge_of_endpoint_jump`,
  with `K = k - 1`, `B = 5`, `c = 1/6`) gives `k - 2 ≤ 240 d²`. Then `h(i) = Q(n - k i, 1, k)` is
  bounded by `1` at `i = 0, …, L = ⌊n/k⌋` and reaches `5` at `ξ = (n - M)/k`, within `2` of `L/2`;
  the centre form (`natDegree_ge_of_center_bump`) gives `L ≤ 2000 d`.
* **Case II, `Q(M, 1, 2) < 1/2`.** The same with `g(x) = Q(M, x, 2)` (now `g(2) = Q(M, 2, 2) ≥ 2/3`)
  and `h(i) = Q(2 k i, k, 2)` on `i = 0, …, L = ⌊n/(2k)⌋`, with `ξ = M/(2k)`.

Either way `n < 2k(L + 1) ≤ 2(240 d² + 2)(2000 d + 1) ≤ 10⁶ d³`.

**Departures from the paper.** Paturi's theorem (Kutin, Theorem 2.1) is cited there without proof
and with hidden constants; the library proves the two special cases used. The paper's step (3.1)
compares `g(1/2)` with `g(1)` for `g(x) = Q(M, 1, 2x)`, but `g` is only known to be bounded at
positive integers (`Q(M, 1, 0)` is not a valid triple). The jump between the integers `1` and `2`
is used instead, and in Case II `h(i) = Q(2 k i, k, 2)`, so that odd `k` also gives valid triples.
The paper's threshold `2` is raised to `5` to fit the centre lemma.
-/

namespace QuantumQueryProblems.Collision

open Finset QuantumQueryComplexity

section Restriction

open Polynomial

/-- The restriction of a polynomial in three variables to the line `t ↦ v + t w`. -/
private noncomputable def line (R : MvPolynomial (Fin 3) ℝ) (v w : Fin 3 → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i => C (v i) + C (w i) * X) R

/-- The restriction to a line evaluates as the polynomial at the point of the line. -/
private theorem eval_line (R : MvPolynomial (Fin 3) ℝ) (v w : Fin 3 → ℝ) (t : ℝ) :
    (line R v w).eval t = MvPolynomial.eval (fun i => v i + t * w i) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp only [line, map_add, eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [line, map_mul, eval_mul, MvPolynomial.aeval_X, eval_add, eval_C, eval_X,
      MvPolynomial.eval_X] at hp ⊢
    rw [hp]; ring

/-- The restriction to a line has degree at most the total degree. -/
private theorem natDegree_line_le (R : MvPolynomial (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    (line R v w).natDegree ≤ R.totalDegree := by
  rw [line, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (natDegree_mul_le).trans ?_
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  refine Finset.sum_le_sum fun i _ => ?_
  refine natDegree_pow_le.trans ?_
  have : (C (v i) + C (w i) * X).natDegree ≤ 1 := by
    rw [add_comm]; exact natDegree_linear_le
  simpa using Nat.mul_le_mul_left (s i) this

/-- `eval_line` for explicit vectors. -/
private theorem eval_line3 (R : MvPolynomial (Fin 3) ℝ) (v₀ v₁ v₂ w₀ w₁ w₂ t : ℝ) :
    (line R ![v₀, v₁, v₂] ![w₀, w₁, w₂]).eval t =
      MvPolynomial.eval ![v₀ + t * w₀, v₁ + t * w₁, v₂ + t * w₂] R := by
  have : (fun i : Fin 3 => ![v₀, v₁, v₂] i + t * ![w₀, w₁, w₂] i) =
      ![v₀ + t * w₀, v₁ + t * w₁, v₂ + t * w₂] := by
    ext i; fin_cases i <;> rfl
  rw [eval_line, this]

/-- A univariate polynomial bounded by `1` at `1` and `2` with a jump of `1/6` between them
reaches `5` at some integer `k ≥ 3`; the least such `k` has `k - 2 ≤ 240 d²` for every
`d ≥ deg g` (Paturi, endpoint form). -/
private theorem exists_escape {g : ℝ[X]} {d : ℕ} (hg : g.natDegree ≤ d) (h1 : |g.eval 1| ≤ 1)
    (h2 : |g.eval 2| ≤ 1) (hjump : 1 / 6 ≤ |g.eval 2 - g.eval 1|) :
    ∃ k : ℕ, 3 ≤ k ∧ 5 ≤ |g.eval (k : ℝ)| ∧ (k : ℝ) - 2 ≤ 240 * (d : ℝ) ^ 2 := by
  have hdeg : 0 < g.degree := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [Polynomial.eq_C_of_degree_le_zero hcon] at hjump
    norm_num at hjump
  have htend := (Polynomial.abs_tendsto_atTop g hdeg).comp tendsto_natCast_atTop_atTop
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 5 ≤ |g.eval (k : ℝ)| :=
    ((htend.eventually_ge_atTop 5).and (Filter.eventually_ge_atTop 1)).exists.imp
      fun k hk => ⟨hk.2, hk.1⟩
  classical
  obtain ⟨k, ⟨hk1, hk5⟩, hmin⟩ : ∃ k : ℕ, (1 ≤ k ∧ 5 ≤ |g.eval (k : ℝ)|) ∧
      ∀ i < k, ¬ (1 ≤ i ∧ 5 ≤ |g.eval (i : ℝ)|) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hk3 : 3 ≤ k := by
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k
      · norm_num at hk5; linarith
      · norm_num at hk5; linarith
    · exact hk
  refine ⟨k, hk3, hk5, ?_⟩
  have hB : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → |g.eval (i : ℝ)| ≤ 5 := by
    intro i hi1 hik
    have := hmin i (by omega)
    push Not at this
    exact (this hi1).le
  have hend := sq_natDegree_ge_of_endpoint_jump (K := k - 1) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 6) hB hjump
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hend
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hdd : (g.natDegree : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have : (g.natDegree : ℝ) ≤ d := by exact_mod_cast hg
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  rcases min_le_iff.mp hend with h | h <;> linarith

/-- **Kutin's argument** for the symmetrized polynomial `R`: if `R(q₁ a, a, b) ∈ [0, 1]` at all
`q₁ a + q₂ b = n` with `a, b ≥ 1`, `R(m, 1, 1) ≤ 1/3` and `R(2 q₁, 2, 2) ≥ 2/3` at the valid
triples, then `n ≤ 10⁶ (deg R)³`. -/
private theorem key (R : MvPolynomial (Fin 3) ℝ) (n : ℕ) (heven : Even n)
    (hV : ∀ q₁ a q₂ b : ℕ, q₁ * a + q₂ * b = n → 1 ≤ a → 1 ≤ b →
      0 ≤ MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R ∧
        MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R ≤ 1)
    (h11 : ∀ q₁ q₂ : ℕ, q₁ + q₂ = n → MvPolynomial.eval ![(q₁ : ℝ), 1, 1] R ≤ 1 / 3)
    (h22 : ∀ q₁ q₂ : ℕ, q₁ * 2 + q₂ * 2 = n →
      2 / 3 ≤ MvPolynomial.eval ![(q₁ : ℝ) * 2, 2, 2] R) :
    n ≤ 10 ^ 6 * R.totalDegree ^ 3 := by
  set d := R.totalDegree
  have hV' : ∀ q₁ a q₂ b : ℕ, q₁ * a + q₂ * b = n → 1 ≤ a → 1 ≤ b → ∀ x y z : ℝ,
      x = q₁ * a → y = a → z = b → |MvPolynomial.eval ![x, y, z] R| ≤ 1 := by
    rintro q₁ a q₂ b h ha hb x y z rfl rfl rfl
    have := hV q₁ a q₂ b h ha hb
    exact abs_le.mpr ⟨by linarith [this.1], this.2⟩
  obtain ⟨q, r, hn, hr⟩ : ∃ q r : ℕ, n = 2 * q + 2 * r ∧ q ≤ r ∧ r ≤ q + 1 := by
    obtain ⟨m, rfl⟩ := heven
    exact ⟨m / 2, m - m / 2, by omega, by omega, by omega⟩
  have hnR : (n : ℝ) = 2 * q + 2 * r := by rw [hn]; push_cast; ring
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hr.1
  have hrq : (r : ℝ) ≤ q + 1 := by exact_mod_cast hr.2
  have hA₁ : MvPolynomial.eval ![2 * (q : ℝ), 1, 1] R ≤ 1 / 3 := by
    have := h11 (2 * q) (2 * r) (by omega)
    push_cast at this
    exact this
  have hA₁' : |MvPolynomial.eval ![2 * (q : ℝ), 1, 1] R| ≤ 1 :=
    hV' (2 * q) 1 (2 * r) 1 (by omega) le_rfl le_rfl _ _ _ (by push_cast; ring) (by simp)
      (by simp)
  have hA₂ : |MvPolynomial.eval ![2 * (q : ℝ), 1, 2] R| ≤ 1 :=
    hV' (2 * q) 1 r 2 (by omega) le_rfl (by norm_num) _ _ _ (by push_cast; ring) (by simp)
      (by simp)
  have hA₃ : 2 / 3 ≤ MvPolynomial.eval ![2 * (q : ℝ), 2, 2] R := by
    have := h22 q r (by omega)
    rwa [mul_comm] at this
  have hA₃' : |MvPolynomial.eval ![2 * (q : ℝ), 2, 2] R| ≤ 1 :=
    hV' q 2 r 2 (by omega) (by norm_num) (by norm_num) _ _ _ (by push_cast; ring) (by simp)
      (by simp)
  suffices hsuff : ∃ k : ℕ, 3 ≤ k ∧ (k : ℝ) - 2 ≤ 240 * (d : ℝ) ^ 2 ∧
      (n : ℝ) < 2 * k * (2000 * d + 1) by
    obtain ⟨k, hk3, hkd, hnk⟩ := hsuff
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hd1 : (1 : ℝ) ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0] at hkd; norm_num at hkd; linarith
      · exact_mod_cast h0
    have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
    have hkk : 2 * (k : ℝ) * (2000 * d + 1) ≤ 2 * (240 * (d : ℝ) ^ 2 + 2) * (2000 * d + 1) := by
      have : (0 : ℝ) ≤ 2000 * d + 1 := by positivity
      nlinarith
    have h1 : (n : ℝ) ≤ 10 ^ 6 * (d : ℝ) ^ 3 := by nlinarith
    exact_mod_cast h1
  by_cases hcase : 1 / 2 ≤ MvPolynomial.eval ![2 * (q : ℝ), 1, 2] R
  · -- Case I: `g(x) = Q(2q, 1, x)`, `h(t) = Q(n - k t, 1, k)`.
    have hgev : ∀ t, (line R ![2 * (q : ℝ), 1, 0] ![0, 0, 1]).eval t =
        MvPolynomial.eval ![2 * (q : ℝ), 1, t] R := fun t => by
      rw [eval_line3]; simp
    obtain ⟨k, hk3, hk5, hkd⟩ := exists_escape (natDegree_line_le R _ _)
      (by rw [hgev]; exact hA₁') (by rw [hgev]; exact hA₂)
      (by rw [hgev, hgev]; exact le_abs.mpr (Or.inl (by linarith)))
    refine ⟨k, hk3, hkd, ?_⟩
    have hk0 : 0 < k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hhev : ∀ t, (line R ![(n : ℝ), 1, k] ![-(k : ℝ), 0, 0]).eval t =
        MvPolynomial.eval ![(n : ℝ) - t * k, 1, k] R := fun t => by
      rw [eval_line3]; simp [sub_eq_add_neg]
    have hB : ∀ i : ℕ, i ≤ n / k →
        |(line R ![(n : ℝ), 1, k] ![-(k : ℝ), 0, 0]).eval (i : ℝ)| ≤ 1 := by
      intro i hi
      have hik : i * k ≤ n := (Nat.mul_le_mul_right k hi).trans (Nat.div_mul_le_self n k)
      rw [hhev]
      exact hV' (n - i * k) 1 i k (by omega) le_rfl (by omega) _ _ _
        (by push_cast [Nat.cast_sub hik]; ring) (by simp) rfl
    have hLk : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
    have hLk' : (n : ℝ) < k * ((n / k : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hk0
    have hξ : |2 * (r : ℝ) / k - ((n / k : ℕ) : ℝ) / 2| ≤ 2 := by
      have e : 2 * (r : ℝ) / k - ((n / k : ℕ) : ℝ) / 2 =
          (2 * r - ((n / k : ℕ) : ℝ) * k / 2) / k := by
        field_simp
      rw [e, abs_div, abs_of_pos hkR, div_le_iff₀ hkR, abs_le]
      constructor <;> nlinarith
    have hhξ : (line R ![(n : ℝ), 1, k] ![-(k : ℝ), 0, 0]).eval (2 * (r : ℝ) / k) =
        (line R ![2 * (q : ℝ), 1, 0] ![0, 0, 1]).eval (k : ℝ) := by
      rw [hhev, hgev]
      congr 3
      field_simp
      linarith
    have hc := natDegree_ge_of_center_bump hB hξ (hhξ ▸ hk5)
    have hdeg : ((line R ![(n : ℝ), 1, k] ![-(k : ℝ), 0, 0]).natDegree : ℝ) ≤ d := by
      exact_mod_cast natDegree_line_le R _ _
    nlinarith
  · -- Case II: `g(x) = Q(2q, x, 2)`, `h(t) = Q(2 k t, k, 2)`.
    push Not at hcase
    have hgev : ∀ t, (line R ![2 * (q : ℝ), 0, 2] ![0, 1, 0]).eval t =
        MvPolynomial.eval ![2 * (q : ℝ), t, 2] R := fun t => by
      rw [eval_line3]; simp
    obtain ⟨k, hk3, hk5, hkd⟩ := exists_escape (natDegree_line_le R _ _)
      (by rw [hgev]; exact hA₂) (by rw [hgev]; exact hA₃')
      (by rw [hgev, hgev]; exact le_abs.mpr (Or.inl (by linarith)))
    refine ⟨k, hk3, hkd, ?_⟩
    have hk0 : 0 < 2 * k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hhev : ∀ t, (line R ![0, (k : ℝ), 2] ![2 * (k : ℝ), 0, 0]).eval t =
        MvPolynomial.eval ![t * (2 * k), k, 2] R := fun t => by
      rw [eval_line3]; simp
    have hB : ∀ i : ℕ, i ≤ n / (2 * k) →
        |(line R ![0, (k : ℝ), 2] ![2 * (k : ℝ), 0, 0]).eval (i : ℝ)| ≤ 1 := by
      intro i hi
      have hik : i * (2 * k) ≤ n :=
        (Nat.mul_le_mul_right (2 * k) hi).trans (Nat.div_mul_le_self n (2 * k))
      have e1 : i * (2 * k) = 2 * (i * k) := by ring
      have e2 : 2 * i * k = 2 * (i * k) := by ring
      rw [hhev]
      exact hV' (2 * i) k (q + r - i * k) 2 (by omega) (by omega) (by norm_num) _ _ _
        (by push_cast; ring) rfl (by simp)
    have hLk : ((n / (2 * k) : ℕ) : ℝ) * (2 * k) ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n (2 * k)
    have hLk' : (n : ℝ) < 2 * k * ((n / (2 * k) : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hk0
    have hξ : |(q : ℝ) / k - ((n / (2 * k) : ℕ) : ℝ) / 2| ≤ 2 := by
      have e : (q : ℝ) / k - ((n / (2 * k) : ℕ) : ℝ) / 2 =
          (2 * q - ((n / (2 * k) : ℕ) : ℝ) * k) / (2 * k) := by
        field_simp
      have h2k : (0 : ℝ) < 2 * k := by positivity
      rw [e, abs_div, abs_of_pos h2k, div_le_iff₀ h2k, abs_le]
      constructor <;> nlinarith
    have hhξ : (line R ![0, (k : ℝ), 2] ![2 * (k : ℝ), 0, 0]).eval ((q : ℝ) / k) =
        (line R ![2 * (q : ℝ), 0, 2] ![0, 1, 0]).eval (k : ℝ) := by
      rw [hhev, hgev]
      congr 3
      field_simp
    have hc := natDegree_ge_of_center_bump hB hξ (hhξ ▸ hk5)
    have hdeg : ((line R ![0, (k : ℝ), 2] ![2 * (k : ℝ), 0, 0]).natDegree : ℝ) ≤ d := by
      exact_mod_cast natDegree_line_le R _ _
    nlinarith

end Restriction

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- **The collision lower bound, degree form** (Kutin, Theorem 1.1, two-to-one case). Let `n` be
even and `|σ| ≥ n`. A real polynomial in the one-hot variables with values in `[0, 1]` at every
input `x : ι → σ`, at most `1/3` on one-to-one inputs and at least `2/3` on two-to-one inputs has
total degree `d` with `n ≤ 10⁶ d³`. -/
theorem degree_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    (p : MvPolynomial (ι × σ) ℝ)
    (hbound : ∀ x : ι → σ, 0 ≤ evalBool p (oneHot x) ∧ evalBool p (oneHot x) ≤ 1)
    (hinj : ∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3)
    (htwo : ∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x)) :
    Fintype.card ι ≤ 10 ^ 6 * p.totalDegree ^ 3 := by
  obtain ⟨R, hRdeg, hR⟩ := exists_symm_polynomial p
  have hσ' : ∀ q₁ a q₂ b : ℕ, q₁ * a + q₂ * b = Fintype.card ι → 1 ≤ a → 1 ≤ b →
      q₁ + q₂ ≤ Fintype.card σ := fun q₁ a q₂ b h ha hb => by
    have : q₁ ≤ q₁ * a := Nat.le_mul_of_pos_right q₁ ha
    have : q₂ ≤ q₂ * b := Nat.le_mul_of_pos_right q₂ hb
    omega
  have hn := key R (Fintype.card ι) heven
    (fun q₁ a q₂ b h ha hb => by
      rw [hR q₁ a q₂ b h (hσ' q₁ a q₂ b h ha hb)]
      exact ⟨le_symAvg fun π τ => (hbound _).1, symAvg_le fun π τ => (hbound _).2⟩)
    (fun q₁ q₂ h => by
      have h' : q₁ * 1 + q₂ * 1 = Fintype.card ι := by simpa using h
      have := hR q₁ 1 q₂ 1 h' (by omega)
      simp only [Nat.cast_one, mul_one] at this
      rw [this]
      exact symAvg_le fun π τ => hinj _ (injective_perm_comp (kutinFun_injective h' _) π τ))
    (fun q₁ q₂ h => by
      have := hR q₁ 2 q₂ 2 h (by omega)
      simp only [Nat.cast_ofNat] at this
      rw [this]
      exact le_symAvg fun π τ => htwo _ ((kutinFun_isTwoToOne h _).perm_comp π τ))
  calc Fintype.card ι ≤ 10 ^ 6 * R.totalDegree ^ 3 := hn
    _ ≤ 10 ^ 6 * p.totalDegree ^ 3 := by gcongr

/-- **The collision lower bound, algorithm form.** Let `n` be even and `|σ| ≥ n`. Every algorithm
deciding collision on the promise with error at most `1/3` in `t` queries to the value oracle
has `n^{1/3}/200 ≤ t`. -/
theorem queries_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3)) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤ t := by
  obtain ⟨p, hdeg, happrox, hbound⟩ := hA.exists_approx_polynomial_oneHot
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · rw [hn, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_div]
    exact Nat.cast_nonneg t
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  have hinj : ∀ x : ι → σ, Function.Injective x → evalBool p (oneHot x) ≤ 1 / 3 := by
    intro x hx
    have := happrox ⟨x, Or.inl hx⟩
    rw [collFun_of_injective _ hx, bit_false, sub_zero] at this
    exact (le_abs_self _).trans this
  have htwo : ∀ x : ι → σ, IsTwoToOne x → 2 / 3 ≤ evalBool p (oneHot x) := by
    intro x hx
    have := happrox ⟨x, Or.inr hx⟩
    rw [collFun_of_isTwoToOne _ hx, bit_true] at this
    linarith [(abs_le.mp this).1]
  have hd := degree_lower heven hσ p (fun x => hbound x) hinj htwo
  have hn3 : (Fintype.card ι : ℝ) ≤ ((200 * t : ℕ) : ℝ) ^ (3 : ℕ) := by
    have : p.totalDegree ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left hdeg 3
    have : Fintype.card ι ≤ (200 * t) ^ 3 := by
      calc Fintype.card ι ≤ 10 ^ 6 * p.totalDegree ^ 3 := hd
        _ ≤ 10 ^ 6 * (2 * t) ^ 3 := by gcongr
        _ = (200 * t) ^ 3 := by ring
    exact_mod_cast this
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hn3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h
  norm_num at h
  linarith

/-- **The collision lower bound**: for `n` even and `|σ| ≥ n`, the bounded-error quantum query
complexity of collision is at least `n^{1/3}/200`. -/
theorem qQuery_lower (heven : Even (Fintype.card ι)) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) / 200 ≤
      (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) := by
  obtain ⟨W, _, _, A, hA⟩ := exists_computes_qQueryOn_of_det (collFun_det (ι := ι) (σ := σ))
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact queries_lower heven hσ A _ hA

end QuantumQueryProblems.Collision
