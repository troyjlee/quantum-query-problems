import QuantumQueryProblems.KDistinctness.ApproxDegree.PairReduction
import QuantumQueryProblems.KDistinctness.ApproxDegree.Scale
import QuantumQueryProblems.KDistinctness.ApproxDegree.Separation

set_option linter.style.header false

/-! # Signed approximate degree of unrestricted k-distinctness

The list has N positions and R labels. An approximant must have the
prescribed pointwise error on every list. The sign is positive if
every multiplicity is strictly less than k. The general lower bound
applies to arbitrary polynomials in the NR real indicators.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree

open Finset Internal

noncomputable section

variable {k N R : ℕ} {ε : ℝ}

/-- The least signed approximation degree on lists of length N over R labels. -/
def approxDegreeK (k N R : ℕ) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d ∧
    ∀ x : Fin N → Fin R, |MvPolynomial.eval (fun j => ind j x) p - signK k x| ≤ ε}

/-- The degree minimization is over a nonempty set. Every list has an
indicator monomial, including when the alphabet is smaller than the list. -/
theorem exact_threshold_polynomial (k N R : ℕ) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ N ∧
      ∀ x : Fin N → Fin R, MvPolynomial.eval (fun j => ind j x) p = signK k x := by
  classical
  let term (y : Fin N → Fin R) : MvPolynomial (Fin N × Fin R) ℝ :=
    MvPolynomial.C (signK k y) * ∏ i, MvPolynomial.X (i, y i)
  refine ⟨∑ y, term y, MvPolynomial.totalDegree_finsetSum_le ?_, ?_⟩
  · intro y _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply (Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) _).trans
    simp
  · intro x
    rw [map_sum, sum_eq_single x]
    · simp [term, map_prod, ind, bit]
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      unfold term
      rw [map_mul, map_prod, prod_eq_zero (mem_univ i), mul_zero]
      simp [ind, bit, Ne.symm hi]
    · simp

/-- Every nonnegative error admits a polynomial attaining the minimum degree. -/
theorem approxDegreeK_attained (k : ℕ) {ε : ℝ} (he : 0 ≤ ε) (N R : ℕ) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ approxDegreeK k N R ε ∧
      ∀ x : Fin N → Fin R, |MvPolynomial.eval (fun j => ind j x) p - signK k x| ≤ ε := by
  obtain ⟨p, hp, hx⟩ := exact_threshold_polynomial k N R
  have hne : {d : ℕ | ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d ∧
      ∀ x : Fin N → Fin R, |MvPolynomial.eval (fun j => ind j x) p - signK k x| ≤ ε}.Nonempty :=
    ⟨N, p, hp, fun x => by rw [hx, sub_self, abs_zero]; exact he⟩
  exact Nat.sInf_mem hne

namespace Internal

variable {d : ℕ}

def boost (x : ℝ) := (3 * x - x ^ 3) / 2
def refineSign : ℕ → ℝ → ℝ
  | 0 => fun x => x / 2
  | k + 1 => fun x => boost (refineSign k x)

theorem refine_low {α J : Type} {v : J → α → ℝ} {f : α → ℝ}
    (hf : Low v d f) (j : ℕ) :
    Low v (3 ^ j * d) (fun x => refineSign j (f x)) := by
  induction j with
  | zero => simpa [refineSign, div_eq_inv_mul] using hf.scale (1 / 2)
  | succ j ih =>
    rw [pow_succ', Nat.mul_assoc]
    have h := (((ih.scale 3).mono (by omega :
      3 ^ j * d ≤ 3 ^ j * d + 3 ^ j * d + 3 ^ j * d)).sub ((ih.mul ih).mul ih)).scale (1 / 2)
    rw [show 3 * (3 ^ j * d) = 3 ^ j * d + 3 ^ j * d + 3 ^ j * d by omega]
    convert h using 1
    ext x
    simp only [refineSign, boost]
    ring

theorem refine_neg (j : ℕ) (x : ℝ) : refineSign j (-x) = -refineSign j x := by
  induction j with
  | zero => simp [refineSign]; ring
  | succ j ih => simp only [refineSign, ih, boost]; ring

theorem refine_estimate {ε x : ℝ} (_he : 0 ≤ ε) (he' : ε < 1)
    (hx : |x - 1| ≤ ε) (j : ℕ) :
    min (2 / 3) ((1 - ε) / 2 + j * ((1 - ε) / 8)) ≤ refineSign j x ∧
    (1 - ε) / 2 ≤ refineSign j x ∧ refineSign j x ≤ 1 := by
  induction j with
  | zero =>
    simp only [refineSign, Nat.cast_zero, zero_mul, add_zero]
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact ⟨(min_le_right ..).trans (by linarith), by linarith, by linarith⟩
  | succ j ih =>
    let u := refineSign j x
    obtain ⟨hm, hl, hu⟩ := ih
    change (1 - ε) / 2 ≤ u at hl
    change u ≤ 1 at hu
    have hp : 0 ≤ u := by linarith
    have h₁ : u ≤ boost u := by
      unfold boost; nlinarith [pow_le_one₀ hp hu (n := 2)]
    have h₂ : boost u ≤ 1 := by
      unfold boost; nlinarith [mul_nonneg (sq_nonneg (1 - u)) (show 0 ≤ u + 2 by linarith)]
    refine ⟨?_, hl.trans h₁, h₂⟩
    rw [refineSign]
    by_cases h : 2 / 3 ≤ u
    · exact (min_le_left ..).trans (h.trans h₁)
    change min _ _ ≤ u at hm
    have he₀ := (min_le_iff.mp hm).resolve_left h
    apply (min_le_right ..).trans
    push_cast
    change _ ≤ boost u
    unfold boost
    nlinarith [mul_le_mul_of_nonneg_right (show u ^ 2 ≤ 4 / 9 by nlinarith) hp]

theorem amplify {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) :
    ∀ x a : ℝ, (a = 1 ∨ a = -1) → |x - a| ≤ ε →
      |refineSign ⌈8 / (1 - ε)⌉₊ x - a| ≤ 1 / 3 := by
  let j := ⌈8 / (1 - ε)⌉₊
  have hj : 8 ≤ (j : ℝ) * (1 - ε) :=
    (div_le_iff₀ (by linarith : 0 < 1 - ε)).mp (Nat.le_ceil _)
  have h (x : ℝ) (hx : |x - 1| ≤ ε) : |refineSign j x - 1| ≤ 1 / 3 := by
    obtain ⟨hh, _, hu⟩ := refine_estimate he he' hx j
    rw [min_eq_left (by linarith : (2 : ℝ) / 3 ≤ (1 - ε) / 2 + j * ((1 - ε) / 8))] at hh
    rw [abs_le]; constructor <;> linarith
  change ∀ x a : ℝ, _ → _ → |refineSign j x - a| ≤ 1 / 3
  rintro x a (rfl|rfl) hx
  · exact h x hx
  · have h₀ := h (-x) (by rwa [show -x - 1 = -(x- -1) by ring, abs_neg])
    rwa [refine_neg, show -refineSign j x - 1 = -(refineSign j x- -1) by ring, abs_neg] at h₀

end Internal

/-- A gap between the uniform means on injective lists and lists with one
equal pair forces large degree. Only a magnitude bound is required, and only
for lists satisfying the multiplicity cap. Taking B = N covers all lists. -/
theorem two_distinctness_gap {B : ℕ} {M : ℝ} (hN : 2 ≤ N) (hR : N ≤ R) (hB : 2 ≤ B)
    (hM : 0 < M) (p : MvPolynomial (Fin N × Fin R) ℝ)
    (hb : ∀ x : Fin N → Fin R, (∀ a, #{i | x i = a} ≤ B) →
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p| ≤ M) :
    let f := fun x : Fin N → Fin R =>
      MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p
    Real.sqrt (|meanOnPairs 1 f - meanOnPairs 0 f| / M) / 16 *
      min ((N : ℝ) ^ (2 / 3 : ℝ)) (Real.sqrt ((N : ℝ) * B)) ≤ p.totalDegree :=
  gap_pair_capped hN hR hB (mv_low ind p) hM hb

/-- The element-distinctness lower bound also holds with a multiplicity cap.
Only the inputs satisfying the promise are constrained. -/
theorem two_distinctness_capped {B : ℕ} (hN : 2 ≤ N) (hR : N ≤ R) (hB : 2 ≤ B)
    (he : 0 ≤ ε) (he' : ε < 1) (p : MvPolynomial (Fin N × Fin R) ℝ)
    (ha : ∀ x : Fin N → Fin R, (∀ a, #{i | x i = a} ≤ B) →
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
        (if ∀ a, #{i | x i = a} < 2 then 1 else -1)| ≤ ε) :
    Real.sqrt (1 - ε) / 16 * min ((N : ℝ) ^ (2 / 3 : ℝ)) (Real.sqrt ((N : ℝ) * B)) ≤
      p.totalDegree := by
  apply signed_pair_capped hN hR hB he he' (mv_low ind p)
  intro y hy
  have hc : ∀ a, #{i | y i = a} ≤ B := by
    simpa only [freq, bit, sum_boole, Nat.cast_le] using hy
  simpa only [ind, bit, signK_eq] using ha y hc

/-- Explicit lower-bound constant for signed error ε. For element distinctness
we can use the signed gap directly. At larger thresholds the factor 3^j
accounts for j cubic amplification steps. -/
def lowerConst (k : ℕ) (ε : ℝ) : ℝ :=
  if k = 2 ∧ ε < 1 then Real.sqrt (1 - ε) / 16
  else
    let s := k - 2
    let v := 3 * 2 ^ s - 1
    1 / (4 ^ v * penalty s v * 3 ^ ⌈8 / (1 - ε)⌉₊)

/-- The lower-bound constant is strictly positive, independently of N and R. -/
theorem lowerConst_pos (k : ℕ) (ε : ℝ) : 0 < lowerConst k ε := by
  have := penalty_pos (k - 2) (3 * 2 ^ (k - 2) - 1)
  unfold lowerConst
  split
  · rename_i h
    have := sub_pos.mpr h.2
    positivity
  · dsimp only
    positivity

private theorem signed_at_scale {s u v : ℕ} (hs : 1 ≤ s)
    (hv : v + 1 = 3 * 2 ^ s) (hu : u = v + 2 ^ s) (he : 0 ≤ ε) (he' : ε < 1) :
    ∀ N ≥ s + 2, ∀ R ≥ N, ∀ d : ℕ, ∀ f : (Fin N → Fin R) → ℝ,
      Low ind d f → (∀ x, |f x - signK (s + 2) x| ≤ ε) →
      1 / (4 ^ v * penalty s v * 3 ^ ⌈8 / (1 - ε)⌉₊) * (N : ℝ) ^ ((v : ℝ) / u) ≤ d := by
  let j := ⌈8 / (1 - ε)⌉₊
  have hj := amplify he he'
  have := penalty_pos s v
  intro N hN R hR d f hf ha
  have hh := lists_bound hs hv hu hN hR (refine_low hf j)
    (fun x => hj _ _ (by unfold signK; split <;> simp) (ha x))
  push_cast at hh
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_assoc _ ((3 : ℝ) ^ ⌈8 / (1 - ε)⌉₊)]
  exact hh

/-- Any degree-d function of the indicators with uniform signed error below one
has d at least the stated power of the list size. -/
theorem signed_k (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∀ N ≥ k, ∀ R ≥ N, ∀ d : ℕ, ∀ f : (Fin N → Fin R) → ℝ,
      Low ind d f → (∀ x, |f x - signK k x| ≤ ε) →
      lowerConst k ε * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ d := by
  by_cases hk₂ : k = 2
  · subst k
    rw [lowerConst, ite_eq_left ⟨rfl, he'⟩,
      show (1 - 2 ^ (2 - 2 : ℕ) / (2 ^ (2 : ℕ) - 1) : ℝ) = 2 / 3 by norm_num]
    exact fun _ hN _ hR _ _ hf ha => signed_pair hN hR he he' hf ha
  rw [lowerConst, ite_eq_right (fun h => hk₂ h.1)]
  let s := k - 2
  let v := 3 * 2 ^ s - 1
  let u := v + 2 ^ s
  have hs : 1 ≤ s := by unfold s; omega
  have hv : v + 1 = 3 * 2 ^ s := by unfold v; have := Nat.one_le_pow s 2 (by decide); omega
  have hh := signed_at_scale hs hv (show u = v + 2 ^ s from rfl) he he'
  have heq : s + 2 = k := by unfold s; omega
  have hr : (v : ℝ) / u = 1 - 2 ^ (k - 2) / (2 ^ k - 1) := by
    have hu : (u : ℝ) = 2 ^ k - 1 := by
      have h1 : u + 1 = 2 ^ k := by
        rw [← heq, pow_add]
        unfold u
        norm_num; omega
      have h2 := congrArg Nat.cast (α := ℕ) (β := ℝ) h1
      push_cast at h2
      linarith
    have h3 : (u : ℝ) = v + (2 : ℝ) ^ (k - 2) := by simp [u, s]
    have h4 : 0 < (u : ℝ) := by unfold u; positivity
    rw [← hu]
    field_simp
    linarith
  rw [hr, heq] at hh
  exact hh

/-- Every real approximant on lists has the stated total degree. -/
theorem k_distinctness_lower (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ k, ∀ R ≥ N,
      ∀ p : MvPolynomial (Fin N × Fin R) ℝ,
      (∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < k then 1 else -1)| ≤ ε) →
      c * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ p.totalDegree := by
  have h := signed_k hk he he'
  refine ⟨lowerConst k ε, lowerConst_pos k ε, ?_⟩
  intro N hN R hR p ha
  exact h N hN R hR _ _ (mv_low ind p) (by simpa only [ind, bit, signK_eq] using ha)

/-- The minimum signed approximation degree, uniformly over all R ≥ N ≥ k. -/
theorem k_distinctness_approxDegree (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ k, ∀ R ≥ N,
      c * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ approxDegreeK k N R ε := by
  have hl := signed_k hk he he'
  refine ⟨lowerConst k ε, lowerConst_pos k ε, ?_⟩
  intro N hN R hR
  obtain ⟨p, hp, ha⟩ := approxDegreeK_attained k he N R
  exact (hl N hN R hR _ _ (mv_low ind p) ha).trans (Nat.cast_le.mpr hp)

/-- Normalized dual witnesses on the original lists. -/
theorem k_distinctness_dual (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ k, ∀ R ≥ N, ∀ d : ℕ,
      (d : ℝ) < c * (N : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) →
      ∃ w : (Fin N → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < k then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 := by
  have hl := signed_k hk he he'
  refine ⟨lowerConst k ε, lowerConst_pos k ε, ?_⟩
  intro N hN R hR d hd
  have h (g : (Fin N → Fin R) → ℝ) (hg : Low ind d g) :
      ¬∀ x, |g x - signK k x| ≤ ε :=
    fun ha => hd.not_ge (hl N hN R hR d g hg ha)
  obtain ⟨w, hw, hw', ho⟩ := finite_dual ind (signK k) he h
  refine ⟨w, hw, by simpa only [signK_eq] using hw', ?_⟩
  intro p hp
  exact ho _ ((mv_low ind p).mono hp)

end
end QuantumQueryProblems.KDistinctness.ApproxDegree
