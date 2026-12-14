import QuantumQueryProblems.ImageSize.Lower.Orthogonality

set_option linter.style.header false

/-! # Bounded densities for signed count laws

A positive linear functional on *all* real functions of a natural number
vanishes beyond a finite cutoff. This yields a bounded density for each
dominated signed law without a separate support assumption.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

variable {E B : NL} {C : ℝ}

/-- Domination on nonnegative test functions. -/
def Dominated (C : ℝ) (B E : NL) : Prop :=
  ∀ f : ℕ → ℝ, (∀ x, 0 ≤ f x) → |B f| ≤ C * E f

/-- The domination property applied to the absolute value of an arbitrary test. -/
theorem Dominated.abs_le (h : Dominated C B E) (f : ℕ → ℝ) :
    |B f| ≤ C * E (fun x => |f x|) := by
  let g := fun x => |f x|
  have h₁ := h (fun x => g x + f x)
    (fun x => neg_le_iff_add_nonneg.mp (neg_le_abs _))
  have h₂ := h (fun x => g x - f x) (fun x => sub_nonneg.mpr (le_abs_self _))
  rw [eadd, eadd] at h₁
  rw [esub, esub] at h₂
  change |B f| ≤ C * E g
  rw [_root_.abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private def tailInd (i n : ℕ) : ℝ := if i ≤ n then 1 else 0

private theorem exists_zero_tail (hp : Positive E) : ∃ i, E (tailInd i) = 0 := by
  by_contra! h
  let V := fun i n => (E (tailInd i))⁻¹ * tailInd i n
  let G := fun n => ∑ i ∈ range (n + 1), V i n
  have hV (i n : ℕ) : 0 ≤ V i n := by
    have hi := hp (tailInd i) (fun x => by unfold tailInd; split <;> norm_num)
    exact mul_nonneg (inv_nonneg.mpr hi) (by unfold tailInd; split <;> norm_num)
  have he (i : ℕ) : E (V i) = 1 := by
    dsimp only [V]
    rw [escale, inv_mul_cancel₀ (h i)]
  obtain ⟨K, hK⟩ := exists_nat_gt (E G)
  have hle (n : ℕ) : ∑ i ∈ range K, V i n ≤ G n := by
    by_cases hs : K ≤ n + 1
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun i _ _ => hV i n)
    · apply le_of_eq
      symm
      refine sum_subset (range_mono (show n + 1 ≤ K by omega)) ?_
      intro i _ hi
      simp only [mem_range] at hi
      simp [V, tailInd, show ¬i ≤ n by omega]
  have hbad := hp.mono hle
  rw [esum E (range K) V] at hbad
  simp only [he, sum_const, card_range, nsmul_eq_mul, mul_one] at hbad
  exact hK.not_ge hbad

/-- A cutoff beyond which all test functions, even unbounded ones, have
zero contribution. -/
theorem positive_count_cutoff (hp : Positive E) :
    ∃ N, ∀ f : ℕ → ℝ, E (fun n => if N ≤ n then f n else 0) = 0 := by
  obtain ⟨N, hN⟩ := exists_zero_tail hp
  refine ⟨N, fun f => ?_⟩
  have hs : (fun x => tailInd N x ^ 2) = tailInd N := by
    funext x
    unfold tailInd
    split <;> norm_num
  have h := law_cauchy_schwarz hp (tailInd N) f
  rw [hs, hN, zero_mul] at h
  have hz := le_antisymm h (sq_nonneg _)
  have he : (fun n => tailInd N n * f n) = fun n => if N ≤ n then f n else 0 := by
    funext n
    simp [tailInd]
  rw [he] at hz
  exact sq_eq_zero_iff.mp hz

private def pointInd (i n : ℕ) : ℝ := if i = n then 1 else 0

private theorem finite_sum_formula (L : NL) (N : ℕ)
    (hL : ∀ f : ℕ → ℝ, L (fun n => if N ≤ n then f n else 0) = 0)
    (f : ℕ → ℝ) : L f = ∑ i ∈ range N, f i * L (pointInd i) := by
  have he : f = (fun n => (∑ i ∈ range N, f i * pointInd i n) +
      (if N ≤ n then f n else 0)) := by
    funext n
    by_cases hn : N ≤ n
    · simp [pointInd, mul_ite, hn, not_lt.mpr hn]
    · simp [pointInd, mul_ite, hn, lt_of_not_ge hn]
  calc
    _ = L (fun n => (∑ i ∈ range N, f i * pointInd i n) +
        (if N ≤ n then f n else 0)) := congrArg L he
    _ = _ := by
      rw [eadd, hL f, add_zero, esum L (range N) (fun i n => f i * pointInd i n)]
      simp_rw [escale]

/-- A dominated signed law is given by a uniformly bounded density.
The density is defined to be zero where the reference mass vanishes. -/
theorem Dominated.exists_density (h : Dominated C B E) (hp : Positive E) (hc : 0 ≤ C) :
    ∃ w : ℕ → ℝ, (∀ i, |w i| ≤ C) ∧ ∀ f, B f = E (fun a => f a * w a) := by
  obtain ⟨N, hN⟩ := positive_count_cutoff hp
  have hB (f : ℕ → ℝ) : B (fun n => if N ≤ n then f n else 0) = 0 := by
    have ha := h.abs_le (fun n => if N ≤ n then f n else 0)
    have hr : (fun n => |if N ≤ n then f n else 0|) =
        (fun n => if N ≤ n then |f n| else 0) := by
      funext n
      split <;> simp
    rw [hr, hN (fun n => |f n|), mul_zero] at ha
    exact abs_nonpos_iff.mp ha
  let w := fun i => B (pointInd i) / E (pointInd i)
  have hw (i : ℕ) : |w i| ≤ C ∧ w i * E (pointInd i) = B (pointInd i) := by
    have hn (n : ℕ) : 0 ≤ pointInd i n := by unfold pointInd; split <;> norm_num
    have he := hp _ hn
    have hi := h _ hn
    rcases he.eq_or_lt with hz | hz
    · rw [← hz, mul_zero, abs_nonpos_iff] at hi
      simp [w, hi, hc]
    · unfold w
      rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, div_mul_cancel₀ _ hz.ne']
      exact ⟨hi, rfl⟩
  refine ⟨w, fun i => (hw i).1, fun f => ?_⟩
  rw [finite_sum_formula B N hB, finite_sum_formula E N hN]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, (hw i).2]

/-- A bounded density with its second-moment estimate, in the form needed
for the signed average bound. -/
theorem Dominated.exists_density_sq (h : Dominated C B E)
    (hp : Positive E) (he : E 1 = 1) (hc : 0 ≤ C) :
    ∃ w : ℕ → ℝ, (∀ f, B f = E (fun a => f a * w a)) ∧ E (fun a => w a ^ 2) ≤ C ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := h.exists_density hp hc
  refine ⟨w, hw', ?_⟩
  have hle (a : ℕ) : w a ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw a) _
  simpa only [econst, he, mul_one] using hp.mono hle

end
end QuantumQueryProblems.ImageSize.Lower
