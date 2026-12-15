import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Uniform finite samples in the tree construction

We use an exponential moment at 1/4. The samples are ordinary finite function
spaces with the uniform average. No independence assumptions on the different bad
events are made.
-/

open Finset Real
open scoped BigOperators
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem bit_of_true {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] theorem bit_of_false {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

theorem bit_forall {ι : Type} [Fintype ι] (P : ι → Prop) :
    bit (∀ i, P i) = ∏ i, bit (P i) := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [bit_of_false h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (bit_of_false hi)).symm

theorem bit_sum {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ∑ i, bit (P i) = ((univ.filter P).card : ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]

theorem avg_prod {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type}
    [∀ i, Fintype (Z i)] (f : ∀ i, Z i → ℝ) :
    (𝔼 w : (∀ i, Z i), ∏ i, f i (w i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

theorem avg_pair {ι α : Type} [Fintype ι] [Fintype α] (f : ι → ℝ) (g : α → ℝ) :
    (𝔼 x : ι × α, f x.1 * g x.2) = (𝔼 i, f i) * (𝔼 j, g j) := by
  rw [Fintype.expect_mul_expect, ← univ_product_univ,expect_product]

/-- Uniform bound on a single count with possibly different predicates on each trial. -/
theorem count_tail {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (P : ι → α → Prop) {p μ : ℝ} (hp : ∀ i, (𝔼 x, bit (P i x)) ≤ p)
    (hμ : Fintype.card ι * p ≤ μ) :
    (𝔼 f : ι → α, bit (2 * μ < ∑ i, bit (P i (f i)))) ≤ exp (-μ/6) := by
  have he : exp (1/4) ≤ 4/3 := by
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)
  have ht (i : ι) : (𝔼 x, exp (bit (P i x)/4)) ≤ exp (p/3) := by
    have hb (x : α) : exp (bit (P i x)/4) ≤ 1 + bit (P i x)/3 := by
      by_cases h : P i x
      · rw [bit_of_true h]
        linarith
      · simp [h]
    apply (expect_le_expect (fun x _ => hb x)).trans
    rw [expect_add_distrib, Fintype.expect_const, ← expect_div]
    linarith [hp i, add_one_le_exp (p/3)]
  have hmgf : (𝔼 f : ι → α, exp ((∑ i, bit (P i (f i)))/4)) ≤ exp (μ/3) := by
    simp only [div_eq_mul_inv, sum_mul, Real.exp_sum]
    rw [avg_prod (Z := fun _ : ι => α) (fun i x => exp (bit (P i x) * (4 : ℝ)⁻¹))]
    refine (prod_le_prod₀ (fun i _ => ?_) (fun i _ => by
      simpa only [div_eq_mul_inv] using ht i)).trans ?_
    · exact expect_nonneg fun _ _ => (exp_pos _).le
    rw [prod_const,card_univ,← exp_nat_mul,exp_le_exp]
    linarith
  have hpoint (u : ℝ) : bit (2 * μ < u) * exp (μ/2) ≤ exp (u/4) := by
    by_cases h : 2 * μ < u
    · rw [bit_of_true h,one_mul,exp_le_exp]
      linarith
    · simp [h,(exp_pos _).le]
  apply le_of_mul_le_mul_right _ (exp_pos (μ/2))
  rw [expect_mul,← exp_add,show -μ/6 + μ/2 = μ/3 by ring]
  exact (expect_le_expect fun f _ => hpoint _).trans hmgf

variable {Ω I : Type} [Fintype Ω] [Fintype I] {a b : ℝ}

/-- A probability bound on failure of a condition. -/
def Risk (P : Ω → Prop) (ε : ℝ) := (𝔼 w, bit (¬ P w)) ≤ ε

theorem Risk.all {P : Ω → I → Prop} (h : ∀ i, Risk (fun w => P w i) a) :
    Risk (fun w => ∀ i, P w i) (Fintype.card I * a) := by
  unfold Risk
  have hu (w : Ω) : bit (¬∀ i, P w i) ≤ ∑ i, bit (¬P w i) := by
    by_cases hi : ∀ i, P w i
    · rw [bit_of_false (not_not.mpr hi)]
      exact sum_nonneg fun _ _ => bit_nonneg _
    · rw [bit_of_true hi]
      push Not at hi
      obtain ⟨i,hi⟩ := hi
      exact (bit_of_true hi).symm.le.trans (single_le_sum (fun j _ => bit_nonneg (¬P w j))
        (mem_univ i))
  apply (expect_le_expect (fun w _ => hu w)).trans
  rw [expect_sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => h i

theorem Risk.and {P Q : Ω → Prop} (h : Risk P a) (j : Risk Q b) :
    Risk (fun w => P w ∧ Q w) (a + b) := by
  unfold Risk at *
  refine le_trans ?_ (add_le_add h j)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro w _
  by_cases t : P w <;> by_cases u : Q w <;> norm_num [t,u,bit]

theorem Risk.exists [Nonempty Ω] {P : Ω → Prop} (h : Risk P a) (ha : a < 1) : ∃ w, P w := by
  by_contra! hall
  have hi : (1 : ℝ) ≤ a := by simpa [Risk,hall,Fintype.expect_const] using h
  exact ha.not_ge hi

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
