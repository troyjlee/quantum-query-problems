import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BernoulliTail
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Overhead

set_option linter.style.header false

/-!
# Coordinate medians from shared quantum sample records

Independent repetitions of one measurement are sufficient for simultaneous
estimation. The proof imposes no independence between different rows in
a single measurement.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open FiveEighths Finset QuantumQueryComplexity

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
variable {F a r ρ : ℝ}

/-- Exponential-moment proof for an arbitrary real readout of finite data. -/
theorem median_bad (p : Ω → ℝ) (hn : ∀ u, 0 ≤ p u) (hp : ∑ u, p u = 1)
    (f : Ω → ℝ) (x b : ℝ) (hF : 0 < F)
    (h : (∑ u, if b < F * |f u - x| then p u else 0) ≤ 1 / 6) (j : ℕ) :
    (∑ y : Fin (2 * j + 1) → Ω,
      if b < F * |median (fun i => f (y i)) - x| then ∏ i, p (y i) else 0) ≤ (2 / 3 : ℝ) ^ j := by
  let I := fun z : ℝ => F * |z - x| ≤ b
  have hI : ∀ u v w, I u → I w → u ≤ v → v ≤ w → I v := by
    intro u v w hu hw huv hvw
    unfold I at *
    apply le_trans (mul_le_mul_of_nonneg_left (show |v - x| ≤ max |u - x| |w - x| by
      rw [abs_le]; constructor <;> linarith [le_max_left |u - x| |w - x|,
        le_max_right |u - x| |w - x|,le_abs_self (w - x),neg_le_abs (u - x)]) hF.le)
    rw [mul_max_of_nonneg _ _ hF.le]
    exact max_le hu hw
  let d := fun u : Ω => if I (f u) then (1 : ℝ) else 5
  have hd : ∑ u, p u * d u ≤ 5 / 3 := by
    have he (u) : p u * d u = p u + 4 * (if b < F * |f u - x| then p u else 0) := by
      unfold d I
      split_ifs <;> first | ring1 | linarith
    simp only [he,sum_add_distrib,← mul_sum,hp]
    linarith
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 5 ^ (j + 1) by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ y : Fin (2 * j + 1) → Ω, ∏ i, p (y i) * d (y i) := by
      refine sum_le_sum fun y _ => ?_
      have hy : 0 ≤ ∏ i, p (y i) := prod_nonneg fun _ _ => hn _
      have hd' : ∏ i, d (y i) = 5 ^ (univ.filter fun i => ¬ I (f (y i))).card := by
        simp only [d,prod_ite,prod_const_one,one_mul,prod_const]
      rw [prod_mul_distrib,hd']
      split
      next hbad =>
        have hs := card_filter_add_card_filter_not (s := univ) (fun i => I (f (y i)))
        rw [card_univ,Fintype.card_fin] at hs
        have hsmall : ¬j+1 ≤ (univ.filter fun i => I (f (y i))).card :=
          fun hlarge => hbad.not_ge (median_mem I hI (fun i => f (y i)) hlarge)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hy
      · rw [zero_mul]
        positivity
    _ = (∑ u, p u * d u) ^ (2 * j + 1) := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * j + 1)) u => p u * d u),prod_const,
        card_univ,Fintype.card_fin]
    _ ≤ (5 / 3) ^ (2 * j + 1) :=
      pow_le_pow_left₀ (sum_nonneg fun u _ => mul_nonneg (hn u) (by unfold d; split <;> norm_num))
        hd _
    _ ≤ _ := by
      rw [pow_succ,pow_mul,pow_succ 5,← mul_assoc,← mul_pow]
      gcongr <;> norm_num

open Classical in
omit [Fintype V] [DecidableEq V] in
theorem union_bad (p : Ω → ℝ) (hn : ∀ u, 0 ≤ p u)
    (A : Finset V) (good : Ω → V → Prop) {ε : ℝ}
    (h : ∀ i ∈ A, (∑ u, if ¬good u i then p u else 0) ≤ ε) :
    (∑ u, @ite ℝ (∀ i ∈ A, good u i) (Classical.propDecidable _) 0 (p u)) ≤ A.card * ε := by
  calc
    _ ≤ ∑ u, ∑ i ∈ A, if ¬good u i then p u else 0 := by
      refine sum_le_sum fun u _ => ?_
      have h0 (i : V) (_ : i ∈ A) : 0 ≤ if ¬good u i then p u else 0 := by
        split <;> first | exact hn _ | exact le_rfl
      split
      · exact sum_nonneg h0
      next hx =>
        push Not at hx
        obtain ⟨i,hi,he⟩ := hx
        simpa only [ite_eq_left he] using single_le_sum h0 hi
    _ ≤ _ := by
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum h

abbrev Samples (V : Type) (j : ℕ) := Fin (2 * j + 1) → Record V

def readMedian (f : Record V → V → ℝ) {j : ℕ} (y : Samples V j) (i : V) :=
  median (fun l => f (y l) i)

open Classical in
theorem simultaneous (A : Finset V) (ha : 0 < a) (hc : (A.card : ℝ) ≤ a)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hF : 0 < F)
    (pre : (V → Bool) → Prop) (f : Record V → V → ℝ) (target scale : (V → Bool) → V → ℝ)
    (hmark : ∀ x, pre x → ((A ∩ marked x).card : ℝ) ≤ r)
    (hs : ∀ x, pre x → ∀ i ∈ A, (∑ w,
      if scale x i < F * |f (ideal A x w) i - target x i| then twice (law ρ) w else 0) ≤ 1 / 16)
    (j : ℕ) :
    Procedure ((2 * j + 1) * samplingBudget a r ρ) (A.card * (2 / 3 : ℝ) ^ j) pre
      (fun x (o : Samples V j) => ∀ i ∈ A,
        F * |readMedian f o i - target x i| ≤ scale x i) := by
  obtain ⟨Q,hQ,hgood⟩ := exists_sample A ha hc hr hρ hρ'
  have run := Realizes.foldRec (2 * j + 1) (fun _ => samplingBudget a r ρ)
    (fun _ => Q) (fun _ => hQ)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at run
  rw [← Nat.add_zero ((2 * j + 1) * _),← add_zero (A.card * (2 / 3 : ℝ) ^ j)]
  refine Procedure.call run (fun x o => ∀ i ∈ A,
    F * |readMedian f o i - target x i| ≤ scale x i) le_rfl ?_
      (fun o => Procedure.ret o (fun _ hx => hx.2) le_rfl)
  intro x hx
  have h1 : ∑ u, Q x u = 1 := by
    obtain ⟨W,_,_,alg,eq⟩ := hQ
    simp only [← eq x]
    exact alg.sum_prob _ _
  refine union_bad _ (run.nonneg x) A (fun y i =>
    F * |readMedian f y i - target x i| ≤ scale x i) ?_
  intro i hi
  simp only [not_le,readMedian]
  exact median_bad _ (hQ.nonneg x) h1 (fun u => f u i) (target x i) (scale x i) hF
    (hgood x (hmark x hx) (fun u => scale x i < F * |f u i - target x i|) (hs x hx i hi)) j

def repeats (L l : ℕ) := 2 * (L + l)

omit [DecidableEq V] in
theorem median_error {P ε : ℝ} {L l : ℕ} (o : Overhead (Fintype.card V) P ε 400 L l)
    (A : Finset V) : A.card * (2 / 3 : ℝ) ^ repeats L l ≤ ε := by
  have hA := (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ A)).trans o.level.le
  calc
    _ ≤ (2 : ℝ) ^ L * (1 / 2) ^ (L + l) := by
      unfold repeats
      rw [pow_mul]
      gcongr
      norm_num
    _ = (1 / 2) ^ l := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num
    _ ≤ _ := o.amp_small

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
