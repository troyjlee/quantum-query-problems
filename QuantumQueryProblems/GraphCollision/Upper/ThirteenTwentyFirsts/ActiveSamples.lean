import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.ActiveEnumeration

set_option linter.style.header false

/-!
# Active-label estimates using the original mark cap

The sampled sets and their caps are computed on the original input. The
output records contain the active labels instead. Thus the same median
and variance estimates can be applied to the filtered bits.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset ActiveVolume

namespace Active

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : (V → Bool) → V → Bool} {a r ρ U : ℝ}

open Variance

variable {scale0 : ℝ}

def sampleBudget (a r ρ U : ℝ) := enumerationBudget (256 * ρ * a) (256 * ρ * r) U

theorem sample_two (d : Local F U) (hU : 0 ≤ U) (hF : ∀ x i, F x i = true → x i = true)
    (A : Finset V) {a r ρ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ Q : Coins V → (V → Bool) → Finset V → ℝ,
      (∀ w, Realizes (id : (V → Bool) → V → Bool) (sampleBudget a r ρ U) (Q w)) ∧
      Realizes (id : (V → Bool) → V → Bool) (sampleBudget a r ρ U)
        (fun x o => twice (law ρ) o.1 * Q o.1 x o.2 : (V → Bool) → Record V → ℝ) ∧
      ∀ w x, ((selected A w).card : ℝ) ≤ 256 * ρ * a →
        ((selected A w ∩ marked x).card : ℝ) ≤ 256 * ρ * r →
        1 - 1 / 16 ≤ Q w x (selected A w ∩ marked (F x)) := by
  choose Q hq hgood using fun w : Coins V =>
    enumerate d hU hF (selected A w) (by positivity : 0 ≤ 256 * ρ * a)
      (by positivity : 0 ≤ 256 * ρ * r)
  have hcoin : Realizes (id : (V → Bool) → V → Bool) 0
      (fun _ w => twice (law ρ) w : (V → Bool) → Coins V → ℝ) :=
    public_coins _ (fun _ => mul_nonneg (law_nonneg hρ.le hρ' _)
      (law_nonneg hρ.le hρ' _)) (twice_mass (law_mass ρ))
  refine ⟨Q,hq,?_,hgood⟩
  simpa only [zero_add,sampleBudget] using hcoin.bind hq

private theorem conditional_bad (F : (V → Bool) → V → Bool) (A : Finset V)
    (x : V → Bool) (w : Coins V)
    (bad : Record V → Prop) [DecidablePred bad]
    (Q : Finset V → ℝ) (hQ : ∀ i, 0 ≤ Q i) (h1 : ∑ i, Q i = 1)
    (p : ℝ) (hp : 0 ≤ p)
    (hgood : ((selected A w).card : ℝ) ≤ 256 * ρ * a →
      ((selected A w ∩ marked x).card : ℝ) ≤ 256 * ρ * r →
      1 - 1 / 16 ≤ Q (selected A w ∩ marked (F x))) :
    (∑ O, if bad (w,O) then p * Q O else 0) ≤
      (if bad (ideal A (F x) w) then p else 0) +
        (if 256 * ρ * a < (selected A w).card then p else 0) +
        (if 256 * ρ * r < (selected (A ∩ marked x) w).card then p else 0) + p * (1 / 16) := by
  have all : (∑ O, if bad (w,O) then p * Q O else 0) ≤ p := by
    calc
      _ ≤ ∑ O, p * Q O := sum_le_sum fun O _ => by
        split <;> first | exact le_rfl | exact mul_nonneg hp (hQ O)
      _ = p := by rw [← mul_sum,h1,mul_one]
  by_cases h : bad (ideal A (F x) w)
  · rw [ite_eq_left h]
    split_ifs <;> linarith only [all,hp]
  rw [ite_eq_right h]
  by_cases ha : 256 * ρ * a < (selected A w).card
  · rw [ite_eq_left ha]
    split <;> linarith only [all,hp]
  rw [ite_eq_right ha]
  by_cases hr : 256 * ρ * r < (selected (A ∩ marked x) w).card
  · rw [ite_eq_left hr]
    linarith only [all,hp]
  rw [ite_eq_right hr]
  have hg := hgood (not_lt.mp ha) (by rw [selected_inter]; exact not_lt.mp hr)
  have h' : (∑ O, if bad (w,O) then p * Q O else 0) + p * Q (selected A w ∩ marked (F x)) ≤ p := by
    calc
      _ = (∑ O, if bad (w,O) then p * Q O else 0) +
          ∑ O, if O = selected A w ∩ marked (F x) then p * Q O else 0 := by simp
      _ ≤ ∑ O, p * Q O := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun O _ => ?_
        by_cases he : O = selected A w ∩ marked (F x)
        · subst O
          unfold ideal at h
          simp [h]
        · simp only [he,ite_false,add_zero]
          split <;> first | exact le_rfl | exact mul_nonneg hp (hQ O)
      _ = p := by rw [← mul_sum,h1,mul_one]
  linarith only [h',mul_le_mul_of_nonneg_left hg hp]

theorem exists_sample (d : Local F U) (hU : 0 ≤ U) (hF : ∀ x i, F x i = true → x i = true)
    (A : Finset V) (ha : 0 < a) (hc : (A.card : ℝ) ≤ a)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ Q : (V → Bool) → Record V → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (sampleBudget a r ρ U) Q ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ r →
        ∀ (bad : Record V → Prop) [DecidablePred bad],
          (∑ w, if bad (ideal A (F x) w) then twice (law ρ) w else 0) ≤ 1 / 16 →
          (∑ o, if bad o then Q x o else 0) ≤ 1 / 6 := by
  obtain ⟨Q,hQ,hreal,hgood⟩ := sample_two d hU hF A ha.le hr.le hρ hρ'
  refine ⟨_,hreal,fun x hx bad _ hbad => ?_⟩
  have h1 (w : Coins V) : ∑ O, Q w x O = 1 := by
    obtain ⟨W,_,_,alg,eq⟩ := hQ w
    simp only [← eq x]
    exact alg.sum_prob _ _
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum fun w _ =>
    conditional_bad F A x w bad (Q w x) ((hQ w).nonneg x) (h1 w) (twice (law ρ) w)
      (twice_nonneg hρ hρ' _) (hgood w x)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,twice_mass (law_mass ρ)]
  linarith only [oversize A ha hc hρ hρ',oversize _ hr hx hρ hρ',hbad]

open Classical in
theorem simultaneous (d : Local F U) (hU : 0 ≤ U) (hF' : ∀ x i, F x i = true → x i = true)
    (A : Finset V) (ha : 0 < a) (hc : (A.card : ℝ) ≤ a)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hF : 0 < scale0)
    (pre : (V → Bool) → Prop) (f : Record V → V → ℝ) (target scale : (V → Bool) → V → ℝ)
    (hmark : ∀ x, pre x → ((A ∩ marked x).card : ℝ) ≤ r)
    (hs : ∀ x, pre x → ∀ i ∈ A, (∑ w,
      if scale x i < scale0 * |f (ideal A (F x) w) i - target x i| then
        twice (law ρ) w else 0) ≤ 1 / 16)
    (j : ℕ) :
    Procedure ((2 * j + 1) * sampleBudget a r ρ U) (A.card * (2 / 3 : ℝ) ^ j) pre
      (fun x (o : Samples V j) => ∀ i ∈ A,
        scale0 * |readMedian f o i - target x i| ≤ scale x i) := by
  obtain ⟨Q,hQ,hgood⟩ := exists_sample d hU hF' A ha hc hr hρ hρ'
  have run := Realizes.foldRec (2 * j + 1) (fun _ => sampleBudget a r ρ U)
    (fun _ => Q) (fun _ => hQ)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at run
  rw [← Nat.add_zero ((2 * j + 1) * _),← add_zero (A.card * (2 / 3 : ℝ) ^ j)]
  refine Procedure.call run (fun x o => ∀ i ∈ A,
    scale0 * |readMedian f o i - target x i| ≤ scale x i) le_rfl ?_
      (fun o => Procedure.ret o (fun _ hx => hx.2) le_rfl)
  intro x hx
  have h1 : ∑ u, Q x u = 1 := by
    obtain ⟨W,_,_,alg,eq⟩ := hQ
    simp only [← eq x]
    exact alg.sum_prob _ _
  refine union_bad _ (run.nonneg x) A (fun y i =>
    scale0 * |readMedian f y i - target x i| ≤ scale x i) ?_
  intro i hi
  simp only [not_le,readMedian]
  exact median_bad _ (hQ.nonneg x) h1 (fun u => f u i) (target x i) (scale x i) hF
    (hgood x (hmark x hx) (fun u => scale x i < scale0 * |f u i - target x i|) (hs x hx i hi)) j

end Active

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
