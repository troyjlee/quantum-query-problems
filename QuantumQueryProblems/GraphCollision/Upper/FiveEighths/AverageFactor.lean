import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedFactor
import QuantumQueryComplexity.Duality.MainOn
import QuantumQueryComplexity.Quantum.LowerBound.MainBool

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Combining tests with input-dependent budgets

A negative input selects one set of tests, a positive input another set.
Suppose the two sets always have precisely one common test, and that each test
is correct whenever it is selected by the input. The signature of each test can be
rescaled to spend the square of its cost on negatives and one unit on positives.
A direct sum and one global rebalancing give a query bound from the worst negative
sum of squared costs and the worst positive number of selected tests.

The selections are only used to construct dual witnesses. The resulting algorithm
does not need to compute them.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Average

open QuantumQueryComplexity Finset Signed

variable {V X Y I : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    [Fintype I] [DecidableEq I]

/-- Cost conversion with slack for strong duality. -/
def charge (q : ℕ) : ℝ := 36 * (q : ℝ) + 1

lemma charge_pos (q : ℕ) : 0 < charge q := by unfold charge; positivity

/-- Extract one oriented block and scale it to make the positive side cost one. -/
private theorem extract (l : X → V → Bool) (r : Y → V → Bool)
    {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (hn : ∀ x, 1 - 1 / 3 ≤ P (l x) false) (hp : ∀ y, 1 - 1 / 3 ≤ P (r y) true) :
    ∃ (m : ℕ) (u : X → V → Fin m → ℝ) (v : Y → V → Fin m → ℝ),
      (∀ x y, (∑ i, if l x i = r y i then 0 else dot (u x i) (v y i)) = 1) ∧
      (∀ x, ∑ i, dot (u x i) (u x i) ≤ charge q ^ 2) ∧
      (∀ y, ∑ i, dot (v y i) (v y i) ≤ 1) := by
  classical
  obtain ⟨W, _, _, alg, halg⟩ := hP
  have sep (x : X) (y : Y) : l x ≠ r y := by
    intro h
    have hh := hn x
    rw [h] at hh
    have hsum := alg.sum_prob (r y) q
    rw [Fintype.sum_bool] at hsum
    change alg.prob _ _ _ + alg.prob _ _ _ = _ at hsum
    simp only [id_eq] at halg
    rw [halg, halg] at hsum
    linarith [hp y]
  let rd : X ⊕ Y → V → Bool := Sum.elim l r
  let f : X ⊕ Y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have det : ∀ x y, rd x = rd y → f x = f y := by
    rintro (x | y) (x' | y') h
    · rfl
    · exact (sep x y' h).elim
    · exact (sep x' y h.symm).elim
    · rfl
  have ok : ComputesWithErrorOn alg q rd f (1 / 3) := by
    rintro (x | y)
    · exact (hn x).trans_eq (halg (l x) false).symm
    · exact (hp y).trans_eq (halg (r y) true).symm
  have qle : (qQueryOn rd f (1 / 3) : ℝ) ≤ q := by exact_mod_cast qQueryOn_le ok
  have alt : advPMOn rd f < charge q := by
    unfold charge
    linarith [mul_advPMOn_le_qQueryOn_of_error_third det]
  obtain ⟨m, D, hD⟩ := exists_dualPairOn_of_advPMOn_lt det alt
  let s := Real.sqrt (charge q)
  have hs : 0 < s := Real.sqrt_pos.mpr (charge_pos q)
  have hs2 : s * s = charge q := Real.mul_self_sqrt (charge_pos q).le
  refine ⟨m, fun x i k => s * D.u (.inl x) i k, fun y i k => s⁻¹ * D.v (.inr y) i k,
    ?_, ?_, ?_⟩
  · intro x y
    simp only [dot_mul, mul_inv_cancel₀ hs.ne', one_mul]
    simpa only [rd, f, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, dot]
      using D.constraint (.inl x) (.inr y)
  · intro x
    simp only [dot_mul, hs2, ← mul_sum, sq]
    exact mul_le_mul_of_nonneg_left (hD.1 (.inl x)) (charge_pos q).le
  · intro y
    simp only [dot_mul, ← mul_sum, ← mul_inv, hs2]
    refine (mul_le_mul_of_nonneg_left (hD.2 (.inr y))
      (inv_nonneg.mpr (charge_pos q).le)).trans_eq ?_
    exact inv_mul_cancel₀ (charge_pos q).ne'

/-- A single test contributes only where the corresponding input selects it. -/
theorem gated (l : X → V → Bool) (r : Y → V → Bool)
    (a : X → Prop) (b : Y → Prop) [DecidablePred a] [DecidablePred b]
    {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (hn : ∀ x, a x → 1 - 1 / 3 ≤ P (l x) false)
    (hp : ∀ y, b y → 1 - 1 / 3 ≤ P (r y) true) :
    ∃ (m : ℕ) (u : X → V → Fin m → ℝ) (v : Y → V → Fin m → ℝ),
      (∀ x y, (∑ i, if l x i = r y i then 0 else dot (u x i) (v y i)) =
        if a x ∧ b y then 1 else 0) ∧
      (∀ x, ∑ i, dot (u x i) (u x i) ≤ if a x then charge q ^ 2 else 0) ∧
      (∀ y, ∑ i, dot (v y i) (v y i) ≤ if b y then 1 else 0) := by
  obtain ⟨m, u, v, hf, hu, hv⟩ :=
    extract (fun x : {x // a x} => l x.1) (fun y : {y // b y} => r y.1)
      hP (fun x => hn x x.2) (fun y => hp y y.2)
  refine ⟨m, fun x i k => if h : a x then u ⟨x,h⟩ i k else 0,
    fun y i k => if h : b y then v ⟨y,h⟩ i k else 0, ?_, ?_, ?_⟩
  · intro x y
    by_cases ha : a x
    · by_cases hb : b y
      · simpa [ha, hb, dot] using hf ⟨x,ha⟩ ⟨y,hb⟩
      · simp [hb, dot]
    · simp [ha, dot]
  · intro x
    by_cases ha : a x
    · simpa [ha, dot] using hu ⟨x,ha⟩
    · simp [ha, dot]
  · intro y
    by_cases hb : b y
    · simpa [hb, dot] using hv ⟨y,hb⟩
    · simp [hb, dot]

/-- Signed combination of promise algorithms. Only the selected tests are charged. -/
theorem selectedTests (l : X → V → Bool) (r : Y → V → Bool)
    (s : X → Finset I) (t : Y → Finset I) (q : I → ℕ)
    (P : I → (V → Bool) → Bool → ℝ)
    (hP : ∀ i, Realizes (id : (V → Bool) → V → Bool) (q i) (P i))
    (hn : ∀ x, ∀ i ∈ s x, 1 - 1 / 3 ≤ P i (l x) false)
    (hp : ∀ y, ∀ i ∈ t y, 1 - 1 / 3 ≤ P i (r y) true)
    (hinter : ∀ x y, (s x ∩ t y).card = 1)
    {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hs : ∀ x, ∑ i ∈ s x, (charge (q i)) ^ 2 ≤ S)
    (ht : ∀ y, ((t y).card : ℝ) ≤ T) :
    Factor l r (fun _ _ => 1) (Real.sqrt (S * T)) := by
  choose m u v hf hu hv using fun i =>
    gated l r (fun x => i ∈ s x) (fun y => i ∈ t y) (hP i)
      (fun x => hn x i) (fun y => hp y i)
  refine Factor.balance (fun x j (k : Σ i, Fin (m i)) => u k.1 x j k.2)
    (fun y j k => v k.1 y j k.2) ?_ hS hT ?_ ?_
  · intro x y
    simp only [dot, Fintype.sum_sigma]
    trans ∑ j, ∑ i, if l x j = r y j then 0 else ∑ k, u i x j k * v i y j k
    · refine sum_congr rfl fun j _ => ?_
      by_cases h : l x j = r y j <;> simp [h]
    rw [sum_comm]
    have step (i : I) : (∑ j, if l x j = r y j then 0 else
        ∑ k, u i x j k * v i y j k) = if i ∈ s x ∩ t y then 1 else (0 : ℝ) := by
      simpa only [mem_inter, dot] using hf i x y
    simp only [step, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      hinter, Nat.cast_one, one_mul]
  · intro x
    simp only [dot, Fintype.sum_sigma]
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => hu i x)).trans ?_
    rw [sum_ite_mem, univ_inter]
    exact hs x
  · intro y
    simp only [dot, Fintype.sum_sigma]
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => hv i y)).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact ht y

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Average
