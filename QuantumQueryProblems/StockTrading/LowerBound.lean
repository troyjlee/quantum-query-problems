import QuantumQueryProblems.StockTrading.BinaryFamily
import QuantumQueryProblems.MinimumSTCut.Lower.Transfer

/-! # Native lower bounds for exact and capped stock trading -/

namespace QuantumQueryProblems.StockTrading.Lower

open QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut.Lower (hw ones)
open QuantumQueryProblems.MinimumSTCut.Lower (CountPromise count_lower_of_isLocal)
open Preopened (stockTrading stockTrading_correct PhysicalAnswer)

theorem binary_capped_readout {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (t : ℕ) :
    (stockTrading binaryQuote t (binaryWord (n := n) x)).2.1 = (min t (hw x) : ℕ) := by
  have h := (stockTrading_correct binaryQuote t (binaryWord (n := n) x)).2
  exact h.2.1.trans (capped_binary_profit hn x t _ h.1 h.2.2.1
    (fun j hj g hg hc => (h.2.2.2 j hj g hg hc).trans_eq h.2.1))

def exactReadout {n : ℕ} (a : PhysicalAnswer n) : ℤ :=
  (a.1.map Prod.fst).getD 0

theorem binary_exact_readout {m n : ℕ} (hn : 2 * m ≤ n) (x : Fin m → Bool) (t : ℕ) (ht : t ≤ m) :
    exactReadout (stockTrading binaryQuote t (binaryWord (n := n) x)) = (min t (hw x) : ℕ) := by
  have h := (stockTrading_correct binaryQuote t (binaryWord (n := n) x)).1
  cases he : (stockTrading binaryQuote t (binaryWord (n := n) x)).1 with
  | none =>
    rw [he] at h
    obtain ⟨g, hg, hc, _⟩ := exact_binary_exists (n := n) hn x t ht
    exact (h ⟨g, hg, hc⟩).elim
  | some a =>
    obtain ⟨v, g⟩ := a
    rw [he] at h
    unfold exactReadout
    rw [he]
    exact h.2.trans (exact_binary_profit hn x t ht g h.1)

private theorem zero_or_one_query {n m t q : ℕ} (hm : 0 < m) (ht : 0 < t)
    {O W : Type} [DecidableEq O] [Fintype W] [DecidableEq W]
    {A : QAlg (Fin n) Bool O W} {F : (Fin n → Bool) → O}
    (pay : O → ℤ)
    (hp : ∀ x : Fin m → Bool, pay (F (binaryWord x)) = (min t (hw x) : ℕ))
    (hA : ComputesWithErrorOn A q id F (1 / 3)) : 1 ≤ q := by
  by_contra! hq
  have h : q = 0 := by omega
  subst q
  let y := A.postcomp (fun o => decide (1 ≤ pay o))
  have hA' := hA.postcomp (fun o => decide (1 ≤ pay o))
  let x₀ : Fin m → Bool := fun _ => false
  let x₁ : Fin m → Bool := fun _ => true
  have h₀ : hw x₀ = 0 := by simp [hw, ones, x₀]
  have h₁ : hw x₁ = m := by simp [hw, ones, x₁]
  have he₀ : decide (1 ≤ pay (F (binaryWord x₀))) = false := by simp [hp, h₀]
  have he₁ : decide (1 ≤ pay (F (binaryWord x₁))) = true := by
    rw [hp, h₁]
    apply decide_eq_true
    exact_mod_cast (show 1 ≤ min t m from le_min ht hm)
  have hp₀ : 1 - 1 / 3 ≤ y.prob (binaryWord x₀) 0 false := by
    simpa only [id_eq, he₀] using hA' (binaryWord (n := n) x₀)
  have hp₁ : 1 - 1 / 3 ≤ y.prob (binaryWord x₁) 0 true := by
    simpa only [id_eq, he₁] using hA' (binaryWord (n := n) x₁)
  rw [QAlg.prob, QAlg.state_zero] at hp₀ hp₁
  have hstate := y.state_isQState (binaryWord (n := n) x₀) 0
  rw [QAlg.state_zero] at hstate
  have hsum := qProb_add_qProb_le_one hstate y.readout (show false ≠ true by decide)
  linarith

/-- An algorithm whose output carries the capped or exact profit on the
binary family needs the same lower bound regardless of its output type.
The high / low layers differ by two bits, reusing the proved cut-query
counting adversary without any loss in the local-encoding transfer. -/
theorem lower_of_binary_profit {n t q : ℕ} {O W : Type}
    [DecidableEq O] [Fintype W] [DecidableEq W]
    {A : QAlg (Fin n) Bool O W} {F : (Fin n → Bool) → O}
    (pay : O → ℤ)
    (hp : ∀ x : Fin (n / 2) → Bool, pay (F (binaryWord x)) = (min t (hw x) : ℕ))
    (hA : ComputesWithErrorOn A q id F (1 / 3)) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤ q := by
  let m := n / 2
  let u := min t m
  change Real.sqrt ((n : ℝ) * (u : ℝ)) / 408 ≤ q
  by_cases hu : u = 0
  · simp [hu]
  have hm : 0 < m := by have h := min_le_right t m; omega
  have ht : 0 < t := by have h := min_le_left t m; omega
  have hn : n ≤ 3 * m := by omega
  by_cases hsmall : m < 3
  · have hq := zero_or_one_query (m := m) hm ht pay hp hA
    have hle : (n:ℝ) * (u:ℝ) ≤ 16 := by
      have hnat : u ≤ 2 := (min_le_right _ _).trans (by omega)
      have hn' : n ≤ 6 := by omega
      have ha : (n : ℝ) ≤ 6 := by exact_mod_cast hn'
      have hb : (u : ℝ) ≤ 2 := by exact_mod_cast hnat
      have := mul_le_mul ha hb (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    have hs := Real.sqrt_le_sqrt hle
    rw [show Real.sqrt 16 = 4 by norm_num] at hs
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  · let d := min u ((m-1) / 2)
    have hd : 1 ≤ d := by
      apply le_min <;> omega
    have hdm : 2 * d + 1 ≤ m := by
      have hh := min_le_right u ((m-1) / 2)
      omega
    have hdt : d ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    have hud : u ≤ 4 * d := by
      rcases le_total u ((m-1) / 2) with h | h
      · dsimp [d]
        rw [min_eq_left h]
        omega
      · dsimp [d]
        rw [min_eq_right h]
        have hh := min_le_right t m
        omega
    let dec := fun o => decide ((d : ℤ) ≤ pay o)
    have hc : ComputesWithErrorOn (A.postcomp dec) q
        (fun x : CountPromise (Fin m) d => binaryWord x.1)
        (fun x => decide (hw x.1 = d + 1)) (1 / 3) := by
      intro z
      have hz : dec (F (binaryWord z.1)) = decide (hw z.1 = d + 1) := by
        unfold dec
        rw [hp]
        rcases z.2 with hh | hh
        · rw [decide_eq_true hh]
          exact decide_eq_true (by exact_mod_cast (le_min hdt (by omega : d ≤ hw z.1)))
        · rw [decide_eq_false (show hw z.1 ≠ d + 1 by omega)]
          apply decide_eq_false
          have hh' : min t (hw z.1) < d := lt_of_le_of_lt (min_le_right _ _) (by omega)
          exact not_le_of_gt (by exact_mod_cast hh')
      simpa only [id_eq, hz] using (hA.postcomp dec) (binaryWord (n := n) z.1)
    have hb : Real.sqrt ((m : ℝ) * (d : ℝ)) / 102 ≤ q := by
      have hh := count_lower_of_isLocal (U := Fin m) hd (by simpa using hdm)
        (binaryWord_local (n := n) hm) (A.postcomp dec) q hc
      simpa using hh
    have hn' : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hn
    have hu' : (u : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hud
    have hle : (n : ℝ) * (u : ℝ) ≤ 16 * ((m : ℝ) * (d : ℝ)) := by
      have hm' := mul_le_mul hn' hu' (by positivity) (by positivity)
      have hmd : 0 ≤ (m : ℝ) * (d : ℝ) := by positivity
      nlinarith only [hm', hmd]
    have hs := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num] at hs
    linarith

/-- Exact profit alone is hard for every positive feasible budget. -/
theorem qQuery_exactProfit_lower {n t : ℕ} (ht : t ≤ n / 2) :
    Real.sqrt ((n : ℝ) * t) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => exactReadout (stockTrading binaryQuote t x))
        (1 / 3) : ℝ) := by
  let f := fun x : Fin n → Bool => exactReadout (stockTrading binaryQuote t x)
  have hne : (QueryCounts id f (1 / 3)).Nonempty :=
    queryCounts_nonempty (fun _ _ he => congrArg f he) (by norm_num)
  obtain ⟨W, hW, hWE, A, hA⟩ := exists_computes_qQueryOn hne
  have hh := lower_of_binary_profit (n := n) (t := t) (A := A) (F := f) id
    (fun x => binary_exact_readout (by omega) x t ht) hA
  simpa [min_eq_left ht] using hh

/-- Capped profit alone remains hard even after the budget saturates. -/
theorem qQuery_cappedProfit_lower (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (fun x : Fin n → Bool => (stockTrading binaryQuote t x).2.1) (1 / 3) : ℝ) := by
  let f := fun x : Fin n → Bool => (stockTrading binaryQuote t x).2.1
  have hne : (QueryCounts id f (1 / 3)).Nonempty :=
    queryCounts_nonempty (fun _ _ he => congrArg f he) (by norm_num)
  obtain ⟨W, hW, hWE, A, hA⟩ := exists_computes_qQueryOn hne
  exact lower_of_binary_profit (n := n) (t := t) (A := A) (F := f) id
    (fun x => binary_capped_readout (by omega) x t) hA


/-- Direct lower bound for the very same combined output as the upper theorem. -/
theorem qQuery_binaryStockTrading_lower (n t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 408 ≤
      (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ) := by
  let f := stockTrading (n := n) binaryQuote t
  let _ : Nonempty (PhysicalAnswer n) := ⟨none, (0, fun _ => false)⟩
  have hne : (QueryCounts id f (1 / 3)).Nonempty :=
    queryCounts_nonempty (fun _ _ he => congrArg f he) (by norm_num)
  obtain ⟨W, hW, hWE, A, hA⟩ := exists_computes_qQueryOn hne
  exact lower_of_binary_profit (n := n) (t := t) (A := A) (F := f) (fun a => a.2.1)
    (fun x => binary_capped_readout (by omega) x t) hA

/-- The combined binary-price problem is tight up to absolute constants,
including capped budgets that exceed the number of possible trades. -/
theorem qQuery_binaryStockTrading_tight {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (stockTrading (n := n) binaryQuote t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 408 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r := by
  dsimp only
  refine ⟨qQuery_binaryStockTrading_lower n t, (Preopened.qQuery_stockTrading _ _).trans ?_⟩
  let u := min t (n / 2)
  have hu : 1 ≤ u := le_min ht (by omega)
  have hmin : min t n ≤ 3 * u := by
    dsimp [u]
    by_cases he : t ≤ n / 2
    · rw [min_eq_left he]
      have := min_le_left t n
      omega
    · rw [min_eq_right (by omega : n / 2 ≤ t)]
      have := min_le_right t n
      omega
  have hm : (↑(min t n) : ℝ) ≤ 3 * (u : ℝ) := by exact_mod_cast hmin
  have hprod : (n : ℝ) * (min t n : ℕ) ≤ 4 * ((n : ℝ) * u) := by
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ n)
    have hnn : 0 ≤ (n : ℝ) * u := by positivity
    nlinarith only [hh, hnn]
  have hs := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * u) := by
    have hnat : 1 ≤ n * u := Nat.mul_pos (by omega) (by omega)
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by exact_mod_cast hnat : (1 : ℝ) ≤ (n : ℝ) * u)
  have hc : 0 ≤ 104 * Preopened.overhead :=
    mul_nonneg (by norm_num) rawTileConstant_nonneg
  have hsub := mul_le_mul_of_nonneg_left hs hc
  have hC : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  rw [mul_assoc uniformExtractionConstant (1 + 208 * Preopened.overhead)]
  apply mul_le_mul_of_nonneg_left _ hC
  change 1 + 104 * Preopened.overhead * Real.sqrt ((n : ℝ) * (min t n : ℕ)) ≤
    (1 + 208 * Preopened.overhead) * Real.sqrt ((n : ℝ) * u)
  nlinarith only [h1, hsub]

/-- Exact trading above capacity is always infeasible, regardless of prices
or directional eligibility. -/
theorem exact_none_above_capacity {n : ℕ} {σ : Type} (decode : σ → Quote)
    (t : ℕ) (ht : n / 2 < t) (x : Fin n → σ) : (stockTrading decode t x).1 = none := by
  have h := (stockTrading_correct decode t x).1
  cases he : (stockTrading decode t x).1 with
  | none => rfl
  | some a =>
    obtain ⟨v, g⟩ := a
    rw [he] at h
    have hc := h.1.2.1
    have hn := Preopened.changes_le_days g
    omega

end QuantumQueryProblems.StockTrading.Lower
