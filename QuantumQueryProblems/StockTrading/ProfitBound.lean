import QuantumQueryProblems.StockTrading.LowerBound
import QuantumQueryProblems.StockTrading.Cardinality
import QuantumQueryComplexity.Quantum.AlphabetSimulation
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# The best profit alone is `Θ(√(n · min(t, ⌊n/2⌋)))`

`maxProfit market t` is the largest gain of a legal schedule with at most `t` transactions,
defined directly as a maximum over schedules. It is the capped value of every correct answer
(`maxProfit_eq`), so the upper bound for the full answer bounds it too. The binary lower bound
transfers to every finite alphabet with two letters that decode to the prices `0` and `1`, at
two queries per query, by the alphabet simulation of `QuantumQueryComplexity`.

`qQuery_maxProfit_prices_tight` is the bound for prices `{0, …, W}`, `W ≥ 1`, one price per day,
with constants that depend on neither `W` nor `n` nor `t`.
-/

namespace QuantumQueryProblems.StockTrading

open Finset
open QuantumQueryComplexity
open Preopened (stockTrading stockTrading_correct PhysicalAnswer AnswerOK)
open Lower (binaryQuote bit)

variable {n : ℕ}

/-- The schedule that never holds a share is legal, with no transactions. -/
theorem legal_idle (market : Fin n → Quote) : Legal market (fun _ => false) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp [Quote.allows]

/-- The schedule that never holds a share makes no change. -/
theorem changes_idle : changes (fun _ : Fin (n + 1) => false) = 0 := by
  simp [changes]

/-- A legal schedule changes its holding an even number of times. -/
theorem Legal.exists_changes_eq {market : Fin n → Quote} {h : Holdings n}
    (hl : Legal market h) : ∃ j, changes h = 2 * j := by
  have hm := changes_mod_two h
  simp only [hl.1, hl.2.1, ↓reduceIte] at hm
  exact ⟨changes h / 2, by omega⟩

open Classical in
/-- **The best profit `f(t)`**: the largest gain of a legal schedule with at most `t`
transactions, that is, with at most `2 t` changes of holding. -/
noncomputable def maxProfit (market : Fin n → Quote) (t : ℕ) : ℤ :=
  ((univ : Finset (Holdings n)).filter fun h => Legal market h ∧ changes h ≤ 2 * t).sup'
    ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, legal_idle market, by
      rw [changes_idle]; omega⟩⟩ (gain market)

/-- Every legal schedule with at most `t` transactions gains at most `maxProfit`. -/
theorem le_maxProfit {market : Fin n → Quote} {t : ℕ} {h : Holdings n} (hl : Legal market h)
    (hc : changes h ≤ 2 * t) : gain market h ≤ maxProfit market t := by
  classical
  unfold maxProfit
  exact Finset.le_sup' (gain market) (mem_filter.mpr ⟨mem_univ _, hl, hc⟩)

/-- Some legal schedule with at most `t` transactions gains exactly `maxProfit`. -/
theorem exists_maxProfit (market : Fin n → Quote) (t : ℕ) :
    ∃ h : Holdings n, Legal market h ∧ changes h ≤ 2 * t ∧ gain market h = maxProfit market t := by
  classical
  unfold maxProfit
  obtain ⟨h, hh, he⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Holdings n)).filter
    fun h => Legal market h ∧ changes h ≤ 2 * t) ⟨fun _ => false, mem_filter.mpr
      ⟨mem_univ _, legal_idle market, by rw [changes_idle]; omega⟩⟩ (gain market)
  obtain ⟨_, hl, hc⟩ := mem_filter.mp hh
  exact ⟨h, hl, hc, he.symm⟩

/-- The capped value of every correct answer is the best profit. -/
theorem maxProfit_eq {market : Fin n → Quote} {t : ℕ} {a : PhysicalAnswer n}
    (hok : AnswerOK market t a) : maxProfit market t = a.2.1 := by
  classical
  obtain ⟨_, hla, hva, ⟨ja, hja, hca⟩, hbest⟩ := hok
  apply le_antisymm
  · unfold maxProfit
    refine Finset.sup'_le _ _ fun h hh => ?_
    obtain ⟨_, hl, hc⟩ := mem_filter.mp hh
    obtain ⟨j, hj⟩ := hl.exists_changes_eq
    exact hbest j (by omega) h hl hj
  · rw [hva]
    unfold maxProfit
    exact Finset.le_sup' (gain market) (mem_filter.mpr ⟨mem_univ _, hla, by omega⟩)

/-- The answer of Theorem 1 contains the best profit. -/
theorem maxProfit_eq_stockTrading {σ : Type} (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    maxProfit (decode ∘ x) t = (stockTrading decode t x).2.1 :=
  maxProfit_eq (stockTrading_correct decode t x)

/-- **Upper bound** for the best profit alone, on every finite alphabet. -/
theorem qQuery_maxProfit_le {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote)
    (t : ℕ) :
    (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * Preopened.overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) := by
  have hf : (fun x : Fin n → σ => maxProfit (decode ∘ x) t) =
      fun x => (stockTrading decode t x).2.1 :=
    funext fun x => maxProfit_eq_stockTrading decode t x
  rw [hf]
  let _ : Nonempty (PhysicalAnswer n) := ⟨none, (0, fun _ => false)⟩
  have hpost := qQueryOn_postcomp_le (f := stockTrading (n := n) decode t) (read := id)
    (ε := 1 / 3) (fun a => a.2.1)
    (queryCounts_nonempty (fun _ _ he => congrArg _ he) (by norm_num))
  exact (show (qQueryOn id (fun x : Fin n → σ => (stockTrading decode t x).2.1) (1 / 3) : ℝ)
    ≤ _ by exact_mod_cast hpost).trans (Preopened.qQuery_stockTrading decode t)

/-- **Lower bound** for the best profit alone, on every finite alphabet with two letters that
decode to the prices `0` and `1`. -/
theorem qQuery_maxProfit_lower {σ : Type} [Fintype σ] [DecidableEq σ] (decode : σ → Quote)
    (e : Bool → σ) (he : ∀ b, decode (e b) = binaryQuote b) (t : ℕ) :
    Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) / 816 ≤
      (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ) := by
  let F := fun x : Fin n → σ => maxProfit (decode ∘ x) t
  have hlow := Lower.qQuery_cappedProfit_lower n t
  have heq : (fun y : Fin n → Bool => (stockTrading binaryQuote t y).2.1) =
      (fun y : Fin n → Bool => F (fun i => e (y i))) := by
    funext y
    have hm : (decode ∘ fun i => e (y i)) = binaryQuote ∘ y := by
      funext i
      simp [he]
    change _ = maxProfit (decode ∘ fun i => e (y i)) t
    rw [hm, maxProfit_eq_stockTrading]
  rw [heq] at hlow
  have hne : (QueryCounts (fun (y : Fin n → Bool) (i : Fin n) => e (id y i))
      (fun y : Fin n → Bool => F (fun i => e (y i))) (1 / 3)).Nonempty := by
    apply queryCounts_nonempty (fun x y hxy => by simp only [id] at hxy; simp [hxy])
      (by norm_num)
  have h1 := qQueryOn_alphabetMap_le (ι := Fin n) (σ := Bool) (τ := σ) e id
    (fun y : Fin n → Bool => F (fun i => e (y i))) (ε := 1 / 3) hne
  have h2 := qQueryOn_comp_read_le_qQuery (X := Fin n → Bool)
    (fun (y : Fin n → Bool) (i : Fin n) => e (y i)) F (ε := 1 / 3)
    (queryCounts_nonempty (fun _ _ h => congrArg F h) (by norm_num))
  have h3 : qQueryOn id (fun y : Fin n → Bool => F (fun i => e (y i))) (1 / 3) ≤
      2 * qQueryOn id F (1 / 3) := h1.trans (Nat.mul_le_mul_left 2 h2)
  have h4 : (qQueryOn id (fun y : Fin n → Bool => F (fun i => e (y i))) (1 / 3) : ℝ) ≤
      2 * (qQueryOn id F (1 / 3) : ℝ) := by exact_mod_cast h3
  have h5 := hlow.trans h4
  change _ ≤ (qQueryOn id F (1 / 3) : ℝ)
  linarith

/-- Theorem 1's bound in the form `C √(n · min(t, ⌊n/2⌋))`. -/
theorem upper_capacity_form {t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    uniformExtractionConstant * (1 + 104 * Preopened.overhead *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) ≤
      uniformExtractionConstant * (1 + 208 * Preopened.overhead) *
        Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ)) := by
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

/-- **The best profit is tight** up to absolute constants, on every finite alphabet with two
letters that decode to the prices `0` and `1`. -/
theorem qQuery_maxProfit_tight {t : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (e : Bool → σ) (he : ∀ b, decode (e b) = binaryQuote b)
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id (fun x : Fin n → σ => maxProfit (decode ∘ x) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r :=
  ⟨qQuery_maxProfit_lower decode e he t,
    (qQuery_maxProfit_le decode t).trans (upper_capacity_form hn ht)⟩

/-- A day with price `p`, at which one may buy or sell at that price. -/
def priceQuote (p : ℕ) : Quote := ⟨p, p, true, true⟩

/-- **The best profit with prices `{0, …, W}`** is `Θ(√(n · min(t, ⌊n/2⌋)))`, with constants that
depend on neither `W` nor `n` nor `t`. The input is a word of `n` prices, and one query returns
one price. -/
theorem qQuery_maxProfit_prices_tight {t W : ℕ} (hW : 1 ≤ W) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    let q := (qQueryOn id
      (fun x : Fin n → Fin (W + 1) => maxProfit (fun i => priceQuote (x i)) t) (1 / 3) : ℝ)
    let r := Real.sqrt ((n : ℝ) * (min t (n / 2) : ℕ))
    r / 816 ≤ q ∧ q ≤ uniformExtractionConstant * (1 + 208 * Preopened.overhead) * r := by
  have he : ∀ b, (fun p : Fin (W + 1) => priceQuote p.val)
      ((fun b => if b then ⟨1, by omega⟩ else 0) b) = binaryQuote b := by
    intro b
    cases b <;> simp [priceQuote, binaryQuote, bit]
  exact qQuery_maxProfit_tight (fun p : Fin (W + 1) => priceQuote p.val) _ he hn ht

end QuantumQueryProblems.StockTrading
