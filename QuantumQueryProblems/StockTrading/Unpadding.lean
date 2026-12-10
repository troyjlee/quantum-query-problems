import QuantumQueryProblems.StockTrading.AllSizes
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.ReadAll

/-! End-to-end stock trading on the original dates and native query oracle. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open QuantumQueryComplexity

noncomputable section

variable {n P : ℕ} {σ : Type}

def physicalHold (hn : n ≤ P) (h : Holdings P) : Holdings n :=
  h ∘ Fin.castLE (Nat.succ_le_succ hn)

def extendHold (g : Holdings n) : Holdings P :=
  fun i => if hi : i.val < n + 1 then g ⟨i.val, hi⟩ else false

def padMarket (decode : σ → Quote) (x : Fin n → σ) : Fin P → Quote :=
  paddedDecode decode ∘ paddedLetters x

theorem padMarket_real (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ) (i : Fin n) :
    padMarket decode x (Fin.castLE hn i) = decode (x i) := by
  simp [padMarket, paddedLetters, paddedDecode, i.isLt]

theorem padMarket_tail (decode : σ → Quote) (x : Fin n → σ) (i : Fin P) (hi : n ≤ i.val) :
    padMarket decode x i = emptyQuote := by
  simp [padMarket, paddedLetters, paddedDecode, emptyQuote, Nat.not_lt_of_ge hi]

theorem physicalHold_edge (hn : n ≤ P) (h : Holdings P) (i : Fin n) :
    physicalHold hn h i.castSucc = h (Fin.castLE hn i).castSucc ∧
      physicalHold hn h i.succ = h (Fin.castLE hn i).succ := ⟨rfl, rfl⟩

theorem padLegal_fixed (decode : σ → Quote) (x : Fin n → σ)
    (h : Holdings P) (hl : Legal (padMarket decode x) h) (i : Fin P) (hi : n ≤ i.val) :
    h i.castSucc = h i.succ := by
  have hh := hl.2.2 i
  rw [padMarket_tail decode x i hi] at hh
  by_contra he
  cases hv : h i.succ <;> simp [Quote.allows, hv, emptyQuote] at hh <;> exact he (hh.trans hv.symm)

theorem padLegal_tailFalse (decode : σ → Quote) (x : Fin n → σ)
    (h : Holdings P) (hl : Legal (padMarket decode x) h) (v : Fin (P + 1)) (hv : n ≤ v.val) :
    h v = false := by
  have step : ∀ (r : ℕ) (j : Fin (P + 1)), n ≤ j.val → j.val + r = P → h j = false := by
    intro r
    induction r with
    | zero =>
      intro j _ hj
      have he : j = Fin.last P := Fin.ext (by simpa using hj)
      simpa [he] using hl.2.1
    | succ r ih =>
      intro j hj he
      let i : Fin P := ⟨j.val, by omega⟩
      have ha : i.castSucc = j := Fin.ext rfl
      have hb : i.succ.val + r = P := by simpa [i] using show j.val + 1 + r = P by omega
      rw [← ha, padLegal_fixed decode x h hl i hj]
      exact ih i.succ (by simp [i]; omega) hb
  exact step (P-v.val) v hv (by have := v.isLt; omega)

theorem physicalHold_legal (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (h : Holdings P) (hl : Legal (padMarket decode x) h) :
    Legal (decode ∘ x) (physicalHold hn h) := by
  refine ⟨hl.1, padLegal_tailFalse decode x h hl _ (by simp), ?_⟩
  intro i
  have hh := hl.2.2 (Fin.castLE hn i)
  rw [padMarket_real hn decode x] at hh
  exact hh

theorem extendHold_legal (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (g : Holdings n) (hl : Legal (decode ∘ x) g) :
    Legal (padMarket decode x) (extendHold g : Holdings P) := by
  constructor
  · simpa [extendHold] using hl.1
  constructor
  · by_cases hP : P < n + 1
    · have he : P = n := by omega
      subst P
      have he : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      simpa [extendHold, he] using hl.2.1
    · simp [extendHold, hP]
  intro i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have he : Fin.castLE hn j = i := Fin.ext rfl
    rw [← he, padMarket_real hn decode x]
    have h1 : ((Fin.castLE hn j).castSucc).val < n + 1 := by simp
    have h2 : ((Fin.castLE hn j).succ).val < n + 1 := by simp
    simp only [extendHold, dite_eq_left h1, dite_eq_left h2]
    exact hl.2.2 j
  · have hd : (extendHold g : Holdings P) i.castSucc = false := by
      by_cases hj : i.val < n + 1
      · have he : i.val = n := by omega
        have hf : (⟨i.val, hj⟩ : Fin (n + 1)) = Fin.last n := Fin.ext he
        simpa [extendHold, hj, hf] using hl.2.1
      · simp [extendHold, hj]
    have hf : (extendHold g : Holdings P) i.succ = false := by
      simp [extendHold, show ¬i.val + 1 < n + 1 by omega]
    simp [hd, hf, Quote.allows]

theorem physical_extendHold (hn : n ≤ P) (g : Holdings n) :
    physicalHold hn (extendHold g : Holdings P) = g := by
  funext i
  simp [physicalHold, extendHold, i.isLt]

theorem sum_physical {A : Type} [AddCommMonoid A] (hn : n ≤ P) (f : Fin P → A)
    (hf : ∀ i, n ≤ i.val → f i = 0) :
    (∑ i : Fin P, f i) = ∑ i : Fin n, f (Fin.castLE hn i) := by
  change (∑ i : Fin P, f i) = ∑ i : Fin n, f ((Fin.castLEEmb hn) i)
  rw [← Finset.sum_map (f := f) (s := Finset.univ) (Fin.castLEEmb hn)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf i
  by_contra! h
  apply hi
  exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

theorem physicalHold_changes_gain (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (h : Holdings P) (hl : Legal (padMarket decode x) h) :
    changes (physicalHold hn h) = changes h ∧
      gain (decode ∘ x) (physicalHold hn h) = gain (padMarket decode x) h := by
  constructor
  · unfold changes
    rw [sum_physical hn _ (fun i hi => ite_eq_left (padLegal_fixed decode x h hl i hi))]
    rfl
  · unfold gain
    rw [sum_physical hn _ (fun i hi => by simp [Quote.reward, padLegal_fixed decode x h hl i hi])]
    apply Finset.sum_congr rfl
    intro i _
    rw [padMarket_real hn decode x]
    rfl


theorem physicalHold_optimal (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (t : ℕ) (h : Holdings P) (hh : OptimalAt (padMarket decode x) t h) :
    OptimalAt (decode ∘ x) t (physicalHold hn h) := by
  have hp := physicalHold_changes_gain hn decode x h hh.1
  refine ⟨physicalHold_legal hn decode x h hh.1, hp.1.trans hh.2.1,?_⟩
  intro g hg hc
  have hlg := extendHold_legal hn decode x g hg
  have hpg := physicalHold_changes_gain hn decode x (extendHold g) hlg
  rw [physical_extendHold hn g] at hpg
  rw [hp.2, hpg.2]
  exact hh.2.2 _ hlg (hpg.1.symm.trans hc)

theorem physical_no_feasible (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (t : ℕ) (hh : ¬Feasible (padMarket (P := P) decode x) t) : ¬Feasible (decode ∘ x) t := by
  rintro ⟨g, hg, hc⟩
  have hl := extendHold_legal hn decode x g hg
  have hp := (physicalHold_changes_gain hn decode x (extendHold g) hl).1
  rw [physical_extendHold hn g] at hp
  exact hh ⟨extendHold g, hl, hp.symm.trans hc⟩

abbrev PhysicalCandidate (n : ℕ) := ℤ × Holdings n
abbrev PhysicalAnswer (n : ℕ) := Option (PhysicalCandidate n) × PhysicalCandidate n

def forgetPadding (hn : n ≤ P) (a : PhysicalAnswer P) : PhysicalAnswer n :=
  let g := fun (p : PhysicalCandidate P) => (p.1, physicalHold hn p.2)
  (a.1.map g, g a.2)

def AnswerOK (m : Fin n → Quote) (t : ℕ) (a : PhysicalAnswer n) : Prop :=
  (match a.1 with
  | none => ¬Feasible m t
  | some (v, h) => OptimalAt m t h ∧ v = gain m h) ∧
  (Legal m a.2.2 ∧ a.2.1 = gain m a.2.2 ∧
    (∃ j ≤ t, changes a.2.2 = 2 * j) ∧
    ∀ j ≤ t, ∀ h, Legal m h → changes h = 2 * j → gain m h ≤ a.2.1)

theorem forgetPadding_correct (hn : n ≤ P) (decode : σ → Quote) (x : Fin n → σ)
    (t : ℕ) (a : PhysicalAnswer P) (ha : AnswerOK (padMarket decode x) t a) :
    AnswerOK (decode ∘ x) t (forgetPadding hn a) := by
  obtain ⟨h1, h2, hv, ⟨j, hj, hc⟩, hb⟩ := ha
  have hp := physicalHold_changes_gain hn decode x a.2.2 h2
  refine ⟨?_, physicalHold_legal hn decode x a.2.2 h2, hv.trans hp.2.symm,
    ⟨j, hj, hp.1.trans hc⟩, ?_⟩
  · change (match a.1.map _ with
      | none => ¬Feasible (decode ∘ x) t
      | some (v, h) => OptimalAt (decode ∘ x) t h ∧ v = gain (decode ∘ x) h)
    cases he : a.1 with
    | none =>
      rw [he] at h1
      show ¬Feasible (decode ∘ x) t
      exact physical_no_feasible hn decode x t h1
    | some b =>
      obtain ⟨v, h⟩ := b
      rw [he] at h1
      have hp := physicalHold_changes_gain hn decode x h h1.1.1
      exact ⟨physicalHold_optimal hn decode x t h h1.1, h1.2.trans hp.2.symm⟩
  · intro l hl h hh hc
    have he := extendHold_legal hn decode x h hh
    have hp := physicalHold_changes_gain hn decode x (extendHold h) he
    rw [physical_extendHold hn h] at hp
    rw [hp.2]
    exact hb l hl _ he (hp.1.symm.trans hc)

theorem stock_padded_size {t : ℕ} (ht : t ≤ n) :
    n ≤ 2 ^ (blockHeight n t + topDepth t) := by
  rw [total_height ht]
  exact Nat.le_pow_clog (by decide) n

def stockPhysical {t : ℕ} (ht : t ≤ n) (decode : σ → Quote) (x : Fin n → σ) :
    PhysicalAnswer n := forgetPadding (stock_padded_size ht) (stockResultAll decode t x)

theorem stockPhysical_correct {t : ℕ} (ht : t ≤ n) (decode : σ → Quote) (x : Fin n → σ) :
    AnswerOK (decode ∘ x) t (stockPhysical ht decode x) := by
  unfold stockPhysical
  apply forgetPadding_correct
  by_cases h : t = 0
  · subst t
    have hh := optimalAt_idle (padMarket (P := 2 ^ (blockHeight n 0 + topDepth 0)) decode x)
    refine ⟨⟨hh, by simp [stockResultAll, idleCandidate, gain, Quote.reward]⟩,
      hh.1, by simp [stockResultAll, idleCandidate, gain, Quote.reward],
      ⟨0, le_rfl, hh.2.1⟩, ?_⟩
    intro j hj g hg hc
    have he : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    have hb := hh.2.2 g hg hc
    simpa [stockResultAll, idleCandidate, gain, Quote.reward] using hb
  · unfold stockResultAll
    rw [ite_eq_right h]
    obtain ⟨he, hc⟩ := stockResult_correct (k := blockHeight n t) (d := topDepth t) decode t x
    refine ⟨?_, hc⟩
    cases hs : (stockResult (k := blockHeight n t) (d := topDepth t) decode t x).1 with
    | none => simpa only [hs, inputMarket, padMarket] using he
    | some b =>
      obtain ⟨v, hb⟩ := b
      simpa only [hs, inputMarket, padMarket] using he

theorem qQuery_stockPhysical {t : ℕ} [Fintype σ] [DecidableEq σ]
    (ht : t ≤ n) (decode : σ → Quote) :
    (qQueryOn id (stockPhysical ht decode) (1/3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead (blockHeight n t) *
        Real.sqrt ((n:ℝ) * t)) := by
  let _ : Nonempty (Answer (blockHeight n t + topDepth t)) := ⟨none, idleCandidate _⟩
  have hpost := qQueryOn_postcomp_le (f := stockResultAll (n := n) decode t)
    (read := id) (ε := 1/3) (forgetPadding (stock_padded_size ht))
    (queryCounts_nonempty (fun _ _ he => congrArg _ he) (by norm_num))
  exact (show (qQueryOn id (stockPhysical ht decode) (1/3) : ℝ) ≤ _ by
    exact_mod_cast hpost).trans (qQuery_stockResultAll ht decode)


theorem changes_le_days (h : Holdings n) : changes h ≤ n := by
  unfold changes
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> omega
    _ = n := by simp

/-- Execute one bounded-error run for both budget conventions. The exact
answer is absent precisely for infeasible budgets; each present answer is
its optimal gain together with a schedule on the original dates. -/
def stockTrading (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) : PhysicalAnswer n :=
  let a := stockPhysical (Nat.min_le_right t n) decode x
  (if t ≤ n then a.1 else none, a.2)

theorem stockTrading_correct (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    AnswerOK (decode ∘ x) t (stockTrading decode t x) := by
  have h := stockPhysical_correct (Nat.min_le_right t n) decode x
  by_cases ht : t ≤ n
  · have he : stockTrading decode t x = stockPhysical (Nat.min_le_right t n) decode x := by
      simp [stockTrading, ht]
    rw [he]
    simpa only [Nat.min_eq_left ht] using h
  · obtain ⟨_, hl, hv, ⟨j, hj, hc⟩, hb⟩ := h
    unfold stockTrading AnswerOK
    refine ⟨?_, hl, hv, ⟨j, hj.trans (Nat.min_le_left _ _), hc⟩, ?_⟩
    · simp only [ite_eq_right ht]
      rintro ⟨g, _, hg⟩
      have hn := changes_le_days g
      omega
    · intro l hl' g hg hc
      apply hb l _ g hg hc
      have hn := changes_le_days g
      omega

/-- Native whole-letter queries on n dates, with no dependence on quote
magnitude or alphabet cardinality. Clipping only affects the cost; the
correctness theorem still uses the originally requested exact/capped budget. -/
theorem qQuery_stockTrading [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (t : ℕ) :
    (qQueryOn id (stockTrading (n := n) decode t) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 104 * overhead (blockHeight n (min t n)) *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) := by
  let _ : Nonempty (PhysicalAnswer n) := ⟨none, (0, fun _ => false)⟩
  let f := stockPhysical (Nat.min_le_right t n) decode
  have hpost := qQueryOn_postcomp_le (f := f) (read := id) (ε := 1/3)
    (fun a => (if t ≤ n then a.1 else none, a.2))
    (queryCounts_nonempty (fun _ _ he => congrArg _ he) (by norm_num))
  exact (show (qQueryOn id (stockTrading (n := n) decode t) (1/3) : ℝ) ≤ _ by
    exact_mod_cast hpost).trans (qQuery_stockPhysical (Nat.min_le_right t n) decode)


/-- The query bound is witnessed by a native quantum algorithm with a
worst-case query budget and pointwise error at most one third. -/
theorem exists_stockTrading_algorithm [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (t : ℕ) :
    ∃ (q : ℕ) (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) σ (PhysicalAnswer n) W),
      ComputesWithErrorOn A q id (stockTrading decode t) (1 / 3) ∧
      (q : ℝ) ≤ uniformExtractionConstant * (1 + 104 * overhead (blockHeight n (min t n)) *
        Real.sqrt ((n : ℝ) * (min t n : ℕ))) := by
  let _ : Nonempty (PhysicalAnswer n) := ⟨none, (0, fun _ => false)⟩
  have he : (QueryCounts id (stockTrading (n := n) decode t) (1 / 3)).Nonempty :=
    queryCounts_nonempty (fun _ _ h => congrArg _ h) (by norm_num)
  obtain ⟨W, hW, hEq, A, hA⟩ := exists_computes_qQueryOn he
  exact ⟨_, W, hW, hEq, A, hA, qQuery_stockTrading decode t⟩

end

end QuantumQueryProblems.StockTrading.Preopened
