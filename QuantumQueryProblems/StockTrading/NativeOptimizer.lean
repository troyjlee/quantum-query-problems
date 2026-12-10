import QuantumQueryProblems.StockTrading.NativePlan

/-! Compose a uniform sequence of charged stock-trading rounds. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open CacheTree QuantumQueryComplexity

noncomputable section

local instance {H : ℕ} : DecidableEq (RawTile (Fin (2 ^ H))) := Classical.decEq _

abbrev RunEntry (k d : ℕ) := OpenCache k d × Holdings (2 ^ (k + d))

structure Run (k d : ℕ) where
  current : Option (RunEntry k d)
  visited : List (RunEntry k d)

def Run.start {k d : ℕ} (c : OpenCache k d) : Run k d :=
  ⟨some (c, fun _ => false), [(c, fun _ => false)]⟩

def Run.push {k d : ℕ} (r : Run k d) (a : Option (RunEntry k d)) : Run k d :=
  ⟨a, a.toList ++ r.visited⟩

def runStep {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (r : Run k d)
    (next : Run k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) :
    DescriptorPlan (Fin n) σ (Reply (k + d)) O :=
  match r.current with
  | none => next (r.push none)
  | some (c, h) =>
    match winnerPair (sweepCache c.val SweepState.idle).1.pair with
    | none => next (r.push none)
    | some (i, j) => updatePlan decode c i j fun c' => next (r.push (some (c', dayFlip h i j)))

def refStep {k d : ℕ} (market : Fin (2 ^ (k + d)) → Quote)
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) (r : Run k d) : Run k d :=
  match r.current with
  | none => r.push none
  | some (c, h) =>
    match winnerPair (sweepCache c.val SweepState.idle).1.pair with
    | none => r.push none
    | some (i, j) => r.push (some (openUpdate c (dateRequests market ([], k + d) [i, j]) raw,
        dayFlip h i j))

theorem runStep_output {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (r : Run k d)
    (next : Run k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) (x : Fin n → σ) :
    ((runStep decode r next).trace x).2 =
      ((next (refStep (inputMarket decode x) (fun a => addressOracle decode a x) r)).trace x).2 := by
  unfold runStep refStep
  cases r.current with
  | none => rfl
  | some ent =>
    obtain ⟨c, h⟩ := ent
    cases hw : winnerPair (sweepCache c.val SweepState.idle).1.pair with
    | none => simp [hw]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simpa only [hw] using (updatePlan_output decode c i j
        (fun c' => next (r.push (some (c', dayFlip h i j)))) x)

theorem updateCost_nonneg (k H : ℕ) : 0 ≤ updateCost k H := by
  unfold updateCost overhead
  positivity

theorem runStep_budget {n k d : ℕ} {σ O : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ (k + d)) (decode : σ → Quote) (r : Run k d)
    (next : Run k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) (c : ℝ)
    (hc : ∀ s, (next s).Budget c) :
    (runStep decode r next).Budget (updateCost k (k + d) + c) := by
  have hstop := DescriptorPlan.Budget.mono (hc (r.push none))
    (by linarith only [updateCost_nonneg k (k + d)] : c ≤ updateCost k (k + d) + c)
  unfold runStep
  cases r.current with
  | none => exact hstop
  | some ent =>
    obtain ⟨a, h⟩ := ent
    cases hw : winnerPair (sweepCache a.val SweepState.idle).1.pair with
    | none => simpa only [hw] using hstop
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simpa only [hw] using (updatePlan_budget hn decode a i j
        (fun c' => next (r.push (some (c', dayFlip h i j)))) c (fun _ => hc _))

def optimizerPlan {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (t : ℕ)
    (out : Run k d → O) : DescriptorPlan (Fin n) σ (Reply (k + d)) O :=
  initPlan decode fun c => DescriptorPlan.rounds (runStep decode) out t (Run.start c)

def refCache {n k d : ℕ} {σ : Type} (decode : σ → Quote) (x : Fin n → σ) :
    OpenCache k d :=
  ⟨preopen (fun a => addressOracle decode a x) k d [], openThrough_preopen _ _ _ _⟩

theorem optimizerPlan_output {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (t : ℕ)
    (out : Run k d → O) (x : Fin n → σ) :
    ((optimizerPlan decode t out).trace x).2 =
      out ((refStep (inputMarket decode x) (fun a => addressOracle decode a x))^[t]
        (Run.start (refCache decode x))) := by
  unfold optimizerPlan
  rw [initPlan_output]
  change ((DescriptorPlan.rounds (runStep decode) out t (Run.start (refCache decode x))).trace x).2 = _
  generalize Run.start (refCache (k := k) (d := d) decode x) = s
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [DescriptorPlan.rounds, runStep_output, Function.iterate_succ_apply, ih]

def optimizerCost (k d t : ℕ) : ℝ := 2 ^ d * placedRawCost k + t * updateCost k (k + d)

theorem optimizerCost_nonneg (k d t : ℕ) : 0 ≤ optimizerCost k d t :=
  add_nonneg (mul_nonneg (by positivity) (placedRawCost_nonneg k))
    (mul_nonneg (by positivity) (updateCost_nonneg k (k + d)))

theorem optimizerPlan_budget {n k d : ℕ} {σ O : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ (k + d)) (decode : σ → Quote) (t : ℕ) (out : Run k d → O) :
    (optimizerPlan (n := n) decode t out).Budget (optimizerCost k d t) := by
  apply initPlan_budget hn
  intro s
  exact DescriptorPlan.rounds_budget _ _ _ (runStep_budget hn decode) t (Run.start s)

def forgetOpen {k d : ℕ} (a : RunEntry k d) : StockCache (k + d) × Holdings (2 ^ (k + d)) :=
  (a.1.val, a.2)

theorem refStep_current {k d : ℕ} (market : Fin (2 ^ (k + d)) → Quote)
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) (r : Run k d) :
    (refStep market raw r).current.map forgetOpen =
      (r.current.map forgetOpen).bind (fun a => cachedNext market raw a.1 a.2) := by
  unfold refStep
  cases r.current with
  | none => rfl
  | some a =>
    obtain ⟨c, h⟩ := a
    unfold forgetOpen
    simp only [Option.map_some, Option.bind_some, cachedNext]
    cases winnerPair (sweepCache c.val SweepState.idle).1.pair <;> rfl

theorem refRun_current {k d : ℕ} (market : Fin (2 ^ (k + d)) → Quote)
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) (c : OpenCache k d) (t : ℕ) :
    (((refStep market raw)^[t] (Run.start c)).current.map forgetOpen) =
      cachedGreedy market raw c.val t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', refStep_current, ih]
    rfl

theorem refStep_visited {k d : ℕ} (market : Fin (2 ^ (k + d)) → Quote)
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) (r : Run k d) :
    (refStep market raw r).visited = (refStep market raw r).current.toList ++ r.visited := by
  unfold refStep
  cases r.current with
  | none => rfl
  | some a =>
    obtain ⟨c, h⟩ := a
    cases hw : winnerPair (sweepCache c.val SweepState.idle).1.pair <;> simp [hw, Run.push]

theorem refRun_visited {k d : ℕ} (market : Fin (2 ^ (k + d)) → Quote)
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) (c : OpenCache k d) (t : ℕ)
    (a : StockCache (k + d) × Holdings (2 ^ (k + d))) :
    a ∈ (((refStep market raw)^[t] (Run.start c)).visited.map forgetOpen) ↔
      ∃ j ≤ t, cachedGreedy market raw c.val j = some a := by
  induction t with
  | zero => simp [Run.start, cachedGreedy, forgetOpen, eq_comm]
  | succ t ih =>
    have he := refRun_current market raw c (t + 1)
    rw [Function.iterate_succ_apply'] at he
    rw [Function.iterate_succ_apply', refStep_visited, List.map_append, List.mem_append, ih]
    have hl : ∀ b : Option (RunEntry k d), a ∈ b.toList.map forgetOpen ↔ b.map forgetOpen = some a := by
      intro b
      cases b <;> simp [eq_comm]
    rw [hl, he]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨t + 1, le_rfl, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases h' : j = t + 1
      · exact Or.inl (h' ▸ h)
      · exact Or.inr ⟨j, by omega, h⟩

end

end QuantumQueryProblems.StockTrading.Preopened
