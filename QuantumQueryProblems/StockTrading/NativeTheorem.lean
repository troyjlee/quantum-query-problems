import QuantumQueryProblems.StockTrading.NativeOptimizer

/-! Read out exact and capped schedules, profits, and a native query bound. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open CacheTree QuantumQueryComplexity

noncomputable section

local instance {P : ℕ} : DecidableEq (RawTile (Fin P)) := Classical.decEq _

def cachedQuote {H : ℕ} (c : StockCache H) (i : Fin (2 ^ H)) : Quote :=
  (spentAt (localPath H i.val) (some c)).getD emptyQuote

theorem cachedGain_eq {H : ℕ} {market : Fin (2 ^ H) → Quote} {h : Holdings (2 ^ H)}
    {raw : Address → RawTile (Fin (2 ^ H))} {c : StockCache H}
    (hc : MarketCacheOK market h raw ([], H) (rootFits H) c) :
    gain (cachedQuote c) h = gain market h := by
  unfold gain
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : h i.castSucc = h i.succ
  · simp [Quote.reward, he]
  · have hd : (localPath H i.val).length = H := localPath_length _ _
    have hi : dayAt ([], H) (rootFits H) (localPath H i.val) hd = i := by
      apply Fin.ext
      change pathValue [] * 2 ^ H + pathValue (localPath H i.val) = i.val
      rw [localPath_value i.isLt]
      simp [pathValue]
    have hq := hc.2 (localPath H i.val) hd
    simp [hi, spentDays, he] at hq
    simp [cachedQuote, hq]

abbrev Candidate (H : ℕ) := ℤ × Holdings (2 ^ H)

def scoreEntry {k d : ℕ} (a : RunEntry k d) : Candidate (k + d) :=
  (gain (cachedQuote a.1.val) a.2, a.2)

def idleCandidate (H : ℕ) : Candidate H := (0, fun _ => false)

def bestCandidate {H : ℕ} (d : Candidate H) : List (Candidate H) → Candidate H
  | [] => d
  | a :: as => bestCandidate (if d.1 ≤ a.1 then a else d) as

theorem bestCandidate_spec {H : ℕ} (d : Candidate H) (as : List (Candidate H)) :
    bestCandidate d as ∈ d :: as ∧
      ∀ b ∈ d :: as, b.1 ≤ (bestCandidate d as).1 := by
  induction as generalizing d with
  | nil => simp [bestCandidate]
  | cons a as ih =>
    simp only [bestCandidate]
    split
    · rename_i ha
      obtain ⟨hm, hb⟩ := ih a
      exact ⟨List.mem_cons_of_mem _ hm, fun b h => (List.mem_cons.mp h).elim
        (fun e => e.symm ▸ ha.trans (hb a List.mem_cons_self)) (hb b)⟩
    · rename_i ha
      obtain ⟨hm, hb⟩ := ih d
      have ha' := (le_of_not_ge ha).trans (hb d List.mem_cons_self)
      have hin : ∀ c ∈ d :: as, c ∈ d :: a :: as := by
        intro c h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      refine ⟨hin _ hm, ?_⟩
      intro b h
      rcases List.mem_cons.mp h with hd | h
      · subst b
        exact hb d List.mem_cons_self
      · rcases List.mem_cons.mp h with rfl | h
        · exact ha'
        · exact hb b (List.mem_cons_of_mem _ h)

abbrev Answer (H : ℕ) := Option (Candidate H) × Candidate H

def readout {k d : ℕ} (r : Run k d) : Answer (k + d) :=
  (r.current.map scoreEntry, bestCandidate (idleCandidate (k + d)) (r.visited.map scoreEntry))

def stockResult {n k d : ℕ} {σ : Type} (decode : σ → Quote) (t : ℕ) (x : Fin n → σ) :
    Answer (k + d) := ((optimizerPlan decode t (readout (k := k) (d := d))).trace x).2

theorem stockResult_correct {n k d : ℕ} {σ : Type} (decode : σ → Quote) (t : ℕ)
    (x : Fin n → σ) :
    let market := inputMarket (H := k + d) decode x
    let a := stockResult (k := k) (d := d) decode t x
    (match a.1 with
    | none => ¬Feasible market t
    | some (v, h) => OptimalAt market t h ∧ v = gain market h) ∧
    (Legal market a.2.2 ∧ a.2.1 = gain market a.2.2 ∧
      (∃ j ≤ t, changes a.2.2 = 2 * j) ∧
      ∀ j ≤ t, ∀ h, Legal market h → changes h = 2 * j → gain market h ≤ a.2.1) := by
  dsimp only
  unfold stockResult
  rw [optimizerPlan_output]
  let m := inputMarket (H := k + d) decode x
  let f : Address → RawTile (Fin (2 ^ (k + d))) := fun a => addressOracle decode a x
  let c : OpenCache k d := refCache decode x
  let s := (refStep m f)^[t] (Run.start c)
  change _ ∧ _
  have hinit : MarketCacheOK m (fun _ => false) f ([], k + d) (rootFits (k + d)) c.val :=
    preopen_marketCacheOK m f k d [] (rootFits (k + d))
  have hgreedy := cachedGreedy_correct m f c.val hinit (addressOracle_reference decode x)
  have hcur := refRun_current m f c t
  have hmem := refRun_visited m f c t
  have hscore (a : RunEntry k d) (j : ℕ) (ha : cachedGreedy m f c.val j = some (forgetOpen a)) :
      OptimalAt m j a.2 ∧ (scoreEntry a).1 = gain m a.2 := by
    have h := hgreedy j
    rw [ha] at h
    exact ⟨h.1, cachedGain_eq h.2⟩
  change (match (readout s).1 with
    | none => ¬ Feasible m t
    | some (v, h) => OptimalAt m t h ∧ v = gain m h) ∧ _
  constructor
  · change (match s.current.map scoreEntry with
      | none => ¬ Feasible m t
      | some (v, h) => OptimalAt m t h ∧ v = gain m h)
    change s.current.map forgetOpen = _ at hcur
    cases hs : s.current with
    | none =>
      have he := hgreedy t
      rw [← hcur, hs] at he
      exact he
    | some e =>
      exact hscore e t (by simpa [hs] using hcur.symm)
  · let w := bestCandidate (idleCandidate (k + d)) (s.visited.map scoreEntry)
    change Legal m w.2 ∧ w.1 = gain m w.2 ∧ (∃ j ≤ t, changes w.2 = 2 * j) ∧
      ∀ j ≤ t, ∀ h, Legal m h → changes h = 2 * j → gain m h ≤ w.1
    obtain ⟨hw, hbest⟩ := bestCandidate_spec (idleCandidate (k + d)) (s.visited.map scoreEntry)
    have hv : Legal m w.2 ∧ w.1 = gain m w.2 ∧ ∃ j ≤ t, changes w.2 = 2 * j := by
      rcases List.mem_cons.mp hw with he | hm
      · rw [show w = idleCandidate (k + d) from he]
        exact ⟨(optimalAt_idle m).1, by simp [idleCandidate, gain, Quote.reward],
          ⟨0, Nat.zero_le _,(optimalAt_idle m).2.1⟩⟩
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
        have ham : forgetOpen a ∈ s.visited.map forgetOpen := List.mem_map.mpr ⟨a, ha, rfl⟩
        obtain ⟨j, hj, hj'⟩ := (hmem _).mp ham
        obtain ⟨hop, hv⟩ := hscore a j hj'
        rw [show w = scoreEntry a from he.symm]
        exact ⟨hop.1, hv, ⟨j, hj, hop.2.1⟩⟩
    refine ⟨hv.1, hv.2.1, hv.2.2, ?_⟩
    intro j hj h hh hc
    have hj' := hgreedy j
    cases he : cachedGreedy m f c.val j with
    | none =>
      rw [he] at hj'
      exact (hj' ⟨h, hh, hc⟩).elim
    | some a =>
      have ha : a ∈ s.visited.map forgetOpen := (hmem _).mpr ⟨j, hj, he⟩
      obtain ⟨b, hb, hb'⟩ := List.mem_map.mp ha
      obtain ⟨hop, hv⟩ := hscore b j (hb' ▸ he)
      have hl := hbest (scoreEntry b) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
      exact (hop.2.2 h hh hc).trans (hv ▸ hl)

/-- A single bounded-error algorithm returns both optimal witnessed values
(or exact-count infeasibility) from the original, unpadded oracle. -/
theorem qQuery_stockResult {n k d : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ (k + d)) (decode : σ → Quote) (t : ℕ) :
    (qQueryOn id (stockResult (n := n) (k := k) (d := d) decode t) (1/3) : ℝ) ≤
      uniformExtractionConstant * (1 + 2 * optimizerCost k d t) := by
  let _ : Nonempty (Answer (k + d)) := ⟨none, idleCandidate _⟩
  have hb := optimizerPlan_budget hn decode t (readout (k := k) (d := d))
  exact DescriptorPlan.qQuery_output hb (optimizerCost_nonneg k d t)

end

end QuantumQueryProblems.StockTrading.Preopened
