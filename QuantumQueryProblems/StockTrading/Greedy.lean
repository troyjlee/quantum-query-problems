import QuantumQueryProblems.StockTrading.OrderedPair

/-!
# Greedy control flow

This module verifies exact-budget iteration given any selector satisfying the
best-eligible-pair interface. It does not assume a query bound for the selector.
-/

namespace QuantumQueryProblems.StockTrading

variable {n : ℕ}

def Feasible (market : Fin n → Quote) (k : ℕ) : Prop :=
  ∃ h : Holdings n, Legal market h ∧ changes h = 2 * k

theorem feasible_pred {market : Fin n → Quote} {k : ℕ} (hf : Feasible market (k + 1)) :
    Feasible market k := by
  obtain ⟨g, hg, hc⟩ := hf
  let idle : Holdings n := fun _ => false
  have hi : Legal market idle := by simp [Legal, idle, Quote.allows]
  have hz : changes idle = 0 := by simp [changes, idle]
  have hsum := changes_mix_delta hg hi Finset.univ
  rw [mix_univ, hz, hc] at hsum
  have he : ∃ a : Fin (n + 1), blockDelta g idle a = -1 := by
    by_contra! he
    have hnon : 0 ≤ ∑ a : Fin (n + 1), blockDelta g idle a := by
      apply Finset.sum_nonneg
      intro a _
      rcases blockDelta_cases hg hi a with ha | ha | ha
      · exact (he a ha).elim
      · omega
      · omega
    omega
  obtain ⟨a, ha⟩ := he
  have hmix := changes_mix_delta hg hi {a}
  rw [Finset.sum_singleton, ha, hc] at hmix
  exact ⟨mix g idle {a}, legal_mix hg hi {a}, by omega⟩

theorem optimalAt_idle (market : Fin n → Quote) :
    OptimalAt market 0 (fun _ => false) := by
  refine ⟨by simp [Legal, Quote.allows], by simp [changes], ?_⟩
  intro g hg hc
  have hstable (i : Fin n) : g i.castSucc = g i.succ := by
    have hle (j : Fin n) (hj : j ∈ (Finset.univ : Finset (Fin n))) :
        0 ≤ (if g j.castSucc = g j.succ then 0 else 1 : ℕ) := Nat.zero_le _
    have hb := Finset.single_le_sum hle (Finset.mem_univ i)
    change (if g i.castSucc = g i.succ then 0 else 1 : ℕ) ≤ changes g at hb
    by_contra hn
    simp [hn, hc] at hb
  simp [gain, Quote.reward, hstable]

/-- The selector is allowed to return any maximizer, including a negative one. -/
def SelectsBest (market : Fin n → Quote) (h : Holdings n) :
    Option (Fin n × Fin n) → Prop
  | none => ∀ a b, ¬Eligible market h a b
  | some (a, b) => Eligible market h a b ∧
      ∀ u v, Eligible market h u v → pairScore market h u v ≤ pairScore market h a b

def greedy (choose : Holdings n → Option (Fin n × Fin n)) : ℕ → Option (Holdings n)
  | 0 => some (fun _ => false)
  | k + 1 => do
      let h ← greedy choose k
      let (a, b) ← choose h
      pure (dayFlip h a b)

theorem greedy_correct (market : Fin n → Quote) (choose : Holdings n → Option (Fin n × Fin n))
    (hchoose : ∀ h, Legal market h → SelectsBest market h (choose h)) (k : ℕ) :
    match greedy choose k with
    | none => ¬Feasible market k
    | some h => OptimalAt market k h := by
  induction k with
  | zero => exact optimalAt_idle market
  | succ k ih =>
    cases he : greedy choose k with
    | none =>
      simp only [he] at ih
      simp only [greedy, he]
      exact fun hf => ih (feasible_pred hf)
    | some h =>
      simp only [he] at ih
      have hs := hchoose h ih.1
      cases hc : choose h with
      | none =>
        simp only [hc, SelectsBest] at hs
        have hr : greedy choose (k + 1) = none := by
          rw [greedy, he]
          change (do let p ← choose h; some (dayFlip h p.1 p.2)) = none
          rw [hc]
          rfl
        rw [hr]
        intro hf
        obtain ⟨a, b, hab, _⟩ := exists_optimal_dayFlip ih hf
        exact hs a b hab
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [hc, SelectsBest] at hs
        have hr : greedy choose (k + 1) = some (dayFlip h a b) := by
          rw [greedy, he]
          change (do let p ← choose h; some (dayFlip h p.1 p.2)) = _
          rw [hc]
          rfl
        rw [hr]
        have hb := (eligible_iff market ih.1 a b).mp hs.1
        have hf : Feasible market (k+1) := ⟨dayFlip h a b, hb.2.1, by rw [hb.2.2, ih.2.1]; omega⟩
        exact optimalAt_of_best_pair ih hf hs.1 hs.2

/-- The capped optimum is the best among the exact-budget outputs through t.
An infeasible exact budget contributes no candidate. -/
theorem exists_capped_from_greedy (market : Fin n → Quote)
    (choose : Holdings n → Option (Fin n × Fin n))
    (hchoose : ∀ h, Legal market h → SelectsBest market h (choose h)) (t : ℕ) :
    ∃ k ≤ t, ∃ h : Holdings n, greedy choose k = some h ∧
      Legal market h ∧ changes h = 2*k ∧
      ∀ j ≤ t, ∀ u : Holdings n, Legal market u → changes u = 2*j →
        gain market u ≤ gain market h := by
  classical
  let s := (Finset.range (t + 1)).biUnion fun k => (greedy choose k).toFinset
  have hmem (h : Holdings n) : h ∈ s ↔ ∃ k ≤ t, greedy choose k = some h := by
    simp [s]
  have hs : s.Nonempty := ⟨fun _ => false, (hmem _).mpr ⟨0, Nat.zero_le _, rfl⟩⟩
  obtain ⟨h, hh, hm⟩ := Finset.exists_max_image s (gain market) hs
  obtain ⟨k, hkt, hg⟩ := (hmem _).mp hh
  have hopt := greedy_correct market choose hchoose k
  rw [hg] at hopt
  refine ⟨k, hkt, h, hg, hopt.1, hopt.2.1, ?_⟩
  intro j hj u hu huc
  have hc := greedy_correct market choose hchoose j
  cases hx : greedy choose j with
  | none =>
    rw [hx] at hc
    exact (hc ⟨u, hu, huc⟩).elim
  | some v =>
    rw [hx] at hc
    exact (hc.2.2 u hu huc).trans (hm v ((hmem v).mpr ⟨j, hj, hx⟩))

/-- A finite reference selector, intentionally not used to claim a query
bound. The efficient tree must implement the same selector contract. -/
noncomputable def referenceChoice (market : Fin n → Quote) (h : Holdings n) :
    Option (Fin n × Fin n) := by
  classical
  let s := Finset.univ.filter fun p : Fin n × Fin n => Eligible market h p.1 p.2
  exact if hs : s.Nonempty then
    some (Finset.exists_max_image s (fun p => pairScore market h p.1 p.2) hs).choose
    else none

theorem referenceChoice_selectsBest (market : Fin n → Quote) (h : Holdings n) :
    SelectsBest market h (referenceChoice market h) := by
  classical
  unfold referenceChoice
  dsimp only
  split
  · rename_i hs
    have hp := (Finset.exists_max_image _ (fun p => pairScore market h p.1 p.2) hs).choose_spec
    exact ⟨(Finset.mem_filter.mp hp.1).2,
      fun u v he => hp.2 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
  · rename_i hs
    exact fun a b he => hs ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩

/-- An exact-budget reference algorithm is fully specified and verified,
including the infeasible case. -/
theorem reference_greedy_correct (market : Fin n → Quote) (k : ℕ) :
    match greedy (referenceChoice market) k with
    | none => ¬Feasible market k
    | some h => OptimalAt market k h :=
  greedy_correct market _ (fun h _ => referenceChoice_selectsBest market h) k

end QuantumQueryProblems.StockTrading
