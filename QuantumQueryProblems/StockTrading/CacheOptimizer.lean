import QuantumQueryProblems.StockTrading.CacheMarketFold

/-!
# Correctness of the cached stock optimizer
-/

namespace QuantumQueryProblems.StockTrading.Preopened

open CacheTree

abbrev StockCache (H : ℕ) := CacheTree (RawTile (Fin (2 ^ H))) Quote

def cachedNext {H : ℕ} (market : Fin (2 ^ H) → Quote)
    (load : Address → RawTile (Fin (2 ^ H))) (t : StockCache H) (h : Holdings (2 ^ H)) :
    Option (StockCache H × Holdings (2 ^ H)) :=
  (winnerPair (sweepCache t SweepState.idle).1.pair).map fun ij =>
    ((refine load H [] (some t) (dateRequests market ([], H) [ij.1,ij.2])).1,
      dayFlip h ij.1 ij.2)

def cachedGreedy {H : ℕ} (market : Fin (2 ^ H) → Quote)
    (load : Address → RawTile (Fin (2 ^ H))) (initial : StockCache H) :
    ℕ → Option (StockCache H × Holdings (2 ^ H))
  | 0 => some (initial, fun _ => false)
  | k + 1 => (cachedGreedy market load initial k).bind fun st => cachedNext market load st.1 st.2

/-- The exact reference transcript always returns an exact optimizer or
genuine infeasibility. This is not an operational quantum query bound. -/
theorem cachedGreedy_correct {H : ℕ} (market : Fin (2 ^ H) → Quote)
    (raw : Address → RawTile (Fin (2 ^ H))) (initial : StockCache H)
    (hinit : MarketCacheOK market (fun _ => false) raw ([], H) (rootFits H) initial)
    (hraw : ∀ a (ha : AddressFits (2 ^ H) a), raw a = referenceRawTile market (tileDates a ha))
    (k : ℕ) :
    match cachedGreedy market raw initial k with
    | none => ¬ Feasible market k
    | some (t,h) => OptimalAt market k h ∧ MarketCacheOK market h raw ([], H) (rootFits H) t := by
  induction k with
  | zero => exact ⟨optimalAt_idle market,hinit⟩
  | succ k ih =>
    cases he : cachedGreedy market raw initial k with
    | none =>
      rw [he] at ih
      simp only [cachedGreedy, he, Option.bind_none]
      exact fun h => ih (feasible_pred h)
    | some out =>
      obtain ⟨t,h⟩ := out
      rw [he] at ih
      cases hw : winnerPair (sweepCache t SweepState.idle).1.pair with
      | none =>
        simp only [cachedGreedy, he, Option.bind_some, Prod.fst, Prod.snd,
          cachedNext, hw, Option.map_none]
        intro hf
        obtain ⟨i,j,hij,_⟩ := exists_optimal_dayFlip ih.1 hf
        have hs := marketCache_selectsBest ih.2 ih.1.1 hraw
        rw [hw] at hs
        exact hs i j hij
      | some ends =>
        obtain ⟨i,j⟩ := ends
        simp only [cachedGreedy, he, Option.bind_some, Prod.fst, Prod.snd,
          cachedNext, hw, Option.map_some]
        exact marketCache_round ih.2 ih.1 hraw hw

/-- The best recorded prefix is a capped optimum, even when the exact
budget is infeasible or later increments are negative. -/
theorem exists_capped_from_cache {H : ℕ} (market : Fin (2 ^ H) → Quote)
    (raw : Address → RawTile (Fin (2 ^ H))) (initial : StockCache H)
    (hinit : MarketCacheOK market (fun _ => false) raw ([], H) (rootFits H) initial)
    (hraw : ∀ a (ha : AddressFits (2 ^ H) a), raw a = referenceRawTile market (tileDates a ha))
    (t : ℕ) :
    ∃ k ≤ t, ∃ c h, cachedGreedy market raw initial k = some (c,h) ∧
      Legal market h ∧ changes h = 2*k ∧
      ∀ j ≤ t, ∀ g, Legal market g → changes g = 2*j → gain market g ≤ gain market h := by
  classical
  let s := (Finset.range (t+1)).biUnion fun k => (cachedGreedy market raw initial k).toFinset
  have hm (o : StockCache H × Holdings (2 ^ H)) :
      o ∈ s ↔ ∃ k ≤ t, cachedGreedy market raw initial k = some o := by simp [s]
  have hs : s.Nonempty := ⟨(initial,fun _ => false), (hm _).mpr ⟨0,Nat.zero_le _,rfl⟩⟩
  obtain ⟨⟨c,h⟩, hm', hbest⟩ := Finset.exists_max_image s (fun v => gain market v.2) hs
  obtain ⟨k,hkt,he⟩ := (hm _).mp hm'
  have hok := cachedGreedy_correct market raw initial hinit hraw k
  rw [he] at hok
  refine ⟨k,hkt,c,h,he,hok.1.1,hok.1.2.1,?_⟩
  intro j hj g hg hcg
  have hjok := cachedGreedy_correct market raw initial hinit hraw j
  cases hx : cachedGreedy market raw initial j with
  | none =>
    rw [hx] at hjok
    exact (hjok ⟨g,hg,hcg⟩).elim
  | some v =>
    obtain ⟨u,w⟩ := v
    rw [hx] at hjok
    exact (hjok.1.2.2 g hg hcg).trans (hbest (u,w) ((hm _).mpr ⟨j,hj,hx⟩))

theorem addressOracle_reference {H n : ℕ} {σ : Type}
    (decode : σ → Quote) (x : Fin n → σ) :
    ∀ a (ha : AddressFits (2 ^ H) a), addressOracle decode a x =
      referenceRawTile (paddedDecode decode ∘ paddedLetters x) (tileDates a ha) :=
  fun a ha => addressOracle_correct decode a ha x

end QuantumQueryProblems.StockTrading.Preopened
