import QuantumQueryProblems.StockTrading.CacheDates

/-!
# Correctness of sweeping the actual addressed cache
-/

namespace QuantumQueryProblems.StockTrading.Preopened

open WitnessScan

def tileDates {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) : List (Fin P) :=
  (List.finRange (2 ^ a.2)).map (tileIndex a hf)

theorem tileDates_split {P H : ℕ} (p : List Bool) (hf : AddressFits P (p,H+1)) :
    tileDates (p ++ [false],H) (fits_child P p H false hf) ++
      tileDates (p ++ [true],H) (fits_child P p H true hf) = tileDates (p,H+1) hf := by
  apply (List.map_inj_right (f := fun i : Fin P => i.val) (fun _ _ h => Fin.ext h)).mp
  rw [List.map_append]
  exact (congrArg₂ List.append (tileIndex_values (p ++ [false],H) (fits_child P p H false hf))
    (tileIndex_values (p ++ [true],H) (fits_child P p H true hf))).trans
      ((addressDays_split p H).trans (tileIndex_values (p,H+1) hf).symm)

def tileFirst {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) : Fin P :=
  tileIndex a hf ⟨0, by positivity⟩

def tileLast {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) : Fin P :=
  tileIndex a hf ⟨2 ^ a.2 - 1, Nat.sub_lt (by positivity) (by decide)⟩

theorem tileFirst_val {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) :
    (tileFirst a hf).val = pathValue a.1 * 2 ^ a.2 := by
  unfold tileFirst tileIndex shiftedIndex
  simp

theorem tileLast_val {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) :
    (tileLast a hf).val = pathValue a.1 * 2 ^ a.2 + (2 ^ a.2 - 1) := rfl

theorem tileDates_bounds {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) (i : Fin P)
    (hi : i ∈ tileDates a hf) :
    pathValue a.1 * 2 ^ a.2 ≤ i.val ∧ i.val < pathValue a.1 * 2 ^ a.2 + 2 ^ a.2 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  have hh := j.isLt
  change _ ≤ _ + j.val ∧ _ + j.val < _
  omega

/-- Sweeping an actual valid addressed cache yields the exact reference
summary on every covered day. The second component is correct at the
following day when that day exists (it is not needed after the last tile). -/
theorem CacheTree.marketCache_sweep {P : ℕ} {market : Fin P → Quote} {holding : Holdings P}
    {raw : Address → RawTile (Fin P)}
    (h : ℕ) (p : List Bool) (hf : AddressFits P (p,h)) (t : CacheTree (RawTile (Fin P)) Quote)
    (hok : MarketCacheOK market holding raw (p,h) hf t)
    (hraw : ∀ a (ha : AddressFits P a), raw a = referenceRawTile market (tileDates a ha)) :
    let result := sweepCache t (dayState market holding (tileFirst (p,h) hf))
    result.1 = summarize (((tileDates (p,h) hf).map (marketLetter market holding)).map Letter.toScan) ∧
      ∀ j : Fin P, j.val = pathValue p * 2 ^ h + 2 ^ h → result.2 = dayState market holding j := by
  induction h generalizing p t with
  | zero =>
    cases t with
    | raw x =>
      have hx : x = raw (p,0) := by exact hok.1
      rw [hraw (p,0) hf] at hx
      have hc := raw_cache_is_clear hok (tileFirst (p,0) hf)
        (by rw [tileFirst_val]) (by rw [tileFirst_val]; simp)
      have hdates : tileDates (p,0) hf = [tileFirst (p,0) hf] := by
        simp [tileDates, List.finRange_succ, tileFirst]; rfl
      rw [hdates] at hx ⊢
      simp only [sweepCache, FrontierItem.eval]
      constructor
      · rw [hx]
        exact referenceRawTile_current market holding _ (a := tileFirst (p,0) hf)
          (b := tileFirst (p,0) hf)
          (by intro i hi; simp only [List.mem_singleton] at hi; subst i; exact ⟨le_rfl,le_rfl,hc⟩)
          (fun _ h₁ h₂ => (not_lt_of_ge h₁ h₂).elim)
      · intro j hj
        apply dayState_clear market holding _ hc
        rw [tileFirst_val]
        simpa using hj
    | spent q =>
      have he := hok.2 [] rfl
      have hdate : dayAt (p,0) hf [] rfl = tileFirst (p,0) hf := rfl
      have hx : tileDates (p,0) hf = [tileFirst (p,0) hf] := by
        simp [tileDates, List.finRange_succ, tileFirst]; rfl
      rw [hdate] at he
      simp only [spentAt] at he
      have hm : tileFirst (p,0) hf ∈ spentDays holding := by
        by_contra h
        simp [h] at he
      have hquote : q = market (tileFirst (p,0) hf) := by simpa [hm] using he
      have ht : holding (tileFirst (p,0) hf).castSucc ≠ holding (tileFirst (p,0) hf).succ :=
        (Finset.mem_filter.mp hm).2
      rw [hx,hquote]
      simp only [sweepCache,List.map_cons,List.map_nil,summarize_cons,summarize_nil,merge_empty]
      refine ⟨(marketLetter_spent market holding _ ht).symm, ?_⟩
      intro j hj
      apply dayState_step market holding _ ht
      rw [tileFirst_val]
      simpa using hj
    | fork l r => exact False.elim hok.1
  | succ h ih =>
    cases t with
    | raw x =>
      let a := tileFirst (p,h+1) hf
      let b := tileLast (p,h+1) hf
      have hx : x = raw (p,h+1) := by exact hok.1
      rw [hraw (p,h+1) hf] at hx
      have clear (i : Fin P) (hai : a ≤ i) (hib : i ≤ b) :
          holding i.castSucc = holding i.succ := by
        apply raw_cache_is_clear hok
        · simpa [a, tileFirst_val, Fin.le_def] using hai
        · have hb := tileLast_val (p,h+1) hf
          have hh : 0 < (2 : ℕ)^(h+1) := by positivity
          change i.val ≤ b.val at hib
          rw [show b.val = pathValue p * 2 ^ (h + 1) + (2 ^ (h + 1) - 1) from hb] at hib
          change i.val < pathValue p * 2 ^ (h + 1) + 2 ^ (h + 1)
          omega
      have hc (i : Fin P) (hi : i ∈ tileDates (p,h+1) hf) :
          a ≤ i ∧ i ≤ b ∧ holding i.castSucc = holding i.succ := by
        obtain ⟨hl,hu⟩ := tileDates_bounds _ _ i hi
        have ha : a ≤ i := by simpa [a, tileFirst_val, Fin.le_def] using hl
        have hb : i ≤ b := by
          change i.val ≤ (tileLast (p,h+1) hf).val
          rw [tileLast_val]
          simp only at *
          omega
        exact ⟨ha,hb,clear i ha hb⟩
      simp only [sweepCache, FrontierItem.eval]
      constructor
      · rw [hx]
        exact referenceRawTile_current market holding _ hc (fun d ha hb => clear d ha hb.le)
      · intro j hj
        have ha : a ≤ j := by
          change a.val ≤ j.val
          rw [show a.val = pathValue p * 2 ^ (h+1) from tileFirst_val _ _, hj]
          exact Nat.le_add_right _ _
        have hcl (d : Fin P) (hd : a ≤ d) (hj' : d < j) :
            holding d.castSucc = holding d.succ := by
          apply raw_cache_is_clear hok
          · simpa [a, tileFirst_val, Fin.le_def] using hd
          · exact (show d.val < j.val from hj') |>.trans_le hj.le
        simp only [dayState, SweepState.mk.injEq]
        exact ⟨(held_constant_on_clear holding hcl j ha le_rfl).symm,
          spentOffset_eq_of_no_transitions market holding ha hcl⟩
    | spent q => exact False.elim (by have hc : h + 1 = 0 := hok.1; omega)
    | fork l r =>
      let hf₀ := fits_child P p h false hf
      let hf₁ := fits_child P p h true hf
      let a := tileFirst (p,h+1) hf
      let a₀ := tileFirst (p ++ [false],h) hf₀
      let a₁ := tileFirst (p ++ [true],h) hf₁
      have ha₀ : a = a₀ := by
        apply Fin.ext
        dsimp [a,a₀]
        rw [tileFirst_val, tileFirst_val, pathValue_snoc, pow_succ]
        simp
        ring
      have ha₁ : a₁.val = pathValue (p ++ [false]) * 2 ^ h + 2 ^ h := by
        dsimp [a₁]
        rw [tileFirst_val, pathValue_snoc, pathValue_snoc]
        simp
        ring
      have hend : pathValue (p ++ [true]) * 2 ^ h + 2 ^ h =
          pathValue p * 2 ^ (h+1) + 2 ^ (h+1) := by
        rw [pathValue_snoc, pow_succ]
        simp
        ring
      obtain ⟨hl,hls⟩ := ih (p ++ [false]) hf₀ l (marketCache_child hok false)
      obtain ⟨hr,hrs⟩ := ih (p ++ [true]) hf₁ r (marketCache_child hok true)
      have hstate := hls a₁ ha₁
      change (merge (sweepCache l (dayState market holding a)).1
        (sweepCache r (sweepCache l (dayState market holding a)).2).1 = _) ∧
        ∀ j : Fin P, j.val = pathValue p * 2 ^ (h + 1) + 2 ^ (h + 1) →
          (sweepCache r (sweepCache l (dayState market holding a)).2).2 = dayState market holding j
      rw [ha₀, hstate, hl, hr, ← tileDates_split p hf]
      constructor
      · simp only [List.map_append, summarize_append]
      · intro j hj
        exact hrs j (hj.trans hend.symm)

def rootFits (H : ℕ) : AddressFits (2 ^ H) ([],H) := by
  simp [AddressFits, pathValue]

theorem rootDates (H : ℕ) :
    tileDates ([],H) (rootFits H) = List.finRange (2 ^ H) := by
  unfold tileDates
  have he : tileIndex ([],H) (rootFits H) = id := by
    funext i
    apply Fin.ext
    simp [tileIndex, shiftedIndex, pathValue]
  rw [he, List.map_id]

theorem root_idle {H : ℕ} {market : Fin (2 ^ H) → Quote} {holding : Holdings (2 ^ H)}
    (hh : Legal market holding) :
    dayState market holding (tileFirst ([],H) (rootFits H)) = SweepState.idle := by
  have hf : (tileFirst ([],H) (rootFits H)).val = 0 := by simp [tileFirst_val, pathValue]
  have hh₁ : (tileFirst ([],H) (rootFits H)).castSucc = 0 := Fin.ext hf
  unfold dayState SweepState.idle spentOffset
  rw [hh₁, hh.1]
  have hnot (i : Fin (2 ^ H)) : ¬i < tileFirst ([],H) (rootFits H) := by
    change ¬i.val < (tileFirst ([],H) (rootFits H)).val
    rw [hf]
    exact Nat.not_lt_zero _
  simp [hnot]

/-- The concrete, well-formed root cache supplies the actual stock selector. -/
theorem CacheTree.marketCache_selectsBest {H : ℕ} {market : Fin (2 ^ H) → Quote}
    {holding : Holdings (2 ^ H)} {raw : Address → RawTile (Fin (2 ^ H))}
    {t : CacheTree (RawTile (Fin (2 ^ H))) Quote}
    (hok : MarketCacheOK market holding raw ([],H) (rootFits H) t) (hh : Legal market holding)
    (hraw : ∀ a (ha : AddressFits (2 ^ H) a), raw a = referenceRawTile market (tileDates a ha)) :
    SelectsBest market holding (winnerPair (sweepCache t SweepState.idle).1.pair) := by
  have he := (marketCache_sweep H [] (rootFits H) t hok hraw).1
  rw [root_idle hh, rootDates] at he
  rw [he, ← marketWord_eq_finRange]
  exact marketWinner_selectsBest market holding hh

/-- A successful concrete root step preserves the invariant and produces a
globally optimal schedule at the next exact trade count. -/
theorem CacheTree.marketCache_round {H k : ℕ} {market : Fin (2 ^ H) → Quote}
    {holding : Holdings (2 ^ H)} {raw : Address → RawTile (Fin (2 ^ H))}
    {t : CacheTree (RawTile (Fin (2 ^ H))) Quote}
    (hok : MarketCacheOK market holding raw ([],H) (rootFits H) t)
    (hh : OptimalAt market k holding)
    (hraw : ∀ a (ha : AddressFits (2 ^ H) a), raw a = referenceRawTile market (tileDates a ha))
    {i j : Fin (2 ^ H)}
    (hwin : winnerPair (sweepCache t SweepState.idle).1.pair = some (i,j)) :
    OptimalAt market (k+1) (dayFlip holding i j) ∧
      MarketCacheOK market (dayFlip holding i j) raw ([],H) (rootFits H)
        (refine raw H [] (some t) (dateRequests market ([],H) [i,j])).1 := by
  have hs := marketCache_selectsBest hok hh.1 hraw
  rw [hwin] at hs
  obtain ⟨he,hbest⟩ := hs
  obtain ⟨_,hl,hc⟩ := (eligible_iff market hh.1 i j).mp he
  have hf : Feasible market (k+1) := ⟨dayFlip holding i j,hl,by rw [hc,hh.2.1]; omega⟩
  exact ⟨optimalAt_of_best_pair hh hf he hbest, refine_marketCacheOK hok he⟩

end QuantumQueryProblems.StockTrading.Preopened
