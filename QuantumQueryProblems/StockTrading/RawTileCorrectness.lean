import QuantumQueryProblems.StockTrading.RawTileQuery

/-!
# The query initializer equals the canonical local raw fold
-/

namespace QuantumQueryProblems.StockTrading

open WitnessScan

private theorem idle_eligible {n : ℕ} (market : Fin n → Quote) (i j : Fin n) :
    Eligible market (fun _ => false) i j ↔
      i < j ∧ (market i).canBuy = true ∧ (market j).canSell = true := by
  simp [Eligible, leftAllowed, rightAllowed, reversible, Quote.allows]

private theorem idle_encoded {n : ℕ} (market : Fin n → Quote) (i j : Fin n) :
    encodedPair market (fun _ => false) i j =
      toLex (-2 * (market i).buy + 2 * (market j).sell, toLex (i,j)) := by
  have h₁ := (raw_keys_are_quotes market i).1
  have h₂ := (raw_keys_are_quotes market j).2
  unfold encodedPair pairScore
  rw [h₁,h₂]
  congr 1
  apply Prod.ext
  · simp only
    ring
  · rfl

private theorem idle_marketLetter {n : ℕ} (market : Fin n → Quote) (i : Fin n) :
    marketLetter market (fun _ => false) i = rawLetter false i (market i) := by
  have h₁ := (raw_keys_are_quotes market i).1
  have h₂ := (raw_keys_are_quotes market i).2
  simp only [marketLetter, rawLetter, ite_true, Bool.false_eq_true, ite_false, h₁, h₂]
  congr 2
  ring

private def reversedQuote (q : Quote) : Quote :=
  ⟨-q.sell, -q.buy, q.canSell, q.canBuy⟩

private theorem reversed_rawLetter {ι : Type} (q : Quote) (i : ι) :
    rawLetter false i (reversedQuote q) = rawLetter true i q := by
  simp only [rawLetter, reversedQuote, Bool.false_eq_true, ite_false, Bool.true_eq, ite_true]
  congr 2 <;> ring

theorem raw_pair_correct (H : ℕ) (market : Fin (2 ^ H) → Quote) :
    (summarize (((List.finRange (2 ^ H)).map fun i => rawLetter false i (market i)).map
      Letter.toScan)).pair =
        dyadicBest H Quote.canBuy Quote.canSell (fun q => -2 * q.buy) (fun q => 2 * q.sell) market := by
  let xs := pairKeys (marketWord market (fun _ => false))
  have hlegal : Legal market (fun _ => false) := (optimalAt_idle market).1
  have hw : ((List.finRange (2 ^ H)).map fun i => rawLetter false i (market i)) =
      marketWord market (fun _ => false) := by
    rw [marketWord_eq_finRange]
    exact List.map_congr_left fun i _ => (idle_marketLetter market i).symm
  rw [hw,summarize_pair_key]
  change witnessMax xs = _
  apply le_antisymm
  · obtain hb | hm := witnessMax_attained xs
    · rw [hb]; exact bot_le
    · cases he : witnessMax xs with
      | bot => exact bot_le
      | coe k =>
        rw [he] at hm
        obtain ⟨i,j,hij,rfl⟩ := (marketWord_pair_iff hlegal).mp hm
        obtain ⟨hij', hbuy, hsell⟩ := (idle_eligible market i j).mp hij
        rw [idle_encoded]
        exact dyadicBest_ge_key H Quote.canBuy Quote.canSell (fun q => -2 * q.buy)
          (fun q => 2 * q.sell) market hij' hbuy hsell
  · cases he : dyadicBest H Quote.canBuy Quote.canSell (fun q => -2 * q.buy)
        (fun q => 2 * q.sell) market with
    | none => exact bot_le
    | some k =>
      obtain ⟨i,j,hij,hbuy,hsell,hk⟩ := dyadicBest_attained H _ _ _ _ market he
      apply le_witnessMax_of_mem xs
      rw [hk, ← idle_encoded]
      exact (marketWord_pair_iff hlegal).mpr
        ⟨i,j,(idle_eligible market i j).mpr ⟨hij,hbuy,hsell⟩,rfl⟩

private theorem summarize_all_clear {ι : Type} [LinearOrder ι] (xs : List (Letter ι))
    (hx : xs.all Letter.clear = true) :
    (summarize (xs.map Letter.toScan)).clear = true ∧
    (summarize (xs.map Letter.toScan)).start = witnessMax (xs.map Letter.opening) ∧
    (summarize (xs.map Letter.toScan)).finish = witnessMax (xs.map Letter.closing) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    have hs : a.clear = true ∧ xs.all Letter.clear = true := by simpa using hx
    obtain ⟨hc, ho, hf⟩ := ih hs.2
    simp [Letter.toScan, merge, hs.1, hc, ho, hf, max_comm]

private theorem witnessMax_finRange {n : ℕ} {A : Type} [LinearOrder A]
    (f : Fin n → WithBot A) :
    witnessMax ((List.finRange n).map f) = Finset.univ.sup f := by
  apply le_antisymm
  · obtain hb | hm := witnessMax_attained ((List.finRange n).map f)
    · rw [hb]; exact bot_le
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      rw [← hi]
      exact Finset.le_sup (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact le_witnessMax_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem raw_reference_tile (H : ℕ) (market : Fin (2 ^ H) → Quote) :
    referenceRawTile market (List.finRange (2 ^ H)) =
      tileOfSlots id (fun p => rawSlot H id p market) := by
  have hf : (((List.finRange (2 ^ H)).map fun i => rawLetter false i (market i)).all
      Letter.clear) = true := by
    simp [List.all_eq_true, rawLetter]
  have hr : (((List.finRange (2 ^ H)).map fun i => rawLetter true i (market i)).all
      Letter.clear) = true := by
    simp [List.all_eq_true, rawLetter]
  obtain ⟨hfc,hfs,hff⟩ := summarize_all_clear _ hf
  obtain ⟨hrc,hrs,hrf⟩ := summarize_all_clear _ hr
  have hpair := raw_pair_correct H market
  have hrpair : (summarize (((List.finRange (2 ^ H)).map fun i => rawLetter true i (market i)).map
      Letter.toScan)).pair =
        dyadicBest H Quote.canSell Quote.canBuy (fun q => 2 * q.sell) (fun q => -2 * q.buy) market := by
    have he := raw_pair_correct H (fun i => reversedQuote (market i))
    simp only [reversed_rawLetter] at he
    have hol : (fun q => -2 * (reversedQuote q).buy) = (fun q : Quote => 2 * q.sell) := by
      funext q
      simp [reversedQuote]
    have hcl : (fun q => 2 * (reversedQuote q).sell) = (fun q : Quote => -2 * q.buy) := by
      funext q
      simp [reversedQuote]
    change _ = dyadicBest H Quote.canSell Quote.canBuy
      (fun q => -2 * (reversedQuote q).buy) (fun q => 2 * (reversedQuote q).sell) market at he
    rw [hol,hcl] at he
    exact he
  have hk {A : Type} (a : WithBot (ℤ ×ₗ A)) : mapKey id a = a := by cases a <;> rfl
  have hp (a : PairKey (Fin (2 ^ H))) : mapPair id a = a := by cases a <;> rfl
  have extensional (x y : WitnessScan (Fin (2 ^ H))) :
      x.clear = y.clear → x.start = y.start → x.finish = y.finish → x.pair = y.pair → x = y := by
    cases x
    cases y
    simp only [WitnessScan.mk.injEq]
    exact fun a b c d => ⟨a,b,c,d⟩
  unfold referenceRawTile
  congr 1
  · apply extensional
    · exact hfc
    · rw [hfs, List.map_map, witnessMax_finRange]
      simp only [tileOfSlots, rawSlot, slotEndpoint, hk, Function.comp_def, rawLetter,
        Bool.false_eq_true, ite_false, endpointKey]
      rfl
    · rw [hff, List.map_map, witnessMax_finRange]
      simp only [tileOfSlots, rawSlot, slotEndpoint, hk, Function.comp_def, rawLetter,
        Bool.false_eq_true, ite_false, endpointKey]
      rfl
    · rw [hpair]
      simp only [tileOfSlots, rawSlot, slotPair, hp]
      rfl
  · apply extensional
    · exact hrc
    · rw [hrs, List.map_map, witnessMax_finRange]
      simp only [tileOfSlots, rawSlot, slotEndpoint, hk, Function.comp_def, rawLetter,
        Bool.true_eq, ite_true, endpointKey]
      rfl
    · rw [hrf, List.map_map, witnessMax_finRange]
      simp only [tileOfSlots, rawSlot, slotEndpoint, hk, Function.comp_def, rawLetter,
        Bool.true_eq, ite_true, endpointKey]
      rfl
    · rw [hrpair]
      simp only [tileOfSlots, rawSlot, slotPair, hp]
      rfl

end QuantumQueryProblems.StockTrading
