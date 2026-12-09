import QuantumQueryProblems.StockTrading.RawTileCorrectness

/-!
# Raw-summary transport to full input coordinates
-/

namespace QuantumQueryProblems.StockTrading

open WitnessScan

variable {I J : Type} [LinearOrder I] [LinearOrder J]

theorem mapKey_monotone (f : I → J) (hf : Monotone f) : Monotone (mapKey f) := by
  intro a b hab
  cases a
  · exact bot_le
  next x =>
    cases b
    · exact (not_le_of_gt (WithBot.bot_lt_coe x) hab).elim
    next y =>
      apply WithBot.coe_le_coe.mpr
      rcases Prod.Lex.le_iff.mp (WithBot.coe_le_coe.mp hab) with h | ⟨h, hh⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h,hf hh⟩)

theorem mapKey_max (f : I → J) (hf : Monotone f) (a b : WithBot (ℤ ×ₗ I)) :
    mapKey f (max a b) = max (mapKey f a) (mapKey f b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mapKey_monotone f hf h)]
  · rw [max_eq_left h, max_eq_left (mapKey_monotone f hf h)]

theorem mapPair_max (f : I → J) (hf : StrictMono f) (a b : PairKey I) :
    mapPair f (max a b) = max (mapPair f a) (mapPair f b) := by
  apply mapKey_max
  intro x y hxy
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp hxy with hs | ⟨he, h₁⟩
  · exact Or.inl (hf hs)
  · exact Or.inr ⟨congrArg f he,hf.monotone h₁⟩

theorem mapPair_addEndpoints (f : I → J) (a b : Endpoint I) :
    mapPair f (addEndpoints a b) = addEndpoints (mapKey f a) (mapKey f b) := by
  cases a <;> cases b <;> rfl

def reindexScan (f : I → J) (s : WitnessScan I) : WitnessScan J :=
  ⟨s.clear, mapKey f s.start, mapKey f s.finish, mapPair f s.pair⟩

theorem reindexScan_merge (f : I → J) (hf : StrictMono f) (l r : WitnessScan I) :
    reindexScan f (merge l r) = merge (reindexScan f l) (reindexScan f r) := by
  rcases l with ⟨lc,ls,lf,lp⟩
  rcases r with ⟨rc,rs,rf,rp⟩
  cases lc <;> cases rc <;>
    simp [merge, reindexScan, mapKey_max f hf.monotone, mapPair_max f hf, mapPair_addEndpoints]
    <;> rfl

theorem reindexScan_summarize (f : I → J) (hf : StrictMono f) (l : List (WitnessScan I)) :
    reindexScan f (summarize l) = summarize (l.map (reindexScan f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih, reindexScan_merge f hf]

theorem reindex_rawLetter (f : I → J) (d : I) (q : Quote) (r : Bool) :
    reindexScan f (rawLetter r d q).toScan = (rawLetter r (f d) q).toScan := by
  rcases q with ⟨buy,sell,cb,cs⟩
  cases r <;> cases cb <;> cases cs <;>
    simp [reindexScan, rawLetter, Letter.toScan, endpointKey, mapKey, mapPair]

private theorem slots_reindex {H : ℕ} (f : Fin (2 ^ H) → J) (slots : Bool × Bool → RawSlots H) :
    tileOfSlots f slots = ⟨reindexScan f (tileOfSlots id slots).forward,
      reindexScan f (tileOfSlots id slots).reverse⟩ := by
  have hk {A : Type} (a : WithBot (ℤ ×ₗ A)) : mapKey id a = a := by cases a <;> rfl
  have hp (a : PairKey (Fin (2 ^ H))) : mapPair id a = a := by cases a <;> rfl
  simp only [tileOfSlots, hk, hp, reindexScan]

/-- The indexed loader exactly equals the raw reference fold on the
ordered list of dates in that tile. -/
theorem placedRawTile_correct {P H : ℕ} {σ : Type} (decode : σ → Quote)
    (f : Fin (2 ^ H) → Fin P) (hf : StrictMono f) (x : Fin P → σ) :
    placedRawTile decode f x =
      referenceRawTile (decode ∘ x) ((List.finRange (2 ^ H)).map f) := by
  unfold placedRawTile
  rw [slots_reindex]
  have hs (p : Bool × Bool) : rawSlot H decode p (x ∘ f) =
      rawSlot H id p (fun i => decode (x (f i))) := by
    rcases p with ⟨⟨⟩,⟨⟩⟩ <;> rfl
  simp only [hs]
  rw [← raw_reference_tile H (fun i => decode (x (f i)))]
  have he (r : Bool) :
      reindexScan f (summarize (((List.finRange (2 ^ H)).map
        fun i => rawLetter r i (decode (x (f i)))).map Letter.toScan)) =
      summarize ((((List.finRange (2 ^ H)).map f).map
        fun i => rawLetter r i ((decode ∘ x) i)).map Letter.toScan) := by
    simp only [reindexScan_summarize f hf, List.map_map, Function.comp_def, reindex_rawLetter]
  exact congrArg₂ RawTile.mk (he false) (he true)

theorem shiftedIndex_strictMono {P H : ℕ} (start : ℕ) (hb : start + 2 ^ H ≤ P) :
    StrictMono (shiftedIndex start hb) := by
  intro i j hij
  exact Nat.add_lt_add_left hij start

theorem paddedRawTile_correct {n P H : ℕ} {σ : Type} (decode : σ → Quote)
    (f : Fin (2 ^ H) → Fin P) (hf : StrictMono f) (x : Fin n → σ) :
    paddedRawTile decode f x =
      referenceRawTile (paddedDecode decode ∘ paddedLetters x) ((List.finRange (2 ^ H)).map f) :=
  placedRawTile_correct (paddedDecode decode) f hf (paddedLetters x)

end QuantumQueryProblems.StockTrading
