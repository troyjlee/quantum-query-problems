import QuantumQueryProblems.StockTrading.FrontierFold

/-!
# Relating cache letters to the stock objective
-/

namespace QuantumQueryProblems.StockTrading

open WitnessScan

def endpointKey {ι : Type} (allowed : Bool) (score : ℤ) (i : ι) : Endpoint ι :=
  if allowed then ↑(toLex (score, i)) else ⊥

theorem offset_endpointKey {ι : Type} (c : ℤ) (ok : Bool) (score : ℤ) (i : ι) :
    offsetKey c (endpointKey ok score i) = endpointKey ok (score + c) i := by
  cases ok <;> rfl

def rawLetter {ι : Type} (rev : Bool) (i : ι) (q : Quote) : Letter ι :=
  if rev then ⟨true, endpointKey q.canSell (2 * q.sell) i, endpointKey q.canBuy (-2 * q.buy) i⟩
  else ⟨true, endpointKey q.canBuy (-2 * q.buy) i, endpointKey q.canSell (2 * q.sell) i⟩

def marketLetter {n : ℕ} (market : Fin n → Quote) (h : Holdings n) (i : Fin n) :
    Letter (Fin n) :=
  let q := market i
  if h i.castSucc = h i.succ then
    ⟨true,
      endpointKey (if h i.castSucc then q.canSell else q.canBuy) (-lowKey market h i) i,
      endpointKey (if h i.castSucc then q.canBuy else q.canSell) (highKey market h i) i⟩
  else ⟨q.canBuy && q.canSell, ⊥, ⊥⟩

/-- The sweep uses the original endpoint flags and prices on a clear tile. -/
theorem marketLetter_clear {n : ℕ} (market : Fin n → Quote) (h : Holdings n)
    {a b i : Fin n} (hai : a ≤ i) (hib : i ≤ b)
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ)
    (hi : h i.castSucc = h i.succ) :
    marketLetter market h i =
      (rawLetter (h a.castSucc) i (market i)).shift (spentOffset market h a) := by
  have hb := held_constant_on_clear h hclear i hai hib
  have hb' := hi.symm.trans hb
  obtain ⟨hl, hh⟩ := clear_tile_keys market h hai hib hclear
  simp only [marketLetter, hi, ite_true, hb', hl, hh]
  cases hs : h a.castSucc
  · simp only [rawLetter, Bool.false_eq_true, ite_false, Letter.shift, offset_endpointKey]
    congr 2 <;> ring
  · simp only [rawLetter, Bool.true_eq, ite_true, Letter.shift, offset_endpointKey]
    congr 2 <;> ring

theorem marketLetter_spent {n : ℕ} (market : Fin n → Quote) (h : Holdings n)
    (s : SweepState) {i : Fin n} (hi : h i.castSucc ≠ h i.succ) :
    (marketLetter market h i).toScan = (FrontierItem.eval s (.inr (market i))).1 := by
  simp [marketLetter, hi, Letter.toScan, FrontierItem.eval]

/-- The reference raw cache payload, ignoring all holdings. Its two entries
summarize the two allowable orientations of the original quotes. -/
def referenceRawTile {n : ℕ} (market : Fin n → Quote) (days : List (Fin n)) :
    RawTile (Fin n) :=
  ⟨summarize ((days.map fun d => rawLetter false d (market d)).map Letter.toScan),
    summarize ((days.map fun d => rawLetter true d (market d)).map Letter.toScan)⟩

/-- A trusted raw summary on a transition-free contiguous tile yields
exactly the witnessed fold of the concrete market letters on the tile. -/
theorem referenceRawTile_current {n : ℕ} (market : Fin n → Quote) (h : Holdings n)
    (days : List (Fin n)) {a b : Fin n}
    (hd : ∀ i ∈ days, a ≤ i ∧ i ≤ b ∧ h i.castSucc = h i.succ)
    (hclear : ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ) :
    (referenceRawTile market days).current (dayState market h a) =
      summarize ((days.map (marketLetter market h)).map Letter.toScan) := by
  let xs := days.map fun d => rawLetter (h a.castSucc) d (market d)
  have he : (referenceRawTile market days).current (dayState market h a) =
      shift (spentOffset market h a) (summarize (xs.map Letter.toScan)) := by
    cases hh : h a.castSucc <;> simp [referenceRawTile, dayState, RawTile.current, xs, hh]
  rw [he, ← summarize_shift_witness]
  have hm : xs.map (Letter.shift (spentOffset market h a)) = days.map (marketLetter market h) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := hd i hi
    exact (marketLetter_clear market h hi'.1 hi'.2.1 hclear hi'.2.2).symm
  rw [hm]

/-- Local invariant for a frontier entry and the market days it covers.
A raw entry certifies immutable data and a clear interval; a spent entry
certifies its one quote and transition. -/
def ChunkOK {n : ℕ} (market : Fin n → Quote) (h : Holdings n) (s : SweepState) :
    FrontierItem (Fin n) → List (Fin n) → Prop
  | .inl tile, days =>
    ∃ a b, s = dayState market h a ∧ tile = referenceRawTile market days ∧
      (∀ i ∈ days, a ≤ i ∧ i ≤ b ∧ h i.castSucc = h i.succ) ∧
      ∀ d : Fin n, a ≤ d → d < b → h d.castSucc = h d.succ
  | .inr q, days =>
    ∃ i, days = [i] ∧ q = market i ∧ h i.castSucc ≠ h i.succ

theorem chunkOK_eval {n : ℕ} {market : Fin n → Quote} {h : Holdings n} {s : SweepState}
    {item : FrontierItem (Fin n)} {days : List (Fin n)}
    (hok : ChunkOK market h s item days) :
    (FrontierItem.eval s item).1 =
      summarize ((days.map (marketLetter market h)).map Letter.toScan) := by
  cases item with
  | inl tile =>
    obtain ⟨a, b, rfl, rfl, hd, hc⟩ := hok
    exact referenceRawTile_current market h days hd hc
  | inr q =>
    obtain ⟨i, rfl, rfl, hi⟩ := hok
    simpa using (marketLetter_spent market h s hi).symm

/-- Covers all days in order, with each chunk checked at the state at which
the traversal actually visits it. -/
inductive FrontierOK {n : ℕ} (market : Fin n → Quote) (h : Holdings n) :
    SweepState → List (FrontierItem (Fin n)) → List (Fin n) → Prop
  | nil (s : SweepState) : FrontierOK market h s [] []
  | cons {s : SweepState} {item : FrontierItem (Fin n)} {items : List (FrontierItem (Fin n))}
      {ds rest : List (Fin n)} :
      ChunkOK market h s item ds →
      FrontierOK market h (FrontierItem.eval s item).2 items rest →
      FrontierOK market h s (item :: items) (ds ++ rest)

/-- A frontier satisfying its ordered-cover and static summary invariants
reproduces the full day-by-day witnessed reference calculation. -/
theorem frontierOK_sweep {n : ℕ} {market : Fin n → Quote} {h : Holdings n} {s : SweepState}
    {items : List (FrontierItem (Fin n))} {days : List (Fin n)}
    (hok : FrontierOK market h s items days) :
    (sweepFrontier items s).1 =
      summarize ((days.map (marketLetter market h)).map Letter.toScan) := by
  induction hok with
  | nil => rfl
  | cons hc _ ih =>
    simp only [sweepFrontier, List.map_append, summarize_append, chunkOK_eval hc, ih]

end QuantumQueryProblems.StockTrading
