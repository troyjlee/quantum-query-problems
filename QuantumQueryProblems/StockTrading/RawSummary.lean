import QuantumQueryProblems.StockTrading.Extraction
import QuantumQueryProblems.StockTrading.LogFreePairs

/-!
# Fresh-node query interface

A fresh node starts with no transition or barrier, so its two directions
share the same endpoint extrema and differ only in the order of the roles.
-/

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity
open MonoidProduct.Tropical.WidthThree

section Raw

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private def openRaw (decode : σ → Quote) : σ → ℤ := fun x => -2 * (decode x).buy

private def closeRaw (decode : σ → Quote) : σ → ℤ := fun x => 2 * (decode x).sell

private def openFlag (decode : σ → Quote) : σ → Bool := fun x => (decode x).canBuy

private def closeFlag (decode : σ → Quote) : σ → Bool := fun x => (decode x).canSell

abbrev RawSlots (H : ℕ) := Sum (Endpoint (Fin (2 ^ H))) (PairKey (Fin (2 ^ H)))

noncomputable instance (H : ℕ) : DecidableEq (RawSlots H) := Classical.decEq _

def rawSlot (H : ℕ) (decode : σ → Quote) (p : Bool × Bool)
    (x : Fin (2 ^ H) → σ) : RawSlots H :=
  match p with
  | (false, false) => .inl (maskedExtremum Finset.univ (openFlag decode) (openRaw decode) x)
  | (false, true) => .inl (maskedExtremum Finset.univ (closeFlag decode) (closeRaw decode) x)
  | (true, false) =>
    .inr (dyadicBest H (openFlag decode) (closeFlag decode) (openRaw decode) (closeRaw decode) x)
  | (true, true) =>
    .inr (dyadicBest H (closeFlag decode) (openFlag decode) (closeRaw decode) (openRaw decode) x)

noncomputable def rawSlotCost (H : ℕ) (p : Bool × Bool) : ℝ :=
  if p.1 then 2 * (2 * pairDualConstant * Real.sqrt (2 ^ H))
  else 2 * (2 * (24 * Real.sqrt (2 ^ H + 1)))

theorem rawSlotCost_nonneg (H : ℕ) (p : Bool × Bool) : 0 ≤ rawSlotCost H p := by
  unfold rawSlotCost
  have := pairDualConstant_nonneg
  split <;> positivity

theorem hasDual_rawSlot (H : ℕ) (decode : σ → Quote) (p : Bool × Bool) :
    HasDual (rawSlot H decode p) (rawSlotCost H p) := by
  rcases p with ⟨⟨⟩, ⟨⟩⟩
  · have h := (hasDual_maskedExtremum Finset.univ (openFlag decode) (openRaw decode)).postcomp
        (by positivity) (Sum.inl : Endpoint (Fin (2 ^ H)) → RawSlots H)
    have h' := h.ofEq (g := rawSlot H decode (false, false)) fun _ => rfl
    simpa [rawSlotCost] using h'
  · have h := (hasDual_maskedExtremum Finset.univ (closeFlag decode) (closeRaw decode)).postcomp
        (by positivity) (Sum.inl : Endpoint (Fin (2 ^ H)) → RawSlots H)
    have h' := h.ofEq (g := rawSlot H decode (false, true)) fun _ => rfl
    simpa [rawSlotCost] using h'
  · have := pairDualConstant_nonneg
    have h := (hasDual_dyadicBest_logFree H (openFlag decode) (closeFlag decode)
      (openRaw decode) (closeRaw decode)).postcomp
        (by positivity) (Sum.inr : PairKey (Fin (2 ^ H)) → RawSlots H)
    exact h.ofEq fun _ => rfl
  · have := pairDualConstant_nonneg
    have h := (hasDual_dyadicBest_logFree H (closeFlag decode) (openFlag decode)
      (closeRaw decode) (openRaw decode)).postcomp
        (by positivity) (Sum.inr : PairKey (Fin (2 ^ H)) → RawSlots H)
    exact h.ofEq fun _ => rfl

/-- All four pieces, including witnesses, can be returned by one certificate. -/
theorem hasDual_rawSlots (H : ℕ) (decode : σ → Quote) :
    HasDual (fun x p => rawSlot H decode p x) (2 * ∑ p, rawSlotCost H p) :=
  HasDual.combine' id (fun p => rawSlotCost_nonneg H p) (hasDual_rawSlot H decode)

end Raw

end QuantumQueryProblems.StockTrading
