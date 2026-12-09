import QuantumQueryProblems.StockTrading.RawRelabel
import QuantumQueryProblems.StockTrading.CacheCover

/-!
# Native query oracle for the cache's bit-path addresses
-/

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace QuantumQueryProblems.StockTrading.Preopened

open QuantumQueryComplexity

def AddressFits (P : ℕ) (a : CacheTree.Address) : Prop :=
  pathValue a.1 * 2 ^ a.2 + 2 ^ a.2 ≤ P

instance (P : ℕ) (a : CacheTree.Address) : Decidable (AddressFits P a) := by
  unfold AddressFits
  infer_instance

theorem fits_child (P : ℕ) (p : List Bool) (h : ℕ) (b : Bool)
    (hf : AddressFits P (p,h+1)) : AddressFits P (p ++ [b],h) := by
  unfold AddressFits at hf ⊢
  simp only [pathValue_snoc, pow_succ] at hf ⊢
  cases b <;> simp <;> nlinarith only [hf]

def tileIndex {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) :
    Fin (2 ^ a.2) → Fin P :=
  shiftedIndex (pathValue a.1 * 2 ^ a.2) hf

theorem tileIndex_values {P : ℕ} (a : CacheTree.Address) (hf : AddressFits P a) :
    (((List.finRange (2 ^ a.2)).map (tileIndex a hf)).map (fun i : Fin P => i.val)) =
      addressDays a := by
  apply List.ext_getElem
  · simp [addressDays]
  · intro i hi hj
    simp [addressDays, tileIndex, shiftedIndex, List.getElem_range']

/-- For an invalid address the oracle returns a constant, so every
syntactic request is costed, including malformed adaptive histories. -/
def addressOracle {n P : ℕ} {σ : Type} (decode : σ → Quote)
    (a : CacheTree.Address) (x : Fin n → σ) : RawTile (Fin P) :=
  if hf : AddressFits P a then paddedRawTile decode (tileIndex a hf) x
  else ⟨WitnessScan.empty,WitnessScan.empty⟩

theorem hasDual_addressOracle {n P : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ P) (decode : σ → Quote) (a : CacheTree.Address) :
    HasDual (addressOracle (P := P) (n := n) decode a) (placedRawCost a.2) := by
  by_cases hf : AddressFits P a
  · exact (hasDual_paddedRawTile hn decode (tileIndex a hf)
      (shiftedIndex_injective _ hf)).ofEq fun x => by simp [addressOracle, hf]
  · apply HasDual.mono _ (placedRawCost_nonneg a.2)
    exact hasDual_const fun x y => by simp [addressOracle, hf]

theorem addressOracle_correct {n P : ℕ} {σ : Type} (decode : σ → Quote)
    (a : CacheTree.Address) (hf : AddressFits P a) (x : Fin n → σ) :
    addressOracle decode a x =
      referenceRawTile (paddedDecode decode ∘ paddedLetters x)
        ((List.finRange (2 ^ a.2)).map (tileIndex a hf)) := by
  rw [addressOracle, dif_pos hf]
  exact paddedRawTile_correct decode (tileIndex a hf) (shiftedIndex_strictMono _ hf) x

end QuantumQueryProblems.StockTrading.Preopened
