import QuantumQueryProblems.StockTrading.MarketSelector
import QuantumQueryProblems.StockTrading.RawSummary

/-!
# Raw cache queries at concrete padded addresses
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

noncomputable instance (ι : Type) : DecidableEq (RawTile ι) := Classical.decEq _

def mapKey {ι κ : Type} (f : ι → κ) : WithBot (ℤ ×ₗ ι) → WithBot (ℤ ×ₗ κ)
  | none => ⊥
  | some x => ↑(toLex ((ofLex x).1, f (ofLex x).2))

def mapPair {ι κ : Type} (f : ι → κ) : PairKey ι → PairKey κ :=
  mapKey (fun x => toLex (f (ofLex x).1, f (ofLex x).2))

def slotEndpoint {H : ℕ} : RawSlots H → Endpoint (Fin (2 ^ H))
  | .inl a => a
  | .inr _ => ⊥

def slotPair {H : ℕ} : RawSlots H → PairKey (Fin (2 ^ H))
  | .inl _ => ⊥
  | .inr p => p

/-- Decode the four canonical raw slots, lifting every witness index from
the tile's local coordinates to the full padded input. -/
def tileOfSlots {H : ℕ} {ι : Type} (index : Fin (2 ^ H) → ι)
    (slots : Bool × Bool → RawSlots H) : RawTile ι :=
  let lo := mapKey index (slotEndpoint (slots (false,false)))
  let hi := mapKey index (slotEndpoint (slots (false,true)))
  ⟨⟨true, lo, hi, mapPair index (slotPair (slots (true,false)))⟩,
   ⟨true, hi, lo, mapPair index (slotPair (slots (true,true)))⟩⟩

def placedRawTile {H : ℕ} {ι σ : Type} (decode : σ → Quote)
    (index : Fin (2 ^ H) → ι) (x : ι → σ) : RawTile ι :=
  tileOfSlots index (fun p => rawSlot H decode p (x ∘ index))

noncomputable def placedRawCost (H : ℕ) : ℝ := 2 * (2 * ∑ p, rawSlotCost H p)

theorem placedRawCost_nonneg (H : ℕ) : 0 ≤ placedRawCost H := by
  unfold placedRawCost
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun p _ => rawSlotCost_nonneg H p))

theorem hasDual_placedRawTile {H : ℕ} {ι σ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (decode : σ → Quote) (index : Fin (2 ^ H) → ι)
    (hi : Function.Injective index) :
    HasDual (placedRawTile decode index) (placedRawCost H) := by
  have hbase := hasDual_rawSlots H decode
  have hn : 0 ≤ 2 * ∑ p, rawSlotCost H p :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => rawSlotCost_nonneg H p)
  exact ((hbase.postcomp hn (tileOfSlots index)).pullback hi).ofEq fun _ => rfl

def paddedLetters {n P : ℕ} {σ : Type} (x : Fin n → σ) (j : Fin P) : Option σ :=
  if hj : j.val < n then some (x ⟨j.val,hj⟩) else none

def paddedDecode {σ : Type} (decode : σ → Quote) : Option σ → Quote
  | none => ⟨0, 0, false, false⟩
  | some x => decode x

def paddedRawTile {n P H : ℕ} {σ : Type} (decode : σ → Quote)
    (index : Fin (2 ^ H) → Fin P) (x : Fin n → σ) : RawTile (Fin P) :=
  placedRawTile (paddedDecode decode) index (paddedLetters x)

/-- Padding at the end is a known constant, so it costs no physical input
queries, even if the queried tile is only partly real. -/
theorem hasDual_paddedRawTile {n P H : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ P) (decode : σ → Quote) (index : Fin (2 ^ H) → Fin P)
    (hi : Function.Injective index) :
    HasDual (paddedRawTile decode index (n := n)) (placedRawCost H) := by
  let emb : Fin n → Fin P := Fin.castLE hn
  have he : Function.Injective emb := fun i j h =>
    Fin.ext (show (emb i).val = (emb j).val from congrArg (fun k : Fin P => k.val) h)
  have hin (x y : Fin n → σ) (i : Fin n) :
      paddedLetters x (emb i) = paddedLetters y (emb i) ↔ x i = y i := by
    simp [paddedLetters, emb, i.isLt]
  have hout (x y : Fin n → σ) (j : Fin P) (hj : ∀ i, emb i ≠ j) :
      paddedLetters x j = paddedLetters y j := by
    have hnot : ¬j.val < n := fun hh => hj ⟨j.val,hh⟩ (Fin.ext rfl)
    simp [paddedLetters, hnot]
  exact (hasDual_placedRawTile (paddedDecode decode) index hi).restrict he hin hout

/-- The padded interval embeds its local addresses with a constant offset. -/
def shiftedIndex {P H : ℕ} (start : ℕ) (hb : start + 2 ^ H ≤ P) :
    Fin (2 ^ H) → Fin P :=
  fun i => ⟨start + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) hb⟩

theorem shiftedIndex_injective {P H : ℕ} (start : ℕ) (hb : start + 2 ^ H ≤ P) :
    Function.Injective (shiftedIndex start hb) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg (fun p : Fin P => p.val) he
  change start + i.val = start + j.val at hh
  omega

theorem sqrt_dyadic (h : ℕ) : Real.sqrt ((2 : ℝ) ^ h) = Real.sqrt 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- Absolute multiplier for all raw block lengths and finite price alphabets. -/
noncomputable def rawTileConstant : ℝ :=
  2000 + 32 * MonoidProduct.Tropical.WidthThree.pairDualConstant

theorem rawTileConstant_ge_one : 1 ≤ rawTileConstant := by
  unfold rawTileConstant
  linarith [MonoidProduct.Tropical.WidthThree.pairDualConstant_nonneg]

theorem rawTileConstant_nonneg : 0 ≤ rawTileConstant := by
  linarith [rawTileConstant_ge_one]

theorem placedRawCost_le (h : ℕ) :
    placedRawCost h ≤ rawTileConstant * Real.sqrt 2 ^ h := by
  have htwo : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hn : 0 ≤ Real.sqrt ((2 : ℝ) ^ h) := Real.sqrt_nonneg _
  have he : Real.sqrt ((2 : ℝ)^h + 1) ≤ 2 * Real.sqrt ((2 : ℝ)^h) := by
    have he := Real.sqrt_le_sqrt (show (2 : ℝ)^h + 1 ≤ 4 * 2^h by linarith)
    simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using he
  rw [← sqrt_dyadic h]
  simp only [rawTileConstant, placedRawCost, Fintype.sum_prod_type, Fintype.sum_bool, rawSlotCost,
    Prod.fst, Bool.false_eq_true, ite_false, Bool.true_eq, ite_true]
  nlinarith only [he,hn]

end QuantumQueryProblems.StockTrading
