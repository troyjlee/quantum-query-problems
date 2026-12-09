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

/-- A dyadic winner dominates every eligible pair even with the fixed
lexicographic tie rule, not merely after projection to its numerical score. -/
theorem dyadicBest_ge_key {σ : Type} (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin (2 ^ H) → σ) {i j : Fin (2 ^ H)} (hij : i < j)
    (ha : ol (x i) = true) (hb : cl (x j) = true) :
    (↑(toLex (ov (x i) + cv (x j), toLex (i,j))) : PairKey (Fin (2 ^ H))) ≤
      dyadicBest H ol cl ov cv x := by
  obtain ⟨d, r, hr, hi, hj⟩ := dyadic_rectangle_cover hij
  let l := dyadicHalf H d.val (2 * r)
  let s := dyadicHalf H d.val (2 * r + 1)
  have h₁ : (↑(toLex (ov (x i), i)) : Endpoint (Fin (2 ^ H))) ≤
      maskedExtremum l ol ov x := by
    have ht := Finset.le_sup (f := fun a => endpointKey (ol (x a)) (ov (x a)) a) hi
    simpa only [maskedExtremum, endpointKey, ha, ite_true] using ht
  have h₂ : (↑(toLex (cv (x j), j)) : Endpoint (Fin (2 ^ H))) ≤
      maskedExtremum s cl cv x := by
    have ht := Finset.le_sup (f := fun a => endpointKey (cl (x a)) (cv (x a)) a) hj
    simpa only [maskedExtremum, endpointKey, hb, ite_true] using ht
  have hcross : (↑(toLex (ov (x i) + cv (x j), toLex (i,j))) : PairKey (Fin (2 ^ H))) ≤
      crossingBest l s ol cl ov cv x :=
    (addEndpoints_mono_left _ h₁).trans (addEndpoints_mono_right _ h₂)
  refine hcross.trans ?_
  let f := fun d : Fin H => (rectanglesAt H d).sup fun r =>
    crossingBest (dyadicHalf H d.val (2 * r)) (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x
  have ht : crossingBest l s ol cl ov cv x ≤ f d :=
    Finset.le_sup (f := fun r => crossingBest (dyadicHalf H d.val (2 * r))
      (dyadicHalf H d.val (2 * r + 1)) ol cl ov cv x) hr
  exact ht.trans (Finset.le_sup (f := f) (Finset.mem_univ d))

theorem sqrt_dyadic (h : ℕ) : Real.sqrt ((2 : ℝ) ^ h) = Real.sqrt 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- One multiplier works for every height below the public block height. -/
theorem placedRawCost_le {h H : ℕ} (hle : h ≤ H) :
    placedRawCost h ≤ (10000000 * Real.sqrt ((H : ℝ) + 1)) * Real.sqrt 2 ^ h := by
  have htwo : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hn : 0 ≤ Real.sqrt ((2 : ℝ) ^ h) := Real.sqrt_nonneg _
  have h₁ : Real.sqrt ((2 : ℝ)^h + 1) ≤ 2 * Real.sqrt ((2 : ℝ)^h) := by
    have he := Real.sqrt_le_sqrt (show (2 : ℝ)^h + 1 ≤ 4 * 2^h by linarith)
    simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] using he
  have hh : Real.sqrt ((h : ℝ) + 1) ≤ Real.sqrt ((H : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hle)
  have hs : 1 ≤ Real.sqrt ((H : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (H : ℝ) + 1 by positivity)
  have hm := mul_le_mul_of_nonneg_left hh hn
  have hm' := mul_le_mul_of_nonneg_left hs hn
  rw [← sqrt_dyadic h]
  simp only [placedRawCost, Fintype.sum_prod_type, Fintype.sum_bool, rawSlotCost, Prod.fst,
    Bool.false_eq_true, ite_false, Bool.true_eq, ite_true]
  nlinarith only [hm,hm',h₁,hn]

end QuantumQueryProblems.StockTrading
