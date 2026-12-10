import QuantumQueryProblems.StockTrading.RawCorrectness
import MonoidProduct.Tropical.WidthThreeQuery
import MonoidProduct.Tropical.WidthThreeRecords

/-! # A log-free certificate for the existing canonical ordered-pair key -/

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity
open MonoidProduct.Tropical.WidthThree

private def radix (m : ℕ) : ℤ := (m : ℤ) + 1

private def tag {m : ℕ} (i j : Fin m) : ℤ :=
  (i.val : ℤ) * radix m + j.val

private theorem radix_pos (m : ℕ) : 0 < radix m := by
  unfold radix
  positivity

private theorem tag_nonneg {m : ℕ} (i j : Fin m) : 0 ≤ tag i j :=
  add_nonneg (mul_nonneg (by positivity) (radix_pos m).le) (by positivity)

private theorem digit_lt {m : ℕ} (i : Fin m) : (i.val : ℤ) < radix m := by
  have hi := i.isLt
  unfold radix
  omega

private theorem tag_lt {m : ℕ} (i j : Fin m) : tag i j < radix m ^ 2 := by
  have hi : (i.val : ℤ) + 1 ≤ radix m := by have := digit_lt i; omega
  have hh := mul_le_mul_of_nonneg_right hi (radix_pos m).le
  unfold tag
  nlinarith only [hh, digit_lt j]

private theorem tag_strict {m : ℕ} {i j u v : Fin m} (h : toLex (i,j) < toLex (u,v)) :
    tag i j < tag u v := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with hi | ⟨he,hj⟩
  · have hi' : (i.val : ℤ) + 1 ≤ (u.val : ℤ) := by exact_mod_cast (show i.val + 1 ≤ u.val from hi)
    have hh := mul_le_mul_of_nonneg_right hi' (radix_pos m).le
    have hv : (0 : ℤ) ≤ v.val := by positivity
    unfold tag
    nlinarith only [hh, digit_lt j,hv]
  · change i = u at he
    subst u
    have hj' : (j.val : ℤ) < v.val := by exact_mod_cast (show j.val < v.val from hj)
    unfold tag
    linarith only [hj']

/-- Mixed-radix encoding of the greatest lexicographic score/position key.
The integer score dominates both digits, even when the score is negative. -/
private def scalarKey {m : ℕ} (p : ℤ ×ₗ (Fin m ×ₗ Fin m)) : ℤ :=
  (ofLex p).1 * radix m ^ 2 + tag (ofLex (ofLex p).2).1 (ofLex (ofLex p).2).2

private theorem scalarKey_strict (m : ℕ) : StrictMono (@scalarKey m) := by
  intro p q hp
  rcases p with ⟨a,i,j⟩
  rcases q with ⟨b,u,v⟩
  have hp' : toLex (a,toLex (i,j)) < toLex (b,toLex (u,v)) := hp
  change a * radix m ^ 2 + tag i j < b * radix m ^ 2 + tag u v
  rcases Prod.Lex.toLex_lt_toLex.mp hp' with h | ⟨h,ht⟩
  · have ha : a + 1 ≤ b := by omega
    have hh := mul_le_mul_of_nonneg_right ha (sq_nonneg (radix m))
    nlinarith only [hh,tag_lt i j,tag_nonneg u v]
  · change a = b at h
    subst b
    linarith only [tag_strict ht]

private def encodeKey {m : ℕ} (p : PairKey (Fin m)) : MonoidProduct.Trop :=
  p.map fun k => ((scalarKey k : ℤ) : ℝ)

private theorem encodeKey_strict (m : ℕ) : StrictMono (@encodeKey m) := by
  intro p q h
  cases p using WithBot.recBotCoe with
  | bot =>
    cases q using WithBot.recBotCoe with
    | bot => exact (lt_irrefl _ h).elim
    | coe q => exact WithBot.bot_lt_coe _
  | coe p =>
    cases q using WithBot.recBotCoe with
    | bot => exact (not_lt_of_ge bot_le h).elim
    | coe q =>
      apply WithBot.coe_lt_coe.mpr
      change (scalarKey p : ℝ) < (scalarKey q : ℝ)
      exact_mod_cast scalarKey_strict m (WithBot.coe_lt_coe.mp h)

private def firstField {m : ℕ} {σ : Type} (allowed : σ → Bool) (value : σ → ℤ)
    (i : Fin m) (s : σ) : MonoidProduct.Trop :=
  if allowed s then (((value s * radix m ^ 2 + (i.val : ℤ) * radix m : ℤ) : ℝ) : MonoidProduct.Trop)
  else ⊥

private def secondField {m : ℕ} {σ : Type} (allowed : σ → Bool) (value : σ → ℤ)
    (j : Fin m) (s : σ) : MonoidProduct.Trop :=
  if allowed s then (((value s * radix m ^ 2 + (j.val : ℤ) : ℤ) : ℝ) : MonoidProduct.Trop)
  else ⊥

private theorem fields_add {m : ℕ} {σ : Type} (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin m → σ) {i j : Fin m} (hi : ol (x i) = true) (hj : cl (x j) = true) :
    firstField ol ov i (x i) + secondField cl cv j (x j) =
      encodeKey (↑(toLex (ov (x i) + cv (x j),toLex (i,j))) : PairKey (Fin m)) := by
  simp only [firstField,secondField,hi,hj,ite_true,encodeKey,WithBot.map_coe,
    scalarKey,ofLex_toLex,tag]
  rw [← WithBot.coe_add, WithBot.coe_inj]
  push_cast
  ring

private theorem widthThree_eq_encode {σ : Type} (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    (x : Fin (2 ^ H) → σ) :
    MonoidProduct.widthThreePairValue (fun i => firstField ol ov i (x i))
      (fun j => secondField cl cv j (x j)) = encodeKey (dyadicBest H ol cl ov cv x) := by
  apply le_antisymm
  · apply MonoidProduct.widthThreePairValue_le
    intro i j hij
    by_cases hi : ol (x i) = true
    · by_cases hj : cl (x j) = true
      · rw [fields_add ol cl ov cv x hi hj]
        exact (encodeKey_strict _).monotone (dyadicBest_ge_key H ol cl ov cv x hij hi hj)
      · simp [secondField,hj]
    · simp [firstField,hi]
  · cases e : dyadicBest H ol cl ov cv x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe key =>
      obtain ⟨i,j,hij,hi,hj,rfl⟩ := dyadicBest_attained H ol cl ov cv x e
      rw [← fields_add ol cl ov cv x hi hj]
      exact MonoidProduct.le_widthThreePairValue (fun i => firstField ol ov i (x i))
        (fun j => secondField cl cv j (x j)) hij

/-- The query-efficient certificate preserves exactly the old score and
greatest-lex witness, not just the numerical optimum. No numerical-range
factor appears, and absent pairs remain absent. -/
theorem hasDual_dyadicBest_logFree {σ : Type} [Fintype σ] [DecidableEq σ]
    (H : ℕ) (ol cl : σ → Bool) (ov cv : σ → ℤ) :
    HasDual (dyadicBest H ol cl ov cv) (2 * pairDualConstant * Real.sqrt (2 ^ H)) := by
  classical
  have h := hasDual_canonicalPairRecord (2 ^ H) (firstField ol ov) (secondField cl cv)
  have := pairDualConstant_nonneg
  have hs := h.postcomp (by positivity : 0 ≤ pairDualConstant * Real.sqrt (↑(2 ^ H : ℕ))) pairRecordValue
  have he : HasDual (fun x => encodeKey (dyadicBest H ol cl ov cv x))
      (2 * (pairDualConstant * Real.sqrt (↑(2 ^ H : ℕ)))) := by
    apply hs.ofEq
    intro x
    exact (pairRecordValue_canonicalPairRecord _ _).trans (widthThree_eq_encode H ol cl ov cv x)
  have hf : HasDual (dyadicBest H ol cl ov cv) (2 * (pairDualConstant * Real.sqrt (↑(2 ^ H : ℕ)))) :=
    he.ofKer (fun x y => (encodeKey_strict (2 ^ H)).injective.eq_iff)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hf

end QuantumQueryProblems.StockTrading
