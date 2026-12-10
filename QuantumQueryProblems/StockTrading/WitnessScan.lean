import QuantumQueryProblems.StockTrading.QueryComponents

/-!
# Witness-carrying interval summaries
-/

namespace QuantumQueryProblems.StockTrading

def keyValue {α : Type} : WithBot (ℤ ×ₗ α) → Weight
  | none => ⊥
  | some x => ↑(ofLex x).1

@[simp] theorem keyValue_bot {α : Type} : keyValue (⊥ : WithBot (ℤ ×ₗ α)) = ⊥ := rfl

theorem keyValue_mono {α : Type} [LinearOrder α] : Monotone (keyValue (α := α)) := by
  intro a b hab
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases b with
    | bot => exact (not_le_of_gt (WithBot.bot_lt_coe x) hab).elim
    | coe y =>
      have hxy : x ≤ y := WithBot.coe_le_coe.mp hab
      have h₁ : (ofLex x).1 ≤ (ofLex y).1 :=
        (Prod.Lex.le_iff.mp hxy).elim le_of_lt (fun h => le_of_eq h.1)
      exact WithBot.coe_le_coe.mpr h₁

theorem keyValue_max {α : Type} [LinearOrder α] (a b : WithBot (ℤ ×ₗ α)) :
    keyValue (max a b) = max (keyValue a) (keyValue b) := by
  rcases le_total a b with ha | hb
  · rw [max_eq_right ha, max_eq_right (keyValue_mono ha)]
  · rw [max_eq_left hb, max_eq_left (keyValue_mono hb)]

theorem keyValue_addEndpoints {ι : Type} (a b : Endpoint ι) :
    keyValue (addEndpoints a b) = keyValue a + keyValue b := by
  cases a <;> cases b <;> simp [keyValue, addEndpoints, WithBot.coe_add]

def offsetKey {α : Type} (c : ℤ) : WithBot (ℤ ×ₗ α) → WithBot (ℤ ×ₗ α)
  | none => ⊥
  | some x => ↑(toLex ((ofLex x).1 + c, (ofLex x).2))

theorem keyValue_offsetKey {α : Type} (c : ℤ) (x : WithBot (ℤ ×ₗ α)) :
    keyValue (offsetKey c x) = keyValue x + (↑c : Weight) := by
  cases x <;> simp [keyValue, offsetKey, WithBot.coe_add]

structure WitnessScan (ι : Type) where
  clear : Bool
  start : Endpoint ι
  finish : Endpoint ι
  pair : PairKey ι

namespace WitnessScan

variable {ι : Type}

def value (s : WitnessScan ι) : Scan :=
  ⟨if s.clear then 0 else ⊥, keyValue s.start, keyValue s.finish, keyValue s.pair⟩

def merge [LinearOrder ι] (l r : WitnessScan ι) : WitnessScan ι :=
  ⟨l.clear && r.clear,
    max r.start (if r.clear then l.start else ⊥),
    max l.finish (if l.clear then r.finish else ⊥),
    max (max l.pair r.pair) (addEndpoints l.start r.finish)⟩

theorem value_merge [LinearOrder ι] (l r : WitnessScan ι) :
    (merge l r).value = Scan.merge l.value r.value := by
  rcases l with ⟨lc, ls, lf, lp⟩
  rcases r with ⟨rc, rs, rf, rp⟩
  cases lc <;> cases rc <;>
    simp [merge, value, Scan.merge, keyValue_max, keyValue_addEndpoints]

def shift (c : ℤ) (s : WitnessScan ι) : WitnessScan ι :=
  ⟨s.clear, offsetKey (-c) s.start, offsetKey c s.finish, s.pair⟩

theorem value_shift (c : ℤ) (s : WitnessScan ι) :
    (shift c s).value = Scan.shift c s.value := by
  simp [shift, value, Scan.shift, keyValue_offsetKey]; rfl

end WitnessScan

end QuantumQueryProblems.StockTrading
