import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Stock trading as a path of Boolean holdings

Day `i` joins vertices `i.castSucc` and `i.succ`. False sentinels at the
two ends require every purchase to be followed by a sale. Each day's two
directional flags are independent, as are its purchase and sale quotes.
-/

namespace QuantumQueryProblems.StockTrading

/-- Market data for a single day. -/
structure Quote where
  buy : ℤ
  sell : ℤ
  canBuy : Bool
  canSell : Bool
  deriving DecidableEq

/-- Holdings immediately before and after each day. -/
abbrev Holdings (n : ℕ) := Fin (n + 1) → Bool

namespace Quote

/-- Keeping the holding unchanged is always legal. -/
def allows (q : Quote) (x y : Bool) : Bool :=
  if x = y then true else if y then q.canBuy else q.canSell

/-- Cash flow for the day's transition. -/
def reward (q : Quote) (x y : Bool) : ℤ :=
  if x = y then 0 else if y then -q.buy else q.sell

end Quote

variable {n : ℕ}

def Legal (market : Fin n → Quote) (h : Holdings n) : Prop :=
  h 0 = false ∧ h (Fin.last n) = false ∧
    ∀ i : Fin n, (market i).allows (h i.castSucc) (h i.succ) = true

def gain (market : Fin n → Quote) (h : Holdings n) : ℤ :=
  ∑ i : Fin n, (market i).reward (h i.castSucc) (h i.succ)

def changes (h : Holdings n) : ℕ :=
  ∑ i : Fin n, if h i.castSucc = h i.succ then 0 else 1

def OptimalAt (market : Fin n → Quote) (k : ℕ) (h : Holdings n) : Prop :=
  Legal market h ∧ changes h = 2 * k ∧
    ∀ g : Holdings n, Legal market g → changes g = 2 * k → gain market g ≤ gain market h

/-- Use the second holding strictly between two agreement vertices. -/
def splice (h g : Holdings n) (a b : Fin (n + 1)) : Holdings n :=
  fun j => if a.val < j.val ∧ j.val < b.val then g j else h j

/-- Edges fully inside the splice use the second holding on both endpoints.
At a boundary vertex, the two holdings agree. -/
theorem splice_edge_inside {h g : Holdings n} {a b : Fin (n + 1)}
    (ha : h a = g a) (hb : h b = g b) (i : Fin n)
    (hil : a.val ≤ i.val) (hir : i.val < b.val) :
    splice h g a b i.castSucc = g i.castSucc ∧ splice h g a b i.succ = g i.succ := by
  constructor
  · by_cases he : a.val = i.val
    · have hidx : i.castSucc = a := Fin.ext he.symm
      simp [hidx, splice, ha]
    · have hlt : a.val < i.val := by omega
      simp [splice, Fin.val_castSucc, hlt, hir]
  · by_cases he : i.val + 1 = b.val
    · have hidx : i.succ = b := Fin.ext he
      simp [hidx, splice, hb]
    · have hlt : a.val < i.val + 1 := by omega
      have hrt : i.val + 1 < b.val := by omega
      simp [splice, Fin.val_succ, hlt, hrt]

/-- An edge outside the splice uses the original holding on both endpoints. -/
theorem splice_edge_outside (h g : Holdings n) (a b : Fin (n + 1)) (i : Fin n)
    (hi : ¬ (a.val ≤ i.val ∧ i.val < b.val)) :
    splice h g a b i.castSucc = h i.castSucc ∧ splice h g a b i.succ = h i.succ := by
  have hl : ¬ (a.val < i.val ∧ i.val < b.val) := by omega
  have hr : ¬ (a.val < i.val + 1 ∧ i.val + 1 < b.val) := by omega
  constructor
  · change (if a.val < i.val ∧ i.val < b.val then g i.castSucc else h i.castSucc) = _
    exact ite_eq_right hl
  · change (if a.val < i.val + 1 ∧ i.val + 1 < b.val then g i.succ else h i.succ) = _
    exact ite_eq_right hr

/-- Splicing between agreement vertices preserves all directional restrictions
and both endpoint sentinels. -/
theorem legal_splice {market : Fin n → Quote} {h g : Holdings n}
    {a b : Fin (n + 1)} (hh : Legal market h) (hg : Legal market g)
    (ha : h a = g a) (hb : h b = g b) :
    Legal market (splice h g a b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [splice] using hh.1
  · have hnot : ¬ (n < b.val) :=
      Nat.not_lt.mpr (Nat.le_of_lt_succ b.isLt)
    simpa [splice, hnot] using hh.2.1
  · intro i
    by_cases hi : a.val ≤ i.val ∧ i.val < b.val
    · obtain ⟨hl, hr⟩ := splice_edge_inside ha hb i hi.1 hi.2
      rw [hl, hr]
      exact hg.2.2 i
    · obtain ⟨hl, hr⟩ := splice_edge_outside h g a b i hi
      rw [hl, hr]
      exact hh.2.2 i

/-- Cash flows of the splice are precisely the corresponding per-day cash flows. -/
theorem gain_splice (market : Fin n → Quote) {h g : Holdings n} {a b : Fin (n + 1)}
    (ha : h a = g a) (hb : h b = g b) :
    gain market (splice h g a b) =
      ∑ i : Fin n, if a.val ≤ i.val ∧ i.val < b.val then
        (market i).reward (g i.castSucc) (g i.succ) else
        (market i).reward (h i.castSucc) (h i.succ) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a.val ≤ i.val ∧ i.val < b.val
  · obtain ⟨hl, hr⟩ := splice_edge_inside ha hb i hi.1 hi.2
    simp [hi, hl, hr]
  · obtain ⟨hl, hr⟩ := splice_edge_outside h g a b i hi
    simp [hi, hl, hr]

/-- The splice's transition count can be computed edge by edge. -/
theorem changes_splice {h g : Holdings n} {a b : Fin (n + 1)}
    (ha : h a = g a) (hb : h b = g b) :
    changes (splice h g a b) =
      ∑ i : Fin n, if a.val ≤ i.val ∧ i.val < b.val then
        (if g i.castSucc = g i.succ then 0 else 1) else
        (if h i.castSucc = h i.succ then 0 else 1) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a.val ≤ i.val ∧ i.val < b.val
  · obtain ⟨hl, hr⟩ := splice_edge_inside ha hb i hi.1 hi.2
    simp [hi, hl, hr]
  · obtain ⟨hl, hr⟩ := splice_edge_outside h g a b i hi
    simp [hi, hl, hr]

/-- At an interior edge of a disagreement block both bits are complemented,
so the edge does not change the total transition count. -/
theorem transition_eq_of_disagree {x y u v : Bool} (hx : x ≠ u) (hy : y ≠ v) :
    (x = y) ↔ (u = v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

end QuantumQueryProblems.StockTrading
