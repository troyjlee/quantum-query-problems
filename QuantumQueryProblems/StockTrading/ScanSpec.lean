import QuantumQueryProblems.StockTrading.Scan

/-!
# Extensional model for the value summaries

The reference enumeration is intentionally slow. Closing at a position is
allowed before checking whether an open pair may pass that position; in
stock applications a barrier has no opening or closing key of its own.
-/

namespace QuantumQueryProblems.StockTrading

namespace Scan

structure Letter where
  clear : Bool
  opening : Weight
  closing : Weight

def Letter.toScan (x : Letter) : Scan := atom x.clear x.opening x.closing

def maxList (xs : List Weight) : Weight := xs.foldr max ⊥

@[simp] theorem maxList_nil : maxList [] = ⊥ := rfl

@[simp] theorem maxList_cons (a : Weight) (xs : List Weight) :
    maxList (a :: xs) = max a (maxList xs) := rfl

theorem maxList_append (xs ys : List Weight) :
    maxList (xs ++ ys) = max (maxList xs) (maxList ys) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, max_assoc]

theorem maxList_map_add (a : Weight) (xs : List Weight) :
    maxList (xs.map fun x => a + x) = a + maxList xs := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.map_cons, maxList_cons, ih]
    rcases le_total b (maxList xs) with hb | hb
    · rw [max_eq_right hb, max_eq_right (add_le_add_right hb _)]
    · rw [max_eq_left hb, max_eq_left (add_le_add_right hb _)]

/-- All closings before reaching the first blocked position. -/
def closingChoices : List Letter → List Weight
  | [] => []
  | x :: xs => x.closing :: if x.clear then closingChoices xs else []

/-- Enumerate each opening and all later closings reachable from it. -/
def pairChoices : List Letter → List Weight
  | [] => []
  | x :: xs => pairChoices xs ++ (closingChoices xs).map fun y => x.opening + y

theorem summarize_finish (xs : List Letter) :
    (summarize (xs.map Letter.toScan)).finish = maxList (closingChoices xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hc : x.clear <;> simp [Letter.toScan, atom, merge, closingChoices, hc, ih]

/-- Merging summaries is equivalent to explicit enumeration of the values of
ordered pairs with no barrier strictly between their endpoints. -/
theorem summarize_pair (xs : List Letter) :
    (summarize (xs.map Letter.toScan)).pair = maxList (pairChoices xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Letter.toScan, atom, merge, pairChoices, maxList_append, maxList_map_add,
      summarize_finish, ih]

end Scan

end QuantumQueryProblems.StockTrading
