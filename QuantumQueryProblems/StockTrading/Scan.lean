import QuantumQueryProblems.StockTrading.OrderedPair

/-!
# Constant-size max-plus summaries

`through` is the weight of staying open across the interval (zero unless
blocked). `start` is the best opening that can reach the right boundary;
`finish` is the best closing reachable from the left boundary. The fourth
entry is the best complete ordered pair. Bottom marks absence, not zero.
-/

namespace QuantumQueryProblems.StockTrading

abbrev Weight := WithBot ℤ

structure Scan where
  through : Weight
  start : Weight
  finish : Weight
  pair : Weight

namespace Scan

def empty : Scan := ⟨0, ⊥, ⊥, ⊥⟩

def atom (clear : Bool) (start finish : Weight) : Scan :=
  ⟨if clear then 0 else ⊥, start, finish, ⊥⟩

/-- Concatenate consecutive intervals. -/
def merge (l r : Scan) : Scan :=
  ⟨l.through + r.through,
    max r.start (l.start + r.through),
    max l.finish (l.through + r.finish),
    max (max l.pair r.pair) (l.start + r.finish)⟩

private theorem add_max_weight (a b c : Weight) : a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, max_eq_right (add_le_add_right hbc _)]
  · rw [max_eq_left hcb, max_eq_left (add_le_add_right hcb _)]

private theorem max_add_weight (a b c : Weight) : max a b + c = max (a + c) (b + c) := by
  simpa only [add_comm] using add_max_weight c a b

@[simp] theorem empty_merge (x : Scan) : merge empty x = x := by
  cases x
  simp [empty, merge]

@[simp] theorem merge_empty (x : Scan) : merge x empty = x := by
  cases x
  simp [empty, merge]

theorem merge_assoc (x y z : Scan) : merge (merge x y) z = merge x (merge y z) := by
  cases x
  cases y
  cases z
  simp only [merge, Scan.mk.injEq, add_max_weight, max_add_weight, add_assoc]
  simp only [max_comm, max_left_comm, and_self]

/-- A global offset subtracts from opening scores and adds to closing scores. -/
def shift (c : ℤ) (x : Scan) : Scan :=
  ⟨x.through, x.start + (↑(-c) : Weight), x.finish + (↑c : Weight), x.pair⟩

@[simp] theorem shift_empty (c : ℤ) : shift c empty = empty := by simp [shift, empty]

theorem shift_atom (c : ℤ) (clear : Bool) (a b : Weight) :
    shift c (atom clear a b) = atom clear (a + (↑(-c) : Weight)) (b + (↑c : Weight)) := rfl

theorem shift_merge (c : ℤ) (l r : Scan) :
    shift c (merge l r) = merge (shift c l) (shift c r) := by
  have hzero : (↑(-c) : Weight) + (↑c : Weight) = 0 := by
    exact_mod_cast neg_add_cancel c
  have he (a b : Weight) :
      a + (↑(-c) : Weight) + (b + (↑c : Weight)) = a + b := by
    calc
      _ = (a + b) + ((↑(-c) : Weight) + (↑c : Weight)) := by ac_rfl
      _ = _ := by rw [hzero, add_zero]
  cases l
  cases r
  simp only [shift, merge, Scan.mk.injEq, max_add_weight, he, true_and, and_true]
  constructor <;> (congr 1; ac_rfl)

/-- Right fold: in particular, no artificial zero-gain pair is introduced. -/
def summarize (xs : List Scan) : Scan := xs.foldr merge empty

@[simp] theorem summarize_nil : summarize [] = empty := rfl

@[simp] theorem summarize_cons (x : Scan) (xs : List Scan) :
    summarize (x :: xs) = merge x (summarize xs) := rfl

theorem summarize_append (xs ys : List Scan) :
    summarize (xs ++ ys) = merge (summarize xs) (summarize ys) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, merge_assoc]

theorem summarize_map_shift (c : ℤ) (xs : List Scan) :
    summarize (xs.map (shift c)) = shift c (summarize xs) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, shift_merge]

end Scan

/-- Store both opening/closing directions. Reflection reverses roles, not dates. -/
structure BidirectionalScan where
  forward : Scan
  reverse : Scan

namespace BidirectionalScan

def merge (l r : BidirectionalScan) : BidirectionalScan :=
  ⟨Scan.merge l.forward r.forward, Scan.merge l.reverse r.reverse⟩

def translate (c : ℤ) (x : BidirectionalScan) : BidirectionalScan :=
  ⟨Scan.shift c x.forward, Scan.shift c x.reverse⟩

def reflect (c : ℤ) (x : BidirectionalScan) : BidirectionalScan :=
  ⟨Scan.shift c x.reverse, Scan.shift c x.forward⟩

theorem translate_merge (c : ℤ) (l r : BidirectionalScan) :
    translate c (merge l r) = merge (translate c l) (translate c r) := by
  simp [translate, merge, Scan.shift_merge]

theorem reflect_merge (c : ℤ) (l r : BidirectionalScan) :
    reflect c (merge l r) = merge (reflect c l) (reflect c r) := by
  simp [reflect, merge, Scan.shift_merge]

end BidirectionalScan

end QuantumQueryProblems.StockTrading
