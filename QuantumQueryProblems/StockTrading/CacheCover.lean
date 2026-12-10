import QuantumQueryProblems.StockTrading.CacheTraversal

/-!
# Ordered dyadic day cover of the cache
-/

namespace QuantumQueryProblems.StockTrading.Preopened

def pathValue (p : List Bool) : ℕ :=
  p.foldl (fun a b => 2 * a + if b then 1 else 0) 0

theorem pathValue_snoc (p : List Bool) (b : Bool) :
    pathValue (p ++ [b]) = 2 * pathValue p + if b then 1 else 0 := by
  simp [pathValue, List.foldl_append]

/-- The ordered list of absolute dates in a dyadic tile. -/
def addressDays (a : CacheTree.Address) : List ℕ :=
  List.range' (pathValue a.1 * 2 ^ a.2) (2 ^ a.2)

theorem addressDays_split (basePath : List Bool) (h : ℕ) :
    addressDays (basePath ++ [false], h) ++ addressDays (basePath ++ [true], h) =
      addressDays (basePath, h + 1) := by
  simp only [addressDays, pathValue_snoc, Bool.false_eq_true, ite_false, add_zero,
    Bool.true_eq, ite_true, pow_succ]
  have h₁ : (2 * pathValue basePath + 1) * 2 ^ h =
      2 * pathValue basePath * 2 ^ h + 2 ^ h := by ring
  rw [h₁, List.range'_append_1]
  congr 1 <;> ring

namespace CacheTree

variable {T Q : Type}

/-- The frontier addresses retain the order of traversal. Raw tiles and
spent leaves are both leaves of this structural cover. -/
def cover : ℕ → List Bool → CacheTree T Q → List Address
  | h + 1, p, .fork l r =>
    cover h (p ++ [false]) l ++ cover h (p ++ [true]) r
  | h, p, _ => [(p,h)]

/-- The frontier addresses partition the whole dyadic block in order,
including the singleton spent leaves. -/
theorem cover_days (h : ℕ) (basePath : List Bool) (t : CacheTree T Q) :
    (cover h basePath t).flatMap addressDays = addressDays (basePath,h) := by
  induction h generalizing basePath t with
  | zero => cases t <;> simp [cover]
  | succ h ih =>
    cases t with
    | raw x => simp [cover]
    | spent q => simp [cover]
    | fork l r =>
      simp only [cover, List.flatMap_append, ih, addressDays_split]

end CacheTree

end QuantumQueryProblems.StockTrading.Preopened
