import QuantumQueryProblems.StockTrading.WitnessFold
import QuantumQueryProblems.StockTrading.CacheTraversal

/-!
# The cached sweep

Raw tiles never have their stored summaries changed. The running state is
updated only by spent quotes. Folding a cache or its ordered frontier gives
the same witnessed summary and final state.
-/

namespace QuantumQueryProblems.StockTrading

open Preopened

structure RawTile (ι : Type) where
  forward : WitnessScan ι
  reverse : WitnessScan ι

structure SweepState where
  holding : Bool
  offset : ℤ

namespace SweepState

def idle : SweepState := ⟨false, 0⟩

def step (s : SweepState) (q : Quote) : SweepState :=
  ⟨!s.holding, s.offset + 2 * holdingSign s.holding * mid q⟩

end SweepState

namespace RawTile

def current {ι : Type} (s : SweepState) (t : RawTile ι) : WitnessScan ι :=
  WitnessScan.shift s.offset (if s.holding then t.reverse else t.forward)

end RawTile

abbrev FrontierItem (ι : Type) := RawTile ι ⊕ Quote

namespace FrontierItem

def eval {ι : Type} (s : SweepState) : FrontierItem ι → WitnessScan ι × SweepState
  | .inl t => (t.current s, s)
  | .inr q => (⟨q.canBuy && q.canSell, ⊥, ⊥, ⊥⟩, s.step q)

end FrontierItem

def sweepFrontier {ι : Type} [LinearOrder ι] :
    List (FrontierItem ι) → SweepState → WitnessScan ι × SweepState
  | [], s => (WitnessScan.empty, s)
  | i :: is, s =>
    let cur := FrontierItem.eval s i
    let rest := sweepFrontier is cur.2
    (WitnessScan.merge cur.1 rest.1, rest.2)

theorem sweepFrontier_append {ι : Type} [LinearOrder ι]
    (l r : List (FrontierItem ι)) (s : SweepState) :
    sweepFrontier (l ++ r) s =
      let first := sweepFrontier l s
      let last := sweepFrontier r first.2
      (WitnessScan.merge first.1 last.1, last.2) := by
  induction l generalizing s with
  | nil => simp [sweepFrontier]
  | cons i is ih =>
    simp only [List.cons_append, sweepFrontier, ih, WitnessScan.merge_assoc]

def cacheFrontier {ι : Type} : CacheTree (RawTile ι) Quote → List (FrontierItem ι)
  | .raw x => [.inl x]
  | .spent q => [.inr q]
  | .fork l r => cacheFrontier l ++ cacheFrontier r

def sweepCache {ι : Type} [LinearOrder ι] :
    CacheTree (RawTile ι) Quote → SweepState → WitnessScan ι × SweepState
  | .raw x, s => FrontierItem.eval s (.inl x)
  | .spent q, s => FrontierItem.eval s (.inr q)
  | .fork l r, s =>
    let left := sweepCache l s
    let right := sweepCache r left.2
    (WitnessScan.merge left.1 right.1, right.2)

theorem sweepCache_eq_frontier {ι : Type} [LinearOrder ι]
    (t : CacheTree (RawTile ι) Quote) (s : SweepState) :
    sweepCache t s = sweepFrontier (cacheFrontier t) s := by
  induction t generalizing s with
  | raw x => simp [sweepCache, cacheFrontier, sweepFrontier]
  | spent q => simp [sweepCache, cacheFrontier, sweepFrontier]
  | fork l r ihl ihr =>
    simp only [sweepCache, cacheFrontier, sweepFrontier_append, ihl, ihr]

def dayState {n : ℕ} (market : Fin n → Quote) (h : Holdings n) (i : Fin n) : SweepState :=
  ⟨h i.castSucc, spentOffset market h i⟩

theorem dayState_step {n : ℕ} (market : Fin n → Quote) (h : Holdings n) {i j : Fin n}
    (hj : j.val = i.val + 1) (hspent : h i.castSucc ≠ h i.succ) :
    (dayState market h i).step (market i) = dayState market h j := by
  have hsucc : i.succ = j.castSucc := Fin.ext hj.symm
  have hb : (!h i.castSucc) = h i.succ := by
    cases ha : h i.castSucc <;> cases hc : h i.succ <;> simp_all
  simp only [dayState, SweepState.step]
  rw [spentOffset_step market h hj, spentIncrement_eq, ite_eq_right hspent, hb, hsucc]

theorem dayState_clear {n : ℕ} (market : Fin n → Quote) (h : Holdings n) {i j : Fin n}
    (hj : j.val = i.val + 1) (hclear : h i.castSucc = h i.succ) :
    dayState market h i = dayState market h j := by
  have hsucc : i.succ = j.castSucc := Fin.ext hj.symm
  simp [dayState, hclear, hsucc, spentOffset_step market h hj, spentIncrement_eq]

end QuantumQueryProblems.StockTrading
