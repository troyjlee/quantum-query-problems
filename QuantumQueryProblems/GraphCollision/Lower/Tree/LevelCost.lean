import QuantumQueryProblems.GraphCollision.Lower.Tree.SiteCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# The cost of all rivals for a proposed planted point

The common-basis column determines two sets at every level. The assignments
supply a set of blocked sites and the visible excitations supply a set of
marked sites. The first set may be truncated before we know the planted
point, since surviving rows satisfy the cutoff.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def pool {y : Path X × Y} (j : D.LabelIdx y) (i : Fin (k + 1)) (H : ℝ) : Finset A := by
  classical
  let P := univ.filter fun a => ∃ t, j.1.1 a = some t ∧ Shared i y.1 t
  exact if (P.card : ℝ) ≤ 2 * H then P else ∅

theorem pool_card (j : D.LabelIdx y) (i : Fin (k + 1)) {H : ℝ} (hH : 0 < H) :
    ((D.pool j i H).card : ℝ) ≤ 2 * H := by
  unfold pool
  dsimp
  split
  · assumption
  rw [card_empty, Nat.cast_zero]
  positivity

/-- Marked flags with no marked terminal descendant. -/
def flagged (j : D.LabelIdx y) (i : Fin k) : Finset (X i) := by
  classical
  exact univ.filter fun g => j.1.2 (.inl (child y.1 i g)) = true ∧
    ∀ u : Path X × Y, Through u.1 (child y.1 i g) → j.1.2 (.inr u) = false

/-- Marked labels on the planted path. -/
def tagged (j : D.LabelIdx y) : Finset Y := univ.filter fun g => j.1.2 (.inr (y.1,g)) = true

def atomCost (j : D.LabelIdx y) (r s μ : ℝ) (h : Fin (k + 1) → ℝ) :
    Register X Y → ℝ
  | .inl ⟨i,_,g⟩ => siteCost r μ (h i.castSucc)
      ((D.pool j i.castSucc (h i.castSucc)).biUnion (D.pick i)) (D.flagged j i) g
  | .inr (_,g) => siteCost s μ (h (Fin.last k))
      ((D.pool j (Fin.last k) (h (Fin.last k))).biUnion D.last) (D.tagged j) g

def levelCost (j : D.LabelIdx y) (r s μ : ℝ) (h : Fin (k + 1) → ℝ) (a : A) : ℝ :=
  (∑ i : Fin k, ∑ g ∈ (D.pick i a).erase (y.1 i),
    D.atomCost j r s μ h (.inl (child y.1 i g))) +
  ∑ g ∈ (D.last a).erase y.2, D.atomCost j r s μ h (.inr (y.1,g))

theorem levelCost_eq (j : D.LabelIdx e.1.2) (r s μ : ℝ) (h : Fin (k + 1) → ℝ) :
    D.levelCost j r s μ h e.1.1 = ∑ g ∈ D.rivals e, D.atomCost j r s μ h g :=
  (D.sum_rivals _ _).symm

theorem atomCost_nonneg (j : D.LabelIdx y) (hr : 0 ≤ r) (hs : 0 ≤ s) (μ : ℝ)
    {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) (g : Register X Y) :
    0 ≤ D.atomCost j r s μ h g := by
  rcases g with ⟨i,P,g⟩ | ⟨t,g⟩
  · exact siteCost_nonneg hr (hh _) _ _ _ _
  exact siteCost_nonneg hs (hh _) _ _ _ _

theorem levelCost_nonneg (j : D.LabelIdx y) (hr : 0 ≤ r) (hs : 0 ≤ s) (μ : ℝ)
    {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) (a : A) : 0 ≤ D.levelCost j r s μ h a := by
  have hnn := D.atomCost_nonneg j hr hs μ hh
  exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _)
    (sum_nonneg fun _ _ => hnn _)

private theorem pool_cost {G : Type} [DecidableEq G] (L : A → Finset G) {t : ℕ}
    (reg : ∀ a, (L a).card = t) (j : D.LabelIdx y) (i : Fin (k + 1)) {q H μ : ℝ}
    (hq : 0 ≤ q) (hH : 0 < H) (hμ : (t : ℝ) * q ≤ μ) :
    (((D.pool j i H).biUnion L).card : ℝ) * q ≤ 2 * H * (μ + 2) ^ 2 := by
  have h1 : (((D.pool j i H).biUnion L).card : ℝ) ≤ 2 * H * t := by
    have ha : ((D.pool j i H).biUnion L).card ≤ ∑ a ∈ D.pool j i H, (L a).card :=
      card_biUnion_le
    refine (Nat.cast_le.mpr ha).trans ?_
    simp only [reg, sum_const, smul_eq_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (D.pool_card j i hH) (by positivity)
  refine (mul_le_mul_of_nonneg_right h1 hq).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hμ.trans (by nlinarith [sq_nonneg (μ + 1)])) (by positivity)

theorem levelCost_sum (reg : D.Regular z d) (sp : D.Sparse z d) (j : D.LabelIdx y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) {h : Fin (k + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    ∑ a ∈ D.points y, D.levelCost j r s (k * z * r + d * s) h a ≤
      (∑ i : Fin k, (4 * h i.castSucc + 1) *
        (2 * ((z : ℝ) ^ k * d) * z / Fintype.card (X i))) +
      (4 * h (Fin.last k) + 1) * (2 * ((z : ℝ) ^ k * d) * d / Fintype.card Y) := by
  have hμ : 0 ≤ (k : ℝ) * z * r + d * s := by positivity
  simp only [levelCost, sum_add_distrib]
  rw [sum_comm]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · have hz : (z : ℝ) * r ≤ (k : ℝ) * z * r + d * s := by
      rw [mul_assoc]
      have hk : (1 : ℝ) ≤ k := by
        exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt))
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity) hk) (by positivity)
    have hc := D.pool_cost (D.pick i) (reg.1 i) j i.castSucc hr (hh i.castSucc) hz
    have hsum := siteCost_sum (D.points y) (D.pick i) (y.1 i) (by positivity)
      (sp.sibling y i) hr (hh i.castSucc) _ (D.flagged j i) hc hμ
    exact hsum
  have hd : (d : ℝ) * s ≤ (k : ℝ) * z * r + d * s := le_add_of_nonneg_left (by positivity)
  have hc := D.pool_cost D.last reg.2 j (Fin.last k) hs (hh (Fin.last k)) hd
  have hsum := siteCost_sum (D.points y) D.last y.2 (by positivity) (sp.other y) hs
    (hh (Fin.last k)) _ (D.tagged j) hc hμ
  exact hsum

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
