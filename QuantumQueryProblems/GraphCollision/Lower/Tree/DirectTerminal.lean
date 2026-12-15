import QuantumQueryProblems.GraphCollision.Lower.Tree.DirectCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Charging a correction at the terminal level

For a point query the number of candidate points per marker is bounded
by the degree, with a discount in the squared norm. For a label query
the same discount comes from the number of candidates.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {v : A ⊕ (Path X × Y)} {h : Fin (k + 1) → ℝ}

def terminalPoints (v : A ⊕ (Path X × Y)) (y : Path X × Y) :=
  match v with
  | .inl _ => D.points y
  | .inr x => (D.points y).filter fun a => x.2 ≠ y.2 ∧ x.2 ∈ D.last a

def BottomCase (v : A ⊕ (Path X × Y)) (e : D.edges) : Prop :=
  e.1.2.1 ∈ D.queryPaths v ∧ e.1.1 ∈ D.terminalPoints v e.1.2

lemma bottom_point {u : A} (ht : e.1.2.1 ∈ D.paths u) : D.BottomCase (.inl u) e :=
  ⟨ht, (D.mem_points _ _).mpr (D.edge_hit e)⟩

lemma bottom_label {x : Path X × Y} (ha : D.away (.inr x) e) (hx : D.Hit e.1.1 x)
    (hd : ¬D.Deleted e x.1) : D.BottomCase (.inr x) e := by
  have ht : x.1 = e.1.2.1 := by_contra fun hn => hd (D.deleted_of_hit hx hn)
  exact ⟨mem_singleton.mpr ht.symm, mem_filter.mpr ⟨(D.mem_points _ _).mpr (D.edge_hit e),
    (fun he => ha (Prod.ext ht he).symm),hx.2⟩⟩

def bottomRate (d : ℕ) : A ⊕ (Path X × Y) → ℝ
  | .inl _ => d / (Fintype.card Y : ℝ)
  | .inr _ => 1

def bottomDegree (z d : ℕ) : A ⊕ (Path X × Y) → ℝ
  | .inl _ => 2 * ((z : ℝ) ^ k * d)
  | .inr _ => 2 * ((z : ℝ) ^ k * d) * d / Fintype.card Y

lemma terminalPoints_le (sp : D.Sparse z d) (v : A ⊕ (Path X × Y)) (y : Path X × Y) :
    ((D.terminalPoints v y).card : ℝ) ≤ bottomDegree z d v := by
  rcases v with u | x
  · exact sp.degree _
  by_cases hn : x.2 = y.2
  · simp only [terminalPoints, hn, ne_eq, not_true_eq_false, false_and, filter_false, card_empty,
      Nat.cast_zero, bottomDegree]
    positivity
  simpa [terminalPoints,bottomDegree,hn] using sp.other y x.2 hn

open Classical in
lemma bottom_count (reg : D.Regular z d) (sp : D.Sparse z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : ∀ i, 0 < h i) (v : A ⊕ (Path X × Y)) (j : D.Col) :
    (((D.reading p r s h v j).filter (D.BottomCase v)).card : ℝ) ≤
      (z : ℝ)^k * ((4 * h (Fin.last k) + 1) * bottomDegree z d v) := by
  let S := D.reading p r s h v j
  let i := Fin.last k
  have hb : 0 ≤ bottomDegree z d v := by cases v <;> simp only [bottomDegree] <;> positivity
  have hc : 0 ≤ 4 * h i + 1 := by have := hh i; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ((D.queryPaths v).card : ℝ) ≤ (z : ℝ)^k by exact_mod_cast D.queryPaths_le reg hz v)
    (mul_nonneg hc hb))
  refine cover_card_const _ _ (fun t => S.filter
    (fun e => t = e.1.2.1 ∧ e.1.1 ∈ D.terminalPoints v e.1.2)) ?_ ?_
  · intro e he
    obtain ⟨he,ht,hu⟩ := mem_filter.mp he
    exact ⟨_,ht,mem_filter.mpr ⟨he,rfl,hu⟩⟩
  intro t _
  let L := D.possible v j i t (h i)
  have hl : (L.card : ℝ) ≤ 4 * h i + 1 :=
    (D.possible_le _ _ _ _ (hh _)).trans (by linarith [hh i])
  refine le_trans (D.covered_edges _ L (D.terminalPoints v) ?_
    (fun y _ => D.terminalPoints_le sp v y)) (mul_le_mul_of_nonneg_right hl hb)
  intro e he
  obtain ⟨hm,ht,hu⟩ := mem_filter.mp he
  exact ⟨D.read_marker hp hp' hr hr' hs hs' hh hm _ _ (fun l _ => congrFun ht l),hu⟩

def directFee (z d : ℕ) (p s : ℝ) (h : Fin (k + 1) → ℝ)
    (X : Fin k → Type) [∀ i, Fintype (X i)] (Y : Type) [Fintype Y] :=
  64 * p * ((d : ℝ) * s + 1) * (z : ℝ)^k *
    ((∑ i : Fin k, (4 * h i.castSucc + 1) *
       (2 * ((z : ℝ)^k * d) * z / Fintype.card (X i))) +
      (4 * h (Fin.last k) + 1) * (2 * ((z : ℝ)^k * d) * d / Fintype.card Y))

open Classical in
theorem direct_aggregate (reg : D.Regular z d) (sp : D.Sparse z d) (hz : 1 ≤ z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : ∀ i, 0 < h i) (v : A ⊕ (Path X × Y))
    (he : ∀ e, D.away v e → ‖D.correctionDiff p r s h v e‖ ^ 2 ≤
      (if D.SideCase v e then 64 * p * ((d : ℝ) * s + 1) else 0) +
      (if D.BottomCase v e then 64 * p * ((d : ℝ) * s + 1) * bottomRate d v else 0))
    (hb : directFee z d p s h X Y ≤ 3 ^ 2) : ‖stack (D.correctionDiff p r s h v)‖ ≤ 3 := by
  let c := 64 * p * ((d : ℝ) * s + 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ bottomRate d v := by cases v <;> simp only [bottomRate] <;> positivity
  refine D.direct_sum hp hp' hr hr' hs hs' h v fun j => ?_
  refine le_trans (sum_le_sum (s := D.reading p r s h v j) (fun e hE => he e (by
    obtain ⟨w,hw⟩ := (mem_filter.mp hE).2
    by_contra hn
    exact hw (by simp [D.direct_zero p r s h v hn])))) ?_
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (D.side_count reg sp hz hp hp' hr hr' hs hs' hh v j) hc)
    (mul_le_mul_of_nonneg_right (D.bottom_count reg sp hz hp hp' hr hr' hs hs' hh v j)
      (mul_nonneg hc hd))).trans (le_trans ?_ hb)
  cases v <;> simp only [bottomRate,bottomDegree,directFee,c] <;> exact le_of_eq (by ring)

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
