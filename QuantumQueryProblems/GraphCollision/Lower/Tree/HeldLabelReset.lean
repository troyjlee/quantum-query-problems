import QuantumQueryProblems.GraphCollision.Lower.Tree.Direct
import QuantumQueryProblems.GraphCollision.Lower.Tree.Untouched

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# The correction intertwines queries outside changed label subtrees

At such a label, resetting the planted coordinates is invisible to the
query. Its action in the positive basis preserves the entire assignment,
so the reset and its scalar factor are the same throughout the image.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def resetSites (e : D.edges) (i : D.Row e) : Finset (Register X Y) :=
  insert (.inr e.1.2) (D.released e i)

theorem resetSites_eq {i j : D.Row e} (he : i.1.1 = j.1.1) :
    D.resetSites e i = D.resetSites e j := by
  ext g
  simp only [resetSites,mem_insert,D.mem_released,he]

theorem correction_factor (p r s : ℝ) (i : D.Row e) (x : StringIdx A X Y) (g : Register X Y) :
    D.corrFactor p r s e i (.inr g) (x (.inr g)) =
      (if g ∈ D.resetSites e i then rot (bias r s g) (decide (g = .inr e.1.2)) (x (.inr g))
        else 1) * (D.positive e).hidden (bias r s) i g
          (reset (D.resetSites e i) x (.inr g)) := by
  classical
  by_cases ht : g = .inr e.1.2
  · subst g
    have hf : (D.positive e).forced i.1.1 (.inr e.1.2) false := .inl ⟨rfl,(D.edge_hit e).2,rfl⟩
    simp [D.corr_marker,resetSites,reset,(D.positive e).hidden_forced _ hf,bias]
  by_cases hg : g ∈ D.released e i
  · obtain ⟨hr,_,hf⟩ := (D.mem_released _ _ _).mp hg
    have hpos : (D.positive e).forced i.1.1 g false := .inl hr
    simp [corrFactor,ht,hr,hf,hg,resetSites,reset,(D.positive e).hidden_forced _ hpos]
  have hn : ¬ (D.req e.1.1 e.1.2.1 g false ∧ ¬ D.negative.forced i.1.1 g false) :=
    fun h => hg ((D.mem_released _ _ _).mpr ⟨h.1,ht,h.2⟩)
  simp only [corrFactor,Sum.elim_inr,resetSites,mem_insert,ht,hg,or_self,ite_false,
    one_mul,reset,ite_eq_right hn]

theorem correction_column (p r s : ℝ) (e : D.edges) (i : D.Row e) (x : StringIdx A X Y) :
    D.correction p r s e x i = insertion r s e.1.2 (D.resetSites e i) x *
        D.positiveMat p r s e (reset (D.resetSites e i) x) i := by
  rw [correction,prodMat,of_apply,Fintype.prod_sum_type]
  simp only [D.correction_factor,prod_mul_distrib]
  rw [mul_left_comm,positiveMat,Rule.column_word]
  rfl

theorem reset_label (ha : D.away (.inr y) e) (hd : ¬ D.Deleted e y.1) (hn : ¬ D.Hit e.1.1 y)
    (i : D.Row e) (x : StringIdx A X Y) :
    D.negRead (raw (reset (D.resetSites e i) x)) (.inr y) = D.negRead (raw x) (.inr y) := by
  let z := reset (D.resetSites e i) x
  have he (g : Register X Y) (b : Bool) (hb : visibleReq y g b) : g ∉ D.resetSites e i := by
    intro hg
    rcases mem_insert.mp hg with rfl | hg
    · exact ha hb.1
    have hr := ((D.mem_released _ _ _).mp hg).1
    rcases g with g | v
    · obtain ⟨l,rfl⟩ := hb.1
      exact hd ⟨l,hr.1,hr.2.1,of_decide_eq_false hr.2.2.symm⟩
    obtain ⟨rfl,_⟩ := hb
    exact hn ⟨by rw [hr.1]; exact (D.edge_hit e).1,hr.2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [D.neg_label,D.neg_label,← fits_label,← fits_label]
  unfold Rule.Fits
  refine forall_congr' fun g => forall_congr' fun b => forall_congr' fun hb => ?_
  simp [reset,he g b hb]

theorem label_response_zero (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : D.away (.inr y) e)
    (hd : ¬ D.Deleted e y.1) (hn : ¬ D.Hit e.1.1 y) :
    D.response p r s (.inr y) e = 0 := by
  let V := D.correction p r s e
  let U := D.positiveMat p r s e
  let P := D.negMarks.P (.inr y)
  let Q := D.queryMatrix p r s (.inr y) e
  have hu : Uᵀ * U = 1 := D.positiveMat_iso hp hp' hr hr' hs hs' e
  have hv : V * Uᵀ * U = V := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
  have ht : V * Q = P * V := by
    change V * (Uᵀ * (D.readOp (.inr y) e * U)) = P * V
    rw [← Matrix.mul_assoc]
    ext x j
    let c := insertion r s e.1.2 (D.resetSites e j) x
    let x' := reset (D.resetSites e j) x
    let ev := fun w => (LinearMap.proj w : (StringIdx A X Y → ℝ) →ₗ[ℝ] ℝ)
    let M := LinearMap.ker ((ev x).comp (Matrix.mulVecLin (V * Uᵀ)) - c • ev x')
    have hx (i : D.Row e) (he : i.1.1 = j.1.1) : (fun w => U w i) ∈ M := by
      change (V * Uᵀ * U) x i - c * U x' i = 0
      rw [hv,sub_eq_zero]
      unfold V
      rw [D.correction_column,D.resetSites_eq he]
    have hm : (fun w => (D.readOp (.inr y) e * U) w j) ∈ M :=
      D.query_label_mem p hr hr' hs hs' j y hn fun _ i he _ => hx i he
    change (V * Uᵀ * (D.readOp (.inr y) e * U)) x j -
      c * (D.readOp (.inr y) e * U) x' j = 0 at hm
    rw [sub_eq_zero] at hm
    rw [hm]
    have hread : D.negRead (raw x') (.inr y) = D.negRead (raw x) (.inr y) :=
      D.reset_label ha hd hn j x
    have hcol : V x j = c * U x' j := D.correction_column p r s e j x
    have he : D.readOp (.inr y) e * U = P * U := D.away_read p r s _ ha
    rw [he]
    simp only [P,negMarks,physical,bitDiag,diagonal_mul,hread,hcol,mul_left_comm]
  have hq : Qᵀ = Q := D.query_symm _ _ _ _ _
  have hP : Pᵀ = P := D.negMarks.symm _
  have he := congrArg Matrix.transpose ht
  rw [transpose_mul,transpose_mul,hq,hP] at he
  exact sub_eq_zero.mpr he

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
