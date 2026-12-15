import QuantumQueryProblems.GraphCollision.Lower.Tree.Action
import QuantumQueryProblems.GraphCollision.Lower.Tree.Held

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Action of the correction away from sites exposed to the point query

For a fixed queried point u, keep the restrictions on all sites touched
by a possible path of u. Every remaining change to a positive basis
column is a reset at a site with no effect on this query, followed by a
scalar factor. These operations depend only on the other assignments.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

variable {u : A} {i j : D.Row e}

open Classical in
def relaxed (u : A) (e : D.edges) (j : D.Row e) : Finset (Register X Y) :=
  insert (.inr e.1.2) ((D.released e j).filter (fun g => ¬ D.Touched u g))

theorem mem_relaxed (u : A) (e : D.edges) (j : D.Row e) (g : Register X Y) :
    g ∈ D.relaxed u e j ↔ g = .inr e.1.2 ∨ g ∈ D.released e j ∧ ¬ D.Touched u g := by
  simp [relaxed]

theorem relaxed_untouched (ha : ¬ D.Hit u e.1.2) {g : Register X Y}
    (hg : g ∈ D.relaxed u e i) : ¬ D.Touched u g := by
  rcases (D.mem_relaxed _ _ _ _).mp hg with rfl | hh
  · exact D.target_untouched ha
  exact hh.2

theorem relaxed_subset (he : ∀ a, a ≠ u → i.1.1 a = j.1.1 a) :
    D.relaxed u e i ⊆ D.relaxed u e j := by
  intro g hg
  rw [D.mem_relaxed] at hg ⊢
  rcases hg with hh | ⟨hg,hn⟩
  · exact .inl hh
  obtain ⟨hr,hg,hf⟩ := (D.mem_released _ _ _).mp hg
  refine .inr ⟨(D.mem_released _ _ _).mpr ⟨hr,hg,?_⟩,hn⟩
  intro hf'
  obtain ⟨a,t,ha,hb⟩ := hf'.resolve_left id
  by_cases hu : a = u
  · subst a
    exact hn ⟨t,(j.2.1 _ _ ha).1,false,hb⟩
  exact hf (.inr ⟨a,t,(he a hu).trans ha,hb⟩)

theorem relaxed_eq (he : ∀ a, a ≠ u → i.1.1 a = j.1.1 a) :
    D.relaxed u e i = D.relaxed u e j :=
  Subset.antisymm (D.relaxed_subset he) (D.relaxed_subset fun a ha => (he a ha).symm)

def reset (L : Finset (Register X Y)) (x : StringIdx A X Y) : StringIdx A X Y :=
  Sum.elim (fun a => x (.inl a)) (fun g => if g ∈ L then false else x (.inr g))

def insertion (r s : ℝ) (y : Path X × Y) (L : Finset (Register X Y)) (x : StringIdx A X Y) :=
  ∏ g : Register X Y, if g ∈ L then rot (bias r s g) (decide (g = .inr y)) (x (.inr g)) else 1

theorem relaxed_factor (p r s : ℝ) (u : A) (i : D.Row e) (x : StringIdx A X Y)
    (g : Register X Y) :
    D.partialFactor (D.Touched u) p r s e i (.inr g) (x (.inr g)) =
      (if g ∈ D.relaxed u e i then rot (bias r s g) (decide (g = .inr e.1.2)) (x (.inr g))
        else 1) * (D.positive e).hidden (bias r s) i g
          (reset (D.relaxed u e i) x (.inr g)) := by
  classical
  by_cases ht : g = .inr e.1.2
  · subst g
    have hm : Sum.inr e.1.2 ∈ D.relaxed u e i := mem_insert_self _ _
    have hn : Sum.inr e.1.2 ∉ D.held (D.Touched u) e i := by
      simp [D.mem_held,D.mem_released]
    have hf : (D.positive e).forced i.1.1 (.inr e.1.2) false := .inl ⟨rfl,(D.edge_hit e).2,rfl⟩
    simp [partialFactor,hn,D.corr_marker,hm,reset,(D.positive e).hidden_forced _ hf,bias]
  by_cases hg : g ∈ D.released e i
  · obtain ⟨hr,_,hf⟩ := (D.mem_released _ _ _).mp hg
    have hpos : (D.positive e).forced i.1.1 g false := .inl hr
    have he (b : Bool) : D.corrFactor p r s e i (.inr g) b = rot (bias r s g) false b := by
      simp only [corrFactor,Sum.elim_inr,ite_eq_right ht,ite_eq_left (And.intro hr hf)]
    by_cases hh : D.Touched u g <;>
      simp [partialFactor,D.mem_held,D.mem_relaxed,hg,ht,hh,reset,
        (D.positive e).hidden_forced _ hpos,he]
  have hn : ¬ (D.req e.1.1 e.1.2.1 g false ∧ ¬ D.negative.forced i.1.1 g false) :=
    fun h => hg ((D.mem_released _ _ _).mpr ⟨h.1,ht,h.2⟩)
  simp only [partialFactor,Sum.elim_inr,D.mem_held,D.mem_relaxed,hg,ht,
    false_and,or_self,ite_false,one_mul,reset,corrFactor,ite_eq_right hn]

theorem partial_column (p r s : ℝ) (u : A) (e : D.edges) (i : D.Row e)
    (x : StringIdx A X Y) :
    D.partialCorrection (D.Touched u) p r s e x i =
      insertion r s e.1.2 (D.relaxed u e i) x *
        D.positiveMat p r s e (reset (D.relaxed u e i) x) i := by
  rw [partialCorrection,prodMat,of_apply,Fintype.prod_sum_type]
  simp only [D.relaxed_factor,prod_mul_distrib]
  rw [mul_left_comm,positiveMat,Rule.column_word]
  rfl

theorem reset_read (ha : ¬ D.Hit u e.1.2) (j : D.Row e) (x : StringIdx A X Y) :
    D.negRead (raw (reset (D.relaxed u e j) x)) (.inl u) = D.negRead (raw x) (.inl u) := by
  let z := reset (D.relaxed u e j) x
  have hcoin : u ∈ (raw z).1 ↔ u ∈ (raw x).1 := by simp [raw,z,reset]
  have he (t : Path X) : D.Eligible u (raw z).2 t ↔ D.Eligible u (raw x).2 t := by
    by_cases ht : t ∈ D.paths u
    · rw [← D.fits_point z u ht,← D.fits_point x u ht]
      unfold Rule.Fits
      refine forall_congr' fun g => forall_congr' fun b => forall_congr' fun hb => ?_
      have hn : g ∉ D.relaxed u e j :=
        fun hg => D.relaxed_untouched ha hg ⟨t,ht,b,hb⟩
      simp [z,reset,hn]
    exact iff_of_false (fun h => ht h.1) (fun h => ht h.1)
  apply Bool.eq_iff_iff.mpr
  rw [D.neg_point,D.neg_point,hcoin,exists_congr he]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
