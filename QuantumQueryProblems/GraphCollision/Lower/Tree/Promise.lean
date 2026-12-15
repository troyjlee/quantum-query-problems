import QuantumQueryProblems.GraphCollision.Lower.Tree.Physical
import QuantumQueryComplexity.Duality.MainOn

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Graph collision with at most one colliding edge

The promise is on the original vertex marks. The input coordinates of the
adversary may read a promised string more than once. We apply the promise
adversary bound directly to those two read maps, including after padding.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {V W I J : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def AtMostOne (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ¬HasCollision G x ∨ ∃ u v, ∀ a b, G.Adj a b → x a = true → x b = true →
    (a = u ∧ b = v) ∨ (a = v ∧ b = u)

def promisedQueries (G : SimpleGraph V) [DecidableRel G.Adj] :=
  qQueryOn (fun x : {x : V → Bool // AtMostOne G x} => x.1)
    (fun x => graphCollision G x.1) (1 / 3)

theorem AtMostOne.map {G : SimpleGraph V} {x : V → Bool} (h : AtMostOne G x) (e : V ↪ W) :
    AtMostOne (G.map e) (padInput e x) := by
  classical
  rcases h with h | ⟨u, v, h⟩
  · left
    rw [hasCollision_map_iff, show padInput e x ∘ e = x from funext (padInput_apply e x)]
    exact h
  right
  refine ⟨e u, e v, ?_⟩
  intro u' v' he
  rw [SimpleGraph.map_adj] at he
  obtain ⟨a, b, hab, rfl, rfl⟩ := he
  intro ha hb
  rw [padInput_apply] at ha hb
  rcases h a b hab ha hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

def physicalRead (r : I → V → Bool) : Readout (physical r) I where
  R := 1
  read := r
  iso := by simp
  eig := by simp [physical]
  active := fun a => ⟨a, by simp⟩

theorem physical_mask (l : I → V → Bool) (r : J → V → Bool) (B : Matrix I J ℝ)
    (e : V ↪ W) (v : W) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, ‖queryDiff (physical l) (physical r) B u‖ ≤ c) :
    ‖B ⊙ rectDOn (fun i => padInput e (l i)) (fun j => padInput e (r j)) v‖ ≤ c := by
  by_cases he : ∃ u, e u = v
  · obtain ⟨u, rfl⟩ := he
    rw [rectDOn_padInput_apply]
    simpa [physicalRead] using ((physicalRead l).mask_le (physicalRead r) B u).trans (h u)
  push Not at he
  rw [rectDOn_padInput_of_forall_ne _ _ e he, hadamard_zero, norm_zero]
  exact hc

open Classical in
/-- Signed adversary bound on the promise domain of actual vertex assignments. -/
def promisedAdv (G : SimpleGraph V) [DecidableRel G.Adj] :=
  advPMOn (fun x : {x : V → Bool // AtMostOne G x} => x.1)
    (fun x => graphCollision G x.1)

/-- A common lower bound for the adversary and query complexity. -/
def score (G : SimpleGraph V) [DecidableRel G.Adj] := promisedAdv G / 36

theorem score_le_adv (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G ≤ promisedAdv G := by
  classical
  have ha : 0 ≤ promisedAdv G :=
    advPMOn_nonneg (fun _ _ he => congrArg (graphCollision G) he)
  unfold score
  linarith

theorem score_le_queries (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G ≤ promisedQueries G := by
  classical
  unfold promisedQueries
  refine le_qQueryOn_real (queryCounts_nonempty (fun _ _ he => congrArg (graphCollision G) he)
    (by norm_num)) fun q U _ _ A hA => ?_
  have hs : Real.sqrt ((1 : ℝ) / 3 * (1 - 1 / 3)) ≤ 17 / 36 := by
    calc
      _ ≤ Real.sqrt ((17 / 36 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by norm_num)
  have hb := advPMOn_le_of_computes_bool (by norm_num) (by norm_num) (by linarith [hs]) hA
  have ha : 0 ≤ promisedAdv G :=
    advPMOn_nonneg (fun _ _ he => congrArg (graphCollision G) he)
  change (1 - 2 * _) * promisedAdv G ≤ 2 * (q : ℝ) at hb
  unfold score
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) ha]

/-- Pull back a dual solution to any indexing of the promised strings.
In particular the map from the raw assignments need not be injective. -/
private theorem reindex_adv {Z : Type} [Fintype Z] [DecidableEq Z]
    {R : I → V → Bool} {f : I → Bool} {S : Z → V → Bool} {g : Z → Bool}
    (hd : ∀ x y, S x = S y → g x = g y)
    (e : I → Z) (he : ∀ i, S (e i) = R i) (hg : ∀ i, g (e i) = f i) :
    advPMOn R f ≤ advPMOn S g := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨m,P,hP⟩ := exists_dualPairOn_of_advPMOn_lt hd hc
  let Q : DualPairOn R (Fin m) f :=
    { u := fun i => P.u (e i)
      v := fun i => P.v (e i)
      constraint := fun i j => by simpa only [he,hg] using P.constraint (e i) (e j) }
  exact advPMOn_le_of_dualPairOn Q ((advPMOn_nonneg hd).trans hc.le)
    ⟨fun i => hP.1 (e i),fun i => hP.2 (e i)⟩

/-- Rectangular lower bound when correctness is required only on the promise. -/
theorem promise_rect (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : I → V → Bool) (r : J → V → Bool)
    (hl : ∀ i, graphCollision G (l i) = true ∧ AtMostOne G (l i))
    (hr : ∀ j, graphCollision G (r j) = false ∧ AtMostOne G (r j))
    (B : Matrix I J ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, ‖B ⊙ rectDOn l r v‖ ≤ c) :
    (1 / 36 : ℝ) * (‖B‖ / c) ≤ score G := by
  classical
  have hne (i : I) (j : J) : l i ≠ r j := by
    intro hij
    have hi := (hl i).1
    rw [hij, (hr j).1] at hi
    exact Bool.false_ne_true hi
  have hadv := norm_div_le_advPMOn_rect l r hne B hc h
  let e : I ⊕ J → {x : V → Bool // AtMostOne G x} :=
    Sum.elim (fun i => ⟨l i,(hl i).2⟩) (fun j => ⟨r j,(hr j).2⟩)
  have hg : ‖B‖ / c ≤ promisedAdv G := by
    refine hadv.trans (reindex_adv (fun _ _ he => congrArg (graphCollision G) he) e ?_ ?_)
    · rintro (i | j) <;> rfl
    · rintro (i | j)
      · exact (hl i).1
      · exact (hr j).1
  unfold score
  linarith

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

theorem pos_promise (e : D.edges) (b : Raw A X Y) : AtMostOne D.graph (D.posRead e b) := by
  right
  refine ⟨.inl e.1.1, .inr e.1.2, ?_⟩
  rintro (a | y) (u | w) h hx hy
  · exact False.elim h
  · obtain ⟨ha, hw⟩ := D.unique_collision e b a w h hx hy
    exact Or.inl ⟨congrArg _ ha, congrArg _ hw⟩
  · obtain ⟨hu, hy'⟩ := D.unique_collision e b u y h hy hx
    exact Or.inr ⟨congrArg _ hy', congrArg _ hu⟩
  · exact False.elim h

theorem bipartite (e : A ⊕ (Path X × Y) ↪ W) :
    ∃ f : W → Bool, ∀ u v, (D.graph.map e).Adj u v → f u ≠ f v := by
  refine ⟨padInput e (Sum.elim (fun _ => false) (fun _ => true)), ?_⟩
  intro u' v' he
  rw [SimpleGraph.map_adj] at he
  obtain ⟨a, b, hab, rfl, rfl⟩ := he
  rw [padInput_apply, padInput_apply]
  cases a <;> cases b <;> first | exact False.elim hab | simp

theorem promise_bound (e : A ⊕ (Path X × Y) ↪ W) {p r s : ℝ} {w : D.Weight}
    (h : D.Denominator p r s w) :
    (1 / 36 : ℝ) * (‖D.gamma p r s w‖ / 16) ≤ score (D.graph.map e) := by
  let l := fun i : D.edges × StringIdx A X Y => D.posRead i.1 (raw i.2)
  let n := fun j : StringIdx A X Y => D.negRead (raw j)
  refine promise_rect _ (fun i => padInput e (l i)) (fun j => padInput e (n j))
    ?_ ?_ _ (by norm_num) (fun v => physical_mask l n _ e v (by norm_num) h)
  · intro i
    rw [graphCollision_map_padInput]
    exact ⟨D.pos_graph i.1 _, (D.pos_promise i.1 _).map e⟩
  · intro j
    rw [graphCollision_map_padInput]
    exact ⟨D.neg_graph _, AtMostOne.map (.inl (D.no_collision _)) e⟩

theorem promise_gain (e : A ⊕ (Path X × Y) ↪ W) (reg : D.Regular z d)
    {p r s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hd : 1 ≤ d)
    (hzr : z * r = Real.log z / 10) (hds : d * s = Real.log z / 10)
    (hbal : p * (1 - r) ^ (k * (z - 1)) * (1 - s) ^ (d - 1) = s)
    {w : D.Weight} (hw : ∀ e, w e (D.emptyPos e) = 1) (hb : D.Denominator p r s w) :
    √((Fintype.card A : ℝ) * (Real.log z / 10) ^ (k + 1)) / 1000 ≤
      score (D.graph.map e) := by
  obtain ⟨B, R, hB, hR, hv⟩ := D.gamma_witness reg hp hp' hr hr' hs (by linarith) w hw
  have hc := numerator (N := Fintype.card A) (B * D.gamma p r s w * R)
    (Function.Embedding.refl D.edges) () (by rw [Fintype.card_coe, reg.card_edges])
    hp hr hr' hs hs' hd hzr hds hbal hv
  refine hc.trans (le_trans ?_ (D.promise_bound e hb))
  gcongr
  exact norm_mul_mul_le hB hR

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
