import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Interior

set_option linter.style.header false

/-!
# Operational cubic branch after rectangle pruning

Only graph-only energy and tail promises are assumed. All data-dependent
cuts, both estimates, the minimization and the signed quantum test are
included in the procedure.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P s m q t e ε : ℝ} {k L l : ℕ}

/-- The column tail is needed at a single threshold. -/
def ColumnBound (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (m s t P e : ℝ) :=
  Tail B (rowCodegree G) (boundary A.card B.card m s t e) (P ^ 810)
    (m / B.card * (m / t ^ 2)) ((m / B.card) ^ 2 * s ^ 2 * (m / t ^ 2) ^ 3)

open Classical in
theorem Context.pruned_cubic (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (pre : Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e)
    (hc : Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
      (cubicTolerance A.card B.card m s t))
    (pr : Pruned G A P (m / A.card) (m / t ^ 2) s (A.card * s / t) e)
    (col : ColumnBound G A B m s t P e) :
    Procedure (interiorQuota P t) (5 * ε) (LocalInput G A B k P m s q t)
      (Narrow G A B P (s ^ 2 * m) (q * m)) := by
  have he := o.error
  have hp := o.pos
  have hP := o.large
  have hm := c.scale.hm
  have hs := c.scale.hs
  have ht := c.scale.ht
  have ha := c.scale.ha
  have hb := c.scale.hb
  have hθ : 0 < A.card * s / t := by positivity
  let Z := P ^ 405 * (s ^ 2 * (m / B.card))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have first := c.first o hk pre pr
  rw [interiorQuota,show 5 * ε = ε + ε + (ε + ε + ε) by ring]
  refine first.bind (by positivity) ?_
  rintro ⟨Y,S⟩
  let K := isolate G Y
  let T := deferred K B S Z
  let H := isolate K T
  have sub : K ≤ G := fun _ _ h => h.1
  have sub' : H ≤ K := fun _ _ h => h.1
  have le : H ≤ G := sub'.trans sub
  have kt := c.mono sub
  by_cases good : Y ⊆ A ∧ (Y.card : ℝ) ≤ A.card / P ^ 500 ∧ (T.card : ℝ) ≤ B.card / P ^ 403
  swap
  · refine Procedure.ret none ?_ (by positivity)
    intro x hx
    change HasCollision G x
    by_contra hn
    have hy := hx.2 hn
    exact good ⟨hy.1,hy.2.1,kt.count_deferred hP hy.2.2.2.1⟩
  let z := centerAt K S T (A.card * s / t)
  let J := frozenSet G A m t s e
  have hz := fun u (hu : u ∈ B) => centerAt_bound K B S hZ hθ.le hu
  have tail := Variance.Tail.restrict_graph le col
  have run := (c.mono le).cubic_estimator o (by omega) hc pre.pos hz tail J
  let pre' := fun x => LocalInput G A B k P m s q t x ∧
    (¬HasCollision G x → PreviewGood G A B m s t P e x (Y, S))
  have guarded := run.guard (by positivity) pre' (fun x => ¬HasCollision G x ∨ HasCollision H x)
    (by
      intro x hx guard
      refine ⟨hx.1.1.1.mono le (Subset.refl _) (Subset.refl _),?_,fun hn => ?_⟩
      · exact hx.1.2.1.trans_eq (by unfold rowCap; ring)
      have hn' := guard.resolve_right hn
      have hy := hx.2 hn'
      refine ⟨c.frozen o pre hc pr hx.1 hn' hy sub' z,?_⟩
      exact (center_error kt.sides (show T ⊆ B from filter_subset _ _)
        (c.count_cap o.one hx.1 hn' sub) S).trans
          (hy.2.2.2.2.1.trans (preview_error A.card hP pre.pos s)))
  refine guarded.map (joinFinish H A Y T P) ?_
  intro x hx y hy
  exact join_correct hP hm c.scale.hq good.1 good.2.1 (filter_subset _ _) good.2.2
    (fun hn => (hx.1.1.2 hn).2.2.2) hy

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
