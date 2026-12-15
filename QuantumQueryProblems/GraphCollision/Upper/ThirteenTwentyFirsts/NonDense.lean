import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Peel

set_option linter.style.header false

/-!
# Completing both non-dense branches

The fit after two rounds of pruning is run under a guard. When a positive
input loses all collisions, a detected collision or an exceptional endpoint
already suffices, independently of the subsequent estimates.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} [DecidableRel G.Adj]
variable {A B X Y : Finset V} {x : V → Bool}
variable {m s q t P ε e : ℝ} {k L l : ℕ}

theorem Removal.correct (r : Removal G H K A B X Y k P m s q t ε) (hp : 128 ≤ P)
    (a : rectanglePost G H X x false) (b : rectanglePost H K Y x false)
    {out : SplitOutput V} (ok : ¬HasCollision G x ∨ HasCollision K x →
      Narrow K A B P (s ^ 2 * m) (q * m) x out) :
    SplitGood G A B P (s ^ 2 * m) (q * m) x (includeExceptions K A B X Y P out) := by
  classical
  have sub := r.sub'.trans r.sub
  rcases out with _ | ⟨S,T,F,J⟩
  · change HasCollision G x
    by_contra hn
    exact hn (HasCollision.mono sub (ok (.inl hn)))
  rw [includeExceptions]
  split
  next good =>
    obtain ⟨hs,ht,hf,hj⟩ := good
    refine ⟨hs,ht,hf.trans sub,hj.trans sub,?_,?_⟩
    · intro hn
      exact (ok (.inl hn)).2.2.2.2.2.2.1 (noCollision_mono sub hn)
    · intro hc
      rcases r.survives a b hc with hi | hi | hk
      · exact .inl (hi.mono le_rfl subset_union_left)
      · exact .inr (.inl (hi.mono le_rfl subset_union_left))
      rcases (ok (.inr hk)).2.2.2.2.2.2.2 hk with hi | hi | h
      · exact .inl (hi.mono sub subset_union_right)
      · exact .inr (.inl (hi.mono sub subset_union_right))
      · exact .inr (.inr h)
  next bad =>
    change HasCollision G x
    by_contra hn
    obtain ⟨hs,hS,ht,hT,hf,hj,_⟩ := ok (.inl hn)
    exact bad ⟨small_merge hp r.rows hs r.row_size hS,
      small_merge hp r.cols ht r.col_size hT,hf,hj⟩

open Classical in
theorem Removal.combine [DecidableRel K.Adj]
    (r : Removal G H K A B X Y k P m s q t ε)
    (o : Overhead (Fintype.card V) P ε 400 L l) (ht : 1 ≤ t) (hk : 4100 ≤ k)
    (run : Procedure (interiorQuota P t) (5 * ε) (LocalInput K A B k P m s q t)
      (Narrow K A B P (s ^ 2 * m) (q * m))) :
    LocalGoal G A B k P m s q t ε := by
  have he := o.error
  refine Procedure.weaken ?_ (fun _ => id) (fun _ _ _ => id)
    (combined_budget o.large ht hk) (combined_error o.large he)
  refine r.row_test.bind (by positivity) ?_
  rintro (_ | _)
  swap
  · exact Procedure.ret none (fun _ hx => hx.2) (by positivity)
  refine (r.col_test.weaken (fun _ hx => hx.1) (fun _ _ _ => id) le_rfl le_rfl).bind
    (by positivity) ?_
  rintro (_ | _)
  · have sub := r.sub'.trans r.sub
    let pre := fun x => (LocalInput G A B k P m s q t x ∧ rectanglePost G H X x false) ∧
      rectanglePost H K Y x false
    have p := run.guard (by positivity) pre (fun x => ¬ HasCollision G x ∨ HasCollision K x)
      (fun _ hx h => hx.1.1.guarded sub h)
    exact p.map (includeExceptions K A B X Y P)
      (fun _ hx _ h => r.correct o.large hx.1.2 hx.2 h)
  · exact Procedure.ret none (fun _ hx => HasCollision.mono r.sub hx.2) (by positivity)

theorem Context.non_dense (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (pre : Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e)
    (choice : e ≤ tolerance A.card B.card m s q t ∨
      Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
        (cubicTolerance A.card B.card m s t)) :
    LocalGoal G A B k P m s q t ε := by
  classical
  rcases le_total (reducedScale P (m / t ^ 2)) 1 with hc | hc
  · exact c.cover_small o hk hc
  obtain ⟨H,K,X,Y,r⟩ := c.peel o hc
  have ctx := c.mono (r.sub'.trans r.sub)
  have ha := c.scale.ha
  have hm := c.scale.hm
  have hs := c.scale.hs
  have ht := c.scale.ht
  have hθ : 0 < A.card * s / t := by positivity
  have cap : Peeled K A (m / A.card) (m / B.card) (m / t ^ 2) s P := r.row_cap
  have pr := cap.pruned pre o.large (by positivity) (by positivity) (by positivity) hs hθ
  refine r.combine o c.one hk ?_
  rcases choice with h | h
  · exact ctx.pruned_quadratic o hk pre h pr
  · have col : Peeled K B (m / B.card) (m / A.card) (m / t ^ 2) s P := r.col_cap
    exact ctx.pruned_cubic o hk pre h pr (col.column_bound h o.large ht hm pre.pos hθ)

theorem Context.of_comparison (c : Context G A B k P m s q t)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hk : 4100 ≤ k)
    (cmp : A.card * (B.card : ℝ) ^ 2 ≤ s * t ^ 5) :
    LocalGoal G A B k P m s q t ε := by
  obtain ⟨e,pre,choice⟩ := c.scale.parameters cmp
  exact c.non_dense o hk pre choice

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
