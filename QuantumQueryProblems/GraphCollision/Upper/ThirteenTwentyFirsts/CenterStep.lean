import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CenterCost

set_option linter.style.header false

/-!
# One peeling step with a row density bound

A plan keeps its exceptional vertices on the original side and orients all
quantum tests with that side as the marked columns. Composition preserves
both guarantees under edge deletion.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset

namespace Transpose

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} {A B : Finset V}
variable {P d d' c r q C T E E' : ℝ} {J L k k' : ℕ}

/-- A deterministic deletion plan. Each removed edge has an exceptional
endpoint or is tested in a family of rectangles. -/
structure Plan (G H : SimpleGraph V) (A B : Finset V)
    (P q T E : ℝ) (k : ℕ) : Prop where
  sub : H ≤ G
  trace : ∃ (X : Finset V) (tests : List (RectangleFamily V)),
    X ⊆ A ∧ (X.card : ℝ) ≤ E ∧ tests.length ≤ k ∧
    (∀ F ∈ tests, F.Fits B A P q T) ∧
    ∀ v w, G.Adj v w → H.Adj v w ∨ v ∈ X ∨ w ∈ X ∨
      ∃ F ∈ tests, F.Hits v w ∨ F.Hits w v

theorem Plan.skip (hE : 0 ≤ E) : Plan G G A B P q T E k := by
  refine ⟨le_rfl, ∅, [], empty_subset _, by simpa, by simp, by simp, ?_⟩
  exact fun _ _ h => Or.inl h

theorem Plan.weaken (h : Plan G H A B P q T E k)
    (he : E ≤ E') (hk : k ≤ k') : Plan G H A B P q T E' k' := by
  obtain ⟨X, fs, hx, hX, hlen, hfs, hcov⟩ := h.trace
  exact ⟨h.sub, X, fs, hx, hX.trans he, hlen.trans hk, hfs, hcov⟩

theorem Plan.trans (f : Plan G H A B P q T E k)
    (g : Plan H K A B P q T E' k') :
    Plan G K A B P q T (E + E') (k + k') := by
  obtain ⟨X, fs, hx, hX, hlen, hfs, hcov⟩ := f.trace
  obtain ⟨Y, gs, hy, hY, hlen', hgs, hcov'⟩ := g.trace
  refine ⟨g.sub.trans f.sub, X ∪ Y, fs ++ gs, union_subset hx hy, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast card_union_le X Y) (add_le_add hX hY)
  · rw [List.length_append]; exact Nat.add_le_add hlen hlen'
  · intro F hF
    exact (List.mem_append.mp hF).elim (hfs F) (hgs F)
  · intro v w hvw
    rcases hcov v w hvw with hs | hv | hw | ⟨F, hF, h⟩
    · rcases hcov' v w hs with hn | hv | hw | ⟨F, hF, h⟩
      · exact Or.inl hn
      · exact Or.inr (Or.inl (mem_union_right _ hv))
      · exact Or.inr (Or.inr (Or.inl (mem_union_right _ hw)))
      · exact Or.inr (Or.inr (Or.inr ⟨F, List.mem_append_right _ hF, h⟩))
    · exact Or.inr (Or.inl (mem_union_left _ hv))
    · exact Or.inr (Or.inr (Or.inl (mem_union_left _ hw)))
    · exact Or.inr (Or.inr (Or.inr ⟨F, List.mem_append_left _ hF, h⟩))

theorem Plan.single (G : SimpleGraph V) (F : RectangleFamily V) (X : Finset V)
    (hF : (flip F).Fits B A P q T) (hX : X ⊆ A) (he : (X.card : ℝ) ≤ E) :
    Plan G (removeExceptional (removeRectangles G F) X) A B P q T E 1 := by
  refine ⟨(removeExceptional_le _ _).trans (removeRectangles_le _ _), X, [flip F],
    hX, he, by simp, by simpa, ?_⟩
  intro v w hvw
  by_cases hv : v ∈ X
  · exact Or.inr (Or.inl hv)
  by_cases hw : w ∈ X
  · exact Or.inr (Or.inr (Or.inl hw))
  by_cases hh : F.Hits v w ∨ F.Hits w v
  · refine Or.inr (Or.inr (Or.inr ⟨flip F, by simp, ?_⟩))
    rcases hh with ⟨u,hu,hv',hw'⟩ | ⟨u,hu,hw',hv'⟩
    · exact .inr ⟨u,hu,hw',hv'⟩
    · exact .inl ⟨u,hu,hv',hw'⟩
  exact Or.inl ⟨⟨hvw, fun h => hh (.inl h), fun h => hh (.inr h)⟩, hv, hw⟩

private theorem exc_budget (a : ℝ) (ha : 0 ≤ a) (hP : 8 ≤ P)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : 0 < c) :
    a * (P * d) * (2 * P / rectangleRate P d J r c) ≤ a / P ^ (J + 2) * (r * c) := by
  have hP0 : 0 < P := by linarith
  unfold rectangleRate
  calc
    _ = (a / P ^ (J + 2) * (r * c)) * (2 / P) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one hP0).mpr (by linarith))

variable [DecidableRel G.Adj]

/-- Reduce the number of eligible rows from fewer than 2r to fewer than r.
The exceptional allowance applies even when r or c is non-integral. -/
theorem step (param : RowParams (Fintype.card V) P d C q J L)
    (events : (A.card : ℝ) + 1 + A.card * B.card < Real.exp P)
    (fr : RectangleFrame G A B P d d') (hr : 1 ≤ r) (hc : C ≤ c)
    (cut : rectangleCut d C q c ≤ r)
    (old : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 * r)
    (nonempty : ∃ u ∈ A, r ≤ ((rectangleRows G A u c).card : ℝ)) :
    ∃ H : SimpleGraph V,
      Plan G H A B P q (rectangleBudget A P d C J) (A.card / P ^ (J + 2)) 1 ∧
      ∀ [DecidableRel H.Adj], ∀ u ∈ A, ((rectangleRows H A u c).card : ℝ) < r := by
  classical
  obtain ⟨u, hu, hur⟩ := nonempty
  have hd := param.row_degree
  have hP := param.large
  have hP0 : 0 < P := by linarith
  have hr0 : 0 < r := by linarith
  have hc0 : 0 < c := by linarith [param.scale]
  let p := rectangleRate P d J r c
  have hp : 0 < p := by unfold p rectangleRate; positivity
  have hpR := rate_large param fr hr0 hc0 hu hur
  have hpA : 1 ≤ p * A.card := hpR.trans (mul_le_mul_of_nonneg_left
    (hur.trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))) hp.le)
  obtain ⟨S, hs, hm, hh⟩ := sample G old hr0 hp hP hpA hpR events
  let F := rectangleFamily G A S c r
  have hF : (flip F).Fits B A P q (rectangleBudget A P d C J) :=
    family_fits param fr hr hc cut old rfl hs hm
  let H := removeRectangles G F
  have sub : H ≤ G := removeRectangles_le _ _
  have small := surviving_centers_le (H := H) hh le_rfl
  have h1 := exceptional_card_mul_le fr sub hc0.le
    (by positivity : 0 ≤ 2 * P / p) small
  let X := A.filter fun u => r ≤ ((rectangleRows H A u c).card : ℝ)
  have hX : (X.card : ℝ) ≤ A.card / P ^ (J + 2) :=
    le_of_mul_le_mul_right (h1.trans (exc_budget _ (Nat.cast_nonneg _) hP hd hr hc0))
      (by positivity : 0 < r * c)
  refine ⟨removeExceptional H X,
    Plan.single G F X hF (filter_subset _ _) hX, ?_⟩
  intro inst v hv
  exact exceptional_step_bound hc0 hr0 le_rfl v hv

end Transpose

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
