import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesBudget

/-!
# A step of overlapping rectangle deletion

A plan records all families against the original graph. This permits
testing the lists separately, even if the same edge occurs many times.
The additional edge set consists solely of edges at exceptional rows.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B : Finset V} {d d' P C q c r p T E E' : ℝ} {J L k k' : ℕ}

/-- A deterministic deletion plan. Each removed edge has an exceptional
endpoint or is tested in a family of rectangles. -/
structure RectanglePlan (G H : SimpleGraph V) (A B : Finset V)
    (P q T E : ℝ) (k : ℕ) : Prop where
  sub : H ≤ G
  trace : ∃ (X : Finset V) (tests : List (RectangleFamily V)),
    X ⊆ A ∧ (X.card : ℝ) ≤ E ∧ tests.length ≤ k ∧
    (∀ F ∈ tests, F.Fits A B P q T) ∧
    ∀ v w, G.Adj v w → H.Adj v w ∨ v ∈ X ∨ w ∈ X ∨
      ∃ F ∈ tests, F.Hits v w ∨ F.Hits w v

theorem RectanglePlan.skip (hE : 0 ≤ E) : RectanglePlan G G A B P q T E k := by
  refine ⟨le_rfl, ∅, [], empty_subset _, by simpa, by simp, by simp, ?_⟩
  exact fun _ _ h => Or.inl h

theorem RectanglePlan.weaken (h : RectanglePlan G H A B P q T E k)
    (he : E ≤ E') (hk : k ≤ k') : RectanglePlan G H A B P q T E' k' := by
  obtain ⟨X, fs, hx, hX, hlen, hfs, hcov⟩ := h.trace
  exact ⟨h.sub, X, fs, hx, hX.trans he, hlen.trans hk, hfs, hcov⟩

theorem RectanglePlan.trans (f : RectanglePlan G H A B P q T E k)
    (g : RectanglePlan H K A B P q T E' k') :
    RectanglePlan G K A B P q T (E + E') (k + k') := by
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

theorem RectanglePlan.single (G : SimpleGraph V) (F : RectangleFamily V) (X : Finset V)
    (hF : F.Fits A B P q T) (hX : X ⊆ A) (he : (X.card : ℝ) ≤ E) :
    RectanglePlan G (removeExceptional (removeRectangles G F) X) A B P q T E 1 := by
  refine ⟨(removeExceptional_le _ _).trans (removeRectangles_le _ _), X, [F],
    hX, he, by simp, by simpa, ?_⟩
  intro v w hvw
  by_cases hv : v ∈ X
  · exact Or.inr (Or.inl hv)
  by_cases hw : w ∈ X
  · exact Or.inr (Or.inr (Or.inl hw))
  by_cases hh : F.Hits v w ∨ F.Hits w v
  · exact Or.inr (Or.inr (Or.inr ⟨F, by simp, hh⟩))
  exact Or.inl ⟨⟨hvw, fun h => hh (.inl h), fun h => hh (.inr h)⟩, hv, hw⟩

/-- A collision of the original graph must occur in one of the three kinds
of graphs that a plan retains. -/
theorem RectanglePlan.collision_cover (h : RectanglePlan G H A B P q T E k) :
    ∃ (X : Finset V) (tests : List (RectangleFamily V)),
      X ⊆ A ∧ (X.card : ℝ) ≤ E ∧ tests.length ≤ k ∧
      (∀ F ∈ tests, F.Fits A B P q T) ∧
      ∀ x, HasCollision G x → HasCollision H x ∨
        (∃ v ∈ X, ∃ w, G.Adj v w ∧ x v = true ∧ x w = true) ∨
        (∃ F ∈ tests, ∃ i ∈ F.centers, ∃ v ∈ F.rows i, ∃ w ∈ F.cols i,
          G.Adj v w ∧ x v = true ∧ x w = true) := by
  obtain ⟨X, fs, hx, hX, hlen, hfs, hcov⟩ := h.trace
  refine ⟨X, fs, hx, hX, hlen, hfs, ?_⟩
  rintro x ⟨v, w, hvw, hv, hw⟩
  rcases hcov v w hvw with ha | hvX | hwX | ⟨F, hF, hh⟩
  · exact Or.inl ⟨v, w, ha, hv, hw⟩
  · exact Or.inr (Or.inl ⟨v, hvX, w, hvw, hv, hw⟩)
  · exact Or.inr (Or.inl ⟨w, hwX, v, hvw.symm, hw, hv⟩)
  · refine Or.inr (Or.inr ⟨F, hF, ?_⟩)
    rcases hh with ⟨i, hi, hvi, hwi⟩ | ⟨i, hi, hwi, hvi⟩
    · exact ⟨i, hi, v, hvi, w, hwi, hvw, hv, hw⟩
    · exact ⟨i, hi, w, hwi, v, hvi, hvw.symm, hw, hv⟩

private theorem exc_budget (a : ℝ) (ha : 0 ≤ a) (hP : 8 ≤ P)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hc : 0 < c) :
    a * (P * d) * (2 * P / rectangleRate P d J r c) ≤ a / P ^ (J + 2) * (r * c) := by
  have hP0 : 0 < P := by linarith
  unfold rectangleRate
  calc
    _ = (a / P ^ (J + 2) * (r * c)) * (2 / P) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one hP0).mpr (by linarith))

/-- Reduce the number of eligible rows from fewer than 2r to fewer than r.
The exceptional allowance applies even when r or c is non-integral. -/
theorem RectangleParams.step (param : RectangleParams A B P d d' C q J L)
    (fr : RectangleFrame G A B P d d') (hr : 1 ≤ r) (hc : C ≤ c)
    (cut : rectangleCut d C q c ≤ r)
    (old : ∀ u ∈ A, ((rectangleRows G A u c).card : ℝ) < 2 * r)
    (nonempty : ∃ u ∈ A, r ≤ ((rectangleRows G A u c).card : ℝ)) :
    ∃ H : SimpleGraph V,
      RectanglePlan G H A B P q (rectangleBudget A P d C J) (A.card / P ^ (J + 2)) 1 ∧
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
  obtain ⟨hpA, hpD⟩ := param.rate_large fr hr0 hc0 hu hur
  obtain ⟨S, hs, hm, hh⟩ := exists_rectangle_sample fr c r hp hP hpA hpD param.events
  let F := rectangleFamily G A S c r
  have hF : F.Fits A B P q (rectangleBudget A P d C J) :=
    param.family_fits fr hr hc cut old rfl hs hm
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
    RectanglePlan.single G F X hF (filter_subset _ _) hX, ?_⟩
  intro inst v hv
  exact exceptional_step_bound hc0 hr0 le_rfl v hv

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
