import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.AverageBudget
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A query algorithm for a family of overlapping rectangles

Each center specifies a bipartite graph between its rows and columns. On
a negative input only the **sum** of the column mark counts must be small.
The proof uses the ordinary bipartite test at dyadic count promises. The
negative witness selects one promise per list and pays a sum of squares.
The positive witness selects one colliding list and all its count promises.

The proof allows overlap, and uses no guarantees on a list outside its own
promise. In particular it applies directly to `exists_bipartiteTest`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Average

private def graph (G : SimpleGraph V) (U W : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ U ∧ v ∈ W ∨ u ∈ W ∧ v ∈ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
    (fun a => Or.inr a.symm) (fun a => Or.inl a.symm)⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private instance (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    DecidableRel (graph G U W).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (u ∈ U ∧ v ∈ W ∨ u ∈ W ∧ v ∈ U)))

private def pick (W : Finset V) (x : V → Bool) : Fin (levels (Fintype.card V)) :=
  ⟨Nat.clog 2 ((W ∩ marked x).card + 1),
    Nat.lt_succ_of_le (Nat.clog_mono_right 2 (Nat.add_le_add_right (card_le_univ _) _))⟩

private def negSet (F : RectangleFamily V) (x : V → Bool) :
    Finset (V × Fin (levels (Fintype.card V))) :=
  F.centers.image fun i => (i, pick (F.cols i) x)

private def posSet (i : V) : Finset (V × Fin (levels (Fintype.card V))) :=
  univ.image fun j => (i, j)

private lemma inter_eq (F : RectangleFamily V) (x : V → Bool) {i : V} (hi : i ∈ F.centers) :
    (negSet F x ∩ posSet i).card = 1 := by
  have ht : negSet F x ∩ posSet i = {(i, pick (F.cols i) x)} := by
    ext ⟨v, j⟩
    simp only [negSet, posSet, mem_inter, mem_image, mem_univ, true_and, Prod.mk.injEq,
      mem_singleton]
    constructor
    · rintro ⟨⟨u, _, rfl, rfl⟩, ⟨_, h, _⟩⟩
      subst i
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨_, hi, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  rw [ht, card_singleton]

private noncomputable def testCost (F : RectangleFamily V)
    (w : V × Fin (levels (Fintype.card V))) : ℕ :=
  bipartiteBudget (F.rows w.1).card (F.cols w.1).card (capacity w.2.val) (1 / 3)

variable {F : RectangleFamily V} {A B : Finset V} {P q T : ℝ}

private lemma negCost_le (hF : F.Fits A B P q T) (hT : 0 ≤ T)
    (x : V → Bool) (hx : ((B ∩ marked x).card : ℝ) ≤ P * B.card * q) :
    ∑ w ∈ negSet F x, charge (testCost F w) ^ 2 ≤ negCost (Fintype.card V) T := by
  obtain ⟨R, D, M, h⟩ := hF
  let k (i : V) := capacity (pick (F.cols i) x).val
  have hm : ∑ i ∈ F.centers, (k i : ℝ) ≤ 2 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.marks_sum x hx) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by exact_mod_cast capacity_le ((F.cols i ∩ marked x).card)
  rw [negSet, sum_image (fun _ _ _ _ heq => congrArg Prod.fst heq)]
  rw [sum_subtype (p := fun i => i ∈ F.centers)
    (F := inferInstanceAs (Fintype F.centers)) F.centers (fun _ => Iff.rfl)]
  rw [sum_subtype (p := fun i => i ∈ F.centers)
    (F := inferInstanceAs (Fintype F.centers)) F.centers (fun _ => Iff.rfl)] at hm
  apply totalCharge_le (fun i : F.centers => (F.rows i).card)
    (fun i => (F.cols i).card) (fun i => k i)
    (fun _ => card_le_univ _) (fun _ => card_le_univ _) h.one_le_rows h.one_le_cols hT
    (fun i => h.rows_card i i.2) (fun i => h.cols_card i i.2) _ _ _ hm
  · simpa only [Fintype.card_coe] using h.rows_cost
  · simpa only [Fintype.card_coe] using h.cols_cost
  · simpa only [Fintype.card_coe] using h.mixed_cost

/-- The occurrence of an actual marked edge in at least one rectangle. -/
def Pos (G : SimpleGraph V) (F : RectangleFamily V) (x : V → Bool) : Prop :=
  ∃ i ∈ F.centers, ∃ u ∈ F.rows i, ∃ v ∈ F.cols i, G.Adj u v ∧ x u = true ∧ x v = true

/-- The negative promise justified by the volume bound on the column side. -/
def Neg (G : SimpleGraph V) (B : Finset V) (P q : ℝ) (x : V → Bool) : Prop :=
  ¬ HasCollision G x ∧ ((B ∩ marked x).card : ℝ) ≤ P * B.card * q

theorem averageFactor (hF : F.Fits A B P q T) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : 0 ≤ T) :
    Signed.Factor (fun x : {x // Neg G B P q x} => x.1)
      (fun y : {y // Pos G F y} => y.1) (fun _ _ => 1)
      (Real.sqrt (negCost (Fintype.card V) T * levels (Fintype.card V))) := by
  classical
  let H (i : V) := graph G (F.rows i) (F.cols i)
  have tests (w : V × Fin (levels (Fintype.card V))) :
      ∃ Q : (V → Bool) → Bool → ℝ,
        Realizes (id : (V → Bool) → V → Bool) (testCost F w) Q ∧
        IsPromiseLaw Q (HasCollision (H w.1))
          (fun x => ¬ HasCollision (H w.1) x ∧
            (F.cols w.1 ∩ marked x).card ≤ capacity w.2.val) (1 / 3) :=
    exists_bipartiteTest (H w.1) (F.rows w.1) (F.cols w.1)
      (fun _ _ h => h.2) (capacity w.2.val) (by norm_num)
  choose Q hQ hgood using tests
  let witness (y : {y // Pos G F y}) := y.2.choose
  have hw (y : {y // Pos G F y}) : witness y ∈ F.centers ∧ HasCollision (H (witness y)) y.1 := by
    obtain ⟨hi, u, hu, v, hv, hadj, hyu, hyv⟩ := y.2.choose_spec
    exact ⟨hi, u, v, ⟨hadj, Or.inl ⟨hu, hv⟩⟩, hyu, hyv⟩
  refine selectedTests (fun x : {x // Neg G B P q x} => x.1)
    (fun y : {y // Pos G F y} => y.1) (fun x => negSet F x.1) (fun y => posSet (witness y))
    (testCost F) Q hQ ?_ ?_ (fun x y => inter_eq F x.1 (hw y).1)
    (by unfold negCost; positivity) (by positivity)
    (fun x => negCost_le hF hT x.1 x.2.2) ?_
  · intro x w hw'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw'
    refine (hgood (i, pick (F.cols i) x.1)).2 x.1
      ⟨?_, le_capacity ((F.cols i ∩ marked x.1).card)⟩
    rintro ⟨u, v, hu, xu, xv⟩
    exact x.2.1 ⟨u, v, hu.1, xu, xv⟩
  · intro y w hw'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw'
    exact (hgood (witness y, j)).1 y.1 (hw y).2
  · intro y
    rw [posSet, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      card_univ, Fintype.card_fin]

end Average

variable {F : RectangleFamily V} {A B : Finset V} {P q T : ℝ}

/-- Operational OR of a family of overlapping rectangles using its average mark budget. -/
theorem RectangleFamily.Fits.exists_averageTest (hF : F.Fits A B P q T)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : 0 ≤ T) :
    ∃ Q : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (averageTestBudget (Fintype.card V) T) Q ∧
      IsPromiseLaw Q (fun x => ∃ i ∈ F.centers, ∃ u ∈ F.rows i, ∃ v ∈ F.cols i,
        G.Adj u v ∧ x u = true ∧ x v = true)
        (fun x => ¬ HasCollision G x ∧ ((B ∩ marked x).card : ℝ) ≤ P * B.card * q)
        (1 / 16) := by
  classical
  obtain ⟨Q, hQ, hn, hy⟩ := (Average.averageFactor hF G hT).realizes (Real.sqrt_nonneg _)
  exact ⟨Q, hQ, fun y h => hy ⟨y,h⟩, fun x h => hn ⟨x,h⟩⟩

/-- Operational OR with exponentially small error. -/
theorem RectangleFamily.Fits.exists_averageTest_amplified (hF : F.Fits A B P q T)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : 0 ≤ T) {s : ℕ} (hs : 1 ≤ s) :
    ∃ Q : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (4 * s * averageTestBudget (Fintype.card V) T) Q ∧
      IsPromiseLaw Q (fun x => ∃ i ∈ F.centers, ∃ u ∈ F.rows i, ∃ v ∈ F.cols i,
        G.Adj u v ∧ x u = true ∧ x v = true)
        (fun x => ¬ HasCollision G x ∧ ((B ∩ marked x).card : ℝ) ≤ P * B.card * q)
        ((1 / 2) ^ s) := by
  classical
  obtain ⟨Q, hQ, hn, hy⟩ :=
    (Average.averageFactor hF G hT).realizesAmplified (Real.sqrt_nonneg _) hs
  exact ⟨Q, hQ, fun y h => hy ⟨y,h⟩, fun x h => hn ⟨x,h⟩⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
