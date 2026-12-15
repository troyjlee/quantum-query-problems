import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.QuadraticEstimate

set_option linter.style.header false

/-!
# Two estimates and the exceptional rows

The first estimate identifies rows with large preliminary residuals.
With these rows isolated, the second estimate gives the cubic gradient
on every feasible support simultaneously.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance.Model

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {P E ε : ℝ} {L l : ℕ} {D : Model V}

def U (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V → Bool)
    (i : V) := ∑ u ∈ G.neighborFinset i, D.residual G A x u ^ 2

def W (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V → Bool)
    (i : V) :=
  globalPart (G.neighborFinset i) (rowCodegree G) D.θ D.A₀ D.B₀
    (split D.θ D.M D.h) (D.residual G A x)

def Accuracy (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (E : ℝ) (x : V → Bool) :=
  D.Frozen G A x ∧ Control A (D.U G A x) (D.W G A x) D.a D.r D.h E

def GradOutput (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (E : ℝ) {j : ℕ} (x : V → Bool) (o : Finset V × Samples V j) :=
  o.1 ⊆ A ∧ (o.1.card : ℝ) ≤ D.a / E ∧
  GradientGood (isolate G o.1) (A \ o.1) B D.r (7 * (D.r * D.h) / D.F)
    (D.read (isolate G o.1) (fun _ => 0) o.2) x

omit [Fintype V] [DecidableRel G.Adj] in
theorem removed_sides (h : Sides G A B) (S : Finset V) : Sides (isolate G S) (A \ S) B := by
  refine ⟨h.disj.mono_left sdiff_subset,fun u v e => ?_⟩
  rcases h.bip u v e.1 with k | k
  · exact .inl ⟨mem_sdiff.mpr ⟨k.1,e.2.1⟩,k.2⟩
  · exact .inr ⟨k.1,mem_sdiff.mpr ⟨k.2,e.2.2⟩⟩

theorem squareTarget_center (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : V → Bool) (i : V) :
    squareTarget G A D.center x i = D.U G A x i := by
  simp only [squareTarget,U,residual,sq_abs]

open Classical in
theorem Valid.gradient (d : D.Valid G A B)
    (o : Overhead (Fintype.card V) P ε 400 L l) (hF : 4 * E ≤ D.F) :
    Procedure (D.cost (repeats L l) + D.cost (repeats L l)) (ε + ε)
      (D.Accuracy G A E) (D.GradOutput G A B E (j := repeats L l)) := by
  have first := d.simultaneous o le_rfl (Subset.refl _) D.center d.center
  refine Procedure.bind (first.weaken (fun _ hx => hx.1) (fun _ _ _ => id) le_rfl le_rfl)
    o.error.le fun y => ?_
  let S := badRows A D.h (D.read G D.center y)
  have sub : isolate G S ≤ G := fun _ _ e => e.1
  have hs : S ⊆ A := filter_subset _ _
  have second := d.simultaneous o sub (sdiff_subset (t := S)) (fun _ => 0)
    (fun _ _ => ⟨le_rfl,d.z,d.scales.θ_pos.le⟩)
  refine Procedure.map (second.weaken (fun _ hx => hx.1.1) (fun _ _ _ => id) le_rfl le_rfl)
    (fun y' => (S,y')) ?_
  intro x hx y' hy'
  have herr := hx.2
  simp only [squareTarget_center] at herr
  have ctl := hx.1.2
  refine ⟨hs,ctl.count_bad hF herr,gradient_good ctl hF herr sdiff_subset ?_ ?_⟩
  · intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  · intro i hi
    rw [quadraticGradient_eq (removed_sides d.bip S) _ hi]
    exact hy' i hi

end Variance.Model

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
