import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Gradient
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.TwoSide

set_option linter.style.header false

/-!
# Composing the quadratic estimator with the cubic signed test

On a positive input the estimates need not be accurate. If a collision is
lost at row deletion it has an exceptional endpoint. On every other positive
input the signed test is invoked within its positive promise.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths Variance

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {A B S : Finset V} {x : V → Bool}
variable {a b m s q t P E ε u : ℝ} {L l : ℕ}

abbrev FinishOutput (V : Type) := Option (Finset V × SimpleGraph V)

/-- A single low-volume child, with potential exceptions on the row side. -/
def Finish (G : SimpleGraph V) (A : Finset V) (E u : ℝ) (x : V → Bool) :
    FinishOutput V → Prop
  | none => HasCollision G x
  | some (S,F) =>
    S ⊆ A ∧ (S.card : ℝ) ≤ A.card / E ∧ F ≤ G ∧
    (¬HasCollision G x → volume F A x ≤ u) ∧
    (HasCollision G x → Incident G S x ∨ HasCollision F x)

theorem volume_isolated (h : H ≤ isolate G S) (A : Finset V) (x : V → Bool) :
    volume H A x = volume H (A \ S) x := by
  classical
  rw [volume_eq,volume_eq]
  congr 1
  symm
  refine sum_subset (inter_subset_inter sdiff_subset (Subset.refl _)) fun i hi hn => ?_
  have hs : i ∈ S := by
    by_contra h'
    exact hn (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h'⟩,(mem_inter.mp hi).2⟩)
  exact Nat.eq_zero_of_not_pos fun hp =>
    ((h (H.degree_pos_iff_exists_adj i |>.mp hp).choose_spec).2.1 hs)

open Classical in
omit [Fintype V] [DecidableEq V] in
theorem incident_or_survive (S : Finset V) (hc : HasCollision G x) :
    Incident G S x ∨ HasCollision (isolate G S) x := by
  obtain ⟨u,v,e,hu,hv⟩ := hc
  by_cases hm : u ∈ S
  · exact .inl ⟨u,hm,v,e,hu,hv⟩
  by_cases hn : v ∈ S
  · exact .inl ⟨v,hn,u,e.symm,hv,hu⟩
  exact .inr ⟨u,v,⟨e,hm,hn⟩,hu,hv⟩

namespace Variance.Model

variable [DecidableRel G.Adj] {D : Model V}

def Ready (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (E : ℝ) (x : V → Bool) :=
  Thin G A B x ∧ ((A ∩ marked x).card : ℝ) ≤ D.r ∧
    (¬HasCollision G x → D.Accuracy G A E x)

def totalCost (D : Model V) (P t : ℝ) (L l : ℕ) :=
  D.cost (repeats L l) + D.cost (repeats L l) + scaledBudget P t l

open Classical in
theorem Valid.signed (d : D.Valid G A B) (o : Overhead (Fintype.card V) P ε 400 L l)
    (sc : Scale A.card B.card m s q t) (ht : 1 ≤ t) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hθ : 1 ≤ A.card * s / t) (hF : 4 * E ≤ D.F)
    (hf : 7 * P ^ 41 ≤ D.F)
    (ha : D.a = A.card) (hr : D.r = rowCap A.card s P)
    (hh : D.h = cubicTolerance A.card B.card m s t)
    (hdeg : ∀ u ∈ B, (G.degree u : ℝ) ≤ P * (m / B.card)) :
    Procedure (D.totalCost P t L l) (ε + ε + ε) (D.Ready G A B E)
      (Finish G A E (s ^ 2 * m / P ^ 10)) := by
  have he' := o.error
  have h1 := d.gradient o hF
  have h2 := h1.guard (by positivity) (D.Ready G A B E) (fun x => ¬HasCollision G x)
    (fun _ hx => hx.2.2)
  refine h2.bind he'.le fun y => ?_
  let S := y.1
  by_cases size : S ⊆ A ∧ (S.card : ℝ) ≤ A.card / E
  swap
  · refine Procedure.ret none ?_ he'.le
    intro x hx
    change HasCollision G x
    by_contra hn
    exact size ⟨(hx.2 hn).1,by simpa only [ha] using (hx.2 hn).2.1⟩
  let H := isolate G S
  let T := A \ S
  let w := D.read H (fun _ => 0) y.2
  let F := lowChild H T B (rowCap A.card s P) (cutoff B.card m s P) w
  have sub : H ≤ G := fun _ _ e => e.1
  have sub' : F ≤ H := fun _ _ e => e.1
  have ht' : (T.card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have test := scaled_cubicHighTest H sc (removed_sides d.bip S) ht' le_rfl hb
    (by linarith [o.large]) ht hθ (fun u hu => (Nat.cast_le.mpr
      (SimpleGraph.degree_le_of_le sub)).trans (hdeg u hu)) o.amp w
  let pre := fun x => D.Ready G A B E x ∧
    (¬HasCollision G x → D.GradOutput G A B E x y)
  have high := test.guard (by positivity) pre (fun x => ¬HasCollision G x ∨ HasCollision H x)
    (by
      intro x hx hg
      refine ⟨?_,hx.1.1.mono sub sdiff_subset (Subset.refl _),fun hn => ?_⟩
      · rw [← hr]
        exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter sdiff_subset
          (Subset.refl _)))).trans hx.1.2.1
      · have grad := (hx.2 (hg.resolve_right hn)).2.2
        rw [hr,hh] at grad
        exact scaled_gradient o.one hf (hh ▸ d.scales.h_pos.le) (Nat.cast_nonneg _) grad)
  refine Procedure.map (high.weaken (fun _ => id) (fun _ _ _ => id) le_rfl o.amp_small)
    (fun yes => if yes then none else some (S,F)) ?_
  intro x hx yes good
  split
  next hyes =>
    change HasCollision G x
    by_contra hn
    exact Bool.false_ne_true (((good (.inl hn)).1 (noCollision_mono sub hn)).1.symm.trans hyes)
  next hyes =>
    refine ⟨size.1,size.2,sub'.trans sub,fun hn => ?_,fun hc => ?_⟩
    · rw [volume_isolated sub',volume_eq]
      exact ((good (.inl hn)).1 (noCollision_mono sub hn)).2
    · rcases incident_or_survive S hc with hi | hs
      · exact .inl hi
      exact .inr (((good (.inr hs)).2 hs).resolve_left hyes)

end Variance.Model

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
