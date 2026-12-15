import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedProcedure
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Public
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Recurrence

set_option linter.style.header false

/-!
# A hereditary promise for changing orientations

A marked matching permits either orientation of a regular piece. Isolating
columns by a second weighted signed test suffices to recover the usual
row promise. All the tests still use the original Boolean oracle.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
variable {A B S T : Finset V} {x : V → Bool} {q q' : ℕ} {ε ε' : ℝ}

/-- The subgraph on marked vertices has maximum degree at most one. -/
def Matching (G : SimpleGraph V) (A B : Finset V) (x : V → Bool) :=
  Thin G A B x ∧ Thin G B A x

omit [Fintype V] [DecidableEq V] in
theorem Matching.mono (h : Matching G A B x) (le : H ≤ G) (hs : S ⊆ A) (ht : T ⊆ B) :
    Matching H S T x :=
  ⟨fun u hu hxu v hv e hxv w hw f hxw => h.1 u (ht hu) hxu v (hs hv) (le e) hxv
     w (hs hw) (le f) hxw,
   fun u hu hxu v hv e hxv w hw f hxw => h.2 u (hs hu) hxu v (ht hv) (le e) hxv
     w (ht hw) (le f) hxw⟩

omit [Fintype V] [DecidableEq V] in
theorem Matching.flip (h : Matching G A B x) : Matching G B A x := ⟨h.2,h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem Matching.of_negative (hn : ¬HasCollision G x) : Matching G A B x := by
  constructor <;> exact fun u _ hu v _ e hv _ _ _ _ => (hn ⟨u,v,e,hu,hv⟩).elim

def Test (G : SimpleGraph V) (A B : Finset V) (q : ℕ) (ε : ℝ) : Prop :=
  Procedure q ε (Matching G A B) (fun x out => out = true ↔ HasCollision G x)

theorem Test.weaken (p : Test G A B q ε) (hq : q ≤ q') (he : ε ≤ ε') :
    Test G A B q' ε' :=
  Procedure.weaken p (fun _ => id) (fun _ _ _ => id) hq he

theorem Test.law (p : Test G A B q ε) (he : ε ≤ 1 / 3) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) q P ∧
      IsPromiseLaw P (fun x => HasCollision G x ∧ Matching G A B x)
        (fun x => ¬HasCollision G x) (1 / 3) := by
  classical
  obtain ⟨a,ha,hs⟩ := p
  refine ⟨fun x o => a.law x o,?_,?_,?_⟩
  · obtain ⟨W,_,_,b,hb⟩ := a.realizes
    refine ⟨CtrlWork V W,inferInstance,inferInstance,padAlg b a.budget (q - a.budget),
      fun x o => ?_⟩
    have h := padAlg_prob b a.budget (q - a.budget) (id x) o
    rw [Nat.add_sub_of_le ha] at h
    exact h.trans (hb x o)
  · intro x hx
    have h1 := a.sum_law x
    have h2 := hs x hx.2
    rw [Fintype.sum_bool] at h1
    simp [hx.1] at h2
    linarith only [h1,h2,he]
  · intro x hx
    have h1 := a.sum_law x
    have h2 := hs x (Matching.of_negative hx)
    rw [Fintype.sum_bool] at h1
    simp [hx] at h2
    linarith only [h1,h2,he]

open Isolation in
theorem column_isolation (h : Sides G A B)
    (tests : ∀ H ≤ G, Test H A B q ε) (he : ε ≤ 1 / 3) :
    ThinTest G A B (isolationBudget (Fintype.card V) q) := by
  classical
  choose P hP hgood using fun f : V → Bool =>
    (tests _ (restrictRows_le G B f)).law he
  have hf : Signed.Factor (fun x : {x // ¬HasCollision G x} => x.1)
      (fun y : {y // HasCollision G y ∧ Thin G A B y} => y.1) (fun _ _ => 1)
      (Real.sqrt (guesses (Fintype.card V) * Average.charge q ^ 2 * (1 / (1 / 8)))) := by
    refine Signed.weightedTests (fun x : {x // ¬HasCollision G x} => x.1)
      (fun y : {y // HasCollision G y ∧ Thin G A B y} => y.1)
      weight (fun y => univ.filter fun f => (active G B A y.1 ∩ marked f).card = 1)
      P hP ?_ ?_ weight_nonneg weight_sum (by norm_num : (0 : ℝ) < 1 / 8)
      (fun y => weight_good _ (active_nonempty h.flip y.2.1))
    · intro x f
      exact (hgood f).2 _ fun hc => x.2 (HasCollision.mono (restrictRows_le G B f) hc)
    · intro y f hm
      obtain ⟨hc,ht⟩ := single_active h.flip (mem_filter.mp hm).2
      exact (hgood f).1 _ ⟨hc,y.2.2.mono (restrictRows_le G B f)
        (Subset.refl _) (Subset.refl _),ht⟩
  obtain ⟨Q,hQ,hn,hy⟩ := hf.realizes (Real.sqrt_nonneg _)
  refine ⟨Q,hQ,fun y h => ?_,fun x h => ?_⟩
  · exact (by norm_num : (1 : ℝ) - 1 / 3 ≤ 1 - 1 / 16).trans (hy ⟨y,h⟩)
  · exact (by norm_num : (1 : ℝ) - 1 / 3 ≤ 1 - 1 / 16).trans (hn ⟨x,h⟩)

theorem both_isolation (h : Sides G A B)
    (tests : ∀ H ≤ G, Test H A B q ε) (he : ε ≤ 1 / 3) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (isolationBudget (Fintype.card V) (isolationBudget (Fintype.card V) q)) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬HasCollision G x) (1 / 16) :=
  by classical exact h.exists_isolatedTest (fun _ hH => column_isolation (h.mono hH)
    (fun _ hF => tests _ (hF.trans hH)) he)

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
