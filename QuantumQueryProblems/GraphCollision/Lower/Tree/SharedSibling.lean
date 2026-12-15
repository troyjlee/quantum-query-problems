import QuantumQueryProblems.GraphCollision.Lower.Tree.Release

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Sites of the planted assignment exposed to an interior point query
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

def sharedSibling (u : A) (e : D.edges) : Prop :=
  ∃ i : Fin k, (∀ j : Fin k, j.val < i.val → e.1.2.1 j ∈ D.pick j u) ∧
    ∃ g : X i, g ≠ e.1.2.1 i ∧ g ∈ D.pick i u ∧ g ∈ D.pick i e.1.1

def Touched (u : A) (g : Register X Y) : Prop :=
  ∃ t ∈ D.paths u, ∃ b, D.req u t g b

theorem target_untouched {u : A} (ha : ¬ D.Hit u e.1.2) : ¬ D.Touched u (.inr e.1.2) := by
  rintro ⟨t,ht,b,hb⟩
  exact ha ⟨by rw [hb.1]; exact (D.mem_paths _ _).mp ht,hb.2.1⟩

theorem touched_released {u : A} (hn : ¬ D.sharedSibling u e)
    {j : D.Row e} {g : Register X Y} (hg : g ∈ D.released e j) (ht : D.Touched u g) :
    e.1.2.1 ∈ D.paths u ∧ ∃ d ∈ D.last e.1.1 ∩ D.last u, g = .inr (e.1.2.1,d) := by
  have hf := ((D.mem_released _ _ _).mp hg).1
  obtain ⟨t,hm,b,hb⟩ := ht
  rcases g with ⟨i,P,g⟩ | ⟨w,g⟩
  · have hp : pathPrefix e.1.2.1 i = pathPrefix t i := hf.1.symm.trans hb.1
    apply False.elim
    refine hn ⟨i,?_,g,of_decide_eq_false hf.2.2.symm,hb.2.1,hf.2.1⟩
    intro l hl
    have he : e.1.2.1 l = t l := congrFun hp ⟨l,hl⟩
    exact he.symm ▸ (D.mem_paths u t).mp hm l
  have he : e.1.2.1 = t := hf.1.symm.trans hb.1
  exact ⟨he.symm ▸ hm,g,mem_inter.mpr ⟨hf.2.1,hb.2.1⟩,congrArg Sum.inr (Prod.ext hf.1 rfl)⟩

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
