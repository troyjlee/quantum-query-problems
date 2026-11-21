import QuantumQueryComplexity.Quantum.Program

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Public finite randomness in a query program

An arbitrary finite probability law independent of the input can be realized
exactly at zero query cost. The uniform instance supports public permutations
and fresh independent finite coins, without finite-bit approximation.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open QuantumQueryComplexity
open scoped BigOperators

variable {ι σ Ω O : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype Ω] [DecidableEq Ω]

theorem realizes_public_dist (p : Ω → ℝ) (hn : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    Realizes (id : (ι → σ) → ι → σ) 0 (fun _ ω => p ω) := by
  refine ⟨(Σ _ : Ω, Unit), inferInstance, inferInstance,
    mixAlg p hn hs (fun ω => constAlg ι σ ω), ?_⟩
  intro x o
  rw [mixAlg_prob]
  simp [constAlg, QAlg.prob, mul_ite, eq_comm]

/-- Use fresh, input-independent public randomness, then take its continuation. -/
noncomputable def publicDraw (p : Ω → ℝ) (hn : ∀ ω, 0 ≤ p ω)
    (hs : ∑ ω, p ω = 1) (k : Ω → Prog ι σ O) : Prog ι σ O :=
  .call Ω 0 (fun _ ω => p ω) (realizes_public_dist p hn hs) k

theorem publicDraw_budget (p : Ω → ℝ) (hn : ∀ ω, 0 ≤ p ω)
    (hs : ∑ ω, p ω = 1) (k : Ω → Prog ι σ O) :
    (publicDraw p hn hs k).budget = Finset.univ.sup (fun ω => (k ω).budget) := by
  rw [publicDraw, Prog.budget_call, Nat.zero_add]

theorem publicDraw_law [DecidableEq O] (p : Ω → ℝ) (hn : ∀ ω, 0 ≤ p ω)
    (hs : ∑ ω, p ω = 1) (k : Ω → Prog ι σ O) (x : ι → σ) (o : O) :
    (publicDraw p hn hs k).law x o = ∑ ω, p ω * (k ω).law x o := rfl

/-- Draw a uniform element of any nonempty finite public type. -/
noncomputable def publicUniform [Nonempty Ω] (k : Ω → Prog ι σ O) : Prog ι σ O :=
  publicDraw (fun _ => (Fintype.card Ω : ℝ)⁻¹)
    (fun _ => by positivity)
    (by
      have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [hc])
    k

theorem publicUniform_budget [Nonempty Ω] (k : Ω → Prog ι σ O) :
    (publicUniform k).budget = Finset.univ.sup (fun ω => (k ω).budget) := by
  rw [publicUniform, publicDraw_budget]

theorem publicUniform_law [Nonempty Ω] [DecidableEq O] (k : Ω → Prog ι σ O)
    (x : ι → σ) (o : O) :
    (publicUniform k).law x o = (∑ ω, (k ω).law x o) / Fintype.card Ω := by
  rw [publicUniform, publicDraw_law, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

end QuantumQueryProblems.MinimumSTCut.Upper
