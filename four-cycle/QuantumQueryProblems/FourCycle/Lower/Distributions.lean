import QuantumQueryProblems.FourCycle.Lower.Rectangles
import QuantumQueryComplexity.Quantum.Records.Domination

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The rectangle-free input law

The input distributions of the four-cycle lower bound live on the `m = n²` possible edges
`I = Fin n × Fin n` of `K_{n,n}` (rows `L`, columns `U`). For an edge density `0 < p ≤ 1/2`
(`Density`):

* `prior n q` is the product law `ν = Bernoulli(p)^{⊗I}`;
* `negDist n q` is the **negative law** `μ = ν( · | x has no rectangle)`. It is the library's
  conditioned Bernoulli distribution `negCB n q`, whose forbidden sets are the edge sets of the
  `M = C(n,2)²` rectangles (`rectSets n`), so the library's resampling results (Lemmas 4.2, 4.5,
  4.6 of [CGZ] and domination) apply to it.

Its allowed strings are exactly the inputs whose bipartite graph has no four-cycle
(`avoids_negCB_iff`), and two coordinates **interact** at `x` (the library's `CondBern.Interact`,
[CGZ, (4.16)]) exactly when some rectangle contains both and has its other edges present in `x`
(`interact_negCB_iff`).

This file holds the part of milestone 2 of the plan that milestone 3 needs; the planted laws
`μ_C` are added with milestone 2.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset

/-- **The edge density** of the input laws, `0 < p ≤ 1/2`. -/
structure Density where
  /-- The probability of each edge. -/
  p : ℝ
  pos : 0 < p
  le_half : p ≤ 1 / 2

variable (n : ℕ) (q : Density)

/-- **The forbidden sets**: the edge sets of the rectangles of `K_{n,n}`. -/
def rectSets : Finset (Finset (Fin n × Fin n)) := univ.image Rect.edges

theorem mem_rectSets {S : Finset (Fin n × Fin n)} :
    S ∈ rectSets n ↔ ∃ C : Rect (Fin n) (Fin n), C.edges = S := by
  simp [rectSets]

/-- **Bernoulli(p) inputs conditioned to have no rectangle**, as a conditioned Bernoulli
distribution whose forbidden sets are the rectangles' edge sets ([CGZ, Section 4.3]). -/
noncomputable def negCB : CondBern (Fin n × Fin n) where
  forbidden := rectSets n
  forbidden_nonempty := by
    intro S hS
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    exact card_pos.mp (by rw [Rect.card_edges]; norm_num)
  p := q.p
  p_pos := q.pos
  p_le_half := q.le_half

/-- **The product law** `ν = Bernoulli(p)^{⊗I}`. -/
noncomputable def prior : FinDist (Fin n × Fin n → Bool) := (negCB n q).prior

/-- **The negative law** `μ = ν( · | x has no rectangle)`. -/
noncomputable def negDist : FinDist (Fin n × Fin n → Bool) := (negCB n q).dist

/-- The allowed strings of `negCB` are exactly the inputs whose bipartite graph has no
four-cycle. -/
theorem avoids_negCB_iff (x : Fin n × Fin n → Bool) :
    Avoids (negCB n q).forbidden x ↔ ¬ HasFourCycle (bipGraph x) := by
  rw [hasFourCycle_bipGraph_iff, not_exists]
  change Avoids (rectSets n) x ↔ _
  constructor
  · intro h C hC
    obtain ⟨k, hk, hxk⟩ := h _ ((mem_rectSets n).mpr ⟨C, rfl⟩)
    rw [hC k hk] at hxk
    exact Bool.noConfusion hxk
  · intro h S hS
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    by_contra! hcon
    exact h C fun e he => by simpa using hcon e he

/-- **Interacting coordinates** of the rectangle law: some rectangle contains `i` and `j` and has
its other edges present in `x`. -/
theorem interact_negCB_iff (i j : Fin n × Fin n) (x : Fin n × Fin n → Bool) :
    (negCB n q).Interact i j x ↔ ∃ C : Rect (Fin n) (Fin n), i ∈ C.edges ∧ j ∈ C.edges ∧
      ∀ k ∈ C.edges, k ≠ i → k ≠ j → x k = true := by
  constructor
  · rintro ⟨S, hS, hi, hj, h⟩
    obtain ⟨C, rfl⟩ := (mem_rectSets n).mp hS
    exact ⟨C, hi, hj, h⟩
  · rintro ⟨C, hi, hj, h⟩
    exact ⟨C.edges, (mem_rectSets n).mpr ⟨C, rfl⟩, hi, hj, h⟩

end QuantumQueryProblems.FourCycle
