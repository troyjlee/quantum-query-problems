import QuantumQueryProblems.Triangle.Lower.Distributions
import QuantumQueryComplexity.Quantum.Transfer.Verifier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Triangle outputs and the three-query verifier

An algorithm outputs an ordered vertex triple `o = (a, b, c)`.  The output is **valid** for the
subgraph `y` when `{a, b, c}` is the vertex set of a candidate present in `y` (`TriOut`).  This is
the relational success criterion: any present triangle, in any order, counts.  On the support of
`μ_T` the only present candidate is `T`, so a valid output names `T`.

The triangle verifier (`triVerifier`) checks an output with three XOR queries, on the pairs
`ab`, `bc`, `ac`.  Whether `{a, b, c}` is a candidate depends only on the known host graph, so
it costs no queries.  The verifier accepts exactly the valid outputs
(`triVerifier_accepts_iff`), and it rejects every output on a triangle-free input
(`not_triOut_of_mass_pos_negDist`).  Through the library's `QAlg.appendVerifier`, the queried
bits stay in ancillary registers.  A pair that is not a host edge is mapped to a fixed default
coordinate (`pairCoord`); it is never relevant, since such an output is rejected anyway.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density)

/-- **A valid triangle output**: `{a, b, c}` is the vertex set of a candidate present in `y`. -/
def TriOut (y : Coord G → Bool) (o : V × V × V) : Prop :=
  ∃ T : Tri G, Present G T y ∧ T.1 = {o.1, o.2.1, o.2.2}

instance (y : Coord G → Bool) : DecidablePred (TriOut G y) := fun _ => by
  unfold TriOut; infer_instance

/-- A host graph with a triangle has a coordinate. -/
theorem nonempty_coord [Nonempty (Tri G)] : Nonempty (Coord G) := by
  obtain ⟨T, hT⟩ := ‹Nonempty (Tri G)›.some
  obtain ⟨a, b, c, hab, -, -, -⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
  exact ⟨⟨s(a, b), by simpa using hab⟩⟩

/-- The coordinate of the vertex pair `ab`, or a fixed default coordinate if `ab` is not a host
edge. -/
noncomputable def pairCoord [Nonempty (Tri G)] (a b : V) : Coord G :=
  if h : s(a, b) ∈ G.edgeFinset then ⟨s(a, b), h⟩ else (nonempty_coord G).some

/-- **The three-query triangle verifier**: it queries the pairs `ab`, `bc` and `ac` of the output
`(a, b, c)`.  It accepts iff `{a, b, c}` is a candidate and all three bits are one. -/
noncomputable def triVerifier [Nonempty (Tri G)] : Verifier (Coord G) (V × V × V) 3 where
  qry o := ![pairCoord G o.1 o.2.1, pairCoord G o.2.1 o.2.2, pairCoord G o.1 o.2.2]
  dec o bits := decide (∃ T : Tri G, T.1 = {o.1, o.2.1, o.2.2}) && (bits 0 && bits 1 && bits 2)

private lemma pairCoord_of_adj [Nonempty (Tri G)] {a b : V} (h : G.Adj a b) :
    pairCoord G a b = ⟨s(a, b), by simpa using h⟩ := by
  simp [pairCoord, h]

private lemma adj_of_tri_eq {T : Tri G} {a b c : V} (hT : T.1 = {a, b, c}) :
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  have h := SimpleGraph.mem_cliqueFinset_iff.mp T.2
  rw [hT] at h
  exact SimpleGraph.is3Clique_triple_iff.mp h

/-- **The verifier accepts exactly the valid outputs.** -/
theorem triVerifier_accepts_iff [Nonempty (Tri G)] (y : Coord G → Bool) (o : V × V × V) :
    (triVerifier G).accepts y o = true ↔ TriOut G y o := by
  obtain ⟨a, b, c⟩ := o
  simp only [Verifier.accepts, triVerifier, TriOut, Bool.and_eq_true, decide_eq_true_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor
  · rintro ⟨⟨T, hT⟩, ⟨h1, h2⟩, h3⟩
    obtain ⟨hab, hac, hbc⟩ := adj_of_tri_eq G hT
    rw [pairCoord_of_adj G hab] at h1
    rw [pairCoord_of_adj G hbc] at h2
    rw [pairCoord_of_adj G hac] at h3
    refine ⟨T, ?_, hT⟩
    rintro ⟨e, he⟩ hi
    simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := G.ne_of_adj (by simpa using he)
      have hu := hi u (Sym2.mem_mk_left _ _)
      have hv := hi v (Sym2.mem_mk_right _ _)
      rw [hT] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | exact h1 | exact h2 | exact h3
        | (convert h1 using 2; exact Subtype.ext Sym2.eq_swap)
        | (convert h2 using 2; exact Subtype.ext Sym2.eq_swap)
        | (convert h3 using 2; exact Subtype.ext Sym2.eq_swap)
  · rintro ⟨T, hP, hT⟩
    obtain ⟨hab, hac, hbc⟩ := adj_of_tri_eq G hT
    rw [pairCoord_of_adj G hab, pairCoord_of_adj G hbc, pairCoord_of_adj G hac]
    refine ⟨⟨T, hT⟩, ⟨hP _ ?_, hP _ ?_⟩, hP _ ?_⟩ <;> simp [triEdges, hT]

/-- **No output is valid on a triangle-free input**, in particular on the support of `μ₋`. -/
theorem not_triOut_of_mass_pos_negDist {x : Coord G → Bool} (hx : 0 < (negDist G q).mass x)
    (o : V × V × V) : ¬ TriOut G x o := by
  rintro ⟨T, hP, -⟩
  exact (mass_pos_negDist_iff G q x).mp hx T hP

end QuantumQueryProblems.Triangle.Lower
