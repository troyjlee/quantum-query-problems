import QuantumQueryProblems.FourCycle.Lower.Distributions
import QuantumQueryComplexity.Quantum.Transfer.Verifier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Rectangle outputs and the four-query verifier

Part of milestone 5 of the plan (the verifier of `Lower/Finding.lean`). A finding algorithm
outputs an `Option (Rect (Fin n) (Fin n))`, the output type of the masked finder
(`maskedFinder`). The output is **valid** for the input `y` when it is `some C` for a rectangle
`C` present in `y` (`RectOut`). This is the relational success criterion of
`maskedFinder_successProbOn`: any present rectangle counts. On the support of `μ_C` the only
present rectangle is `C`, so a valid output names `C`.

The paper's verifier (Section 7, before Theorem 26) queries the four edges of an output rectangle
and accepts if all are present; on the output `⊥` it makes four arbitrary queries and rejects.
Here the output type is `Option (Rect …)`, with `none` for `⊥`, so the check that the output is
not `none` costs no queries. The verifier `rectVerifier` then reads the four edges of `C` with
four XOR queries, in a fixed enumeration of `C.edges` (`rectEdge`), and accepts iff all four bits
are one. It accepts exactly the valid outputs (`rectVerifier_accepts_iff`), and it rejects every
output on a rectangle-free input, in particular on the support of `μ`
(`rectVerifier_rejects_of_mass_pos_negDist`). `rectVerifier_complete` and `rectVerifier_sound`
are the two hypotheses of the library's comparison theorem (`theorem_4_1`, `theorem_4_1_std`) for
the laws `μ` and `μ⁺`; with `v = 4` they give the factor `t + 4` of the paper's comparison bound
(Theorem 5, with `ℓ = 4`).

Through the library's `QAlg.appendVerifier`, the queried bits stay in ancillary registers. The
output `none` is mapped to a fixed default coordinate (`defaultCoord`); it is never relevant,
since `none` is rejected anyway. A default coordinate exists once there is a rectangle, the
hypothesis under which `μ⁺` is defined (`posMix`).
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset

variable (n : ℕ) (q : Density)

/-- **A valid rectangle output**: `o = some C` for a rectangle `C` present in `y`. This is the
success relation of `maskedFinder_successProbOn`. -/
def RectOut (y : Fin n × Fin n → Bool) (o : Option (Rect (Fin n) (Fin n))) : Prop :=
  ∃ C : Rect (Fin n) (Fin n), o = some C ∧ C.Present y

instance (y : Fin n × Fin n → Bool) : DecidablePred (RectOut n y) := fun _ => by
  unfold RectOut; infer_instance

/-- A square instance with a rectangle has a coordinate. -/
theorem nonempty_coord [Nonempty (Rect (Fin n) (Fin n))] : Nonempty (Fin n × Fin n) := by
  obtain ⟨C⟩ := ‹Nonempty (Rect (Fin n) (Fin n))›
  exact ⟨(C.rows_nonempty.choose, C.cols_nonempty.choose)⟩

/-- A fixed default coordinate, queried (to no effect) on the output `none`. -/
noncomputable def defaultCoord [Nonempty (Rect (Fin n) (Fin n))] : Fin n × Fin n :=
  (nonempty_coord n).some

/-- The `k`-th edge of the rectangle `C`, in a fixed enumeration of its four edges. -/
noncomputable def rectEdge (C : Rect (Fin n) (Fin n)) (k : Fin 4) : Fin n × Fin n :=
  ((C.edges.equivFinOfCardEq (Rect.card_edges C)).symm k).1

theorem rectEdge_mem_edges (C : Rect (Fin n) (Fin n)) (k : Fin 4) : rectEdge n C k ∈ C.edges :=
  ((C.edges.equivFinOfCardEq (Rect.card_edges C)).symm k).2

/-- Every edge of `C` is enumerated. -/
theorem exists_rectEdge_eq {C : Rect (Fin n) (Fin n)} {e : Fin n × Fin n} (he : e ∈ C.edges) :
    ∃ k, rectEdge n C k = e :=
  ⟨C.edges.equivFinOfCardEq (Rect.card_edges C) ⟨e, he⟩, by simp [rectEdge]⟩

/-- The verifier's queries on the output `o`: the four edges of `C` when `o = some C`, and the
default coordinate four times when `o = none`. -/
noncomputable def rectQry [Nonempty (Rect (Fin n) (Fin n))] :
    Option (Rect (Fin n) (Fin n)) → Fin 4 → Fin n × Fin n
  | some C => rectEdge n C
  | none => fun _ => defaultCoord n

/-- **The four-query rectangle verifier**: on the output `some C` it queries the four edges of
`C`, and it accepts iff the output is not `none` and all four bits are one. -/
noncomputable def rectVerifier [Nonempty (Rect (Fin n) (Fin n))] :
    Verifier (Fin n × Fin n) (Option (Rect (Fin n) (Fin n))) 4 where
  qry := rectQry n
  dec o bits := o.isSome && decide (∀ k, bits k = true)

/-- **The verifier accepts exactly the valid outputs.** -/
theorem rectVerifier_accepts_iff [Nonempty (Rect (Fin n) (Fin n))] (y : Fin n × Fin n → Bool)
    (o : Option (Rect (Fin n) (Fin n))) :
    (rectVerifier n).accepts y o = true ↔ RectOut n y o := by
  cases o with
  | none => simp [Verifier.accepts, rectVerifier, RectOut]
  | some C =>
    simp only [Verifier.accepts, rectVerifier, rectQry, RectOut, Option.isSome_some,
      Bool.true_and, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    constructor
    · intro h e he
      obtain ⟨k, rfl⟩ := exists_rectEdge_eq n he
      exact h k
    · intro h k
      exact h _ (rectEdge_mem_edges n C k)

/-- **A present rectangle is accepted** with certainty. -/
theorem rectVerifier_accepts_of_present [Nonempty (Rect (Fin n) (Fin n))]
    {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool} (hC : C.Present y) :
    (rectVerifier n).accepts y (some C) = true :=
  (rectVerifier_accepts_iff n y _).mpr ⟨C, rfl, hC⟩

/-- **On the support of `μ_C`, the output `some C` is accepted** with certainty. -/
theorem rectVerifier_accepts_of_mass_pos_posDist [Nonempty (Rect (Fin n) (Fin n))]
    {C : Rect (Fin n) (Fin n)} {y : Fin n × Fin n → Bool} (hy : 0 < (posDist n q C).mass y) :
    (rectVerifier n).accepts y (some C) = true :=
  rectVerifier_accepts_of_present n ((mass_pos_posDist_iff n q C y).mp hy C |>.mpr rfl)

/-- **No output is valid on a rectangle-free input**, in particular on the support of `μ`. -/
theorem not_rectOut_of_mass_pos_negDist {x : Fin n × Fin n → Bool}
    (hx : 0 < (negDist n q).mass x) (o : Option (Rect (Fin n) (Fin n))) : ¬ RectOut n x o := by
  rintro ⟨C, -, hC⟩
  exact (mass_pos_negDist_iff n q x).mp hx C hC

/-- **The verifier rejects every output on the support of `μ`.** -/
theorem rectVerifier_rejects_of_mass_pos_negDist [Nonempty (Rect (Fin n) (Fin n))]
    {x : Fin n × Fin n → Bool} (hx : 0 < (negDist n q).mass x)
    (o : Option (Rect (Fin n) (Fin n))) : (rectVerifier n).accepts x o = false :=
  Bool.eq_false_iff.mpr fun h =>
    not_rectOut_of_mass_pos_negDist n q hx o ((rectVerifier_accepts_iff n x o).mp h)

/-- **Completeness**, in the form of the hypothesis `hcomplete` of `theorem_4_1` for the
labelled positive law `μ⁺`, read by `fun Cy => Cy.2`, with the success relation `RectOut`. -/
theorem rectVerifier_complete [Nonempty (Rect (Fin n) (Fin n))] :
    ∀ y : (posMix n q).Supp, ∀ o, RectOut n (y : Rect (Fin n) (Fin n) × _).2 o →
      (rectVerifier n).accepts (y : Rect (Fin n) (Fin n) × _).2 o = true :=
  fun _ o hy => (rectVerifier_accepts_iff n _ o).mpr hy

/-- **Soundness**, in the form of the hypothesis `hsound` of `theorem_4_1` for the negative law
`μ`, read by the identity. -/
theorem rectVerifier_sound [Nonempty (Rect (Fin n) (Fin n))] :
    ∀ x : (negDist n q).Supp, ∀ o, (rectVerifier n).accepts (x : Fin n × Fin n → Bool) o = false :=
  fun x o => rectVerifier_rejects_of_mass_pos_negDist n q x.2 o

end QuantumQueryProblems.FourCycle
