import QuantumQueryProblems.FourCycle.Subgraph.Masks
import QuantumQueryComplexity.Quantum.Transfer.Verifier

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: vertex-set outputs and the `v²`-query verifier

The finder part of milestone S5 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 4,
"Verifier"): the generalization of `Lower.Verifier` from rectangles to the copies of any pattern
`H` (on `v = |V|` vertices) in any host `T : Host ι W n`.

A finding algorithm outputs a vertex set `S : Finset W`, the measured mask of the finder of
`Subgraph.Finder` read as the set of its kept vertices. The output is **valid** for the input `y`
when it is the vertex set `V(C) = T.verts C` of a copy `C` of `H` present in `y`
(`Host.VertsOut`); on an input whose only copy is `C` the only valid output is `V(C)`
(`vertsOut_iff_of_uniqueCopy`).

**The verifier** `T.copyVerifier H` makes `v²` queries. On the output `S` it reads the slots
inside `S`, those with both endpoints in `S` (`Host.inner`), in a fixed enumeration; past the last
of them it reads a fixed padding slot (`Classical.arbitrary ι`). An output with `|S| > v` is
rejected whatever the answers (it may have more than `v²` inner slots, so not all of them are
read). When `|S| ≤ v` the inner slots are at most `|S|² ≤ v²` (`card_inner_le`: they inject into
the unordered pairs of `S`, by `Host.ends_injective`), so every one of them is read
(`exists_verQry_eq`). The decision searches every position, the padding ones included, for the
answers to the slots of a copy; on an oracle transcript every position holds the bit of the slot
it queries, and for `|S| ≤ v` every slot of a copy with its vertices in `S` is inside `S`, so it
is also read at its own inner position with the same answer: the padding answers are redundant
(`copyVerifier_accepts_iff`). It accepts iff
`|S| ≤ v` and the bits read contain a copy of `H` whose vertices lie in `S`
(`copyVerifier_accepts_iff`). Hence it accepts every valid output on every input
(`copyVerifier_accepts_of_vertsOut`: `|V(C)| ≤ v`, `Host.card_verts_le`) and rejects every output
on every input without a copy of `H` (`copyVerifier_rejects`), in particular on the support of
`μ`. `copyVerifier_complete` and `copyVerifier_sound` are the two hypotheses of the library's
comparison theorem (`theorem_4_1`, `theorem_4_1_std`) for the laws `ν = posMix` and `μ = negDist`
of `Subgraph.Laws`.

The plan's verifier rejects unless `|S| = v`; the test `|S| ≤ v` used here agrees with it when `H`
has no isolated vertex (then `|V(C)| = v` for every copy), and keeps completeness for every `H`.
The verifier needs a slot to read past the last inner slot (`[Nonempty ι]`); a host with a copy of
a pattern with an edge has one (`nonempty_slot`).

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). Completeness
and soundness hold for the laws with an extra forbidden family `Fc`
(`Extra.Host.copyVerifier_complete`, `Extra.Host.copyVerifier_sound`): the verifier reads only
copies, and the supports of the laws are smaller. The names above are the case `Fc = ∅`, made by
`empty_family` (`Subgraph.ExtraFamily`), with the statements they had before.
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

namespace Host

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ## Valid outputs -/

/-- **A valid output** on the input `y`: the vertex set `S = V(C)` of a copy `C` of `H` present
in `y`. This is the success relation of `maskedFinder_successProbOn`. -/
def VertsOut (y : ι → Bool) (S : Finset W) : Prop :=
  ∃ C ∈ T.slotCopies H, Present C y ∧ T.verts C = S

noncomputable instance (y : ι → Bool) : DecidablePred (T.VertsOut H y) := fun _ => by
  unfold VertsOut; infer_instance

variable {T H}

/-- On an input whose only copy is `C`, the only valid output is `V(C)`. -/
theorem vertsOut_iff_of_uniqueCopy {C : Finset ι} (hC : C ∈ T.slotCopies H) {y : ι → Bool}
    (hy : UniqueCopy T H C y) (S : Finset W) : T.VertsOut H y S ↔ S = T.verts C := by
  constructor
  · rintro ⟨C', hC', hP, rfl⟩
    rw [(hy C' hC').1 hP]
  · rintro rfl
    exact ⟨C, hC, (hy C hC).2 rfl, rfl⟩

/-- A host with a copy of a pattern with an edge has a slot. -/
theorem nonempty_slot (hE : H.edgeFinset.Nonempty) [Nonempty (T.Copy H)] : Nonempty ι := by
  obtain ⟨C⟩ := ‹Nonempty (T.Copy H)›
  obtain ⟨i, -⟩ := card_pos.1 (by rw [card_of_mem_slotCopies C.2]; exact hE.card_pos)
  exact ⟨i⟩

/-! ## The slots inside a vertex set -/

variable (T)

/-- **The slots inside a vertex set** `S`: those with both endpoints in `S`. -/
def inner (S : Finset W) : Finset ι := univ.filter fun i => ∀ w ∈ T.ends i, w ∈ S

theorem mem_inner {S : Finset W} {i : ι} : i ∈ T.inner S ↔ ∀ w ∈ T.ends i, w ∈ S := by
  simp [inner]

/-- **At most `|S|²` slots lie inside `S`**: a slot is determined by its endpoints, an unordered
pair of elements of `S`. -/
theorem card_inner_le (S : Finset W) : (T.inner S).card ≤ S.card ^ 2 := by
  calc (T.inner S).card ≤ S.sym2.card :=
        card_le_card_of_injOn T.ends (fun i hi => mem_coe.2 (mem_sym2_iff.2
          ((T.mem_inner).1 (mem_coe.1 hi)))) T.ends_injective.injOn
    _ = (S.card + 1).choose 2 := card_sym2 S
    _ ≤ S.card ^ 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        refine Nat.div_le_of_le_mul ?_
        rcases Nat.eq_zero_or_pos S.card with h | h
        · simp [h]
        · nlinarith

/-! ## The verifier -/

variable [Nonempty ι]

/-- **The verifier's `k`-th query on the output `S`**, among `v²`: the `k`-th slot inside `S` in a
fixed enumeration, or an arbitrary slot past the last one. -/
noncomputable def verQry (v : ℕ) (S : Finset W) (k : Fin (v ^ 2)) : ι :=
  if h : k.1 < (T.inner S).card then ((T.inner S).equivFin.symm ⟨k.1, h⟩).1
  else Classical.arbitrary ι

variable {T}

/-- **Every slot inside a set of at most `v` vertices is queried.** -/
theorem exists_verQry_eq {v : ℕ} {S : Finset W} (hS : S.card ≤ v) {i : ι} (hi : i ∈ T.inner S) :
    ∃ k : Fin (v ^ 2), T.verQry v S k = i := by
  have hlt : ((T.inner S).equivFin ⟨i, hi⟩).1 < v ^ 2 :=
    lt_of_lt_of_le ((T.inner S).equivFin ⟨i, hi⟩).2
      ((T.card_inner_le S).trans (Nat.pow_le_pow_left hS 2))
  refine ⟨⟨_, hlt⟩, ?_⟩
  simp [verQry, ((T.inner S).equivFin ⟨i, hi⟩).2]

variable (T H)

/-- **The `v²`-query verifier.** On the output `S` it reads the slots inside `S` and accepts iff
`|S| ≤ v` and the bits read contain a copy of `H` whose vertices lie in `S`. -/
noncomputable def copyVerifier : Verifier ι (Finset W) (Fintype.card V ^ 2) where
  qry := T.verQry (Fintype.card V)
  dec S bits := decide (S.card ≤ Fintype.card V ∧ ∃ C ∈ T.slotCopies H, T.verts C ⊆ S ∧
    ∀ i ∈ C, ∃ k, T.verQry (Fintype.card V) S k = i ∧ bits k = true)

/-- **What the verifier accepts**: an output of at most `v` vertices that contain the vertices of
a copy of `H` present in the input. -/
theorem copyVerifier_accepts_iff (y : ι → Bool) (S : Finset W) :
    (T.copyVerifier H).accepts y S = true ↔
      S.card ≤ Fintype.card V ∧ ∃ C ∈ T.slotCopies H, T.verts C ⊆ S ∧ Present C y := by
  simp only [Verifier.accepts, copyVerifier, decide_eq_true_eq]
  refine and_congr_right fun hS => exists_congr fun C => and_congr_right fun _ =>
    and_congr_right fun hCS => ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · obtain ⟨k, rfl, hk⟩ := h i hi
    exact hk
  · have hin : i ∈ T.inner S := T.mem_inner.2 fun w hw => hCS (T.mem_verts.2 ⟨i, hi, hw⟩)
    obtain ⟨k, hk⟩ := exists_verQry_eq hS hin
    exact ⟨k, hk, by rw [hk]; exact h i hi⟩

/-- **A valid output is accepted** with certainty. -/
theorem copyVerifier_accepts_of_vertsOut {y : ι → Bool} {S : Finset W} (h : T.VertsOut H y S) :
    (T.copyVerifier H).accepts y S = true := by
  obtain ⟨C, hC, hP, rfl⟩ := h
  exact (T.copyVerifier_accepts_iff H y _).2 ⟨card_verts_le hC, C, hC, subset_refl _, hP⟩

/-- **The verifier rejects every output on an input without a copy of `H`.** -/
theorem copyVerifier_rejects {y : ι → Bool} (hy : copies H (T.graph y) = ∅) (S : Finset W) :
    (T.copyVerifier H).accepts y S = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, C, hC, -, hP⟩ := (T.copyVerifier_accepts_iff H y S).1 h
  have h' : answer H (T.graph y) = true := (answer_graph y).2 ⟨C, hC, hP⟩
  rw [answer_eq_true_iff_nonempty, hy] at h'
  exact not_nonempty_empty h'

end Host

namespace Extra

namespace Host

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty ι]
  (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density)

/-- **Completeness**, in the form of the hypothesis `hcomplete` of `theorem_4_1` for the
labelled positive law `ν = posMix`, read by `fun Cy => Cy.2`, with the success relation
`VertsOut`. -/
theorem copyVerifier_complete [Nonempty (T.Copy H)] :
    ∀ y : (posMix T H hE Fc q).Supp, ∀ o, T.VertsOut H (y : T.Copy H × (ι → Bool)).2 o →
      (T.copyVerifier H).accepts (y : T.Copy H × (ι → Bool)).2 o = true :=
  fun _ _ hy => T.copyVerifier_accepts_of_vertsOut H hy

/-- **Soundness**, in the form of the hypothesis `hsound` of `theorem_4_1` for the negative law
`μ = negDist`, read by the identity. -/
theorem copyVerifier_sound :
    ∀ x : (negDist T H hE Fc q).Supp, ∀ o, (T.copyVerifier H).accepts (x : ι → Bool) o = false :=
  fun x o => T.copyVerifier_rejects H ((mass_pos_negDist_iff T H hE Fc q x.1).1 x.2).1 o

end Host

end Extra

empty_family Host.copyVerifier_complete Host.copyVerifier_sound

end QuantumQueryProblems.FourCycle.Subgraph
