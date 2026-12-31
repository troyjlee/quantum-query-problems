import QuantumQueryProblems.FourCycle.Subgraph.Masks

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the complete host

The second instance of the abstract host of `Subgraph.Host` (Decision S-D2 of
`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, the instance named in S8): the **complete host**
`complete n` on the vertex set `Fin n`, whose slots are the pairs of distinct vertices
`Plain.OffDiag n = {e : Sym2 (Fin n) // ¬ e.IsDiag}`, each slot joining its two vertices. It has
`n` vertices, stars of `n − 1` slots and `n(n − 1)/2` slots, within the fields of `Host` (at most
`2n` vertices, stars of at most `n` slots, at most `n²` slots). This module is shared: A2 of
`four-cycle/BLOCK_TRANSFER_PLAN.md` uses it now, and S8 is to reuse it for
`interpolation_lower`.

* `complete_top`: the full host graph is `⊤` on `Fin n`, so the copies of a pattern **without
  isolated vertices** in the host are its labellings into `Fin n` up to automorphism (a copy is
  counted by its image edge set, which for such a pattern determines the image vertex set; with
  an isolated vertex, two labellings can have the same image edges and different image vertices
  without an automorphism relating them), and `card_slotCopies_complete_bounds` gives
  `n^v ≤ 2^v v! M` and `M ≤ n^v` for a pattern without isolated vertices and `n ≥ 2v` (from S0's
  `copies_top_bounds`); in particular there is a copy (`nonempty_copy_complete`).
* `adjRead_complete_graph`: the graph of an input `x` is read by the library's adjacency read on
  `Sym2 (Fin n)` as `x` padded with zeros on the diagonal (`Plain.offIdx`).
* `xorComputes_complete`: a decider for `answer H` on **all** graphs on `Fin n`, read through
  `adjRead`, restricts (`QAlg.restrictIdx` along `Plain.offIdx`) to a decider with the same
  query count and error on the host's promised inputs `(complete n).Promised H`. The complete
  host is the general-graph model itself, so no padding of the vertex set is needed.
-/

open QuantumQueryComplexity
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Finset Lower

namespace Host

/-- A star of the complete host has at most `n` slots: a slot at `w` is determined by its other
endpoint. -/
private theorem card_star_complete_le (n : ℕ) (w : Fin n) :
    (univ.filter fun i : Plain.OffDiag n => w ∈ i.1).card ≤ n := by
  classical
  calc (univ.filter fun i : Plain.OffDiag n => w ∈ i.1).card
      ≤ (univ : Finset (Fin n)).card := by
        refine card_le_card_of_injOn (fun i => if h : w ∈ i.1 then Sym2.Mem.other h else w)
          (fun _ _ => mem_coe.2 (mem_univ _)) fun i hi j hj hij => ?_
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        simp only [hi, hj, dite_true] at hij
        exact Subtype.ext ((Sym2.other_spec hi).symm.trans (hij ▸ Sym2.other_spec hj))
    _ = n := by simp

/-- The complete host has at most `n²` slots. -/
private theorem card_offDiag_le (n : ℕ) : Fintype.card (Plain.OffDiag n) ≤ n ^ 2 := by
  classical
  calc Fintype.card (Plain.OffDiag n) ≤ Fintype.card (Fin n × Fin n) :=
        Fintype.card_le_of_injective (fun i => i.1.out) fun i j h =>
          Subtype.ext (by rw [← Quot.out_eq i.1, ← Quot.out_eq j.1]; exact congrArg _ h)
    _ = n ^ 2 := by simp [sq]

/-- **The complete host** on `Fin n`: slots the pairs of distinct vertices, each joining its two
vertices. -/
def complete (n : ℕ) : Host (Plain.OffDiag n) (Fin n) n where
  ends := Subtype.val
  ends_injective := Subtype.val_injective
  not_isDiag i := i.2
  card_vert_le := by simp only [Fintype.card_fin]; omega
  card_star_le := card_star_complete_le n
  card_slot_le := card_offDiag_le n

theorem complete_ends (n : ℕ) (i : Plain.OffDiag n) : (complete n).ends i = i.1 := rfl

/-- **The full complete host graph is `⊤`.** -/
theorem complete_top (n : ℕ) : (complete n).top = ⊤ := by
  ext a b
  rw [top_adj, SimpleGraph.top_adj]
  constructor
  · rintro ⟨i, hi⟩
    have h := i.2
    rw [← complete_ends, hi, Sym2.mk_isDiag_iff] at h
    exact h
  · intro hab
    exact ⟨⟨s(a, b), by rw [Sym2.mk_isDiag_iff]; exact hab⟩, rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The copies of `H` in the complete host are the copies of `H` in `⊤` on `Fin n`. -/
theorem card_slotCopies_complete (n : ℕ) :
    ((complete n).slotCopies H).card = (copies H (⊤ : SimpleGraph (Fin n))).card := by
  rw [card_slotCopies, complete_top]

/-- **The number of copies in the complete host**: for `H` without isolated vertices on `v`
vertices and `n ≥ 2v`, `n^v ≤ 2^v v! M` and `M ≤ n^v`. -/
theorem card_slotCopies_complete_bounds (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        ((complete n).slotCopies H).card ∧
      ((complete n).slotCopies H).card ≤ n ^ Fintype.card V := by
  rw [card_slotCopies_complete]
  exact copies_top_bounds hH hn

/-- In the same range the complete host has a copy of `H`. -/
theorem nonempty_copy_complete (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) : Nonempty ((complete n).Copy H) := by
  have h := (card_slotCopies_complete_bounds hH hn).1
  have hpos : 0 < n ^ Fintype.card V := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have : Fintype.card V = 0 := by omega
      simp [this]
    · exact pow_pos hn0 _
  obtain ⟨C, hC⟩ := card_pos.1 (Nat.pos_of_mul_pos_left (hpos.trans_le h))
  exact ⟨⟨C, hC⟩⟩

/-- **The adjacency read of a host graph**: the library's read on `Sym2 (Fin n)` of the graph of
an input `x` is `x` padded with zeros on the diagonal. -/
theorem adjRead_complete_graph {n : ℕ} (x : Plain.OffDiag n → Bool) :
    adjRead ((complete n).graph x) = padRead Plain.offIdx x := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : a = b
    · subst hab
      have : s(a, a).IsDiag := Sym2.mk_isDiag_iff.2 rfl
      simp only [adjRead, padRead, Plain.offIdx, this, dite_true, SimpleGraph.mem_edgeSet,
        SimpleGraph.irrefl, decide_false]
    · have hd : ¬ s(a, b).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact hab
      simp only [adjRead, padRead, Plain.offIdx, hd, dite_false,
        SimpleGraph.mem_edgeSet, graph_adj, complete_ends]
      by_cases hx : x ⟨s(a, b), hd⟩ = true
      · simp only [hx, decide_eq_true_eq]
        exact ⟨⟨s(a, b), hd⟩, hx, rfl⟩
      · simp only [hx, decide_eq_false_iff_not, not_exists, not_and]
        intro i hi hie
        exact hx (by rw [← show i = ⟨s(a, b), hd⟩ from Subtype.ext hie]; exact hi)

/-- **A graph decider is a promised host decider.** An algorithm deciding `answer H` with error
at most `ε` on every graph on `Fin n`, read through the library's adjacency read, decides it,
restricted to the slots of the complete host (`QAlg.restrictIdx` along `Plain.offIdx`; a diagonal
pair is a known zero), with the same query count and error on the host's promised inputs. -/
theorem xorComputes_complete {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {A : QAlg (Sym2 (Fin n)) Bool Bool X} {t : ℕ} {ε : ℝ}
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin n) => adjRead G)
      (fun G => answer H G) ε) :
    XorComputesWithErrorOn (A.restrictIdx Plain.offIdx) t
      (fun x : (complete n).Promised H => x.1)
      (fun x => answer H ((complete n).graph x.1)) ε :=
  Lower.xorComputes_restrictIdx A Plain.offIdx t hA fun x =>
    ⟨(complete n).graph x.1, adjRead_complete_graph x.1, rfl⟩

end Host

end QuantumQueryProblems.FourCycle.Subgraph
