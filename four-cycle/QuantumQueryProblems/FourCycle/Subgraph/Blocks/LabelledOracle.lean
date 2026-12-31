import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Labels
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Oracle
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Seeded

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: the labelled oracle

Milestone B3 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the label count of
`Blocks.Labels` compiled into one bounded-error query algorithm, by `seeded_cost` of
`Blocks.Seeded`. This is the transfer for **any** block of a connected pattern, not only one of
maximum edge count, at the price of a constant factor in the query count.

**The constants** (the plan's section 3). For a block on `b` vertices, `trials b = 4 b^b`,
`rounds b = ⌊log₂(6 · trials b)⌋ + 1` and `overhead b = 688 · rounds b · trials b`; these are
`seedTrials`, `seedRounds` and `seedOverhead` of `Seeded` at `M = b^b`
(`overhead_eq_seedOverhead`).

**The labelled gadget is local** (`Layout.localConstruction_selectBranch`). For a labelling
`ρ : Fin n → I` and an embedding `f : Fin n × V ↪ Fin N`, the labelled gadget
`L.selectBranch b G ρ` placed on `Fin N` along `f` is a local construction: an address
`s(f p, f q)` between two root tags reads the address `s(p.1, q.1)` of `G`, since the common root
`core b` lies on every branch (`Layout.root_on`), so both endpoints are kept whatever the labels;
every other address inside the range reads a constant bit, that of `L.selectBranch b ⊥ ρ`; and an
address with an endpoint outside the range reads `0`. The address map and the mask depend on `ρ`
and `f` but not on `G`.

**The instantiation** (`labelled_cost`). The seeds are the labellings `Ω = (Fin n → I)`, a
nonempty finite type, and `M = |I|^{|I|}`. The predicate of the seed `ρ` is `answer H` of the
placed labelled gadget of `G`; by B1's simulation (`LocalConstruction.mem_xorQueryCounts`) every
`t`-query XOR decider for `answer H` on `Fin N` is a `t`-query XOR decider for it. It need not
compute `answer B` for that particular seed. On a negative input every seed predicate is `false`
(`Layout.label_backward`, through `arbitrary_block_transfer`), and on a positive input at least a
`1/|I|^{|I|}` fraction of the seed predicates are `true` (`Layout.label_count`), stated with
`Nat.card`;
`seeded_cost` casts it to a real fraction once the seed space is known to be nonempty. Hence, for
a connected `H` on `|V|` vertices, a `NoCut` block copy `e : B.Copy H` (`IsBlock e`) of a
nontrivial `B` on `|I|` vertices and `n |V| ≤ N`, `Cost H N t → Cost B n (overhead |I| · t)`.
The deterministic theorem `exact_cost` of `Blocks.Oracle`, for a block of maximum edge count,
keeps the query count without this overhead.

**The connected case of `FiniteTransfer`** (`connected_finite_transfer`). The plan's
`FiniteTransfer B H` reads `BlockIn B H → ∀ n N t, 1 ≤ n → n |V| ≤ N → Cost H N t →
Cost B n (overhead |I| · t)`, with `BlockIn B H = 3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e, IsBlock e`.
The theorem writes `BlockIn` out for a historical reason: B3 was done before the parallel B2
track, which defines `BlockIn` (in `Blocks.Existence`), was merged into this branch. B2 has since
been merged, and B4b reads the theorem through the definition: `finiteTransfer_of_connected` in
`Blocks.AnyBlock` is `H.Connected → FiniteTransfer B H`, proved by this theorem, and
`finiteTransfer` there is `FiniteTransfer B H` for every finite `H`, connected or not. The
hypothesis `1 ≤ n` is not used here.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped SimpleGraph

/-! ## The constants -/

/-- **The number of trials** for a block on `b` vertices, `4 b^b`. -/
def trials (b : ℕ) : ℕ := 4 * b ^ b

/-- **The number of amplification rounds** for a block on `b` vertices,
`⌊log₂(6 · trials b)⌋ + 1`. -/
def rounds (b : ℕ) : ℕ := Nat.log2 (6 * trials b) + 1

/-- **The overhead** for a block on `b` vertices, `688 · rounds b · trials b`. -/
def overhead (b : ℕ) : ℕ := 688 * rounds b * trials b

/-- The overhead is the seeded overhead at `M = b^b`. -/
theorem overhead_eq_seedOverhead (b : ℕ) : overhead b = seedOverhead (b ^ b) := rfl

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {n N : ℕ}

/-! ## The placed labelled gadget -/

namespace Layout

variable [DecidableEq V] (L : Layout B H) (b : I)

/-- One address of the placed labelled gadget is a constant or one address of the input. -/
private lemma exists_bit_selectBranch (f : Fin n × V ↪ Fin N) (ρ : Fin n → I)
    (e : Sym2 (Fin N)) :
    ∃ (o : Option (Sym2 (Fin n))) (m : Bool), ∀ G : SimpleGraph (Fin n),
      adjRead ((L.selectBranch b G ρ).map f) e = xor m (padRead (fun _ => o) (adjRead G) e) := by
  classical
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : (∃ p, f p = i) ∧ ∃ q, f q = j
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hij
      by_cases hr : p.2 = L.core b ∧ q.2 = L.core b
      · -- Two root tags: both are on every branch, so the bit is the input's.
        refine ⟨some s(p.1, q.1), false, fun G => ?_⟩
        rw [Bool.eq_iff_iff, adjRead_map_apply]
        simp [padRead, selectBranch, attach, hr.1, hr.2, adjRead_eq_true_iff, L.root_on b]
      · refine ⟨none,
          adjRead ((L.selectBranch b (⊥ : SimpleGraph (Fin n)) ρ).map f) s(f p, f q),
          fun G => ?_⟩
        simp only [padRead, Bool.xor_false]
        rw [Bool.eq_iff_iff, adjRead_map_apply, adjRead_map_apply]
        simp only [selectBranch, attach, ← and_assoc, hr, false_and, false_or]
    · refine ⟨none, false, fun G => ?_⟩
      simp only [padRead, Bool.xor_false]
      rcases not_and_or.mp hij with hi | hj
      · exact adjRead_map_of_not_mem_range _ f (fun ⟨p, hp⟩ => hi ⟨p, hp⟩) j
      · rw [Sym2.eq_swap]
        exact adjRead_map_of_not_mem_range _ f (fun ⟨q, hq⟩ => hj ⟨q, hq⟩) i

/-- **The placed labelled gadget is a local construction**: for a labelling `ρ` and an embedding
`f : Fin n × V ↪ Fin N`, every address of `(L.selectBranch b G ρ).map f` is a constant or one
address of `G`, with the address map and the mask fixed before `G`. -/
theorem localConstruction_selectBranch (f : Fin n × V ↪ Fin N) (ρ : Fin n → I) :
    LocalConstruction (fun G : SimpleGraph (Fin n) => (L.selectBranch b G ρ).map f) := by
  choose φ m hφ using fun e => L.exists_bit_selectBranch b f ρ e
  exact ⟨fun e => φ e, m, fun G e => hφ e G⟩

end Layout

/-! ## The labelled transfer of budgets -/

/-- **Budgets transfer from `H` to any block, with a constant overhead.** For a connected `H`
on `|V|` vertices, a nontrivial `NoCut` graph `B` on `|I|` vertices with a block copy
`e : B.Copy H` and `n |V| ≤ N`: if `t` XOR queries compute `answer H` on all graphs on `Fin N`
with error at most `1/3`, then `overhead |I| · t` XOR queries compute `answer B` on all graphs
on `Fin n` with error at most `1/3`. -/
theorem labelled_cost [Fintype V] [Fintype I] [Nontrivial I] {t : ℕ}
    (hc : H.Connected) (hb : NoCut B) (e : B.Copy H) (he : IsBlock e)
    (hn : n * Fintype.card V ≤ N) (ht : Cost H N t) :
    Cost B n (overhead (Fintype.card I) * t) := by
  classical
  obtain ⟨L, b, hL⟩ := arbitrary_block_transfer (X := Fin n) hc hb e he
  obtain ⟨f⟩ : Nonempty (Fin n × V ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hn)
  have hans : ∀ (G : SimpleGraph (Fin n)) (ρ : Fin n → I),
      answer H ((L.selectBranch b G ρ).map f) = true ↔ H ⊑ L.selectBranch b G ρ := by
    intro G ρ
    rw [answer_map (exists_adj_of_isContained hc ⟨e⟩) f, answer_eq_true_iff]
  rw [overhead_eq_seedOverhead]
  refine seeded_cost (Ω := Fin n → I) (f := answer B)
    (g := fun ρ G => answer H ((L.selectBranch b G ρ).map f))
    (M := Fintype.card I ^ Fintype.card I) (Nat.one_le_pow _ _ Fintype.card_pos) ?_ ?_ ?_
  · -- Every seed: the simulation of B1 along the placed labelled gadget.
    intro ρ
    exact (L.localConstruction_selectBranch b f ρ).mem_xorQueryCounts (fun _ => rfl) ht
  · -- Negative inputs: every labelling is sound.
    intro G hG ρ
    rw [← Bool.not_eq_true, hans]
    intro h
    have hB := (answer_eq_true_iff B G).mpr ((hL G).1 ρ h)
    rw [hG] at hB
    exact Bool.false_ne_true hB
  · -- Positive inputs: the label count.
    intro G hG
    have h := (hL G).2 ((answer_eq_true_iff B G).mp hG)
    rw [Nat.card_eq_fintype_card (α := I)] at h
    refine h.trans_eq ?_
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ρ => (hans G ρ).symm)

/-- **The connected case of `FiniteTransfer`**, with `BlockIn B H` written out as
`3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e` (the definition of the plan's section 3,
from the B2 track, merged after B3; `finiteTransfer_of_connected` in `Blocks.AnyBlock` is this
theorem in `FiniteTransfer` form). -/
theorem connected_finite_transfer [Fintype V] [Fintype I] (hc : H.Connected) :
    (3 ≤ Nat.card I ∧ NoCut B ∧ ∃ e : B.Copy H, IsBlock e) →
      ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * Fintype.card V ≤ N →
        Cost H N t → Cost B n (overhead (Fintype.card I) * t) := by
  rintro ⟨hI, hb, e, he⟩ n N t _ hn ht
  have : Nontrivial I := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    omega
  exact labelled_cost hc hb e he hn ht

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
