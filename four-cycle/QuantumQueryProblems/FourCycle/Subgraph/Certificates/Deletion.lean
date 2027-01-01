import QuantumQueryProblems.FourCycle.Basic
import QuantumQueryComplexity.Quantum.Records.Domination
import Mathlib.Combinatorics.SimpleGraph.Girth

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Bipartite graphs of large girth with many edges

G3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7) and `high-girth-certificates.tex`
(p. 3, "A density maximization that enforces (1)"): for every `g` and `L` there is a bipartite
graph of girth at least `g` with at least `L` times as many edges as vertices
(`exists_bipGraph_girth`). The proof is the deletion method of the note.

* **The random graph.** The slots of `K_{s,s}` are the pairs `Fin s × Fin s`, a graph is an input
  `x : Fin s × Fin s → Bool` read as `bipGraph x` (sides `Fin s ⊕ Fin s`, no edge inside a side),
  and the law is the product law `bernMass ρ` of bias `ρ`. Its expected number of edges is
  `s²ρ` (`sum_bernMass_card_filter`).
* **Short cycles.** A closed sequence `c : Fin (ℓ + 3) → Fin s ⊕ Fin s` is present in `x`
  (`SeqPresent x c`) when each vertex is adjacent in `bipGraph x` to the next one, the last to the
  first (indices are added in `Fin (ℓ + 3)`, so `k + 1` wraps around). An injective one has
  `ℓ + 3` distinct consecutive pairs, so if it is present for some input, it has at least `ℓ + 3`
  slots, `ℓ + 3 ≤ (seqSlots c).card` (`card_seqSlots`, a lower bound, which is all the probability
  bound needs), and it is present with probability at most `ρ^{ℓ+3}`
  (`sum_bernMass_seqPresent_le`). There are at most `(2s)^{ℓ+3}` sequences, so the expected number
  `E shortCount g x` of present injective sequences of the lengths `3, …, g + 2` is at most
  `∑_{ℓ < g} (2sρ)^{ℓ+3}` (`sum_bernMass_shortCount_le`).
* **Deletion.** `delete g x` sets to zero, for each present injective sequence of length below
  `g + 3`, the slot of its first pair `c 0, c 1` (`delSlots`). It removes at most `shortCount g x`
  edges (`card_filter_le_delete`), and `bipGraph (delete g x)` has no cycle of length below
  `g + 3` (`le_length_of_isCycle`): the vertices `w.getVert 0, …, w.getVert (ℓ + 2)` of a cycle `w`
  of length `ℓ + 3` form an injective sequence present in `x`, whose first slot is an edge of `w`
  and was deleted. A short cycle of `bipGraph x` is listed by `2(ℓ + 3)` sequences (a starting
  vertex and a direction), so counting sequences only overestimates the deletions.
* **Parameters.** At `k = 2L + g·2^{g+3} + 1`, `s = k^{2(g+3)}` and `ρ = k/s` (the note's density
  `s^{−1+1/(2g)}`, with `g + 3` for `g`), the expected number of edges is `sk` and the expected
  deletions are at most `∑_{ℓ<g} (2k)^{ℓ+3} ≤ g(2k)^{g+3} ≤ (k − 2L)s`, so some input keeps at
  least `2Ls = L·|V|` edges after deletion (`exists_le_of_sum_bernMass`: an average is at most
  the maximum).

The graph `bipGraph x` is bipartite with the sides as colours (`bipColoring`), and its edges are
the slots set to one (`card_edgeFinset_bipGraph`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity Finset

/-! ## Edges of `bipGraph` -/

section BipGraph

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **The adjacency of `bipGraph x` through slots**: `u ~ w` iff `{u, w}` is the edge of a slot
set to one. -/
theorem bipGraph_adj_iff_exists {x : α × β → Bool} {u w : α ⊕ β} :
    (bipGraph x).Adj u w ↔ ∃ i, crossEdge i = s(u, w) ∧ x i = true := by
  constructor
  · intro h
    rcases u with a | b <;> rcases w with a' | b'
    · exact absurd h (bipGraph_not_adj_inl_inl x a a')
    · exact ⟨(a, b'), rfl, h⟩
    · exact ⟨(a', b), Sym2.eq_swap, h⟩
    · exact absurd h (bipGraph_not_adj_inr_inr x b b')
  · rintro ⟨⟨a, b⟩, he, hx⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact hx

/-- If `{u, w}` is the edge of the slot `i`, then `u ~ w` in `bipGraph x` iff `x i`. -/
theorem bipGraph_adj_iff_of_crossEdge {x : α × β → Bool} {u w : α ⊕ β} {i : α × β}
    (hi : crossEdge i = s(u, w)) : (bipGraph x).Adj u w ↔ x i = true := by
  rw [bipGraph_adj_iff_exists]
  constructor
  · rintro ⟨j, hj, hx⟩
    rwa [crossEdge_injective (hj.trans hi.symm)] at hx
  · exact fun hx => ⟨i, hi, hx⟩

/-- **The edges of `bipGraph x` are the slots set to one.** -/
theorem card_edgeFinset_bipGraph (x : α × β → Bool) :
    (bipGraph x).edgeFinset.card = (univ.filter fun i => x i = true).card := by
  rw [← card_map ⟨crossEdge, crossEdge_injective⟩]
  congr 1
  ext e
  induction e using Sym2.ind with
  | h u w =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipGraph_adj_iff_exists, mem_map]
    simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, he, hx⟩ => ⟨i, hx, he⟩, fun ⟨i, hx, he⟩ => ⟨i, he, hx⟩⟩

/-- **`bipGraph x` is bipartite**, coloured by the side. -/
def bipColoring (x : α × β → Bool) : (bipGraph x).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun u => u.isRight) fun {u w} h => by
    rcases u with a | b <;> rcases w with a' | b' <;> simp_all

/-- Fewer slots, fewer edges. -/
theorem bipGraph_adj_mono {x y : α × β → Bool} (hxy : ∀ i, y i = true → x i = true)
    {u w : α ⊕ β} (h : (bipGraph y).Adj u w) : (bipGraph x).Adj u w := by
  obtain ⟨i, hi, hy⟩ := bipGraph_adj_iff_exists.1 h
  exact bipGraph_adj_iff_exists.2 ⟨i, hi, hxy i hy⟩

end BipGraph

/-! ## Averages under the product law -/

section Average

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **An average is at most the maximum**: some input does at least as well as the average. -/
theorem exists_le_of_sum_bernMass {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) : ∃ x, ∑ y, bernMass ρ y * f y ≤ f x := by
  obtain ⟨x, -, hx⟩ := exists_max_image univ f univ_nonempty
  refine ⟨x, ?_⟩
  calc ∑ y, bernMass ρ y * f y ≤ ∑ y, bernMass ρ y * f x :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx y (mem_univ y))
          (bernMass_nonneg hρ0 hρ1 y)
    _ = f x := by rw [← sum_mul, sum_bernMass, one_mul]

/-- **The expected number of slots set to one** is `|ι| ρ`. -/
theorem sum_bernMass_card_filter (ρ : ℝ) :
    ∑ x : ι → Bool, bernMass ρ x * ((univ.filter fun i => x i = true).card : ℝ)
      = Fintype.card ι * ρ := by
  have h1 : ∀ i : ι, ∑ x : ι → Bool, (if x i = true then bernMass ρ x else 0) = ρ := by
    intro i
    have := sum_bernMass_eq_pow_card ρ {i} (fun x => x i = true) fun x => by simp
    rwa [card_singleton, pow_one] at this
  calc ∑ x : ι → Bool, bernMass ρ x * ((univ.filter fun i => x i = true).card : ℝ)
      = ∑ x : ι → Bool, ∑ i, (if x i = true then bernMass ρ x else 0) := by
        refine sum_congr rfl fun x _ => ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = ∑ i, ∑ x : ι → Bool, (if x i = true then bernMass ρ x else 0) := sum_comm
    _ = ∑ _i : ι, ρ := sum_congr rfl fun i _ => h1 i
    _ = Fintype.card ι * ρ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Average

/-! ## Closed sequences -/

section Sequences

variable {s : ℕ}

/-- **A closed sequence present in `x`**: each of the `ℓ + 3` vertices `c k` is adjacent in
`bipGraph x` to `c (k + 1)`, where `k + 1` is taken in `Fin (ℓ + 3)` (the last vertex to the
first). -/
def SeqPresent (x : Fin s × Fin s → Bool) {ℓ : ℕ} (c : Fin (ℓ + 3) → Fin s ⊕ Fin s) : Prop :=
  ∀ k : Fin (ℓ + 3), (bipGraph x).Adj (c k) (c (k + 1))

instance (x : Fin s × Fin s → Bool) (ℓ : ℕ) :
    DecidablePred (SeqPresent x (ℓ := ℓ)) := fun c => by
  unfold SeqPresent; infer_instance

/-- The slots of the consecutive pairs of `c`. -/
def seqSlots {ℓ : ℕ} (c : Fin (ℓ + 3) → Fin s ⊕ Fin s) : Finset (Fin s × Fin s) :=
  univ.filter fun i => ∃ k : Fin (ℓ + 3), crossEdge i = s(c k, c (k + 1))

/-- A present sequence has all its slots set to one. -/
theorem present_of_seqPresent {x : Fin s × Fin s → Bool} {ℓ : ℕ}
    {c : Fin (ℓ + 3) → Fin s ⊕ Fin s} (h : SeqPresent x c) : ∀ i ∈ seqSlots c, x i = true := by
  intro i hi
  obtain ⟨k, hk⟩ := (mem_filter.1 hi).2
  exact (bipGraph_adj_iff_of_crossEdge hk).1 (h k)

/-- **The consecutive pairs of an injective closed sequence are distinct**: two equal pairs are
equal in order (so the indices agree) or reversed, which forces `2 = 0` in `Fin (ℓ + 3)`. -/
theorem seq_pair_injective {ℓ : ℕ} {c : Fin (ℓ + 3) → Fin s ⊕ Fin s}
    (hc : Function.Injective c) :
    Function.Injective fun k : Fin (ℓ + 3) => s(c k, c (k + 1)) := by
  intro k j h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hc h1
  · have e1 : k = j + 1 := hc h1
    have e2 : k + 1 = j := hc h2
    have h3 : k + (1 + 1) = k + 0 := by rw [add_zero, ← add_assoc, e2, ← e1]
    have h4 : ((1 + 1 : Fin (ℓ + 3)) : ℕ) = ((0 : Fin (ℓ + 3)) : ℕ) :=
      congrArg Fin.val (add_left_cancel h3)
    rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega), Fin.val_zero,
      Nat.mod_eq_of_lt (by omega)] at h4
    omega

/-- **An injective sequence that is present for some input has at least `ℓ + 3` slots**:
`ℓ + 3 ≤ (seqSlots c).card`. -/
theorem card_seqSlots {x : Fin s × Fin s → Bool} {ℓ : ℕ} {c : Fin (ℓ + 3) → Fin s ⊕ Fin s}
    (hc : Function.Injective c) (h : SeqPresent x c) : ℓ + 3 ≤ (seqSlots c).card := by
  choose f hf using fun k => bipGraph_adj_iff_exists.1 (h k)
  have hinj : Function.Injective f := fun k j hkj =>
    seq_pair_injective hc ((hf k).1.symm.trans (by rw [hkj]; exact (hf j).1))
  calc ℓ + 3 = (univ.image f).card := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ (seqSlots c).card := card_le_card fun i hi => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 hi
        exact mem_filter.2 ⟨mem_univ _, k, (hf k).1⟩

/-- **A fixed injective sequence is present with probability at most `ρ^{ℓ+3}`.** -/
theorem sum_bernMass_seqPresent_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ℓ : ℕ}
    {c : Fin (ℓ + 3) → Fin s ⊕ Fin s} (hc : Function.Injective c) :
    ∑ x : Fin s × Fin s → Bool, (if SeqPresent x c then bernMass ρ x else 0) ≤ ρ ^ (ℓ + 3) := by
  by_cases hex : ∃ x₀, SeqPresent x₀ c
  · obtain ⟨x₀, h₀⟩ := hex
    calc ∑ x : Fin s × Fin s → Bool, (if SeqPresent x c then bernMass ρ x else 0)
        ≤ ∑ x : Fin s × Fin s → Bool,
            (if (∀ i ∈ seqSlots c, x i = true) then bernMass ρ x else 0) := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : SeqPresent x c
          · rw [ite_eq_left hx, ite_eq_left (present_of_seqPresent hx)]
          · rw [ite_eq_right hx]
            split_ifs
            · exact bernMass_nonneg hρ0 hρ1 x
            · exact le_rfl
      _ = ρ ^ (seqSlots c).card := sum_bernMass_eq_pow_card ρ _ _ fun _ => Iff.rfl
      _ ≤ ρ ^ (ℓ + 3) := pow_le_pow_of_le_one hρ0 hρ1 (card_seqSlots hc h₀)
  · push Not at hex
    rw [sum_eq_zero fun x _ => ite_eq_right (hex x)]
    positivity

variable (s)

/-- The injective closed sequences of `ℓ + 3` vertices of `K_{s,s}`. -/
def cycSeqs (ℓ : ℕ) : Finset (Fin (ℓ + 3) → Fin s ⊕ Fin s) := univ.filter Function.Injective

variable {s}

theorem card_cycSeqs_le (ℓ : ℕ) : (cycSeqs s ℓ).card ≤ (2 * s) ^ (ℓ + 3) := by
  calc (cycSeqs s ℓ).card ≤ (univ : Finset (Fin (ℓ + 3) → Fin s ⊕ Fin s)).card :=
        card_filter_le _ _
    _ = (2 * s) ^ (ℓ + 3) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_sum]
        simp only [Fintype.card_fin, two_mul]

/-- **The number of present short sequences**: the injective closed sequences of the lengths
`3, …, g + 2` present in `x`. -/
def shortCount (g : ℕ) (x : Fin s × Fin s → Bool) : ℕ :=
  ∑ ℓ ∈ range g, ((cycSeqs s ℓ).filter (SeqPresent x)).card

/-- **The expected number of present short sequences** is at most `∑_{ℓ<g} (2sρ)^{ℓ+3}`. -/
theorem sum_bernMass_shortCount_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (g : ℕ) :
    ∑ x : Fin s × Fin s → Bool, bernMass ρ x * (shortCount g x : ℝ)
      ≤ ∑ ℓ ∈ range g, (2 * (s : ℝ) * ρ) ^ (ℓ + 3) := by
  calc ∑ x : Fin s × Fin s → Bool, bernMass ρ x * (shortCount g x : ℝ)
      = ∑ ℓ ∈ range g, ∑ c ∈ cycSeqs s ℓ,
          ∑ x : Fin s × Fin s → Bool, (if SeqPresent x c then bernMass ρ x else 0) := by
        simp only [shortCount, card_filter, Nat.cast_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ℓ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ ℓ ∈ range g, ∑ _c ∈ cycSeqs s ℓ, ρ ^ (ℓ + 3) :=
        sum_le_sum fun ℓ _ => sum_le_sum fun c hc =>
          sum_bernMass_seqPresent_le hρ0 hρ1 (mem_filter.1 hc).2
    _ ≤ ∑ ℓ ∈ range g, (2 * (s : ℝ) * ρ) ^ (ℓ + 3) := by
        refine sum_le_sum fun ℓ _ => ?_
        rw [sum_const, nsmul_eq_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cycSeqs_le ℓ)
          (pow_nonneg hρ0 _)

end Sequences

/-! ## Deleting the short cycles -/

section Deletion

variable {s : ℕ}

/-- **The deleted slots**: the slot of the first pair `c 0, c 1` of every injective closed
sequence of length `ℓ + 3`, `ℓ < g`, present in `x`. -/
def delSlots (g : ℕ) (x : Fin s × Fin s → Bool) : Finset (Fin s × Fin s) :=
  (range g).biUnion fun ℓ => ((cycSeqs s ℓ).filter (SeqPresent x)).biUnion fun c =>
    univ.filter fun i => crossEdge i = s(c 0, c 1)

/-- **`x` with the short cycles broken**: the deleted slots set to zero. -/
def delete (g : ℕ) (x : Fin s × Fin s → Bool) : Fin s × Fin s → Bool :=
  fun i => x i && decide (i ∉ delSlots g x)

theorem delete_le {g : ℕ} {x : Fin s × Fin s → Bool} {i : Fin s × Fin s}
    (h : delete g x i = true) : x i = true := by
  simp only [delete, Bool.and_eq_true] at h
  exact h.1

theorem card_delSlots_le (g : ℕ) (x : Fin s × Fin s → Bool) :
    (delSlots g x).card ≤ shortCount g x := by
  refine (card_biUnion_le).trans (sum_le_sum fun ℓ _ => (card_biUnion_le).trans ?_)
  calc ∑ c ∈ (cycSeqs s ℓ).filter (SeqPresent x),
        (univ.filter fun i => crossEdge i = s(c 0, c 1)).card
      ≤ ∑ _c ∈ (cycSeqs s ℓ).filter (SeqPresent x), 1 :=
        sum_le_sum fun c _ => card_le_one.2 fun i hi j hj =>
          crossEdge_injective ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    _ = ((cycSeqs s ℓ).filter (SeqPresent x)).card := by rw [card_eq_sum_ones]

/-- **Deletion removes at most `shortCount g x` edges.** -/
theorem card_filter_le_delete (g : ℕ) (x : Fin s × Fin s → Bool) :
    (univ.filter fun i => x i = true).card
      ≤ (univ.filter fun i => delete g x i = true).card + shortCount g x := by
  calc (univ.filter fun i => x i = true).card
      ≤ ((univ.filter fun i => delete g x i = true) ∪ delSlots g x).card := by
        refine card_le_card fun i hi => ?_
        rw [mem_union, mem_filter]
        by_cases hd : i ∈ delSlots g x
        · exact Or.inr hd
        · refine Or.inl ⟨mem_univ _, ?_⟩
          simp only [delete, (mem_filter.1 hi).2, hd, not_false_eq_true, decide_true,
            Bool.and_self]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left (card_delSlots_le g x) _)

/-- **No short cycle survives**: every cycle of `bipGraph (delete g x)` has length at least
`g + 3`. The vertices of a cycle of length `ℓ + 3 < g + 3` form an injective closed sequence
present in `x`; the slot of its first pair is an edge of the cycle, and it was deleted. -/
theorem le_length_of_isCycle (g : ℕ) (x : Fin s × Fin s → Bool) {a : Fin s ⊕ Fin s}
    (w : (bipGraph (delete g x)).Walk a a) (hw : w.IsCycle) : g + 3 ≤ w.length := by
  by_contra hlt
  push Not at hlt
  have h3 := hw.three_le_length
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, w.length = ℓ + 3 := ⟨w.length - 3, by omega⟩
  set c : Fin (ℓ + 3) → Fin s ⊕ Fin s := fun k => w.getVert k with hc
  have hnext : ∀ k : Fin (ℓ + 3), w.getVert ((k + 1 : Fin (ℓ + 3)) : ℕ) = w.getVert (k + 1) := by
    intro k
    rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
    rcases Nat.lt_or_ge ((k : ℕ) + 1) (ℓ + 3) with hk | hk
    · rw [Nat.mod_eq_of_lt hk]
    · have hk' : (k : ℕ) + 1 = ℓ + 3 := by omega
      rw [hk', Nat.mod_self, w.getVert_zero, ← hℓ, w.getVert_length]
  have hadj : ∀ k : Fin (ℓ + 3), (bipGraph (delete g x)).Adj (c k) (c (k + 1)) := by
    intro k
    have h := w.adj_getVert_succ (show (k : ℕ) < w.length by omega)
    simpa only [hc, hnext k] using h
  have hinj : Function.Injective c := fun k j hkj =>
    Fin.ext (hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hkj)
  have hpres : SeqPresent x c := fun k => bipGraph_adj_mono (fun _ => delete_le) (hadj k)
  obtain ⟨i, hi, hxi⟩ := bipGraph_adj_iff_exists.1 (hadj 0)
  have hdel : i ∈ delSlots g x := by
    refine mem_biUnion.2 ⟨ℓ, mem_range.2 (by omega), mem_biUnion.2 ⟨c,
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hinj⟩, hpres⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
    rw [hi, zero_add]
  simp [delete, hdel] at hxi

/-- **`bipGraph (delete g x)` has girth at least `g + 3`.** -/
theorem le_egirth_delete (g : ℕ) (x : Fin s × Fin s → Bool) :
    ((g + 3 : ℕ) : ℕ∞) ≤ (bipGraph (delete g x)).egirth :=
  SimpleGraph.le_egirth.2 fun _ w hw => by exact_mod_cast le_length_of_isCycle g x w hw

end Deletion

/-! ## The graph -/

/-- **A bipartite graph of girth at least `g` with at least `L` edges per vertex**: there are
`s > 0` and `x : Fin s × Fin s → Bool` such that `bipGraph x` (on the `2s` vertices
`Fin s ⊕ Fin s`, bipartite by `bipColoring`) has girth at least `g` and at least `L · 2s` edges. -/
theorem exists_bipGraph_girth (g L : ℕ) :
    ∃ (s : ℕ) (x : Fin s × Fin s → Bool), 0 < s ∧ (g : ℕ∞) ≤ (bipGraph x).egirth ∧
      L * (2 * s) ≤ (bipGraph x).edgeFinset.card := by
  obtain ⟨G, hG⟩ : ∃ G, G = g + 3 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * L + g * 2 ^ G + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = k ^ (2 * G) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hs0 : 0 < s := hs ▸ Nat.pow_pos hk1
  have hks : k ≤ s := hs ▸ Nat.le_self_pow (by omega) k
  have hkG : k ^ G ≤ s := hs ▸ Nat.pow_le_pow_right hk1 (by omega)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = k / s := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ by positivity
  have hρ1 : ρ ≤ 1 := hρ ▸ (div_le_one hsR).2 (by exact_mod_cast hks)
  have h2s : 2 * (s : ℝ) * ρ = 2 * k := by rw [hρ]; field_simp
  -- The expected number of edges minus the expected number of deletions.
  have hEf : (s : ℝ) * k - ∑ ℓ ∈ range g, (2 * (k : ℝ)) ^ (ℓ + 3)
      ≤ ∑ x : Fin s × Fin s → Bool, bernMass ρ x *
          (((univ.filter fun i => x i = true).card : ℝ) - shortCount g x) := by
    have h1 := sum_bernMass_card_filter (ι := Fin s × Fin s) ρ
    have h2 := sum_bernMass_shortCount_le (s := s) hρ0 hρ1 g
    rw [h2s] at h2
    have hcard : (Fintype.card (Fin s × Fin s) : ℝ) * ρ = s * k := by
      rw [Fintype.card_prod, Fintype.card_fin, hρ]; push_cast; field_simp
    rw [hcard] at h1
    simp only [mul_sub, sum_sub_distrib, h1]
    linarith
  obtain ⟨x, hx⟩ := exists_le_of_sum_bernMass hρ0 hρ1
    fun x : Fin s × Fin s → Bool => ((univ.filter fun i => x i = true).card : ℝ) - shortCount g x
  refine ⟨s, delete g x, hs0, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast (show g ≤ g + 3 by omega)) (le_egirth_delete g x)
  · rw [card_edgeFinset_bipGraph]
    have hdel : ((univ.filter fun i => x i = true).card : ℝ)
        ≤ ((univ.filter fun i => delete g x i = true).card : ℝ) + shortCount g x := by
      exact_mod_cast card_filter_le_delete g x
    -- The deletions are few.
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hsum : ∑ ℓ ∈ range g, (2 * (k : ℝ)) ^ (ℓ + 3) ≤ g * (2 * (k : ℝ)) ^ G := by
      calc ∑ ℓ ∈ range g, (2 * (k : ℝ)) ^ (ℓ + 3) ≤ ∑ _ℓ ∈ range g, (2 * (k : ℝ)) ^ G :=
            sum_le_sum fun ℓ hℓ => pow_le_pow_right₀ (by linarith)
              (by rw [mem_range] at hℓ; omega)
        _ = g * (2 * (k : ℝ)) ^ G := by rw [sum_const, card_range, nsmul_eq_mul]
    have hkL : (k : ℝ) = 2 * L + g * 2 ^ G + 1 := by rw [hk]; push_cast; ring
    have hkG' : (k : ℝ) ^ G ≤ s := by exact_mod_cast hkG
    have hgk : (g : ℝ) * (2 * (k : ℝ)) ^ G ≤ g * 2 ^ G * s := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hkG' (by positivity)
    have hmain : (L : ℝ) * (2 * s) + g * 2 ^ G * s ≤ s * k := by
      rw [hkL]
      nlinarith
    have : (L : ℝ) * (2 * s) ≤ ((univ.filter fun i => delete g x i = true).card : ℝ) := by
      linarith
    exact_mod_cast this

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
