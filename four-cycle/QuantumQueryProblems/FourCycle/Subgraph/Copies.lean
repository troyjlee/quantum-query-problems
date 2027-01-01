import QuantumQueryProblems.FourCycle.Subgraph.Patterns

/-!
# Subgraph detection: copies in particular graphs

Milestone S0 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`: the checks of section 2.5 of the plan
and the copy counts in the hosts.

* **Four-cycles** (`C₄ = cycleGraph 4`): the copies are the four-cycles of the four-cycle library,
  `copies (cycleGraph 4) G = fourCycles G`; hence `answer (cycleGraph 4) G = fourCycleAnswer G`
  (on any vertex type) and `PromisedCopies (cycleGraph 4) a b = PromisedBip a b`.
* **Complete bipartite patterns**: for nonempty `α` and `β`, a labelling of `K_{α,β}` in
  `K_{γ,δ}` keeps the sides or swaps them, so there are `(γ)_α (δ)_β + (δ)_α (γ)_β` labellings
  (falling factorials of the sizes, `card_labelings_completeBipartite`). With
  `autCard K23 = 12`: `K₂,₃` has one copy in itself, six in `K₃,₃` (three for each placement of
  its 2-side) and `2·C(n,2)·C(n,3)` in `K_{n,n}`; it has none in a graph without edges.
* **Hosts**: for `H` without isolated vertices on `v` vertices and `n ≥ 2v`, the number of copies
  of `H` in the complete host `⊤` on `Fin n` lies between `n^v/(2^v v!)` and `n^v`
  (`copies_top_bounds`), and, for bipartite `H`, in the square bipartite host `K_{n,n}` between
  `n^v/(2^v v!)` and `2^v n^v` (`copies_square_bounds`). `K_{n,n}` is `bipGraph` of the all-ones
  input (`bipGraph_true`), the graph without edges that of the all-zeros input (`bipGraph_false`).
* **Promised inputs**: for every bipartite `H` without isolated vertices and public parts of sizes
  at least `v`, there is a promised input with exactly one copy (`exists_promised_yes`); for every
  `H` with an edge, the input without edges is a promised input with none
  (`exists_promised_no`).
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open scoped SimpleGraph

namespace QuantumQueryProblems.FourCycle.Subgraph

open Lower Plain

/-! ## Four-cycles -/

section FourCycle

variable {U : Type} {G : SimpleGraph U}

private theorem cycleGraph_four_adj (u w : Fin 4) : (SimpleGraph.cycleGraph 4).Adj u w ↔
    (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1) ∨
      (u = 2 ∧ w = 3) ∨ (u = 3 ∧ w = 2) ∨ (u = 3 ∧ w = 0) ∨ (u = 0 ∧ w = 3) := by
  revert u w
  decide

/-- A labelling of `C₄` traces a four-cycle. -/
theorem isFourCycle_of_labeling {f : Fin 4 ↪ U}
    (hf : ∀ u w, (SimpleGraph.cycleGraph 4).Adj u w → G.Adj (f u) (f w)) :
    IsFourCycle G (f 0) (f 1) (f 2) (f 3) :=
  ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
    f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
    hf 0 1 (by decide), hf 1 2 (by decide), hf 2 3 (by decide), hf 3 0 (by decide)⟩

/-- A four-cycle is traced by a labelling of `C₄`. -/
theorem exists_labeling_of_isFourCycle {a b c d : U} (h : IsFourCycle G a b c d) :
    ∃ f : Fin 4 ↪ U, (∀ u w, (SimpleGraph.cycleGraph 4).Adj u w → G.Adj (f u) (f w)) ∧
      f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ := h
  refine ⟨⟨![a, b, c, d], fun i j hij => ?_⟩, fun u w huw => ?_, rfl, rfl, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · rcases (cycleGraph_four_adj u w).1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1.symm
    · exact h2
    · exact h2.symm
    · exact h3
    · exact h3.symm
    · exact h4
    · exact h4.symm

/-- **`C₄` detection is four-cycle detection**, on any vertex type. -/
theorem answer_cycleGraph_four (G : SimpleGraph U) :
    answer (SimpleGraph.cycleGraph 4) G = fourCycleAnswer G := by
  rw [Bool.eq_iff_iff, answer_eq_true_iff, fourCycleAnswer_eq_true_iff,
    isContained_iff_exists_labeling]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, _, _, _, isFourCycle_of_labeling hf⟩
  · rintro ⟨a, b, c, d, h⟩
    obtain ⟨f, hf, -⟩ := exists_labeling_of_isFourCycle h
    exact ⟨f, hf⟩

theorem copyOf_cycleGraph_four [DecidableEq U] (f : Fin 4 ↪ U) :
    copyOf (SimpleGraph.cycleGraph 4) f = cycleEdges (f 0) (f 1) (f 2) (f 3) := by
  rw [copyOf_eq, show (SimpleGraph.cycleGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
    by decide]
  simp [cycleEdges]

/-- **The copies of `C₄` are the four-cycles** (both are the edge sets `{ab, bc, cd, da}` of the
labelled four-cycles). -/
theorem copies_cycleGraph_four [Fintype U] [DecidableEq U] [DecidableRel G.Adj] :
    copies (SimpleGraph.cycleGraph 4) G = fourCycles G := by
  ext C
  rw [mem_copies, fourCycles, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(f 0, f 1, f 2, f 3), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isFourCycle_of_labeling (mem_labelings.1 hf)⟩, (copyOf_cycleGraph_four f).symm⟩
  · rintro ⟨⟨a, b, c, d⟩, ht, rfl⟩
    obtain ⟨f, hf, rfl, rfl, rfl, rfl⟩ := exists_labeling_of_isFourCycle (Finset.mem_filter.1 ht).2
    exact ⟨f, mem_labelings.2 hf, copyOf_cycleGraph_four f⟩

/-- **The `C₄` promise is the promise of the four-cycle endpoints.** -/
theorem promisedCopies_cycleGraph_four (a b : ℕ) :
    PromisedCopies (SimpleGraph.cycleGraph 4) a b = PromisedBip a b := by
  unfold PromisedCopies PromisedBip
  simp only [copies_cycleGraph_four]

end FourCycle

/-! ## Complete bipartite patterns -/

section CompleteBipartite

variable {α β γ δ : Type}

theorem completeBipartite_adj_iff {v w : γ ⊕ δ} :
    (completeBipartiteGraph γ δ).Adj v w ↔ v.isLeft ≠ w.isLeft := by
  rcases v with c | d <;> rcases w with c' | d' <;> simp

/-- **The two orientations**: when both sides of `K_{α,β}` are nonempty, a labelling of `K_{α,β}`
in `K_{γ,δ}` sends all of one side of `K_{α,β}` to one side of `K_{γ,δ}` and the other side to the
other. The conclusion is stated for pairs `a`, `b`, so it says nothing when `β` is empty (and then
the side `α` may be split). -/
theorem labeling_sides [Nonempty α] {f : α ⊕ β ↪ γ ⊕ δ}
    (hf : ∀ u w, (completeBipartiteGraph α β).Adj u w →
      (completeBipartiteGraph γ δ).Adj (f u) (f w)) :
    ∀ a b, (f (.inl a)).isLeft = (f (.inl (Classical.arbitrary α))).isLeft ∧
      (f (.inr b)).isLeft = !(f (.inl (Classical.arbitrary α))).isLeft := by
  have hab : ∀ a b, (f (.inl a)).isLeft ≠ (f (.inr b)).isLeft := fun a b =>
    completeBipartite_adj_iff.1 (hf _ _ (by simp))
  intro a b
  have h1 := hab a b
  have h2 := hab (Classical.arbitrary α) b
  constructor
  · revert h1 h2
    cases (f (.inl a)).isLeft <;> cases (f (.inr b)).isLeft <;>
      cases (f (.inl (Classical.arbitrary α))).isLeft <;> simp
  · revert h2
    cases (f (.inr b)).isLeft <;> cases (f (.inl (Classical.arbitrary α))).isLeft <;> simp

/-- Side-preserving maps are labellings. -/
theorem sumMap_adj (g₁ : α ↪ γ) (g₂ : β ↪ δ) (u w : α ⊕ β)
    (h : (completeBipartiteGraph α β).Adj u w) :
    (completeBipartiteGraph γ δ).Adj (Function.Embedding.sumMap g₁ g₂ u)
      (Function.Embedding.sumMap g₁ g₂ w) := by
  rw [completeBipartite_adj_iff] at h ⊢
  simpa using h

/-- The side-swapping map built from `g₁ : α ↪ δ` and `g₂ : β ↪ γ`. -/
def swapMap (g₁ : α ↪ δ) (g₂ : β ↪ γ) : α ⊕ β ↪ γ ⊕ δ :=
  (Function.Embedding.sumMap g₁ g₂).trans (Equiv.sumComm δ γ).toEmbedding

@[simp] theorem swapMap_inl (g₁ : α ↪ δ) (g₂ : β ↪ γ) (a : α) :
    swapMap g₁ g₂ (.inl a) = .inr (g₁ a) := rfl

@[simp] theorem swapMap_inr (g₁ : α ↪ δ) (g₂ : β ↪ γ) (b : β) :
    swapMap g₁ g₂ (.inr b) = .inl (g₂ b) := rfl

/-- Side-swapping maps are labellings. -/
theorem swapMap_adj (g₁ : α ↪ δ) (g₂ : β ↪ γ) (u w : α ⊕ β)
    (h : (completeBipartiteGraph α β).Adj u w) :
    (completeBipartiteGraph γ δ).Adj (swapMap g₁ g₂ u) (swapMap g₁ g₂ w) := by
  rcases u with a | b <;> rcases w with a' | b' <;> simp_all

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The side-preserving labellings are the maps `sumMap g₁ g₂`. -/
private theorem card_keep [Nonempty α] [Nonempty β] :
    ((labelings (completeBipartiteGraph α β) (completeBipartiteGraph γ δ)).filter
      fun f => (f (.inl (Classical.arbitrary α))).isLeft = true).card =
      (Fintype.card γ).descFactorial (Fintype.card α) *
        (Fintype.card δ).descFactorial (Fintype.card β) := by
  classical
  rw [← Fintype.card_embedding_eq, ← Fintype.card_embedding_eq, ← Fintype.card_prod,
    ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun p => Function.Embedding.sumMap p.1 p.2) (fun p _ => ?_)
    (fun p _ q _ h => ?_) (fun f hf => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_labelings.2 (sumMap_adj p.1 p.2), rfl⟩
  · have h1 : ∀ a, p.1 a = q.1 a := fun a => by
      simpa using DFunLike.congr_fun h (.inl a)
    have h2 : ∀ b, p.2 b = q.2 b := fun b => by
      simpa using DFunLike.congr_fun h (.inr b)
    exact Prod.ext (DFunLike.ext _ _ h1) (DFunLike.ext _ _ h2)
  · rw [Finset.mem_coe, Finset.mem_filter] at hf
    obtain ⟨hfl, hf0⟩ := hf
    have hs := labeling_sides (mem_labelings.1 hfl)
    rw [hf0] at hs
    have hl : ∀ a, ∃ c, f (.inl a) = .inl c := fun a =>
      Sum.isLeft_iff.1 ((hs a (Classical.arbitrary β)).1)
    have hr : ∀ b, ∃ d, f (.inr b) = .inr d := fun b =>
      Sum.isRight_iff.1 (by simpa using (hs (Classical.arbitrary α) b).2)
    choose g₁ hg₁ using hl
    choose g₂ hg₂ using hr
    refine ⟨(⟨g₁, fun a a' h => ?_⟩, ⟨g₂, fun b b' h => ?_⟩), Finset.mem_coe.2 (Finset.mem_univ _),
      ?_⟩
    · have := f.injective ((hg₁ a).trans ((congrArg Sum.inl h).trans (hg₁ a').symm))
      simpa using this
    · have := f.injective ((hg₂ b).trans ((congrArg Sum.inr h).trans (hg₂ b').symm))
      simpa using this
    · ext x
      rcases x with a | b
      · rw [hg₁]
        rfl
      · rw [hg₂]
        rfl

/-- The side-swapping labellings are the maps `swapMap g₁ g₂`. -/
private theorem card_swap [Nonempty α] [Nonempty β] :
    ((labelings (completeBipartiteGraph α β) (completeBipartiteGraph γ δ)).filter
      fun f => ¬ (f (.inl (Classical.arbitrary α))).isLeft = true).card =
      (Fintype.card δ).descFactorial (Fintype.card α) *
        (Fintype.card γ).descFactorial (Fintype.card β) := by
  classical
  rw [← Fintype.card_embedding_eq, ← Fintype.card_embedding_eq, ← Fintype.card_prod,
    ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun p => swapMap p.1 p.2) (fun p _ => ?_)
    (fun p _ q _ h => ?_) (fun f hf => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_labelings.2 (swapMap_adj p.1 p.2), by simp⟩
  · have h1 : ∀ a, p.1 a = q.1 a := fun a => by
      simpa using DFunLike.congr_fun h (.inl a)
    have h2 : ∀ b, p.2 b = q.2 b := fun b => by
      simpa using DFunLike.congr_fun h (.inr b)
    exact Prod.ext (DFunLike.ext _ _ h1) (DFunLike.ext _ _ h2)
  · rw [Finset.mem_coe, Finset.mem_filter] at hf
    obtain ⟨hfl, hf0⟩ := hf
    have hs := labeling_sides (mem_labelings.1 hfl)
    rw [Bool.not_eq_true] at hf0
    rw [hf0] at hs
    have hl : ∀ a, ∃ d, f (.inl a) = .inr d := fun a =>
      Sum.isRight_iff.1 (by simpa using (hs a (Classical.arbitrary β)).1)
    have hr : ∀ b, ∃ c, f (.inr b) = .inl c := fun b =>
      Sum.isLeft_iff.1 (by simpa using (hs (Classical.arbitrary α) b).2)
    choose g₁ hg₁ using hl
    choose g₂ hg₂ using hr
    refine ⟨(⟨g₁, fun a a' h => ?_⟩, ⟨g₂, fun b b' h => ?_⟩), Finset.mem_coe.2 (Finset.mem_univ _),
      ?_⟩
    · have := f.injective ((hg₁ a).trans ((congrArg Sum.inr h).trans (hg₁ a').symm))
      simpa using this
    · have := f.injective ((hg₂ b).trans ((congrArg Sum.inl h).trans (hg₂ b').symm))
      simpa using this
    · ext x
      rcases x with a | b
      · rw [hg₁]
        rfl
      · rw [hg₂]
        rfl

/-- **Labellings of a complete bipartite pattern in a complete bipartite graph** (both sides of
the pattern nonempty): the side-preserving and the side-swapping injections. -/
theorem card_labelings_completeBipartite [Nonempty α] [Nonempty β] :
    (labelings (completeBipartiteGraph α β) (completeBipartiteGraph γ δ)).card =
      (Fintype.card γ).descFactorial (Fintype.card α) *
          (Fintype.card δ).descFactorial (Fintype.card β) +
        (Fintype.card δ).descFactorial (Fintype.card α) *
          (Fintype.card γ).descFactorial (Fintype.card β) := by
  rw [← card_keep, ← card_swap, Finset.card_filter_add_card_filter_not]

/-- `K₂,₃` has no isolated vertex. -/
theorem noIsolated_K23 : ∀ u, ∃ w, K23.Adj u w := by decide

/-- `K₂,₃` has `2!·3! = 12` automorphisms. -/
theorem autCard_K23 : autCard K23 = 12 := by
  rw [autCard, card_labelings_completeBipartite]
  simp [Nat.descFactorial]

/-- **Copies of `K₂,₃` in a complete bipartite graph**, through `#labelings = #copies · 12`. -/
theorem card_copies_K23_mul :
    (copies K23 (completeBipartiteGraph γ δ)).card * 12 =
      (Fintype.card γ).descFactorial 2 * (Fintype.card δ).descFactorial 3 +
        (Fintype.card δ).descFactorial 2 * (Fintype.card γ).descFactorial 3 := by
  rw [← autCard_K23, ← card_labelings_eq noIsolated_K23, card_labelings_completeBipartite]
  simp

/-- `K₂,₃` has exactly one copy in itself. -/
theorem card_copies_K23_K23 : (copies K23 K23).card = 1 := card_copies_self

/-- `K₂,₃` has six copies in `K₃,₃`: three for each placement of its 2-side. -/
theorem card_copies_K23_K33 : (copies K23 K33).card = 6 := by
  change (copies K23 (completeBipartiteGraph (Fin 3) (Fin 3))).card = 6
  have h := card_copies_K23_mul (γ := Fin 3) (δ := Fin 3)
  have e2 : (3 : ℕ).descFactorial 2 = 6 := by decide
  have e3 : (3 : ℕ).descFactorial 3 = 6 := by decide
  rw [Fintype.card_fin, e2, e3] at h
  omega

/-- `K₂,₃` has `2·C(n,2)·C(n,3)` copies in `K_{n,n}`. -/
theorem card_copies_K23_square (n : ℕ) :
    (copies K23 (completeBipartiteGraph (Fin n) (Fin n))).card =
      2 * n.choose 2 * n.choose 3 := by
  have h := card_copies_K23_mul (γ := Fin n) (δ := Fin n)
  simp only [Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose] at h
  norm_num [Nat.factorial] at h
  linarith

end CompleteBipartite

/-! ## Graphs without edges and the bipartite hosts -/

section Empty

variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}

/-- A pattern with an edge has no copy in a graph without edges. -/
theorem copies_eq_empty_of_forall_not_adj {u w : V} (huw : H.Adj u w)
    (hG : ∀ x y, ¬ G.Adj x y) : copies H G = ∅ := by
  rw [← answer_eq_false_iff, Bool.eq_false_iff, Ne, answer_eq_true_iff,
    isContained_iff_exists_labeling]
  rintro ⟨f, hf⟩
  exact hG _ _ (hf u w huw)

/-- `K₂,₃` has no copy in a graph without edges. -/
theorem copies_K23_bot : copies K23 (⊥ : SimpleGraph U) = ∅ :=
  copies_eq_empty_of_forall_not_adj (u := .inl 0) (w := .inr 0) (by decide) fun _ _ h => h

end Empty

theorem bipGraph_true (α β : Type) :
    bipGraph (fun _ : α × β => true) = completeBipartiteGraph α β := by
  ext u w
  rcases u with a | b <;> rcases w with a' | b' <;> simp

theorem bipGraph_false (α β : Type) : bipGraph (fun _ : α × β => false) = ⊥ := by
  ext u w
  rcases u with a | b <;> rcases w with a' | b' <;> simp

/-! ## Copies in the hosts -/

section Hosts

variable {V : Type} [Fintype V] {H : SimpleGraph V}

/-- `n^v ≤ 2^v (n + 1 − v)^v` for `n ≥ 2v`. -/
private theorem pow_le_two_pow_mul {n v : ℕ} (hn : 2 * v ≤ n) :
    n ^ v ≤ 2 ^ v * (n + 1 - v) ^ v := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) v

/-- From labellings to copies: `#labelings ≤ v! · #copies`. -/
private theorem card_labelings_le {U : Type} [Fintype U] {G : SimpleGraph U}
    (hH : ∀ u, ∃ w, H.Adj u w) :
    (labelings H G).card ≤ (Fintype.card V).factorial * (copies H G).card := by
  rw [card_labelings_eq hH, mul_comm]
  exact Nat.mul_le_mul_right _ autCard_le_factorial

/-- The labellings in the complete host are all the injections. -/
theorem card_labelings_top (n : ℕ) :
    (labelings H (⊤ : SimpleGraph (Fin n))).card = n.descFactorial (Fintype.card V) := by
  classical
  have : labelings H (⊤ : SimpleGraph (Fin n)) = Finset.univ := by
    ext f
    simp only [mem_labelings, Finset.mem_univ, iff_true]
    intro u w huw
    exact (SimpleGraph.top_adj _ _).2 (f.injective.ne (H.ne_of_adj huw))
  rw [this, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]

/-- **Copies in the complete host**: for `H` without isolated vertices on `v` vertices and
`n ≥ 2v`, `n^v ≤ 2^v v! M` and `M ≤ n^v`, where `M` is the number of copies of `H` in `⊤` on
`Fin n`. -/
theorem copies_top_bounds (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ} (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        (copies H (⊤ : SimpleGraph (Fin n))).card ∧
      (copies H (⊤ : SimpleGraph (Fin n))).card ≤ n ^ Fintype.card V := by
  constructor
  · calc n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (n + 1 - Fintype.card V) ^ Fintype.card V :=
          pow_le_two_pow_mul hn
      _ ≤ 2 ^ Fintype.card V * n.descFactorial (Fintype.card V) :=
          Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n _)
      _ = 2 ^ Fintype.card V * (labelings H (⊤ : SimpleGraph (Fin n))).card := by
          rw [card_labelings_top]
      _ ≤ 2 ^ Fintype.card V * ((Fintype.card V).factorial *
            (copies H (⊤ : SimpleGraph (Fin n))).card) :=
          Nat.mul_le_mul_left _ (card_labelings_le hH)
      _ = _ := by ring
  · calc (copies H (⊤ : SimpleGraph (Fin n))).card ≤ (labelings H ⊤).card := card_copies_le
      _ = n.descFactorial (Fintype.card V) := card_labelings_top n
      _ ≤ n ^ Fintype.card V := Nat.descFactorial_le_pow n _

omit [Fintype V] in
/-- The side-respecting embedding built from a 2-colouring: colour `false` to the left, colour
`true` to the right. -/
def sideEmb {γ δ : Type} (c : V → Bool) (g₁ : {u // c u = false} ↪ γ)
    (g₂ : {u // c u = true} ↪ δ) : V ↪ γ ⊕ δ where
  toFun u := if h : c u = true then .inr (g₂ ⟨u, h⟩) else .inl (g₁ ⟨u, by simpa using h⟩)
  inj' u u' huu' := by
    by_cases h : c u = true <;> by_cases h' : c u' = true <;> simp only [h, h', dite_true,
      dite_false, Bool.false_eq_true, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at huu'
    · exact congrArg Subtype.val (g₂.injective huu')
    · exact congrArg Subtype.val (g₁.injective huu')

omit [Fintype V] in
theorem sideEmb_apply {γ δ : Type} (c : V → Bool) (g₁ : {u // c u = false} ↪ γ)
    (g₂ : {u // c u = true} ↪ δ) (u : V) : sideEmb c g₁ g₂ u =
      if h : c u = true then .inr (g₂ ⟨u, h⟩) else .inl (g₁ ⟨u, by simpa using h⟩) := rfl

omit [Fintype V] in
theorem isLeft_sideEmb {γ δ : Type} (c : V → Bool) (g₁ : {u // c u = false} ↪ γ)
    (g₂ : {u // c u = true} ↪ δ) (u : V) : (sideEmb c g₁ g₂ u).isLeft = !c u := by
  rw [sideEmb_apply]
  by_cases h : c u = true <;> simp [h]

omit [Fintype V] in
/-- Side-respecting embeddings of a properly 2-coloured pattern are labellings in a complete
bipartite graph. -/
theorem sideEmb_adj {γ δ : Type} (c : H.Coloring Bool) (g₁ : {u // c u = false} ↪ γ)
    (g₂ : {u // c u = true} ↪ δ) (u w : V) (huw : H.Adj u w) :
    (completeBipartiteGraph γ δ).Adj (sideEmb c g₁ g₂ u) (sideEmb c g₁ g₂ w) := by
  rw [completeBipartite_adj_iff, isLeft_sideEmb, isLeft_sideEmb]
  have := c.valid huw
  revert this
  cases c u <;> cases c w <;> simp

/-- **Copies in the square bipartite host**: for `H` without isolated vertices on `v` vertices
with a proper 2-colouring and `n ≥ 2v`, `n^v ≤ 2^v v! M` and `M ≤ 2^v n^v`, where `M` is the
number of copies of `H` in `K_{n,n}`. -/
theorem copies_square_bounds (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) {n : ℕ}
    (hn : 2 * Fintype.card V ≤ n) :
    n ^ Fintype.card V ≤ 2 ^ Fintype.card V * (Fintype.card V).factorial *
        (copies H (completeBipartiteGraph (Fin n) (Fin n))).card ∧
      (copies H (completeBipartiteGraph (Fin n) (Fin n))).card ≤
        2 ^ Fintype.card V * n ^ Fintype.card V := by
  classical
  set v := Fintype.card V with hv
  set a := Fintype.card {u // c u = false}
  set b := Fintype.card {u // c u = true}
  have hab : a + b = v := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun u => c u = false)
    simp only [Bool.not_eq_false, Finset.card_univ] at h
    rw [hv, ← h, ← Fintype.card_subtype, ← Fintype.card_subtype]
  have hlow : n.descFactorial a * n.descFactorial b ≤
      (labelings H (completeBipartiteGraph (Fin n) (Fin n))).card := by
    have hcard : Fintype.card (({u // c u = false} ↪ Fin n) × ({u // c u = true} ↪ Fin n)) =
        n.descFactorial a * n.descFactorial b := by
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
        Fintype.card_fin]
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => sideEmb c p.1 p.2) (fun p _ => ?_)
      (fun p _ q _ h => ?_)
    · exact Finset.mem_coe.2 (mem_labelings.2 (sideEmb_adj c p.1 p.2))
    · have h1 : ∀ u : {u // c u = false}, p.1 u = q.1 u := fun u => by
        have := DFunLike.congr_fun h u.1
        simpa [sideEmb_apply, u.2] using this
      have h2 : ∀ u : {u // c u = true}, p.2 u = q.2 u := fun u => by
        have := DFunLike.congr_fun h u.1
        simpa [sideEmb_apply, u.2] using this
      exact Prod.ext (DFunLike.ext _ _ h1) (DFunLike.ext _ _ h2)
  constructor
  · have ha : (n + 1 - v) ^ a ≤ n.descFactorial a :=
      (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_sub_le_descFactorial n a)
    have hb : (n + 1 - v) ^ b ≤ n.descFactorial b :=
      (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_sub_le_descFactorial n b)
    calc n ^ v ≤ 2 ^ v * (n + 1 - v) ^ v := pow_le_two_pow_mul hn
      _ = 2 ^ v * ((n + 1 - v) ^ a * (n + 1 - v) ^ b) := by rw [← pow_add, hab]
      _ ≤ 2 ^ v * (n.descFactorial a * n.descFactorial b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
      _ ≤ 2 ^ v * (labelings H (completeBipartiteGraph (Fin n) (Fin n))).card :=
          Nat.mul_le_mul_left _ hlow
      _ ≤ 2 ^ v * (v.factorial * (copies H (completeBipartiteGraph (Fin n) (Fin n))).card) :=
          Nat.mul_le_mul_left _ (card_labelings_le hH)
      _ = _ := by ring
  · calc (copies H (completeBipartiteGraph (Fin n) (Fin n))).card
        ≤ (labelings H (completeBipartiteGraph (Fin n) (Fin n))).card := card_copies_le
      _ ≤ Fintype.card (V ↪ Fin n ⊕ Fin n) := Finset.card_le_univ _
      _ = (2 * n).descFactorial v := by
          rw [Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, two_mul]
      _ ≤ (2 * n) ^ v := Nat.descFactorial_le_pow _ _
      _ = 2 ^ v * n ^ v := mul_pow 2 n v

end Hosts

/-! ## Promised inputs with one copy and with none -/

section Promised

variable {V : Type} [Fintype V] {H : SimpleGraph V}

/-- The cross-edge bits of a graph on `α ⊕ β`. -/
noncomputable def crossBits {α β : Type} (G : SimpleGraph (α ⊕ β)) : α × β → Bool := fun p => by
  classical exact decide (G.Adj (.inl p.1) (.inr p.2))

/-- A graph all of whose edges cross is the bipartite graph of its cross-edge bits. -/
theorem bipGraph_crossBits {α β : Type} (G : SimpleGraph (α ⊕ β))
    (hG : ∀ u w, G.Adj u w → u.isLeft ≠ w.isLeft) : bipGraph (crossBits G) = G := by
  ext u w
  rcases u with a | b <;> rcases w with a' | b'
  · simp only [bipGraph_not_adj_inl_inl, false_iff]
    exact fun h => hG _ _ h rfl
  · simp [crossBits]
  · simp only [bipGraph_adj_inr_inl, crossBits, decide_eq_true_eq]
    exact G.adj_comm _ _
  · simp only [bipGraph_not_adj_inr_inr, false_iff]
    exact fun h => hG _ _ h rfl

/-- **A promised input with no copy**: the graph without edges (for `H` with an edge). -/
theorem exists_promised_no {u w : V} (huw : H.Adj u w) (a b : ℕ) :
    ∃ x : PromisedCopies H a b, answer H (bipGraph x.1) = false := by
  have h : copies H (bipGraph (fun _ : Fin a × Fin b => false)) = ∅ := by
    rw [bipGraph_false]
    exact copies_eq_empty_of_forall_not_adj huw fun _ _ h => h
  exact ⟨⟨fun _ => false, by rw [h]; simp⟩, answer_eq_false_iff.2 h⟩

/-- **A promised input with exactly one copy**: `H` placed on the public parts by its 2-colouring
(for bipartite `H` without isolated vertices and parts of sizes at least `v`). -/
theorem exists_promised_yes (c : H.Coloring Bool) (hH : ∀ u, ∃ w, H.Adj u w) {a b : ℕ}
    (ha : Fintype.card V ≤ a) (hb : Fintype.card V ≤ b) :
    ∃ x : PromisedCopies H a b, answer H (bipGraph x.1) = true ∧
      (copies H (bipGraph x.1)).card = 1 := by
  classical
  let e₁ : V ↪ Fin a := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb ha)
  let e₂ : V ↪ Fin b := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hb)
  let ι : V ↪ Fin a ⊕ Fin b :=
    sideEmb c ((Function.Embedding.subtype _).trans e₁) ((Function.Embedding.subtype _).trans e₂)
  have hcross : ∀ x y, (H.map ι).Adj x y → x.isLeft ≠ y.isLeft := by
    intro x y hxy
    obtain ⟨u, w, huw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hxy
    rw [isLeft_sideEmb, isLeft_sideEmb]
    have := c.valid huw
    revert this
    cases c u <;> cases c w <;> simp
  have hG := bipGraph_crossBits (H.map ι) hcross
  have hcard : (copies H (bipGraph (crossBits (H.map ι)))).card = 1 := by
    rw [hG, card_copies_map hH, card_copies_self]
  refine ⟨⟨crossBits (H.map ι), hcard.le⟩, ?_, hcard⟩
  exact answer_eq_true_iff_nonempty.2 (Finset.card_pos.1 (by rw [hcard]; norm_num))

end Promised

end QuantumQueryProblems.FourCycle.Subgraph
