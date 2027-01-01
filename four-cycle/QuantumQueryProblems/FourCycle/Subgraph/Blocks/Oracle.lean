import QuantumQueryProblems.FourCycle.Subgraph.Basic
import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Attachment

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: exact queries

Milestone B1 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, first part: the deterministic graph
reduction of `Blocks.Attachment` turned into a query reduction at the same query count, from the
prototype `BlockQueries.lean` (in `../output/lean/`, outside Git), restated with S0's `answer` and
the shared adjacency read `Lower.adjRead` on `Sym2 (Fin N)`.

**A known mask** (`maskAlg`). XOR-ing a fixed string `m` into the oracle after each query runs an
algorithm on `m ⊕ a` (`xorState_maskAlg`, `xorSuccessProbOn_maskAlg`). This is the mask of the
Triangle library's `Triangle.Lower.Corollary12`, re-proved here with the same statements: the
`FourCycle` library imports no other problem library of this repository (it keeps its own
`Lower.adjRead` for the same reason).

**Local constructions** (`LocalConstruction`). A map `F` from graphs on `Fin n` to graphs on
`Fin N` is local when an address map `φ` and a mask `m`, fixed before the input, give every
adjacency bit of `F G` as `m e ⊕ G(φ e)`, or as the constant `m e` when `φ e = none`. Then
`(maskAlg A m).restrictIdx φ` runs on `G` exactly as `A` runs on `F G`, with the same output
probabilities after every number of queries `t`, including `t = 0`
(`LocalConstruction.exists_alg`); so every attainable XOR budget for `f` is one for `f ∘ F`
(`LocalConstruction.mem_xorQueryCounts`).

**The placed gadget** (`Layout.localConstruction_attach`). For an embedding
`f : Fin n × V ↪ Fin N`, the gadget `L.attach b G` placed on `Fin N` along `f`, with the vertices
outside the range of `f` isolated, is local: an address `s(f p, f q)` between two root tags reads
the address `s(p.1, q.1)` of `G`, every other address inside the range reads the constant bit of
the gadget's private branches (`L.attach b ⊥`), and an address with an endpoint outside the range
reads `0` (`adjRead_map_of_not_mem_range`). Diagonal addresses read `0` (`adjRead_diag`). By the
transfer and S0's `answer_map` (the pattern has no isolated vertex), the placed gadget answers
for `H` what `G` answers for `B` (`Layout.answer_attach_map`).

**The detector** (`maximum_block_detector`). For a connected `H` on `|V|` vertices, a nontrivial
`NoCut` block `B ⊑ H` with `MostEdges B H` and `n |V| ≤ N`, every `t`-query XOR algorithm whose
probability of outputting `answer H` is at least `σ` on every graph on `Fin N` gives a `t`-query
XOR algorithm whose probability of outputting `answer B` is at least `σ` on every graph on
`Fin n`. The success parameter `σ` is the prototype's; the prototype states success through the
Triangle library's relation `IsSubgraphDetectOut`, `o = true ↔ H ⊑ G`, which has the same success
probability as the Boolean answer (`xorSuccessProbOn_contains_eq`). In budgets:
**`Cost H N t`** says that `t` is an attainable XOR budget for computing `answer H` on all graphs
on `Fin N` with error at most `1/3` (the plan's section 3), and `exact_cost` gives
`Cost H N t → Cost B n t`.

**Finding** (`Layout.exists_copy_of_attach`, `maximum_block_finding`). A graph corollary, with no
quantum content: from a copy `a` of `H` in the gadget, keep only the edges of `G` that `a` uses
on the root layer; the gadget of that subgraph still contains `a`, so the transfer gives a copy of
`B` in `G` each of whose edges is a root-layer edge of `a`. This does not formalize a quantum
finder.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity Matrix
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped SimpleGraph

/-! ## A known mask on the oracle -/

section Mask

variable {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- **XOR-ing a known mask into the input.** `maskAlg A m` applies the XOR oracle of the fixed
string `m` after each query, so on input `a` it runs as `A` on `m ⊕ a` (`xorState_maskAlg`). -/
noncomputable def maskAlg (A : QAlg ι Bool O W) (m : ι → Bool) : QAlg ι Bool O W where
  init := A.init
  init_isQState := A.init_isQState
  step
    | 0 => A.step 0
    | t + 1 => A.step (t + 1) * xorOracleMat m
  step_unitary
    | 0 => A.step_unitary 0
    | _ + 1 => Submonoid.mul_mem _ (A.step_unitary _) (xorOracleMat_mem_unitaryGroup m)
  readout := A.readout

/-- Two XOR oracles in a row are the XOR oracle of the sum. -/
private lemma xorOracleMat_mulVec_mulVec (m a : ι → Bool) (ψ : QBasis ι Bool W → ℂ) :
    xorOracleMat m *ᵥ (xorOracleMat a *ᵥ ψ) = xorOracleMat (fun i => xor (m i) (a i)) *ᵥ ψ := by
  funext p
  rw [xorOracleMat_mulVec_apply, xorOracleMat_mulVec_apply, xorOracleMat_mulVec_apply]
  rcases p with ⟨_ | i, t, w⟩
  · rfl
  · cases t with
    | none => rfl
    | some b => simp

/-- **The masked state**: after `t` queries on input `a`, `maskAlg A m` is in the state of `A`
after `t` queries on input `m ⊕ a`. -/
lemma xorState_maskAlg [DecidableEq O] (A : QAlg ι Bool O W) (m a : ι → Bool) (t : ℕ) :
    xorState (maskAlg A m) a t = xorState A (fun i => xor (m i) (a i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [xorState_succ, xorState_succ, ih,
      show (maskAlg A m).step (t + 1) = A.step (t + 1) * xorOracleMat m from rfl,
      ← Matrix.mulVec_mulVec, xorOracleMat_mulVec_mulVec]

/-- **The masked success**: `maskAlg A m` succeeds on the read `read x` with the probability with
which `A` succeeds on `m ⊕ read x`, for every relation. -/
theorem xorSuccessProbOn_maskAlg [DecidableEq O] {X : Type} [Fintype X] (A : QAlg ι Bool O W)
    (m : ι → Bool) (t : ℕ) (read : X → ι → Bool) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn (maskAlg A m) t read Good x
      = xorSuccessProbOn A t (fun x i => xor (m i) (read x i)) Good x := by
  rw [xorSuccessProbOn, xorSuccessProbOn, xorState_maskAlg]
  rfl

end Mask

/-! ## Local graph constructions -/

section Local

variable {n N : ℕ}

/-- **A local graph construction**: an address map `φ` and a mask `m`, fixed before the input,
such that every adjacency bit of `F G` is `m e ⊕ G(φ e)`, or the constant `m e` when
`φ e = none`. -/
def LocalConstruction (F : SimpleGraph (Fin n) → SimpleGraph (Fin N)) : Prop :=
  ∃ (φ : Sym2 (Fin N) → Option (Sym2 (Fin n))) (m : Sym2 (Fin N) → Bool),
    ∀ (G : SimpleGraph (Fin n)) (e : Sym2 (Fin N)),
      adjRead (F G) e = xor (m e) (padRead φ (adjRead G) e)

/-- **The simulation of a local construction is exact.** One algorithm `D`, fixed before the
number of queries and the input, has on every `G` and after every number `t` of XOR queries the
output distribution of `A` on `F G`. -/
theorem LocalConstruction.exists_alg {F : SimpleGraph (Fin n) → SimpleGraph (Fin N)}
    (hF : LocalConstruction F) {O W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg (Sym2 (Fin N)) Bool O W) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool O (QBasis (Sym2 (Fin N)) Bool W),
      ∀ (t : ℕ) (G : SimpleGraph (Fin n)) (o : O),
        qProb D.readout (xorState D (adjRead G) t) o =
          qProb A.readout (xorState A (adjRead (F G)) t) o := by
  -- `goodProb_eq` asks for decidable equality on the basis, which it does not use.
  classical
  obtain ⟨φ, m, hφ⟩ := hF
  refine ⟨(maskAlg A m).restrictIdx φ, fun t G o => ?_⟩
  have h₁ := xorSuccessProbOn_restrictIdx (maskAlg A m) φ t (fun _ : Unit => adjRead G)
    (fun _ o' => o' = o) ()
  have h₂ := xorSuccessProbOn_maskAlg A m t (fun _ : Unit => padRead φ (adjRead G))
    (fun _ o' => o' = o) ()
  have hread : (fun i => xor (m i) (padRead φ (adjRead G) i)) = adjRead (F G) :=
    funext fun e => (hφ G e).symm
  rw [xorSuccessProbOn, xorSuccessProbOn, goodProb_eq, goodProb_eq] at h₁ h₂
  rw [h₁, h₂, hread]

/-- **Budgets transfer along a local construction**: if `f (F G) = g G` for every `G`, every
attainable XOR budget for `f` on the graphs on `Fin N` is one for `g` on the graphs on `Fin n`,
at the same error. -/
theorem LocalConstruction.mem_xorQueryCounts {F : SimpleGraph (Fin n) → SimpleGraph (Fin N)}
    (hF : LocalConstruction F) {O : Type} [DecidableEq O] {f : SimpleGraph (Fin N) → O}
    {g : SimpleGraph (Fin n) → O} (hfg : ∀ G, f (F G) = g G) {ε : ℝ} {t : ℕ}
    (ht : t ∈ XorQueryCounts adjRead f ε) : t ∈ XorQueryCounts adjRead g ε := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  obtain ⟨D, hD⟩ := hF.exists_alg A
  refine QuantumQueryComplexity.mem_xorQueryCounts (A := D) fun G => ?_
  rw [hD t G (g G), ← hfg G]
  exact hA (F G)

end Local

/-! ## Reading a placed graph -/

section Read

variable {N : ℕ}

theorem adjRead_eq_true_iff (G : SimpleGraph (Fin N)) (u v : Fin N) :
    adjRead G s(u, v) = true ↔ G.Adj u v := by
  unfold adjRead
  simp

/-- **Diagonal addresses read `0`.** -/
theorem adjRead_diag (G : SimpleGraph (Fin N)) (u : Fin N) : adjRead G s(u, u) = false := by
  rw [← Bool.not_eq_true, adjRead_eq_true_iff]
  exact G.loopless.irrefl u

/-- **Placement inside the range**: the address `s(f p, f q)` of a graph placed along `f` reads
the adjacency of `p` and `q`. -/
theorem adjRead_map_apply {X : Type} (G' : SimpleGraph X) (f : X ↪ Fin N) (p q : X) :
    adjRead (G'.map f) s(f p, f q) = true ↔ G'.Adj p q := by
  rw [adjRead_eq_true_iff, SimpleGraph.map_adj_apply]

/-- **Placement outside the range**: an address with an endpoint outside the range of `f`
reads `0`. -/
theorem adjRead_map_of_not_mem_range {X : Type} (G' : SimpleGraph X) (f : X ↪ Fin N)
    {i : Fin N} (hi : i ∉ Set.range f) (j : Fin N) : adjRead (G'.map f) s(i, j) = false := by
  rw [← Bool.not_eq_true, adjRead_eq_true_iff, SimpleGraph.map_adj']
  rintro ⟨-, a, -, -, ha, -⟩
  exact hi ⟨a, ha⟩

end Read

/-! ## The placed gadget -/

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I} {n N : ℕ}

/-- In a connected graph on a nontrivial vertex type every vertex has a neighbour. -/
theorem exists_adj_of_connected [Nontrivial V] (hc : H.Connected) (v : V) : ∃ u, H.Adj v u := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hc.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- A connected pattern containing a nontrivial `B` has no isolated vertex. -/
theorem exists_adj_of_isContained [Nontrivial I] (hc : H.Connected) (ex : B ⊑ H) (v : V) :
    ∃ u, H.Adj v u := by
  obtain ⟨a⟩ := ex
  have : Nontrivial V := a.injective.nontrivial
  exact exists_adj_of_connected hc v

namespace Layout

variable [DecidableEq V] (L : Layout B H) (b : I)

/-- One address of the placed gadget is a constant or one address of the input. -/
private lemma exists_bit (f : Fin n × V ↪ Fin N) (e : Sym2 (Fin N)) :
    ∃ (o : Option (Sym2 (Fin n))) (m : Bool), ∀ G : SimpleGraph (Fin n),
      adjRead ((L.attach b G).map f) e = xor m (padRead (fun _ => o) (adjRead G) e) := by
  classical
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : (∃ p, f p = i) ∧ ∃ q, f q = j
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hij
      by_cases hr : p.2 = L.core b ∧ q.2 = L.core b
      · refine ⟨some s(p.1, q.1), false, fun G => ?_⟩
        rw [Bool.eq_iff_iff, adjRead_map_apply]
        simp [padRead, attach, hr.1, hr.2, adjRead_eq_true_iff]
      · refine ⟨none, adjRead ((L.attach b (⊥ : SimpleGraph (Fin n))).map f) s(f p, f q),
          fun G => ?_⟩
        simp only [padRead, Bool.xor_false]
        rw [Bool.eq_iff_iff, adjRead_map_apply, adjRead_map_apply]
        simp only [attach, ← and_assoc, hr, false_and, false_or]
    · refine ⟨none, false, fun G => ?_⟩
      simp only [padRead, Bool.xor_false]
      rcases not_and_or.mp hij with hi | hj
      · exact adjRead_map_of_not_mem_range _ f (fun ⟨p, hp⟩ => hi ⟨p, hp⟩) j
      · rw [Sym2.eq_swap]
        exact adjRead_map_of_not_mem_range _ f (fun ⟨q, hq⟩ => hj ⟨q, hq⟩) i

/-- **The placed gadget is a local construction**: for an embedding `f : Fin n × V ↪ Fin N`,
every address of `(L.attach b G).map f` is a constant or one address of `G`, with the address map
and the mask fixed before `G`. -/
theorem localConstruction_attach (f : Fin n × V ↪ Fin N) :
    LocalConstruction (fun G : SimpleGraph (Fin n) => (L.attach b G).map f) := by
  choose φ m hφ using fun e => L.exists_bit b f e
  exact ⟨fun e => φ e, m, fun G e => hφ e G⟩

/-- **The placed gadget answers for `H` what the input answers for `B`.** -/
theorem answer_attach_map [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (ex : B ⊑ H) (hf : L.Exposed b) {X U : Type} (f : X × V ↪ U) (G : SimpleGraph X) :
    answer H ((L.attach b G).map f) = answer B G := by
  rw [answer_map (exists_adj_of_isContained hc ex) f, Bool.eq_iff_iff, answer_eq_true_iff,
    answer_eq_true_iff]
  exact L.transfer b G hc hb hf

end Layout

/-! ## The detector -/

open Classical in
/-- **Containment as a relation.** Success for the relation `o = true ↔ H ⊑ G` (the Triangle
library's `IsSubgraphDetectOut`, which the prototype uses) is success for the Boolean answer on
the same graph input; this is the plan package's `success_eq`. -/
theorem xorSuccessProbOn_contains_eq {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph V) (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (G : SimpleGraph (Fin N)) :
    xorSuccessProbOn A t adjRead (fun F (o : Bool) => (o = true ↔ H ⊑ F)) G =
      qProb A.readout (xorState A (adjRead G) t) (answer H G) := by
  rw [xorSuccessProbOn, ← goodProb_eq, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (A.readout x = true ↔ H ⊑ G) ↔ A.readout x = answer H G := by
    rw [Bool.eq_iff_iff (a := A.readout x) (b := answer H G), answer_eq_true_iff]
  by_cases hx : A.readout x = answer H G
  · rw [ite_eq_left (h.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt h.mp hx), ite_eq_right hx]

/-- **The exact block detector.** For a connected `H` on `|V|` vertices, a nontrivial `NoCut`
block `B ⊑ H` of maximum edge count and `n |V| ≤ N`, every `t`-query XOR algorithm that outputs
`answer H` with probability at least `σ` on every graph on `Fin N` gives a `t`-query XOR
algorithm that outputs `answer B` with probability at least `σ` on every graph on `Fin n`. -/
theorem maximum_block_detector [Fintype V] [Nontrivial I]
    (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H)
    (hn : n * Fintype.card V ≤ N)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ) (σ : ℝ)
    (hA : ∀ G : SimpleGraph (Fin N),
      σ ≤ qProb A.readout (xorState A (adjRead G) t) (answer H G)) :
    ∃ D : QAlg (Sym2 (Fin n)) Bool Bool (QBasis (Sym2 (Fin N)) Bool W),
      ∀ G : SimpleGraph (Fin n),
        σ ≤ qProb D.readout (xorState D (adjRead G) t) (answer B G) := by
  classical
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨L, b, hf⟩ := exposed_layout hc z ex (layout_of_most_edges hb hm)
  obtain ⟨f⟩ : Nonempty (Fin n × V ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hn)
  obtain ⟨D, hD⟩ := (L.localConstruction_attach b f).exists_alg A
  refine ⟨D, fun G => ?_⟩
  rw [hD t G, ← L.answer_attach_map b hc hb ex hf f G]
  exact hA _

/-- **An attainable XOR budget**: `t` XOR queries suffice to compute `answer H` on all graphs on
`Fin N` with error at most `1/3`. -/
def Cost (H : SimpleGraph V) (N t : ℕ) : Prop :=
  t ∈ XorQueryCounts (adjRead (N := N)) (answer H) (1 / 3)

/-- **Budgets transfer exactly from `H` to a block of maximum edge count**, when `n |V| ≤ N`. -/
theorem exact_cost [Fintype V] [Nontrivial I] {n N t : ℕ}
    (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H)
    (hn : n * Fintype.card V ≤ N) (ht : Cost H N t) : Cost B n t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  obtain ⟨D, hD⟩ := maximum_block_detector hc hb ex hm hn A t (1 - 1 / 3) hA
  exact QuantumQueryComplexity.mem_xorQueryCounts (A := D) hD

/-! ## Finding: a block copy from the root-layer edges of a pattern copy -/

namespace Layout

variable [DecidableEq V] (L : Layout B H) (b : I) {X : Type}

/-- **A block copy from a pattern copy.** If the branch `b` is exposed, every copy `a` of `H` in
the gadget of `G` yields a copy `e` of `B` in `G` each of whose edges `e i ~ e j` is the image of a
root-layer edge of `a`: `a u = (e i, core b)` and `a v = (e j, core b)` for an edge `u ~ v` of
`H`. -/
theorem exists_copy_of_attach [Finite V] [Nontrivial I] (hc : H.Connected) (hb : NoCut B)
    (hf : L.Exposed b) (G : SimpleGraph X) (a : H.Copy (L.attach b G)) :
    ∃ e : B.Copy G, ∀ ⦃i j⦄, B.Adj i j →
      ∃ u v, H.Adj u v ∧ a u = (e i, L.core b) ∧ a v = (e j, L.core b) := by
  -- The edges of `G` that `a` uses on the root layer.
  let G' : SimpleGraph X :=
    { Adj := fun x y => G.Adj x y ∧
        ∃ u v, H.Adj u v ∧ a u = (x, L.core b) ∧ a v = (y, L.core b)
      symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hle : G' ≤ G := fun _ _ h => h.1
  let a' : H.Copy (L.attach b G') := ⟨⟨a, fun {u v} huv => by
    rcases a.toHom.map_rel' huv with ⟨hu, hv, hg⟩ | hpriv
    · exact Or.inl ⟨hu, hv, hg, u, v, huv, Prod.ext rfl hu, Prod.ext rfl hv⟩
    · exact Or.inr hpriv⟩, a.injective⟩
  obtain ⟨e'⟩ := L.backward b G' hc hb hf a'
  refine ⟨⟨⟨e', fun h => hle (e'.toHom.map_rel' h)⟩, e'.injective⟩, fun i j hij => ?_⟩
  exact (e'.toHom.map_rel' hij).2

end Layout

/-- **Finding with a block of maximum edge count.** One layout and one root, chosen before the
input graph, give the transfer and recover from every copy of `H` in the gadget a copy of `B` in
the input built from root-layer edges of that copy. -/
theorem maximum_block_finding {X : Type} [Finite V] [Nontrivial I] [DecidableEq V]
    (hc : H.Connected) (hb : NoCut B) (ex : B ⊑ H) (hm : MostEdges B H) :
    ∃ (L : Layout B H) (b : I),
      (∀ G : SimpleGraph X, H ⊑ L.attach b G ↔ B ⊑ G) ∧
      ∀ (G : SimpleGraph X) (a : H.Copy (L.attach b G)), ∃ e : B.Copy G, ∀ ⦃i j⦄, B.Adj i j →
        ∃ u v, H.Adj u v ∧ a u = (e i, L.core b) ∧ a v = (e j, L.core b) := by
  obtain ⟨z⟩ := hc.nonempty
  obtain ⟨L, b, hf⟩ := exposed_layout hc z ex (layout_of_most_edges hb hm)
  exact ⟨L, b, fun G => L.transfer b G hc hb hf,
    fun G a => L.exists_copy_of_attach b hc hb hf G a⟩

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
