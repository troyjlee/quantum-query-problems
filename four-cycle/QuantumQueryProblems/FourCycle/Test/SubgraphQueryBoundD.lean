import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone S8 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphQueryBoundD.lean

Each `example` restates a statement of milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`
(`Subgraph.ForestCover`, `Subgraph.QueryBoundD`, `Subgraph.ParametersD`, `Subgraph.Cycles`,
`Subgraph.Heawood` and `Subgraph.General`) in full and proves it by the library theorem, so that a
change of statement fails this file; every protected statement of S8 has such an example. The
definitions of this milestone that the statements use are pinned by `rfl` (or `Iff.rfl`):
`RoleValid`, `roleVerts`, `SlotRel`, the members and parent map of `roleFamily` (with
`mem_roleMem`), `forestIdx`, `rolePins`, `upsilonD`, `cntA`, `cntB`, `qCoefD`, `qTailD`,
`levWeight`, `alphaD`, `betaD`, `radiusD`, `scaleD`, `aD`, `nuD`, `scaleMin`, `tailExp`,
`alphaPar`, `betaPar`, `tailConstD`, `tailPolyD`, `resPow`, `copyConst`, `degConst` and
`heawood.Adj`; the structures `TailScale` and `DegParams` field by field. Left opaque, and pinned
only through the theorems above: the parent map `rolePar` and the recovered labelling `roleImg`
inside `roleFamily`, the constants `closingConstD`, `ftConst`, `stbConst` and `qtConst` (stated in
`Subgraph.QueryBoundD`), and the definitions of earlier milestones (`stackMap`, `localMap`,
`copyAvg`, `smoothConst`, `smoothTailB`, `ForestFamily`, `ForestHyp`, …), which their own drivers
pin. The `C₆` endpoints are restated a second time with `C6` unfolded to `cycleGraph 6`; the
promised forms of both patterns write the promise as the subtype of inputs with at most one copy.

* the forest cover: the coverage of the copies through a slot by the role families of both kinds,
  their numbers, the rooting of a forest by peeling leaves, the membership of a family, and the
  cover sum;
* the query bound at degree `d`: `upsilonD`, the coefficients `α`, `β`, their parts and their
  nonnegativity, `CompBound` (`compBound_upsilonD`), the bound on `α` and on `∑ₑ β`, the radius
  `R = D^{(d+1)/(d+2)}` and the closing condition (`queryBoundD_closing`);
* the parameters at degree `d`: `b = ⌈d/2⌉`, `c_M`, `K_H`, `DegParams`, the closing bound and
  the moment and degree thresholds at the parameters, the contract at the parameters, the
  planted finding bound in both oracle models, and the promised bound on any host and on the
  square host;
* `C₆` and the Heawood graph: `θ`, the gaps `1/5` and `2/5` (the Heawood gap by the mask check),
  the parameters for all large `n`, `√K_H`, the `BipLowerBound` forms and the four forms of each
  endpoint;
* the general theorem: `d + 2 ≤ v`, `v ≤ m`, the parameters for large `n`, `interpolation_lower`
  and its unrestricted corollary, and their instances at `C₆`, the Heawood graph, `K₂,₃` and
  `K₃,₃`;
* the release checks: yes and no inputs above `N₀` for `C₆` and the Heawood graph, and the
  plan's proposed numerals (`N₀ = 10⁴⁰⁰`, `C = 10¹⁰⁰`, value-oracle forms divided by `2C`), in
  all eight forms, as consequences of the proved ones (`N₀ = 10²²⁷`, `C = 10⁵⁴` for `C₆`;
  `N₀ = 10²⁰⁹`, `C = 10⁷⁴` for the Heawood graph).
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density bipGraph)
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open QuantumQueryProblems.FourCycle (dThr cTail)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)
open scoped Matrix

/-! ## The forest cover -/

/-- The copies through `e` are covered by the role families of the first kind. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {s : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    {e : ι} {C : T.Copy H} (heC : e ∈ C.1) {S : Finset ι}
    (hS : S ∈ (C.1.erase e).powersetCard s) :
    ∃ x ∈ forestIdx T H e s (pinsA H), ∃ m ∈ (roleFamily (T := T) (H := H) e s x.1.1 x.2).mem,
      m.1 = C ∧ m.2.toFinset = S :=
  cover_forestA hac heC hS

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ι) (s : ℕ) :
    (forestIdx T H e s (pinsA H)).card
      ≤ Fintype.card V ^ (2 * s + 2) * 2 ^ (s + 2)
          * Fintype.card W ^ (Fintype.card V - (s + 2)) :=
  card_forestIdxA_le e s

/-- The copies not through `e` that meet an endpoint of `e` are covered by the role families of
the second kind (one pin). -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {s : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ s →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    {e : ι} {C : T.Copy H} (heC : e ∉ C.1) {w : W} (hw : w ∈ T.ends e) (hwC : w ∈ T.verts C.1)
    {S : Finset ι} (hS : S ∈ C.1.powersetCard s) :
    ∃ x ∈ forestIdx T H e s (pinsB V), ∃ m ∈ (roleFamily (T := T) (H := H) e s x.1.1 x.2).mem,
      m.1 = C ∧ m.2.toFinset = S :=
  cover_forestB hac heC hw hwC hS

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (e : ι) (s : ℕ) :
    (forestIdx T H e s (pinsB V)).card
      ≤ Fintype.card V ^ (2 * s + 1) * 2 ^ (s + 1)
          * Fintype.card W ^ (Fintype.card V - (s + 1)) :=
  card_forestIdxB_le e s

/-- Rooting a forest by peeling leaves: a set of `k` edges each of whose nonempty subsets has a
leaf outside the pins is the edge set of a valid role of length `k`. -/
example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {P : Finset V} (k : ℕ) (A₀ : Finset (Sym2 V)) (hk : A₀.card = k)
    (hleaf : ∀ A' ⊆ A₀, A'.Nonempty → ∃ c ∉ P, IsLeafOf A' c) (hA : A₀ ⊆ H.edgeFinset) :
    ∃ ρ : List (V × V), RoleValid H P ρ ∧ ρ.length = k ∧ (roleEdges ρ).toFinset = A₀ :=
  exists_role k A₀ hk hleaf hA

/-- The lists of a labelled family avoid the queried slot. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {e : ι} {s : ℕ} {ρ : List (V × V)} {σ : V → W} {m : T.Copy H × List ι}
    (hm : m ∈ (roleFamily (T := T) (H := H) e s ρ σ).mem) : e ∉ m.2 :=
  roleFamily_avoid hm

/-- Membership in a labelled family from a labelling. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {e : ι} {s : ℕ} {ρ : List (V × V)} {σ : V → W} {P : Finset V}
    (hρ : RoleValid H P ρ) (hlen : ρ.length = s) {f : V ↪ W} (hf : f ∈ labelings H T.top)
    (hfσ : ∀ a ∉ ρ.map Prod.snd, f a = σ a) {C : T.Copy H} (hC : T.pull (copyOf H f) = C.1)
    {L : List ι} (heL : e ∉ L) (hrel : SlotRel T (⇑f) ρ L) :
    (C, L) ∈ (roleFamily (T := T) (H := H) e s ρ σ).mem :=
  mem_roleFamily_of hρ hlen hf hfσ hC heL hrel

/-! ### The definitions of the forest cover -/

section CoverDefs

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-- A valid role, one edge at a time. -/
example (H : SimpleGraph V) (P : Finset V) : RoleValid H P [] ↔ True := Iff.rfl

example (H : SimpleGraph V) (P : Finset V) (pc : V × V) (ρ : List (V × V)) :
    RoleValid H P (pc :: ρ) ↔ H.Adj pc.1 pc.2 ∧ pc.2 ∉ P ∧ pc.2 ∉ roleVerts ρ ∧ RoleValid H P ρ :=
  Iff.rfl

example : roleVerts ([] : List (V × V)) = ∅ := rfl

example (pc : V × V) (ρ : List (V × V)) :
    roleVerts (pc :: ρ) = insert pc.1 (insert pc.2 (roleVerts ρ)) :=
  rfl

example (T : Host ι W n) (f : V → W) (ρ : List (V × V)) (L : List ι) :
    SlotRel T f ρ L ↔ L.map T.ends = (roleEdges ρ).map (Sym2.map f) :=
  Iff.rfl

/-- The labelled family: its members and its parent map. -/
example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (e : ι) (s : ℕ)
    (ρ : List (V × V)) (σ : V → W) :
    (roleFamily (T := T) (H := H) e s ρ σ).mem = roleMem T H e s ρ σ
      ∧ (roleFamily (T := T) (H := H) e s ρ σ).par = rolePar T σ (Quot.out (T.ends e)).1 ρ :=
  ⟨rfl, rfl⟩

example {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {e : ι} {s : ℕ}
    {ρ : List (V × V)} {σ : V → W} {m : T.Copy H × List ι} :
    m ∈ roleMem T H e s ρ σ ↔ m.2 ∈ admLists T (rolePar T σ (Quot.out (T.ends e)).1 ρ) s ∧
      ρ.length = s ∧ RoleValid H ∅ ρ ∧ e ∉ m.2 ∧ ∃ f ∈ labelings H T.top,
        (∀ a ∉ ρ.map Prod.snd, f a = σ a) ∧ T.pull (copyOf H f) = m.1.1
          ∧ SlotRel T (⇑f) ρ m.2 :=
  mem_roleMem

/-- The forest index set: a role of length `s` valid for a pin set of `𝒵`, and an assignment
sending the pins and the children to endpoints of `e`. -/
example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (e : ι) (s : ℕ)
    (𝒵 : Finset (Finset V)) :
    forestIdx T H e s 𝒵
      = ((rolesOf V s ×ˢ 𝒵).filter fun ρZ => RoleValid H ρZ.2 ρZ.1).sigma fun ρZ =>
          Fintype.piFinset fun a => if a ∈ rolePins ρZ.1 ρZ.2 then T.endsSet e else univ :=
  rfl

example (ρ : List (V × V)) (Z : Finset V) : rolePins ρ Z = Z ∪ (ρ.map Prod.snd).toFinset := rfl

end CoverDefs

/-- The cover sum. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {κ : Type} {s : ℕ} (I : Finset κ) (F : κ → ForestFamily T H s) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard s, ∃ k ∈ I, ∃ m ∈ (F k).mem,
      m.1 = C ∧ m.2.toFinset = S)
    (χ : T.Copy H → Finset ι → ℝ) (φ : T.Copy H × List ι → ℝ) (hφ : ∀ m, 0 ≤ φ m)
    (hχφ : ∀ k ∈ I, ∀ m ∈ (F k).mem, χ m.1 m.2.toFinset ≤ φ m) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard s, χ C S ≤ ∑ k ∈ I, ∑ m ∈ (F k).mem, φ m :=
  sum_coverForest_le I F 𝒦 U hcov χ φ hφ hχφ

/-! ## The query bound at degree `d`: the definitions -/

section Defs

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

example (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
    (q : Density) [Nonempty (T.Copy H)] (R : ℝ) (d b : ℕ) :
    upsilonD T hE q R d b
      = stackMap T H hE q fun C => localMap T H hE q C d * copyAvg T hE q R C ^ b :=
  rfl

example (v n k : ℕ) :
    cntA v n k = (v : ℝ) ^ (2 * k + 2) * 2 ^ (k + 2) * (2 * (n : ℝ)) ^ (v - (k + 2)) :=
  rfl

example (v n k : ℕ) :
    cntB v n k = (v : ℝ) ^ (2 * k + 1) * 2 ^ (k + 1) * (2 * (n : ℝ)) ^ (v - (k + 1)) :=
  rfl

example (p a R : ℝ) (b k : ℕ) :
    qCoefD p a R b k
      = queryY k ^ (b + k) * (p * (128 * (k + 1) * 16 ^ k * smoothY k) * (2 ^ k * a ^ k))
        / R ^ 2 :=
  rfl

example (p wmax b' bm dI a R : ℝ) (n b k : ℕ) :
    qTailD p wmax b' bm dI a R n b k
      = queryY k ^ (b + k) * (p * (128 * (k + 1) * 16 ^ k * smoothY k)
          * smoothTail p wmax b' bm dI n a k
        + 48 * (k : ℝ) ^ 2 * 8 ^ k * (n : ℝ) ^ k * mixTail p wmax b' bm dI) / R ^ 2 :=
  rfl

example (v n : ℕ) (p : ℝ) (k : ℕ) :
    levWeight v n p k = 8 * cntA v n k * (1 / p ^ k + 1 / p ^ (k + 1)) + 4 * cntB v n k / p ^ k :=
  rfl

example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (q : Density) (R : ℝ)
    (d b : ℕ) (a : ℝ) :
    alphaD T H q R d b a
      = 2 ^ H.edgeFinset.card / Fintype.card (T.Copy H)
        * (32 * cntA (Fintype.card V) n d / q.p ^ d * smoothConst a R d b
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k * qCoefD q.p a R b k) :=
  rfl

example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (q : Density) (R : ℝ)
    (d b : ℕ) (wmax b' bm dI Λ ν : ℝ) :
    betaD T H q R d b wmax b' bm dI Λ ν
      = 2 ^ H.edgeFinset.card / Fintype.card (T.Copy H)
        * (32 * cntA (Fintype.card V) n d / q.p ^ d * smoothTailB q.p wmax b' Λ bm dI ν R n d b
          + ∑ k ∈ range (d + 1), levWeight (Fintype.card V) n q.p k
              * qTailD q.p wmax b' bm dI (2 * Λ + 2 * q.p * wmax) R n b k) :=
  rfl

example (n : ℕ) (q : Density) (d : ℕ) :
    radiusD n q d = ((n : ℝ) * q.p) ^ (((d : ℝ) + 1) / ((d : ℝ) + 2)) :=
  rfl

example (n : ℕ) (q : Density) (d : ℕ) :
    scaleD n q d = ((n : ℝ) * q.p) ^ ((1 : ℝ) / ((d : ℝ) + 2)) :=
  rfl

example (v n : ℕ) (q : Density) :
    aD v n q = 2 * ((v : ℝ) * (dThr n q : ℝ)) + 2 * q.p * ((v : ℝ) * (n : ℝ)) :=
  rfl

example (v n : ℕ) (q : Density) (d : ℕ) : nuD v n q d = 1 + (aD v n q + 1) / radiusD n q d :=
  rfl

example (d v : ℕ) :
    scaleMin d v = 12 * (d : ℝ) ^ 2 * 8 ^ d + 32 * (d : ℝ) ^ 2 + 38 * v + 1 :=
  rfl

example (d : ℕ) : tailExp d = 11 * d + 8 := rfl

example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (q : Density) (d b : ℕ) :
    alphaPar T H q d b = alphaD T H q (radiusD n q d) d b (aD (Fintype.card V) n q) :=
  rfl

example (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (q : Density) (c : ℝ)
    (d b : ℕ) :
    betaPar T H q c d b
      = betaD T H q (radiusD n q d) d b ((Fintype.card V : ℝ) * n)
        (2 * n * Real.exp (-(cTail * n * q.p))) ((n : ℝ) ^ tailExp d)⁻¹
        (min (4 * (momentConst H c / q.p)) ((Fintype.card V : ℝ) * n))
        ((Fintype.card V : ℝ) * (dThr n q : ℝ)) (nuD (Fintype.card V) n q d) :=
  rfl

/-- The constant of the tails and the polynomial in it. -/
example (H : SimpleGraph V) [DecidableRel H.Adj] (d b : ℕ) (cM : ℝ) :
    tailConstD H d b cM
      = 2 ^ H.edgeFinset.card * 2 ^ Fintype.card V / cM * tailPolyD (Fintype.card V) d b
        * (12 * (Fintype.card V : ℝ) + 2) ^ (10 * d + 4) :=
  rfl

example (v d b : ℕ) :
    tailPolyD v d b
      = 32 * (v : ℝ) ^ (2 * d + 2) * stbConst d b
        + ∑ k ∈ range (d + 1), (16 * (v : ℝ) ^ (2 * k + 2) + 4 * (v : ℝ) ^ (2 * k + 1))
            * qtConst b k :=
  rfl

/-- `TailScale`, field by field. -/
example (p wmax b' Λ bm dI ν R : ℝ) (n : ℕ) (X δ : ℝ) :
    TailScale p wmax b' Λ bm dI ν R n X δ ↔
      (1 ≤ X ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ wmax ∧ wmax ≤ X ∧ 0 ≤ Λ ∧ 2 * Λ + 2 * p * wmax ≤ X
        ∧ 0 ≤ dI ∧ dI ≤ X ∧ 1 ≤ ν ∧ ν ≤ X ∧ 1 ≤ R ∧ R ≤ X ∧ (n : ℝ) ≤ X
        ∧ 0 ≤ b' ∧ b' ≤ δ ∧ 0 ≤ bm ∧ bm ≤ δ) :=
  ⟨fun h => ⟨h.one_le, h.p_nonneg, h.p_le, h.w_nonneg, h.w_le, h.occ_nonneg, h.a_le,
      h.dI_nonneg, h.dI_le, h.one_le_nu, h.nu_le, h.one_le_R, h.R_le, h.n_le, h.b'_nonneg,
      h.b'_le, h.bm_nonneg, h.bm_le⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩⟩

end Defs

/-! ## The query bound at degree `d`: the bounds -/

/-- The coefficients are nonnegative. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : Density) {R : ℝ} (hR : 0 < R) (d b : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ alphaD T H q R d b a :=
  alphaD_nonneg q hR d b ha

example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : Density) {R : ℝ} (hR : 0 ≤ R) (d b : ℕ) {wmax b' bm dI Λ ν : ℝ}
    (hW : 0 ≤ wmax) (hb' : 0 ≤ b') (hbm : 0 ≤ bm) (hdI : 0 ≤ dI) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν) :
    0 ≤ betaD T H q R d b wmax b' bm dI Λ ν :=
  betaD_nonneg q hR d b hW hb' hbm hdI hΛ hν

/-- Constant preservation of `Υ`. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {hE : H.edgeFinset.Nonempty} {q : Density} [Nonempty (T.Copy H)] {d : ℕ}
    (hd : d < H.edgeFinset.card) {R : ℝ} (hR : 0 < R) (b : ℕ) :
    upsilonD T hE q R d b *ᵥ (negDist T H hE q).ket = (posMix T H hE q).ket :=
  upsilonD_mulVec_ket hd hR b

/-- **`CompBound` at degree `d`** for `Υ = (P_C F_C^b)_C` under `ForestHyp`. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    {hE : H.edgeFinset.Nonempty} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop}
    [DecidablePred G] [DecidablePred G'] {bm bd dI Λ : ℝ}
    [Nonempty (T.Copy H)] (hF : ForestHyp T hE q wmax G G' bm bd dI Λ)
    {d b : ℕ} (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd : d < H.edgeFinset.card) (hdv : d ≤ Fintype.card V) (hdb : d ≤ 2 * b)
    (hr : ∀ C, rC T H hE q C ≤ 4) (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) {R ν : ℝ}
    (hR : 1 ≤ R) (hRabs : 12 * (d : ℝ) ^ 2 * 8 ^ d ≤ R ^ 2)
    (hmix : mixConst (2 * Λ + 2 * q.p * wmax) d ≤ R ^ 2)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hsc : ν ^ (d - 2) ≤ R ^ 2)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
      (upsilonD T hE q R d b) (fun _ => alphaD T H q R d b (2 * Λ + 2 * q.p * wmax))
      (fun _ => betaD T H q R d b wmax bd bm dI Λ ν) Y :=
  compBound_upsilonD hF hac hd hdv hdb hr hn hnw hR hRabs hmix hν hsc Y

/-- The bound on `α`: `α ≤ K₁ n^{−2} u^{−d}` at `D = u^{d+2}`, `R = u^{d+1}`. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty (T.Copy H)] {d b : ℕ} (hdv : d + 2 ≤ Fintype.card V)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (q : Density) {u R a : ℝ} (hu : 1 ≤ u) (hD : (n : ℝ) * q.p = u ^ (d + 2))
    (hR : R = u ^ (d + 1)) (ha0 : 0 ≤ a) (ha : a ≤ 12 * Fintype.card V * ((n : ℝ) * q.p)) :
    alphaD T H q R d b a ≤ closingConstD H d b cM * (((n : ℝ) ^ 2)⁻¹ * (u ^ d)⁻¹) :=
  alphaD_le_closing hdv hcM hM q hu hD hR ha0 ha

/-- The bound on `∑ₑ β`: at most `n^{−(d+2)}` for tails at most `n^{−A}`, `A ≥ 11d + 8`. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty (T.Copy H)] {d b : ℕ} (hdv : d + 2 ≤ Fintype.card V)
    {cM : ℝ} (hcM : 0 < cM) (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (q : Density) (hn : 1 ≤ (n : ℝ)) (hnp : 1 ≤ (n : ℝ) * q.p) {R wmax b' bm dI Λ ν δ : ℝ}
    (hT : TailScale q.p wmax b' Λ bm dI ν R n ((12 * (Fintype.card V : ℝ) + 2) * n) δ)
    {A : ℕ} (hA : tailExp d ≤ A) (hδ : δ ≤ ((n : ℝ) ^ A)⁻¹)
    (hK : tailConstD H d b cM ≤ n) :
    ∑ _e : ι, betaD T H q R d b wmax b' bm dI Λ ν ≤ ((n : ℝ) ^ (d + 2))⁻¹ :=
  sum_betaD_le_closing hdv hcM hM q hn hnp hT hA hδ hK

/-- **The closing condition at degree `d`** at `R = D^{(d+1)/(d+2)}`. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]
    [Nonempty (T.Copy H)] (hE : H.edgeFinset.Nonempty) (q : Density)
    {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) {d b : ℕ}
    (hac : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
      (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic)
    (hd1 : 1 ≤ d) (hdm : d < H.edgeFinset.card) (hdv : d + 2 ≤ Fintype.card V)
    (hdb : d ≤ 2 * b) (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
      * c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2)
    (hK : momentConst H c ≤ 1 / 10)
    (hk : ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ γ)
    (hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p)
    (hu : scaleMin d (Fintype.card V) ≤ scaleD n q d) {cM : ℝ} (hcM : 0 < cM)
    (hM : cM * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hKβ : tailConstD H d b cM ≤ n) (Y : Type) [Fintype Y] [DecidableEq Y] :
    CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
        (upsilonD T hE q (radiusD n q d) d b) (fun _ => alphaPar T H q d b)
        (fun _ => betaPar T H q c d b) Y
      ∧ (⨆ _e : ι, alphaPar T H q d b) + ∑ _e : ι, betaPar T H q c d b
        ≤ (closingConstD H d b cM + 1)
          * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))) :=
  queryBoundD_closing hE q hθ hγ hac hd1 hdm hdv hdb hn hc0 hc1 hc hp hmp hK hk hD hu hcM hM hKβ Y

/-! ## The parameters at degree `d` -/

example (d : ℕ) : resPow d = (d + 1) / 2 := rfl

example (d : ℕ) : d ≤ 2 * resPow d := le_two_mul_resPow d

example (v : ℕ) : copyConst v = (2 ^ v * (v.factorial : ℝ))⁻¹ := rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) :
    degConst H d = closingConstD H d (resPow d) (copyConst (Fintype.card V)) + 1 :=
  rfl

/-- `DegParams`, field by field. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (κ γ : ℝ) (n : ℕ) :
    DegParams H d κ γ n ↔
      (d + 2 ≤ Fintype.card V ∧ d < H.edgeFinset.card ∧ OverlapGap H (thetaS H) γ ∧ 0 < κ
        ∧ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
            * κ ^ (d + 2) ≤ 1
        ∧ momentConst H (κ ^ (d + 2)) ≤ 1 / 10 ∧ 2 * Fintype.card V ≤ n
        ∧ ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
            ≤ (n : ℝ) ^ γ
        ∧ (tailExp d + 1) * Real.log n + Real.log 4
            ≤ (κ * (n : ℝ) ^ ((1 - thetaS H) / ((d : ℝ) + 2))) ^ (d + 2)
        ∧ scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - thetaS H) / ((d : ℝ) + 2))
        ∧ tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n) :=
  ⟨fun h => ⟨h.verts, h.edges, h.gap, h.pos, h.plant, h.moment_const, h.size, h.moment,
      h.degree, h.scale, h.tail⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11⟩⟩

/-- `D = np = u^{d+2}` at `p = κ^{d+2} n^{−θ}`: the scale is `u = κ n^{(1−θ)/(d+2)}`. -/
example {κ θ : ℝ} {d : ℕ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    scaleD n q d = κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2)) :=
  scaleD_eq_d hκ hn hq

/-- The closing bound at the parameters: `√(K n^{−2} D^{−d/(d+2)}) = √K/(√(κ^d) n^{r(H,d)})`. -/
example {K κ θ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) {d n : ℕ} (hn : 1 ≤ n)
    {q : Density} (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    Real.sqrt (K * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2))))
      = Real.sqrt K / (Real.sqrt (κ ^ d) * (n : ℝ) ^ (1 + (1 - θ) * d / (2 * (d + 2)))) :=
  sqrt_closing_eq_d hK hκ hn hq

/-- The moment threshold of `DegParams` for all `n ≥ 2^{k₀}` from one inequality at `k₀`. -/
example {v A e k₀ n : ℕ} {γ : ℝ} (hv : 1 ≤ v) (hk₀ : 1 ≤ k₀) (he : 2 * e ≤ k₀)
    (h0 : (v * (A + 3) * k₀) ^ e ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n) (hγ : 0 ≤ γ)
    (hve : (v : ℝ) ≤ γ * e) :
    ((v * momentOrder A n : ℕ) : ℝ) ^ v ≤ (n : ℝ) ^ γ :=
  moment_threshold_order hv hk₀ he h0 hn hγ hve

/-- The degree threshold at degree `d`, with `ρ > 0`. -/
example {κ ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) {A e : ℕ} (he : 1 ≤ e)
    (h : ((A : ℝ) + 1) / ρ + 3 ≤ κ ^ e * ((n : ℝ) ^ ρ) ^ (e - 1)) :
    ((A : ℝ) + 1) * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ρ) ^ e :=
  degree_threshold_d hρ hn he h

/-- **The contract at the parameters**. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) :
    upsilonD T hE q (radiusD n q d) d (resPow d) *ᵥ (negDist T H hE q).ket
        = (posMix T H hE q).ket
      ∧ 0 ≤ alphaPar T H q d (resPow d)
      ∧ 0 ≤ betaPar T H q (κ ^ (d + 2)) d (resPow d)
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
            (upsilonD T hE q (radiusD n q d) d (resPow d))
            (fun _ => alphaPar T H q d (resPow d))
            (fun _ => betaPar T H q (κ ^ (d + 2)) d (resPow d)) Y)
      ∧ Real.sqrt ((⨆ _e : ι, alphaPar T H q d (resPow d))
          + ∑ _e : ι, betaPar T H q (κ ^ (d + 2)) d (resPow d))
        ≤ Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d) :=
  deg_contract hH hP T hM hE q hq

/-- The planted finding bound at the parameters, XOR model. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool (Finset W) X) (t : ℕ) :
    Real.sqrt ((posMix T H hE q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) :=
  finding_bound_deg hH hP T hM hE q hq A t

/-- The planted finding bound at the parameters, value-oracle model. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg ι Bool (Finset W) X) (t : ℕ) :
    Real.sqrt ((posMix T H hE q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) :=
  finding_bound_deg_std hH hP T hM hE q hq A t

/-- **The promised bound on any host** with `M ≥ n^v/(2^v v!)` copies. -/
example {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hH : InterpHyp H d) {κ γ : ℝ} (hP : DegParams H d κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) :=
  promised_bound_deg hH hP T hM A t hA

/-- **The promised square bound at degree `d`**. -/
example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {d n : ℕ} (hH : InterpHyp H d) (col : H.Coloring Bool)
    {κ γ : ℝ} (hP : DegParams H d κ γ n) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expo H d)) :=
  promised_square_bound_deg hH col hP A t hA

/-! ## `C₆` -/

example : thetaS C6 = 4 / 5 := thetaS_C6

example : OverlapGap C6 (thetaS C6) (1 / 5) := overlapGap_C6

example {n : ℕ} (hn : 2 ^ 750 ≤ n) : DegParams C6 4 (1 / 32) (1 / 5) n := degParams_C6 hn

/-- `DegParams C6 4` is satisfiable: the fixture `n = 2⁷⁵⁰`. -/
example : DegParams C6 4 (1 / 32) (1 / 5) (2 ^ 750) := degParams_C6 le_rfl

example : Real.sqrt (degConst C6 4) ≤ 5 * 10 ^ 44 := sqrt_degConst_C6_le

/-- The exponent of the `C₆` endpoints is `r(C₆, 4)`. -/
example : expo C6 4 = 16 / 15 := expo_C6

example {N : ℕ} (hN : 10 ^ 227 ≤ N) :
    BipLowerBound C6 N ((N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54) :=
  c6_bipLowerBound hN

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies C6 (N / 2) (N - N / 2) => x.1)
      (fun x => answer C6 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / (2 * 10 ^ 54) ≤ t :=
  c6_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_detection_lower_plain hN A t hA

/-! ### `C₆`, with nothing abbreviated -/

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : {x : Fin (N / 2) × Fin (N - N / 2) → Bool //
          (copies (SimpleGraph.cycleGraph 6) (bipGraph x)).card ≤ 1} => x.1)
      (fun x => answer (SimpleGraph.cycleGraph 6) (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 6) G) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 6) G) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / (2 * 10 ^ 54) ≤ t :=
  c6_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 227 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => offRead G)
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 6) G) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 54 ≤ t :=
  c6_detection_lower_plain hN A t hA

/-! ## The Heawood graph -/

/-- The Heawood graph, pinned by its adjacency: point `x` and line `y` of the Fano plane are
adjacent iff `y − x ∈ {0, 1, 3}` in `ZMod 7`, and no two points or two lines are adjacent. -/
example : heawood.Adj = heawoodRel := rfl

example (x y : ZMod 7) :
    heawoodRel (.inl x) (.inr y) ↔ y - x ∈ ({0, 1, 3} : Finset (ZMod 7)) := Iff.rfl

example (x y : ZMod 7) :
    heawoodRel (.inr y) (.inl x) ↔ y - x ∈ ({0, 1, 3} : Finset (ZMod 7)) := Iff.rfl

example (x y : ZMod 7) : ¬ heawoodRel (.inl x) (.inl y) ∧ ¬ heawoodRel (.inr x) (.inr y) :=
  ⟨id, id⟩

example : Fintype.card (ZMod 7 ⊕ ZMod 7) = 14 := card_heawood_verts

example : thetaS heawood = 3 / 5 := thetaS_heawood

/-- The mask check of the gap: every proper vertex set spanning at least two listed pairs has
`3 e + 9 ≤ 5 u`. -/
example (m : ℕ) :
    heawoodGapOK m = decide (Balance.popc 14 m < 14 →
      Balance.ecount Balance.heawoodPairs m ≤ 1
        ∨ 3 * Balance.ecount Balance.heawoodPairs m + 9 ≤ 5 * Balance.popc 14 m) :=
  rfl

example : (List.range (2 ^ 14)).all heawoodGapOK = true := heawood_gap_masks

example : OverlapGap heawood (thetaS heawood) (2 / 5) := overlapGap_heawood

example {n : ℕ} (hn : 2 ^ 690 ≤ n) : DegParams heawood 4 (1 / 32768) (2 / 5) n :=
  degParams_heawood hn

example : DegParams heawood 4 (1 / 32768) (2 / 5) (2 ^ 690) := degParams_heawood le_rfl

example : Real.sqrt (degConst heawood 4) ≤ 10 ^ 56 := sqrt_degConst_heawood_le

/-- The exponent of the Heawood endpoints is `r(heawood, 4)`. -/
example : expo heawood 4 = 17 / 15 := expo_heawood

example {N : ℕ} (hN : 10 ^ 209 ≤ N) :
    BipLowerBound heawood N ((N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74) :=
  heawood_bipLowerBound hN

example {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : {x : Fin (N / 2) × Fin (N - N / 2) → Bool //
          (copies heawood (bipGraph x)).card ≤ 1} => x.1)
      (fun x => answer heawood (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer heawood G) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer heawood G) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / (2 * 10 ^ 74) ≤ t :=
  heawood_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 209 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => offRead G)
      (fun G : SimpleGraph (Fin N) => answer heawood G) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 74 ≤ t :=
  heawood_detection_lower_plain hN A t hA

/-! ## The general theorem -/

section General

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

example (hH : InterpHyp H d) : ¬ H.IsAcyclic := hH.not_isAcyclic

example (hH : InterpHyp H d) : d + 2 ≤ Fintype.card V := hH.add_two_le_card

example (hH : InterpHyp H d) : Fintype.card V ≤ H.edgeFinset.card :=
  hH.card_le_card_edgeFinset

example (hH : InterpHyp H d) : thetaS H < 1 := hH.thetaS_lt_one

example (hH : InterpHyp H d) : 1 ≤ expo H d := hH.one_le_expo

example (a e : ℕ) : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 2 * e ≤ k₀ ∧ (a * k₀) ^ e ≤ 2 ^ (k₀ - 1) :=
  exists_pow_le_two_pow a e

example (hH : InterpHyp H d) : ∃ κ γ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParams H d κ γ n :=
  hH.exists_degParams

end General

/-- **The general theorem** (the plan's section 2.4), as stated there. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ expo H d ≤ t :=
  interpolation_lower H hH

/-- **The unrestricted corollary**: deciders correct on all graphs on `Fin N`. -/
example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ expo H d ≤ t :=
  interpolation_detection_lower H hH

/-- The general theorem at `C₆` and `d = 4`: the exponent `16/15` of `Subgraph.Cycles`, with
existential constants. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies C6 G).card ≤ 1} => adjRead G.1)
        (fun G => answer C6 G.1) (1 / 3) →
      c * (N : ℝ) ^ ((16 : ℝ) / 15) ≤ t := by
  have h := interpolation_lower C6 interpHyp_C6
  rwa [expo_C6] at h

/-- The general theorem at the Heawood graph and `d = 4`: the exponent `17/15`. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies heawood G).card ≤ 1} => adjRead G.1)
        (fun G => answer heawood G.1) (1 / 3) →
      c * (N : ℝ) ^ ((17 : ℝ) / 15) ≤ t := by
  have h := interpolation_lower heawood interpHyp_heawood
  rwa [expo_heawood] at h

/-- The general theorem at `K₂,₃` and `d = 2`: the exponent `11/10` of S5. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G : SimpleGraph (Fin N) => answer K23 G) (1 / 3) →
      c * (N : ℝ) ^ ((11 : ℝ) / 10) ≤ t := by
  have h := interpolation_detection_lower K23 interpHyp_K23
  rwa [expo_K23] at h

/-- The general theorem at `K₃,₃` and `d = 2`: the exponent `9/8` of S5. -/
example :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
        (fun G : SimpleGraph (Fin N) => answer K33 G) (1 / 3) →
      c * (N : ℝ) ^ ((9 : ℝ) / 8) ≤ t := by
  have h := interpolation_detection_lower K33 interpHyp_K33
  rwa [expo_K33] at h

/-! ## Release checks -/

/-- Yes and no inputs for `C₆` above `N₀ = 10²²⁷`, in the public-bipartition form and on
`Fin N`. -/
example {N : ℕ} (hN : 10 ^ 227 ≤ N) :
    (∃ x : PromisedCopies C6 (N / 2) (N - N / 2), answer C6 (bipGraph x.1) = true ∧
      (copies C6 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies C6 (N / 2) (N - N / 2), answer C6 (bipGraph x.1) = false ∧
      (copies C6 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer C6 G = true ∧ (copies C6 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer C6 G = false ∧ (copies C6 G).card = 0) :=
  exists_yes_no c6Coloring interpHyp_C6.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 6) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

/-- Yes and no inputs for the Heawood graph above `N₀ = 10²⁰⁹`. -/
example {N : ℕ} (hN : 10 ^ 209 ≤ N) :
    (∃ x : PromisedCopies heawood (N / 2) (N - N / 2), answer heawood (bipGraph x.1) = true ∧
      (copies heawood (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies heawood (N / 2) (N - N / 2), answer heawood (bipGraph x.1) = false ∧
      (copies heawood (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer heawood G = true ∧ (copies heawood G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer heawood G = false ∧ (copies heawood G).card = 0) :=
  exists_yes_no heawoodColoring interpHyp_heawood.noIsolated
    ((by rw [card_heawood_verts]; norm_num : 2 * Fintype.card (ZMod 7 ⊕ ZMod 7) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

/-- The plan's proposed numerals (`N₀ = 10⁴⁰⁰`, `C = 10¹⁰⁰`) follow from the proved ones, for
`C₆`, public bipartition. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies C6 (N / 2) (N - N / 2) => x.1)
      (fun x => answer C6 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (c6_unique_bipartite_detection_lower
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals for `C₆`, value oracle on all graphs: divided by `2C`. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / (2 * 10 ^ 100) ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (c6_detection_lower_std ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals for the Heawood graph, public bipartition. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : PromisedCopies heawood (N / 2) (N - N / 2) => x.1)
      (fun x => answer heawood (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (heawood_unique_bipartite_detection_lower
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals for the Heawood graph, value oracle on all graphs. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer heawood G)
      (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / (2 * 10 ^ 100) ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (heawood_detection_lower_std
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals for `C₆` and the Heawood graph, standard model and XOR oracle on
all graphs. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (c6_detection_lower_plain ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer heawood G)
      (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (heawood_detection_lower ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals for `C₆`, XOR oracle on all graphs, and for the Heawood graph,
standard model: with the forms above, all eight forms. -/
example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C6 G)
      (1 / 3)) :
    (N : ℝ) ^ ((16 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (c6_detection_lower ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

example {N : ℕ} (hN : 10 ^ 400 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer heawood G)
      (1 / 3)) :
    (N : ℝ) ^ ((17 : ℝ) / 15) / 10 ^ 100 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (heawood_detection_lower_plain
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)
