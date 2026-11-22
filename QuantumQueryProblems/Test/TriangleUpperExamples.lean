import QuantumQueryProblems.Triangle

/-!
# The triangle upper bound: checks on small instances

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/TriangleUpperExamples.lean

The cases the upper-bound plan (`docs/triangle/UPPER_BOUND_PLAN.md`, Acceptance) asks for, beyond
the endpoint restatements of `TriangleEndpoints.lean`:

* a raw three-vertex input whose only `1` bits are diagonal is negative (the certificate covers
  total inputs, and the graph discards the diagonal);
* a degenerate triangle block loads no diagonal pair;
* `K₃` with a sample meeting the triangle: the chosen witness is a triangle through the sample, so
  the path is a single triangle block;
* a triangle plus an isolated sampled vertex: no triangle meets the sample, the witness is
  residual, and the triangle's edge is a residual candidate for its third vertex;
* `K₄` with a singleton sample: the triangle disjoint from the sample has all three of its edges
  filtered out of every `Δ(X, V, w)` (the sampled vertex is a common neighbour of each), while the
  witness meets the sample;
* the standard oracle at `N = 2`, whose index type is the single pair `{0, 1}`;
* the zero-query detector at `N = 0`;
* the plan's one-edge subset-stage integration test: four stage costs and the library cross sum.
-/

open QuantumQueryComplexity QuantumQueryProblems.Triangle.Lower
  QuantumQueryProblems.Triangle.Upper QuantumQueryProblems.Triangle.Plain

/-- Adjacency in the graph of pair bits: distinct ends and a `1` bit. -/
private theorem adj_graphOf {n : ℕ} (x : Sym2 (Fin n) → Bool) (a b : Fin n) :
    (graphOf x).Adj a b ↔ a ≠ b ∧ x s(a, b) = true := by
  simp [graphOf, SimpleGraph.fromEdgeSet_adj, and_comm]

/-! ## A raw input with only diagonal bits -/

/-- On three vertices, the input whose `1` bits are exactly the diagonal pairs has no triangle. -/
example : triDetect 3 (fun e => decide e.IsDiag) = false := by
  rw [Bool.eq_false_iff, ne_eq, triDetect_eq_true_iff]
  rintro ⟨u, v, w, h⟩
  obtain ⟨huv, -, -, hx, -, -⟩ := isTri_graphOf_iff.mp h
  simp [Sym2.mk_isDiag_iff, huv] at hx

/-! ## `K₃` with a sample meeting the triangle -/

/-- The complete graph on `Fin m`, as pair bits. -/
private def complete (m : ℕ) : Sym2 (Fin m) → Bool := fun e => !decide e.IsDiag

private theorem adj_complete {m : ℕ} (a b : Fin m) : (graphOf (complete m)).Adj a b ↔ a ≠ b := by
  simp [adj_graphOf, complete, Sym2.mk_isDiag_iff]

private theorem isTri_complete {m : ℕ} {u v w : Fin m} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    IsTri (graphOf (complete m)) u v w :=
  ⟨(adj_complete u v).mpr huv, (adj_complete v w).mpr hvw, (adj_complete u w).mpr huw⟩

/-- With the sample `{0}`, the witness of `K₃` is a triangle through the sample. -/
example : ∃ z u v, triWit (complete 3) {0} = some (.meet z u v) := by
  have hx : triDetect 3 (complete 3) = true :=
    (triDetect_eq_true_iff _).mpr ⟨0, 1, 2, isTri_complete (by decide) (by decide) (by decide)⟩
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx {0}
  cases ω with
  | meet z u v => exact ⟨z, u, v, hω⟩
  | res u v w =>
    exact absurd (isTri_complete (by decide) (by decide) (by decide))
      (hok.1 0 (Finset.mem_singleton_self 0) 1 2)

/-- Its path for the sample `{0}` is a single triangle block. -/
example : ∃ z u v, triPath (complete 3) ({0}, ∅, ∅) = [.tri {0} z u v] := by
  have hx : triDetect 3 (complete 3) = true :=
    (triDetect_eq_true_iff _).mpr ⟨0, 1, 2, isTri_complete (by decide) (by decide) (by decide)⟩
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx {0}
  cases ω with
  | meet z u v => exact ⟨z, u, v, by simp [triPath, hω]⟩
  | res u v w =>
    exact absurd (isTri_complete (by decide) (by decide) (by decide))
      (hok.1 0 (Finset.mem_singleton_self 0) 1 2)

/-! ## No diagonal queries -/

/-- A degenerate triangle block, whose three pairs are all `s(0, 0)`, loads nothing: no block
queries a diagonal pair (`Blk.load_not_isDiag`). -/
example : (Blk.tri ({0, 1, 2, 3} : Finset (Fin 16)) 0 0 0).load = ∅ := by
  simp [Blk.load, Sym2.mk_isDiag_iff]

/-! ## A triangle plus an isolated sampled vertex -/

/-- The triangle `{0, 1, 2}` on `Fin 4`, with `3` isolated. -/
private def triPlusIsolated : Sym2 (Fin 4) → Bool :=
  fun e => decide (e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 4))))

private theorem not_adj_three (u : Fin 4) : ¬ (graphOf triPlusIsolated).Adj 3 u := by
  rw [adj_graphOf]
  revert u
  decide

/-- With the sample `{3}`, no triangle meets the sample: the witness is residual. -/
example : ∃ u v w, triWit triPlusIsolated {3} = some (.res u v w) := by
  have hx : triDetect 4 triPlusIsolated = true :=
    (triDetect_eq_true_iff _).mpr ⟨0, 1, 2, isTri_graphOf_iff.mpr (by decide)⟩
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx {3}
  cases ω with
  | meet z u v =>
    obtain ⟨hz, h⟩ := hok
    rw [Finset.mem_singleton] at hz
    subst hz
    exact absurd h.1 (not_adj_three u)
  | res u v w => exact ⟨u, v, w, hω⟩

/-- The triangle's edge `01` is a residual candidate for its third vertex `2`. -/
example : s(0, 1) ∈ candPairs (graphOf triPlusIsolated) {3} Finset.univ 2 := by
  rw [mk_mem_candPairs_iff]
  refine ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, ?_, ?_, ?_⟩
  · rw [adj_graphOf]; decide
  · rw [adj_graphOf]; decide
  · intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    exact fun h => not_adj_three 0 h.1

/-! ## `K₄` with a singleton sample -/

/-- With the sample `{3}`, each edge of the triangle `{0, 1, 2}` has the common neighbour `3` in
the sample, so none of them is a residual candidate, for any `w`. -/
example (w : Fin 4) :
    s(0, 1) ∉ candPairs (graphOf (complete 4)) {3} Finset.univ w ∧
      s(1, 2) ∉ candPairs (graphOf (complete 4)) {3} Finset.univ w ∧
      s(0, 2) ∉ candPairs (graphOf (complete 4)) {3} Finset.univ w := by
  simp only [mk_mem_candPairs_iff, adj_complete, Finset.mem_singleton, forall_eq]
  revert w
  decide

/-- The witness of `K₄` for the sample `{3}` meets the sample. -/
example : ∃ z u v, triWit (complete 4) {3} = some (.meet z u v) := by
  have hx : triDetect 4 (complete 4) = true :=
    (triDetect_eq_true_iff _).mpr ⟨0, 1, 2, isTri_complete (by decide) (by decide) (by decide)⟩
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx {3}
  cases ω with
  | meet z u v => exact ⟨z, u, v, hω⟩
  | res u v w =>
    exact absurd (isTri_complete (by decide) (by decide) (by decide))
      (hok.1 3 (Finset.mem_singleton_self 3) 0 1)

/-! ## The standard oracle at `N = 2` -/

/-- At `N = 2` the standard oracle has a single index, the pair `{0, 1}`. -/
example : ∀ e : OffDiag 2, e.1 = s(0, 1) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The standard-model detector exists at `N = 2`. -/
example : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (A : QuantumQueryComplexity.Plain.PAlg (OffDiag 2) Bool W) (t : ℕ),
      (t : ℝ) ≤ detUpperConst * (2 : ℝ) ^ ((5 : ℝ) / 4) ∧
      ∀ G : SimpleGraph (Fin 2),
        2 / 3 ≤ goodProb A.readout (fun b => IsDetectOut G b) (A.state (offRead G) t) := by
  simpa using detection_upper_plain (N := 2) le_rfl

/-! ## The zero-query detector at `N = 0` -/

/-- On no vertices the detection cost is `0`. -/
theorem detCost_zero : detCost 0 = 0 := by
  have h := detCost_upper 0
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero] at h
  exact_mod_cast le_antisymm h (Nat.cast_nonneg _)

/-- So some XOR algorithm detects triangles on no vertices with no query. -/
example : 0 ∈ XorQueryCounts (id : (Sym2 (Fin 0) → Bool) → Sym2 (Fin 0) → Bool)
    (triDetect 0) (1 / 3) := by
  have h := detCost_mem 0
  rwa [detCost_zero] at h

/-! ## A one-edge subset stage

The plan's first integration test (step 3): the inner subset stage alone, with a continuation
that has a single candidate edge, checked through its four stage costs and through the library's
cross sum. Twelve vertices, sample `{7}`, outer set `{0, …, 5}`, inner subsets of size `b = 3`, and
`w = 6`, whose only neighbours are the marked vertices `0` and `1`. So `01` is the unique candidate,
in exactly the four inner subsets containing `0` and `1`. In units of `16/(12·210·4) = 1/630` the
four negative stage costs are `18, 30, 60, 4`, and `subsetStage_le` bounds their total. With the
positive flow spread evenly over the four starting sets `{t}`, `t ∈ {2, …, 5}`, the library's
`ArcSystem.cross` of the stage is exactly one. (Adapted from the round-1 audit's probe.)
-/

namespace SubsetStageCheck

open Finset

-- Fix one incoming outer record. Vertices 0 and 1 are marked. On the negative
-- input they are the only neighbors of 6, and the sampled vertex 7 is isolated.
abbrev V := Fin 12
def outer : Finset V := {0, 1, 2, 3, 4, 5}
def sample : Finset V := {7}
def edge : Sym2 V := s(0, 1)
def y : Sym2 V → Bool := fun e => decide (e ∈ ({s(6, 0), s(6, 1)} : Finset (Sym2 V)))
def x : Sym2 V → Bool := fun e => if e = edge then true else y e

/-- The sizes `n = 12`, `s = 1`, `a = 6`, `b = 3` are admissible. -/
theorem admissible : Sizes 12 1 6 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem neighbors (u : V) : (graphOf y).Adj 6 u ↔ u = 0 ∨ u = 1 := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  revert u
  decide

private theorem isolated (u : V) : ¬ (graphOf y).Adj 7 u := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  revert u
  decide

theorem unique_candidate (B : Finset V) (e : Sym2 V) :
    e ∈ candPairs (graphOf y) sample B 6 ↔ e = edge ∧ 0 ∈ B ∧ 1 ∈ B := by
  induction e using Sym2.ind with
  | h u v =>
    have h01 : (0 : V) ≠ 1 := by decide
    simp only [mk_mem_candPairs_iff, neighbors, sample, mem_singleton, forall_eq,
      isolated, false_and, not_false_eq_true, and_true, edge, Sym2.eq_iff]
    aesop

noncomputable abbrev sys := triSys 12 1 6 3

-- Normalization of the four public block kinds on their legal index sets.
-- One unit of conductance is 16/(12·210·4) = 1/630.
theorem conductances {Z T B : Finset V} {u v : V} (e : Sym2 V)
    (hZ : Z ∈ outer.powersetCard 1) (hT : T ∈ outer.powersetCard 2)
    (hB : B ∈ outer.powersetCard 3) (hu : u ∈ outer \ Z) (hv : v ∈ outer \ T) :
    sys.condOf (.iSetup sample outer 6 Z) y = 3 / 630 ∧
    sys.condOf (.iAdd1 sample outer 6 Z u) y = 1 / 630 ∧
    sys.condOf (.iAdd2 sample outer 6 T v) y = 1 / 630 ∧
    sys.condOf (.fin sample outer 6 B e) y =
      (if e = edge ∧ 0 ∈ B ∧ 1 ∈ B then 1 / 630 else 0) := by
  obtain ⟨hZs, hZc⟩ := mem_powersetCard.mp hZ
  obtain ⟨hTs, hTc⟩ := mem_powersetCard.mp hT
  obtain ⟨hBs, hBc⟩ := mem_powersetCard.mp hB
  have hX : sample.card = 1 := by decide
  have hA : outer.card = 6 := by decide
  have hr := candPairs_fillRec y
    (union_subset_union (crossEdges_mono (X := sample) hBs) (subset_refl (crossEdges {6} B)))
  norm_num [sys, triSys, BlockSys.condOf, Blk.cond, Blk.inn, hX, hA, hZs, hZc, hTs, hTc,
    hBs, hBc, hu, hv, hr, unique_candidate, kS, pO, pI, Nat.choose]

-- Sum the lengths times their conductances, in units of 1/630. The continuation
-- term uses the unique_candidate identity and the final block's singleton load.
theorem four_stage_costs_in_units :
    ((∑ Z ∈ outer.powersetCard 1, (Blk.iSetup sample outer 6 Z).load.card * 3),
     (∑ Z ∈ outer.powersetCard 1, ∑ u ∈ outer \ Z, (Blk.iAdd1 sample outer 6 Z u).load.card),
     (∑ T ∈ outer.powersetCard 2, ∑ v ∈ outer \ T, (Blk.iAdd2 sample outer 6 T v).load.card),
     (∑ B ∈ outer.powersetCard 3, if 0 ∈ B ∧ 1 ∈ B then
        (Blk.fin sample outer 6 B edge).load.card else 0)) = (18, 30, 60, 4) := by decide

-- Feed the nonconstant continuation into Theorem 4.2 itself. Its mean is 4/20.
-- Here 4/P_i = 1, so the outer multiplier 1/630 has been removed.
theorem normalized_stage_bound :
    ((∑ _Z ∈ outer.powersetCard 1, (3 : ℝ))
      + (∑ Z ∈ outer.powersetCard 1, ∑ _u ∈ outer \ Z, (1 : ℝ))
      + (∑ T ∈ outer.powersetCard 2, ∑ _v ∈ outer \ T, (1 : ℝ))
      + (∑ B ∈ outer.powersetCard 3, if 0 ∈ B ∧ 1 ∈ B then (1 : ℝ) else 0))
      ≤ 1744 / 5 := by
  let H (B : Finset V) : ℝ := if 0 ∈ B ∧ 1 ∈ B then 1 else 0
  have h := subsetStage_le outer (k := 3) (by decide) (by decide) (S := 3) (T := 1)
    (fun _ => 3) (fun _ _ => 1) (fun _ _ => 1) H
    (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    (fun B _ => by dsimp [H]; split <;> norm_num)
  have hc : (∑ B ∈ outer.powersetCard 3, H B) = 4 := by
    have hn : (∑ B ∈ outer.powersetCard 3, if 0 ∈ B ∧ 1 ∈ B then 1 else 0 : ℕ) = 4 := by decide
    simpa [H] using congrArg (Nat.cast : ℕ → ℝ) hn
  have hsize : outer.card = 6 := by decide
  norm_num [hsize, hc, Nat.choose] at h
  change _ + _ + _ + (∑ B ∈ outer.powersetCard 3, H B) ≤ _
  rw [hc]
  norm_num [hsize, Nat.choose]
  exact h

private def innerPath (t : V) : List (Blk 12) :=
  [.iSetup sample outer 6 {t}, .iAdd1 sample outer 6 {t} 0,
   .iAdd2 sample outer 6 {0, t} 1, .fin sample outer 6 {1, 0, t} edge]

private theorem agreement (D : Finset (Sym2 V)) :
    agree D x y = if edge ∈ D then 0 else 1 := by
  by_cases he : edge ∈ D
  · have h : ¬ ∀ i ∈ D, x i = y i := by
      intro hall
      have hxy := hall edge he
      rw [show x edge = true by simp [x], show y edge = false by decide] at hxy
      contradiction
    rw [agree, ite_eq_right h, ite_eq_left he]
  · have h : ∀ i ∈ D, x i = y i := by
      intro i hi
      have hne : i ≠ edge := fun hh => he (hh ▸ hi)
      simp [x, hne]
    rw [agree, ite_eq_left h, ite_eq_right he]

private theorem outside (i : V) (h0 : i ≠ 0) (h1 : i ≠ 1) (B : Finset V) :
    edge ∉ crossEdges {i} B := by
  rw [mem_crossEdges]
  rintro ⟨z, hz, u, _, _, he⟩
  obtain rfl := mem_singleton.mp hz
  rw [edge, Sym2.eq_iff] at he
  rcases he with ha | ha
  · exact h0 ha.1
  · exact h1 ha.1

-- The four paths carry equal conditional weights. Their agreement decrements
-- are the block cross terms from BlockSys.arcSys_cross.
theorem conditional_cross :
    ∑ t ∈ ({2, 3, 4, 5} : Finset V), (1 / 4 : ℝ) *
      ((innerPath t).map fun blk => agree (sys.inn blk) x y - agree (sys.out blk) x y).sum = 1 := by
  have he6 := outside 6 (by decide) (by decide)
  have he7 := outside 7 (by decide) (by decide)
  have hd : ¬ edge.IsDiag := by simp [edge, Sym2.mk_isDiag_iff]
  have hp (t : V) : ((innerPath t).map fun blk =>
      agree (sys.inn blk) x y - agree (sys.out blk) x y).sum = 1 := by
    simp [innerPath, sys, triSys, BlockSys.out, Blk.inn, Blk.load, agreement, sample, he6, he7,
      hd]
  have hc : ({2, 3, 4, 5} : Finset V).card = 4 := by decide
  simp only [hp, mul_one, sum_const, hc, nsmul_eq_mul]
  norm_num

private noncomputable def weight (t : V) : ℝ := if t ∈ ({2, 3, 4, 5} : Finset V) then 1 / 4 else 0

-- Measure the cross using the library's ArcSystem.cross with all the positive
-- mass routed through just this subset stage. The original conductances are used.
theorem library_cross :
    (sys.arcSys (triDetect 12) (fun _ => pathMass weight innerPath) 1).cross x y = 1 := by
  have hx : triDetect 12 x = true :=
    (triDetect_eq_true_iff _).mpr ⟨0, 1, 6, isTri_graphOf_iff.mpr (by decide)⟩
  have hy : triDetect 12 y = false := by
    rw [Bool.eq_false_iff, ne_eq, triDetect_eq_true_iff]
    rintro ⟨u, v, w, h⟩
    have no : ∀ i j k : V, ¬ (i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ y s(i,j) = true ∧
        y s(j,k) = true ∧ y s(i,k) = true) := by decide
    exact no u v w (isTri_graphOf_iff.mp h)
  have supported (blk) (hm : pathMass weight innerPath blk ≠ 0) : 0 < sys.condOf blk x := by
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hin : blk ∈ innerPath t := by
      by_contra hh
      simp [hh] at ht
    have hw : t ∈ ({2, 3, 4, 5} : Finset V) := by
      by_contra hh
      simp [weight, hh] at ht
    have hd : edge ∉ sys.inn blk := by
      simp only [innerPath, List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl | rfl <;>
        simp [sys, triSys, Blk.inn, sample, outside 6 (by decide) (by decide),
          outside 7 (by decide) (by decide)]
    have hr : setMask x (sys.inn blk) = setMask y (sys.inn blk) := by
      refine setMask_eq_iff.mpr fun i hi => ?_
      have hne : i ≠ edge := fun hh => hd (hh ▸ hi)
      simp [x, hne]
    rw [BlockSys.condOf, hr, ← BlockSys.condOf]
    have choices : ∀ t ∈ ({2, 3, 4, 5} : Finset V),
        {t} ∈ outer.powersetCard 1 ∧ {0, t} ∈ outer.powersetCard 2 ∧
        {1, 0, t} ∈ outer.powersetCard 3 ∧ 0 ∈ outer \ {t} ∧ 1 ∈ outer \ {0, t} := by decide
    obtain ⟨hZ, hT, hB, hu, hv⟩ := choices t hw
    obtain ⟨c0, c1, c2, c3⟩ := conductances edge hZ hT hB hu hv
    simp only [innerPath, List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl
    · rw [c0]
      norm_num
    · rw [c1]
      norm_num
    · rw [c2]
      norm_num
    · rw [c3]
      norm_num
  rw [sys.arcSys_cross one_ne_zero (triSys_cond_nonneg _ _ _ _) hx hy supported,
    sum_pathMass_mul _ _ (fun t => by simp [innerPath])]
  simp only [weight, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  exact conditional_cross


end SubsetStageCheck
