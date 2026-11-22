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
* `K₃` with a sample meeting the triangle: the chosen witness is a triangle through the sample, so
  the path is a single triangle block;
* a triangle plus an isolated sampled vertex: no triangle meets the sample, the witness is
  residual, and the triangle's edge is a residual candidate for its third vertex;
* `K₄` with a singleton sample: the triangle disjoint from the sample has all three of its edges
  filtered out of every `Δ(X, V, w)` (the sampled vertex is a common neighbour of each), while the
  witness meets the sample;
* the standard oracle at `N = 2`, whose index type is the single pair `{0, 1}`;
* the zero-query detector at `N = 0`.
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
