import QuantumQueryProblems.MinimumCut.Upper.Template
import QuantumQueryProblems.MinimumCut.Upper.Compose
import QuantumQueryProblems.MinimumCut.Upper.ReadAll
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Matrix
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Array

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 19: the quantum query upper bound for minimum cut

Simon Apers and Troy Lee, *Quantum complexity of minimum cut* [AL], Algorithm 6, Theorems 17 and
19, with the corrected threshold of line 5 (`Upper/Template.lean`).

* **Theorem 17** (`theorem_17`): for any oracle, given algorithms with error at most `1/16` each for
  the minimum star (`starMin`, line 1), a `(1 + 1/100)`-cut sparsifier (line 3) and LearnContraction
  for every partition with cap `⌊100 τ n⌋` (line 6), one algorithm returns `λ(G)` and a minimum-cut
  shore with error at most `3/16`, with as many queries as the three together. The three run in
  sequence, the partition of line 6 chosen from the sparsifier (`solves_seq`), and lines 4–5, 7–8
  are free post-processing (`theorem_17_exact`). The paper's error is `1/20` per subroutine, with
  FindMaxWeight as a fourth; here `τ` is a public bound on the ratio of positive weights, so the cap
  needs no extreme weights.
* **The cut edges** (`solves_append_cutEdges`): from a minimum-cut shore `S`, Proposition 14 lists
  `Δ(S)`; it runs after the shore is found, with the error added.
* **Theorem 19** (`theorem_19_matrix`, `theorem_19_array`, and the edge outputs
  `theorem_19_matrix_edges`, `theorem_19_array_edges`): on graphs with `n ≥ 2` vertices whose
  positive weights have ratio at most `τ ≥ 1`, one algorithm returns `λ(G)` and a minimum-cut
  shore (and its cut edges) with error at most `1/4`, within the smaller of the budget of
  Algorithm 6 (`mcBudgetMatrix n τ`, `mcBudgetArray n m τ`, plus Proposition 14 for the edges) and
  the read-all caps `n(n − 1)/2` and `n + 2m` (`Upper/ReadAll.lean`). The array bounds hold for
  every valid neighbour order and a public number `m` of edges.
* **The edgeless array** (`theorem_19_array_zero`, `theorem_19_array_edges_zero`): for `m = 0` the
  answer `(0, {0}, ∅)` is correct, with no query. The budgets above are positive for every `m`, so
  this case is needed for the `Õ(√(mnτ))` bound at `m = 0`.

The budgets are explicit; they are `Õ(n^{3/2} √τ)` and, for `m ≥ 1`, `Õ(√(mnτ))` by the explicit
forms of their parts (`sparsBudget_le`, `enumBudget`, `arrayBudget`); closed polylogarithmic forms
with explicit constants are in `Upper/Closed.lean`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity Sparsifier

variable {n : ℕ}

/-! ## Budgets -/

/-- **The query budget of Algorithm 6 in the adjacency matrix**: FindMinStar
(`findMinStar_matrix`), the sparsifier with `ε = 1/100` and error `1/16` (`sparsify_matrix_u3`),
and LearnContraction with cap `⌊100 τ n⌋` (`learnContraction_matrix`). -/
noncomputable def mcBudgetMatrix (n : ℕ) (τ : ℝ) : ℕ :=
  ⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊ + sparsBudget (n.choose 2) n (1 / 100) (1 / 16)
    + enumBudget (n.choose 2) ⌊100 * τ * n⌋₊

/-- **The query budget of Algorithm 6 in the adjacency array with `m` edges**: FindMinStar
(`findMinStar_array`), the sparsifier with `ε = 1/100` and error `1/16` (`sparsify_array_u3`), and
LearnContraction with cap `⌊100 τ n⌋` (`learnContraction_array`). -/
noncomputable def mcBudgetArray (n m : ℕ) (τ : ℝ) : ℕ :=
  ⌊8192 * (1 + 40 * Real.sqrt ((n : ℝ) * (2 * m + 1)))⌋₊
    + sparsArrayBudget n m (1 / 100) (1 / 16) + arrayBudget n m (2 * ⌊100 * τ * n⌋₊)

/-! ## Theorem 17 -/

section Template

variable {ι σ X C : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype X]
  [DecidableEq C]

/-- **Theorem 17** [AL], for any oracle: if FindMinStar, a `(1 + 1/100)`-cut sparsifier and
LearnContraction with cap `⌊100 τ n⌋` (for every partition) each err with probability at most
`1/16`, Algorithm 6 returns `λ(G)` and a minimum-cut shore with error at most `3/16`, with the sum
of their budgets. The graphs have `n ≥ 2` vertices and their positive weights have ratio at most
`τ`. -/
theorem theorem_17 (read : X → ι → σ) (G : X → WGraph (Fin n)) (dec : C → ℚ) (hn : 2 ≤ n)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v')
    {K q₁ q₂ q₃ : ℕ}
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A q₁ read (fun x => starMin (G x)) (1 / 16))
    (h₂ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A q₂ read (fun x H => IsSparsifierRecs (G x) dec (1 / 100) K H) (1 / 16))
    (h₃ : ∀ P : Finpartition (univ : Finset (Fin n)), ∃ (W : Type) (_ : Fintype W)
      (_ : DecidableEq W) (A : QAlg ι σ (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A q₃ read (fun x => learnContraction (G x) P ⌊100 * τ * n⌋₊) (1 / 16)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (q₁ + q₂ + q₃) read (fun x o => IsMinCutAnswer (G x) o) (3 / 16) := by
  -- line 1
  obtain ⟨W₁, hW₁, hW₁', A₁, hA₁⟩ := h₁
  have s₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (ℚ × Fin n)) W),
      SolvesWithErrorOn A q₁ read (fun x o => o = starMin (G x)) (1 / 16) :=
    ⟨W₁, hW₁, hW₁', A₁, solvesWithErrorOn_eq_iff.2 hA₁⟩
  -- line 3
  obtain ⟨W₂, hW₂, hW₂', A₂, hA₂⟩ := h₂
  have s₂ := solves_seq (R₂ := fun x (p : Option (ℚ × Fin n) × Finset (Sym2 (Fin n) × C × ℕ)) =>
      p.1 = starMin (G x) ∧ IsSparsifierRecs (G x) dec (1 / 100) K p.2) s₁
    (fun o => ⟨W₂, hW₂, hW₂', A₂, fun x hx => (hA₂ x).trans (le_of_eq
      (goodProb_congr _ (fun H => by simp [hx]) _))⟩) (by norm_num)
  -- line 6, with the partition of line 5
  choose W₃ hW₃ hW₃' A₃ hA₃ using h₃
  have s₃ := solves_seq (R₂ := fun x (p : (Option (ℚ × Fin n) × Finset (Sym2 (Fin n) × C × ℕ)) ×
      Option (Finset (Sym2 (Fin n) × ℚ))) =>
      (p.1.1 = starMin (G x) ∧ IsSparsifierRecs (G x) dec (1 / 100) K p.1.2) ∧
        p.2 = learnContraction (G x) (tmplPart dec p.1.2) ⌊100 * τ * n⌋₊) s₂
    (fun o => ⟨W₃ (tmplPart dec o.2), hW₃ _, hW₃' _, A₃ (tmplPart dec o.2), fun x hx => by
      rw [goodProb_congr _ (G₂ := fun L => L = learnContraction (G x) (tmplPart dec o.2)
        ⌊100 * τ * n⌋₊) (fun L => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩) _, goodProb_eq]
      exact hA₃ (tmplPart dec o.2) x⟩) (by norm_num)
  -- lines 4–5 and 7–8
  obtain ⟨W, hW, hW', A, hA⟩ := s₃
  refine ⟨W, hW, hW', A.postcomp fun p => tmplOut p.1.1 (tmplPart dec p.1.2) p.2, ?_⟩
  have hA' := solves_postcomp hA (fun p => tmplOut p.1.1 (tmplPart dec p.1.2) p.2)
    (Good' := fun x o => IsMinCutAnswer (G x) o) fun x p hp => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      rw [h1, h3]
      exact theorem_17_exact (G x) hn dec h2 hτ (hratio x)
  exact hA'.mono (by norm_num)

end Template

/-! ## The cut edges -/

/-- **The cut edges after the shore**: an algorithm returning `λ(G)` and a minimum-cut shore with
error `ε`, followed by an algorithm listing the edges of `Δ(S)` for every minimum-cut shore `S`
with error `ε₄`, returns the value, the shore and its cut edges with error `ε + ε₄`. -/
theorem solves_append_cutEdges {ι σ X V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype X] [Fintype V] [DecidableEq V] {read : X → ι → σ}
    {G : X → WGraph V} {q q₄ : ℕ} {ε ε₄ : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset V) W),
      SolvesWithErrorOn A q read (fun x o => IsMinCutAnswer (G x) o) ε)
    (h₄ : ∀ S : Finset V, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (Sym2 V)) W),
      ∀ x, IsMinShore (G x) S → 1 - ε₄ ≤ A.prob (read x) q₄ (cutEdges (G x) S))
    (hε₄ : 0 ≤ ε₄) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (ℚ × Finset V × Finset (Sym2 V)) W),
      SolvesWithErrorOn A (q + q₄) read (fun x o => IsMinCutAnswerEdges (G x) o) (ε + ε₄) := by
  have s := solves_seq (R₂ := fun x (p : (ℚ × Finset V) × Finset (Sym2 V)) =>
      IsMinCutAnswer (G x) p.1 ∧ p.2 = cutEdges (G x) p.1.2) h
    (fun o => by
      obtain ⟨W, hW, hW', A, hA⟩ := h₄ o.2
      exact ⟨W, hW, hW', A, fun x hx => by
        rw [goodProb_congr _ (G₂ := fun E => E = cutEdges (G x) o.2) (fun E => by simp [hx]) _,
          goodProb_eq]
        exact hA x hx.2⟩) hε₄
  obtain ⟨W, hW, hW', A, hA⟩ := s
  exact ⟨W, hW, hW', A.postcomp fun p => (p.1.1, p.1.2, p.2),
    solves_postcomp hA _ fun x p hp => ⟨hp.1.1, hp.1.2, hp.2⟩⟩

/-- The read-all algorithm solves the edge relation without error. -/
private lemma solves_readAll {ι σ X V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype X] [Fintype V] [DecidableEq V] {read : X → ι → σ}
    {G : X → WGraph V} (hV : 2 ≤ Fintype.card V) {q : ℕ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (ℚ × Finset V × Finset (Sym2 V)) W),
      ComputesWithErrorOn A q read (fun x => canonAnswer (G x)) 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (ℚ × Finset V × Finset (Sym2 V)) W),
      SolvesWithErrorOn A q read (fun x o => IsMinCutAnswerEdges (G x) o) ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  have h1 := solves_postcomp (solvesWithErrorOn_eq_iff.2 hA) id
    (Good' := fun x o => IsMinCutAnswerEdges (G x) o) fun x o ho => by
      rw [id, ho]
      exact canonAnswer_spec (G x) hV
  exact ⟨W, hW, hW', _, h1.mono hε⟩

/-- Forgetting the cut edges. -/
private lemma solves_forget_edges {ι σ X V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype X] [Fintype V] [DecidableEq V] {read : X → ι → σ}
    {G : X → WGraph V} {q : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (ℚ × Finset V × Finset (Sym2 V)) W),
      SolvesWithErrorOn A q read (fun x o => IsMinCutAnswerEdges (G x) o) ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (ℚ × Finset V) W),
      SolvesWithErrorOn A q read (fun x o => IsMinCutAnswer (G x) o) ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  exact ⟨W, hW, hW', A.postcomp fun o => (o.1, o.2.1),
    solves_postcomp hA _ fun x o ho => ⟨ho.1, ho.2.1⟩⟩

/-! ## Theorem 19 -/

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

/-- Algorithm 6 in the adjacency matrix. -/
private lemma alg6_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (mcBudgetMatrix n τ) (fun x => matrixRead code (G x))
        (fun x o => IsMinCutAnswer (G x) o) (3 / 16) :=
  theorem_17 (fun x => matrixRead code (G x)) G dec hn (by linarith) hratio
    (findMinStar_matrix G code dec hdec) (sparsify_matrix_u3 G code dec hdec)
    (fun P => learnContraction_matrix G code dec hdec P _)

/-- Algorithm 6 in the adjacency array. -/
private lemma alg6_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (mcBudgetArray n m τ) (fun x => arrayRead code (G x) (nb x))
        (fun x o => IsMinCutAnswer (G x) o) (3 / 16) :=
  theorem_17 (fun x => arrayRead code (G x) (nb x)) G dec hn (by linarith) hratio
    (findMinStar_array G nb code dec hdec m hnb hm) (sparsify_array_u3 G nb code dec hdec m hnb hm)
    (fun P => learnContraction_array G nb code dec hdec P _ m hnb hm)

/-- **Theorem 19, adjacency matrix** [AL]: on graphs with `n ≥ 2` vertices whose positive weights
have ratio at most `τ ≥ 1`, one algorithm returns `λ(G)` and a minimum-cut shore with error at most
`1/4`, with at most `min (mcBudgetMatrix n τ) (n(n − 1)/2)` matrix queries. -/
theorem theorem_19_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetMatrix n τ) (n.choose 2)) (fun x => matrixRead code (G x))
        (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  rcases le_total (mcBudgetMatrix n τ) (n.choose 2) with hb | hb
  · rw [min_eq_left hb]
    obtain ⟨W, hW, hW', A, hA⟩ := alg6_matrix G code dec hdec hn hτ hratio
    exact ⟨W, hW, hW', A, hA.mono (by norm_num)⟩
  · rw [min_eq_right hb]
    exact solves_forget_edges (solves_readAll (by rwa [Fintype.card_fin])
      (readAll_matrix G code dec hdec) (by norm_num))

/-- **Theorem 19, adjacency array** [AL]: on graphs with `n ≥ 2` vertices and `m` edges whose
positive weights have ratio at most `τ ≥ 1`, one algorithm returns `λ(G)` and a minimum-cut shore
with error at most `1/4`, for every valid neighbour order, with at most
`min (mcBudgetArray n m τ) (n + 2m)` array queries. -/
theorem theorem_19_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A (min (mcBudgetArray n m τ) (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x)) (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  rcases le_total (mcBudgetArray n m τ) (n + 2 * m) with hb | hb
  · rw [min_eq_left hb]
    obtain ⟨W, hW, hW', A, hA⟩ := alg6_array G nb code dec hdec m hnb hm hn hτ hratio
    exact ⟨W, hW, hW', A, hA.mono (by norm_num)⟩
  · rw [min_eq_right hb]
    exact solves_forget_edges (solves_readAll (by rwa [Fintype.card_fin])
      (readAll_array G nb code dec hdec m hnb hm) (by norm_num))

/-- **Theorem 19 with the cut edges, adjacency matrix** [AL, Theorem 19 and Proposition 14]: the
value, a minimum-cut shore and its cut edges with error at most `1/4`, with at most
`min (mcBudgetMatrix n τ + ⌊57344 n √(nτ)⌋) (n(n − 1)/2)` matrix queries. -/
theorem theorem_19_matrix_edges (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A
        (min (mcBudgetMatrix n τ + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2))
        (fun x => matrixRead code (G x)) (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  rcases le_total (mcBudgetMatrix n τ + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2)
    with hb | hb
  · rw [min_eq_left hb]
    have h := solves_append_cutEdges (alg6_matrix G code dec hdec hn hτ hratio)
      (fun S => by
        obtain ⟨W, hW, hW', A, hA⟩ := proposition_14_matrix (X := {x // IsMinShore (G x) S})
          (fun y => G y.1) code dec (fun y => hdec y.1) S hτ (fun y => y.2) (fun y => hratio y.1)
        exact ⟨W, hW, hW', A, fun x hx => hA ⟨x, hx⟩⟩) (by norm_num)
    obtain ⟨W, hW, hW', A, hA⟩ := h
    exact ⟨W, hW, hW', A, hA.mono (by norm_num)⟩
  · rw [min_eq_right hb]
    exact solves_readAll (by rwa [Fintype.card_fin]) (readAll_matrix G code dec hdec)
      (by norm_num)

/-- **Theorem 19 with the cut edges, adjacency array** [AL, Theorem 19 and Proposition 14]: the
value, a minimum-cut shore and its cut edges with error at most `1/4`, for every valid neighbour
order, with at most `min (mcBudgetArray n m τ + ⌊286720 √(mnτ)⌋) (n + 2m)` array queries. -/
theorem theorem_19_array_edges (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A
        (min (mcBudgetArray n m τ + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m))
        (fun x => arrayRead code (G x) (nb x)) (fun x o => IsMinCutAnswerEdges (G x) o)
        (1 / 4) := by
  rcases le_total (mcBudgetArray n m τ + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m)
    with hb | hb
  · rw [min_eq_left hb]
    have h := solves_append_cutEdges (alg6_array G nb code dec hdec m hnb hm hn hτ hratio)
      (fun S => by
        obtain ⟨W, hW, hW', A, hA⟩ := proposition_14_array (X := {x // IsMinShore (G x) S})
          (fun y => G y.1) (fun y => nb y.1) code dec (fun y => hdec y.1) S hτ m
          (fun y => hnb y.1) (fun y => hm y.1) (fun y => y.2) (fun y => hratio y.1)
        exact ⟨W, hW, hW', A, fun x hx => hA ⟨x, hx⟩⟩) (by norm_num)
    obtain ⟨W, hW, hW', A, hA⟩ := h
    exact ⟨W, hW, hW', A, hA.mono (by norm_num)⟩
  · rw [min_eq_right hb]
    exact solves_readAll (by rwa [Fintype.card_fin]) (readAll_array G nb code dec hdec m hnb hm)
      (by norm_num)

/-! ## The edgeless array -/

/-- On an edgeless graph with at least two vertices, `(0, {0}, ∅)` is a correct answer. -/
theorem isMinCutAnswerEdges_edgeless {G : WGraph (Fin n)} (hm : G.edges.card = 0)
    (hn : 2 ≤ n) : IsMinCutAnswerEdges G (0, {⟨0, by omega⟩}, ∅) := by
  have he : G.edges = ∅ := card_eq_zero.1 hm
  have hw : ∀ u v, G.w u v = 0 := fun u v => le_antisymm (not_lt.1 fun h => by
    have : s(u, v) ∈ G.edges := by simp [WGraph.edges, h]
    rw [he] at this
    exact notMem_empty _ this) (G.nonneg u v)
  have hc : ∀ S, cutWeight G S = 0 := fun S => by simp [cutWeight, hw]
  have hshore : IsShore ({⟨0, by omega⟩} : Finset (Fin n)) :=
    ⟨singleton_nonempty _, ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hmin : IsMinShore G {⟨0, by omega⟩} := ⟨hshore, fun T _ => by rw [hc, hc]⟩
  refine ⟨?_, hmin, ?_⟩
  · change (0 : ℚ) = minCut G
    rw [← ((isMinShore_iff G _).1 hmin).2, hc]
  · change ∅ = cutEdges G {⟨0, by omega⟩}
    simp [cutEdges, he]

/-- **Theorem 19 with the cut edges, the edgeless adjacency array**: for `m = 0` and `n ≥ 2`, the
value `0`, the shore `{0}` and no cut edge, with no query and no error. -/
theorem theorem_19_array_edges_zero (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (code : ℚ → C) (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      SolvesWithErrorOn A 0 (fun x => arrayRead code (G x) (nb x))
        (fun x o => IsMinCutAnswerEdges (G x) o) 0 := by
  have h := computesWithErrorOn_const (fun x => arrayRead code (G x) (nb x))
    ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n))))
    (f := fun _ => ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n)))))
    (fun _ => rfl) le_rfl
  exact ⟨Unit, inferInstance, inferInstance, _, solves_postcomp (solvesWithErrorOn_eq_iff.2 h) id
    (Good' := fun x o => IsMinCutAnswerEdges (G x) o) fun x o ho => by
      rw [id, ho]
      exact isMinCutAnswerEdges_edgeless (hm x) hn⟩

/-- **Theorem 19, the edgeless adjacency array**: for `m = 0` and `n ≥ 2`, the value `0` and the
shore `{0}`, with no query and no error. -/
theorem theorem_19_array_zero (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (ℚ × Finset (Fin n)) W),
      SolvesWithErrorOn A 0 (fun x => arrayRead code (G x) (nb x))
        (fun x o => IsMinCutAnswer (G x) o) 0 :=
  solves_forget_edges (theorem_19_array_edges_zero G nb code hm hn)

end QuantumQueryProblems.MinimumCut.Upper
