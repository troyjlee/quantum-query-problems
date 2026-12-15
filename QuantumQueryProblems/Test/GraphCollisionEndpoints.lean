import QuantumQueryProblems.GraphCollision

/-!
# Endpoint statements of the graph collision bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/GraphCollisionEndpoints.lean

This file checks [CGKLPZ26, Theorems 6.1, 1.2 and 1.1], the five-eighths and thirteen
twenty-firsts algorithms, and the total and promised tree lower bounds.
A change that weakens an endpoint, or changes what it says, breaks this file. The axioms of the
endpoints are checked by `GraphCollisionAxioms.lean`.

The graph is known; the input `x : V → Bool` marks vertices, and only the marks are queried. The
function is total: `graphCollision G x = true` iff some edge of `G` has both endpoints marked.
The lower bounds quantify over every finite workspace and algorithm. The upper bounds give
a single algorithm for each graph. `ComputesWithErrorOn A t id f (1/3)` says that
after `t` queries to the library's value oracle, `A` announces `f x` with probability at least
`2/3` on every input `x`; `XorComputesWithErrorOn` is the same with the Boolean XOR oracle. The
logarithm is natural (`Real.log`).

The upper bound (Theorem 1.1) is existential: for every known graph `G` on a finite vertex type
with `n` vertices, some algorithm on some finite workspace, chosen before the input (it may depend
on `G`, not on `x`), computes graph collision with the stated error on every input, with an
explicit number of value queries.
-/

open Finset QuantumQueryComplexity QuantumQueryProblems.GraphCollision
  QuantumQueryProblems.GraphCollision.Lower

/-! ## Theorem 6.1: the incidence graph over a finite field -/

/-- **Theorem 6.1**, value oracle: for every finite field `F` with `q ≥ 2^20` elements, graph
collision on the point–line incidence graph `G_q` (`2q²` vertices) needs `q √(ln q)/5000`
queries. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 5000 ≤ t :=
  theorem_6_1 hq A t hA

/-- **Theorem 6.1**, XOR oracle: `q √(ln q)/10000` queries. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 10000 ≤ t :=
  theorem_6_1_xor hq A t hA

/-- **Theorem 6.1**, bounded-error query complexity (value oracle). -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 5000 ≤
      boundedErrorQQuery (graphCollision (incGraph F)) :=
  theorem_6_1_boundedErrorQQuery hq

/-- **Theorem 6.1**, bounded-error query complexity (XOR oracle). -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 10000 ≤
      xorQQueryOn id (graphCollision (incGraph F)) (1 / 3) :=
  theorem_6_1_xorQQuery hq

/-- **Theorem 6.1**, value oracle, as a nonexistence statement: the workspace is chosen together
with the algorithm, after the field. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (IncVertex F) Bool Bool W)
        (t : ℕ),
      (t : ℝ) < (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 5000 ∧
      ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_6_1 hq A t hA).not_gt ht

/-- **Theorem 6.1 with isolated vertices**: the bound for `G_q` embedded into any finite vertex
type. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F)
    {V : Type} [Fintype V] [DecidableEq V] (e : IncVertex F ↪ V) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg V Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision ((incGraph F).map e)) (1 / 3)) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 5000 ≤ t :=
  theorem_6_1_map hq e A t hA

/-- `G_q` has `2q²` vertices, all of degree `q`. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (IncVertex F) = 2 * Fintype.card F ^ 2 ∧
      ∀ v, (incGraph F).degree v = Fintype.card F :=
  ⟨card_incVertex F, degree_incGraph F⟩

/-! ## Theorem 1.2: every large number of vertices -/

/-- **Theorem 1.2**, value oracle: for every `n ≥ 2^41`, graph collision on `hardGraph n`, a graph
on `Fin n` that depends only on `n`, needs `√(n ln n)/30000` queries. -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    Real.sqrt (n * Real.log n) / 30000 ≤ t :=
  theorem_1_2 hn A t hA

/-- **Theorem 1.2**, XOR oracle: `√(n ln n)/60000` queries. -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    Real.sqrt (n * Real.log n) / 60000 ≤ t :=
  theorem_1_2_xor hn A t hA

/-- **Theorem 1.2**, bounded-error query complexity (value oracle). -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    Real.sqrt (n * Real.log n) / 30000 ≤ boundedErrorQQuery (graphCollision (hardGraph n)) :=
  theorem_1_2_boundedErrorQQuery hn

/-- **Theorem 1.2**, bounded-error query complexity (XOR oracle). -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    Real.sqrt (n * Real.log n) / 60000 ≤ xorQQueryOn id (graphCollision (hardGraph n)) (1 / 3) :=
  theorem_1_2_xorQQuery hn

/-- **Theorem 1.2** in the form of the paper, with the quantifiers in order: constants, a
threshold, then for each `n` a graph, and only then the workspace and the algorithm. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
        ComputesWithErrorOn A t id (graphCollision G) (1 / 3) →
          c * Real.sqrt (n * Real.log n) ≤ t := by
  refine ⟨1 / 30000, by norm_num, 2 ^ 41, fun n hn => ?_⟩
  obtain ⟨G, hG, h⟩ := theorem_1_2_exists hn
  exact ⟨G, hG, fun A t hA => by rw [one_div_mul_eq_div]; exact h A t hA⟩

/-- **Theorem 1.2**, value oracle, as a nonexistence statement: the graph is fixed first; then no
workspace and algorithm beat the bound. -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
      (t : ℝ) < Real.sqrt (n * Real.log n) / 30000 ∧
      ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_1_2 hn A t hA).not_gt ht

/-! ## The hard graph -/

/-- **The hard graph is the incidence graph over the field of order `2^m`, padded**: for `n ≥ 8`,
with `m = gcExp n`, `2 · 4^m ≤ n < 8 · 4^m`, the field has `2^m` elements, `hardGraph n` is
`G_{2^m}` embedded into `Fin n`, every vertex has degree `2^m` or `0`, and exactly `2 · 4^m`
vertices are not isolated. For `n ≥ 2^41`, `m ≥ 20`. -/
example {n : ℕ} (hn : 8 ≤ n) :
    2 * 4 ^ gcExp n ≤ n ∧ n < 8 * 4 ^ gcExp n ∧
      Fintype.card (hardField n) = 2 ^ gcExp n ∧
      (∃ e : IncVertex (hardField n) ↪ Fin n, hardGraph n = (incGraph (hardField n)).map e) ∧
      (∀ i, (hardGraph n).degree i = 2 ^ gcExp n ∨ (hardGraph n).degree i = 0) ∧
      (univ.filter fun i => (hardGraph n).degree i ≠ 0).card = 2 * 4 ^ gcExp n :=
  ⟨two_mul_four_pow_gcExp_le (by omega), lt_eight_mul_four_pow_gcExp n, card_hardField hn,
    hardGraph_eq_map hn, degree_hardGraph hn, card_filter_degree_hardGraph hn⟩

/-- `m ≥ 20` for `n ≥ 2^41`, so the field has at least `2^20` elements. -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) : 20 ≤ gcExp n := twenty_le_gcExp hn

/-! ## Concrete workspaces -/

/-- **Theorem 6.1**, value oracle, for algorithms whose workspace has a single basis state. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : 2 ^ 20 ≤ Fintype.card F)
    (A : QAlg (IncVertex F) Bool Bool (Fin 1)) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * Real.sqrt (Real.log (Fintype.card F)) / 5000 ≤ t :=
  theorem_6_1 hq A t hA

/-- **Theorem 1.2**, value oracle, for algorithms with a workspace of `2^10` basis states. -/
example {n : ℕ} (hn : 2 ^ 41 ≤ n) (A : QAlg (Fin n) Bool Bool (Fin (2 ^ 10))) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    Real.sqrt (n * Real.log n) / 30000 ≤ t :=
  theorem_1_2 hn A t hA

/-! ## Theorem 1.1: the upper bound -/

/-- **Theorem 1.1**, value oracle: for every known graph `G` on a finite vertex type with `n`
vertices and every `ε > 0`, some algorithm on a finite workspace computes graph collision with
error at most `ε` on every input with `⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` queries. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A
        ⌈10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
          (1 + Real.log (Fintype.card V + 1)) ^ 20 * (1 + Real.log (1 / ε))⌉₊
        id (graphCollision G) ε :=
  Upper.theorem_1_1 G hε0

/-- **Theorem 1.1** as an outcome law: one algorithm, chosen before the input, with
`⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉` queries accepts every positive input and rejects
every negative input, each with probability at least `1 − ε`. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        ⌈10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
          (1 + Real.log (Fintype.card V + 1)) ^ 20 * (1 + Real.log (1 / ε))⌉₊ P ∧
      (∀ x, HasCollision G x → 1 - ε ≤ P x true) ∧
      ∀ x, ¬ HasCollision G x → 1 - ε ≤ P x false :=
  Upper.exists_upper G hε0

/-- **Theorem 1.1**, bounded-error query complexity (value oracle): at most the budget at
`ε = 1/3`, `⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln 3)⌉`. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    boundedErrorQQuery (graphCollision G) ≤
      ⌈10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
        (1 + Real.log (Fintype.card V + 1)) ^ 20 * (1 + Real.log (1 / (1 / 3 : ℝ)))⌉₊ :=
  Upper.theorem_1_1_boundedErrorQQuery G

/-- **Theorem 1.1** on `Fin n`, value oracle. -/
example (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W),
      ComputesWithErrorOn A
        ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
          (1 + Real.log (1 / ε))⌉₊
        id (graphCollision G) ε := by
  have h := Upper.theorem_1_1 G hε0
  rw [Fintype.card_fin] at h
  exact h

/-- **Theorem 1.1** on `Fin n`, XOR oracle: twice the budget. -/
example (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W),
      XorComputesWithErrorOn A
        (2 * ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
          (1 + Real.log (1 / ε))⌉₊)
        id (graphCollision G) ε := by
  have h := Upper.theorem_1_1_xor G hε0
  rw [Fintype.card_fin] at h
  exact h

/-- **Theorem 1.1** on `Fin n`, bounded-error query complexity (value oracle), for every `n`. -/
example (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      3 * 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 := by
  have h := Upper.theorem_1_1_real G
  rw [Fintype.card_fin] at h
  exact h

/-- **Theorem 1.1** on `Fin n`, bounded-error query complexity (XOR oracle). -/
example (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    xorQQueryOn id (graphCollision G) (1 / 3) ≤
      2 * ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
        (1 + Real.log (1 / (1 / 3 : ℝ)))⌉₊ := by
  have h := Upper.theorem_1_1_xorQQuery G
  rw [Fintype.card_fin] at h
  exact h

/-- **Theorem 1.1 with high probability** on `Fin n`: for each `a : ℕ`, error at most `n^{-a}` with
`⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` value queries. -/
example (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W),
      ComputesWithErrorOn A
        ⌈10 ^ 39 * ((a : ℝ) + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21⌉₊
        id (graphCollision G) ((n : ℝ) ^ (-(a : ℝ))) := by
  have h := Upper.theorem_1_1_high_probability G a
  rw [Fintype.card_fin] at h
  exact h

/-- **Theorem 1.1** in the form of the paper, `Q(gc_G) = O(n^{11/17} log^{20} n)`, with the
quantifiers in order: a constant first; then for each `n` and each graph on `Fin n`, one algorithm,
chosen before the input, with error at most `1/3` on every input. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
      (t : ℝ) ≤ C * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 ∧
      ComputesWithErrorOn A t id (graphCollision G) (1 / 3) := by
  refine ⟨3 * 10 ^ 39, by norm_num, fun n G _ => ?_⟩
  obtain ⟨W, hW, hW', A, hA⟩ := Upper.theorem_1_1 G (ε := 1 / 3) (by norm_num)
  obtain ⟨W', hW2, hW2', B, hB⟩ :
      boundedErrorQQuery (graphCollision G) ∈ QueryCounts id (graphCollision G) (1 / 3) :=
    Nat.sInf_mem ⟨_, mem_queryCounts hA⟩
  have h := Upper.theorem_1_1_real G
  rw [Fintype.card_fin] at h
  exact ⟨W', hW2, hW2', B, _, h, hB⟩

/-! ## The five-eighths improvement -/

section FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One fixed algorithm works simultaneously for every marking of the known graph.
The numerical constant is independent of the graph and the vertex type. -/
example :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W) (t : ℕ),
      (t : ℝ) ≤ (10 ^ 6 * 3 * 5 * 65536 ^ 700 : ℝ) *
        (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) * (1 + Real.log (Fintype.card V + 1)) ^ 2101 ∧
      ComputesWithErrorOn alg t id (graphCollision G) (1 / 16) := by
  obtain ⟨W,fw,dw,alg,h⟩ := Upper.exists_fiveEighths G
  exact ⟨W,fw,dw,alg,_,Upper.fiveEighthsBudget_le _,h⟩

example : (boundedErrorQQuery (graphCollision G) : ℝ) ≤
    (10 ^ 6 * 3 * 5 * 65536 ^ 700 : ℝ) *
      (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) * (1 + Real.log (Fintype.card V + 1)) ^ 2101 :=
  Upper.fiveEighths_real G

example : (xorQQueryOn id (graphCollision G) (1 / 3) : ℝ) ≤
    2 * (10 ^ 6 * 3 * 5 * 65536 ^ 700 : ℝ) *
      (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) * (1 + Real.log (Fintype.card V + 1)) ^ 2101 :=
  Upper.fiveEighths_xor_real G

example {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W) (t : ℕ),
      (t : ℝ) ≤ 8 * (1 + Real.log (1 / ε)) *
        (Upper.fiveEighthsConstant * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) *
          (1 + Real.log (Fintype.card V + 1)) ^ 2101) ∧
      ComputesWithErrorOn alg t id (graphCollision G) ε := by
  obtain ⟨W,fw,dw,alg,h⟩ := Upper.fiveEighths_error G he
  exact ⟨W,fw,dw,alg,_,Upper.fiveEighthsErrorBudget_le _ he he1,h⟩

example (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W) (t : ℕ),
      (t : ℝ) ≤ 8 * Upper.fiveEighthsConstant * (a + 1 : ℝ) *
        (Fintype.card V : ℝ) ^ ((5 : ℝ) / 8) * (1 + Real.log (Fintype.card V + 1)) ^ 2102 ∧
      ComputesWithErrorOn alg t id (graphCollision G) ((Fintype.card V + 1 : ℝ) ^ (-(a : ℝ))) := by
  obtain ⟨W,fw,dw,alg,h⟩ := Upper.fiveEighths_high_probability G a
  exact ⟨W,fw,dw,alg,_,Upper.fiveEighthsHighBudget_le _ _,h⟩

/-- The rectangular theorem with the graph hypotheses stated directly.
No assumption is made on how many edges have marked endpoints. -/
example (A B : Finset V) (hd : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {X Y : ℝ} (hy : 1 ≤ Y) (hxy : Y ≤ X) (ha : (A.card : ℝ) ≤ X) (hb : (B.card : ℝ) ≤ Y) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      Upper.fiveEighthsConstant *
        max (Real.sqrt X) (X ^ ((3 : ℝ) / 8) * Y ^ ((1 : ℝ) / 4)) *
        (1 + Real.log (Fintype.card V + 1)) ^ 2101 :=
  Upper.fiveEighths_rectangular ⟨hd,hbip⟩ (Or.inl ⟨ha,hb⟩) hy hxy

end FiveEighths

/-! ## Thirteen twenty-firsts on all known graphs -/

section
open QuantumQueryProblems.GraphCollision.Upper

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
    ComputesWithErrorOn alg (thirteenTwentyFirstsBudget (Fintype.card V))
      id (graphCollision G) (1 / 16) :=
  exists_thirteenTwentyFirsts G

example : (boundedErrorQQuery (graphCollision G) : ℝ) ≤
    (10 ^ 7 * 10 ^ 7 * 3 * 65536 ^ 4700 : ℝ) * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
      (1 + Real.log (Fintype.card V + 1)) ^ 14102 :=
  thirteenTwentyFirsts_real G

example : (xorQQueryOn id (graphCollision G) (1 / 3) : ℝ) ≤
    2 * thirteenTwentyFirstsConstant * (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) *
      (1 + Real.log (Fintype.card V + 1)) ^ 14102 :=
  thirteenTwentyFirsts_xor_real G

example {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W),
      ComputesWithErrorOn alg
        (4 * (⌈2 * Real.log (1 / ε)⌉₊ + 1) * thirteenTwentyFirstsBudget (Fintype.card V))
        id (graphCollision G) ε :=
  thirteenTwentyFirsts_error G he

example (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (alg : QAlg V Bool Bool W) (t : ℕ),
      (t : ℝ) ≤ 8 * thirteenTwentyFirstsConstant * (a + 1 : ℝ) *
        (Fintype.card V : ℝ) ^ ((13 : ℝ) / 21) * (1 + Real.log (Fintype.card V + 1)) ^ 14103 ∧
      ComputesWithErrorOn alg t id (graphCollision G) ((Fintype.card V + 1 : ℝ) ^ (-(a : ℝ))) := by
  obtain ⟨W,fw,dw,alg,h⟩ := thirteenTwentyFirsts_high_probability G a
  exact ⟨W,fw,dw,alg,_,thirteenTwentyFirstsHighBudget_le _ _,h⟩

example (A B : Finset V) (hd : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {X Y : ℝ} (hy : 1 ≤ Y) (hxy : Y ≤ X) (ha : (A.card : ℝ) ≤ X) (hb : (B.card : ℝ) ≤ Y) :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      thirteenTwentyFirstsConstant *
        max (Real.sqrt X) (X ^ ((8 : ℝ) / 21) * Y ^ ((5 : ℝ) / 21)) *
        (1 + Real.log (Fintype.card V + 1)) ^ 14102 :=
  thirteenTwentyFirsts_rectangular ⟨hd,hbip⟩ (Or.inl ⟨ha,hb⟩) hy hxy

end

/-! ## Tree lower bounds on a bipartite graph for every sufficiently large size -/

section
open Filter TreeGrowth

open Classical in
example {c : ℝ} (hc : c < 1 / (8 * Real.log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      Real.sqrt n * Real.exp (c * (Real.log (Real.log n)) ^ 2) ≤
        boundedErrorQQuery (graphCollision G) :=
  tree_lower hc

open Classical in
example {c : ℝ} (hc : c < 1 / (8 * Real.log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) ∧
      Real.sqrt n * Real.exp (c * (Real.log (Real.log n)) ^ 2) ≤
        QuantumQueryProblems.GraphCollision.Lower.Tree.promisedQueries G :=
  tree_promise hc

example : Tendsto loss atTop (nhds 0) := loss_tendsto

open Classical in
example : ∀ᶠ n : ℕ in atTop, (∃ f : Fin n → Bool, ∀ u v, (family n).Adj u v → f u ≠ f v) ∧
    Real.sqrt n * Real.exp ((1 / (8 * Real.log 2) - loss n) * (Real.log (Real.log n)) ^ 2) ≤
      QuantumQueryProblems.GraphCollision.Lower.Tree.promisedQueries (family n) ∧
    QuantumQueryProblems.GraphCollision.Lower.Tree.promisedQueries (family n) ≤
      boundedErrorQQuery (graphCollision (family n)) := by
  filter_upwards [family_asymptotic] with n hn
  exact ⟨family_bipartite n,hn,family_total n⟩

open Classical in
example : ∀ᶠ n : ℕ in atTop, Real.sqrt n *
    Real.exp ((1 / (8 * Real.log 2) - loss n) * (Real.log (Real.log n)) ^ 2) ≤
      advPMOn (fun x : {x : Fin n → Bool //
        QuantumQueryProblems.GraphCollision.Lower.Tree.AtMostOne (family n) x} => x.1)
        (fun x => graphCollision (family n) x.1) :=
  family_adversary

open Classical in
example : ∀ᶠ n : ℕ in atTop, Real.sqrt n *
    Real.exp ((1 / (8 * Real.log 2) - loss n) * (Real.log (Real.log n)) ^ 2) ≤
      boundedErrorQQuery (graphCollision (family n)) :=
  family_unrestricted

open Classical in
example (a C : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    C * Real.sqrt n * (Real.log n) ^ a < boundedErrorQQuery (graphCollision G) :=
  tree_superpolylog a C

end
