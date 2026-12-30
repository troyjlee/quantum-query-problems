import QuantumQueryProblems.FourCycle

/-!
# Endpoint statements of the `Ω(N^{13/12})` four-cycle detection lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/QuadraticEndpoints.lean

The endpoints of Theorem 1 of [Ta], The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for
Four-Cycle Detection*, 2026, are restated here in full, with every hypothesis and constant
written out, and each restatement is proved by the theorem it restates. A change that weakens an
endpoint, or changes what it says, breaks this file. The axioms of the endpoints are checked by
`Axioms.lean`.

The input model and the answer are those of the `Ω(N^{19/18})` endpoints, whose elementary
checks (what a four-cycle is, what the adjacency read returns, the public bipartition and its
promise, and what "error at most `1/3` on every input" means) are in `Endpoints.lean`. Every
bound holds for every finite workspace `W`, every algorithm `A` on it and every query count `t`.
Two checks state Theorem 1 as a nonexistence statement, two restate it in the paper's
existential form, and one compares it with the `Ω(N^{19/18})` bound. The intermediate results
that the endpoints combine (the planted finding bound and its constant) are restated too, and
the last checks instantiate the endpoints at concrete workspaces and in the standard XOR model.
-/

open QuantumQueryComplexity QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower
open Finset

/-! ## Theorem 1 of [Ta] -/

/-- **[Ta, Theorem 1]**, four-cycle detection, XOR oracle on `Sym2 (Fin N)`. For `N ≥ 10²⁰`, an
algorithm making `t` queries that outputs whether the graph contains a four-cycle, correctly with
probability at least `2/3` on every `N`-vertex graph, has `N^{13/12}/10¹² ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.detection_lower hN A t hA

/-- **[Ta, Theorem 1]**, four-cycle detection, value oracle: `N^{13/12}/(2·10¹²) ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t :=
  Quadratic.detection_lower_std hN A t hA

/-- **[Ta, Theorem 1]**, public bipartition and at most one four-cycle, XOR oracle on the
cross-edge bits. For `N ≥ 10²⁰`, an algorithm making `t` queries that outputs whether a graph on
the public parts `Fin (N / 2)` and `Fin (N - N / 2)` contains a four-cycle, correctly with
probability at least `2/3` on every such graph with at most one four-cycle, has
`N^{13/12}/10¹² ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.unique_bipartite_detection_lower hN A t hA

/-- **[Ta, Theorem 1]**, public bipartition and at most one four-cycle, value oracle:
`N^{13/12}/(2·10¹²) ≤ t`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t :=
  Quadratic.unique_bipartite_detection_lower_std hN A t hA

/-- **[Ta, Theorem 1]**, XOR oracle, as a nonexistence statement: the workspace is chosen
together with the algorithm, after `N`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ∧
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (Quadratic.detection_lower hN A t hA).not_gt ht

/-- **[Ta, Theorem 1]**, public bipartition, value oracle, as a nonexistence statement. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ∧
      ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
        (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (Quadratic.unique_bipartite_detection_lower_std hN A t hA).not_gt ht

/-! ## Theorem 1 in the words of [Ta] -/

/-- **[Ta, Theorem 1]**, first claim: there are constants `a > 0` and `N₀` such that for every
`N ≥ N₀`, every algorithm deciding four-cycle detection with error at most `1/3` on every
`N`-vertex graph makes at least `a·N^{13/12}` queries. -/
example : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3) → a * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t :=
  Quadratic.theorem_1

/-- **[Ta, Theorem 1]**, second claim: the same for graphs with the known bipartition of sizes
`⌊N/2⌋`, `⌈N/2⌉` and at most one four-cycle. -/
example : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) →
      a * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t :=
  Quadratic.theorem_1_bipartite

/-- **Comparison with the `Ω(N^{19/18})` bound**: for every `N ≥ 1` the new bound is at least the
bound `N^{19/18}/10⁴⁸` of `Lower.detection_lower`, which needs `N ≥ 10⁴⁵`; the new one holds from
`N ≥ 10²⁰` on. -/
example {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_exponent_le h1 (show (19 : ℝ) / 18 ≤ 13 / 12 by norm_num)
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((19 : ℝ) / 18) := by positivity
  calc (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 48 ≤ (N : ℝ) ^ ((19 : ℝ) / 18) / 10 ^ 12 :=
        div_le_div_of_nonneg_left h0 (by norm_num) (by norm_num)
    _ ≤ (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 := by gcongr

/-! ## The results the endpoints combine -/

/-- **The planted finding bound** (milestone Q8), value oracle: for `n ≥ 10¹⁹`, every algorithm
outputting a candidate rectangle finds the planted one with average probability `σ` satisfying
`√σ ≤ (2t + 4)√quadConst · n^{-13/12}`. -/
example {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) W) (t : ℕ) :
    haveI := nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
    Real.sqrt ((posMix n (qOf n)).avgSuccessProb A t (fun ty => ty.2)
        (fun ty o => RectOut n ty.2 o))
      ≤ (2 * (t : ℝ) + 4) * Real.sqrt Quadratic.quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ)) :=
  Quadratic.finding_bound13_params_std hn A t

/-- The constant of the planted finding bound: `quadConst = 16(10⁴ + 2)·2·10⁹ + 16·10¹¹`. -/
example : Quadratic.quadConst = 321664000000000 := by
  unfold Quadratic.quadConst Quadratic.qb13K₁ Quadratic.qb13K₂
  norm_num

/-- `√quadConst ≤ 2·10⁷`. -/
example : Real.sqrt Quadratic.quadConst ≤ 2 * 10 ^ 7 := Quadratic.sqrt_quadConst_le

/-- **The promised square instance**: the masked finder of `Endpoints.lean` against the planted
finding bound. -/
example {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt Quadratic.quadConst
      * (n : ℝ) ^ (-(13 / 12 : ℝ)) :=
  Quadratic.promised_square_bound hn A t hA

/-! ## Concrete workspaces -/

/-- **[Ta, Theorem 1]** for detection algorithms whose workspace has a single basis state. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) (A : QAlg (Sym2 (Fin N)) Bool Bool (Fin 1)) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.detection_lower hN A t hA

/-- **[Ta, Theorem 1]**, public bipartition, for algorithms whose workspace has five basis
states. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N)
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool (Fin 5)) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.unique_bipartite_detection_lower hN A t hA

/-! ## The standard XOR model

The model of [Ta, §3]: the oracle `|e, b, w⟩ ↦ |e, b ⊕ x_e, w⟩` on the pairs of distinct
vertices, with a one-bit answer register. The library's standard model and its equivalence with
the library's XOR model are pinned down in `Endpoints.lean`. -/

open QuantumQueryComplexity.Plain QuantumQueryProblems.FourCycle.Plain

/-- **[Ta, Theorem 1] in the standard model.** -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.detection_lower_plain hN A t hA

/-- **[Ta, Theorem 1] in the standard model**, public bipartition and at most one four-cycle,
on the cross-edge bits. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.unique_bipartite_detection_lower_plain hN A t hA

/-- **[Ta, Theorem 1] in the standard model**, public bipartition and at most one four-cycle,
with the full adjacency oracle on the pairs of distinct vertices of `Fin N`. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  Quadratic.unique_bipartite_detection_lower_plain_offDiag hN A t hA

/-- **[Ta, Theorem 1] in the standard model**, as a nonexistence statement. -/
example {N : ℕ} (hN : 10 ^ 20 ≤ N) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : PAlg (OffDiag N) Bool W) (t : ℕ),
      (t : ℝ) < (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ∧
      PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
        (1 / 3) := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (Quadratic.detection_lower_plain hN A t hA).not_gt ht
