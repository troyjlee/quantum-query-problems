import QuantumQueryProblems.KDistinctness

/-!
# Endpoint statements of the Element Distinctness search lower bound

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessEndpoints.lean

The endpoints of [Bel26, Theorem 6.10] are restated here in full, with every hypothesis and
constant written out, and each restatement is proved by the theorem it restates. A change that
weakens an endpoint, or changes what it says, breaks this file. The axioms of the endpoints are
checked by `KDistinctnessAxioms.lean`.

The input is a string `x : Fin n → ZMod q`; `IsUniqueCollision x` says that exactly one 2-subset
of `[n]` carries equal values. An output is a subset of `[n]`, valid when it is a pair of equal
elements (`IsKEqual 2 x r`); on the inputs with exactly one such pair, that pair is the only
valid output. Every bound holds for every finite workspace `W`, every algorithm `A` on it and
every query count `t`. The success probability `σ` is the average over the inputs with exactly
one pair of equal elements, written as a sum divided by their number.
-/

open Finset QuantumQueryComplexity QuantumQueryProblems.KDistinctness.Lower

/-! ## Average success -/

/-- **Theorem 6.10**, phase oracle over `Z_q`: for `n ≥ 2` and `q ≥ n²`,
`√σ ≤ (8 + 6 t^{3/2})/n`. -/
example {n q : ℕ} [NeZero q] (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 6 * t * Real.sqrt t) / n :=
  theorem_6_10_zq hn hq A t

/-- **Theorem 6.10**, value oracle: `√σ ≤ (8 + 17 t^{3/2})/n`. -/
example {n q : ℕ} [NeZero q] (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        successProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 17 * t * Real.sqrt t) / n :=
  theorem_6_10_std hn hq A t

/-! ## Constant success -/

/-- **Theorem 6.10**, phase oracle: success `2/3` on every input with exactly one pair of equal
elements needs `n^{2/3}/6` phase queries, for `n ≥ 30` and `q ≥ n²`. -/
example {n q : ℕ} [NeZero q] (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 6 ≤ t :=
  theorem_6_10_zq_two_thirds hn hq A t hA

/-- **Theorem 6.10**, value oracle: `n^{2/3}/12` value queries. -/
example {n q : ℕ} [NeZero q] (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ successProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 12 ≤ t :=
  theorem_6_10_std_two_thirds hn hq A t hA

/-- **Theorem 6.10**, value oracle, as a nonexistence statement: the workspace is chosen together
with the algorithm, after `n` and `q`. -/
example {n q : ℕ} [NeZero q] (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ),
      (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / 12 ∧
      ∀ x : Fin n → ZMod q, IsUniqueCollision x →
        2 / 3 ≤ successProbOn A t id (IsKEqual 2) x := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_6_10_std_two_thirds hn hq A t hA).not_gt ht

/-- **The strict inputs exist**: for `n ≥ 2` and `q ≥ n²` there is an input with exactly one pair
of equal elements, so the averages above are over a nonempty set. -/
example {n q : ℕ} [NeZero q] (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) :
    0 < (univ.filter (IsUniqueCollision (n := n) (q := q))).card :=
  card_uniqueCollision_pos hn hq

/-! ## Concrete workspaces -/

/-- **Theorem 6.10**, value oracle, for algorithms whose workspace has a single basis state. -/
example {n q : ℕ} [NeZero q] (hn : 30 ≤ n) (hq : n ^ 2 ≤ q)
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) (Fin 1)) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ successProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 12 ≤ t :=
  theorem_6_10_std_two_thirds hn hq A t hA
