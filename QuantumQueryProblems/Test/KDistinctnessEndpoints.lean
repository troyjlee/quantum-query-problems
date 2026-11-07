import QuantumQueryProblems.KDistinctness

/-!
# Endpoint statements of the Element Distinctness and k-distinctness search lower bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessEndpoints.lean

The endpoints of [Bel26, Theorems 6.10 and 6.16] are restated here in full, with every
hypothesis and constant written out, and each restatement is proved by the theorem it restates.
A change that weakens an endpoint, or changes what it says, breaks this file. The axioms of the
endpoints are checked by `KDistinctnessAxioms.lean`.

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

/-! ## Theorem 6.16 (k-distinctness)

`IsUniqueKEqual k x` says that exactly one `k`-subset of `[n]` carries equal values. A hard
partition `P₀` (`IsKDPart k m P₀`) has exactly one block of size `k`, all blocks of size at most
`k`, and at least `m` blocks of each size `ℓ ∈ [1, k − 1]`; its strict inputs (`IsStrictFor P₀`)
are the strings whose level sets have the block sizes of `P₀`. Below
`β = (3·2^{k−2} − 1)/(2^k − 1)` and `D = k 2^{k+3}`. -/

/-- **Theorem 6.16**, phase oracle: for `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`, success `2/3` on
every input with exactly one `k`-subset of equal elements needs `n^β/D^{k+1}` phase queries. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
      ≤ t :=
  theorem_6_16_zq hk hn hq A t hA

/-- **Theorem 6.16**, value oracle: `n^β/(2D^{k+1})` value queries. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t :=
  theorem_6_16_std hk hn hq A t hA

/-- **Theorem 6.16**, value oracle, as a nonexistence statement: the workspace is chosen together
with the algorithm, after `n`, `q` and `k`. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    ¬ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ),
      (t : ℝ) < (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))
          / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)) ∧
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
        2 / 3 ≤ successProbOn A t id (IsKEqual k) x := by
  rintro ⟨W, _, _, A, t, ht, hA⟩
  exact (theorem_6_16_std hk hn hq A t hA).not_gt ht

/-- **The exponent** in Belovs's second form: `β = 3/4 − 1/(4(2^k − 1))`. -/
example {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) = 3 / 4 - 1 / (4 * (2 ^ k - 1)) :=
  kd_exponent_eq hk

/-- **Theorem 6.16 for one orbit**, phase oracle, average success over the strict inputs of a
hard partition with `m ≥ 4k`, for `q ≥ n²`. -/
example {n q k m : ℕ} [NeZero q] {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) :=
  theorem_6_16_profile_zq h hm hq A t

/-- **Theorem 6.16 for one orbit**, value oracle, average success. -/
example {n q k m : ℕ} [NeZero q] {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), successProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 8 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) :=
  theorem_6_16_profile_std h hm hq A t

/-- **Theorem 6.16 for one orbit**, phase oracle, constant success: the numbers of `ℓ`-tuples of
equal elements are known for every `ℓ < k`. -/
example {n q k m : ℕ} [NeZero q] {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t :=
  theorem_6_16_profile_zq_two_thirds h hm hq hnm A t hA

/-- **Theorem 6.16 for one orbit**, value oracle, constant success. -/
example {n q k m : ℕ} [NeZero q] {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (10 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t :=
  theorem_6_16_profile_std_two_thirds h hm hq hnm A t hA

/-- **Hard partitions and their strict inputs exist**: for `2k² ≤ n` there is a hard partition
with `n ≤ 2k²m`, and for `n ≤ q` its strict inputs form a nonempty set, each with exactly one
`k`-subset of equal elements. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) (hq : n ≤ q) :
    ∃ (m : ℕ) (P₀ : Part n), IsKDPart k m P₀ ∧ n ≤ 2 * k ^ 2 * m ∧
      0 < (univ.filter (IsStrictFor (q := q) P₀)).card ∧
      ∀ x : Fin n → ZMod q, IsStrictFor P₀ x → IsUniqueKEqual k x := by
  obtain ⟨m, P₀, h, hnm⟩ := exists_isKDPart hk hn
  exact ⟨m, P₀, h, hnm, card_isStrictFor_pos P₀ hq, fun _ hx => hx.isUniqueKEqual h⟩

/-- **Theorem 6.16**, value oracle, for algorithms whose workspace has a single basis state. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) (Fin 1)) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t :=
  theorem_6_16_std hk hn hq A t hA
