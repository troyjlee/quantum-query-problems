import QuantumQueryProblems.KDistinctness

/-!
# Endpoint statements of the Element Distinctness and k-distinctness bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/KDistinctnessEndpoints.lean

The endpoints of [Bel26, Theorems 6.10 and 6.16] are restated here in full, with every
hypothesis and constant written out, and each restatement is proved by the theorem it restates.
For [Bel12] we restate the feasibility of the Section 6 dual (milestone KU2 of
`docs/kdistinctness/FORMALIZATION_PLAN.md`), the promise dual and Theorem 8 on the promise
(KU3), the search versions and the tight two-sided Theorem 6.16 (KU4), and Theorem 8 for
the total function (KU5, statement frozen in KU0).

The final section checks the polynomial lower bound, dual witnesses, tight exponents and
the Boolean and query bounds for total decision. A change that weakens an endpoint or
changes what it says breaks this file. `KDistinctnessAxioms.lean` checks the axioms.

In the search problem the input is a string `x : Fin n → ZMod q`. The predicate
`IsUniqueCollision x` says that exactly one 2-subset of `[n]` carries equal values.
An output is a subset of `[n]`, valid when it is a pair of equal elements (`IsKEqual 2 x r`).
On inputs with exactly one such pair, that pair is the only valid output.
Every search lower bound holds for every finite workspace `W`, every algorithm `A` on it and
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

/-! ## The upper bound after [Bel12] (KU2–KU5 proved)

`KBounded k x`: every value occurs at most `k` times. `KEqualSet k x r`: `r` is a set of `k`
indices with equal values (over `Z_q` it is `IsKEqual k x r`). Below `β = (3·2^{k−2} − 1)/(2^k − 1)`
and `C_k = (4k)^{4k²}`; the constants are fixed before `n`, the alphabet, the algorithm and the
input. The upper bounds are existential: some algorithm on some finite workspace, chosen before the
input, with the stated number of value queries. -/

namespace KDUpperEndpoints

open QuantumQueryProblems.KDistinctness QuantumQueryProblems.KDistinctness.Upper

/-- **Feasibility of the Section 6 dual** (milestone KU2, proved): for `k ≥ 2`, any part sizes
with `r + k ≤ n` and any positive weights, every positive input on which every value occurs at
most `k` times and every negative input satisfy the dual constraint with value `1`. -/
example {n k : ℕ} {σ : Type} [DecidableEq σ] (hk : 2 ≤ k) (r : ℕ → ℕ)
    (hr : totalSize k r + k ≤ n) (w : Weights) (hw : w.Pos) {x y : Fin n → σ}
    (hx : KBounded k x) (hxp : kdFun k x = true) (hy : kdFun k y = false) :
    (∑ e : Arc n k, if x e.load = y e.load then 0 else
      if state x e = state y e then ∑ c : Fin 2, amp k r w x e c * amp k r w y e c else 0) = 1 :=
  feasible hk r hr w hw hx hxp hy

/-- **The promise dual** [Bel12, Section 6] (milestone KU3, proved): cost at most `C_k n^β` on the
inputs where every value occurs at most `k` times, for every `n` and every finite alphabet. -/
example {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    HasDualOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
      (fun x => kdFun k x.1)
      ((4 * k : ℝ) ^ (4 * k ^ 2) * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))) :=
  hasDualOn_kBounded hk n σ

/-- **Theorem 8 on the promise** (KU3, proved): error `1/16` with `⌊8192 (1 + C_k n^β)⌋` value
queries. -/
example {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ Bool W),
      ComputesWithErrorOn A
        ⌊8192 * (1 + (4 * k : ℝ) ^ (4 * k ^ 2)
          * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)))⌋₊
        (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ) (fun x => kdFun k x.1)
        (1 / 16) :=
  theorem_8_kBounded hk n σ

/-- **Theorem 8 on the promise** (KU3, proved), query complexity at error `1/3`. -/
example {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    (qQueryOn (Subtype.val : {x : Fin n → σ // KBounded k x} → Fin n → σ)
        (fun x => kdFun k x.1) (1 / 3) : ℝ)
      ≤ 8192 * (1 + (4 * k : ℝ) ^ (4 * k ^ 2)
          * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))) :=
  qQueryOn_kBounded_le hk n σ

/-- **Search on the promise** (KU4, proved): `k` equal elements with probability `2/3` on every
positive input where every value occurs at most `k` times, with `⌈2^40 (k + 1)^4 C_k n^β⌉` value
queries. -/
example {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Fin n) σ (Finset (Fin n)) W),
      ∀ x : Fin n → σ, KBounded k x → kdFun k x = true →
        2 / 3 ≤ successProbOn A
          ⌈2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2)
            * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊
          id (KEqualSet k) x :=
  search_kBounded hk n σ

/-- **Search for the unique `k`-subset over `Z_q`** (KU4, proved), with the success notion of
Theorem 6.16. -/
example {k : ℕ} (hk : 2 ≤ k) (n q : ℕ) [NeZero q] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
        2 / 3 ≤ successProbOn A
          ⌈2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2)
            * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊
          id (IsKEqual k) x :=
  search_uniqueKEqual hk n q

/-- **Theorem 8** [Bel12] (KU5, proved): the total function, error `1/3` on every input, with
`⌈2^60 · 128^k · C_k n^β⌉` value queries, for every finite index type and alphabet. -/
example {k : ℕ} (hk : 2 ≤ k) (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ Bool W),
      ComputesWithErrorOn A
        ⌈2 ^ 60 * 128 ^ k * (4 * k : ℝ) ^ (4 * k ^ 2)
          * (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊
        (id : (ι → σ) → ι → σ) (kdFun k) (1 / 3) :=
  theorem_8 hk ι σ

/-- **Theorem 8** [Bel12] (KU5, proved), query complexity:
`Q_{1/3}(kdFun k) ≤ ⌈2^60 · 128^k · C_k n^β⌉`, for every finite index type (empty included) and
alphabet. -/
example {k : ℕ} (hk : 2 ≤ k) {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] :
    boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k)
      ≤ ⌈2 ^ 60 * 128 ^ k * (4 * k : ℝ) ^ (4 * k ^ 2)
          * (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊ :=
  theorem_8_boundedErrorQQuery hk

/-- **Theorem 8** [Bel12] (KU5, proved), query complexity, for `n ≥ 1`:
`Q_{1/3} ≤ 2^61 · 128^k · C_k n^β`. -/
example {k : ℕ} (hk : 2 ≤ k) {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] (hn : 1 ≤ Fintype.card ι) :
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ)
      ≤ 2 * (2 ^ 60 * 128 ^ k * (4 * k : ℝ) ^ (4 * k ^ 2))
        * (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) :=
  theorem_8_real hk hn

/-- **Theorem 6.16 is tight** (KU4, proved): for `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`, the least
number of value queries finding the unique `k`-subset with success `2/3` is between
`n^β/(2D^{k+1})` and `⌈C''_k n^β⌉`, and the least number of phase queries between `n^β/D^{k+1}` and
`2⌈C''_k n^β⌉`, with `D = k 2^{k+3}` and `C''_k = 2^40 (k + 1)^4 C_k`; both sets of attainable
budgets are nonempty. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    (valueSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (valueSearchBudgets n q k)
        ≤ ⌈2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2)
            * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊ ∧
    (phaseSearchBudgets n q k).Nonempty ∧
      (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      sInf (phaseSearchBudgets n q k)
        ≤ 2 * ⌈2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2)
            * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1))⌉₊ :=
  theorem_6_16_tight hk hn hq

/-- **Theorem 6.16 is tight** (KU4, proved), real form: the least value-oracle budget lies between
`n^β/(2D^{k+1})` and `2 C''_k n^β`, and the least phase-oracle budget between `n^β/D^{k+1}` and
`4 C''_k n^β`. -/
example {n q k : ℕ} [NeZero q] (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
        ≤ ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (valueSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 2 * (2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2))
          * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) ∧
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
        ≤ ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ) ∧
      ((sInf (phaseSearchBudgets n q k) : ℕ) : ℝ)
        ≤ 4 * (2 ^ 40 * (k + 1 : ℝ) ^ 4 * (4 * k : ℝ) ^ (4 * k ^ 2))
          * (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) :=
  theorem_6_16_tight_real hk hn hq

/-- The attainable value-oracle budgets, unfolded: the `t` for which some algorithm on a finite
workspace succeeds with probability `2/3` on every input with exactly one `k`-subset of equal
elements after `t` value queries. -/
example (n q k t : ℕ) [NeZero q] :
    t ∈ valueSearchBudgets n q k ↔ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x → 2 / 3 ≤ successProbOn A t id (IsKEqual k) x :=
  Iff.rfl

/-- The attainable phase-oracle budgets, unfolded. -/
example (n q k t : ℕ) [NeZero q] :
    t ∈ phaseSearchBudgets n q k ↔ ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W),
      ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
        2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x :=
  Iff.rfl

/-- The promise, unfolded. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ] (k : ℕ) (x : ι → σ) :
    KBounded k x ↔ ∀ i, (Finset.univ.filter (fun j => x j = x i)).card ≤ k :=
  Iff.rfl

/-- The search relation, unfolded. -/
example {ι σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ] (k : ℕ) (x : ι → σ)
    (r : Finset ι) :
    KEqualSet k x r ↔ r.card = k ∧ ∀ i ∈ r, ∀ j ∈ r, x i = x j :=
  Iff.rfl

end KDUpperEndpoints

/-! ## Polynomial bounds and the total decision problem -/

namespace KDPolynomialEndpoints

open QuantumQueryProblems.KDistinctness.ApproxDegree
open QuantumQueryProblems.KDistinctness.Upper

variable {k : ℕ} {ε : ℝ}

/-- The minimum is over every real polynomial on the one-hot inputs, with a
positive sign precisely when there is no collision of size k. -/
example (k n R : ℕ) (ε : ℝ) :
    approxDegreeK k n R ε =
      sInf {d : ℕ | ∃ p : MvPolynomial (Fin n × Fin R) ℝ, p.totalDegree ≤ d ∧
        ∀ x : Fin n → Fin R, |evalBool p (oneHot x) -
          (if ∀ a, #{i | x i = a} < k then 1 else -1)| ≤ ε} := by
  simp only [approxDegreeK, eval_ind_oneHot,
    QuantumQueryProblems.KDistinctness.ApproxDegree.Internal.signK_eq]

/-- A degree lower bound on every signed approximant without any additional promise. -/
example (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ k, ∀ R ≥ n,
      ∀ p : MvPolynomial (Fin n × Fin R) ℝ,
      (∀ x : Fin n → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if ∀ a, #{i | x i = a} < k then 1 else -1)| ≤ ε) →
      c * (n : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ p.totalDegree :=
  k_distinctness_lower hk he he'

/-- A witness on all lists with unit norm, sufficient correlation and pure high degree. -/
example (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ k, ∀ R ≥ n, ∀ d : ℕ,
      (d : ℝ) < c * (n : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) →
      ∃ w : (Fin n → Fin R) → ℝ, (∑ x, |w x|) = 1 ∧
        ε < ∑ x, w x * (if ∀ a, #{i | x i = a} < k then 1 else -1) ∧
        ∀ p : MvPolynomial (Fin n × Fin R) ℝ, p.totalDegree ≤ d →
          ∑ x, w x * MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p = 0 :=
  k_distinctness_dual hk he he'

/-- One pair of constants covers the full range n ≥ k and R ≥ n. -/
example (hk : 2 ≤ k) (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n ≥ k, ∀ R ≥ n,
      c * (n : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) ≤ approxDegreeK k n R ε ∧
      (approxDegreeK k n R ε : ℝ) ≤ C * (n : ℝ) ^ (1 - 2 ^ (k - 2) / (2 ^ k - 1) : ℝ) :=
  k_distinctness_tight hk he he'

/-- Restate the gap bound using the uniform sums over the two list classes,
without assuming pointwise accuracy or symmetry. -/
example {n R B : ℕ} {M : ℝ} (hn : 2 ≤ n) (hR : n ≤ R) (hB : 2 ≤ B)
    (hM : 0 < M) (p : MvPolynomial (Fin n × Fin R) ℝ)
    (hb : ∀ x : Fin n → Fin R, (∀ a, #{i | x i = a} ≤ B) →
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p| ≤ M) :
    let S := fun t : ℕ => {x : Fin n → Fin R // ∑ a, Nat.choose #{i | x i = a} 2 = t}
    let μ := fun t => (Fintype.card (S t) : ℝ)⁻¹ * ∑ x : S t,
      MvPolynomial.eval (fun j => if x.val j.1 = j.2 then (1 : ℝ) else 0) p
    Real.sqrt (|μ 1 - μ 0| / M) / 16 *
      min ((n : ℝ) ^ (2 / 3 : ℝ)) (Real.sqrt ((n : ℝ) * B)) ≤ p.totalDegree :=
  two_distinctness_gap hn hR hB hM p hb

/-- Bounded multiplicities, including the endpoint B = 2. -/
example {n R B : ℕ} (hn : 2 ≤ n) (hR : n ≤ R) (hB : 2 ≤ B)
    (he : 0 ≤ ε) (he' : ε < 1) (p : MvPolynomial (Fin n × Fin R) ℝ)
    (ha : ∀ x : Fin n → Fin R, (∀ a, #{i | x i = a} ≤ B) →
      |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
        (if ∀ a, #{i | x i = a} < 2 then 1 else -1)| ≤ ε) :
    Real.sqrt (1 - ε) / 16 * min ((n : ℝ) ^ (2 / 3 : ℝ)) (Real.sqrt ((n : ℝ) * B)) ≤
      p.totalDegree :=
  two_distinctness_capped hn hR hB he he' p ha

example (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ R : ℕ, n ≤ R →
      c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ approxDegreeK 2 n R ε ∧
      (approxDegreeK 2 n R ε : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) :=
  two_distinctness_tight he he'

example (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ R : ℕ, n ≤ R →
      c * (n : ℝ) ^ (5 / 7 : ℝ) ≤ approxDegreeK 3 n R ε ∧
      (approxDegreeK 3 n R ε : ℝ) ≤ C * (n : ℝ) ^ (5 / 7 : ℝ) :=
  three_distinctness_tight he he'

example (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ R : ℕ, n ≤ R →
      c * (n : ℝ) ^ (11 / 15 : ℝ) ≤ approxDegreeK 4 n R ε ∧
      (approxDegreeK 4 n R ε : ℝ) ≤ C * (n : ℝ) ^ (11 / 15 : ℝ) :=
  four_distinctness_tight he he'

example (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 5 ≤ n → ∀ R : ℕ, n ≤ R →
      c * (n : ℝ) ^ (23 / 31 : ℝ) ≤ approxDegreeK 5 n R ε ∧
      (approxDegreeK 5 n R ε : ℝ) ≤ C * (n : ℝ) ^ (23 / 31 : ℝ) :=
  five_distinctness_tight he he'

example (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 6 ≤ n → ∀ R : ℕ, n ≤ R →
      c * (n : ℝ) ^ (47 / 63 : ℝ) ≤ approxDegreeK 6 n R ε ∧
      (approxDegreeK 6 n R ε : ℝ) ≤ C * (n : ℝ) ^ (47 / 63 : ℝ) :=
  six_distinctness_tight he he'

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

example (k : ℕ) (ε : ℝ) : 0 < lowerConst k ε :=
  lowerConst_pos k ε

/-- The native Boolean convention, including alphabets of size exactly n. -/
example (hk : 2 ≤ k) (hn : k ≤ Fintype.card ι) (hσ : Fintype.card ι ≤ Fintype.card σ)
    (he : 0 ≤ ε) (he' : ε < 1 / 2) (p : MvPolynomial (ι × σ) ℝ)
    (ha : ∀ x : ι → σ, |evalBool p (oneHot x) - bit (kdFun k x)| ≤ ε) :
    lowerConst k (2 * ε) *
      (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) ≤ p.totalDegree :=
  degree_lower hk hn hσ he he' p ha

/-- The two-sided total decision bound at error 1/3 in the value-oracle model. -/
example (hk : 2 ≤ k) (hn : k ≤ Fintype.card ι) (hσ : Fintype.card ι ≤ Fintype.card σ) :
    lowerConst k (2 / 3) *
      (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / 2 ≤
        (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ) ∧
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ) ≤
      2 * (2 ^ 60 * 128 ^ k * (4 * k : ℝ) ^ (4 * k ^ 2)) *
        (Fintype.card ι : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) :=
  qQuery_tight hk hn hσ

end KDPolynomialEndpoints
