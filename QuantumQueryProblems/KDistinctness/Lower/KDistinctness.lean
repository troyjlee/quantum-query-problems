import QuantumQueryProblems.KDistinctness.Lower.AntiConcentration
import QuantumQueryProblems.KDistinctness.Lower.QueryProfile
import QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness: the search lower bound

[Bel26, Sections 6.1, 6.6, Theorems 6.15 and 6.16]: finding the `k` equal elements in an input
`x ∈ Z_qⁿ` with exactly one `k`-subset of equal elements. For constant `k` and `q ≥ n²`, constant
success needs `Ω(n^{(3·2^{k−2}−1)/(2^k−1)}) = Ω(n^{3/4 − 1/(4(2^k−1))})` queries, even when the
number of `ℓ`-tuples of equal elements is known for every `ℓ < k`.

**The setting.** A hard partition `P₀` (`IsKDPart k m P₀`): one `k`-block, blocks of size at most
`k`, at least `m` blocks of each size `ℓ ∈ [1, k − 1]`. The collections (`Orbit.lean`):
`M_k = Orbit P₀` with the knowledge of finding `k` equal elements (`kKnow k`); `M_ℓ = HlColl P₀ k ℓ`
with the supersets of the highlighted block (`hlKnow hlCollHl`); `M◦_ℓ = UColl P₀ k ℓ`.

**The knowledge** (Theorem 6.15). Write `e_ℓ = 2 − 2^{1−ℓ}` and `D = k 2^{k+3}`. For `t ≤ m`:
* `‖Υ⁺₁ψ'_t‖² ≤ t/m` (`kd_knowOp_one_le`, (6.17), Lemma 6.8 with `s = #singletons of μ₁ ≥ m`);
* `‖Ψ^∂_{ℓ+1}ψ‖² ≤ (k/m)‖Υ⁺_ℓψ‖²` (`kd_gainOp_le`, `kd_gainOp_top_le`, Corollary 6.7: Lemma 6.6
  with `|M_ℓ|/|M_{ℓ+1}| = (ℓ+1)/(s + k − ℓ)` from Claim 6.5);
* `‖Υ⁺_ℓψ'_t‖² ≤ D^{ℓ−1} (t/m)^{e_ℓ}` for `1 ≤ ℓ ≤ k − 1` (`kd_knowledge_level`), by induction
  on `ℓ` with the refined query-gain bound [Bel26, Lemma 6.13] and Lemma 6.14
  (`jNormSq_xiMask_knowOp_le`);
* `‖Υ⁺_kψ'_t‖ ≤ D^k t^{2−2^{1−k}} / m^{3/2−2^{1−k}}` (`kd_knowledge`), by the knowledge bound
  [Bel26, Corollary 3.24], since the refined bound does not apply at the top level.

**The relaxed problem** (`kd_relaxed_zq`): the framework [Bel26, Lemma 3.18] with Theorem 5.4
(`antiConc_singletons`, `b = k`, `s = m`) and Theorem 6.15.

**The strict problem** (`strict_le_relaxed_zq`, [Bel26, Proposition 4.4]): for every partition
`P₀`, `k ≥ 1` and `q ≥ n²`, the average success over the strict inputs of the orbit of `P₀` is at
most twice the relaxed average.

**The endpoints** (Theorem 6.16), with explicit constants:
* for a hard partition with `m ≥ 4k` and `q ≥ n²`, the average success `σ` over its strict
  inputs satisfies `√σ ≤ √(2k(4k)^k n^{k−1}/m^k) + 2D^k t^{2−2^{1−k}}/m^{3/2−2^{1−k}}` with `t`
  phase queries (`theorem_6_16_profile_zq`), and `8D^k` in place of `2D^k` with `t` value
  queries (`theorem_6_16_profile_std`);
* success `2/3` on every strict input of a hard partition with `13k(4k)^k n^{k−1} ≤ m^k` needs
  `m^β/(5D^k)` phase or `m^β/(10D^k)` value queries, `β = (3·2^{k−2}−1)/(2^k−1)`
  (`theorem_6_16_profile_zq_two_thirds`, `theorem_6_16_profile_std_two_thirds`);
* **Theorem 6.16**: for `n ≥ (8k)^{3k}` and `q ≥ n²`, success `2/3` on every input with exactly
  one `k`-subset of equal elements needs `n^β/D^{k+1}` phase queries (`theorem_6_16_zq`) or
  `n^β/(2D^{k+1})` value queries (`theorem_6_16_std`); `β = 3/4 − 1/(4(2^k − 1))`
  (`kd_exponent_eq`).

The output is a subset of `[n]`; it is valid when it is a set of `k` equal elements
(`IsKEqual k`). On an input with exactly one such set, that set is the only valid output.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-! ## The knowledge (Theorem 6.15) -/

/-- **(6.17)** [Bel26, Lemma 6.8 for `M₁` and `M◦₁`]: after `t` phase queries,
`‖Υ⁺₁ψ'_t‖² ≤ t/m`. -/
theorem kd_knowOp_one_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k 1)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := 1)) q) rRead
        rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t)
      ≤ t / m := by
  sorry

/-- **Corollary 6.7** [Bel26, Lemma 6.6 for `M_{ℓ+1}` and `M_ℓ`], for `ℓ + 1 ≤ k − 1`:
`‖Ψ^∂_{ℓ+1}ψ‖² ≤ (k/m)‖Υ⁺_ℓψ‖²`. -/
theorem kd_gainOp_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) [Nonempty (HlColl P₀ k (ℓ + 1))] [Nonempty (HlColl P₀ k ℓ)]
    {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ + 1)) q)
        rRead rType (hlKnow hlCollHl) ψ)
      ≤ (k / m : ℝ) * jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead rType
          (hlKnow hlCollHl) * ψ) := by
  sorry

/-- **Corollary 6.7** at the top [Bel26, Lemma 6.6 for `M_k` and `M_{k−1}`]:
`‖Ψ^∂_kψ‖² ≤ (k/m)‖Υ⁺_{k−1}ψ‖²`, where `M_k` has the knowledge of finding `k` equal elements. -/
theorem kd_gainOp_top_le {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    [Nonempty (HlColl P₀ k (k - 1))] {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
        (kKnow k (orbitPart P₀)) ψ)
      ≤ (k / m : ℝ) * jNormSq (knowOp (unifZ n q)
          (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := k - 1)) q) rRead rType
          (hlKnow hlCollHl) * ψ) := by
  sorry

/-- **The knowledge of `M_ℓ`** [Bel26, proof of Theorem 6.15]: for `1 ≤ ℓ ≤ k − 1` and `t ≤ m`,
`‖Υ⁺_ℓψ'_t‖² ≤ (k 2^{k+3})^{ℓ−1} (t/m)^{2 − 2^{1−ℓ}}`. -/
theorem kd_knowledge_level {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k - 1) [Nonempty (HlColl P₀ k ℓ)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) {t : ℕ} (ht : t ≤ m) :
    jNormSq (knowOp (unifZ n q) (relaxedDist (hlCollPart (P₀ := P₀) (k := k) (ℓ := ℓ)) q) rRead
        rType (hlKnow hlCollHl) * (unifZ n q).jointZqState id A t)
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ (ℓ - 1) * ((t : ℝ) / m) ^ ((2 : ℝ) - 2 / 2 ^ ℓ) := by
  sorry

/-- **k-distinctness, knowledge** [Bel26, Theorem 6.15]: for `t ≤ m` phase queries,
`‖Υ⁺_kψ'_t‖ ≤ (k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem kd_knowledge {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {O W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) O W) {t : ℕ} (ht : t ≤ m) :
    jNorm (knowOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
        (kKnow k (orbitPart P₀)) * (unifZ n q).jointZqState id A t)
      ≤ (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  sorry

/-! ## The relaxed and the strict problem -/

/-- **The relaxed problem** [Bel26, Lemma 3.18 with Theorems 5.4 and 6.15]: for `t + k ≤ m`, an
algorithm making `t` phase queries finds the `k`-block with average probability `σ` satisfying
`√σ ≤ √(k 2^k n^{k−1} / C(m − t, k)) + (k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem kd_relaxed_zq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) {t : ℕ} (ht : t + k ≤ m) :
    Real.sqrt ((relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
        (KEqualOut k (orbitPart P₀)))
      ≤ Real.sqrt (k * 2 ^ k * (n : ℝ) ^ (k - 1) / ((m - t).choose k : ℝ))
        + (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  sorry

/-- **From the strict to the relaxed problem** [Bel26, Proposition 4.4]: for every partition
`P₀`, `k ≥ 1` and `q ≥ n²`, the average success over the strict inputs of the orbit of `P₀` is at
most twice the average success on the relaxed problem. (For `k = 0` it fails: `IsKEqual 0`
accepts `∅`, while `KEqualOut 0` needs a block containing it, and for `n = 0` there is none.) -/
theorem strict_le_relaxed_zq (P₀ : Part n) {k : ℕ} (hk : 1 ≤ k) (hq : n ^ 2 ≤ q) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    (∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ)
      ≤ 2 * (relaxedDist (orbitPart P₀) q).avgZqSuccessProb A t rRead
          (KEqualOut k (orbitPart P₀)) := by
  sorry

/-! ## Theorem 6.16 -/

/-- **Theorem 6.16** for a hard partition, phase oracle over `Z_q`. For `m ≥ 4k` and `q ≥ n²`,
every algorithm making `t` phase queries, on every finite workspace, finds the `k`-block with
average probability `σ`, over the strict inputs of the orbit of `P₀`, satisfying
`√σ ≤ √(2k(4k)^k n^{k−1}/m^k) + 2(k 2^{k+3})^k t^{2 − 2^{1−k}} / m^{3/2 − 2^{1−k}}`. -/
theorem theorem_6_16_profile_zq {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), zqSuccessProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 2 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  sorry

/-- **Theorem 6.16** for a hard partition, value oracle: the same with `8(k 2^{k+3})^k` in place
of `2(k 2^{k+3})^k`, through the simulation of the value oracle by two phase queries. -/
theorem theorem_6_16_profile_std {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) (hm : 4 * k ≤ m)
    (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsStrictFor (q := q) P₀), successProbOn A t id (IsKEqual k) x)
        / ((univ.filter (IsStrictFor (q := q) P₀)).card : ℝ))
      ≤ Real.sqrt (2 * k * (4 * k) ^ k * (n : ℝ) ^ (k - 1) / (m : ℝ) ^ k)
        + 8 * (k * 2 ^ (k + 3) : ℝ) ^ k * (t : ℝ) ^ ((2 : ℝ) - 2 / 2 ^ k)
          / (m : ℝ) ^ ((3 : ℝ) / 2 - 2 / 2 ^ k) := by
  sorry

/-- **Theorem 6.16** for a hard partition, phase oracle, constant success: if
`13k(4k)^k n^{k−1} ≤ m^k`, an algorithm that finds the `k`-block with probability at least `2/3`
on every strict input of the orbit of `P₀` makes at least `m^β/(5(k 2^{k+3})^k)` phase queries,
`β = (3·2^{k−2} − 1)/(2^k − 1)`. -/
theorem theorem_6_16_profile_zq_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (5 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t := by
  sorry

/-- **Theorem 6.16** for a hard partition, value oracle, constant success: at least
`m^β/(10(k 2^{k+3})^k)` value queries. -/
theorem theorem_6_16_profile_std_two_thirds {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    (hm : 4 * k ≤ m) (hq : n ^ 2 ≤ q) (hnm : 13 * k * (4 * k) ^ k * n ^ (k - 1) ≤ m ^ k)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsStrictFor P₀ x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (m : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (10 * (k * 2 ^ (k + 3) : ℝ) ^ k)
      ≤ t := by
  sorry

/-- **Theorem 6.16 (k-distinctness lower bound)** [Bel26], phase oracle over `Z_q`. For `k ≥ 2`,
`n ≥ (8k)^{3k}` and `q ≥ n²`, an algorithm that finds the `k` equal elements with probability
at least `2/3` on every input with exactly one `k`-subset of equal elements makes at least
`n^β/(k 2^{k+3})^{k+1}` phase queries, `β = (3·2^{k−2} − 1)/(2^k − 1)`. -/
theorem theorem_6_16_zq {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (k * 2 ^ (k + 3) : ℝ) ^ (k + 1)
      ≤ t := by
  sorry

/-- **Theorem 6.16 (k-distinctness lower bound)** [Bel26], value oracle: at least
`n^β/(2(k 2^{k+3})^{k+1})` value queries. -/
theorem theorem_6_16_std {k : ℕ} (hk : 2 ≤ k) (hn : (8 * k) ^ (3 * k) ≤ n) (hq : n ^ 2 ≤ q)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueKEqual k x →
      2 / 3 ≤ successProbOn A t id (IsKEqual k) x) :
    (n : ℝ) ^ ((3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1)) / (2 * (k * 2 ^ (k + 3) : ℝ) ^ (k + 1))
      ≤ t := by
  sorry

/-- **The exponent** of Theorem 6.16 in Belovs's two forms:
`(3·2^{k−2} − 1)/(2^k − 1) = 3/4 − 1/(4(2^k − 1))`. -/
theorem kd_exponent_eq {k : ℕ} (hk : 2 ≤ k) :
    (3 * 2 ^ (k - 2) - 1 : ℝ) / (2 ^ k - 1) = 3 / 4 - 1 / (4 * (2 ^ k - 1)) := by
  sorry

end QuantumQueryProblems.KDistinctness.Lower
