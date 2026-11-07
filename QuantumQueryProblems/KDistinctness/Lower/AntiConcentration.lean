import QuantumQueryProblems.KDistinctness.Lower.Orbit
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Anti-concentration with singletons

[Bel26, Section 5.2, Theorem 5.4]. Finding `k` equal elements in the orbit of a partition `P₀`
with many singletons and bounded blocks. The knowledge system is that of [Bel26, Section 4.3]:
`S ∈ L⁺_μ` iff `S` meets some block of `μ` in at least `k` elements (`kKnow k part`). The valid
outputs are the `k`-subsets of a block (`KEqualOut k part`).

**Theorem 5.4** (`antiConc_singletons`). If every block of `P₀` has at most `b` elements, `P₀` has
at least `s` singletons and `t + k ≤ s`, then `Υ⁻X≤t` is `γ`-anti-concentrated with

    γ² = k · 2^b · n^{k−1} / C(s − t, k).

This is local alterations (`local_alterations`) with:
* `K = C(s − t, k)` labels: the `k`-sets `D` of singletons with value `0`;
* local constant `C = k`: identity (5.10) writes `β⁻[μ, τ]` as `∑_{J ≠ ρ} c_J β⁻[μ_J, τ_J]` with
  `c_J = ±1/C(k, |J ∩ D|)`, and `∑_{J ≠ ρ} c_J² = ∑_{i=1}^{k} C(k,i)²/C(k,i)² = k`;
* multiplicity `K' ≤ 2^b n^{k−1}`: from `(μ_J, τ_J)` the set `D` is fixed by at most `2^b` choices
  inside the block of `ρ ∩ J` and at most `n^{k−1}` choices of singletons.

[Bel26] states `γ = O(1/√n)` for `t ≤ cn/2`, `s ≥ cn` and blocks of size `O(1)`: here
`C(s − t, k) ≥ (s/(2k))^k`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **The knowledge system of finding `k` equal elements** [Bel26, Section 4.3]: `S ∈ L⁺_μ` iff
`S` meets some block of `part μ` in at least `k` elements. -/
def kKnow (k : ℕ) (part : M → Part n) : M → Set (Finset (Fin n)) :=
  fun μ => {S | ∃ B ∈ (part μ).parts, k ≤ (B ∩ S).card}

/-- For `k ≥ 1` it is a knowledge system [Bel26, Definition 3.16]. -/
theorem isKnowledgeSystem_kKnow {k : ℕ} (hk : 1 ≤ k) (part : M → Part n) :
    IsKnowledgeSystem (kKnow k part) := by
  sorry

/-- **Theorem 5.4 (anti-concentration with singletons)** [Bel26]: in the orbit of `P₀`, with
blocks of size at most `b`, at least `s` singletons and `t + k ≤ s`, the transferred
no-knowledge part of the records of size at most `t`, `Υ⁻X≤t`, is
`√(k 2^b n^{k−1} / C(s − t, k))`-anti-concentrated for finding `k` equal elements. -/
theorem antiConc_singletons (P₀ : Part n) {k b s t : ℕ} (hk : 2 ≤ k)
    (hb : ∀ B ∈ P₀.parts, B.card ≤ b) (hs : s ≤ P₀.numBlocks 1) (ht : t + k ≤ s) :
    (relaxedDist (orbitPart P₀) q).IsAntiConc (KEqualOut k (orbitPart P₀))
      (Real.sqrt (k * 2 ^ b * (n : ℝ) ^ (k - 1) / ((s - t).choose k : ℝ)))
      (LinearMap.range (Matrix.toLin'
        (knowOp (unifZ n q) (relaxedDist (orbitPart P₀) q) rRead rType
          (fun μ => (kKnow k (orbitPart P₀) μ)ᶜ) * (unifZ n q).recLe t))) := by
  sorry

end QuantumQueryProblems.KDistinctness.Lower
