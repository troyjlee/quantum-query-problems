import QuantumQueryProblems.KDistinctness.Lower.Partition
import QuantumQueryProblems.KDistinctness.Lower.EqualElement
import QuantumQueryProblems.KDistinctness.Lower.Fourier
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations
import QuantumQueryProblems.KDistinctness.Lower.Highlighted
import QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness
import QuantumQueryProblems.KDistinctness.Lower.Orbit
import QuantumQueryProblems.KDistinctness.Lower.AntiConcentration
import QuantumQueryProblems.KDistinctness.Lower.QueryProfile
import QuantumQueryProblems.KDistinctness.Lower.KDistinctness
import QuantumQueryProblems.KDistinctness.Upper.Promise
import QuantumQueryProblems.KDistinctness.Upper.Labels
import QuantumQueryProblems.KDistinctness.Upper.Assignment
import QuantumQueryProblems.KDistinctness.Upper.Construction
import QuantumQueryProblems.KDistinctness.Upper.Shown
import QuantumQueryProblems.KDistinctness.Upper.Certificate
import QuantumQueryProblems.KDistinctness.Upper.Lemma9
import QuantumQueryProblems.KDistinctness.Upper.PerVertex
import QuantumQueryProblems.KDistinctness.Upper.Normalization
import QuantumQueryProblems.KDistinctness.Upper.Feasibility
import QuantumQueryProblems.KDistinctness.Upper.Counting
import QuantumQueryProblems.KDistinctness.Upper.Chains
import QuantumQueryProblems.KDistinctness.Upper.Cost
import QuantumQueryProblems.KDistinctness.Upper.Parameters
import QuantumQueryProblems.KDistinctness.Upper.CostBound
import QuantumQueryProblems.KDistinctness.Upper.Main
import QuantumQueryProblems.KDistinctness.Upper.SearchProg
import QuantumQueryProblems.KDistinctness.Upper.Search
import QuantumQueryProblems.KDistinctness.Upper.Sampling
import QuantumQueryProblems.KDistinctness.Upper.TotalProg
import QuantumQueryProblems.KDistinctness.Upper.Restriction
import QuantumQueryProblems.KDistinctness.Tight
import QuantumQueryProblems.KDistinctness.ApproxDegree.Instances
import QuantumQueryProblems.KDistinctness.ApproxDegree.Decision

/-!
# k-distinctness

The search results concern a unique k-collision over `Z_q`. The total decision
problem asks whether any multiplicity reaches k, on every list over a finite alphabet.

* **Approximate degree and total decision** (`QuantumQueryProblems.KDistinctness.ApproxDegree`).
  For fixed `k ≥ 2`, `R ≥ n ≥ k` and fixed signed error `0 < ε < 1`, the minimum degree in
  the indicators `[x i = a]` is `Θ(n^β)` with `β = 1 − 2^(k−2)/(2^k − 1)`.
  `k_distinctness_lower` covers all real approximants, `k_distinctness_dual` gives normalized
  witnesses on lists, and `k_distinctness_tight` combines the lower bound with the polynomial
  method applied to `Upper.theorem_8_fin`. The exponents for k = 2, 3, 4, 5, 6 are 2/3, 5/7,
  11/15, 23/31, 47/63. For element distinctness, `two_distinctness_capped` also gives
  `Ω(min{n^(2/3), √(nB)})` under a multiplicity cap B ≥ 2. `two_distinctness_gap` only needs
  a bounded polynomial whose means on injective and single-pair lists differ by a constant
  fraction of its bound. The Boolean version
  `degree_lower` and the value-query bound `qQuery_tight` use the library's `kdFun`.
  See `docs/kdistinctness/APPROXIMATE_DEGREE.md`.

* **Lower bound** (`QuantumQueryProblems.KDistinctness.Lower`), after Belovs, *Tight Quantum
  Lower Bound for k-Distinctness* [Bel26]. The shared machinery for the Equal Element Problem
  (partitions and highlighted partitions, the relaxed problem, the transfer operator in the
  Fourier basis, local alterations, splitting and the query gain) is used here for Element
  Distinctness, the case `k = 2`:
  * `QuantumQueryProblems.KDistinctness.Lower.theorem_6_10_zq` and `theorem_6_10_std`: for
    `q ≥ n²`, `t` queries find the unique pair of equal elements with average probability `σ`,
    `√σ ≤ (8 + 6 t^{3/2})/n` (phase oracle) or `(8 + 17 t^{3/2})/n` (value oracle).
  * `theorem_6_10_zq_two_thirds` and `theorem_6_10_std_two_thirds`: success `2/3` needs
    `n^{2/3}/6` phase or `n^{2/3}/12` value queries, for `n ≥ 30`.

  The general bound [Bel26, Theorem 6.16] adds orbits of partitions, anti-concentration with
  singletons (Theorem 5.4), the query profile (Lemma 6.14) and the knowledge recursion
  (Theorem 6.15):
  * `theorem_6_16_zq` and `theorem_6_16_std`: for `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`, success
    `2/3` on every input with exactly one `k`-subset of equal elements needs
    `n^β/(k 2^{k+3})^{k+1}` phase or `n^β/(2(k 2^{k+3})^{k+1})` value queries, with
    `β = (3·2^{k−2} − 1)/(2^k − 1)`.
  * `theorem_6_16_profile_zq` and the variants: the same for the strict inputs of one orbit,
    that is, with the number of `ℓ`-tuples of equal elements known for every `ℓ < k`.

* **Upper bound** (`QuantumQueryProblems.KDistinctness.Upper`), after Belovs,
  *Learning-graph-based quantum algorithm for k-distinctness* [Bel12]
  (`docs/kdistinctness/FORMALIZATION_PLAN.md`). The dual adversary solution of [Bel12, Section 6]
  on the promise `KBounded k` (every value at most `k` times): labels, labelled sets, assignments
  with `⋆`, arcs and amplitudes (`Upper/Construction.lean`). **Its feasibility is proved**
  (`Upper.feasible`, milestone KU2: every positive `KBounded k` input and every negative input
  satisfy the dual constraint with value `1`, for all part sizes with `r + k ≤ n` and all positive
  weights; `Upper/Shown.lean`, `Certificate.lean`, `Lemma9.lean`, `PerVertex.lean`,
  `Normalization.lean`). **So is its cost** (milestone KU3; `Upper/Counting.lean`, `Chains.lean`,
  `Cost.lean`, `Parameters.lean`, `CostBound.lean`), with `β` as above:
  * `Upper.hasDualOn_kBounded`, `Upper.theorem_8_kBounded`, `Upper.qQueryOn_kBounded_le`: for
    `k ≥ 2`, every `n` and every finite alphabet, a promise dual of cost `C_k n^β` with
    `C_k = (4k)^{4k²}`, and one algorithm with `⌊8192(1 + C_k n^β)⌋` value queries and error
    `1/16`.
  * `Upper.search_kBounded`, `Upper.search_uniqueKEqual` (milestone KU4; `Upper/SearchProg.lean`,
    `Search.lean`): finding `k` equal elements with success `2/3` in `⌈C''_k n^β⌉` value queries,
    `C''_k = 2^40 (k+1)^4 C_k`, by deleting one of `k + 1` deterministic parts at a time, chosen by
    the amplified promise decision algorithm; the latter with the success notion of
    `theorem_6_16_std`.

  * `Upper.theorem_8`, `Upper.theorem_8_boundedErrorQQuery`, `Upper.theorem_8_real` (milestone
    KU5; `Upper/Sampling.lean`, `TotalProg.lean`, `Restriction.lean`): [Bel12, Theorem 8], the
    total function, for every finite index type, with error `1/3` on every input in
    `⌈C'_k n^β⌉` value queries, `C'_k = 2^60 · 128^k C_k`, by random restriction: independent
    sampling at the scales `2^{−i}`, the amplified promise decision algorithm on the samples that
    are not too large, and `2^{3k+5}` fresh sweeps; on a positive input the good scale gives a
    positive `KBounded k` restriction with probability at least `2^{−3k−2}`, by an exact product
    formula across the classes of equal values.
* **Tight bound** (`QuantumQueryProblems.KDistinctness.theorem_6_16_tight`, proved in KU4): for
  `k ≥ 2`, `n ≥ (8k)^{3k}` and `q ≥ n²`, the least number of value (phase) queries finding the
  unique `k`-subset with success `2/3` is between `n^β/(2(k 2^{k+3})^{k+1})`
  (`n^β/(k 2^{k+3})^{k+1}`) and `⌈C''_k n^β⌉` (`2⌈C''_k n^β⌉`); `theorem_6_16_tight_real` absorbs
  the ceilings.

The general framework (product records, knowledge, the phase oracle over `Z_q` and the
lower-bound framework) is in the `QuantumQueryComplexity` library, `Quantum/Records/`.
-/
