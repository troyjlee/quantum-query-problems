import QuantumQueryProblems.KDistinctness.Lower.Partition
import QuantumQueryProblems.KDistinctness.Lower.EqualElement
import QuantumQueryProblems.KDistinctness.Lower.Fourier
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations
import QuantumQueryProblems.KDistinctness.Lower.Highlighted
import QuantumQueryProblems.KDistinctness.Lower.ElementDistinctness

/-!
# k-distinctness

Quantum query bounds for finding `k` equal elements in an input over `Z_q`.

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

  The general k-distinctness bound [Bel26, Theorem 6.16] is a later goal.

The general framework (product records, knowledge, the phase oracle over `Z_q` and the
lower-bound framework) is in the `QuantumQueryComplexity` library, `Quantum/Records/`.
-/
