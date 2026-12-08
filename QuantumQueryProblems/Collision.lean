import QuantumQueryProblems.Collision.Defs
import QuantumQueryProblems.Collision.Counting
import QuantumQueryProblems.Collision.Symmetrize
import QuantumQueryProblems.Collision.Lower
import QuantumQueryProblems.Collision.Upper
import QuantumQueryProblems.Collision.Sandwich

/-!
# The collision problem

The `Θ(n^{1/3})` bounded-error quantum query complexity of collision: given `x : ι → σ`,
promised to be one-to-one or two-to-one, decide which. The plan is `docs/collision/PLAN.md`.

* `Collision.Defs`: the promise and the problem.
* `Collision.Counting`, `Collision.Symmetrize`: Kutin's symmetrization (Lemma 2.2), with the
  counting it needs.
* `Collision.Lower`: Kutin's lower bound, `n ≤ 10⁶ d³` for approximating polynomials and
  `n^{1/3}/200` queries, for `n` even and `|σ| ≥ n` (S. Kutin, Theory of Computing 1 (2005)).
* `Collision.Upper`: the Brassard–Høyer–Tapp upper bound, for deciding, `57344 n^{1/3}` queries,
  through a dual adversary certificate.
* `Collision.Sandwich`: both bounds, in the value-oracle and one-hot models.

The problem is small, so each bound is a single module (`Collision.Lower`, `Collision.Upper`)
rather than a `Lower/` or `Upper/` directory, and every declaration is in the namespace
`QuantumQueryProblems.Collision`.
-/
