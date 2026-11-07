import QuantumQueryProblems.GraphCollision.Basic
import QuantumQueryProblems.GraphCollision.Reductions
import QuantumQueryProblems.GraphCollision.Lower.Incidence
import QuantumQueryProblems.GraphCollision.Lower.Parameters
import QuantumQueryProblems.GraphCollision.Lower.Distributions
import QuantumQueryProblems.GraphCollision.Lower.Basis
import QuantumQueryProblems.GraphCollision.Lower.Planting
import QuantumQueryProblems.GraphCollision.Lower.Adversary
import QuantumQueryProblems.GraphCollision.Lower.QueryProjections
import QuantumQueryProblems.GraphCollision.Lower.IndexCount

/-!
# Graph collision

Quantum query bounds for graph collision on a known graph, after Cornelissen, Gilani, Kintali,
Le Gall, Patro and Zhou, *Breaking the quantum barriers for Graph Collision*, arXiv:2611.05356v1.
The plan is `docs/graph-collision/FORMALIZATION_PLAN.md`.

* The shared layer (`QuantumQueryProblems.GraphCollision`): the problem, marked volume
  (Definition 2.1, Lemma 2.2), and the bipartite double cover (Lemma 2.3).
* The lower bound (`QuantumQueryProblems.GraphCollision.Lower`): the point–line incidence graph
  over a finite field and the parameters (6.1); the input distributions, the bases of Lemma 6.2
  and the orthogonal coordinate changes; the planting map (Lemma 6.3), the corrections, the
  adversary matrix (6.4) and its numerator (Lemma 6.4); the local query projections (Lemma 6.5),
  the change in the number of indices (Lemma 6.6), and the reduction of the denominator to
  counting ((6.5)–(6.6)). The counting bound (Lemmas 6.7–6.9), Theorem 6.1 and Theorem 1.2 are
  later milestones.
* The upper bound (Theorem 1.1, `Õ(n^{11/17})`) is a later track.
-/
