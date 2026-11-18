import QuantumQueryProblems.WeldedTrees.Compressed.Bridge
import QuantumQueryProblems.WeldedTrees.Verifier

/-!
# The recording bridge (WT3)

[WT26, Section 3.3, Algorithm 3.10 and Theorem 3.12]: verifying a path with the standard oracle
(Algorithm 3.9, `Verifier.lean`) succeeds with probability `O(p_cross + q/N_ℓ)`, where `p_cross`
is the probability that the edge databases after the exact compressed run record a crossing of the
permuted middle.

**The recorded graph** `Ĝ(I) = (V̂(I), Ê(I))` [WT26, before Algorithm 3.10]:
`Ê(I) = {{tail(e), head(f)} : C_b(e) = f}`. The points of the register of class `b` are the edges
of `E_b`, indexed by their tails (`edgeEquiv`); the head of the edge at `f` is its template head,
the parent of the tail for a tree class and the partner leaf `swapSide` for a weld class
(`edgeHead` with the class color). `recGraph D` is the simple graph on the structural vertices with
the edges `Ê(D)`; `V̂(I)` is the set of its non-isolated vertices, and a path from a column to a
different column only visits those, so `V̂` needs no separate definition. Only the edge
databases `C` are read.

**Crossings** [WT26, before Algorithm 3.10]: `Ĝ(I)` contains a crossing if it contains a path from
a vertex of column `n − ℓ − 1` to a vertex of column `n + ℓ + 1` (`HasCrossing`). The permuted
edges are exactly the edges between these two columns: a tree edge with tail in a middle column
`c ∈ [n − ℓ, n + ℓ]` joins `c` to `c ∓ 1`, and the weld joins columns `n` and `n + 1`.
`crossProj` is the diagonal projector `Π_Cross` on the database register.

**Algorithm 3.10** runs the algorithm with `q` queries to `cpWT^` from the empty databases
(`exactRun`) and measures `{Π_Cross, 1 − Π_Cross}`; it makes no further queries.
`crossProb ℓ A q = ‖Π_Cross |ψ^{cpWT^}_{A,q}⟩‖²` is its success probability `p_cross`.

**Theorem 3.12** compares `p_cross` with the success probability `p_wt` of Algorithm 3.9 under
`D_prod`, the average over `σ ∼ D_prod` of the probability that the output of `A` with `q` queries
to `O_σ^{(wt)}` satisfies `VerAccept (F_σ) q`. Proof (the paper's route, with explicit constants):
with `I_P` of (41), `|ψ^{cpWT^}⟩ = I_P |ψ^{O^{(wt)}}⟩` (`exactRun_eq`), whose databases satisfy
`|L| ≤ 2q`, `|C| ≤ q` (`exactRun_supportedOn`).
* Short outputs (`m ≤ 2q + 1`): keep `σ_label` uncompressed, as a control, so that the structural
  vertices `v_i = σ_label⁻¹(z_i)` and the structural checks are classical; item 3 of Algorithm 3.9
  holds exactly when the checks pass and `σ_b ⪰ f_{ω,b}` for the at most `m ≤ 2q + 1` edge
  assignments `f_ω`. Lemma 3.11 for the edge registers (level `≤ q`, `m ≤ 2q + 1` tests, one value
  each, classes of size `≥ N_ℓ/4 ≥ 4(3q + 5)` by Observation 3.3 and `N_ℓ ≥ 80(q + 1)`) bounds the
  square root of the short contribution by `‖Π_Cross I_P ψ‖ + 10 ((2q + 1)/(N_ℓ/4))^{1/2}`: an
  entrance–exit path visits column `n − ℓ − 1` and later column `n + ℓ + 1`, and every step in
  between is a permuted edge whose assignment is recorded.
* Long outputs (`m > 2q + 1`, `longAccept_le`): the `2q + 1` inverse-label tests
  `σ_label⁻¹(z_i) ∈ V_n ∖ {0}` at distinct nonzero labels. Their database version needs
  `|L| ≥ 2q + 1` and so annihilates `I_P ψ`; Lemma 3.11 (label level `≤ 2q`, `2q + 1` tests with
  `|V_n ∖ {0}| = 2^{n+2} − 3` values each, `M ≥ 4(4q + 5)`) bounds the long contribution by
  `100 (2q + 1)(2^{n+2} − 3)/M ≤ 400 (2q + 1)/N`.
Then `p_wt ≤ (√p_cross + 10 (4(2q + 1)/N_ℓ)^{1/2})² + 400 (2q + 1)/N
≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`.

The long-output bound is exported separately (`longAccept_le`) for label-only outputs, where it
is applied with `D_prod` and transferred to `D_sing` by Lemma 4.13.

## Main definitions

* `RecEdge D`, `recGraph D`: the recorded edges `Ê(I)` and the recorded graph `Ĝ(I)`.
* `HasCrossing D`, `crossProj`: crossings of the permuted middle and `Π_Cross`.
* `crossProb ℓ A q`: the success probability `p_cross` of Algorithm 3.10.

## Main statements

* `theorem_3_12` (**[WT26, Theorem 3.12]**): for `16 ≤ n`, `2 ≤ ℓ ≤ n − 4` and
  `N_ℓ = 2^{n−ℓ} ≥ 80(q + 1)`, `p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`.
* `longAccept_le`: for `n ≥ 2` and `M ≥ 4(4q + 5)`, the relaxed long-output test passes with
  probability at most `400 (2q + 1)/N` under `D_prod`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

variable {n ℓ : ℕ}

/-- **The recorded edges** `Ê(I)` [WT26, before Algorithm 3.10]: `u = tail(e)` and
`v = head(f)` for a record `C_b(e) = f` of an edge class `b`; the tail of the point `e` is its
structural vertex, the head of the point `f` the template head of the edge with tail `f`. -/
def RecEdge (D : DbReg (regSize n ℓ)) (u v : SVert n) : Prop :=
  ∃ (b : EdgeClass ℓ) (e f : Fin (regSize n ℓ (some b))), (D (some b)).lookup e = some f ∧
    u = (edgeEquiv n ℓ b e).1 ∧ v = edgeHead (edgeEquiv n ℓ b f).1 (classColor b)

/-- **The recorded graph** `Ĝ(I)` [WT26, before Algorithm 3.10]: the structural vertices with the
recorded edges. -/
def recGraph (D : DbReg (regSize n ℓ)) : SimpleGraph (SVert n) :=
  SimpleGraph.fromRel (RecEdge D)

/-- **`Ĝ(I)` contains a crossing** [WT26, before Algorithm 3.10]: a path in the recorded graph from
a vertex of column `n − ℓ − 1` to a vertex of column `n + ℓ + 1`. -/
def HasCrossing (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ u v : SVert n, u.col = n - ℓ - 1 ∧ v.col = n + ℓ + 1 ∧ (recGraph D).Reachable u v

/-- **`Π_Cross`** [WT26, before Algorithm 3.10]: the projector onto the databases whose recorded
graph contains a crossing. -/
def crossProj (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  diagProj fun p => HasCrossing p.2

variable {W : Type} [Fintype W] [DecidableEq W] {O : Type}

/-- **The success probability `p_cross` of [WT26, Algorithm 3.10]**: run `A` with `q` queries to
`cpWT^` from the empty databases and measure `Π_Cross`. -/
def crossProb (ℓ : ℕ) (A : QAlg (Query n) (Word n) O W) (q : ℕ) : ℝ :=
  ‖crossProj n ℓ W (exactRun (ℓ := ℓ) A q)‖ ^ 2

/-- **[WT26, Theorem 3.12]**: for `16 ≤ n`, `2 ≤ ℓ ≤ n − 4` and `N_ℓ = 2^{n−ℓ} ≥ 80(q + 1)`, every
color-annotated algorithm `A` on every finite workspace, run with `q` queries, passes the verifier
of Algorithm 3.9 under `D_prod` with probability
`p_wt ≤ 2 p_cross + 1200 (2q + 1)/N_ℓ`. -/
theorem theorem_3_12 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ)
    (hq : 80 * (q + 1) ≤ 2 ^ (n - ℓ)) :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun σ p => VerAccept (nbLabel σ) q p) ≤
      2 * crossProb ℓ A q + 1200 * (2 * (q : ℝ) + 1) / 2 ^ (n - ℓ) := by
  sorry

/-- **The relaxed long-output test is rarely passed under `D_prod`** [WT26, proof of
Theorem 3.12]: for `n ≥ 2` and `M ≥ 4(4q + 5)`, every label-only algorithm `A` on every finite
workspace, run with `q` queries, outputs a candidate with more than `2q + 1` steps whose first
`2q + 1` noninitial labels are labels of structural vertices with probability at most
`400 (2q + 1)/N`. -/
theorem longAccept_le (hn : 2 ≤ n) (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ)
    (hq : 4 * (4 * q + 5) ≤ labelMax n) :
    avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun σ zs => LongAccept (nbLabel σ) q zs) ≤
      400 * (2 * (q : ℝ) + 1) / 2 ^ n := by
  sorry

end QuantumQueryProblems.WeldedTrees.Compressed
