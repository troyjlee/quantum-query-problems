import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Neighbourhood counts, the least-squares objective, and thresholds

[CGKLPZ26, Section 3 Parts 1–2 (Lemmas 3.2–3.3) and Section 4.2 Part 1 (Lemma 4.3)]. Everything
here is deterministic and query-free.

For a set `S`, `ℓ_u(S) = |N_G(u) ∩ S|` (`nbrCount`), so `ℓ_u(M)` is the number of marked
neighbours of `u`. With `c_vw = |N(v) ∩ N(w)|` and estimates `z : V → ℝ` of the common-neighbour
sums `∑_{w ∈ M} c_vw`, the objective is `ψ_z(S) = ∑_u ℓ_u(S)² − 2 ∑_{v ∈ S} z_v` (`psi`), and
`e_v = z_v − ∑_{w ∈ M} c_vw` is the estimation error (`sumErr`).

* `sum_nbrCount_mul` (double counting): `∑_u ℓ_u(S) ℓ_u(T) = ∑_{v ∈ S} ∑_{w ∈ T} c_vw`.
* `psi_eq` (completing the square):
  `ψ_z(S) = ∑_u (ℓ_u(S) − ℓ_u(M))² − 2 ∑_{v ∈ S} e_v − ∑_u ℓ_u(M)²`.
* `sqErr_le_of_psi_le` (Lemma 3.3): if `ψ_z(S) ≤ ψ_z(M)` then
  `∑_u (ℓ_u(S) − ℓ_u(M))² ≤ 2 ∑_v e_v (1[v ∈ S] − x_v)`.
* `thresholding` (Lemma 3.2): with `r = ∑_u (ℓ_u(S) − ℓ_u(M))²` and `P = {u : ℓ_u(S) ≤ τ}`, the
  induced graph `G[P] = isolate G (V \ P)` has marked volume at most `nτ + √(n r)`; on a negative
  input `|M \ P| ≤ r/τ²`, and with maximum degree at most `d` the cover `V \ P` of the other edges
  has marked volume at most `d r/τ²`.
* `psiMin`, `psiMin_spec`: a minimizer of `ψ_z` over the finite family of sets `S ⊆ A ∪ B` with
  `|S ∩ A| ≤ k_A`, `|S ∩ B| ≤ k_B` (`Feasible`), chosen from `G, A, B, k_A, k_B, z` only. The marked
  set is a feasibility witness in the proofs, never an input of the choice.
* `separate_thresholds` (Lemma 4.3): on a bipartite graph with disjoint sides `A`, `B` of sizes
  `a`, `b`, degree bounds `d_A`, `d_B`, `|M ∩ A| ≤ ap`, `|M ∩ B| ≤ bp` and `|e_v| ≤ η` on `A ∪ B`,
  a minimizer `S` for `k_A = ap`, `k_B = bp` and the set
  `P = {u ∈ A : ℓ_u(S) ≤ τ_A} ∪ {u ∈ B : ℓ_u(S) ≤ τ_B}` (`thresholdSet`) give
  `vol(G[P], x) ≤ a τ_A + b τ_B + 4 √(a b p η)`, and on a negative input the cover `V \ P` has
  marked volume at most `4 p η (d_A b/τ_A² + d_B a/τ_B²)`.

Proof of Lemma 4.3: `S' = (S ∩ A) ∪ (M ∩ B)` is feasible, and `ψ_z(S) ≤ ψ_z(S')`; by `psi_eq`, the
error on `A`, `∑_{u ∈ A} (ℓ_u(S) − ℓ_u(M))²`, is at most `2 ∑_{v ∈ B} e_v (1[v ∈ S] − x_v) ≤
2η (|S ∩ B| + |M ∩ B|) ≤ 4bpη` (a vertex of `A` has its neighbours in `B`); symmetrically the
error on `B` is at most `4apη`. Then the thresholding argument on each side, and Cauchy–Schwarz.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The neighbourhood count** `ℓ_u(S) = |N_G(u) ∩ S|`. -/
def nbrCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : ℕ :=
  (G.neighborFinset u ∩ S).card

/-- **The least-squares objective** `ψ_z(S) = ∑_u ℓ_u(S)² − 2 ∑_{v ∈ S} z_v`. -/
def psi (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (S : Finset V) : ℝ :=
  ∑ u, (nbrCount G S u : ℝ) ^ 2 - 2 * ∑ v ∈ S, z v

/-- **The estimation error** `e_v = z_v − ∑_{w ∈ M} c_vw` of the common-neighbour sum at `v`. -/
def sumErr (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool) (v : V) : ℝ :=
  z v - ∑ w ∈ marked x, ((commonNeighbors G v w).card : ℝ)

/-- **The squared error of the counts**, `∑_u (ℓ_u(S) − ℓ_u(M))²`. -/
def sqErr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool) : ℝ :=
  ∑ u, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2

/-- **The low vertices** of `Q`: `{u ∈ Q : ℓ_u(S) ≤ τ}`. -/
noncomputable def lowSet (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V) (τ : ℝ) :
    Finset V :=
  Q.filter fun u => (nbrCount G S u : ℝ) ≤ τ

/-- **The two-sided threshold set** `P = {u ∈ A : ℓ_u(S) ≤ τ_A} ∪ {u ∈ B : ℓ_u(S) ≤ τ_B}`. -/
noncomputable def thresholdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V)
    (τA τB : ℝ) : Finset V :=
  lowSet G S A τA ∪ lowSet G S B τB

/-- **The feasible sets**: `S ⊆ A ∪ B` with `|S ∩ A| ≤ k_A` and `|S ∩ B| ≤ k_B`. -/
def Feasible (A B : Finset V) (kA kB : ℝ) (S : Finset V) : Prop :=
  S ⊆ A ∪ B ∧ ((S ∩ A).card : ℝ) ≤ kA ∧ ((S ∩ B).card : ℝ) ≤ kB

/-- **A minimizer** of `ψ_z` over the feasible sets. -/
def IsPsiMin (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (kA kB : ℝ) (z : V → ℝ)
    (S : Finset V) : Prop :=
  Feasible A B kA kB S ∧ ∀ T, Feasible A B kA kB T → psi G z S ≤ psi G z T

open Classical in
/-- **The chosen minimizer**, a function of `G, A, B, k_A, k_B, z` only (`∅` if there is none). -/
noncomputable def psiMin (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (kA kB : ℝ)
    (z : V → ℝ) : Finset V :=
  if h : ∃ S, IsPsiMin G A B kA kB z S then h.choose else ∅

/-- **Double counting** [CGKLPZ26, Section 3 Part 2]:
`∑_u ℓ_u(S) ℓ_u(T) = ∑_{v ∈ S} ∑_{w ∈ T} |N(v) ∩ N(w)|`. -/
theorem sum_nbrCount_mul (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u, nbrCount G S u * nbrCount G T u =
      ∑ v ∈ S, ∑ w ∈ T, (commonNeighbors G v w).card := by
  sorry

/-- **Completing the square** [CGKLPZ26, proof of Lemma 3.3]:
`ψ_z(S) = ∑_u (ℓ_u(S) − ℓ_u(M))² − 2 ∑_{v ∈ S} e_v − ∑_u ℓ_u(M)²`. -/
theorem psi_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool)
    (S : Finset V) :
    psi G z S = sqErr G S x - 2 * ∑ v ∈ S, sumErr G z x v -
      ∑ u, (nbrCount G (marked x) u : ℝ) ^ 2 := by
  sorry

/-- **Comparison with the marked set** [CGKLPZ26, Lemma 3.3]: if `ψ_z(S) ≤ ψ_z(M)` then
`∑_u (ℓ_u(S) − ℓ_u(M))² ≤ 2 ∑_v e_v (1[v ∈ S] − x_v)`. -/
theorem sqErr_le_of_psi_le (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool)
    (S : Finset V) (h : psi G z S ≤ psi G z (marked x)) :
    sqErr G S x ≤
      2 * ∑ v, sumErr G z x v * ((if v ∈ S then 1 else 0) - (if x v then 1 else 0)) := by
  sorry

/-- **Thresholding** [CGKLPZ26, Lemma 3.2]: with `r = ∑_u (ℓ_u(S) − ℓ_u(M))²` and
`P = {u : ℓ_u(S) ≤ τ}`, `vol(G[P], x) ≤ nτ + √(n r)`; on a negative input `|M \ P| ≤ r/τ²`; and if
moreover every degree is at most `d`, the cover `V \ P` has marked volume at most `d r/τ²`. -/
theorem thresholding (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V → Bool)
    {τ : ℝ} (hτ : 0 < τ) :
    (markedVol (isolate G (univ \ lowSet G S univ τ)) univ x : ℝ) ≤
        Fintype.card V * τ + Real.sqrt (Fintype.card V * sqErr G S x) ∧
      (¬ HasCollision G x →
        (((univ \ lowSet G S univ τ) ∩ marked x).card : ℝ) ≤ sqErr G S x / τ ^ 2) ∧
      ∀ d : ℕ, (∀ v, G.degree v ≤ d) → ¬ HasCollision G x →
        (markedVol G (univ \ lowSet G S univ τ) x : ℝ) ≤ d * sqErr G S x / τ ^ 2 := by
  sorry

/-- **The chosen minimizer is a minimizer** when the feasible family is nonempty
(`0 ≤ k_A`, `0 ≤ k_B`: the empty set is feasible). -/
theorem psiMin_spec (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {kA kB : ℝ}
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB) (z : V → ℝ) :
    IsPsiMin G A B kA kB z (psiMin G A B kA kB z) := by
  sorry

/-- **Separate thresholds** [CGKLPZ26, Lemma 4.3]: on a bipartite graph with disjoint sides `A`,
`B` of sizes `a`, `b` and degree bounds `d_A`, `d_B`, with `|M ∩ A| ≤ ap`, `|M ∩ B| ≤ bp` and
`|e_v| ≤ η` on `A ∪ B`, a minimizer `S` of `ψ_z` for `k_A = ap`, `k_B = bp` and
`P = thresholdSet G S A B τ_A τ_B` give `vol(G[P], x) ≤ a τ_A + b τ_B + 4 √(a b p η)`; on a negative
input, the cover `V \ P` has marked volume at most `4 p η (d_A b/τ_A² + d_B a/τ_B²)`. -/
theorem separate_thresholds (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA : ∀ v ∈ A, G.degree v ≤ dA) (hdB : ∀ v ∈ B, G.degree v ≤ dB)
    {p η τA τB : ℝ} (hτA : 0 < τA) (hτB : 0 < τB) (x : V → Bool) (z : V → ℝ)
    (hMA : ((A ∩ marked x).card : ℝ) ≤ A.card * p) (hMB : ((B ∩ marked x).card : ℝ) ≤ B.card * p)
    (hz : ∀ v ∈ A ∪ B, |sumErr G z x v| ≤ η) {S : Finset V}
    (hS : IsPsiMin G A B (A.card * p) (B.card * p) z S) :
    (markedVol (isolate G (univ \ thresholdSet G S A B τA τB)) univ x : ℝ) ≤
        A.card * τA + B.card * τB + 4 * Real.sqrt (A.card * B.card * p * η) ∧
      (¬ HasCollision G x →
        (markedVol G (univ \ thresholdSet G S A B τA τB) x : ℝ) ≤
          4 * p * η * (dA * B.card / τA ^ 2 + dB * A.card / τB ^ 2)) := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
