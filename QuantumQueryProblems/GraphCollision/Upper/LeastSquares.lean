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

/-- The neighbourhood count as a sum of adjacency indicators. -/
private lemma al_nbrCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (u : V) : nbrCount G R u = ∑ v ∈ R, if G.Adj u v then 1 else 0 := by
  rw [nbrCount, ← Finset.card_filter]
  congr 1
  ext v
  simp [and_comm]

/-- The common-neighbour count as a sum over all vertices of adjacency indicators. -/
private lemma al_card_common_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    (commonNeighbors G v w).card =
      ∑ u, (if G.Adj u v then 1 else 0) * (if G.Adj u w then 1 else 0) := by
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  rw [← Finset.card_filter, commonNeighbors]
  congr 1
  ext u
  simp [SimpleGraph.adj_comm]

private theorem al_sum_nbrCount_mul (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u, nbrCount G S u * nbrCount G T u =
      ∑ v ∈ S, ∑ w ∈ T, (commonNeighbors G v w).card := by
  simp_rw [al_nbrCount_eq_sum, Finset.sum_mul_sum, al_card_common_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]

private theorem al_psi_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool)
    (S : Finset V) :
    psi G z S = sqErr G S x - 2 * ∑ v ∈ S, sumErr G z x v -
      ∑ u, (nbrCount G (marked x) u : ℝ) ^ 2 := by
  have hc : ∑ u, (nbrCount G S u : ℝ) * nbrCount G (marked x) u =
      ∑ v ∈ S, ∑ w ∈ marked x, ((commonNeighbors G v w).card : ℝ) := by
    exact_mod_cast al_sum_nbrCount_mul G S (marked x)
  have hsq : sqErr G S x = ∑ u, (nbrCount G S u : ℝ) ^ 2 -
      2 * ∑ u, (nbrCount G S u : ℝ) * nbrCount G (marked x) u +
      ∑ u, (nbrCount G (marked x) u : ℝ) ^ 2 := by
    rw [sqErr, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsq, hc, psi]
  simp only [sumErr, Finset.sum_sub_distrib]
  ring

private theorem al_sqErr_le_of_psi_le (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ)
    (x : V → Bool)
    (S : Finset V) (h : psi G z S ≤ psi G z (marked x)) :
    sqErr G S x ≤
      2 * ∑ v, sumErr G z x v * ((if v ∈ S then 1 else 0) - (if x v then 1 else 0)) := by
  have h0 : sqErr G (marked x) x = 0 := by simp [sqErr]
  rw [al_psi_eq G z x S, al_psi_eq G z x (marked x), h0] at h
  have hsum : ∑ v, sumErr G z x v * ((if v ∈ S then 1 else 0) - (if x v then 1 else 0)) =
      ∑ v ∈ S, sumErr G z x v - ∑ v ∈ marked x, sumErr G z x v := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, marked, Finset.sum_filter]
  rw [hsum]
  linarith

/-- For `0 ≤ k_A`, `0 ≤ k_B`, the objective `ψ_z` has a minimizer over the feasible sets. -/
private lemma al_exists_psiMin (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {kA kB : ℝ} (hkA : 0 ≤ kA) (hkB : 0 ≤ kB) (z : V → ℝ) :
    ∃ S, IsPsiMin G A B kA kB z S := by
  classical
  set F := (A ∪ B).powerset.filter (Feasible A B kA kB) with hF
  have hmem : ∀ T, T ∈ F ↔ Feasible A B kA kB T := fun T => by
    simp only [hF, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun hT => hT.1
  have hne : F.Nonempty := ⟨∅, (hmem ∅).2 ⟨Finset.empty_subset _, by simpa using hkA,
    by simpa using hkB⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image F (psi G z) hne
  exact ⟨S, (hmem S).1 hS, fun T hT => hmin T ((hmem T).2 hT)⟩

private theorem al_psiMin_spec (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {kA kB : ℝ}
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB) (z : V → ℝ) :
    IsPsiMin G A B kA kB z (psiMin G A B kA kB z) := by
  have h := al_exists_psiMin G A B hkA hkB z
  unfold psiMin
  split_ifs
  exact h.choose_spec

/-- **Double counting** [CGKLPZ26, Section 3 Part 2]:
`∑_u ℓ_u(S) ℓ_u(T) = ∑_{v ∈ S} ∑_{w ∈ T} |N(v) ∩ N(w)|`. -/
theorem sum_nbrCount_mul (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u, nbrCount G S u * nbrCount G T u =
      ∑ v ∈ S, ∑ w ∈ T, (commonNeighbors G v w).card := by
  exact al_sum_nbrCount_mul G S T

/-- **Completing the square** [CGKLPZ26, proof of Lemma 3.3]:
`ψ_z(S) = ∑_u (ℓ_u(S) − ℓ_u(M))² − 2 ∑_{v ∈ S} e_v − ∑_u ℓ_u(M)²`. -/
theorem psi_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool)
    (S : Finset V) :
    psi G z S = sqErr G S x - 2 * ∑ v ∈ S, sumErr G z x v -
      ∑ u, (nbrCount G (marked x) u : ℝ) ^ 2 := by
  exact al_psi_eq G z x S

/-- **Comparison with the marked set** [CGKLPZ26, Lemma 3.3]: if `ψ_z(S) ≤ ψ_z(M)` then
`∑_u (ℓ_u(S) − ℓ_u(M))² ≤ 2 ∑_v e_v (1[v ∈ S] − x_v)`. -/
theorem sqErr_le_of_psi_le (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ) (x : V → Bool)
    (S : Finset V) (h : psi G z S ≤ psi G z (marked x)) :
    sqErr G S x ≤
      2 * ∑ v, sumErr G z x v * ((if v ∈ S then 1 else 0) - (if x v then 1 else 0)) := by
  exact al_sqErr_le_of_psi_le G z x S h

/-- The degree in the isolated graph as a sum of indicators over `P`. -/
private lemma th_isolate_degree (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (v : V) : (isolate G (univ \ P)).degree v =
      ∑ u ∈ P, if G.Adj v u ∧ v ∈ P then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  simp [isolate]
  tauto

/-- The retained volume in `ℕ`. -/
private lemma th_vol_le_nat (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (x : V → Bool) :
    markedVol (isolate G (univ \ P)) univ x ≤ ∑ u ∈ P, nbrCount G (marked x) u := by
  rw [markedVol, univ_inter]
  simp_rw [th_isolate_degree, al_nbrCount_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases h : G.Adj v u ∧ v ∈ P
  · simp [h, h.1.symm]
  · simp [h]

/-- **Retained volume**: `vol(G[P], x) ≤ ∑_{u ∈ P} ℓ_u(M)`. -/
private theorem th_ls_vol_le (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (x : V → Bool) :
    (markedVol (isolate G (univ \ P)) univ x : ℝ) ≤ ∑ u ∈ P, (nbrCount G (marked x) u : ℝ) := by
  exact_mod_cast th_vol_le_nat G P x

/-- Cauchy–Schwarz: `∑_Q |f| ≤ √(|Q| ∑_Q f²)`. -/
private lemma th_sum_abs_le_sqrt (Q : Finset V) (f : V → ℝ) :
    ∑ u ∈ Q, |f u| ≤ Real.sqrt (Q.card * ∑ u ∈ Q, f u ^ 2) := by
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Q (fun u => |f u|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, sq_abs] at h
  linarith

/-- **Low vertices**: for `τ ≥ 0`,
`∑_{u ∈ Q, ℓ_u(S) ≤ τ} ℓ_u(M) ≤ |Q| τ + √(|Q| ∑_{u ∈ Q} (ℓ_u(S) − ℓ_u(M))²)`. -/
private theorem th_ls_low_sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V)
    (x : V → Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ u ∈ lowSet G S Q τ, (nbrCount G (marked x) u : ℝ) ≤
      Q.card * τ + Real.sqrt (Q.card *
        ∑ u ∈ Q, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2) := by
  set d : V → ℝ := fun u => (nbrCount G S u : ℝ) - nbrCount G (marked x) u with hd
  calc ∑ u ∈ lowSet G S Q τ, (nbrCount G (marked x) u : ℝ)
      ≤ ∑ u ∈ lowSet G S Q τ, (τ + |d u|) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' : (nbrCount G S u : ℝ) ≤ τ := (Finset.mem_filter.1 hu).2
        have := neg_abs_le (d u)
        simp only [hd] at this
        linarith
    _ ≤ ∑ u ∈ Q, (τ + |d u|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => add_nonneg hτ (abs_nonneg _)
    _ = Q.card * τ + ∑ u ∈ Q, |d u| := by
        rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ Q.card * τ + Real.sqrt (Q.card * ∑ u ∈ Q, d u ^ 2) := by
        gcongr
        exact th_sum_abs_le_sqrt Q d

/-- **High marked vertices** on a negative input: a marked `u` has `ℓ_u(M) = 0`,
so `|(Q \ {ℓ_u(S) ≤ τ}) ∩ M| τ² ≤ ∑_{u ∈ Q} (ℓ_u(S) − ℓ_u(M))²` for `τ ≥ 0`. -/
private theorem th_ls_high_marked_le (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V)
    (x : V → Bool) {τ : ℝ} (hτ : 0 ≤ τ) (hx : ¬ HasCollision G x) :
    (((Q \ lowSet G S Q τ) ∩ marked x).card : ℝ) * τ ^ 2 ≤
      ∑ u ∈ Q, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (Finset.sum_le_sum fun u hu => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hu).1).1)
      fun _ _ _ => sq_nonneg _)
  obtain ⟨hu1, hu2⟩ := Finset.mem_inter.1 hu
  obtain ⟨huQ, hulow⟩ := Finset.mem_sdiff.1 hu1
  have hxu : x u = true := by simpa [marked] using hu2
  have hlt : τ < (nbrCount G S u : ℝ) := by
    by_contra h
    exact hulow (Finset.mem_filter.2 ⟨huQ, not_lt.1 h⟩)
  have hzero : nbrCount G (marked x) u = 0 := by
    rw [nbrCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
    exact hx ⟨u, w, (SimpleGraph.mem_neighborFinset _ _ _).1 hw1, hxu,
      by simpa [marked] using hw2⟩
  rw [hzero, Nat.cast_zero, sub_zero]
  exact pow_le_pow_left₀ hτ hlt.le 2

/-- **Thresholding** [CGKLPZ26, Lemma 3.2]: with `r = ∑_u (ℓ_u(S) − ℓ_u(M))²` and
`P = {u : ℓ_u(S) ≤ τ}`, `vol(G[P], x) ≤ nτ + √(n r)`; on a negative input `|M \ P| ≤ r/τ²`; and
if moreover every degree is at most `d`, the cover `V \ P` has marked volume at most `d r/τ²`. -/
private theorem th_thresholding (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (x : V → Bool)
    {τ : ℝ} (hτ : 0 < τ) :
    (markedVol (isolate G (univ \ lowSet G S univ τ)) univ x : ℝ) ≤
        Fintype.card V * τ + Real.sqrt (Fintype.card V * sqErr G S x) ∧
      (¬ HasCollision G x →
        (((univ \ lowSet G S univ τ) ∩ marked x).card : ℝ) ≤ sqErr G S x / τ ^ 2) ∧
      ∀ d : ℕ, (∀ v, G.degree v ≤ d) → ¬ HasCollision G x →
        (markedVol G (univ \ lowSet G S univ τ) x : ℝ) ≤ d * sqErr G S x / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  have hcard : ∀ hx : ¬ HasCollision G x,
      (((univ \ lowSet G S univ τ) ∩ marked x).card : ℝ) ≤ sqErr G S x / τ ^ 2 := fun hx => by
    rw [le_div_iff₀ hτ2]
    exact th_ls_high_marked_le G S univ x hτ.le hx
  refine ⟨?_, hcard, fun d hd hx => ?_⟩
  · refine le_trans (th_ls_vol_le G _ x) (le_trans (th_ls_low_sum_le G S univ x hτ.le) ?_)
    rw [Finset.card_univ, sqErr]
  · have hvol : (markedVol G (univ \ lowSet G S univ τ) x : ℝ) ≤
        (((univ \ lowSet G S univ τ) ∩ marked x).card : ℝ) * d := by
      rw [markedVol, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact Finset.sum_le_sum fun v _ => by exact_mod_cast hd v
    calc (markedVol G (univ \ lowSet G S univ τ) x : ℝ)
        ≤ (((univ \ lowSet G S univ τ) ∩ marked x).card : ℝ) * d := hvol
      _ ≤ sqErr G S x / τ ^ 2 * d := by gcongr; exact hcard hx
      _ = d * sqErr G S x / τ ^ 2 := by ring

/-- **Retained volume**: `vol(G[P], x) ≤ ∑_{u ∈ P} ℓ_u(M)`. -/
private theorem ls_vol_le (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V → Bool) :
    (markedVol (isolate G (univ \ P)) univ x : ℝ) ≤ ∑ u ∈ P, (nbrCount G (marked x) u : ℝ) := by
  exact th_ls_vol_le G P x

/-- **Low vertices**: for `τ ≥ 0`,
`∑_{u ∈ Q, ℓ_u(S) ≤ τ} ℓ_u(M) ≤ |Q| τ + √(|Q| ∑_{u ∈ Q} (ℓ_u(S) − ℓ_u(M))²)`. -/
theorem ls_low_sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V)
    (x : V → Bool)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ u ∈ lowSet G S Q τ, (nbrCount G (marked x) u : ℝ) ≤
      Q.card * τ + Real.sqrt (Q.card *
        ∑ u ∈ Q, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2) := by
  exact th_ls_low_sum_le G S Q x hτ

/-- **High marked vertices** on a negative input: a marked `u` has `ℓ_u(M) = 0`, so
`|(Q \ {ℓ_u(S) ≤ τ}) ∩ M| τ² ≤ ∑_{u ∈ Q} (ℓ_u(S) − ℓ_u(M))²` for `τ ≥ 0`. -/
theorem ls_high_marked_le (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V)
    (x : V → Bool) {τ : ℝ} (hτ : 0 ≤ τ) (hx : ¬ HasCollision G x) :
    (((Q \ lowSet G S Q τ) ∩ marked x).card : ℝ) * τ ^ 2 ≤
      ∑ u ∈ Q, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 := by
  exact th_ls_high_marked_le G S Q x hτ hx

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
  exact th_thresholding G S x hτ

/-- **The chosen minimizer is a minimizer** when the feasible family is nonempty
(`0 ≤ k_A`, `0 ≤ k_B`: the empty set is feasible). -/
theorem psiMin_spec (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {kA kB : ℝ}
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB) (z : V → ℝ) :
    IsPsiMin G A B kA kB z (psiMin G A B kA kB z) := by
  exact al_psiMin_spec G A B hkA hkB z

/-- Neighbours of a vertex outside `A` lie in `A` (bipartite between `A` and `B`). -/
private lemma sd_nbr_sub_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {u : V} (hu : u ∉ A) :
    G.neighborFinset u ⊆ A := by
  intro v hv
  rw [SimpleGraph.mem_neighborFinset] at hv
  rcases hbip u v hv with h | h
  · exact absurd h.1 hu
  · exact h.2

/-- Neighbours of a vertex of `A` lie in `B` (bipartite between disjoint `A` and `B`). -/
private lemma sd_nbr_sub_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {u : V}
    (hu : u ∈ A) : G.neighborFinset u ⊆ B := by
  intro v hv
  rw [SimpleGraph.mem_neighborFinset] at hv
  rcases hbip u v hv with h | h
  · exact h.2
  · exact absurd h.1 (Finset.disjoint_left.mp hAB hu)

/-- The two sides of the error estimate need different domains. A lower bound
on the estimate is needed only at marks, even when optimizing over all rows. -/
lemma oneSide_sqErr_le_asymmetric (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {r η : ℝ} (x : V → Bool) (z : V → ℝ)
    (hMB : ((B ∩ marked x).card : ℝ) ≤ r)
    (hη : 0 ≤ η) (hz : ∀ v ∈ B, sumErr G z x v ≤ η)
    (hm : ∀ v ∈ B ∩ marked x, -sumErr G z x v ≤ η) {kA : ℝ} {S : Finset V}
    (hS : IsPsiMin G A B kA (r) z S) :
    ∑ u ∈ A, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * r * η := by
  obtain ⟨⟨hSsub, hSA, hSB⟩, hmin⟩ := hS
  set T := (S ∩ A) ∪ (B ∩ marked x) with hT
  have hdis : ∀ v, v ∈ A → v ∉ B := fun v hv => Finset.disjoint_left.mp hAB hv
  have hTA : T ∩ A = S ∩ A := by
    ext v
    simp only [hT, mem_inter, mem_union]
    have := hdis v
    tauto
  have hTB : T ∩ B = B ∩ marked x := by
    ext v
    simp only [hT, mem_inter, mem_union]
    have := hdis v
    tauto
  have hSdiff : S \ A = S ∩ B := by
    ext v
    have := hdis v
    have := @hSsub v
    simp only [mem_sdiff, mem_inter, mem_union] at this ⊢
    tauto
  have hfeas : Feasible A B kA (r) T := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [hT, mem_inter, mem_union] at hv ⊢
      tauto
    · rw [hTA]; exact hSA
    · rw [hTB]; exact hMB
  have hle := hmin T hfeas
  rw [psi_eq G z x S, psi_eq G z x T] at hle
  have hcA : ∀ u ∈ A, nbrCount G T u = nbrCount G (marked x) u := by
    intro u hu
    unfold nbrCount
    congr 1
    ext v
    have hN := @sd_nbr_sub_of_mem V _ _ G _ A B hAB hbip u hu v
    have := hdis v
    simp only [hT, mem_inter, mem_union] at hN ⊢
    tauto
  have hcA' : ∀ u ∉ A, nbrCount G T u = nbrCount G S u := by
    intro u hu
    unfold nbrCount
    congr 1
    ext v
    have hN := @sd_nbr_sub_of_notMem V _ _ G _ A B hbip u hu v
    have := hdis v
    simp only [hT, mem_inter, mem_union] at hN ⊢
    tauto
  have h1 : ∑ u ∈ A, ((nbrCount G T u : ℝ) - nbrCount G (marked x) u) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu => by simp [hcA u hu]
  have h2 : ∑ u ∈ Aᶜ, ((nbrCount G T u : ℝ) - nbrCount G (marked x) u) ^ 2 =
      ∑ u ∈ Aᶜ, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 :=
    Finset.sum_congr rfl fun u hu => by rw [hcA' u (Finset.mem_compl.mp hu)]
  have hsq : sqErr G S x = ∑ u ∈ A, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 +
      sqErr G T x := by
    unfold sqErr
    rw [← Finset.sum_add_sum_compl A, ← Finset.sum_add_sum_compl A
      (fun u => ((nbrCount G T u : ℝ) - nbrCount G (marked x) u) ^ 2), h1, h2]
    ring
  have hsumS : ∑ v ∈ S, sumErr G z x v =
      ∑ v ∈ S ∩ A, sumErr G z x v + ∑ v ∈ S ∩ B, sumErr G z x v := by
    rw [← hSdiff, Finset.sum_inter_add_sum_sdiff]
  have hsumT : ∑ v ∈ T, sumErr G z x v =
      ∑ v ∈ S ∩ A, sumErr G z x v + ∑ v ∈ B ∩ marked x, sumErr G z x v :=
    Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hdis v (mem_inter.mp hv1).2 (mem_inter.mp hv2).1)
  have h3 : ∑ v ∈ S ∩ B, sumErr G z x v ≤ (S ∩ B).card * η := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv =>
      hz v (mem_inter.mp hv).2
  have h4 : -∑ v ∈ B ∩ marked x, sumErr G z x v ≤ (B ∩ marked x).card * η := by
    rw [← nsmul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv =>
      hm v hv
  have h5 : (((S ∩ B).card : ℝ) + (B ∩ marked x).card) * η ≤ 2 * r * η := by
    exact mul_le_mul_of_nonneg_right (by linarith) hη
  linarith

/-- The error on the side `A`: `∑_{u ∈ A} (ℓ_u(S) − ℓ_u(M))² ≤ 4 |B| p η` for a minimizer `S`. -/
lemma oneSide_sqErr_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {p η : ℝ} (x : V → Bool) (z : V → ℝ)
    (hMB : ((B ∩ marked x).card : ℝ) ≤ B.card * p)
    (hz : ∀ v ∈ B, |sumErr G z x v| ≤ η) {kA : ℝ} {S : Finset V}
    (hS : IsPsiMin G A B kA (B.card * p) z S) :
    ∑ u ∈ A, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * B.card * p * η := by
  rcases B.eq_empty_or_nonempty with hB | ⟨w, hw⟩
  · subst hB
    have he := oneSide_sqErr_le_asymmetric G A ∅ hAB hbip x z hMB (le_refl 0)
      (by simp) (by simp) hS
    simpa using he
  · rw [mul_assoc (4 : ℝ) (B.card : ℝ) p]
    exact oneSide_sqErr_le_asymmetric G A B hAB hbip x z hMB
      ((abs_nonneg _).trans (hz w hw)) (fun v hv => (le_abs_self _).trans (hz v hv))
      (fun v hv => (neg_le_abs _).trans (hz v (mem_inter.mp hv).1)) hS

/-- Feasibility is symmetric in the two sides. -/
private lemma sd_feasible_swap {A B : Finset V} {kA kB : ℝ} {T : Finset V}
    (h : Feasible A B kA kB T) : Feasible B A kB kA T :=
  ⟨union_comm A B ▸ h.1, h.2.2, h.2.1⟩

/-- **The error on each side** [CGKLPZ26, proof of Lemma 4.3]: comparing the
minimizer `S` with the feasible `(S ∩ A) ∪ (M ∩ B)` gives
`∑_{u ∈ A} (ℓ_u(S) − ℓ_u(M))² ≤ 4 |B| p η`, and symmetrically on `B`. -/
private theorem sd_ls_side_err (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {p η : ℝ} (x : V → Bool) (z : V → ℝ)
    (hMA : ((A ∩ marked x).card : ℝ) ≤ A.card * p) (hMB : ((B ∩ marked x).card : ℝ) ≤ B.card * p)
    (hz : ∀ v ∈ A ∪ B, |sumErr G z x v| ≤ η) {S : Finset V}
    (hS : IsPsiMin G A B (A.card * p) (B.card * p) z S) :
    ∑ u ∈ A, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * B.card * p * η ∧
      ∑ u ∈ B, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * A.card * p * η := by
  refine ⟨oneSide_sqErr_le G A B hAB hbip x z hMB (fun v hv => hz v (mem_union_right _ hv)) hS, ?_⟩
  exact oneSide_sqErr_le G B A hAB.symm (fun u v h => (hbip u v h).symm) x z hMA
    (fun v hv => hz v (mem_union_left _ hv))
    ⟨sd_feasible_swap hS.1, fun T hT => hS.2 T (sd_feasible_swap hT)⟩

/-- **The error on each side** [CGKLPZ26, proof of Lemma 4.3]: comparing the
minimizer `S` with the feasible `(S ∩ A) ∪ (M ∩ B)` gives
`∑_{u ∈ A} (ℓ_u(S) − ℓ_u(M))² ≤ 4 |B| p η`, and symmetrically on `B`. -/
private theorem ls_side_err (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {p η : ℝ} (x : V → Bool) (z : V → ℝ)
    (hMA : ((A ∩ marked x).card : ℝ) ≤ A.card * p) (hMB : ((B ∩ marked x).card : ℝ) ≤ B.card * p)
    (hz : ∀ v ∈ A ∪ B, |sumErr G z x v| ≤ η) {S : Finset V}
    (hS : IsPsiMin G A B (A.card * p) (B.card * p) z S) :
    ∑ u ∈ A, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * B.card * p * η ∧
      ∑ u ∈ B, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ 4 * A.card * p * η := by
  exact sd_ls_side_err G A B hAB hbip x z hMA hMB hz hS

/-- `√(a · (4 b p η)) = 2 √(a b p η)`, valid for every sign of `a b p η`. -/
private lemma sp_sqrt_four (a b p η : ℝ) :
    Real.sqrt (a * (4 * b * p * η)) = 2 * Real.sqrt (a * b * p * η) := by
  rw [show a * (4 * b * p * η) = 2 ^ 2 * (a * b * p * η) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- A vertex outside `A ∪ B` of a bipartite graph has degree `0`. -/
private lemma sp_degree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {v : V} (hv : v ∉ A ∪ B) :
    G.degree v = 0 := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun w hw => hv ?_
  rw [SimpleGraph.mem_neighborFinset] at hw
  rcases hbip v w hw with h | h
  · exact mem_union_left _ h.1
  · exact mem_union_right _ h.1

/-- The cover volume splits into the high marked vertices of the two sides. -/
private lemma sp_cover_le (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA : ∀ v ∈ A, G.degree v ≤ dA) (hdB : ∀ v ∈ B, G.degree v ≤ dB)
    (τA τB : ℝ) (x : V → Bool) :
    markedVol G (univ \ thresholdSet G S A B τA τB) x ≤
      dA * ((A \ lowSet G S A τA) ∩ marked x).card +
        dB * ((B \ lowSet G S B τB) ∩ marked x).card := by
  set lA := lowSet G S A τA
  set lB := lowSet G S B τB
  have hlA : lA ⊆ A := filter_subset _ _
  have hlB : lB ⊆ B := filter_subset _ _
  have hdisj : Disjoint ((A \ lA) ∩ marked x) ((B \ lB) ∩ marked x) :=
    hAB.mono (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
  have hsub : (A \ lA) ∩ marked x ∪ (B \ lB) ∩ marked x ⊆
      (univ \ thresholdSet G S A B τA τB) ∩ marked x := by
    intro v hv
    simp only [thresholdSet, mem_union, mem_inter, mem_sdiff, mem_univ, true_and] at hv ⊢
    rcases hv with ⟨⟨hvA, hvl⟩, hvM⟩ | ⟨⟨hvB, hvl⟩, hvM⟩
    · exact ⟨fun h => h.elim hvl fun h' => disjoint_left.mp hAB hvA (hlB h'), hvM⟩
    · exact ⟨fun h => h.elim (fun h' => disjoint_left.mp hAB (hlA h') hvB) hvl, hvM⟩
  unfold markedVol
  rw [← sum_subset hsub, sum_union hdisj]
  · gcongr
    · calc ∑ v ∈ (A \ lA) ∩ marked x, G.degree v ≤ ∑ _v ∈ (A \ lA) ∩ marked x, dA :=
            sum_le_sum fun v hv => hdA v (mem_sdiff.mp (mem_inter.mp hv).1).1
        _ = dA * ((A \ lA) ∩ marked x).card := by rw [sum_const, smul_eq_mul, mul_comm]
    · calc ∑ v ∈ (B \ lB) ∩ marked x, G.degree v ≤ ∑ _v ∈ (B \ lB) ∩ marked x, dB :=
            sum_le_sum fun v hv => hdB v (mem_sdiff.mp (mem_inter.mp hv).1).1
        _ = dB * ((B \ lB) ∩ marked x).card := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro v hv hvT
    refine sp_degree_eq_zero G A B hbip fun hAB' => hvT ?_
    simp only [thresholdSet, mem_union, mem_inter, mem_sdiff, mem_univ, true_and] at hv ⊢
    rcases mem_union.mp hAB' with h | h
    · exact Or.inl ⟨⟨h, fun h' => hv.1 (Or.inl h')⟩, hv.2⟩
    · exact Or.inr ⟨⟨h, fun h' => hv.1 (Or.inr h')⟩, hv.2⟩

/-- **Separate thresholds** [CGKLPZ26, Lemma 4.3]. -/
private theorem sp_separate_thresholds (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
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
  obtain ⟨hEA, hEB⟩ := ls_side_err G A B hAB hbip x z hMA hMB hz hS
  refine ⟨?_, fun hx => ?_⟩
  · have hdisj : Disjoint (lowSet G S A τA) (lowSet G S B τB) :=
      hAB.mono (filter_subset _ _) (filter_subset _ _)
    have h1 := ls_vol_le G (thresholdSet G S A B τA τB) x
    have hsplit : ∑ u ∈ thresholdSet G S A B τA τB, (nbrCount G (marked x) u : ℝ) =
        ∑ u ∈ lowSet G S A τA, (nbrCount G (marked x) u : ℝ) +
          ∑ u ∈ lowSet G S B τB, (nbrCount G (marked x) u : ℝ) :=
      sum_union hdisj
    have hLA := ls_low_sum_le G S A x hτA.le
    have hLB := ls_low_sum_le G S B x hτB.le
    have hsA := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEA (Nat.cast_nonneg A.card))
    have hsB := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEB (Nat.cast_nonneg B.card))
    rw [sp_sqrt_four] at hsA hsB
    rw [show (B.card : ℝ) * A.card * p * η = A.card * B.card * p * η by ring] at hsB
    linarith
  · have hcov := sp_cover_le G S A B hAB hbip hdA hdB τA τB x
    have hHA := ls_high_marked_le G S A x hτA.le hx
    have hHB := ls_high_marked_le G S B x hτB.le hx
    have hcA : (((A \ lowSet G S A τA) ∩ marked x).card : ℝ) ≤ 4 * B.card * p * η / τA ^ 2 :=
      (le_div_iff₀ (pow_pos hτA 2)).mpr (hHA.trans hEA)
    have hcB : (((B \ lowSet G S B τB) ∩ marked x).card : ℝ) ≤ 4 * A.card * p * η / τB ^ 2 :=
      (le_div_iff₀ (pow_pos hτB 2)).mpr (hHB.trans hEB)
    calc (markedVol G (univ \ thresholdSet G S A B τA τB) x : ℝ)
        ≤ dA * (((A \ lowSet G S A τA) ∩ marked x).card : ℝ) +
            dB * (((B \ lowSet G S B τB) ∩ marked x).card : ℝ) := by
          exact_mod_cast hcov
      _ ≤ dA * (4 * B.card * p * η / τA ^ 2) + dB * (4 * A.card * p * η / τB ^ 2) := by
          gcongr
      _ = 4 * p * η * (dA * B.card / τA ^ 2 + dB * A.card / τB ^ 2) := by ring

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
  exact sp_separate_thresholds G A B hAB hbip hdA hdB hτA hτB x z hMA hMB hz hS

end QuantumQueryProblems.GraphCollision.Upper
