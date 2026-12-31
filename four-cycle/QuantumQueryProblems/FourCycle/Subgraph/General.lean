import QuantumQueryProblems.FourCycle.Subgraph.ParametersD
import QuantumQueryProblems.FourCycle.Subgraph.Complete

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the general theorem

Milestone S8 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, section 2.4: for every finite simple
graph `H` with `InterpHyp H d` (connected, minimum degree at least two, strictly 2-balanced,
`1 ≤ d`, every set of at most `d + 1` edges acyclic), deciding whether an `N`-vertex graph
contains a copy of `H` takes `Ω(N^{r(H,d)})` XOR queries, `r(H, d) = expo H d =
1 + (1 − θ) d/(2(d + 2))`, `θ = (v − 2)/(m − 1)`. The constants are existential (Decision S-D4).

* `interpolation_lower`: the input is any graph `G` on `Fin N` with at most one copy of `H`,
  read through `Lower.adjRead` on `Sym2 (Fin N)`; an XOR decider with error at most `1/3` on
  every such graph makes `t ≥ c N^{r}` queries for `N ≥ N₀`.
* `interpolation_detection_lower`: the unrestricted corollary, on all graphs on `Fin N`.

`H` need not be bipartite: the analysis runs on the complete host `Host.complete N`
(`Subgraph.Complete`, Decision S-D2), whose slots are the pairs of distinct vertices of `Fin N`;
a decider on `Sym2 (Fin N)` restricts to the host's promised inputs (`xorComputes_restrictIdx`
along `Plain.offIdx`; the host graph of `x` has adjacency read `x` padded by zeros on the
diagonal), with no padding of the vertex set.

## Proof

1. *The shape of `H`* (`InterpHyp.add_two_le_card`, `InterpHyp.card_le_card_edgeFinset`):
   minimum degree two makes `H` not a forest (a connected acyclic `H` would be a tree with a
   leaf), so `H` has a cycle; its edge set has length at least `d + 2` (every set of at most
   `d + 1` edges is acyclic, and the cycle transfers to the graph of its edges), and at most `v`
   (its `support` repeats the starting vertex at the end; deleting the first occurrence,
   `support.tail`, leaves a list of distinct vertices of the same length). So `d + 2 ≤ v`; the
   handshake lemma gives `v ≤ m`, so `d < m` and `θ < 1`.
2. *The parameters* (`InterpHyp.exists_degParams`): `κ = (10·2^{m+v+1} v^v m²)⁻¹` (planting
   bound and moment constant), the gap `γ > 0` of S2 (`InterpHyp.exists_overlapGap`), and the
   moment threshold at `e = v⌈1/γ⌉` with a `k₀` such that `(v(A + 3)k₀)^e ≤ 2^{k₀−1}`
   (`exists_pow_le_two_pow`, from `k^e/2^k → 0`); then `DegParams H d κ γ n` holds for every
   `n ≥ n₀ = max(2v, 2^{k₀}, ⌈L^{1/ρ}⌉, ⌈tailConstD⌉)`, where `ρ = (1 − θ)/(d + 2)` and `L` is
   the larger of the degree and scale thresholds on `n^ρ`.
3. *The bound* (`promised_bound_deg` of `Subgraph.ParametersD` on `Host.complete N`, with
   `M ≥ N^v/(2^v v!)` copies, `Host.card_slotCopies_complete_bounds`):
   `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) S/N^r` with `S = √K_H/√(κ^d)`. For
   `N > v² S 2^v·2/3` this forces `t ≥ 1`, and then `c N^r ≤ t` with
   `c = (3/2)·2^{−v}/((192(v + 2) + v²) S)`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Lower (adjRead)

/-! ## The shape of a pattern under the interpolation hypotheses -/

section Shape

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

/-- **`H` is not a forest**: a connected acyclic graph is a tree, and a tree with at least two
vertices has a vertex of degree one. -/
theorem InterpHyp.not_isAcyclic (hH : InterpHyp H d) : ¬ H.IsAcyclic := by
  intro hac
  obtain ⟨u⟩ := hH.connected.nonempty
  obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj u).1 (by have := hH.two_le_degree u; omega)
  have : Nontrivial V := ⟨⟨u, w, H.ne_of_adj hw⟩⟩
  obtain ⟨x, hx⟩ := (SimpleGraph.IsTree.mk hH.connected hac).exists_vert_degree_one_of_nontrivial
  have := hH.two_le_degree x
  omega

/-- **`d + 2 ≤ v`**: a cycle of `H` has at least `d + 2` edges, since its edge set is a set of
edges of `H` that is not acyclic, and at most `v` edges, since its length is that of
`support.tail`, a list of distinct vertices (the full `support` repeats the starting vertex). -/
theorem InterpHyp.add_two_le_card (hH : InterpHyp H d) : d + 2 ≤ Fintype.card V := by
  have hna := hH.not_isAcyclic
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hna
  obtain ⟨u, c, hc⟩ := hna
  set J : Finset (Sym2 V) := c.edges.toFinset with hJdef
  have hJsub : J ⊆ H.edgeFinset := fun e he =>
    H.mem_edgeFinset.2 (c.edges_subset_edgeSet (List.mem_toFinset.1 he))
  have hJcard : J.card = c.length := by
    rw [hJdef, List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  have hlen : c.length ≤ Fintype.card V := by
    have h1 := hc.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support] at h1
    omega
  by_contra hlt
  have hac := hH.acyclic J hJsub (by omega)
  have hmem : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Finset.mem_coe.2 (List.mem_toFinset.2 he),
      H.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩
  exact hac _ (hc.transfer hmem)

/-- **`v ≤ m`**: the degrees are at least two and sum to `2m`. -/
theorem InterpHyp.card_le_card_edgeFinset (hH : InterpHyp H d) :
    Fintype.card V ≤ H.edgeFinset.card := by
  have h := H.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _u : V, 2 ≤ ∑ u : V, H.degree u := Finset.sum_le_sum fun u _ => hH.two_le_degree u
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- `d < m`. -/
theorem InterpHyp.lt_card_edgeFinset (hH : InterpHyp H d) : d < H.edgeFinset.card := by
  have := hH.add_two_le_card
  have := hH.card_le_card_edgeFinset
  omega

/-- `θ < 1`, from `v ≤ m`. -/
theorem InterpHyp.thetaS_lt_one (hH : InterpHyp H d) : thetaS H < 1 := by
  have hv := hH.add_two_le_card
  have hd := hH.one_le
  have hm : (Fintype.card V : ℝ) ≤ H.edgeFinset.card := by
    exact_mod_cast hH.card_le_card_edgeFinset
  have h3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 3 ≤ Fintype.card V by omega)
  unfold thetaS
  rw [div_lt_one (by linarith)]
  linarith

/-- `θ ≥ 0`. -/
theorem InterpHyp.thetaS_nonneg (hH : InterpHyp H d) : 0 ≤ thetaS H := by
  have hv := hH.add_two_le_card
  have hm := hH.card_le_card_edgeFinset
  have hd := hH.one_le
  exact thetaS_nonneg_of (by omega) (by omega)

/-- `r(H, d) ≥ 1`, from `θ < 1`. -/
theorem InterpHyp.one_le_expo (hH : InterpHyp H d) : 1 ≤ expo H d := by
  rw [expo_eq_thetaS]
  have := hH.thetaS_lt_one
  have h0 : 0 ≤ (1 - thetaS H) * d / (2 * (d + 2)) := by
    apply div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
  linarith

end Shape

/-! ## The parameters for large `n` -/

section Exists

/-- **The moment constant `k₀`**: for all `a` and `e` there is `k₀ ≥ max(1, 2e)` with
`(a k₀)^e ≤ 2^{k₀−1}`, since `k^e/2^k → 0`. -/
theorem exists_pow_le_two_pow (a e : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 2 * e ≤ k₀ ∧ (a * k₀) ^ e ≤ 2 ^ (k₀ - 1) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < (a : ℝ) ^ e + 1 := by positivity
  have hε : (0 : ℝ) < 1 / (2 * ((a : ℝ) ^ e + 1)) := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε)
  refine ⟨max K (2 * e + 1), by omega, by omega, ?_⟩
  set k := max K (2 * e + 1) with hkdef
  have hk := hK k (le_max_left _ _)
  have hk1 : 1 ≤ k := by omega
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_lt_iff₀ h2] at hk
  have hsplit : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hk
  have hreal : ((a * k : ℕ) : ℝ) ^ e ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by
    push_cast
    have hae : (a : ℝ) ^ e ≤ (a : ℝ) ^ e + 1 := by linarith
    calc ((a : ℝ) * k) ^ e = (a : ℝ) ^ e * (k : ℝ) ^ e := mul_pow _ _ _
      _ ≤ ((a : ℝ) ^ e + 1) * (k : ℝ) ^ e := mul_le_mul_of_nonneg_right hae (by positivity)
      _ ≤ ((a : ℝ) ^ e + 1) * (1 / (2 * ((a : ℝ) ^ e + 1)) * (2 * 2 ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left hk.le hpos.le
      _ = 2 ^ (k - 1) := by field_simp
  exact_mod_cast hreal

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

/-- **The parameters exist for large `n`**: under `InterpHyp H d` there are `κ`, `γ` and `n₀`
with `DegParams H d κ γ n` for every `n ≥ n₀`. -/
theorem InterpHyp.exists_degParams (hH : InterpHyp H d) :
    ∃ κ γ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParams H d κ γ n := by
  obtain ⟨γ, hγ, hgap⟩ := hH.exists_overlapGap
  have hv := hH.add_two_le_card
  have hmv := hH.card_le_card_edgeFinset
  have hdm := hH.lt_card_edgeFinset
  have hθ1 := hH.thetaS_lt_one
  set v := Fintype.card V with hvdef
  set m := H.edgeFinset.card with hmdef
  -- the constant `κ = (P Q)⁻¹`, `P = 2^{m+v+1} v^v`, `Q = 10 m²`
  set P : ℝ := 2 ^ (m + v + 1) * (v : ℝ) ^ v with hPdef
  set Q : ℝ := 10 * (m : ℝ) ^ 2 with hQdef
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ hv1)
  have hQ10 : 10 ≤ Q := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    rw [hQdef]; linarith
  set κ : ℝ := (P * Q)⁻¹ with hκdef
  have hPQ : 0 < P * Q := by positivity
  have hκ0 : 0 < κ := inv_pos.2 hPQ
  have hκ1 : κ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hκe : κ ^ (d + 2) ≤ κ := pow_le_of_le_one hκ0.le hκ1 (by omega)
  have hPκ : P * κ = Q⁻¹ := by
    rw [hκdef, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hplant : 2 ^ (m + v + 1) * (v : ℝ) ^ v * κ ^ (d + 2) ≤ 1 := by
    calc 2 ^ (m + v + 1) * (v : ℝ) ^ v * κ ^ (d + 2) ≤ P * κ :=
          mul_le_mul_of_nonneg_left hκe (by positivity)
      _ = Q⁻¹ := hPκ
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hmom : momentConst H (κ ^ (d + 2)) ≤ 1 / 10 := by
    unfold momentConst
    rw [← hmdef, ← hvdef]
    have h2 : (2 : ℝ) ^ (m + v) ≤ P := by
      calc (2 : ℝ) ^ (m + v) ≤ 2 ^ (m + v + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 ^ (m + v + 1) * 1 := (mul_one _).symm
        _ ≤ P := mul_le_mul_of_nonneg_left (one_le_pow₀ hv1) (by positivity)
    calc (m : ℝ) ^ 2 * 2 ^ (m + v) * κ ^ (d + 2) ≤ (m : ℝ) ^ 2 * P * κ := by
          gcongr
      _ = (m : ℝ) ^ 2 * Q⁻¹ := by rw [mul_assoc, hPκ]
      _ = 1 / 10 := by rw [hQdef]; field_simp
  -- the moment threshold
  set A := tailExp d with hAdef
  obtain ⟨g, hg⟩ : ∃ g : ℕ, 1 ≤ γ * g := ⟨⌈1 / γ⌉₊, by
    calc (1 : ℝ) = γ * (1 / γ) := (mul_one_div_cancel hγ.ne').symm
      _ ≤ γ * ⌈1 / γ⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le⟩
  have hve : (v : ℝ) ≤ γ * ((v * g : ℕ) : ℝ) := by
    push_cast
    calc (v : ℝ) = v * 1 := (mul_one _).symm
      _ ≤ v * (γ * g) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = γ * (v * g) := by ring
  obtain ⟨k₀, hk1, hke, hk⟩ := exists_pow_le_two_pow (v * (A + 3)) (v * g)
  -- the degree and scale thresholds on `n^ρ`
  set ρ : ℝ := (1 - thetaS H) / ((d : ℝ) + 2) with hρdef
  have hρ : 0 < ρ := div_pos (by linarith) (by positivity)
  have hκd : 0 < κ ^ (d + 2) := pow_pos hκ0 _
  set L : ℝ := max (max (((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2))
    (scaleMin d v / κ)) 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  refine ⟨κ, γ, max (max (2 * v) (2 ^ k₀))
    (max ⌈L ^ ρ⁻¹⌉₊ ⌈tailConstD H d (resPow d) (copyConst v)⌉₊), fun n hn => ?_⟩
  have hn2v : 2 * v ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnk : 2 ^ k₀ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnL : ⌈L ^ ρ⁻¹⌉₊ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnT : ⌈tailConstD H d (resPow d) (copyConst v)⌉₊ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hnk
  have hρL : L ≤ (n : ℝ) ^ ρ := by
    have h1 : L ^ ρ⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnL)
    calc L = (L ^ ρ⁻¹) ^ ρ := (Real.rpow_inv_rpow (by linarith) hρ.ne').symm
      _ ≤ (n : ℝ) ^ ρ := Real.rpow_le_rpow (by positivity) h1 hρ.le
  have hρ1 : 1 ≤ (n : ℝ) ^ ρ := hL1.trans hρL
  exact {
    verts := hv
    edges := hdm
    gap := hgap
    pos := hκ0
    plant := hplant
    moment_const := hmom
    size := hn2v
    moment := moment_threshold_order (v := v) (A := A) (e := v * g) (k₀ := k₀) (by omega) hk1
      hke hk hnk hγ.le hve
    degree := by
      refine degree_threshold_d hρ hn1 (by omega) ?_
      have hT : ((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2) ≤ (n : ℝ) ^ ρ :=
        (le_trans (le_max_left _ _) (le_max_left _ _)).trans hρL
      have hpow : (n : ℝ) ^ ρ ≤ ((n : ℝ) ^ ρ) ^ (d + 2 - 1) := le_self_pow₀ hρ1 (by omega)
      calc (((A : ℕ) : ℝ) + 1) / ρ + 3
          = κ ^ (d + 2) * (((((A : ℕ) : ℝ) + 1) / ρ + 3) / κ ^ (d + 2)) := by
            field_simp
        _ ≤ κ ^ (d + 2) * ((n : ℝ) ^ ρ) ^ (d + 2 - 1) :=
            mul_le_mul_of_nonneg_left (hT.trans hpow) hκd.le
    scale := by
      have hT : scaleMin d v / κ ≤ (n : ℝ) ^ ρ :=
        (le_trans (le_max_right _ _) (le_max_left _ _)).trans hρL
      calc scaleMin d v = κ * (scaleMin d v / κ) := by field_simp
        _ ≤ κ * (n : ℝ) ^ ρ := mul_le_mul_of_nonneg_left hT hκ0.le
    tail := (Nat.le_ceil _).trans (by exact_mod_cast hnT) }

end Exists

/-! ## The general theorem -/

section General

/-- **The general theorem** (the plan's section 2.4): for every finite simple graph `H` with
`InterpHyp H d`, there are `c > 0` and `N₀` such that for `N ≥ N₀`, an algorithm on any finite
workspace that decides with `t` XOR queries to the adjacency bits `Lower.adjRead G` of a graph
`G` on `Fin N` whether `G` contains a copy of `H`, with error at most `1/3` on every graph with
at most one copy of `H`, satisfies `c N^{r(H,d)} ≤ t`, `r(H, d) = expo H d`. -/
theorem interpolation_lower {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ expo H d ≤ t := by
  obtain ⟨κ, γ, n₀, hP⟩ := hH.exists_degParams
  have hκ := (hP n₀ le_rfl).pos
  set v := Fintype.card V with hvdef
  set a : ℝ := 3 / 2 * (1 / 2) ^ v with hadef
  set S : ℝ := Real.sqrt (degConst H d) / Real.sqrt (κ ^ d) with hSdef
  set b : ℝ := 192 * ((v : ℝ) + 2) + (v : ℝ) ^ 2 with hbdef
  have hK : 0 < degConst H d := by
    unfold degConst
    have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos v).le
    linarith
  have hS : 0 < S := div_pos (Real.sqrt_pos.2 hK) (Real.sqrt_pos.2 (pow_pos hκ d))
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  refine ⟨a / (b * S), by positivity, max n₀ (⌈(v : ℝ) ^ 2 * S / a⌉₊ + 1), ?_⟩
  intro N hN W _ _ A t hA
  have hPN := hP N (le_trans (le_max_left _ _) hN)
  have hNc : ⌈(v : ℝ) ^ 2 * S / a⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hn := hPN.size
  have := Host.nonempty_copy_complete hH.noIsolated hn
  have hM : copyConst v * (N : ℝ) ^ v ≤ Fintype.card ((Host.complete N).Copy H) := by
    unfold copyConst
    rw [inv_mul_le_iff₀ (by positivity)]
    unfold Host.Copy
    rw [Fintype.card_coe]
    exact_mod_cast (Host.card_slotCopies_complete_bounds hH.noIsolated hn).1
  have hA' : XorComputesWithErrorOn (A.restrictIdx Plain.offIdx) t
      (fun x : (Host.complete N).Promised H => x.1)
      (fun x => answer H ((Host.complete N).graph x.1)) (1 / 3) :=
    Lower.xorComputes_restrictIdx A Plain.offIdx t hA fun y =>
      ⟨⟨(Host.complete N).graph y.1, y.2⟩, Host.adjRead_complete_graph y.1, rfl⟩
  have key := promised_bound_deg hH hPN (Host.complete N) hM (A.restrictIdx Plain.offIdx) t hA'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : 0 < (N : ℝ) ^ expo H d := Real.rpow_pos_of_pos (by linarith) _
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ expo H d := Real.self_le_rpow_of_one_le hN1 hH.one_le_expo
  rw [div_mul_eq_div_div, ← hSdef, mul_div_assoc', le_div_iff₀ hNr, ← hvdef, ← hadef] at key
  -- `key : a N^r ≤ (192(v + 2)t + v²) S`
  have hNbig : (v : ℝ) ^ 2 * S / a < N := by
    have := Nat.le_ceil ((v : ℝ) ^ 2 * S / a)
    have h' : ((⌈(v : ℝ) ^ 2 * S / a⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNc
    push_cast at h'
    linarith
  have hbig : (v : ℝ) ^ 2 * S < a * (N : ℝ) ^ expo H d := by
    rw [div_lt_iff₀ ha] at hNbig
    calc (v : ℝ) ^ 2 * S < N * a := hNbig
      _ ≤ (N : ℝ) ^ expo H d * a := mul_le_mul_of_nonneg_right hNN ha.le
      _ = a * (N : ℝ) ^ expo H d := mul_comm _ _
  have ht : (1 : ℝ) ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have h0' : (192 * ((v : ℝ) + 2) * ((0 : ℕ) : ℝ) + (v : ℝ) ^ 2) * S = (v : ℝ) ^ 2 * S := by
        simp
      linarith
    · exact_mod_cast h0
  have hBt : 192 * ((v : ℝ) + 2) * t + (v : ℝ) ^ 2 ≤ b * t := by
    rw [hbdef]
    have : (v : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 * t := le_mul_of_one_le_right (by positivity) ht
    linarith
  have hfin : a * (N : ℝ) ^ expo H d ≤ t * (b * S) := by
    calc a * (N : ℝ) ^ expo H d ≤ (192 * ((v : ℝ) + 2) * t + (v : ℝ) ^ 2) * S := key
      _ ≤ b * t * S := mul_le_mul_of_nonneg_right hBt hS.le
      _ = t * (b * S) := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hfin

/-- **The unrestricted corollary**: the same bound for deciders that are correct on all graphs
on `Fin N`. -/
theorem interpolation_detection_lower {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hH : InterpHyp H d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ expo H d ≤ t := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_lower H hH
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN W _ _ A t hA
  exact h hN A t fun G => hA G.1

end General

end QuantumQueryProblems.FourCycle.Subgraph
