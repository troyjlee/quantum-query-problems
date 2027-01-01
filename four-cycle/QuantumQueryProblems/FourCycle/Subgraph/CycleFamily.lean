import QuantumQueryProblems.FourCycle.Subgraph.Blocks.GirthUniform

set_option linter.style.header false

/-!
# Subgraph detection: every cycle

The cycle rows of the paper's table and the cycle formula of its section of examples: for every
`n ≥ 3` the cycle `Cₙ = cycleGraph n` satisfies `InterpHyp (cycleGraph n) (n − 2)`
(`interpHyp_cycle`), so the interpolation theorem gives the exponent
`1 + (n − 2)/(2 (n − 1) n)` (`expo_cycle`): `13/12`, `16/15`, `59/56` at `n = 4, 6, 8`.

* `interpHyp_of_card_eq`: a connected pattern of minimum degree two with as many edges as
  vertices (a cycle) is strictly 2-balanced, and every edge set with fewer edges than vertices is
  a forest. Both follow from the edge count `Blocks.card_add_le_of_connected`: a proper nonempty
  edge set with `ℓ` edges meets at least `ℓ + 1` vertices, while a cycle with `ℓ` edges meets at
  most `ℓ`.
* `cycle_lower`, `cycle_detection_lower`: `c N^{1 + (n−2)/(2(n−1)n)} ≤ t` for `N ≥ N₀`, under the
  one-copy promise and on all graphs on `Fin N` (XOR oracle).
* `even_cycle_bipartite_lower`: for even `n`, the known-bipartition form `BipLowerBound`, with the
  parity colouring `evenCycleColoring`.
* `c8_bipartite_lower`, `c8_detection_lower`, `c8_lower`: the `C₈` row, exponent `59/56`.

The constants are existential (they come from `interpolation_lower_theta` and its corollaries);
the explicit constants of the other table rows are in `Subgraph.Main`, `Subgraph.Cycles` and
`Subgraph.Heawood`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Lower (adjRead)

section Unicyclic

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

omit [Fintype V] in
/-- The endpoints of the edges of a cycle are among its at most `length` vertices. -/
theorem card_support_edges_le {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    [Fintype V] : (support p.edges.toFinset).card ≤ p.length := by
  classical
  have hsub : support p.edges.toFinset ⊆ p.support.tail.toFinset := by
    intro w hw
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hw
    obtain ⟨e, he, hwe⟩ := hw
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hwe
    have hw : w ∈ p.support := p.fst_mem_support_of_mem_edges he
    rw [List.mem_toFinset]
    rw [← p.cons_tail_support] at hw
    rcases List.mem_cons.1 hw with rfl | h
    · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
    · exact h
  calc (support p.edges.toFinset).card ≤ p.support.tail.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = p.length := by rw [List.length_tail, SimpleGraph.Walk.length_support]; rfl

omit [DecidableEq V] in
/-- **Edge sets with fewer edges than vertices are forests** in a connected pattern of minimum
degree two with `m = v`: a cycle with edge set `K ⊂ E(H)` would have `|K|` edges on at most
`|K|` vertices, against `v + 1 + |K| ≤ m + |supp K|`. -/
theorem acyclic_of_card_eq (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hm : H.edgeFinset.card = Fintype.card V) {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (hlt : J.card < Fintype.card V) :
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic := fun u p hp => by
  classical
  have hKJ : p.edges.toFinset ⊆ J := fun e he => by
    rw [List.mem_toFinset] at he
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  have hK : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
  have hKJc := Finset.card_le_card hKJ
  have hKE : p.edges.toFinset ⊂ H.edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hKJ.trans hJ, fun h => ?_⟩
    rw [h] at hKJc
    omega
  have h3 := hp.three_le_length
  have hne : p.edges.toFinset.Nonempty := Finset.card_pos.1 (by omega)
  have key := Blocks.card_add_le_of_connected hc hd hKE hne
  have hs := card_support_edges_le hp
  omega

/-- A nonempty proper edge set of a connected pattern of minimum degree two with `m = v` meets at
least `|J| + 1` vertices. -/
theorem succ_card_le_support (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hm : H.edgeFinset.card = Fintype.card V) {J : Finset (Sym2 V)} (hJ : J ⊂ H.edgeFinset)
    (hne : J.Nonempty) : J.card + 1 ≤ (support J).card := by
  have := Blocks.card_add_le_of_connected hc hd hJ hne
  omega

/-- **The hypotheses for a pattern with as many edges as vertices**: connected, minimum degree
two and `m = v` (a cycle) give `InterpHyp H d` for every `1 ≤ d ≤ v − 2`. -/
theorem interpHyp_of_card_eq (hc : H.Connected) (hd : ∀ u, 2 ≤ H.degree u)
    (hm : H.edgeFinset.card = Fintype.card V) {d : ℕ} (h1 : 1 ≤ d)
    (hdv : d + 2 ≤ Fintype.card V) : InterpHyp H d where
  connected := hc
  two_le_degree := hd
  strict2bal := fun J hJ h2 => by
    have hne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hs := succ_card_le_support hc hd hm hJ hne
    rw [hm]
    have hs' : (J.card : ℝ) + 1 ≤ (support J).card := by exact_mod_cast hs
    have h2' : (2 : ℝ) ≤ J.card := by exact_mod_cast h2
    have hv : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 3 ≤ Fintype.card V)
    nlinarith
  one_le := h1
  acyclic := fun J hJ hcard => acyclic_of_card_eq hc hd hm hJ (by omega)

end Unicyclic

section Cycles

/-- Every vertex of `Cₙ`, `n ≥ 3`, has degree two. -/
theorem cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (SimpleGraph.cycleGraph n).degree u = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

/-- `Cₙ`, `n ≥ 3`, has `n` edges (handshake). -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeFinset.card = n := by
  have h := (SimpleGraph.cycleGraph n).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- **`Cₙ` satisfies the hypotheses at `d = n − 2`** for every `n ≥ 3`. -/
theorem interpHyp_cycle {n : ℕ} (hn : 3 ≤ n) : InterpHyp (SimpleGraph.cycleGraph n) (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact interpHyp_of_card_eq SimpleGraph.cycleGraph_connected
    (fun u => (cycleGraph_degree hn u).ge)
    (by rw [card_edgeFinset_cycleGraph hn, Fintype.card_fin]) (by omega)
    (by rw [Fintype.card_fin]; omega)

/-- **The cycle exponent**: `expo Cₙ (n − 2) = 1 + (n − 2)/(2 (n − 1) n)`. -/
theorem expo_cycle {n : ℕ} (hn : 3 ≤ n) :
    expo (SimpleGraph.cycleGraph n) (n - 2) = 1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1) * n) := by
  unfold expo
  rw [card_edgeFinset_cycleGraph hn, Fintype.card_fin, Nat.cast_sub (by omega : 2 ≤ n)]
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (n : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : (n : ℝ) - 2 + 2 ≠ 0 := by rw [sub_add_cancel]; exact h2
  push_cast
  field_simp
  ring

/-- The parity colouring of an even cycle. -/
def evenCycleColoring {n : ℕ} (hn : Even n) : (SimpleGraph.cycleGraph n).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => decide (v.val % 2 = 1)) fun {u v} h => by
    obtain ⟨r, hr⟩ := hn
    rw [SimpleGraph.cycleGraph_adj'] at h
    have hu := u.isLt
    have hv := v.isLt
    simp only [ne_eq, decide_eq_decide]
    rcases le_or_gt v u with huv | huv
    · have e1 : ((u - v : Fin n) : ℕ) = u - v := Fin.coe_sub_iff_le.2 huv
      rcases h with h | h
      · omega
      · rcases lt_or_eq_of_le huv with huv' | huv'
        · have e2 : ((v - u : Fin n) : ℕ) = n + v - u := Fin.coe_sub_iff_lt.2 huv'
          omega
        · subst huv'
          omega
    · have e1 : ((v - u : Fin n) : ℕ) = v - u := Fin.coe_sub_iff_le.2 huv.le
      have e2 : ((u - v : Fin n) : ℕ) = n + u - v := Fin.coe_sub_iff_lt.2 huv
      omega

/-- **Every cycle, at most one copy**: for `n ≥ 3` there are `c > 0` and `N₀` such that an XOR
decider for `Cₙ` on graphs on `Fin N` with at most one copy makes
`t ≥ c N^{1 + (n−2)/(2(n−1)n)}` queries once `N ≥ N₀`. -/
theorem cycle_lower {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies (SimpleGraph.cycleGraph n) G).card ≤ 1} =>
          adjRead G.1)
        (fun G => answer (SimpleGraph.cycleGraph n) G.1) (1 / 3) →
      c * (N : ℝ) ^ (1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1) * n)) ≤ t := by
  have h := interpolation_lower_theta _ (interpHyp_cycle hn).toTheta
  rwa [expoTheta_thetaS, expo_cycle hn] at h

/-- **Every cycle, all graphs**: the same bound for deciders on all graphs on `Fin N`. -/
theorem cycle_detection_lower {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead
        (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph n) G) (1 / 3) →
      c * (N : ℝ) ^ (1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1) * n)) ≤ t := by
  have h := interpolation_detection_lower_theta _ (interpHyp_cycle hn).toTheta
  rwa [expoTheta_thetaS, expo_cycle hn] at h

/-- **Every even cycle, known bipartition**: for even `n ≥ 4`, the public-bipartition bound with
at most one copy, `BipLowerBound (cycleGraph n) N (c N^{1 + (n−2)/(2(n−1)n)})` for `N ≥ N₀`. -/
theorem even_cycle_bipartite_lower {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      BipLowerBound (SimpleGraph.cycleGraph n) N
        (c * (N : ℝ) ^ (1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1) * n))) := by
  have h := interpolation_bipartite_lower_theta _ (evenCycleColoring he)
    (interpHyp_cycle hn).toTheta
  rwa [expoTheta_thetaS, expo_cycle hn] at h

/-- `C₈`, the eight-cycle. -/
abbrev C8 : SimpleGraph (Fin 8) := SimpleGraph.cycleGraph 8

/-- **The `C₈` exponent**: `1 + 6/(2·7·8) = 59/56`. -/
theorem cycle_expo_eight :
    (1 + ((8 : ℕ) - 2 : ℝ) / (2 * ((8 : ℕ) - 1 : ℝ) * (8 : ℕ))) = 59 / 56 := by
  norm_num

/-- **`C₈`, known bipartition and at most one copy**: `BipLowerBound C8 N (c N^{59/56})` for
`N ≥ N₀` (the table row). -/
theorem c8_bipartite_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      BipLowerBound C8 N (c * (N : ℝ) ^ ((59 : ℝ) / 56)) := by
  have h := even_cycle_bipartite_lower (n := 8) (by norm_num) ⟨4, rfl⟩
  rwa [cycle_expo_eight] at h

/-- **`C₈`, at most one copy**: `c N^{59/56} ≤ t` for `N ≥ N₀`. -/
theorem c8_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies C8 G).card ≤ 1} => adjRead G.1)
        (fun G => answer C8 G.1) (1 / 3) →
      c * (N : ℝ) ^ ((59 : ℝ) / 56) ≤ t := by
  have h := cycle_lower (n := 8) (by norm_num)
  rwa [cycle_expo_eight] at h

/-- **`C₈` detection on all graphs**: `c N^{59/56} ≤ t` for `N ≥ N₀`. -/
theorem c8_detection_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer C8 G) (1 / 3) →
      c * (N : ℝ) ^ ((59 : ℝ) / 56) ≤ t := by
  have h := cycle_detection_lower (n := 8) (by norm_num)
  rwa [cycle_expo_eight] at h

end Cycles

end QuantumQueryProblems.FourCycle.Subgraph
