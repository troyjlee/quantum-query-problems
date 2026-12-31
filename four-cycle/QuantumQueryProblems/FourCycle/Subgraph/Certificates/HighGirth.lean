import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Girth
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Deletion
import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Densest

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A fixed high-girth pattern with a near-quadratic bound

G3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7) and `high-girth-certificates.tex`
(the proposed consequence on p. 1 and its proof on p. 3, "Choosing a high-girth pattern"): for
every `g` and every `ε > 0` there is a fixed bipartite pattern `H` of girth at least `g`,
connected and strictly 2-balanced, such that every XOR decider for `H` on `N` vertices, with a
public bipartition and the promise of at most one copy (counted as an edge set), with error `1/3`
makes at least `c N^{2 − ε}` queries for `N ≥ N₀` (`highGirth_bipLowerBound`). The pattern is
chosen before `c`, `N₀` and `N`; `c` and `N₀` depend on `H` and `ε`.

The proof (`exists_highGirth_pattern`) follows the note:

* take `h ≥ 2` with `6/ε < h`, so `(2h − 1)/(h + 1) = 2 − 3/(h + 1) > 2 − ε/2`, and an integer
  `L ≥ max(16h² + 8h/ε, h)`;
* take a bipartite graph `bipGraph x` of girth at least `g` on `2s` vertices with at least
  `L · 2s` edges (`exists_bipGraph_girth`, the deletion method); its `L · 2s ≤ e ≤ s²` edges force
  `s ≥ 2L ≥ 2h`;
* take a densest set `U` (`exists_isDensest`): `λ = e(U)/(|U| − (2h − 1)) ≥ e/(2s) ≥ L`, as the
  whole vertex set competes; then `H = B[U]` (`onFin`) satisfies `GirthHyp H h v (2h − 1)` with
  `Δ = v = |U|` (`girthHyp_onFin`), is strictly 2-balanced (`strictTwoBal_onFin`), connected
  (`connected_of_strictBal`), bipartite, and has girth at least that of `B` (`le_egirth_onFin`);
* its exponent is `γ ≥ (2h − 1)/(h + 1) − 4h/λ > 2 − ε/2 − ε/2` (`girthExpo_onFin_ge`).

G2's `girth_bipLowerBound` at `ξ = γ − (2 − ε) > 0` then gives the bound. The note proves
`d = (h − 1)Δ < m` with `Δ` the maximum degree; here `Δ = v` (any bound on the degrees is allowed
by `GirthHyp`), which costs only the constant in `4h/λ`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open QuantumQueryComplexity Finset

/-- **A fixed high-girth pattern**: for every `g` and `ε > 0` there are `h ≥ 2` and a pattern `H`
on `Fin v` satisfying the hypotheses of G2 at `B = 2h − 1`, `Δ = v`, with girth at least `g`,
connected and strictly 2-balanced, whose exponent `γ` of (2) exceeds `2 − ε`. -/
theorem exists_highGirth_pattern (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj) (h : ℕ),
      2 ≤ h ∧ GirthHyp H h v (2 * h - 1) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧
      StrictTwoBal H ∧ 2 - ε < girthExpo H h v (2 * h - 1) := by
  -- The matching size `h`: `3/(h + 1) < ε/2`.
  obtain ⟨h, hh2, hhε⟩ : ∃ h : ℕ, 2 ≤ h ∧ 6 / ε < h := by
    refine ⟨⌈6 / ε⌉₊ + 2, by omega, ?_⟩
    have := Nat.le_ceil (6 / ε)
    push_cast
    linarith
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  -- The density threshold `L ≥ 16h² + 8h/ε`.
  obtain ⟨L, hL, hLh⟩ : ∃ L : ℕ, 16 * (h : ℝ) ^ 2 + 8 * h / ε ≤ L ∧ h ≤ L := by
    refine ⟨⌈16 * (h : ℝ) ^ 2 + 8 * h / ε⌉₊ + h, ?_, by omega⟩
    have := Nat.le_ceil (16 * (h : ℝ) ^ 2 + 8 * h / ε)
    push_cast
    linarith
  -- The base graph: bipartite, girth at least `g`, at least `L · 2s` edges.
  obtain ⟨s, x, hs0, hgirth, hedges⟩ := exists_bipGraph_girth g L
  have hcardX : Fintype.card (Fin s ⊕ Fin s) = 2 * s := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hes : (bipGraph x).edgeFinset.card ≤ s * s := by
    rw [card_edgeFinset_bipGraph]
    calc (univ.filter fun i : Fin s × Fin s => x i = true).card ≤ (univ : Finset _).card :=
          card_filter_le _ _
      _ = s * s := by rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsL : 2 * L ≤ s := by
    have h1 : L * (2 * s) ≤ s * s := hedges.trans hes
    have h2 : 2 * L * s ≤ s * s := by linarith
    exact Nat.le_of_mul_le_mul_right h2 hs0
  have hX : 2 * h ≤ Fintype.card (Fin s ⊕ Fin s) := by rw [hcardX]; omega
  -- The densest set.
  obtain ⟨U, hD⟩ := exists_isDensest (bipGraph x) h hX
  have hlam : (L : ℝ) ≤ relDens (bipGraph x) (2 * h - 1) U := by
    refine le_trans ?_ (hD.max univ (by rw [card_univ]; exact hX))
    rw [relDens, eIn_univ, card_univ, hcardX]
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
    have hhs : (2 * (h : ℝ) - 1) < 2 * s := by
      have : ((2 * h : ℕ) : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast hX.trans hcardX.le
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) - (2 * h - 1) := by push_cast; linarith
    have he : (L : ℝ) * (2 * s) ≤ (bipGraph x).edgeFinset.card := by exact_mod_cast hedges
    rw [le_div_iff₀ hpos]
    push_cast
    have hh0 : (0 : ℝ) ≤ 2 * h - 1 := by linarith
    nlinarith
  have hL0 : (0 : ℝ) < 8 * h / ε := by positivity
  have hL16 : 16 * (h : ℝ) ^ 2 ≤ relDens (bipGraph x) (2 * h - 1) U := by linarith
  have hH := girthHyp_onFin (by omega) hD hL16 ⟨bipColoring x⟩
  have hU2 : 2 * h ≤ U.card := hD.card_le
  have : Nonempty (Fin U.card) := ⟨⟨0, by omega⟩⟩
  refine ⟨U.card, onFin (bipGraph x) U, inferInstance, h, hh2, hH,
    hgirth.trans (le_egirth_onFin U), connected_of_strictBal hH.strictBal,
    strictTwoBal_onFin hh2 hD hL16, ?_⟩
  -- The exponent: `γ ≥ (2h − 1)/(h + 1) − 4h/λ > 2 − ε`.
  refine lt_of_lt_of_le ?_ (girthExpo_onFin_ge (by omega) hD hL16)
  generalize relDens (bipGraph x) (2 * h - 1) U = lam at hlam
  have h16 : (0 : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by positivity
  have hlam0 : 0 < lam := by linarith
  have h1 : 2 - ε / 2 < (2 * (h : ℝ) - 1) / (h + 1) := by
    rw [lt_div_iff₀ (by linarith)]
    have : 6 < ε * h := by rwa [div_lt_iff₀ hε, mul_comm] at hhε
    nlinarith
  have h2 : 4 * (h : ℝ) / lam ≤ ε / 2 := by
    rw [div_le_iff₀ hlam0]
    have : 8 * (h : ℝ) ≤ ε * lam := by
      have := (div_le_iff₀' hε).1 (show 8 * (h : ℝ) / ε ≤ lam by linarith)
      linarith
    linarith
  linarith

/-- **`Ω_H(N^{2−ε})` for a fixed high-girth pattern, with a public bipartition**: for every `g`
and `ε > 0` there is a fixed bipartite, connected, strictly 2-balanced pattern `H` of girth at
least `g`, and there are `c > 0` and `N₀` such that for `N ≥ N₀` every XOR decider for the
promised bipartite instance of `H` on `N` vertices (at most one copy, error `1/3`) makes at
least `c N^{2 − ε}` queries (`BipLowerBound`). -/
theorem highGirth_bipLowerBound (g : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (_ : DecidableRel H.Adj),
      Nonempty (H.Coloring Bool) ∧ (g : ℕ∞) ≤ H.egirth ∧ H.Connected ∧ StrictTwoBal H ∧
      ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, BipLowerBound H N (c * (N : ℝ) ^ (2 - ε)) := by
  obtain ⟨v, H, inst, h, -, hH, hg, hconn, h2bal, hγ⟩ := exists_highGirth_pattern g hε
  obtain ⟨c, hc, N₀, hb⟩ :=
    girth_bipLowerBound hH (ξ := girthExpo H h v (2 * h - 1) - (2 - ε)) (by linarith)
  refine ⟨v, H, inst, hH.coloring, hg, hconn, h2bal, c, hc, N₀, fun N hN => ?_⟩
  have := hb N hN
  rwa [sub_sub_cancel] at this

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
