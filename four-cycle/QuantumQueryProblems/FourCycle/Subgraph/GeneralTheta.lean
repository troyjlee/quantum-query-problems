import QuantumQueryProblems.FourCycle.Subgraph.General
import QuantumQueryProblems.FourCycle.Subgraph.Transport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the general theorem for every planting exponent

The general interpolation theorem at every planting exponent `θ` (the exponent (7) of the working
notes `cyclic-patterns.tex`, page `powers`, `1 + (1 − θ)d/(2(d + 2))`), not only at
`θ = thetaS H = (v − 2)/(m − 1)` as in `Subgraph.General`.

**The hypotheses** (`InterpHypTheta H d θ`): `H` connected, of minimum degree at least two,
`0 < θ < 1`, the overlap condition at `θ` (`OverlapHyp H θ`: for every nonempty
proper edge set `J`, `v − v(J) ≤ θ(m − |J|)`, strictly when `|J| ≥ 2`), `1 ≤ d`, and every set of
at most `d + 1` edges acyclic (that is, `d ≤ g − 2`). `InterpHyp.toTheta` shows that `InterpHyp
H d` gives `InterpHypTheta H d (thetaS H)`.

**The exponent** `expoTheta θ d = 1 + (1 − θ) d/(2(d + 2))`; `expoTheta (thetaS H) d = expo H d`.

**The proof** is that of `Subgraph.ParametersD` and `Subgraph.General` with `θ` in place of
`thetaS H`: S8's closing step `queryBoundD_closing` already holds at every `θ` satisfying
`OverlapHyp H θ`; only the parameter choice (`DegParamsTheta`, `exists_degParamsTheta`) and the
exponent arithmetic were stated at `thetaS H`. The shape facts (`d + 2 ≤ v`, `v ≤ m`) use only
connectivity, minimum degree two and the acyclicity of small edge sets.

**The statements.**
* `interpolation_lower_theta`: on `Fin N`, every XOR decider with error at most `1/3` on the
  graphs with at most one copy of `H` makes `t ≥ c N^{r}` queries for `N ≥ N₀`,
  `r = expoTheta θ d`.
* `interpolation_detection_lower_theta`: the same on all graphs.
* `interpolation_bipartite_lower_theta`: for `H` with a proper 2-colouring, the promised
  public-bipartition form on parts `Fin (N / 2)` and `Fin (N − N / 2)` (`BipLowerBound`).
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Lower (adjRead)
open scoped Matrix

/-! ## The hypotheses and the exponent -/

section Hyp

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The hypotheses of the general interpolation theorem** at degree `d` and planting exponent
`θ`. -/
structure InterpHypTheta (d : ℕ) (θ : ℝ) : Prop where
  connected : H.Connected
  two_le_degree : ∀ u, 2 ≤ H.degree u
  overlap : OverlapHyp H θ
  pos : 0 < θ
  lt_one : θ < 1
  one_le : 1 ≤ d
  acyclic : ∀ J ⊆ H.edgeFinset, J.card ≤ d + 1 →
    (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic

/-- `r(θ, d) = 1 + (1 − θ) d/(2(d + 2))`. -/
noncomputable def expoTheta (θ : ℝ) (d : ℕ) : ℝ := 1 + (1 - θ) * d / (2 * (d + 2))

variable {H}

theorem expoTheta_thetaS (d : ℕ) : expoTheta (thetaS H) d = expo H d := rfl

/-- The strictly 2-balanced hypotheses give the general ones at `θ = thetaS H`. -/
theorem InterpHyp.toTheta {d : ℕ} (hH : InterpHyp H d) : InterpHypTheta H d (thetaS H) where
  connected := hH.connected
  two_le_degree := hH.two_le_degree
  overlap := hH.overlapHyp
  pos := by
    have hv := hH.add_two_le_card
    have hm := hH.card_le_card_edgeFinset
    have hd := hH.one_le
    have hv' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 3 ≤ Fintype.card V by omega)
    have hm' : (3 : ℝ) ≤ H.edgeFinset.card := by
      exact_mod_cast (show 3 ≤ H.edgeFinset.card by omega)
    unfold thetaS
    exact div_pos (by linarith) (by linarith)
  lt_one := hH.thetaS_lt_one
  one_le := hH.one_le
  acyclic := hH.acyclic

variable {d : ℕ} {θ : ℝ}

/-- **`H` is not a forest** (as `InterpHyp.not_isAcyclic`). -/
theorem InterpHypTheta.not_isAcyclic (hH : InterpHypTheta H d θ) : ¬ H.IsAcyclic := by
  intro hac
  obtain ⟨u⟩ := hH.connected.nonempty
  obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj u).1 (by have := hH.two_le_degree u; omega)
  have : Nontrivial V := ⟨⟨u, w, H.ne_of_adj hw⟩⟩
  obtain ⟨x, hx⟩ := (SimpleGraph.IsTree.mk hH.connected hac).exists_vert_degree_one_of_nontrivial
  have := hH.two_le_degree x
  omega

/-- **`d + 2 ≤ v`** (as `InterpHyp.add_two_le_card`). -/
theorem InterpHypTheta.add_two_le_card (hH : InterpHypTheta H d θ) :
    d + 2 ≤ Fintype.card V := by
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

/-- **`v ≤ m`**. -/
theorem InterpHypTheta.card_le_card_edgeFinset (hH : InterpHypTheta H d θ) :
    Fintype.card V ≤ H.edgeFinset.card := by
  have h := H.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _u : V, 2 ≤ ∑ u : V, H.degree u := Finset.sum_le_sum fun u _ => hH.two_le_degree u
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- `d < m`. -/
theorem InterpHypTheta.lt_card_edgeFinset (hH : InterpHypTheta H d θ) :
    d < H.edgeFinset.card := by
  have := hH.add_two_le_card
  have := hH.card_le_card_edgeFinset
  omega

/-- No isolated vertex. -/
theorem InterpHypTheta.noIsolated (hH : InterpHypTheta H d θ) : ∀ u, ∃ w, H.Adj u w := fun u => by
  have h := hH.two_le_degree u
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (H.neighborFinset u).card)
  exact ⟨w, (SimpleGraph.mem_neighborFinset H u w).1 hw⟩

/-- `r ≥ 1`, from `θ < 1`. -/
theorem InterpHypTheta.one_le_expo (hH : InterpHypTheta H d θ) : 1 ≤ expoTheta θ d := by
  unfold expoTheta
  have := hH.lt_one
  have h0 : 0 ≤ (1 - θ) * d / (2 * (d + 2)) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
  linarith

end Hyp

/-! ## The parameters -/

section Params

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The hypotheses on the parameters** at degree `d`, planting exponent `θ`, side length `n`,
constant `κ` (density `p = κ^{d+2} n^{−θ}`) and overlap gap `γ`: `DegParams` with `θ` in place of
`thetaS H`. -/
structure DegParamsTheta (d : ℕ) (θ κ γ : ℝ) (n : ℕ) : Prop where
  verts : d + 2 ≤ Fintype.card V
  edges : d < H.edgeFinset.card
  gap : OverlapGap H θ γ
  pos : 0 < κ
  plant : 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
    * κ ^ (d + 2) ≤ 1
  moment_const : momentConst H (κ ^ (d + 2)) ≤ 1 / 10
  size : 2 * Fintype.card V ≤ n
  moment : ((Fintype.card V * momentOrder (tailExp d) n : ℕ) : ℝ) ^ Fintype.card V
    ≤ (n : ℝ) ^ γ
  degree : (tailExp d + 1) * Real.log n + Real.log 4
    ≤ (κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2))) ^ (d + 2)
  scale : scaleMin d (Fintype.card V) ≤ κ * (n : ℝ) ^ ((1 - θ) / ((d : ℝ) + 2))
  tail : tailConstD H d (resPow d) (copyConst (Fintype.card V)) ≤ n

end Params

/-! ## The bounds at the parameters -/

section Bounds

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The closing step at the parameters** (`deg_contract` at any `θ`). -/
theorem deg_contract_theta {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) {κ γ : ℝ}
    (hP : DegParamsTheta H d θ κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    (hE : H.edgeFinset.Nonempty) (q : Density)
    (hq : q.p = κ ^ (d + 2) * (n : ℝ) ^ (-θ)) :
    upsilonD T hE q (radiusD n q d) d (resPow d) *ᵥ (negDist T H hE q).ket
        = (posMix T H hE q).ket
      ∧ 0 ≤ alphaPar T H q d (resPow d)
      ∧ 0 ≤ betaPar T H q (κ ^ (d + 2)) d (resPow d)
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (negDist T H hE q) (fun cy : (posMix T H hE q).Supp => cy.1.2) (fun x => x)
            (upsilonD T hE q (radiusD n q d) d (resPow d))
            (fun _ => alphaPar T H q d (resPow d))
            (fun _ => betaPar T H q (κ ^ (d + 2)) d (resPow d)) Y)
      ∧ Real.sqrt ((⨆ _e : ι, alphaPar T H q d (resPow d))
          + ∑ _e : ι, betaPar T H q (κ ^ (d + 2)) d (resPow d))
        ≤ Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta θ d) := by
  have hv := hP.verts
  have hm := hP.edges
  have hn := hP.size
  have hd1 := hH.one_le
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hκ := hP.pos
  have hθ0 := hH.pos.le
  obtain ⟨hκ2, hmκ⟩ := plant_consequences (H := H) (d := d) hκ (by omega) (by omega) hP.plant
  have hrp : (n : ℝ) ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hmp : (H.edgeFinset.card : ℝ) * q.p ≤ 1 / 2 := by
    rw [hq]
    calc (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * (n : ℝ) ^ (-θ))
        ≤ (H.edgeFinset.card : ℝ) * (κ ^ (d + 2) * 1) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one]; exact hmκ
  have hD : (tailExp d + 1) * Real.log n + Real.log 4 ≤ n * q.p := by
    rw [n_mul_p_eq_d hn1 hq]
    exact hP.degree
  have hu : scaleMin d (Fintype.card V) ≤ scaleD n q d := by
    rw [scaleD_eq_d hκ.le hn1 hq]
    exact hP.scale
  have aux := queryBoundD_closing hE q hH.overlap hP.gap hH.acyclic hd1 hm hv
    (le_two_mul_resPow d) hn2 (pow_nonneg hκ.le _) (by linarith) hP.plant hq.le hmp
    hP.moment_const hP.moment hD hu (copyConst_pos _) hM hP.tail
  have hD0 : 0 < (n : ℝ) * q.p := mul_pos (by linarith) q.pos
  have hR0 : 0 < radiusD n q d := Real.rpow_pos_of_pos hD0 _
  have ha0 : 0 ≤ aD (Fintype.card V) n q := by unfold aD; have := q.pos; positivity
  have hν0 : 0 ≤ nuD (Fintype.card V) n q d := by unfold nuD; positivity
  have hK0 : 0 ≤ momentConst H (κ ^ (d + 2)) := by unfold momentConst; positivity
  have hp0 := q.pos
  refine ⟨upsilonD_mulVec_ket hm hR0 _, alphaD_nonneg q hR0 d _ ha0,
    betaD_nonneg q hR0.le d _ (by positivity) (by positivity) (by positivity)
      (le_min (by positivity) (by positivity)) (by positivity) hν0,
    fun Y _ _ => (aux Y).1, ?_⟩
  calc _ ≤ Real.sqrt (degConst H d
        * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(d : ℝ) / ((d : ℝ) + 2)))) :=
        Real.sqrt_le_sqrt (aux Unit).2
    _ = _ := sqrt_closing_eq_d (degConst_nonneg H d) hκ hn1 hq

/-- **The promised decision bound at the parameters** (`promised_bound_deg` at any `θ`). -/
theorem promised_bound_theta {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) {κ γ : ℝ}
    (hP : DegParamsTheta H d θ κ γ n)
    (T : Host ι W n) [Nonempty (T.Copy H)]
    (hM : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V ≤ Fintype.card (T.Copy H))
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta θ d)) := by
  have hm := hP.edges
  have hd1 := hH.one_le
  have hE : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hκ := hP.pos
  obtain ⟨hκ2, -⟩ := plant_consequences (H := H) (d := d) hκ (by have := hP.verts; omega)
    (by omega) hP.plant
  obtain ⟨q, hq⟩ := exists_density_d (n := n) hκ hκ2 hH.pos.le
    (by have := hP.size; have := hP.verts; omega)
  obtain ⟨hU, hα, hβ, h41, hS⟩ := deg_contract_theta hH hP T hM hE q hq
  exact (promised_finding_bound_of_forall T H hE q _ hU (fun _ => hα) (fun _ => hβ)
    h41 A t hA).trans (mul_le_mul_of_nonneg_left hS (by positivity))

/-- **The promised square bound** (`promised_square_bound_deg` at any `θ`). -/
theorem promised_square_bound_theta {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ)
    (col : H.Coloring Bool) {κ γ : ℝ} (hP : DegParamsTheta H d θ κ γ n)
    {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies H n n => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (degConst H d) / (Real.sqrt (κ ^ d) * (n : ℝ) ^ expoTheta θ d)) := by
  have hn := hP.size
  have : Nonempty ((Host.square n).Copy H) := Host.nonempty_copy_square col hH.noIsolated hn
  have hcount : copyConst (Fintype.card V) * (n : ℝ) ^ Fintype.card V
      ≤ Fintype.card ((Host.square n).Copy H) := by
    unfold copyConst
    rw [inv_mul_le_iff₀ (by positivity)]
    unfold Host.Copy
    rw [Fintype.card_coe]
    exact_mod_cast (Host.card_slotCopies_square_bounds col hH.noIsolated hn).1
  exact promised_bound_theta hH hP (Host.square n) hcount A t (Host.xorComputes_square hA)

end Bounds

/-! ## The parameters for large `n` -/

section Exists

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ} {θ : ℝ}

/-- **The parameters exist for large `n`** (`InterpHyp.exists_degParams` at any `θ`). -/
theorem InterpHypTheta.exists_degParams (hH : InterpHypTheta H d θ) :
    ∃ κ γ : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → DegParamsTheta H d θ κ γ n := by
  obtain ⟨γ, hγ, hgap⟩ := hH.overlap.exists_overlapGap
  have hv := hH.add_two_le_card
  have hmv := hH.card_le_card_edgeFinset
  have hdm := hH.lt_card_edgeFinset
  have hθ1 := hH.lt_one
  set v := Fintype.card V with hvdef
  set m := H.edgeFinset.card with hmdef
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
  set ρ : ℝ := (1 - θ) / ((d : ℝ) + 2) with hρdef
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

/-! ## The final arithmetic -/

/-- **From the promised bound to `c n^r ≤ t`**: if `a ≤ (b t + c) S/(κ' n^r)` with
`a, b, S, κ' > 0`,
`c ≥ 0`, `r ≥ 1` and `c S < a κ' n`, then `a κ'/((b + c) S) · n^r ≤ t`. -/
theorem lower_of_promised {a b c S κ' r : ℝ} {n t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hS : 0 < S) (hκ : 0 < κ') (hr : 1 ≤ r) (hn : c * S < a * κ' * n)
    (key : a ≤ (b * t + c) * (S / (κ' * (n : ℝ) ^ r))) :
    a * κ' / ((b + c) * S) * (n : ℝ) ^ r ≤ t := by
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hn
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    exact_mod_cast this
  have hnr : (n : ℝ) ≤ (n : ℝ) ^ r := Real.self_le_rpow_of_one_le hn1 hr
  have hE : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn0 _
  have hκE : 0 < κ' * (n : ℝ) ^ r := mul_pos hκ hE
  have h1 : a * (κ' * (n : ℝ) ^ r) ≤ (b * t + c) * S := by
    rw [mul_div_assoc', le_div_iff₀ hκE] at key
    linarith
  have ht : (1 : ℝ) ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have : a * κ' * n ≤ a * (κ' * (n : ℝ) ^ r) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnr hκ.le) ha.le
      push_cast at h1
      nlinarith
    · exact_mod_cast h0
  have hbt : b * t + c ≤ (b + c) * t := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The general theorems -/

section General

/-- **The general interpolation theorem at planting exponent `θ`** (the exponent (7) of the
working notes at `θ`, with the promise): under `InterpHypTheta H d θ` there are `c > 0` and `N₀`
such that for `N ≥ N₀`,
every XOR decider on `Fin N` with error at most `1/3` on the graphs with at most one copy of `H`
makes `t ≥ c N^{r}` queries, `r = expoTheta θ d = 1 + (1 − θ) d/(2(d + 2))`. -/
theorem interpolation_lower_theta {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t
        (fun G : {G : SimpleGraph (Fin N) // (copies H G).card ≤ 1} => adjRead G.1)
        (fun G => answer H G.1) (1 / 3) →
      c * (N : ℝ) ^ expoTheta θ d ≤ t := by
  obtain ⟨κ, γ, n₀, hP⟩ := hH.exists_degParams
  have hκ := (hP n₀ le_rfl).pos
  set v := Fintype.card V with hvdef
  set a : ℝ := 3 / 2 * (1 / 2) ^ v with hadef
  set S : ℝ := Real.sqrt (degConst H d) with hSdef
  set κ' : ℝ := Real.sqrt (κ ^ d) with hκ'def
  set b : ℝ := 192 * ((v : ℝ) + 2) with hbdef
  set c : ℝ := (v : ℝ) ^ 2 with hcdef
  have hK : 0 < degConst H d := by
    unfold degConst
    have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos v).le
    linarith
  have hS : 0 < S := Real.sqrt_pos.2 hK
  have hκ' : 0 < κ' := Real.sqrt_pos.2 (pow_pos hκ d)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 ≤ c := by positivity
  refine ⟨a * κ' / ((b + c) * S), by positivity, max n₀ (⌈c * S / (a * κ')⌉₊ + 1), ?_⟩
  intro N hN W _ _ A t hA
  have hPN := hP N (le_trans (le_max_left _ _) hN)
  have hNc : ⌈c * S / (a * κ')⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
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
  have key := promised_bound_theta hH hPN (Host.complete N) hM (A.restrictIdx Plain.offIdx) t hA'
  have hbig : c * S < a * κ' * N := by
    have h1 := Nat.le_ceil (c * S / (a * κ'))
    have h' : ((⌈c * S / (a * κ')⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNc
    push_cast at h'
    have haκ : 0 < a * κ' := by positivity
    rw [div_le_iff₀ haκ] at h1
    have := mul_le_mul_of_nonneg_left h' haκ.le
    nlinarith
  exact lower_of_promised ha hb hc hS hκ' hH.one_le_expo hbig key

/-- **The unrestricted corollary at planting exponent `θ`**: the same bound on all graphs. -/
theorem interpolation_detection_lower_theta {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} {θ : ℝ} (hH : InterpHypTheta H d θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
      XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G) (1 / 3) →
      c * (N : ℝ) ^ expoTheta θ d ≤ t := by
  obtain ⟨c, hc, N₀, h⟩ := interpolation_lower_theta H hH
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN W _ _ A t hA
  exact h hN A t fun G => hA G.1

/-- **The bipartite form at planting exponent `θ`** (the exponent (7) of the working notes at
`θ`, known bipartition):
for `H` with a proper 2-colouring and `InterpHypTheta H d θ` there are `c > 0` and `N₀` such
that for `N ≥ N₀`, every XOR decider for the graphs on the public parts `Fin (N / 2)` and
`Fin (N − N / 2)` with at most one copy of `H` makes at least `c N^{r}` queries
(`BipLowerBound H N (c N^r)`). -/
theorem interpolation_bipartite_lower_theta {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (col : H.Coloring Bool) {d : ℕ} {θ : ℝ}
    (hH : InterpHypTheta H d θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      BipLowerBound H N (c * (N : ℝ) ^ expoTheta θ d) := by
  obtain ⟨κ, γ, n₀, hP⟩ := hH.exists_degParams
  have hκ := (hP n₀ le_rfl).pos
  set v := Fintype.card V with hvdef
  set a : ℝ := 3 / 2 * (1 / 2) ^ v with hadef
  set S : ℝ := Real.sqrt (degConst H d) with hSdef
  set κ' : ℝ := Real.sqrt (κ ^ d) with hκ'def
  set b : ℝ := 192 * ((v : ℝ) + 2) with hbdef
  set c : ℝ := (v : ℝ) ^ 2 with hcdef
  have hK : 0 < degConst H d := by
    unfold degConst
    have := closingConstD_nonneg (H := H) d (resPow d) (copyConst_pos v).le
    linarith
  have hS : 0 < S := Real.sqrt_pos.2 hK
  have hκ' : 0 < κ' := Real.sqrt_pos.2 (pow_pos hκ d)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 ≤ c := by positivity
  have hr1 := hH.one_le_expo
  have hr2 : expoTheta θ d ≤ 2 := by
    unfold expoTheta
    have := hH.pos
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    nlinarith
  -- the constant for `n = N / 2`, and the loss `(N/2)^r ≥ N^r/3^2` for `N ≥ 2`
  set c₀ : ℝ := a * κ' / ((b + c) * S) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀ / 9, by positivity, max (2 * n₀ + 2) (2 * ⌈c * S / (a * κ')⌉₊ + 4), ?_⟩
  intro N hN
  have hN1 : 2 * n₀ + 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * ⌈c * S / (a * κ')⌉₊ + 4 ≤ N := le_trans (le_max_right _ _) hN
  have hn₀ : n₀ ≤ N / 2 := by omega
  have hPN := hP (N / 2) hn₀
  refine BipLowerBound.of_square hH.noIsolated fun A t hA => ?_
  have key := promised_square_bound_theta hH col hPN A t hA
  have hbig : c * S < a * κ' * ((N / 2 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (c * S / (a * κ'))
    have h' : ((⌈c * S / (a * κ')⌉₊ + 1 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈c * S / (a * κ')⌉₊ + 1 ≤ N / 2 by omega)
    push_cast at h'
    have haκ : 0 < a * κ' := by positivity
    rw [div_le_iff₀ haκ] at h1
    have := mul_le_mul_of_nonneg_left h' haκ.le
    nlinarith
  have hlow := lower_of_promised (t := t) ha hb hc hS hκ' hr1 hbig key
  -- `N ≤ 3 (N / 2)`, so `N^r ≤ 3^r (N/2)^r ≤ 9 (N/2)^r`
  have h3 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 3 * (N / 2) by omega)
  have hr0 : 0 ≤ expoTheta θ d := by linarith
  have hpow : (N : ℝ) ^ expoTheta θ d ≤ 9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d := by
    calc (N : ℝ) ^ expoTheta θ d ≤ (3 * ((N / 2 : ℕ) : ℝ)) ^ expoTheta θ d :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hr0
      _ = (3 : ℝ) ^ expoTheta θ d * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ (3 : ℝ) ^ (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d := by
          gcongr
          · norm_num
      _ = 9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d := by norm_num
  calc c₀ / 9 * (N : ℝ) ^ expoTheta θ d ≤ c₀ / 9 * (9 * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = c₀ * ((N / 2 : ℕ) : ℝ) ^ expoTheta θ d := by ring
    _ ≤ t := hlow

end General

end QuantumQueryProblems.FourCycle.Subgraph
