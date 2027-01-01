import QuantumQueryProblems.FourCycle.Quadratic.Resolvents
import QuantumQueryProblems.FourCycle.Subgraph.Hypotheses
import QuantumQueryProblems.FourCycle.Subgraph.Local

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the two-slot facts

Milestone S3 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S3. Two-slot facts"):
the estimates of the notes (`subgraph-interpolation.tex`, pp. 4–8) that involve one or two slots
at a time, for an arbitrary conditioned Bernoulli law `μ : CondBern ι` and with explicit
constants, and their instances for the law of copies `subCB T H hE q` of `Subgraph.Laws` with
the star weights `vertWeight U` of `Subgraph.Hypotheses`.

**Notation** (as in `Quadratic.SecondOrder`). `Dᵢ = μ.dist.condDiff i`; `Xᵢ = xOp` (multiplication
by the bit `xᵢ`) and `Zᵢ = zOp = Dᵢ − Xᵢ`; `H = varOp w = ∑ᵢ wᵢ Dᵢ` (the notes' `B`, with
weights `a = w`); `Aᵢ = [H, Dᵢ] = H Dᵢ − Dᵢ H`; `E_H(h) = energy μ.dist w h = ∑ᵢ wᵢ ‖Dᵢ h‖²`;
`F = resolvent R H = (I + H/R)⁻¹`; `Kₑ = μ.dist.recordComm e = [Dₑ, Qₑ]`; `‖h‖² = jNormSq h`,
`‖h‖∞² = μ.dist.infNormSq h`; `p = μ.p`. Every estimate holds for joint vectors on every finite
workspace `A`. The squared estimates are homogeneous of degree two, `≤ a ‖h‖² + c ‖h‖∞²`, with
the bad-event terms in the `‖h‖∞²` column (gap b of the plan); the ordered-product expansions,
their comparability and the second bound of (13) are unsquared, homogeneous of degree one
(`‖D_L g‖ ≤ W^X_L(g)`, `‖D_L Kₑ h‖ ≤ 2√p W^X_L(h)`), with no `‖h‖∞` term. The notes'
normalization `‖f‖² + n^{−10} ‖f‖∞² ≤ 1` is not used.

## Main results

* **(6), the effective size of the generator.** `DegreeBound μ w wmax G b Λ` is the degree event:
  weights `w ≥ 0` of total at most `wmax`, an event `G` failing with probability at most `b`, and
  on `G` the occupancy `∑ⱼ wⱼ xⱼ ≤ Λ` (`Λ ≥ 0`). Then (`energy_le_of_degreeBound`)
  `E_H(h) ≤ 2 ∑ⱼ wⱼ ‖Xⱼ h‖² + 2p ∑ⱼ wⱼ ‖h‖² ≤ (2Λ + 2p wmax) ‖h‖² + 2 wmax b ‖h‖∞²`, from
  `Dⱼ = Xⱼ + Zⱼ` and `‖Zⱼ‖ ≤ √p` (`Quadratic.zOp_sq_le`); and
  (`jNormSq_varOp_mul_le_of_degreeBound`),
  with `a = 2Λ + 2p wmax` and `c = 2 wmax b`,
  `‖H h‖² ≤ (a + 1)² ‖h‖² + ((a + 1) c + 2 wmax² c) ‖h‖∞²`, the notes' `‖Bh‖ ≲ D ‖h‖`. On the
  law of copies, for `|U| ≤ v` and `D = dThr n q = ⌈4np⌉`, the degree event holds with
  `wmax = v n`, `Λ = |U| D` and `b = 2n e^{−c₀ np}` (`degreeBound_vertWeight`), or on the good event
  of S2 with its failure bound (`degreeBound_vertWeight_good`); `energy_vertWeight_le` and
  `jNormSq_varOp_vertWeight_mul_le` are (6) there. `Quadratic.energy_zOp_mul_le` ([Ta, (18)])
  bounds a different quantity, `E_H(Zⱼ g)`.
* **(7)** is taken in the form of CGZ (4.29) (Decision S-D6, gap g of the plan):
  `jNormSq_varOp_comm_condDiff_le_of_degreeBound` is `Quadratic.jNormSq_varOp_comm_condDiff_le`
  with the energy bounded by (6),
  `‖Aᵢ g‖² ≤ (1+p)(pd)² ‖Dᵢ g‖² + (1+p)p²d (2Λ + 2p wmax) ‖g‖² + tail`. The bound
  `‖[Xⱼ, Aᵢ]‖ ≤ 4p` of (13) is already in Q1 (`Quadratic.xOp_comm_varOp_comm`,
  `Quadratic.jNormSq_xOp_comm_varOp_comm_le`).
* **Ordered products and `W_A`.** `ordProd O L = O_{L₁} ⋯ O_{L_k}` (`O_{L_k}` acts first, as
  `Subgraph.condDiffs`, `condDiffs_eq_ordProd`) and `sublistNorm r O L h =
  ∑_{J ⊑ L} r^{|L| − |J|} ‖O_J h‖` over the ordered sublists of `L` (`List.sublists`, which keep
  the order of `L`). `wA μ L h` (at `O = D`, `r = √p`) is `W_A(h)` of the notes (p. 6) and
  `wAX μ L h` (at `O = X`) its `X` form. The notes list `A = (i₁, …, i_s)` with the earliest
  difference on the right; that is the list `[i_s, …, i₁]` here, and since the sublists of a
  reversed list are the reversed sublists, `W_A` is the same.
* **The `X/Z` expansion and its reverse** ([notes, p. 6]), for a list `L` of distinct slots:
  `‖D_L g‖ ≤ W^X_L(g)` (`sqrt_jNormSq_ordProd_condDiff_le`: expand `Dᵢ = Xᵢ + Zᵢ` and move the
  `X`'s to the right of the `Z`'s) and `‖X_L g‖ ≤ W_L(g)` (`sqrt_jNormSq_ordProd_xOp_le`: replace
  the earliest `Xₐ` by `Dₐ − Zₐ` and move `Zₐ` to the left, earliest to latest); no two distinct
  differences are commuted. Hence the comparability `W_L ≤ 2^{|L|} W^X_L` and
  `W^X_L ≤ 2^{|L|} W_L` (`wA_le_wAX`, `wAX_le_wA`, through `sum_sublists_sublists_le`).
* **The second bound of (13)** ([notes, p. 7]), with no event: for a list `L` of distinct slots
  avoiding `e`, `‖D_L Kₑ h‖ ≤ 2√p W^X_L(h) ≤ 2^{|L|+1} √p W_L(h)`
  (`sqrt_jNormSq_ordProd_recordComm_le_wAX`, `sqrt_jNormSq_ordProd_recordComm_le`), since `Kₑ`
  commutes with every `Xⱼ`, `j ≠ e` (`commute_xOp_recordComm`), and `‖Kₑ‖ ≤ 2√p`
  (`CondBern.recordComm_sq_le`).
* **(11) at `k = 1`** in the generic form of the plan (section 3), from `InteractionBound` alone
  (`sum_re_jInner_condDiff_resolvent_le`): for `R ≥ 1`,
  `∑ᵢ wᵢ Re⟨Dᵢ f, F Dᵢ f⟩ ≤ 3R ‖f‖² + (16 p² wmax³ b / R²) ‖f‖∞²`. On the law of copies it holds
  for the stars of every `U` with `|U| ≤ v` under the hypotheses of S2
  (`sum_re_jInner_condDiff_resolvent_vertWeight_le`); for `U = {w}` (`vertWeight_singleton`) this
  is the case of Q5's `starAvg_block`, in whose place S4 is to use it.

## Proofs

(6): `‖Dⱼ h‖² ≤ 2‖Xⱼ h‖² + 2‖Zⱼ h‖²`, and `∑ⱼ wⱼ ‖Xⱼ h‖² = ∑ₓ (∑ⱼ wⱼ xⱼ) ‖h(x)‖²` is at most
`Λ ‖h‖²` on `G` and `wmax ‖h‖∞²` times the probability of `¬G` off it. For the second part,
`‖H h‖² = ∑ⱼ wⱼ Re⟨Dⱼ H h, Dⱼ h⟩` (as `Dⱼ` is a Hermitian projection), so Young's inequality at
`ε = 1/(a + 1)` gives `2‖H h‖² ≤ ε E_H(H h) + ε⁻¹ E_H(h)`; both energies are bounded by the first
part, with `‖H h‖∞ ≤ 2 wmax ‖h‖∞` (`infNormSq_varOp_mul_le`), and `‖H h‖²` is absorbed. The
expansions are inductions on the list (`List.reverseRecOn` for the reverse one), with
`sublistNorm_cons` and `sublistNorm_concat` splitting the sublists of `a :: L` and of `L ++ [a]`.
(11) at `k = 1`: `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F` (`commutator_resolvent`), so
`∑ᵢ wᵢ ⟨Dᵢ f, F Dᵢ f⟩ = ⟨f, H F f⟩ − R⁻¹ ∑ᵢ wᵢ ⟨F Dᵢ f, Aᵢ F f⟩` and `H F = R (I − F)`
(`mul_resolvent`) bounds the first term by `R ‖f‖²`; Young's inequality at `ε = R`,
`‖F Dᵢ f‖² ≤ ⟨Dᵢ f, F Dᵢ f⟩`, [Ta, (15)] (`Quadratic.sum_jNormSq_varOp_comm_condDiff_le`) and
(4.10) (`Quadratic.energy_resolvent_le`) bound the second by half the left side plus
`(3R/25 ‖f‖² + 16 p² wmax³ b ‖f‖∞²)/(2R²)`, and the half is absorbed.

**Provenance.** `two_mul_re_jInner_le` and `re_jInner_ofReal_smul_neg` copy private helpers of
`Quadratic.Resolvents`; `sqrt_qNormSq_sum_le` repeats a private helper of `Quadratic.SecondOrder`.
No existing statement changes.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The ordered
products of the differences, the degree events and the energy bounds hold for the law with an extra
forbidden family `Fc` (`Extra.condDiffs_eq_ordProd`, `Extra.degreeBound_vertWeight`,
`Extra.energy_vertWeight_le`, `Extra.jNormSq_varOp_vertWeight_mul_le`). The names above are the case
`Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`), with the statements they had before. The
forms on the good event (`degreeBound_vertWeight_good`,
`sum_re_jInner_condDiff_resolvent_vertWeight_le`) stay with the law of copies.
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Quadratic (energy energy_eq energy_nonneg InteractionBound
  xOp zOp jNormSq_neg jNormSq_add_le_two jNormSq_add_eq jNormSq_zOp_mul_le commute_xOp_condDiff
  commute_xOp_phaseOp)
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Norm helpers -/

section Helpers

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The triangle inequality** for joint vectors: `‖f + g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem sqrt_jNormSq_add_le (f g : JVec X A) :
    √(jNormSq (f + g)) ≤ √(jNormSq f) + √(jNormSq g) := by
  classical
  exact jNorm_add_le f g

/-- `‖f − g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem sqrt_jNormSq_sub_le (f g : JVec X A) :
    √(jNormSq (f - g)) ≤ √(jNormSq f) + √(jNormSq g) := by
  rw [sub_eq_add_neg, ← jNormSq_neg g]
  exact sqrt_jNormSq_add_le f (-g)

/-- An operator bound `M†M ⪯ c` gives `‖M g‖ ≤ √c ‖g‖`. -/
theorem sqrt_jNormSq_mul_le {M : Matrix X X ℂ} {c : ℝ}
    (h : Mᴴ * M ≤ ((c : ℝ) : ℂ) • (1 : Matrix X X ℂ)) (g : JVec X A) :
    √(jNormSq (M * g)) ≤ √c * √(jNormSq g) := by
  rw [← Real.sqrt_mul' c (jNormSq_nonneg g)]
  exact Real.sqrt_le_sqrt (jNormSq_mul_le_smul h g)

/-- `Re⟨c f, −g⟩ = −c Re⟨f, g⟩` for real `c` (as in `Quadratic.Resolvents`). -/
private lemma re_jInner_ofReal_smul_neg (c : ℝ) (f g : JVec X A) :
    (jInner ((c : ℂ) • f) (-g)).re = -(c * (jInner f g).re) := by
  rw [jInner_eq_trace, jInner_eq_trace, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_neg, smul_neg, Matrix.trace_neg, Matrix.trace_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul]

/-- **Young's inequality for joint vectors**: `2 Re⟨f, g⟩ ≤ ε ‖f‖² + ε⁻¹ ‖g‖²` for `ε > 0` (a
copy of the private helper of `Quadratic.Resolvents`). -/
theorem two_mul_re_jInner_le (f g : JVec X A) {ε : ℝ} (hε : 0 < ε) :
    2 * (jInner f g).re ≤ ε * jNormSq f + ε⁻¹ * jNormSq g := by
  have h := jNormSq_nonneg ((ε : ℂ) • f - g)
  rw [sub_eq_add_neg, jNormSq_add_eq, jNormSq_smul, jNormSq_neg, Complex.normSq_ofReal,
    re_jInner_ofReal_smul_neg] at h
  have hε' : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have h2 : 0 ≤ ε⁻¹ * (ε * ε * jNormSq f + jNormSq g + 2 * -(ε * (jInner f g).re)) :=
    mul_nonneg (inv_nonneg.mpr hε.le) h
  have e : ε⁻¹ * (ε * ε * jNormSq f + jNormSq g + 2 * -(ε * (jInner f g).re))
      = (ε⁻¹ * ε) * (ε * jNormSq f) + ε⁻¹ * jNormSq g - (ε⁻¹ * ε) * (2 * (jInner f g).re) := by
    ring
  rw [e, hε', one_mul, one_mul] at h2
  linarith

/-- The real part of `⟨f, M g⟩` for `M = ∑ⱼ wⱼ Mⱼ`. -/
private lemma re_jInner_sum_smul_mul (w : ι → ℝ) (M : ι → Matrix X X ℂ) (f g : JVec X A) :
    (jInner f ((∑ j, ((w j : ℝ) : ℂ) • M j) * g)).re = ∑ j, w j * (jInner f (M j * g)).re := by
  rw [jInner_eq_trace, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, ← jInner_eq_trace, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- The finite triangle inequality for workspace vectors. -/
private lemma sqrt_qNormSq_sum_le {β : Type*} (s : Finset β) (v : β → A → ℂ) :
    √(qNormSq (∑ k ∈ s, v k)) ≤ ∑ k ∈ s, √(qNormSq (v k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_qNormSq_add_le _ _).trans (by linarith)

end Helpers

/-! ## (6): the energy on the degree event -/

section Degree

/-- **The degree event behind (6)** of the notes: nonnegative weights `w` of total at most
`wmax`, an event `G` failing with `μ`-probability at most `b`, and on `G` the weighted occupancy
`∑ⱼ wⱼ xⱼ` at most `Λ ≥ 0`. For the star weights of a set `U` of host vertices the occupancy is
`∑_{w ∈ U} deg_x(w)` (`Host.sum_vertWeight_mul_eq`), so the degree event gives `Λ = |U| D`
(`degreeBound_vertWeight`). -/
structure DegreeBound (μ : CondBern ι) (w : ι → ℝ) (wmax : ℝ) (G : (ι → Bool) → Prop)
    [DecidablePred G] (b Λ : ℝ) : Prop where
  weight_nonneg : ∀ j, 0 ≤ w j
  sum_weight_le : ∑ j, w j ≤ wmax
  prob_le : μ.dist.prob (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) ≤ b
  occ_nonneg : 0 ≤ Λ
  occ_le : ∀ x : μ.dist.Supp, G x.1 → ∑ j, w j * (if x.1 j then 1 else 0) ≤ Λ

namespace DegreeBound

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b Λ : ℝ}

theorem b_nonneg (h : DegreeBound μ w wmax G b Λ) : 0 ≤ b :=
  (Finset.sum_nonneg fun x _ => μ.dist.mass_nonneg x : 0 ≤ μ.dist.prob _).trans h.prob_le

theorem wmax_nonneg (h : DegreeBound μ w wmax G b Λ) : 0 ≤ wmax :=
  (Finset.sum_nonneg fun j _ => h.weight_nonneg j).trans h.sum_weight_le

/-- **The degree event of an interaction bound**: the weights, total and failure bound of
`InteractionBound`, with an occupancy bound on its event. -/
theorem of_interactionBound {d : ℝ} (hI : InteractionBound μ w wmax G b d) (hΛ : 0 ≤ Λ)
    (hocc : ∀ x : μ.dist.Supp, G x.1 → ∑ j, w j * (if x.1 j then 1 else 0) ≤ Λ) :
    DegreeBound μ w wmax G b Λ where
  weight_nonneg := hI.weight_nonneg
  sum_weight_le := hI.sum_weight_le
  prob_le := hI.prob_le
  occ_nonneg := hΛ
  occ_le := hocc

end DegreeBound

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b Λ : ℝ}

/-- `‖Xⱼ h‖² = ∑ₓ xⱼ ‖h(x)‖²`. -/
theorem jNormSq_xOp_mul_eq (ρ : FinDist (ι → Bool)) (j : ι) (h : JVec ρ.Supp A) :
    jNormSq (xOp ρ j * h) = ∑ x : ρ.Supp, (if x.1 j then 1 else 0) * qNormSq (h x) := by
  classical
  unfold jNormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (xOp ρ j * h) x = (if x.1 j then (1 : ℂ) else 0) • h x := by
    funext a
    simp [xOp, FinDist.coordDiag, Matrix.diagonal_mul]
  rw [e, qNormSq_smul]
  split_ifs <;> simp

/-- **The occupancy on the degree event**:
`∑ⱼ wⱼ ‖Xⱼ h‖² ≤ Λ ‖h‖² + wmax b ‖h‖∞²`. -/
theorem sum_jNormSq_xOp_mul_le (hD : DegreeBound μ w wmax G b Λ) (h : JVec μ.dist.Supp A) :
    ∑ j, w j * jNormSq (xOp μ.dist j * h)
      ≤ Λ * jNormSq h + wmax * b * μ.dist.infNormSq h := by
  classical
  have hW0 := hD.wmax_nonneg
  have e1 : ∑ j, w j * jNormSq (xOp μ.dist j * h)
      = ∑ x : μ.dist.Supp, (∑ j, w j * (if x.1 j then 1 else 0)) * qNormSq (h x) := by
    simp only [jNormSq_xOp_mul_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ x : μ.dist.Supp,
      (∑ j, w j * (if x.1 j then 1 else 0)) * qNormSq (h x)
        ≤ Λ * qNormSq (h x) + (if G x.1 then 0 else wmax * qNormSq (h x)) := by
    intro x
    have hq0 := qNormSq_nonneg (h x)
    by_cases hG : G x.1
    · simp only [hG, ite_true, add_zero]
      exact mul_le_mul_of_nonneg_right (hD.occ_le x hG) hq0
    · simp only [hG, ite_false]
      have h1 : ∑ j, w j * (if x.1 j then 1 else 0) ≤ wmax :=
        (Finset.sum_le_sum fun j _ => by
          have := hD.weight_nonneg j
          split_ifs <;> simp [this]).trans hD.sum_weight_le
      nlinarith [mul_nonneg hD.occ_nonneg hq0]
  have e2 : ∑ x : μ.dist.Supp, (if G x.1 then 0 else wmax * qNormSq (h x))
      = wmax * ∑ x ∈ Finset.univ.filter (fun x : μ.dist.Supp => ¬ G x.1), qNormSq (h x) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hrare := μ.dist.sum_qNormSq_le_prob_mul_infNormSq
    (Finset.univ.filter fun x : μ.dist.Supp => ¬ G x.1) h
  have hb := mul_le_mul_of_nonneg_right hD.prob_le (μ.dist.infNormSq_nonneg h)
  rw [e1]
  calc _ ≤ ∑ x : μ.dist.Supp,
        (Λ * qNormSq (h x) + (if G x.1 then 0 else wmax * qNormSq (h x))) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = Λ * jNormSq h
          + wmax * ∑ x ∈ Finset.univ.filter (fun x : μ.dist.Supp => ¬ G x.1), qNormSq (h x) := by
        rw [Finset.sum_add_distrib, e2, ← Finset.mul_sum]
        rfl
    _ ≤ Λ * jNormSq h + wmax * (b * μ.dist.infNormSq h) := by
        have := mul_le_mul_of_nonneg_left (hrare.trans hb) hW0
        linarith
    _ = _ := by ring

/-- `Dⱼ = Xⱼ + Zⱼ`. -/
theorem condDiff_mul_eq_xOp_add_zOp (ρ : FinDist (ι → Bool)) (j : ι) (h : JVec ρ.Supp A) :
    ρ.condDiff j * h = xOp ρ j * h + zOp ρ j * h := by
  rw [zOp, Matrix.sub_mul]
  abel

/-- **(6) of the notes, first part**, on the degree event and with its tail term:
`E_H(h) ≤ 2 ∑ⱼ wⱼ ‖Xⱼ h‖² + 2p ∑ⱼ wⱼ ‖h‖² ≤ (2Λ + 2p wmax) ‖h‖² + 2 wmax b ‖h‖∞²`, from
`Dⱼ = Xⱼ + Zⱼ` and `‖Zⱼ‖ ≤ √p` (`Quadratic.zOp_sq_le`). -/
theorem energy_le_of_degreeBound (hD : DegreeBound μ w wmax G b Λ) (h : JVec μ.dist.Supp A) :
    energy μ.dist w h
      ≤ (2 * Λ + 2 * μ.p * wmax) * jNormSq h + 2 * wmax * b * μ.dist.infNormSq h := by
  have hp := μ.p_pos.le
  have hN := jNormSq_nonneg h
  have hX := sum_jNormSq_xOp_mul_le hD h
  have hterm : ∀ j, w j * jNormSq (μ.dist.condDiff j * h)
      ≤ 2 * (w j * jNormSq (xOp μ.dist j * h)) + 2 * μ.p * jNormSq h * w j := by
    intro j
    rw [condDiff_mul_eq_xOp_add_zOp]
    have h1 := jNormSq_add_le_two (xOp μ.dist j * h) (zOp μ.dist j * h)
    have h2 := jNormSq_zOp_mul_le μ j h
    have hw := hD.weight_nonneg j
    nlinarith [mul_le_mul_of_nonneg_left h1 hw, mul_le_mul_of_nonneg_left h2 hw]
  have hsum : energy μ.dist w h
      ≤ 2 * ∑ j, w j * jNormSq (xOp μ.dist j * h) + 2 * μ.p * jNormSq h * ∑ j, w j := by
    unfold energy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hW := mul_le_mul_of_nonneg_left hD.sum_weight_le (by positivity : 0 ≤ 2 * μ.p * jNormSq h)
  nlinarith

/-- `‖H h‖∞ ≤ 2 wmax ‖h‖∞` for `H = ∑ⱼ wⱼ Dⱼ` with `w ≥ 0` and `∑ w ≤ wmax`. -/
theorem infNormSq_varOp_mul_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (hW : ∑ j, w j ≤ wmax) (h : JVec ρ.Supp A) :
    ρ.infNormSq (ρ.varOp w * h) ≤ 4 * wmax ^ 2 * ρ.infNormSq h := by
  classical
  have hI := ρ.infNormSq_nonneg h
  set K := √(ρ.infNormSq h) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKK : K * K = ρ.infNormSq h := Real.mul_self_sqrt hI
  have hW0 : 0 ≤ wmax := (Finset.sum_nonneg fun j _ => hw j).trans hW
  refine ρ.infNormSq_le fun x => ?_
  have hrow : ρ.wvec (ρ.varOp w * h) x = ∑ j, ((w j : ℝ) : ℂ) • ρ.wvec (ρ.condDiff j * h) x := by
    have e : ρ.varOp w * h = ∑ j, ((w j : ℝ) : ℂ) • (ρ.condDiff j * h) := by
      rw [FinDist.varOp, Matrix.sum_mul]
      simp only [Matrix.smul_mul]
    funext a
    rw [e]
    simp only [FinDist.wvec, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hj : ∀ j, √(qNormSq (((w j : ℝ) : ℂ) • ρ.wvec (ρ.condDiff j * h) x)) ≤ w j * (2 * K) := by
    intro j
    rw [qNormSq_smul, Complex.normSq_ofReal, Real.sqrt_mul' _ (qNormSq_nonneg _),
      Real.sqrt_mul_self (hw j)]
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    have h4 := (ρ.qNormSq_wvec_le_infNormSq _ x).trans (ρ.infNormSq_condDiff_mul_le j h)
    have e4 : √(4 * ρ.infNormSq h) = 2 * K := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt h4).trans e4.le
  have hle : √(qNormSq (ρ.wvec (ρ.varOp w * h) x)) ≤ 2 * wmax * K := by
    rw [hrow]
    refine (sqrt_qNormSq_sum_le _ _).trans ?_
    calc ∑ j, √(qNormSq (((w j : ℝ) : ℂ) • ρ.wvec (ρ.condDiff j * h) x))
        ≤ ∑ j, w j * (2 * K) := Finset.sum_le_sum fun j _ => hj j
      _ = 2 * K * ∑ j, w j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * K * wmax := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 2 * wmax * K := by ring
  have h0 := Real.sqrt_nonneg (qNormSq (ρ.wvec (ρ.varOp w * h) x))
  calc qNormSq (ρ.wvec (ρ.varOp w * h) x)
      = √(qNormSq (ρ.wvec (ρ.varOp w * h) x)) ^ 2 := (Real.sq_sqrt (qNormSq_nonneg _)).symm
    _ ≤ (2 * wmax * K) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = 4 * wmax ^ 2 * ρ.infNormSq h := by rw [← hKK]; ring

/-- `2 ‖H h‖² ≤ ε E_H(H h) + ε⁻¹ E_H(h)` for `ε > 0`: `‖H h‖² = ∑ⱼ wⱼ Re⟨Dⱼ H h, Dⱼ h⟩`. -/
theorem two_mul_jNormSq_varOp_mul_le (ρ : FinDist (ι → Bool)) (hw : ∀ j, 0 ≤ w j)
    (h : JVec ρ.Supp A) {ε : ℝ} (hε : 0 < ε) :
    2 * jNormSq (ρ.varOp w * h)
      ≤ ε * energy ρ w (ρ.varOp w * h) + ε⁻¹ * energy ρ w h := by
  set g := ρ.varOp w * h with hg
  have e1 : jNormSq g = ∑ j, w j * (jInner (ρ.condDiff j * g) (ρ.condDiff j * h)).re := by
    have : jNormSq g = (jInner g (ρ.varOp w * h)).re := by
      rw [← hg, jInner_self, Complex.ofReal_re]
    rw [this, FinDist.varOp, re_jInner_sum_smul_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    calc jInner g (ρ.condDiff j * h) = jInner g (ρ.condDiff j * (ρ.condDiff j * h)) := by
          rw [← Matrix.mul_assoc, ρ.condDiff_mul_self]
      _ = jInner (ρ.condDiff j * g) (ρ.condDiff j * h) := by
          rw [jInner_mul_right, (ρ.condDiff_isHermitian j).eq]
  rw [e1, Finset.mul_sum]
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left
    (two_mul_re_jInner_le (ρ.condDiff j * g) (ρ.condDiff j * h) hε) (hw j)
  nlinarith

/-- **(6) of the notes, second part**, on the degree event and with its tail term: with
`a = 2Λ + 2p wmax` and `c = 2 wmax b` the constants of `energy_le_of_degreeBound`,
`‖H h‖² ≤ (a + 1)² ‖h‖² + ((a + 1) c + 2 wmax² c) ‖h‖∞²`. The notes' proof:
`‖H h‖² ≤ E_H(H h)^{1/2} E_H(h)^{1/2}`, both energies by the first part, and absorption; here
the Cauchy–Schwarz step is Young's inequality at `ε = 1/(a + 1)`. -/
theorem jNormSq_varOp_mul_le_of_degreeBound (hD : DegreeBound μ w wmax G b Λ)
    (h : JVec μ.dist.Supp A) :
    jNormSq (μ.dist.varOp w * h)
      ≤ (2 * Λ + 2 * μ.p * wmax + 1) ^ 2 * jNormSq h
        + ((2 * Λ + 2 * μ.p * wmax + 1) * (2 * wmax * b) + 2 * wmax ^ 2 * (2 * wmax * b))
          * μ.dist.infNormSq h := by
  set a := 2 * Λ + 2 * μ.p * wmax with ha
  set c := 2 * wmax * b with hc
  set N := jNormSq (μ.dist.varOp w * h) with hN
  set n := jNormSq h with hn
  set I := μ.dist.infNormSq h with hI
  have hp := μ.p_pos.le
  have hW0 := hD.wmax_nonneg
  have hb0 := hD.b_nonneg
  have ha0 : 0 ≤ a := by have := hD.occ_nonneg; positivity
  have hc0 : 0 ≤ c := by positivity
  have hN0 : 0 ≤ N := jNormSq_nonneg _
  have hn0 : 0 ≤ n := jNormSq_nonneg _
  have hI0 : 0 ≤ I := μ.dist.infNormSq_nonneg h
  have hE1 : energy μ.dist w (μ.dist.varOp w * h) ≤ a * N + c * (4 * wmax ^ 2 * I) := by
    have h1 := energy_le_of_degreeBound hD (μ.dist.varOp w * h)
    have h2 := infNormSq_varOp_mul_le μ.dist hD.weight_nonneg hD.sum_weight_le h
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    rw [← hN] at h1
    nlinarith
  have hE2 : energy μ.dist w h ≤ a * n + c * I := energy_le_of_degreeBound hD h
  have ha1 : 0 < a + 1 := by linarith
  have hY := two_mul_jNormSq_varOp_mul_le μ.dist hD.weight_nonneg h (inv_pos.mpr ha1)
  rw [inv_inv, ← hN] at hY
  -- `2 N ≤ (a N + 4 wmax² c I)/(a + 1) + (a + 1)(a n + c I)`
  have hY' : 2 * (a + 1) * N ≤ a * N + c * (4 * wmax ^ 2 * I) + (a + 1) ^ 2 * (a * n + c * I) := by
    have k1 := mul_le_mul_of_nonneg_left hE1 (inv_nonneg.mpr ha1.le)
    have k2 := mul_le_mul_of_nonneg_left hE2 ha1.le
    have k3 : (a + 1) * ((a + 1)⁻¹ * (a * N + c * (4 * wmax ^ 2 * I)))
        = a * N + c * (4 * wmax ^ 2 * I) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hY ha1.le]
  have ha2 : 0 < a + 2 := by linarith
  refine le_of_mul_le_mul_left ?_ ha2
  have k4 : (a + 1) ^ 2 * (a * n) ≤ (a + 2) * ((a + 1) ^ 2 * n) := by
    have := mul_nonneg (sq_nonneg (a + 1)) hn0
    nlinarith
  have k5 : (a + 1) ^ 2 * (c * I) ≤ (a + 2) * ((a + 1) * c * I) := by
    have := mul_nonneg (mul_nonneg ha1.le hc0) hI0
    nlinarith
  have k6 : c * (4 * wmax ^ 2 * I) ≤ (a + 2) * (2 * wmax ^ 2 * c * I) := by
    have := mul_nonneg (mul_nonneg (sq_nonneg wmax) hc0) hI0
    nlinarith
  nlinarith

end Degree

/-! ## (7) through CGZ (4.29) (Decision S-D6) -/

section Seven

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b b' d Λ : ℝ}

/-- **(7) in the form of CGZ (4.29)** (Decision S-D6, gap g of the plan): CGZ (4.29)
(`Quadratic.jNormSq_varOp_comm_condDiff_le`) with the energy bounded by (6) on a degree event
(which may differ from the event of the interaction bound):
`‖[H, Dᵢ] g‖² ≤ (1+p)(pd)² ‖Dᵢ g‖² + (1+p)p²d (2Λ + 2p wmax) ‖g‖²
  + ((1+p)p²d · 2 wmax b' + 16 p² wmax² b) ‖g‖∞²`.
With `pd ≤ 2/5` the middle coefficient is at most `(3/5)p(2Λ + 2p wmax)`, the `O(pD)` of (7); the
first term is the extra term of gap g, with coefficient `O((pd)²)` instead of `O(pD)`. -/
theorem jNormSq_varOp_comm_condDiff_le_of_degreeBound (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (i : ι) (g : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)
      ≤ (1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
        + (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) * jNormSq g
        + ((1 + μ.p) * μ.p ^ 2 * d * (2 * wmax * b') + 16 * μ.p ^ 2 * wmax ^ 2 * b)
          * μ.dist.infNormSq g := by
  have h1 := Quadratic.jNormSq_varOp_comm_condDiff_le hI i g
  have h2 := energy_le_of_degreeBound hD g
  have hc : 0 ≤ (1 + μ.p) * μ.p ^ 2 * d := by
    have := μ.p_pos
    have := hI.d_nonneg
    positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  nlinarith

end Seven

/-! ## Ordered products and their `X/Z` expansions -/

section Ordered

omit [Fintype ι] [DecidableEq ι]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The ordered product** `O_L = O_{L₁} O_{L₂} ⋯ O_{L_k}` along a list `L` (`O_{L_k}` acts
first), as `Subgraph.condDiffs` for the conditional differences of the law of copies. -/
noncomputable def ordProd (O : ι → Matrix X X ℂ) (L : List ι) : Matrix X X ℂ := (L.map O).prod

@[simp] theorem ordProd_nil (O : ι → Matrix X X ℂ) : ordProd O [] = 1 := rfl

theorem ordProd_cons (O : ι → Matrix X X ℂ) (i : ι) (L : List ι) :
    ordProd O (i :: L) = O i * ordProd O L := by
  rw [ordProd, List.map_cons, List.prod_cons]
  rfl

theorem ordProd_append (O : ι → Matrix X X ℂ) (L L' : List ι) :
    ordProd O (L ++ L') = ordProd O L * ordProd O L' := by
  rw [ordProd, List.map_append, List.prod_append]
  rfl

/-- An operator commuting with every factor commutes with the ordered product. -/
theorem commute_ordProd {O : ι → Matrix X X ℂ} {M : Matrix X X ℂ} {L : List ι}
    (h : ∀ j ∈ L, Commute M (O j)) : Commute M (ordProd O L) := by
  unfold ordProd
  refine Commute.list_prod_right _ _ fun b hb => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  exact h j hj

/-- **The weighted sublist sum** `∑_{J ⊑ L} r^{|L| − |J|} ‖O_J h‖` over the ordered sublists `J`
of `L` (`List.sublists`; each keeps the order of `L`). At `r = √p` it is `W_A(h)` of the notes
(p. 6) for `O = D` (`wA`), and its `X` form for `O = X` (`wAX`). -/
noncomputable def sublistNorm (r : ℝ) (O : ι → Matrix X X ℂ) (L : List ι) (h : JVec X A) : ℝ :=
  (L.sublists.map fun J => r ^ (L.length - J.length) * √(jNormSq (ordProd O J * h))).sum

/-- The sum over the sublists of `a :: L`. -/
private lemma sum_sublists_cons (φ : List ι → ℝ) (a : ι) (L : List ι) :
    ((a :: L).sublists.map φ).sum
      = (L.sublists.map φ).sum + (L.sublists.map fun J => φ (a :: J)).sum := by
  rw [((List.sublists_perm_sublists' (a :: L)).map φ).sum_eq, List.sublists'_cons,
    List.map_append, List.sum_append, List.map_map,
    ((List.sublists_perm_sublists' L).map φ).sum_eq,
    ((List.sublists_perm_sublists' L).map (fun J => φ (a :: J))).sum_eq]
  rfl

/-- The sum over the sublists of `L ++ [a]`. -/
private lemma sum_sublists_concat (φ : List ι → ℝ) (L : List ι) (a : ι) :
    ((L ++ [a]).sublists.map φ).sum
      = (L.sublists.map φ).sum + (L.sublists.map fun J => φ (J ++ [a])).sum := by
  rw [List.sublists_concat, List.map_append, List.sum_append, List.map_map]
  rfl

theorem sublistNorm_nil (r : ℝ) (O : ι → Matrix X X ℂ) (h : JVec X A) :
    sublistNorm r O [] h = √(jNormSq h) := by
  simp [sublistNorm]

/-- `sublistNorm r O (L ++ [a]) h = r · sublistNorm r O L h + sublistNorm r O L (O_a h)`. -/
theorem sublistNorm_concat (r : ℝ) (O : ι → Matrix X X ℂ) (L : List ι) (a : ι) (h : JVec X A) :
    sublistNorm r O (L ++ [a]) h = r * sublistNorm r O L h + sublistNorm r O L (O a * h) := by
  unfold sublistNorm
  rw [sum_sublists_concat, ← List.sum_map_mul_left]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun J hJ => ?_)
    have hle := (List.mem_sublists.1 hJ).length_le
    simp only [List.length_append, List.length_singleton]
    rw [show L.length + 1 - J.length = (L.length - J.length) + 1 by omega, pow_succ]
    ring
  · refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
    simp only [List.length_append, List.length_singleton, ordProd_append, ordProd_cons,
      ordProd_nil, Matrix.mul_one, Matrix.mul_assoc]
    congr 2
    omega

/-- `sublistNorm r O (a :: L) h = r · sublistNorm r O L h + ∑_{J ⊑ L} r^{|L| − |J|} ‖O_a O_J h‖`. -/
theorem sublistNorm_cons (r : ℝ) (O : ι → Matrix X X ℂ) (a : ι) (L : List ι) (h : JVec X A) :
    sublistNorm r O (a :: L) h = r * sublistNorm r O L h
      + (L.sublists.map fun J => r ^ (L.length - J.length)
          * √(jNormSq (O a * (ordProd O J * h)))).sum := by
  unfold sublistNorm
  rw [sum_sublists_cons, ← List.sum_map_mul_left]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun J hJ => ?_)
    have hle := (List.mem_sublists.1 hJ).length_le
    simp only [List.length_cons]
    rw [show L.length + 1 - J.length = (L.length - J.length) + 1 by omega, pow_succ]
    ring
  · refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
    simp only [List.length_cons, ordProd_cons, Matrix.mul_assoc]
    congr 2
    omega

theorem sublistNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (O : ι → Matrix X X ℂ) (L : List ι)
    (h : JVec X A) : 0 ≤ sublistNorm r O L h := by
  unfold sublistNorm
  exact List.sum_nonneg fun t ht => by
    obtain ⟨J, _, rfl⟩ := List.mem_map.1 ht
    exact mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)

/-- **Sums over sublists of sublists**: for `φ ≥ 0`,
`∑_{J ⊑ L} ∑_{T ⊑ J} φ(T) ≤ 2^{|L|} ∑_{T ⊑ L} φ(T)`. The sums run over sublists as choices of
positions in `L` (with repeated entries a value may occur at several positions): each fixed
choice of positions for `T` extends to `2^{|L| − |T|}` choices of positions for `J`. -/
theorem sum_sublists_sublists_le (φ : List ι → ℝ) (hφ : ∀ T, 0 ≤ φ T) (L : List ι) :
    (L.sublists.map fun J => (J.sublists.map φ).sum).sum
      ≤ 2 ^ L.length * (L.sublists.map φ).sum := by
  induction L generalizing φ with
  | nil => simp
  | cons a L ih =>
    rw [sum_sublists_cons, sum_sublists_cons]
    simp only [sum_sublists_cons, List.sum_map_add]
    have h1 := ih φ hφ
    have h2 := ih (fun T => φ (a :: T)) fun T => hφ _
    have h0 : 0 ≤ (L.sublists.map fun T => φ (a :: T)).sum :=
      List.sum_nonneg fun t ht => by
        obtain ⟨T, _, rfl⟩ := List.mem_map.1 ht
        exact hφ _
    have h0' : 0 ≤ (L.sublists.map φ).sum :=
      List.sum_nonneg fun t ht => by
        obtain ⟨T, _, rfl⟩ := List.mem_map.1 ht
        exact hφ _
    rw [List.length_cons, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) L.length]

end Ordered

/-! ## The `X/Z` expansion of ordered products of differences ([notes, p. 6]) -/

section Expansion

variable (μ : CondBern ι)

/-- **`W_A(h)` of the notes** (p. 6): `∑_{J ⊑ A} p^{(|A| − |J|)/2} ‖D_J h‖`, over the ordered
sublists `J` of the list `A`. -/
noncomputable def wA (L : List ι) (h : JVec μ.dist.Supp A) : ℝ :=
  sublistNorm (√μ.p) μ.dist.condDiff L h

/-- **The `X` form of `W_A(h)`**: `∑_{T ⊑ A} p^{(|A| − |T|)/2} ‖X_T h‖`. -/
noncomputable def wAX (L : List ι) (h : JVec μ.dist.Supp A) : ℝ :=
  sublistNorm (√μ.p) (xOp μ.dist) L h

/-- `‖Zᵢ g‖ ≤ √p ‖g‖`. -/
theorem sqrt_jNormSq_zOp_mul_le (i : ι) (g : JVec μ.dist.Supp A) :
    √(jNormSq (zOp μ.dist i * g)) ≤ √μ.p * √(jNormSq g) :=
  sqrt_jNormSq_mul_le (Quadratic.zOp_sq_le μ i) g

/-- The bit multiplications commute. -/
theorem commute_xOp_xOp (ρ : FinDist (ι → Bool)) (i j : ι) : Commute (xOp ρ i) (xOp ρ j) := by
  unfold Commute SemiconjBy xOp FinDist.coordDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- `Zᵢ` commutes with `Xⱼ` for `i ≠ j`. -/
theorem commute_zOp_xOp (ρ : FinDist (ι → Bool)) {i j : ι} (hij : i ≠ j) :
    Commute (zOp ρ i) (xOp ρ j) :=
  ((commute_xOp_condDiff ρ hij.symm).symm).sub_left (commute_xOp_xOp ρ i j)

/-- **The `X/Z` expansion** ([notes, p. 6]): for a list `L` of distinct slots,
`‖D_L g‖ ≤ ∑_{T ⊑ L} p^{(|L| − |T|)/2} ‖X_T g‖`. Expand `Dᵢ = Xᵢ + Zᵢ` and move every `X` to the
right of every `Z` (`Xᵢ` commutes with `Dⱼ` and `Zⱼ`, `j ≠ i`); each `Z` costs `√p`. -/
theorem sqrt_jNormSq_ordProd_condDiff_le {L : List ι} (hL : L.Nodup) (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * g)) ≤ wAX μ L g := by
  induction L generalizing g with
  | nil => simp [wAX, sublistNorm_nil]
  | cons i L ih =>
    obtain ⟨hiL, hL'⟩ := List.nodup_cons.1 hL
    have hcomm : Commute (xOp μ.dist i) (ordProd μ.dist.condDiff L) :=
      commute_ordProd fun j hj => commute_xOp_condDiff μ.dist fun h => hiL (h ▸ hj)
    have hsplit : ordProd μ.dist.condDiff (i :: L) * g
        = ordProd μ.dist.condDiff L * (xOp μ.dist i * g)
          + zOp μ.dist i * (ordProd μ.dist.condDiff L * g) := by
      rw [ordProd_cons, Matrix.mul_assoc, condDiff_mul_eq_xOp_add_zOp, ← Matrix.mul_assoc,
        hcomm.eq, Matrix.mul_assoc]
    have hX : ∀ J ∈ L.sublists, xOp μ.dist i * (ordProd (xOp μ.dist) J * g)
        = ordProd (xOp μ.dist) J * (xOp μ.dist i * g) := by
      intro J _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (commute_ordProd fun j _ => commute_xOp_xOp μ.dist i j).eq]
    have hcons : wAX μ (i :: L) g = √μ.p * wAX μ L g + wAX μ L (xOp μ.dist i * g) := by
      unfold wAX
      rw [sublistNorm_cons]
      refine congrArg (√μ.p * sublistNorm (√μ.p) (xOp μ.dist) L g + ·) ?_
      unfold sublistNorm
      refine congrArg List.sum (List.map_congr_left fun J hJ => ?_)
      rw [hX J hJ]
    rw [hsplit, hcons]
    refine (sqrt_jNormSq_add_le _ _).trans ?_
    have h1 := ih hL' (xOp μ.dist i * g)
    have h2 := (sqrt_jNormSq_zOp_mul_le μ i _).trans
      (mul_le_mul_of_nonneg_left (ih hL' g) (Real.sqrt_nonneg _))
    linarith

/-- **The reverse expansion** ([notes, p. 6]): for a list `L` of distinct slots,
`‖X_L g‖ ≤ ∑_{J ⊑ L} p^{(|L| − |J|)/2} ‖D_J g‖ = W_L(g)`. Replace the earliest `Xₐ` (the last of
the list) by `Dₐ − Zₐ`, keep `Dₐ` on the right and move `Zₐ` to the left; each `Z` costs `√p`. No
two distinct differences are commuted. -/
theorem sqrt_jNormSq_ordProd_xOp_le {L : List ι} (hL : L.Nodup) (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd (xOp μ.dist) L * g)) ≤ wA μ L g := by
  induction L using List.reverseRecOn generalizing g with
  | nil => simp [wA, sublistNorm_nil]
  | append_singleton L a ih =>
    have hL' : L.Nodup := hL.sublist (List.sublist_append_left L [a])
    have haL : a ∉ L := fun ha => by
      have := List.nodup_append.1 hL
      exact (this.2.2 a ha a (List.mem_singleton_self a)) rfl
    have hcomm : Commute (zOp μ.dist a) (ordProd (xOp μ.dist) L) :=
      commute_ordProd fun j hj => commute_zOp_xOp μ.dist fun h => haL (h ▸ hj)
    have hsplit : ordProd (xOp μ.dist) (L ++ [a]) * g
        = ordProd (xOp μ.dist) L * (μ.dist.condDiff a * g)
          - zOp μ.dist a * (ordProd (xOp μ.dist) L * g) := by
      have e : xOp μ.dist a * g = μ.dist.condDiff a * g - zOp μ.dist a * g := by
        rw [condDiff_mul_eq_xOp_add_zOp]
        abel
      rw [ordProd_append, ordProd_cons, ordProd_nil, Matrix.mul_one, Matrix.mul_assoc, e,
        Matrix.mul_sub, ← Matrix.mul_assoc _ (zOp μ.dist a), ← hcomm.eq, Matrix.mul_assoc]
    rw [hsplit, wA, sublistNorm_concat, ← wA, ← wA]
    refine (sqrt_jNormSq_sub_le _ _).trans ?_
    have h1 := ih hL' (μ.dist.condDiff a * g)
    have h2 := (sqrt_jNormSq_zOp_mul_le μ a _).trans
      (mul_le_mul_of_nonneg_left (ih hL' g) (Real.sqrt_nonneg _))
    linarith

/-- Combining an expansion with a sublist sum: for `r ≥ 0`, if `‖O_J h‖ ≤ sublistNorm r O' J h`
for every sublist `J` of `L`, then `sublistNorm r O L h ≤ 2^{|L|} sublistNorm r O' L h`. -/
private lemma sublistNorm_le_two_pow {X : Type} [Fintype X] [DecidableEq X] {r : ℝ} (hr : 0 ≤ r)
    {O O' : ι → Matrix X X ℂ} {L : List ι} {h : JVec X A}
    (hexp : ∀ J ∈ L.sublists, √(jNormSq (ordProd O J * h)) ≤ sublistNorm r O' J h) :
    sublistNorm r O L h ≤ 2 ^ L.length * sublistNorm r O' L h := by
  set φ : List ι → ℝ := fun T => r ^ (L.length - T.length) * √(jNormSq (ordProd O' T * h))
    with hφ
  have hφ0 : ∀ T, 0 ≤ φ T := fun T => mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)
  have key := sum_sublists_sublists_le φ hφ0 L
  calc sublistNorm r O L h
      ≤ (L.sublists.map fun J => r ^ (L.length - J.length) * sublistNorm r O' J h).sum := by
        unfold sublistNorm
        refine List.sum_le_sum fun J hJ => ?_
        exact mul_le_mul_of_nonneg_left (hexp J hJ) (pow_nonneg hr _)
    _ = (L.sublists.map fun J => (J.sublists.map φ).sum).sum := by
        congr 1
        refine List.map_congr_left fun J hJ => ?_
        have hJL := (List.mem_sublists.1 hJ).length_le
        unfold sublistNorm
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun T hT => ?_
        have hTJ := (List.mem_sublists.1 hT).length_le
        simp only [hφ]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
    _ ≤ 2 ^ L.length * (L.sublists.map φ).sum := key
    _ = 2 ^ L.length * sublistNorm r O' L h := rfl

/-- **Comparability of `W_A(h)` with its `X` form** ([notes, p. 6]), for a list `L` of distinct
slots: `W_L(h) ≤ 2^{|L|} W^X_L(h)`. -/
theorem wA_le_wAX {L : List ι} (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    wA μ L h ≤ 2 ^ L.length * wAX μ L h :=
  sublistNorm_le_two_pow (Real.sqrt_nonneg _) fun _ hJ =>
    sqrt_jNormSq_ordProd_condDiff_le μ (hL.sublist (List.mem_sublists.1 hJ)) h

/-- **Comparability, the reverse direction**: `W^X_L(h) ≤ 2^{|L|} W_L(h)`. -/
theorem wAX_le_wA {L : List ι} (hL : L.Nodup) (h : JVec μ.dist.Supp A) :
    wAX μ L h ≤ 2 ^ L.length * wA μ L h :=
  sublistNorm_le_two_pow (Real.sqrt_nonneg _) fun _ hJ =>
    sqrt_jNormSq_ordProd_xOp_le μ (hL.sublist (List.mem_sublists.1 hJ)) h

/-- `Kₑ = [Dₑ, Qₑ]` commutes with `Xⱼ` for `j ≠ e`. -/
theorem commute_xOp_recordComm (ρ : FinDist (ι → Bool)) {j e : ι} (hje : j ≠ e) :
    Commute (xOp ρ j) (ρ.recordComm e) := by
  unfold FinDist.recordComm
  have h1 := commute_xOp_condDiff ρ hje
  have h2 := commute_xOp_phaseOp ρ j e
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

/-- **The second bound of (13)** of the notes, in its `X` form: for a list `L` of distinct slots
avoiding `e`, `‖D_L Kₑ h‖ ≤ 2√p W^X_L(h)`. The expansion puts the `X`'s next to `Kₑ`, which
commutes with them, and `‖Kₑ‖ ≤ 2√p` (CGZ (4.14), `CondBern.recordComm_sq_le`). No event is
needed. -/
theorem sqrt_jNormSq_ordProd_recordComm_le_wAX {L : List ι} (hL : L.Nodup) {e : ι} (he : e ∉ L)
    (h : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h)))
      ≤ 2 * √μ.p * wAX μ L h := by
  refine (sqrt_jNormSq_ordProd_condDiff_le μ hL _).trans ?_
  have hK : ∀ v : JVec μ.dist.Supp A,
      √(jNormSq (μ.dist.recordComm e * v)) ≤ 2 * √μ.p * √(jNormSq v) := by
    intro v
    refine (sqrt_jNormSq_mul_le (μ.recordComm_sq_le e) v).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  unfold wAX sublistNorm
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun T hT => ?_
  have heT : e ∉ T := fun h => he ((List.mem_sublists.1 hT).subset h)
  have hc : Commute (ordProd (xOp μ.dist) T) (μ.dist.recordComm e) :=
    (commute_ordProd (M := μ.dist.recordComm e) fun j hj =>
      (commute_xOp_recordComm (j := j) (e := e) μ.dist fun hje => heT (hje ▸ hj)).symm).symm
  rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
  have := mul_le_mul_of_nonneg_left (hK (ordProd (xOp μ.dist) T * h))
    (pow_nonneg (Real.sqrt_nonneg μ.p) (L.length - T.length))
  linarith

/-- **The second bound of (13)** of the notes ([notes, p. 7]): for a list `L` of distinct slots
avoiding `e`, `‖D_L Kₑ h‖ ≤ 2^{|L|+1} √p W_L(h)`, with `W_L(h) = ∑_{J ⊑ L} p^{(|L|−|J|)/2} ‖D_J h‖`.
No event is needed. -/
theorem sqrt_jNormSq_ordProd_recordComm_le {L : List ι} (hL : L.Nodup) {e : ι} (he : e ∉ L)
    (h : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff L * (μ.dist.recordComm e * h)))
      ≤ 2 ^ (L.length + 1) * √μ.p * wA μ L h := by
  refine (sqrt_jNormSq_ordProd_recordComm_le_wAX μ hL he h).trans ?_
  have := mul_le_mul_of_nonneg_left (wAX_le_wA μ hL h)
    (by positivity : (0 : ℝ) ≤ 2 * √μ.p)
  rw [pow_succ]
  linarith

end Expansion

/-! ## (11) at `k = 1` -/

section Eleven

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G]
  {b d R : ℝ}

/-- **(11) of the notes at `k = 1`**, in the generic form of the plan (section 3), from
`InteractionBound` alone: for `R ≥ 1` and `F = (I + H/R)⁻¹`,
`∑ᵢ wᵢ Re⟨Dᵢ f, F Dᵢ f⟩ ≤ 3R ‖f‖² + (16 p² wmax³ b / R²) ‖f‖∞²`.
The proof is the notes': `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F` (`commutator_resolvent`), so
`∑ᵢ wᵢ ⟨Dᵢ f, F Dᵢ f⟩ = ⟨f, H F f⟩ − R⁻¹ ∑ᵢ wᵢ ⟨F Dᵢ f, Aᵢ F f⟩` with `H F = R (I − F)`
(`mul_resolvent`); Young's inequality, `‖F Dᵢ f‖² ≤ ⟨Dᵢ f, F Dᵢ f⟩`, [Ta, (15)]
(`Quadratic.sum_jNormSq_varOp_comm_condDiff_le`) and (4.10) (`Quadratic.energy_resolvent_le`)
bound the second term, and it is absorbed. This replaces Q5's `starAvg_block`, whose good event
must be determined outside the star (`CondBern.lemma_4_5`). -/
theorem sum_re_jInner_condDiff_resolvent_le (hI : InteractionBound μ w wmax G b d) (hR : 1 ≤ R)
    (f : JVec μ.dist.Supp A) :
    ∑ i, w i * (jInner (μ.dist.condDiff i * f)
        (resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * f))).re
      ≤ 3 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hw := hI.weight_nonneg
  have hH := FinDist.varOp_posSemidef (ρ := μ.dist) hw
  have hFh := (resolvent_isHermitian hR0 hH).eq
  set F := resolvent R (μ.dist.varOp w) with hF
  set H := μ.dist.varOp w with hHdef
  set D : ι → Matrix μ.dist.Supp μ.dist.Supp ℂ := μ.dist.condDiff with hD
  set Ai : ι → Matrix μ.dist.Supp μ.dist.Supp ℂ := fun i => H * D i - D i * H with hAi
  set c : ℂ := ((R⁻¹ : ℝ) : ℂ) with hc
  -- `F Dᵢ f = Dᵢ F f − R⁻¹ F Aᵢ F f`
  have hsplit : ∀ i, F * (D i * f) = D i * (F * f) - c • (F * (Ai i * (F * f))) := by
    intro i
    have hcr := commutator_resolvent hR0 hH (D i)
    have E : D i * F = F * D i + c • (F * Ai i * F) := (sub_eq_iff_eq_add').mp hcr
    rw [← Matrix.mul_assoc (D i), E, Matrix.add_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    abel
  -- the terms
  set s : ι → ℝ := fun i => (jInner (D i * f) (F * (D i * f))).re with hs
  set t : ι → ℝ := fun i => (jInner f (D i * (F * f))).re with ht
  set y : ι → ℝ := fun i => jNormSq (Ai i * (F * f)) with hy
  have hterm : ∀ i, s i ≤ t i + s i / 2 + y i / (2 * R ^ 2) := by
    intro i
    have e1 : jInner (D i * f) (D i * (F * f)) = jInner f (D i * (F * f)) := by
      rw [jInner_mul_right, (μ.dist.condDiff_isHermitian i).eq, ← Matrix.mul_assoc,
        μ.dist.condDiff_mul_self, jInner_mul_right (D i) f, (μ.dist.condDiff_isHermitian i).eq]
    have e2 : jInner (D i * f) (F * (Ai i * (F * f)))
        = jInner (F * (D i * f)) (Ai i * (F * f)) := by
      rw [jInner_mul_right, hFh]
    have e3' : jInner (D i * f) (F * (D i * f))
        = jInner f (D i * (F * f)) - c * jInner (F * (D i * f)) (Ai i * (F * f)) := by
      conv_lhs => rw [hsplit i]
      rw [jInner_eq_trace, Matrix.mul_sub, Matrix.trace_sub, ← jInner_eq_trace,
        Matrix.mul_smul, Matrix.trace_smul, ← jInner_eq_trace, e1, e2, smul_eq_mul]
    have e3 : s i = t i - R⁻¹ * (jInner (F * (D i * f)) (Ai i * (F * f))).re := by
      simp only [hs, ht]
      rw [e3', Complex.sub_re, hc, Complex.re_ofReal_mul]
    have hY := two_mul_re_jInner_le (F * (D i * f)) (-(Ai i * (F * f))) hR0
    rw [jNormSq_neg] at hY
    have hneg : (jInner (F * (D i * f)) (-(Ai i * (F * f)))).re
        = -(jInner (F * (D i * f)) (Ai i * (F * f))).re := by
      rw [jInner_eq_trace, Matrix.mul_neg, Matrix.trace_neg, ← jInner_eq_trace, Complex.neg_re]
    rw [hneg] at hY
    have hFD : jNormSq (F * (D i * f)) ≤ s i :=
      Quadratic.jNormSq_resolvent_mul_le_re_jInner hw hR0 (D i * f)
    have hRi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
    have hy0 : 0 ≤ y i := jNormSq_nonneg _
    have k1 : -(R⁻¹ * (jInner (F * (D i * f)) (Ai i * (F * f))).re)
        ≤ R⁻¹ * ((R * jNormSq (F * (D i * f)) + R⁻¹ * y i) / 2) := by
      have := mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr hR0.le)
      nlinarith
    have k2 : R⁻¹ * ((R * jNormSq (F * (D i * f)) + R⁻¹ * y i) / 2)
        = jNormSq (F * (D i * f)) / 2 + y i / (2 * R ^ 2) := by
      field_simp
    rw [e3]
    nlinarith
  -- `∑ wᵢ tᵢ = Re⟨f, H F f⟩ = R (‖f‖² − Re⟨f, F f⟩) ≤ R ‖f‖²`
  have hT : ∑ i, w i * t i ≤ R * jNormSq f := by
    have e : ∑ i, w i * t i = (jInner f (H * (F * f))).re := by
      rw [hHdef, FinDist.varOp, re_jInner_sum_smul_mul]
    rw [e, ← Matrix.mul_assoc, mul_resolvent hR0 hH, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul, jInner_eq_trace, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub, ← jInner_eq_trace, ← jInner_eq_trace, jInner_self, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    have hF0 : 0 ≤ (jInner f (F * f)).re :=
      jInner_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
        (resolvent_posDef hR0 hH).posSemidef) f
    nlinarith
  -- `∑ wᵢ yᵢ ≤ (3/25) R ‖f‖² + 16 p² wmax³ b ‖f‖∞²`
  have hYsum : ∑ i, w i * y i
      ≤ 3 / 25 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq f := by
    have h15 := Quadratic.sum_jNormSq_varOp_comm_condDiff_le hI (F * f)
    have hE := Quadratic.energy_resolvent_le hw hR0 f
    have hinf : μ.dist.infNormSq (F * f) ≤ μ.dist.infNormSq f :=
      FinDist.infNormSq_resolvent_mul_le hR0 hw f
    have hp0 := μ.p_pos
    have hpd0 : 0 ≤ μ.p * d := mul_nonneg hp0.le hI.d_nonneg
    have hpd : (μ.p * d) ^ 2 ≤ 4 / 25 := by
      have := pow_le_pow_left₀ hpd0 hI.p_mul_d_le 2
      norm_num at this ⊢
      linarith
    have hE0 := energy_nonneg μ.dist hw (F * f)
    have hb0 := hI.b_nonneg
    have hW0 := hI.wmax_nonneg
    have k1 : 3 * (μ.p * d) ^ 2 * energy μ.dist w (F * f) ≤ 3 * (4 / 25) * (R / 4 * jNormSq f) :=
      mul_le_mul (by linarith) hE hE0 (by norm_num)
    have k2 : 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq (F * f)
        ≤ 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq f :=
      mul_le_mul_of_nonneg_left hinf (by positivity)
    have e : ∑ i, w i * y i = ∑ i, w i * jNormSq ((μ.dist.varOp w * μ.dist.condDiff i
        - μ.dist.condDiff i * μ.dist.varOp w) * (F * f)) := rfl
    rw [e]
    linarith
  -- absorb
  have hS : ∑ i, w i * s i ≤ ∑ i, w i * t i + (∑ i, w i * s i) / 2
      + (∑ i, w i * y i) / (2 * R ^ 2) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hterm i) (hw i)
    calc w i * s i ≤ w i * (t i + s i / 2 + y i / (2 * R ^ 2)) := this
      _ = _ := by ring
  have hN := jNormSq_nonneg f
  have hI0 := μ.dist.infNormSq_nonneg f
  have hR2 : 0 < R ^ 2 := by positivity
  have hfin : ∑ i, w i * s i ≤ 2 * R * jNormSq f + (∑ i, w i * y i) / R ^ 2 := by
    have : (∑ i, w i * y i) / (2 * R ^ 2) = (∑ i, w i * y i) / R ^ 2 / 2 := by
      field_simp
    linarith
  have hdiv : (∑ i, w i * y i) / R ^ 2
      ≤ (3 / 25 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq f) / R ^ 2 :=
    div_le_div_of_nonneg_right hYsum hR2.le
  have hsmall : 3 / 25 * R * jNormSq f / R ^ 2 ≤ R * jNormSq f := by
    rw [div_le_iff₀ hR2]
    have : 3 / 25 * R ≤ R * R ^ 2 := by nlinarith
    nlinarith
  have e4 : (3 / 25 * R * jNormSq f + 16 * μ.p ^ 2 * wmax ^ 3 * b * μ.dist.infNormSq f) / R ^ 2
      = 3 / 25 * R * jNormSq f / R ^ 2
        + 16 * μ.p ^ 2 * wmax ^ 3 * b / R ^ 2 * μ.dist.infNormSq f := by
    ring
  change ∑ i, w i * s i ≤ _
  linarith

end Eleven

/-! ## The law of copies -/

section Copies

variable {W V : Type} [Fintype W] [DecidableEq W] {n : ℕ} [Fintype V] [DecidableEq V]
  (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- The star weights of a single vertex are the indicator of its star. -/
theorem vertWeight_singleton (w : W) (j : ι) :
    T.vertWeight {w} j = if j ∈ T.star w then 1 else 0 := by
  rw [Host.vertWeight, Finset.filter_singleton]
  by_cases h : j ∈ T.star w
  · simp [h, T.mem_star.1 h]
  · have h' : w ∉ T.ends j := fun h' => h (T.mem_star.2 h')
    simp [h, h']

/-- **The degree event on the good event of S2**: under the hypotheses of
`interactionBound_vertWeight`, the star weights of a set `U` of at most `v` host vertices satisfy
`DegreeBound` with the event `Good` at `y = 2K/p` and its failure bound `n²/2^k + 2n e^{−c₀ np}`
(`sum_vertWeight_mul_le_of_good`), so that (6) and the interaction bound use one event. -/
theorem degreeBound_vertWeight_good {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    DegreeBound (subCB T H hE q) (T.vertWeight U) (Fintype.card V * n)
      (Good T H (2 * (momentConst H c / q.p)) q)
      (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p))) (U.card * dThr n q) :=
  DegreeBound.of_interactionBound
    (interactionBound_vertWeight (T := T) hE q hθ hγ hn hc0 hc1 hp hK k hk hU) (by positivity)
    fun x hx => sum_vertWeight_mul_le_of_good hx U

/-- **(11) at `k = 1` on the law of copies**: under the hypotheses of
`interactionBound_vertWeight` (S2), for every set `U` of at most `v` host vertices and `R ≥ 1`,
with `F_U = (I + B_U/R)⁻¹` the resolvent of the stars of `U`,
`∑ⱼ vertWeight U j · Re⟨Dⱼ f, F_U Dⱼ f⟩ ≤ 3R ‖f‖² + (16 p² (v n)³ δ / R²) ‖f‖∞²` with
`δ = n²/2^k + 2n e^{−c₀ np}`. For `U = {w}` the weights are the indicator of the star of `w`,
the case of Q5's `starAvg_block`. -/
theorem sum_re_jInner_condDiff_resolvent_vertWeight_le {θ γ : ℝ} (hθ : OverlapHyp H θ)
    (hγ : OverlapGap H θ γ) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (hK : momentConst H c ≤ 1 / 10) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) {R : ℝ} (hR : 1 ≤ R) (f : JVec (negDist T H hE q).Supp A) :
    ∑ j, T.vertWeight U j * (jInner ((negDist T H hE q).condDiff j * f)
        (resolvent R ((negDist T H hE q).varOp (T.vertWeight U))
          * ((negDist T H hE q).condDiff j * f))).re
      ≤ 3 * R * jNormSq f
        + 16 * q.p ^ 2 * (Fintype.card V * n) ^ 3
            * (n ^ 2 / 2 ^ k + 2 * n * Real.exp (-(cTail * n * q.p))) / R ^ 2
          * (negDist T H hE q).infNormSq f :=
  sum_re_jInner_condDiff_resolvent_le
    (interactionBound_vertWeight (T := T) hE q hθ hγ hn hc0 hc1 hp hK k hk hU) hR f

end Copies

namespace Extra

section Copies

variable {W V : Type} [Fintype W] [DecidableEq W] {n : ℕ} [Fintype V] [DecidableEq V]
  (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- The iterated differences `condDiffs` of `Subgraph.Local` are the ordered products of the
conditional differences of the law of copies. -/
theorem condDiffs_eq_ordProd (L : List ι) :
    condDiffs T H hE Fc q L = ordProd (negDist T H hE Fc q).condDiff L := rfl

/-- **The degree event for the star weights** of a set `U` of at most `v` host vertices: weights
`vertWeight U` of total at most `v n`, the event that every vertex degree is at most
`D = dThr n q = ⌈4np⌉`, failing with `μ`-probability at most `2n e^{−c₀ np}`
(`negDist_probOf_degIn_gt`), and on it the occupancy `∑ⱼ vertWeight U j · xⱼ ≤ |U| D`. -/
theorem degreeBound_vertWeight {U : Finset W} (hU : U.card ≤ Fintype.card V) :
    DegreeBound (subCB T H hE Fc q) (T.vertWeight U) (Fintype.card V * n)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) (2 * n * Real.exp (-(cTail * n * q.p)))
      (U.card * dThr n q) where
  weight_nonneg := T.vertWeight_nonneg U
  sum_weight_le := (T.sum_vertWeight_le U).trans (by gcongr)
  prob_le := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ ∀ w, T.degIn x w ≤ dThr n q)]
    refine le_trans (FinDist.probOf_le_of_imp _ fun x _ hx => ?_)
      (negDist_probOf_degIn_gt T H hE Fc q)
    obtain ⟨w, hw⟩ := not_forall.1 hx
    exact ⟨w, not_le.1 hw⟩
  occ_nonneg := by positivity
  occ_le x hx := by
    rw [T.sum_vertWeight_mul_eq U x.1]
    calc ∑ w ∈ U, (T.degIn x.1 w : ℝ) ≤ ∑ _w ∈ U, (dThr n q : ℝ) :=
          Finset.sum_le_sum fun w _ => by exact_mod_cast hx w
      _ = U.card * dThr n q := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **(6) of the notes on the law of copies**, first part: for the stars of a set `U` of at most
`v` host vertices, with `D = ⌈4np⌉`,
`E_B(h) ≤ (2|U|D + 2p v n) ‖h‖² + 4 v n² e^{−c₀ np} ‖h‖∞²`. -/
theorem energy_vertWeight_le {U : Finset W} (hU : U.card ≤ Fintype.card V)
    (h : JVec (negDist T H hE Fc q).Supp A) :
    energy (negDist T H hE Fc q) (T.vertWeight U) h
      ≤ (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n)) * jNormSq h
        + 2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))
          * (negDist T H hE Fc q).infNormSq h :=
  energy_le_of_degreeBound (degreeBound_vertWeight T hE Fc q hU) h

/-- **(6) of the notes on the law of copies**, second part: with `a = 2|U|D + 2p v n` and
`c = 4 v n² e^{−c₀ np}` the constants of `energy_vertWeight_le`,
`‖B h‖² ≤ (a + 1)² ‖h‖² + ((a + 1) c + 2 (v n)² c) ‖h‖∞²`. -/
theorem jNormSq_varOp_vertWeight_mul_le {U : Finset W} (hU : U.card ≤ Fintype.card V)
    (h : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).varOp (T.vertWeight U) * h)
      ≤ (2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1) ^ 2 * jNormSq h
        + ((2 * (U.card * dThr n q) + 2 * q.p * (Fintype.card V * n) + 1)
            * (2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p))))
          + 2 * (Fintype.card V * n) ^ 2
            * (2 * (Fintype.card V * n) * (2 * n * Real.exp (-(cTail * n * q.p)))))
          * (negDist T H hE Fc q).infNormSq h :=
  jNormSq_varOp_mul_le_of_degreeBound (degreeBound_vertWeight T hE Fc q hU) h

end Copies

end Extra

empty_family condDiffs_eq_ordProd degreeBound_vertWeight energy_vertWeight_le
  jNormSq_varOp_vertWeight_mul_le

end QuantumQueryProblems.FourCycle.Subgraph
