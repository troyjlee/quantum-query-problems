import QuantumQueryProblems.FourCycle.Subgraph.Families
import QuantumQueryProblems.FourCycle.Subgraph.TwoSlot

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the smoothed state

Milestone S4 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, second part: the analogue of
Proposition 16′ of the `13/12` plan (milestone Q5, `Quadratic.Smoothing`) for the copies of a
pattern `H` in an abstract host `T`, with (11) at `k = 1` of S3
(`sum_re_jInner_condDiff_resolvent_le`) in place of Q5's `starAvg_block`.

**Notation.** `μ = subCB T H hE q`, `Dᵢ = (negDist T H hE q).condDiff i`. For a set `U` of host
vertices, `B_U = ∑ᵢ vertWeight U i · Dᵢ` is the sum of the stars of `U` and
`F_U = (I + B_U/R)⁻¹` (`vertAvg T hE q R U`) its resolvent. For a copy `C`, `F_C = F_{V(C)}`
(`copyAvg T hE q R C`), with `V(C)` the endpoints of its slots; its weights
`h_C = vertWeight V(C)` lie in `[0, 2]`, and `E_C(g) = energy (negDist T H hE q) h_C g`. For an
admissible family `𝒥` (`AdmFamily`) and vectors `y_C` indexed by copies, the sums of [Ta, §7.1]
are `P₀(y)²` (`famNormSq`), `P₁(y)²` (`famDiffSq`), `P₂(y)²` (`famMixSq`, `Dᵢ` applied first),
`E₀(y)` (`famEnergy`) and `E₁(y)` (`famDiffEnergy`), exactly as in Q5. `N = ‖f‖²`, `I = ‖f‖∞²`.

**Hypotheses.** `StarHyp T hE q w G b d`: for every set `U` of at most `v = |V(H)|` host
vertices, the star weights `vertWeight U` satisfy `InteractionBound` with total weight at most
`w` (one bound for all `U`, not the total itself), event `G`, failure bound `b` and interaction
bound `d` (S2 gives it with `w = v n`, `b = n^{−A}`: `starHyp_of_pow`). Where used:
`1 ≤ n ≤ w`, `R ≥ 1`, `R² ≥ 12` and `(np)² ≤ R³` (so `np ≤ R²`).
The exceptional terms are `c w⁴ b X` with `X ≥ 0` a bound on `‖z_C‖∞²` (`X = I` for the smoothed
state); `w = v n` makes them `c v⁴ n⁴ b X`, the `c n⁴ b X` of Q5 at `v = 4` up to the constant.

## Main results

* **Partial sums of stars.** `vertAvg_anti`: `F_{U'} ⪯ F_U` for `U ⊆ U'`, so `F_C ⪯ F_U` for every
  `U ⊆ V(C)`; `StarHyp.copy`: the hypotheses for the weights `h_C` of a copy.
* **The summed moving rule** (inputs `z_C` with `‖z_C‖∞² ≤ X` for a bound `X ≥ 0`,
  `y_C = F_C z_C`, `B₁` and `B₂` as in Q5):
  `famNormSq_copyAvg_le`, `famEnergy_copyAvg_le`, `famDiffSq_copyAvg_le`
  (`P₁(y)² ≤ 4B₁ + (2p/R) P₀(z)² + 32 w⁴ b X`), `famDiffEnergy_copyAvg_le`
  (`E₁(y) ≤ 2R B₁ + (1/(2R))(P₁(y)²/4 + 2p E₀(y)) + 4 w⁴ b X`) and `famMixSq_copyAvg_le`
  (`P₂(y)² ≤ 4B₂ + (4/R²)(3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(z)²) + 9600 w⁴ b X`).
* **(27′)** `sum_re_jInner_copyAvg_condDiff_le`:
  `∑_𝒥 (⟨Dᵢf, F_C Dᵢf⟩ + ⟨Dⱼf, F_C Dⱼf⟩) ≤ 6nR N + (8 w⁴ b/R²) I`.
* **(26′)** `sum_jNormSq_copyAvg_condDiff_condDiff_le`:
  `∑_𝒥 ‖F_C DⱼDᵢ f‖² ≤ 45 R² N + 11000 w⁴ b I`.
* **Proposition 16′ for copies**, `h_C = F_C f`: `famNormSq_smoothed_le` (`P₀(h)² ≤ n² N`),
  `famEnergy_smoothed_le` (`E₀(h) ≤ (R/4) n² N`), `famDiffSq_smoothed_le`
  (`P₁(h)² ≤ 26 nR N + 520 w⁴ b I`), `famDiffEnergy_smoothed_le`
  (`E₁(h) ≤ 16 nR² N + 200 w⁴ b I`) and `famMixSq_smoothed_le`
  (`P₂(h)² ≤ 2000 R² N + 120000 w⁴ b I`): the constants of Q5 with `n⁴` replaced by `w⁴`.

## Proofs

As in Q5. (27′): `F_C ⪯ F_u` and `F_C ⪯ F_{v(i)}` (`u`, `v(i)` are vertices of `C`), then (11)
at `k = 1` for the single stars `U = {u}` and `U = {v(i)}`, whose weights are the indicators of
the stars (`vertWeight_singleton`): once over `B_u` for the first slots (each occurs at most `n`
times) and once over `B_{v(i)}` for each first slot. (26′): for the first slot `i`, the partial
sum `L` of the stars of `{u, v(i)}`; Lemma 13′ (`jNormSq_resolvent_le_partial`) moves from `F_C`
to `F_L`, (22) for `L` (`sum_jNormSq_resolvent_condDiff_le`) sums over `B_{v(i)}`, (21) and
`F_L ⪯ F_u` give `R⟨Dᵢf, F_u Dᵢf⟩`, and (11) sums over `B_u`. The moving rule sums the
library's Lemma 4.6 (`CondBern.lemma_4_6`), the first-difference energy
(`energy_condDiff_resolvent_le'`) and moving two differences
(`jNormSq_condDiff_condDiff_resolvent_le`, with `i ≠ j` and `h_C(j) ≤ 2`) over the at most `n²`
triples of the family. Unlike Q5, no bound `R ≤ n` is needed: the exceptional term of (11)
carries `1/R²`.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The averages,
the star hypotheses `StarHyp`, the family sums and the smoothing bounds are stated in the namespace
`Extra` for the law with an extra forbidden family `Fc`. The names above are the case `Fc = ∅`, made
by `empty_family` (`Subgraph.ExtraFamily`), with the statements they had before. `starHyp_of_pow`,
which derives the star hypotheses from S2's interaction count, stays with the law of copies.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (energy energy_nonneg InteractionBound
  energy_resolvent_le_re_jInner energy_resolvent_le jNormSq_resolvent_mul_le_re_jInner
  sum_jNormSq_resolvent_condDiff_le jNormSq_resolvent_le_partial energy_condDiff_resolvent_le'
  jNormSq_condDiff_condDiff_resolvent_le)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## Partial sums of stars -/

namespace Extra

section Averages

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The resolvent of a partial sum of stars**, `F_U = (I + B_U/R)⁻¹` for
`B_U = ∑ᵢ vertWeight U i · Dᵢ`, the sum of the stars of the host vertices `U`. -/
noncomputable def vertAvg (R : ℝ) (U : Finset W) :
    Matrix (negDist T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ :=
  resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight U))

/-- **The star average of a copy**, `F_C = F_{V(C)}`, the resolvent of the stars of the endpoints
of the slots of `C`. -/
noncomputable def copyAvg (R : ℝ) (C : T.Copy H) :
    Matrix (negDist T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ :=
  vertAvg T hE Fc q R (T.verts C.1)

/-- **The star hypotheses**: for every set `U` of at most `v` host vertices, the star weights
`vertWeight U` satisfy `InteractionBound` with total weight at most `wmax` (a uniform bound, not
the total itself), event `G`, failure bound `b` and interaction bound `d`. -/
def StarHyp (wmax : ℝ) (G : (ι → Bool) → Prop) [DecidablePred G] (b d : ℝ) : Prop :=
  ∀ U : Finset W, U.card ≤ Fintype.card V →
    InteractionBound (subCB T H hE Fc q) (T.vertWeight U) wmax G b d

variable {T hE Fc q}

/-- **Order of the partial averages**: `F_{U'} ⪯ F_U` for `U ⊆ U'`, since `B_{U'} ⪰ B_U`. -/
theorem vertAvg_anti {R : ℝ} (hR : 0 < R) {U U' : Finset W} (h : U ⊆ U') :
    vertAvg T hE Fc q R U' ≤ vertAvg T hE Fc q R U := by
  unfold vertAvg
  refine resolvent_le_resolvent hR (FinDist.varOp_posSemidef (T.vertWeight_nonneg U)) ?_
  have e : (negDist T H hE Fc q).varOp (T.vertWeight U')
      = (negDist T H hE Fc q).varOp (T.vertWeight U)
        + (negDist T H hE Fc q).varOp (fun j => T.vertWeight U' j - T.vertWeight U j) := by
    unfold FinDist.varOp
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [e]
  exact le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr
    (FinDist.varOp_posSemidef fun j => sub_nonneg.2 (T.vertWeight_mono h j)))

/-- `F_C ⪯ F_U` for every set `U` of vertices of the copy `C`. -/
theorem copyAvg_le_vertAvg {R : ℝ} (hR : 0 < R) (C : T.Copy H) {U : Finset W}
    (hU : U ⊆ T.verts C.1) : copyAvg T hE Fc q R C ≤ vertAvg T hE Fc q R U :=
  vertAvg_anti hR hU

variable {wmax : ℝ} {G : (ι → Bool) → Prop} [DecidablePred G] {b d : ℝ}

/-- **The hypotheses for a copy**: the weights `h_C = vertWeight V(C)`. -/
theorem StarHyp.copy (hS : StarHyp T hE Fc q wmax G b d) (C : T.Copy H) :
    InteractionBound (subCB T H hE Fc q) (T.vertWeight (T.verts C.1)) wmax G b d :=
  hS _ (Host.card_verts_le C.2)

theorem StarHyp.b_nonneg (hS : StarHyp T hE Fc q wmax G b d) : 0 ≤ b :=
  (hS ∅ (by simp)).b_nonneg

end Averages

end Extra

empty_family vertAvg copyAvg StarHyp vertAvg_anti copyAvg_le_vertAvg StarHyp.copy StarHyp.b_nonneg

section Power

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The star hypotheses from S2** (`interactionBound_vertWeight_pow`): with `w = v n`, the good
event `Good` at `y = 2K/p`, the failure bound `n^{−A}` and `d = min(4K/p, v n)`. -/
theorem starHyp_of_pow {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder A n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    StarHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      ((n : ℝ) ^ A)⁻¹ (min (4 * (momentConst H c / q.p)) (Fintype.card V * n)) :=
  fun _ hU => interactionBound_vertWeight_pow T hE q hθ hγ hn hc0 hc1 hp hK A hk hD hU

end Power

/-- A pattern with an edge has at least two vertices. -/
theorem two_le_card_of_edge {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) : 2 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | h a c =>
    have hac : a ≠ c := (SimpleGraph.mem_edgeFinset.1 he).ne
    calc 2 = ({a, c} : Finset V).card := (card_pair hac).symm
      _ ≤ Fintype.card V := card_le_univ _

/-- A pattern with an edge has a vertex, so `n ≤ v n`. -/
theorem le_card_mul_of_edge {H : SimpleGraph V} [DecidableRel H.Adj]
    (hE : H.edgeFinset.Nonempty) : (n : ℝ) ≤ Fintype.card V * n := by
  have h1 : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by have := two_le_card_of_edge hE; omega : 1 ≤ Fintype.card V)
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ## Sums over an admissible family -/

namespace Extra

section FamilySums

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **`P₀(y)²`**: `∑_{(C, i, j) ∈ 𝒥} ‖y_C‖²`, a copy counted once per triple. -/
noncomputable def famNormSq (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ℝ :=
  ∑ t ∈ J.triples, jNormSq (y t.1)

/-- **`P₁(y)²`**: `∑_𝒥 (‖Dᵢ y_C‖² + ‖Dⱼ y_C‖²)`. -/
noncomputable def famDiffSq (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ℝ :=
  ∑ t ∈ J.triples, (jNormSq ((negDist T H hE Fc q).condDiff t.2.1 * y t.1)
    + jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * y t.1))

/-- **`P₂(y)²`**: `∑_𝒥 ‖Dⱼ Dᵢ y_C‖²`, with `Dᵢ` applied first. -/
noncomputable def famMixSq (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ℝ :=
  ∑ t ∈ J.triples,
    jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * y t.1))

/-- **`E₀(y)`**: `∑_𝒥 E_C(y_C)`, with `E_C(g) = ∑ₖ h_C(k) ‖Dₖ g‖²` for `h_C = vertWeight V(C)`. -/
noncomputable def famEnergy (J : AdmFamily T H) (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    ℝ :=
  ∑ t ∈ J.triples, energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1)) (y t.1)

/-- **`E₁(y)`**: `∑_𝒥 (E_C(Dᵢ y_C) + E_C(Dⱼ y_C))`. -/
noncomputable def famDiffEnergy (J : AdmFamily T H)
    (y : T.Copy H → JVec (negDist T H hE Fc q).Supp A) : ℝ :=
  ∑ t ∈ J.triples, (energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
      ((negDist T H hE Fc q).condDiff t.2.1 * y t.1)
    + energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
      ((negDist T H hE Fc q).condDiff t.2.2 * y t.1))

end FamilySums

end Extra

empty_family famNormSq famDiffSq famMixSq famEnergy famDiffEnergy

/-! ## Helpers -/

section Helpers

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Summing a per-triple bound with a constant term, by `|𝒥| ≤ n²`. -/
theorem AdmFamily.sum_le_sum_add (J : AdmFamily T H) {a c : T.Copy H × ι × ι → ℝ} {e : ℝ}
    (he : 0 ≤ e) (h : ∀ t ∈ J.triples, a t ≤ c t + e) :
    ∑ t ∈ J.triples, a t ≤ ∑ t ∈ J.triples, c t + n ^ 2 * e := by
  calc ∑ t ∈ J.triples, a t ≤ ∑ t ∈ J.triples, (c t + e) := sum_le_sum h
    _ = ∑ t ∈ J.triples, c t + J.triples.card * e := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ J.triples, c t + n ^ 2 * e := by
        have : (J.triples.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast J.card_le
        nlinarith

/-- Dropping a denominator `D ≥ 1` and bounding the numerator: `a/D · I ≤ c · Y` for
`0 ≤ a ≤ c` and `0 ≤ I ≤ Y`. -/
theorem div_mul_le_mul' {a c D I Y : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hD : 1 ≤ D)
    (hI : 0 ≤ I) (hIY : I ≤ Y) : a / D * I ≤ c * Y :=
  (mul_le_mul_of_nonneg_right (div_le_self ha hD) hI).trans
    (mul_le_mul hac hIY hI (ha.trans hac))

/-- `n² (w² e) ≤ w⁴ e` for `0 ≤ n ≤ w` and `e ≥ 0`. -/
theorem sq_mul_sq_mul_le {w e : ℝ} (hnw : (n : ℝ) ≤ w) (he : 0 ≤ e) :
    (n : ℝ) ^ 2 * (w ^ 2 * e) ≤ w ^ 4 * e := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ h0 hnw 2
  have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg w) he)
  nlinarith

/-- `np ≤ R²` from `(np)² ≤ R³` and `R ≥ 1`. -/
theorem np_le_sq' {q : Density} {R : ℝ} (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) :
    (n : ℝ) * q.p ≤ R ^ 2 := by
  have h0 : 0 ≤ (n : ℝ) * q.p := mul_nonneg (Nat.cast_nonneg n) q.pos.le
  have h3 : R ^ 3 ≤ (R ^ 2) ^ 2 := by nlinarith
  nlinarith

end Helpers

/-! ## The per-vector estimates for `F_C` -/

namespace Extra

section Bridge

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- `‖F_C g‖² ≤ Re⟨g, F_C g⟩`. -/
theorem jNormSq_copyAvg_le_re (hR : 0 < R) (C : T.Copy H) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (copyAvg T hE Fc q R C * g) ≤ (jInner g (copyAvg T hE Fc q R C * g)).re :=
  jNormSq_resolvent_mul_le_re_jInner (T.vertWeight_nonneg _) hR g

/-- `‖F_U g‖² ≤ Re⟨g, F_U g⟩`, so the quadratic forms of the partial averages are nonnegative. -/
theorem re_jInner_vertAvg_nonneg (hR : 0 < R) (U : Finset W)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    0 ≤ (jInner g (vertAvg T hE Fc q R U * g)).re :=
  (jNormSq_nonneg _).trans (jNormSq_resolvent_mul_le_re_jInner (T.vertWeight_nonneg U) hR g)

/-- Contraction: `‖F_C g‖² ≤ ‖g‖²`. -/
theorem jNormSq_copyAvg_mul_le (hR : 0 < R) (C : T.Copy H) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (copyAvg T hE Fc q R C * g) ≤ jNormSq g :=
  FinDist.jNormSq_resolvent_mul_le hR (T.vertWeight_nonneg _) g

/-- Infinity-norm contraction: `‖F_C g‖∞² ≤ ‖g‖∞²`. -/
theorem infNormSq_copyAvg_mul_le (hR : 0 < R) (C : T.Copy H)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    (negDist T H hE Fc q).infNormSq (copyAvg T hE Fc q R C * g) ≤
        (negDist T H hE Fc q).infNormSq g :=
  FinDist.infNormSq_resolvent_mul_le hR (T.vertWeight_nonneg _) g

/-- **Moving one difference** (the library's Lemma 4.6) for `F_C`. -/
theorem copyAvg_move (hS : StarHyp T hE Fc q wmax G b d) (C : T.Copy H) (i : ι) (hR : 1 ≤ R)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g))
      ≤ 4 * jNormSq (copyAvg T hE Fc q R C * ((negDist T H hE Fc q).condDiff i * g))
        + q.p / R * jNormSq g
        + 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq g := by
  have hI := hS.copy C
  exact (subCB T H hE Fc q).lemma_4_6 _ hI.weight_nonneg hI.sum_weight_le i G hI.prob_le
    (hI.interact_le i) hI.d_nonneg hI.d_le hI.p_mul_d_le hR g

/-- The first-difference energy for `F_C`, `energy_condDiff_resolvent_le'`. -/
theorem energy_condDiff_copyAvg_le (hS : StarHyp T hE Fc q wmax G b d) (hR : 0 < R) (C : T.Copy H)
    (i : ι) (g : JVec (negDist T H hE Fc q).Supp A) :
    energy (negDist T H hE Fc q) (T.vertWeight (T.verts C.1))
        ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g))
      ≤ 2 * R * (jInner ((negDist T H hE Fc q).condDiff i * g)
          (copyAvg T hE Fc q R C * ((negDist T H hE Fc q).condDiff i * g))).re
        + 1 / (2 * R) * (jNormSq ((negDist T H hE Fc q).condDiff i *
            (copyAvg T hE Fc q R C * g)) / 4
          + q.p * energy (negDist T H hE Fc q) (T.vertWeight (T.verts C.1))
              (copyAvg T hE Fc q R C * g)
          + 16 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE Fc q).infNormSq g) :=
  energy_condDiff_resolvent_le' (hS.copy C) hR i g

/-- Moving two differences through `F_C`, `jNormSq_condDiff_condDiff_resolvent_le`. -/
theorem mix_copyAvg_le (hS : StarHyp T hE Fc q wmax G b d) (hR : 0 < R) (hR12 : 12 ≤ R ^ 2)
    (C : T.Copy H) {i j : ι} (hij : i ≠ j) (g : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq ((negDist T H hE Fc q).condDiff j
        * ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g)))
      ≤ 4 * jNormSq (copyAvg T hE Fc q R C
          * ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * g)))
        + 4 / R ^ 2 * (3 * q.p * (energy (negDist T H hE Fc q) (T.vertWeight (T.verts C.1))
              ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g))
            + energy (negDist T H hE Fc q) (T.vertWeight (T.verts C.1))
              ((negDist T H hE Fc q).condDiff j * (copyAvg T hE Fc q R C * g)))
          + 9 * q.p * jNormSq ((negDist T H hE Fc q).condDiff i * (copyAvg T hE Fc q R C * g))
          + 36 * q.p ^ 2
            * energy (negDist T H hE Fc q) (T.vertWeight (T.verts C.1)) (copyAvg T hE Fc q R C * g)
          + 140 * q.p ^ 2 * jNormSq (copyAvg T hE Fc q R C * g)
          + 2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b * (negDist T H hE Fc q).infNormSq g) :=
  jNormSq_condDiff_condDiff_resolvent_le (hS.copy C) hij (T.vertWeight_le_two _ j) hR hR12 g

/-- **(11) at `k = 1` for one star**: `∑_{i ∈ B_u} Re⟨Dᵢf, F_u Dᵢf⟩ ≤ 3R N + (16p² w³ b/R²) I`,
with `F_u = F_{{u}}`. -/
theorem sum_star_re_jInner_le (hS : StarHyp T hE Fc q wmax G b d) (hR : 1 ≤ R) (u : W)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ i ∈ T.star u, (jInner ((negDist T H hE Fc q).condDiff i * f)
        (vertAvg T hE Fc q R {u} * ((negDist T H hE Fc q).condDiff i * f))).re
      ≤ 3 * R * jNormSq f
        + 16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f := by
  have h := sum_re_jInner_condDiff_resolvent_le
    (hS {u} (by have := two_le_card_of_edge hE; rw [card_singleton]; omega)) hR f
  simp only [vertWeight_singleton, ite_mul, one_mul, zero_mul] at h
  rw [← sum_filter, filter_mem_eq_inter, univ_inter] at h
  exact h

/-- (22) for a partial sum of stars. -/
theorem sum_jNormSq_vertAvg_condDiff_le (hS : StarHyp T hE Fc q wmax G b d) (hR : 1 ≤ R)
    {U : Finset W} (hU : U.card ≤ Fintype.card V) (g : JVec (negDist T H hE Fc q).Supp A) :
    ∑ k, T.vertWeight U k * jNormSq (vertAvg T hE Fc q R U * ((negDist T H hE Fc q).condDiff k * g))
      ≤ 3 * energy (negDist T H hE Fc q) (T.vertWeight U) (vertAvg T hE Fc q R U * g)
        + 32 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq g :=
  sum_jNormSq_resolvent_condDiff_le (hS U hU) hR g

/-- Lemma 13′ for `F_C` and a partial sum of its stars. -/
theorem jNormSq_copyAvg_le_vertAvg (hS : StarHyp T hE Fc q wmax G b d) (hR : 1 ≤ R) (C : T.Copy H)
    {U : Finset W} (hU : U ⊆ T.verts C.1) (v : JVec (negDist T H hE Fc q).Supp A) :
    jNormSq (copyAvg T hE Fc q R C * v)
      ≤ 5 * jNormSq (vertAvg T hE Fc q R U * v)
        + 4 * q.p * wmax ^ 2 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq v :=
  jNormSq_resolvent_le_partial (hS.copy C) (T.vertWeight_nonneg U)
    (fun k => T.vertWeight_mono hU k) hR v

/-- (21) for a partial sum of stars: `E_U(F_U g) ≤ R⟨g, F_U g⟩`. -/
theorem energy_vertAvg_le (hR : 0 < R) (U : Finset W) (g : JVec (negDist T H hE Fc q).Supp A) :
    energy (negDist T H hE Fc q) (T.vertWeight U) (vertAvg T hE Fc q R U * g)
      ≤ R * (jInner g (vertAvg T hE Fc q R U * g)).re :=
  energy_resolvent_le_re_jInner (T.vertWeight_nonneg U) hR g

end Bridge

/-! ## The summed moving rule -/

section Moving

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- **The moving rule, order zero**: `P₀(F z)² ≤ P₀(z)²`. -/
theorem famNormSq_copyAvg_le (hR : 0 < R) (J : AdmFamily T H)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (fun C => copyAvg T hE Fc q R C * z C) ≤ famNormSq hE Fc q J z :=
  sum_le_sum fun t _ => jNormSq_copyAvg_mul_le hR t.1 (z t.1)

/-- **The moving rule, energy of order zero**: `E₀(F z) ≤ (R/4) P₀(z)²`. -/
theorem famEnergy_copyAvg_le (hR : 0 < R) (J : AdmFamily T H)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) :
    famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * z C) ≤ R / 4 * famNormSq hE Fc q J z := by
  unfold famEnergy famNormSq
  rw [mul_sum]
  exact sum_le_sum fun t _ => energy_resolvent_le (T.vertWeight_nonneg _) hR (z t.1)

/-- **The moving rule, first differences.** Under `StarHyp` with `n ≤ w`, for `R ≥ 1`, inputs
`z_C` with `‖z_C‖∞² ≤ X` for a bound `X ≥ 0`, and `y_C = F_C z_C`,
`P₁(y)² ≤ 4 ∑_𝒥 (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩) + (2p/R) P₀(z)² + 32 w⁴ b X`. -/
theorem famDiffSq_copyAvg_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (J : AdmFamily T H) (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) {X : ℝ}
    (hX0 : 0 ≤ X) (hX : ∀ C, (negDist T H hE Fc q).infNormSq (z C) ≤ X) :
    famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
      ≤ 4 * ∑ t ∈ J.triples, ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * z t.1))).re)
        + 2 * q.p / R * famNormSq hE Fc q J z + 32 * wmax ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hK : 0 ≤ wmax ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  have hexc : ∀ C, 64 * q.p ^ 2 * wmax ^ 2 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq (z C)
      ≤ 16 * wmax ^ 2 * b * X := fun C =>
    div_mul_le_mul' (by positivity) (by nlinarith) hR2 ((negDist T H hE Fc q).infNormSq_nonneg _)
      (hX C)
  have key : ∀ t ∈ J.triples,
      jNormSq ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
        + jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1))
      ≤ (4 * ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * z t.1))).re)
        + 2 * q.p / R * jNormSq (z t.1)) + wmax ^ 2 * (32 * b * X) := by
    intro t _
    have hi := copyAvg_move hS t.1 t.2.1 hR (z t.1)
    have hj := copyAvg_move hS t.1 t.2.2 hR (z t.1)
    have hi' := jNormSq_copyAvg_le_re hR0 t.1 ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
    have hj' := jNormSq_copyAvg_le_re hR0 t.1 ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
    have he := hexc t.1
    have e : q.p / R * jNormSq (z t.1) + q.p / R * jNormSq (z t.1)
        = 2 * q.p / R * jNormSq (z t.1) := by ring
    have e2 : wmax ^ 2 * (32 * b * X) = 2 * (16 * wmax ^ 2 * b * X) := by ring
    linarith
  have hsum := J.sum_le_sum_add (by positivity) key
  have hw4 := sq_mul_sq_mul_le hnw (by positivity : 0 ≤ 32 * b * X)
  refine hsum.trans ?_
  unfold famNormSq
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith

/-- **The moving rule, energy of first differences.** Under `StarHyp` with `n ≤ w`, for `R ≥ 1`,
inputs `z_C` with `‖z_C‖∞² ≤ X` for a bound `X ≥ 0`, and `y_C = F_C z_C`,
`E₁(y) ≤ 2R ∑_𝒥 (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩) + (1/(2R)) (P₁(y)²/4 + 2p E₀(y))
+ 4 w⁴ b X`. -/
theorem famDiffEnergy_copyAvg_le (hS : StarHyp T hE Fc q wmax G b d) (hnw : (n : ℝ) ≤ wmax)
    (hR : 1 ≤ R) (J : AdmFamily T H) (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) {X : ℝ}
    (hX0 : 0 ≤ X) (hX : ∀ C, (negDist T H hE Fc q).infNormSq (z C) ≤ X) :
    famDiffEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
      ≤ 2 * R * ∑ t ∈ J.triples, ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * z t.1))).re)
        + 1 / (2 * R) * (famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * z C) / 4
          + 2 * q.p * famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * z C))
        + 4 * wmax ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hK : 0 ≤ wmax ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  have hexc : ∀ C, 1 / (2 * R) * (16 * q.p ^ 2 * wmax ^ 2 * b
      * (negDist T H hE Fc q).infNormSq (z C)) ≤ 2 * wmax ^ 2 * b * X := fun C => by
    have hI0 := (negDist T H hE Fc q).infNormSq_nonneg (z C)
    have hhalf : 1 / (2 * R) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hE0 : 0 ≤ 16 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C) :=
      mul_nonneg (by positivity) hI0
    have hEb : 16 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C)
        ≤ 4 * wmax ^ 2 * b * X := by
      have := mul_le_mul_of_nonneg_left (hX C) hK
      have := mul_le_mul_of_nonneg_right hpp (mul_nonneg hK hI0)
      nlinarith
    calc 1 / (2 * R) * (16 * q.p ^ 2 * wmax ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C))
        ≤ 1 / 2 * (4 * wmax ^ 2 * b * X) := mul_le_mul hhalf hEb hE0 (by norm_num)
      _ = 2 * wmax ^ 2 * b * X := by ring
  have key : ∀ t ∈ J.triples,
      energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
          ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
        + energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
          ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1))
      ≤ (2 * R * ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * z t.1))).re
          + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * z t.1)
            (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * z t.1))).re)
        + 1 / (2 * R) / 4
          * (jNormSq ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
            + jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
        + 1 / (2 * R) * (2 * q.p)
          * energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
            (copyAvg T hE Fc q R t.1 * z t.1))
        + wmax ^ 2 * (4 * b * X) := by
    intro t _
    have hi := energy_condDiff_copyAvg_le hS hR0 t.1 t.2.1 (z t.1)
    have hj := energy_condDiff_copyAvg_le hS hR0 t.1 t.2.2 (z t.1)
    have he := hexc t.1
    have e2 : wmax ^ 2 * (4 * b * X) = 2 * (2 * wmax ^ 2 * b * X) := by ring
    linarith
  have hsum := J.sum_le_sum_add (by positivity) key
  have hw4 := sq_mul_sq_mul_le hnw (by positivity : 0 ≤ 4 * b * X)
  refine hsum.trans ?_
  simp only [famDiffSq, famEnergy, sum_add_distrib, ← mul_sum]
  nlinarith

/-- **The moving rule, mixed differences.** Under `StarHyp` with `1 ≤ n ≤ w`, for `R ≥ 1`,
`R² ≥ 12`, inputs `z_C` with `‖z_C‖∞² ≤ X` for a bound `X ≥ 0`, and `y_C = F_C z_C`,
`P₂(y)² ≤ 4 ∑_𝒥 ‖F_C DⱼDᵢ z_C‖² + (4/R²) (3p E₁(y) + 9p P₁(y)² + 36p² E₀(y) + 140p² P₀(z)²)
+ 9600 w⁴ b X`. -/
theorem famMixSq_copyAvg_le (hS : StarHyp T hE Fc q wmax G b d) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (J : AdmFamily T H)
    (z : T.Copy H → JVec (negDist T H hE Fc q).Supp A) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ C, (negDist T H hE Fc q).infNormSq (z C) ≤ X) :
    famMixSq hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
      ≤ 4 * ∑ t ∈ J.triples, jNormSq (copyAvg T hE Fc q R t.1
            * ((negDist T H hE Fc q).condDiff t.2.2 *
                ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)))
        + 4 / R ^ 2 * (3 * q.p * famDiffEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
          + 9 * q.p * famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
          + 36 * q.p ^ 2 * famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * z C)
          + 140 * q.p ^ 2 * famNormSq hE Fc q J z)
        + 9600 * wmax ^ 4 * b * X := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hw1 : 1 ≤ wmax := hn.trans hnw
  have hexc : ∀ C, 4 / R ^ 2 * (2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b
      * (negDist T H hE Fc q).infNormSq (z C)) ≤ 9600 * wmax ^ 2 * b * X := fun C => by
    have hI0 := (negDist T H hE Fc q).infNormSq_nonneg (z C)
    have h4 : 4 / R ^ 2 ≤ 4 := div_le_self (by norm_num) hR2
    have hw5 : (wmax + 1) ^ 2 ≤ 4 * wmax ^ 2 := by nlinarith
    have hE0 : 0 ≤ 2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C) :=
      by positivity
    have hEb : 2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C)
        ≤ 2400 * wmax ^ 2 * b * X := by
      calc 2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b * (negDist T H hE Fc q).infNormSq (z C)
          ≤ 2400 * (1 / 4) * (4 * wmax ^ 2) * b * X := by gcongr; exact hX C
        _ = 2400 * wmax ^ 2 * b * X := by ring
    calc 4 / R ^ 2 * (2400 * q.p ^ 2 * (wmax + 1) ^ 2 * b
          * (negDist T H hE Fc q).infNormSq (z C))
        ≤ 4 * (2400 * wmax ^ 2 * b * X) := mul_le_mul h4 hEb hE0 (by norm_num)
      _ = 9600 * wmax ^ 2 * b * X := by ring
  have key : ∀ t ∈ J.triples,
      jNormSq ((negDist T H hE Fc q).condDiff t.2.2
          * ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1)))
      ≤ (4 * jNormSq (copyAvg T hE Fc q R t.1
            * ((negDist T H hE Fc q).condDiff t.2.2 *
                ((negDist T H hE Fc q).condDiff t.2.1 * z t.1)))
        + 4 / R ^ 2 * (3 * q.p * (energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
            + energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
          + 9 * q.p * (jNormSq ((negDist T H hE Fc q).condDiff t.2.1 *
              (copyAvg T hE Fc q R t.1 * z t.1))
            + jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
          + 36 * q.p ^ 2 * energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
            (copyAvg T hE Fc q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (z t.1)))
        + wmax ^ 2 * (9600 * b * X) := by
    intro t ht
    have hm := mix_copyAvg_le hS hR0 hR12 t.1 (J.fst_ne_snd t ht) (z t.1)
    have he := hexc t.1
    have hPj := jNormSq_nonneg ((negDist T H hE Fc q).condDiff t.2.2 *
        (copyAvg T hE Fc q R t.1 * z t.1))
    have hc := jNormSq_copyAvg_mul_le hR0 t.1 (z t.1)
    have hmono : 4 / R ^ 2 * (3 * q.p * (energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
            + energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
          + 9 * q.p * jNormSq ((negDist T H hE Fc q).condDiff t.2.1 *
              (copyAvg T hE Fc q R t.1 * z t.1))
          + 36 * q.p ^ 2 * energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
            (copyAvg T hE Fc q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (copyAvg T hE Fc q R t.1 * z t.1))
        ≤ 4 / R ^ 2 * (3 * q.p * (energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.1 * (copyAvg T hE Fc q R t.1 * z t.1))
            + energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
              ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
          + 9 * q.p * (jNormSq ((negDist T H hE Fc q).condDiff t.2.1 *
              (copyAvg T hE Fc q R t.1 * z t.1))
            + jNormSq ((negDist T H hE Fc q).condDiff t.2.2 * (copyAvg T hE Fc q R t.1 * z t.1)))
          + 36 * q.p ^ 2 * energy (negDist T H hE Fc q) (T.vertWeight (T.verts t.1.1))
            (copyAvg T hE Fc q R t.1 * z t.1)
          + 140 * q.p ^ 2 * jNormSq (z t.1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg hp.le hPj, mul_le_mul_of_nonneg_left hc (sq_nonneg q.p)]
    have e2 : wmax ^ 2 * (9600 * b * X) = 9600 * wmax ^ 2 * b * X := by ring
    linarith
  have hsum := J.sum_le_sum_add (by positivity) key
  have hw4 := sq_mul_sq_mul_le hnw (by positivity : 0 ≤ 9600 * b * X)
  refine hsum.trans ?_
  simp only [famDiffEnergy, famDiffSq, famEnergy, famNormSq, sum_add_distrib, ← mul_sum]
  nlinarith

end Moving

/-! ## Joint smoothing before commuting ([Ta, Lemma 15]) -/

section Smoothing

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- **(27′), quadratic forms.** Under `StarHyp` with `n ≤ w` and for `R ≥ 1`,
`∑_𝒥 (⟨Dᵢf, F_C Dᵢf⟩ + ⟨Dⱼf, F_C Dⱼf⟩) ≤ 6nR ‖f‖² + (8 w⁴ b/R²) ‖f‖∞²`: `F_C ⪯ F_u`,
`F_C ⪯ F_{v(i)}`, then (11) at `k = 1` once over `B_u` (each first slot occurs at most `n` times)
and once over `B_{v(i)}` for each first slot. -/
theorem sum_re_jInner_copyAvg_condDiff_le (hS : StarHyp T hE Fc q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ t ∈ J.triples, ((jInner ((negDist T H hE Fc q).condDiff t.2.1 * f)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * f))).re
        + (jInner ((negDist T H hE Fc q).condDiff t.2.2 * f)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * f))).re)
      ≤ 6 * n * R * jNormSq f + 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hw0 : 0 ≤ wmax := (Nat.cast_nonneg n).trans hnw
  have hI0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 3 * R * jNormSq f
      + 16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have blk : ∀ u, ∑ i ∈ T.star u, (jInner ((negDist T H hE Fc q).condDiff i * f)
      (vertAvg T hE Fc q R {u} * ((negDist T H hE Fc q).condDiff i * f))).re ≤ Y := fun u =>
    hY ▸ sum_star_re_jInner_le (A := A) hS hR u f
  rw [sum_add_distrib]
  have hA : ∑ t ∈ J.triples, (jInner ((negDist T H hE Fc q).condDiff t.2.1 * f)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.1 * f))).re ≤ n * Y := by
    calc _ ≤ ∑ t ∈ J.triples, (jInner ((negDist T H hE Fc q).condDiff t.2.1 * f)
            (vertAvg T hE Fc q R {J.u} * ((negDist T H hE Fc q).condDiff t.2.1 * f))).re :=
          sum_le_sum fun t ht => jInner_le_of_le
            (copyAvg_le_vertAvg hR0 t.1 (singleton_subset_iff.2 (J.u_mem_verts ht))) _
      _ ≤ n * ∑ i ∈ T.star J.u, (jInner ((negDist T H hE Fc q).condDiff i * f)
            (vertAvg T hE Fc q R {J.u} * ((negDist T H hE Fc q).condDiff i * f))).re :=
          J.sum_fst_le (fun i => (jInner ((negDist T H hE Fc q).condDiff i * f)
            (vertAvg T hE Fc q R {J.u} * ((negDist T H hE Fc q).condDiff i * f))).re)
            fun i _ => re_jInner_vertAvg_nonneg hR0 _ _
      _ ≤ n * Y := mul_le_mul_of_nonneg_left (blk J.u) (Nat.cast_nonneg n)
  have hB : ∑ t ∈ J.triples, (jInner ((negDist T H hE Fc q).condDiff t.2.2 * f)
          (copyAvg T hE Fc q R t.1 * ((negDist T H hE Fc q).condDiff t.2.2 * f))).re ≤ n * Y := by
    calc _ ≤ ∑ t ∈ J.triples, (jInner ((negDist T H hE Fc q).condDiff t.2.2 * f)
            (vertAvg T hE Fc q R {J.v t.2.1} * ((negDist T H hE Fc q).condDiff t.2.2 * f))).re :=
          sum_le_sum fun t ht => jInner_le_of_le
            (copyAvg_le_vertAvg hR0 t.1 (singleton_subset_iff.2 (J.v_mem_verts ht))) _
      _ ≤ ∑ i ∈ T.star J.u, ∑ j ∈ T.star (J.v i), (jInner ((negDist T H hE Fc q).condDiff j * f)
            (vertAvg T hE Fc q R {J.v i} * ((negDist T H hE Fc q).condDiff j * f))).re :=
          J.sum_le_sum_star (fun i j => (jInner ((negDist T H hE Fc q).condDiff j * f)
            (vertAvg T hE Fc q R {J.v i} * ((negDist T H hE Fc q).condDiff j * f))).re)
            fun i _ _ _ => re_jInner_vertAvg_nonneg hR0 _ _
      _ ≤ ∑ _i ∈ T.star J.u, Y := sum_le_sum fun i _ => blk (J.v i)
      _ = (T.star J.u).card * Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * Y := mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_star J.u) hY0
  have hc : 2 * ((n : ℝ)
        * (16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f))
      ≤ 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f := by
    have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
    have h1 : (n : ℝ) * (16 * q.p ^ 2 * wmax ^ 3 * b) ≤ 4 * wmax ^ 4 * b := by
      have a := mul_le_mul_of_nonneg_right hpp (by positivity : (0 : ℝ) ≤ 16 * wmax ^ 3 * b)
      have c := mul_le_mul_of_nonneg_right hnw (by positivity : (0 : ℝ) ≤ 4 * wmax ^ 3 * b)
      have e : (n : ℝ) * (16 * q.p ^ 2 * wmax ^ 3 * b) = n * (q.p ^ 2 * (16 * wmax ^ 3 * b)) := by
        ring
      rw [e]
      calc (n : ℝ) * (q.p ^ 2 * (16 * wmax ^ 3 * b)) ≤ n * (1 / 4 * (16 * wmax ^ 3 * b)) :=
            mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)
        _ = n * (4 * wmax ^ 3 * b) := by ring
        _ ≤ wmax * (4 * wmax ^ 3 * b) := c
        _ = 4 * wmax ^ 4 * b := by ring
    have e : 2 * ((n : ℝ)
          * (16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f))
        = 2 * ((n : ℝ) * (16 * q.p ^ 2 * wmax ^ 3 * b)) / R ^ 2
          * (negDist T H hE Fc q).infNormSq f := by
      ring
    have e' : 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f
        = 2 * (4 * wmax ^ 4 * b) / R ^ 2 * (negDist T H hE Fc q).infNormSq f := by ring
    rw [e, e']
    gcongr
  have e1 : (n : ℝ) * Y = 3 * n * R * jNormSq f
      + n * (16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f) := by
    rw [hY]
    ring
  linarith

/-- **(26′)**: under `StarHyp` with `1 ≤ n ≤ w` and for `R ≥ 1`,
`∑_𝒥 ‖F_C DⱼDᵢ f‖² ≤ 45 R² ‖f‖² + 11000 w⁴ b ‖f‖∞²`. For the first slot `i`, `L` is the partial
sum of the stars of `{u, v(i)}`: Lemma 13′ moves from `F_C` to `F_L`, (22) for `L` sums over
`B_{v(i)}`, `E_L(F_L g) ≤ R⟨g, F_L g⟩ ≤ R⟨g, F_u g⟩`, and (11) sums over `B_u`. -/
theorem sum_jNormSq_copyAvg_condDiff_condDiff_le (hS : StarHyp T hE Fc q wmax G b d)
    (hn : 1 ≤ (n : ℝ)) (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ t ∈ J.triples, jNormSq (copyAvg T hE Fc q R t.1
        * ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * f)))
      ≤ 45 * R ^ 2 * jNormSq f + 11000 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hpp : q.p ^ 2 ≤ 1 / 4 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hw1 : 1 ≤ wmax := hn.trans hnw
  have hw0 : 0 ≤ wmax := by linarith
  have hX0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hbX : 0 ≤ b * (negDist T H hE Fc q).infNormSq f := mul_nonneg hb0 hX0
  have hV2 : 2 ≤ Fintype.card V := two_le_card_of_edge hE
  -- the vertex set of the first slot `i`
  set U : ι → Finset W := fun i => {J.u, J.v i} with hUdef
  have hU : ∀ i, (U i).card ≤ Fintype.card V := fun i => card_le_two.trans hV2
  -- Lemma 13′, triple by triple
  have s1 : ∀ t ∈ J.triples, jNormSq (copyAvg T hE Fc q R t.1
        * ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * f)))
      ≤ 5 * jNormSq (vertAvg T hE Fc q R (U t.2.1)
          * ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * f)))
        + wmax ^ 2 * (32 * b * (negDist T H hE Fc q).infNormSq f) := by
    intro t ht
    have hsub : U t.2.1 ⊆ T.verts t.1.1 := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact J.u_mem_verts ht
      · rw [mem_singleton.mp hw]
        exact J.v_mem_verts ht
    have h := jNormSq_copyAvg_le_vertAvg hS hR t.1 hsub
      ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * f))
    have hI : (negDist T H hE Fc q).infNormSq
        ((negDist T H hE Fc q).condDiff t.2.2 * ((negDist T H hE Fc q).condDiff t.2.1 * f))
        ≤ 16 * (negDist T H hE Fc q).infNormSq f := by
      have a1 := (negDist T H hE Fc q).infNormSq_condDiff_mul_le t.2.2
        ((negDist T H hE Fc q).condDiff t.2.1 * f)
      have a2 := (negDist T H hE Fc q).infNormSq_condDiff_mul_le t.2.1 f
      linarith
    have hexc := div_mul_le_mul' (a := 4 * q.p * wmax ^ 2 * b) (c := 2 * wmax ^ 2 * b)
      (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hp2 (mul_nonneg (sq_nonneg wmax) hb0)])
      hR2 ((negDist T H hE Fc q).infNormSq_nonneg _) hI
    have e : 2 * wmax ^ 2 * b * (16 * (negDist T H hE Fc q).infNormSq f)
        = wmax ^ 2 * (32 * b * (negDist T H hE Fc q).infNormSq f) := by ring
    linarith
  -- the second slots of one first slot: (22) for `L`, then (21) and `F_L ⪯ F_u`
  have s3 : ∀ i ∈ T.star J.u, ∑ j ∈ T.star (J.v i), jNormSq (vertAvg T hE Fc q R (U i)
        * ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * f)))
      ≤ 3 * R * (jInner ((negDist T H hE Fc q).condDiff i * f)
          (vertAvg T hE Fc q R {J.u} * ((negDist T H hE Fc q).condDiff i * f))).re
        + 32 * wmax ^ 3 * b * (negDist T H hE Fc q).infNormSq f := by
    intro i _
    have a1 : ∑ j ∈ T.star (J.v i), jNormSq (vertAvg T hE Fc q R (U i)
          * ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * f)))
        ≤ ∑ k, T.vertWeight (U i) k * jNormSq (vertAvg T hE Fc q R (U i)
          * ((negDist T H hE Fc q).condDiff k * ((negDist T H hE Fc q).condDiff i * f))) := by
      calc _ ≤ ∑ j ∈ T.star (J.v i), T.vertWeight (U i) j * jNormSq (vertAvg T hE Fc q R (U i)
            * ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * f))) :=
            sum_le_sum fun j hj => le_mul_of_one_le_left (jNormSq_nonneg _)
              (T.one_le_vertWeight (mem_insert_of_mem (mem_singleton_self _)) hj)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun k =>
            mul_nonneg (T.vertWeight_nonneg _ k) (jNormSq_nonneg _)
    have a2 := sum_jNormSq_vertAvg_condDiff_le hS hR (hU i) ((negDist T H hE Fc q).condDiff i * f)
    have a3 := energy_vertAvg_le hR0 (U i) ((negDist T H hE Fc q).condDiff i * f)
    have a4 := jInner_le_of_le (vertAvg_anti (T := T) (hE := hE) (q := q) hR0
      (singleton_subset_iff.2 (mem_insert_self J.u {J.v i}))) ((negDist T H hE Fc q).condDiff i * f)
    have a5 := (negDist T H hE Fc q).infNormSq_condDiff_mul_le i f
    have hc3 := mul_le_mul_of_nonneg_right hpp (mul_nonneg (pow_nonneg hw0 3) hb0)
    have hexc := div_mul_le_mul' (a := 32 * q.p ^ 2 * wmax ^ 3 * b)
      (c := 8 * wmax ^ 3 * b) (by positivity) (by nlinarith [hc3]) hR2
      ((negDist T H hE Fc q).infNormSq_nonneg _) a5
    have a6 := mul_le_mul_of_nonneg_left a4 hR0.le
    linarith
  have s4 := sum_star_re_jInner_le hS hR J.u f
  have c1 := J.sum_le_sum_add (by positivity) s1
  have c2 := J.sum_le_sum_star (fun i j => jNormSq (vertAvg T hE Fc q R (U i)
    * ((negDist T H hE Fc q).condDiff j * ((negDist T H hE Fc q).condDiff i * f))))
    fun _ _ _ _ => jNormSq_nonneg _
  have c3 := sum_le_sum s3
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at c3
  rw [← mul_sum] at c1
  have c4 := mul_le_mul_of_nonneg_left s4 (by positivity : (0 : ℝ) ≤ 3 * R)
  have hcard : ((T.star J.u).card : ℝ) ≤ n := by exact_mod_cast T.card_star J.u
  have c5 : ((T.star J.u).card : ℝ) * (32 * wmax ^ 3 * b * (negDist T H hE Fc q).infNormSq f)
      ≤ 32 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
    have := mul_le_mul_of_nonneg_right (hcard.trans hnw)
      (by positivity : (0 : ℝ) ≤ 32 * wmax ^ 3 * b * (negDist T H hE Fc q).infNormSq f)
    nlinarith
  have c6 := sq_mul_sq_mul_le hnw (by positivity : 0 ≤ 32 * b * (negDist T H hE Fc q).infNormSq f)
  have c7 : 3 * R * (16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f)
      ≤ 12 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
    have e : 3 * R * (16 * q.p ^ 2 * wmax ^ 3 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f)
        = 48 * q.p ^ 2 * wmax ^ 3 * b / R * (negDist T H hE Fc q).infNormSq f := by
      field_simp
      ring
    rw [e]
    have hw34 : wmax ^ 3 ≤ wmax ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
    have a1 := mul_le_mul_of_nonneg_right hpp (mul_nonneg (pow_nonneg hw0 3) hb0)
    have a2 := mul_le_mul_of_nonneg_right hw34 hb0
    refine div_mul_le_mul' (by positivity) ?_ hR hX0 le_rfl
    nlinarith
  have c8 : 0 ≤ wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f) := by positivity
  have c9 : 3 * R * (3 * R * jNormSq f) = 9 * R ^ 2 * jNormSq f := by ring
  nlinarith

end Smoothing

/-! ## The smoothed state (Proposition 16′ for copies) -/

section Smoothed

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G : (ι → Bool) → Prop}
  [DecidablePred G] {b d R : ℝ}

/-- `P₀(f)² = |𝒥| ‖f‖² ≤ n² ‖f‖²` for the constant input. -/
theorem famNormSq_const_le (J : AdmFamily T H) (f : JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (fun _ => f) ≤ n ^ 2 * jNormSq f := by
  simp only [famNormSq, sum_const, nsmul_eq_mul]
  have : (J.triples.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast J.card_le
  exact mul_le_mul_of_nonneg_right this (jNormSq_nonneg f)

/-- **Mass**: `P₀(h)² ≤ n² ‖f‖²` for the smoothed state `h_C = F_C f`. -/
theorem famNormSq_smoothed_le (hR : 0 < R) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famNormSq hE Fc q J (fun C => copyAvg T hE Fc q R C * f) ≤ n ^ 2 * jNormSq f :=
  (famNormSq_copyAvg_le hR J fun _ => f).trans (famNormSq_const_le J f)

/-- **The energy of the smoothed state**: `E₀(h) ≤ (R/4) n² ‖f‖²`. -/
theorem famEnergy_smoothed_le (hR : 0 < R) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * f) ≤ R / 4 * n ^ 2 * jNormSq f := by
  have h := (famEnergy_copyAvg_le hR J fun _ => f).trans
    (mul_le_mul_of_nonneg_left (famNormSq_const_le J f) (by positivity : (0 : ℝ) ≤ R / 4))
  linarith

/-- **The first differences of the smoothed state**: under `StarHyp` with `n ≤ w`, `R ≥ 1`
and `(np)² ≤ R³`, `P₁(h)² ≤ 26 nR ‖f‖² + 520 w⁴ b ‖f‖∞²`. -/
theorem famDiffSq_smoothed_le (hS : StarHyp T hE Fc q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
      ≤ 26 * n * R * jNormSq f + 520 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hX0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hr := famDiffSq_copyAvg_le hS hnw hR J (fun _ => f) hX0 fun _ => le_rfl
  beta_reduce at hr
  have h27 := sum_re_jInner_copyAvg_condDiff_le hS hnw hR J f
  have hnpR := np_le_sq' hR hnp
  have e1 : 2 * q.p / R * famNormSq hE Fc q J (fun _ => f) ≤ 2 * q.p / R * (n ^ 2 * jNormSq f) :=
    mul_le_mul_of_nonneg_left (famNormSq_const_le J f) (by positivity)
  have e2 : 2 * q.p / R * (n ^ 2 * jNormSq f) ≤ 2 * n * R * jNormSq f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    have := mul_le_mul_of_nonneg_left hnpR
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * n) hN0)
    linarith
  have e3 : 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f
      ≤ 8 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f :=
    div_mul_le_mul' (by positivity) le_rfl hR2 hX0 le_rfl
  have e4 : 0 ≤ wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by positivity
  linarith

/-- **The first-difference energy of the smoothed state**: under `StarHyp` with `n ≤ w`,
`R ≥ 1` and `(np)² ≤ R³`, `E₁(h) ≤ 16 nR² ‖f‖² + 200 w⁴ b ‖f‖∞²`. -/
theorem famDiffEnergy_smoothed_le (hS : StarHyp T hE Fc q wmax G b d)
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3) (J : AdmFamily T H)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    famDiffEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
      ≤ 16 * n * R ^ 2 * jNormSq f + 200 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hX0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hbX : 0 ≤ b * (negDist T H hE Fc q).infNormSq f := mul_nonneg hb0 hX0
  have hr := famDiffEnergy_copyAvg_le hS hnw hR J (fun _ => f) hX0 fun _ => le_rfl
  beta_reduce at hr
  have h27 := sum_re_jInner_copyAvg_condDiff_le hS hnw hR J f
  have hP1 := famDiffSq_smoothed_le hS hnw hR hnp J f
  have hE0 := famEnergy_smoothed_le (hE := hE) hR0 J f
  have hnpR := np_le_sq' hR hnp
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hw4 : 0 ≤ wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f) := by positivity
  -- the first part: `2R B₁`
  have e1 := mul_le_mul_of_nonneg_left h27 (by positivity : (0 : ℝ) ≤ 2 * R)
  have e1' : 2 * R * (6 * n * R * jNormSq f
        + 8 * wmax ^ 4 * b / R ^ 2 * (negDist T H hE Fc q).infNormSq f)
      = 12 * R ^ 2 * (n * jNormSq f) + 16 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) / R
      := by
    field_simp
    ring
  have e1'' : 16 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) / R
      ≤ 16 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) :=
    div_le_self (by positivity) hR
  -- the second part: `(1/(2R)) (P₁²/4 + 2p E₀)`
  have e2 : 1 / (2 * R) * (famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * f) / 4
        + 2 * q.p * famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * f))
      ≤ 1 / (2 * R) * ((26 * n * R * jNormSq f
          + 520 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) / 4
        + 2 * q.p * (R / 4 * n ^ 2 * jNormSq f)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hE0 (by positivity : (0 : ℝ) ≤ 2 * q.p)
    linarith
  have e3 : 1 / (2 * R) * ((26 * n * R * jNormSq f
          + 520 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f) / 4
        + 2 * q.p * (R / 4 * n ^ 2 * jNormSq f))
      = 13 / 4 * (n * jNormSq f) + 65 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) / R
        + 1 / 4 * ((n * q.p) * (n * jNormSq f)) := by
    field_simp
    ring
  have e4 : 65 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) / R
      ≤ 65 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) :=
    div_le_self (by positivity) hR
  have hnN : 0 ≤ (n : ℝ) * jNormSq f := mul_nonneg (Nat.cast_nonneg n) hN0
  have e5 := mul_le_mul_of_nonneg_right hR2 hnN
  have e6 := mul_le_mul_of_nonneg_right hnpR hnN
  have e7 : 0 ≤ R ^ 2 * (n * jNormSq f) := mul_nonneg (by positivity) hnN
  have e8 : 4 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f
      = 4 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) := by ring
  have e9 : 200 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f
      = 200 * (wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f)) := by ring
  have e10 : 16 * n * R ^ 2 * jNormSq f = 16 * (R ^ 2 * (n * jNormSq f)) := by ring
  linarith

/-- **The mixed differences of the smoothed state**: under `StarHyp` with `1 ≤ n ≤ w`, `R ≥ 1`,
`R² ≥ 12` and `(np)² ≤ R³`, `P₂(h)² ≤ 2000 R² ‖f‖² + 120000 w⁴ b ‖f‖∞²`. -/
theorem famMixSq_smoothed_le (hS : StarHyp T hE Fc q wmax G b d) (hn : 1 ≤ (n : ℝ))
    (hnw : (n : ℝ) ≤ wmax) (hR : 1 ≤ R) (hR12 : 12 ≤ R ^ 2) (hnp : ((n : ℝ) * q.p) ^ 2 ≤ R ^ 3)
    (J : AdmFamily T H) (f : JVec (negDist T H hE Fc q).Supp A) :
    famMixSq hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
      ≤ 2000 * R ^ 2 * jNormSq f + 120000 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hb0 : 0 ≤ b := hS.b_nonneg
  have hp := q.pos
  have hp2 := q.le_half
  have hX0 := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN0 := jNormSq_nonneg f
  have hbX : 0 ≤ b * (negDist T H hE Fc q).infNormSq f := mul_nonneg hb0 hX0
  have hr := famMixSq_copyAvg_le hS hn hnw hR hR12 J (fun _ => f) hX0 fun _ => le_rfl
  beta_reduce at hr
  have h26 := sum_jNormSq_copyAvg_condDiff_condDiff_le hS hn hnw hR J f
  have hE1 := famDiffEnergy_smoothed_le hS hnw hR hnp J f
  have hP1 := famDiffSq_smoothed_le hS hnw hR hnp J f
  have hE0 := famEnergy_smoothed_le (hE := hE) hR0 J f
  have hP0 := famNormSq_const_le (hE := hE) (q := q) J f
  have hnpR := np_le_sq' hR hnp
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have e1 : 4 / R ^ 2 * (3 * q.p * famDiffEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
        + 9 * q.p * famDiffSq hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
        + 36 * q.p ^ 2 * famEnergy hE Fc q J (fun C => copyAvg T hE Fc q R C * f)
        + 140 * q.p ^ 2 * famNormSq hE Fc q J (fun _ => f))
      ≤ 4 / R ^ 2 * (3 * q.p * (16 * n * R ^ 2 * jNormSq f
          + 200 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f)
        + 9 * q.p * (26 * n * R * jNormSq f + 520 * wmax ^ 4 * b *
            (negDist T H hE Fc q).infNormSq f)
        + 36 * q.p ^ 2 * (R / 4 * n ^ 2 * jNormSq f)
        + 140 * q.p ^ 2 * (n ^ 2 * jNormSq f)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 3 * q.p)
    have a2 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 9 * q.p)
    have a3 := mul_le_mul_of_nonneg_left hE0 (by positivity : (0 : ℝ) ≤ 36 * q.p ^ 2)
    have a4 := mul_le_mul_of_nonneg_left hP0 (by positivity : (0 : ℝ) ≤ 140 * q.p ^ 2)
    linarith
  have e2 : 4 / R ^ 2 * (3 * q.p * (16 * n * R ^ 2 * jNormSq f
          + 200 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f)
        + 9 * q.p * (26 * n * R * jNormSq f + 520 * wmax ^ 4 * b *
            (negDist T H hE Fc q).infNormSq f)
        + 36 * q.p ^ 2 * (R / 4 * n ^ 2 * jNormSq f)
        + 140 * q.p ^ 2 * (n ^ 2 * jNormSq f))
      ≤ 1724 * R ^ 2 * jNormSq f + 10560 * wmax ^ 4 * b * (negDist T H hE Fc q).infNormSq f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
    have hRN : 0 ≤ R * jNormSq f := mul_nonneg hR0.le hN0
    have hR2N : 0 ≤ R ^ 2 * jNormSq f := mul_nonneg (by positivity) hN0
    have hn4 : 0 ≤ wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f) := by positivity
    have f1 := mul_le_mul_of_nonneg_right hnpR hR2N
    have f2 := mul_le_mul_of_nonneg_right (hnpR.trans hR23) hRN
    have f3 := mul_le_mul_of_nonneg_right hnp hRN
    have f4 := mul_le_mul_of_nonneg_right (hnp.trans hR3) hN0
    have f5 := mul_le_mul_of_nonneg_right hp2 hn4
    have f6 := mul_le_mul_of_nonneg_right hR2 hn4
    have f7 := mul_nonneg hp.le hn4
    linarith
  have e3 : 0 ≤ R ^ 2 * jNormSq f := mul_nonneg (by positivity) hN0
  have e4 : 0 ≤ wmax ^ 4 * (b * (negDist T H hE Fc q).infNormSq f) := by positivity
  linarith

end Smoothed

end Extra

empty_family jNormSq_copyAvg_le_re re_jInner_vertAvg_nonneg jNormSq_copyAvg_mul_le
  infNormSq_copyAvg_mul_le copyAvg_move energy_condDiff_copyAvg_le mix_copyAvg_le
  sum_star_re_jInner_le sum_jNormSq_vertAvg_condDiff_le jNormSq_copyAvg_le_vertAvg energy_vertAvg_le
  famNormSq_copyAvg_le famEnergy_copyAvg_le famDiffSq_copyAvg_le famDiffEnergy_copyAvg_le
  famMixSq_copyAvg_le sum_re_jInner_copyAvg_condDiff_le sum_jNormSq_copyAvg_condDiff_condDiff_le
  famNormSq_const_le famNormSq_smoothed_le famEnergy_smoothed_le famDiffSq_smoothed_le
  famDiffEnergy_smoothed_le famMixSq_smoothed_le

end QuantumQueryProblems.FourCycle.Subgraph
