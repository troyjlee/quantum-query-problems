import QuantumQueryProblems.GraphCollision.Lower.QueryBound
import QuantumQueryProblems.GraphCollision.Lower.Estimates
import QuantumQueryProblems.GraphCollision.Padding
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 6.1: the lower bound on the incidence graph

[CGKLPZ26, Theorem 6.1 and its proof]. Let `F` be a finite field with `q = |F|` elements, `G_q`
its point–line incidence graph (`incGraph F`, `2q²` vertices), `L = ln q`, and take the
parameters (6.1): `r = L/(8q)`, `p = r (1 − r)^{−(q−1)}`, `k = ⌈1/(q p²)⌉`. Assume (6.1)
(`ParamCond q`).

**The adversary ratio.** By Lemma 6.4 and `ParamCond.div_three_le_sqrt`, `‖Γ‖ ≥ q √L / 3`
(`ParamCond.div_three_le_norm`). By the denominator bound of `QueryBound` and
`ParamCond.denominator_le`, for every vertex `v`,

    ‖Γ ∘ Δ_v‖ ≤ 10 + ‖Γ‖ · 2 √p (1 + q r)/k ≤ ‖Γ‖ (30/(q √L) + 100/(q √L)),

that is, `‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √L)` (`ParamCond.norm_hadamard_queryMask_le_ratio`).

**The operational bound.** The rows of `Γ` are positive and its columns negative inputs of the
total function `graphCollision G_q` (`graphCollision_posRead`, `graphCollision_negRead`), and
`queryMask F v` is the library's `rectDOn posRead negRead v`. The library's rectangular adversary
bound (Lemma 2.10, `le_of_computes_rect`) with `c = ‖Γ‖ · 130/(q √L)` gives
`(1/36) · q √L / 130 ≤ t` for every algorithm that computes `graphCollision G_q` with error at most
`1/3` in `t` queries, on every finite workspace (`ParamCond.le_of_computes`).

**Theorem 6.1.** For every finite field with `q ≥ 2^20` elements (so that (6.1) holds), every
such algorithm makes at least `q √(ln q)/5000` value queries (`theorem_6_1`), so
`Q₂(gc_{G_q}) ≥ q √(ln q)/5000` (`theorem_6_1_boundedErrorQQuery`). In the XOR-oracle model, through
the library's simulation (two value queries per XOR query), the bound is `q √(ln q)/10000`
(`theorem_6_1_xor`, `theorem_6_1_xorQQuery`).

**Padding.** The same bound holds for `G_q` embedded in a larger vertex set with isolated vertices
(`theorem_6_1_map`): the rows and columns of `Γ` are read through `padInput e`, the masks at the
added vertices vanish, and the other masks are unchanged (see `Padding`).

Here `ln` is the natural logarithm (`Real.log`); queries use the library's value oracle unless
stated otherwise.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The adversary ratio -/

/-- `q √(ln q) > 0` under (6.1). -/
private theorem mn_cast_mul_sqrt_pos {q : ℕ} (h : ParamCond q) :
    0 < (q : ℝ) * √(Real.log q) := by
  have hqp : 0 < (q : ℝ) * gcP q := by linarith [h.one_le_qp]
  have hq : (0 : ℝ) < q := by
    rcases (Nat.cast_nonneg (α := ℝ) q).lt_or_eq with hq | hq
    · exact hq
    · rw [← hq, zero_mul] at hqp
      exact absurd hqp (lt_irrefl 0)
  exact mul_pos hq (Real.sqrt_pos.mpr h.log_pos)

/-- **The numerator for the parameters (6.1)** [CGKLPZ26, Lemma 6.4]: `‖Γ‖ ≥ q √(ln q)/3`. -/
theorem ParamCond.div_three_le_norm {q : ℕ} (h : ParamCond q) (hF : Fintype.card F = q) :
    q * √(Real.log q) / 3 ≤ ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ := by
  subst hF
  have hp1 : gcP (Fintype.card F) < 1 := by linarith [h.p_lt]
  exact h.div_three_le_sqrt.trans (sqrt_le_norm_adversaryGamma h.r_pos h.r_lt_one h.p_pos hp1
    (gcP_mul_pow h.r_lt_one) h.one_le_gcK)

/-- **The adversary ratio** [CGKLPZ26, proof of Theorem 6.1]: for every vertex `v`,
`‖Γ ∘ Δ_v‖ ≤ ‖Γ‖ · 130/(q √(ln q))`. -/
theorem ParamCond.norm_hadamard_queryMask_le_ratio {q : ℕ} (h : ParamCond q)
    (hF : Fintype.card F = q) (v : IncVertex F) :
    ‖adversaryGamma F (gcR q) (gcP q) (gcK q) ⊙ queryMask F v‖ ≤
      ‖adversaryGamma F (gcR q) (gcP q) (gcK q)‖ * (130 / (q * √(Real.log q))) := by
  have hten := h.norm_hadamard_queryMask_le_ten hF v
  have hnum := h.div_three_le_norm hF
  have hden := h.denominator_le
  have hs := mn_cast_mul_sqrt_pos h
  set Γ := adversaryGamma F (gcR q) (gcP q) (gcK q)
  set s := (q : ℝ) * √(Real.log q)
  have h10 : 10 ≤ ‖Γ‖ * (30 / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs]
    linarith
  have h100 : ‖Γ‖ * (2 * √(gcP q) * (1 + q * gcR q)) / gcK q ≤ ‖Γ‖ * (100 / s) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hden (norm_nonneg _)
  calc ‖Γ ⊙ queryMask F v‖ ≤ 10 + ‖Γ‖ * (2 * √(gcP q) * (1 + q * gcR q)) / gcK q := hten
    _ ≤ ‖Γ‖ * (30 / s) + ‖Γ‖ * (100 / s) := add_le_add h10 h100
    _ = ‖Γ‖ * (130 / s) := by ring

/-! ## The operational bound -/

/-- The ratio of the adversary bound: `a / (a · 130/s) = s/130` when `a ≥ s/3 > 0`. -/
private theorem mn_div_ratio {a s : ℝ} (hs : 0 < s) (ha : s / 3 ≤ a) :
    a / (a * (130 / s)) = s / 130 := by
  have ha0 : 0 < a := by linarith
  field_simp

/-- **The library's rectangular adversary bound, applied to graph collision on `G_q`**
[CGKLPZ26, Lemma 2.10 and proof of Theorem 6.1]: every algorithm computing `graphCollision G_q`
with error at most `1/3` in `t` value queries, on every finite workspace, has
`(1/36) · q √(ln q)/130 ≤ t`. -/
theorem ParamCond.le_of_computes {q : ℕ} (h : ParamCond q) (hF : Fintype.card F = q) {W : Type}
    [Fintype W] [DecidableEq W] (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (1 / 36 : ℝ) * (q * √(Real.log q) / 130) ≤ t := by
  have hnum := h.div_three_le_norm hF
  have hs := mn_cast_mul_sqrt_pos h
  set Γ := adversaryGamma F (gcR q) (gcP q) (gcK q)
  set s := (q : ℝ) * √(Real.log q)
  have hc : 0 < ‖Γ‖ * (130 / s) := mul_pos (by linarith) (div_pos (by norm_num) hs)
  have key := le_of_computes_rect (graphCollision (incGraph F)) posRead negRead
    graphCollision_posRead graphCollision_negRead Γ hc
    (fun v => by
      rw [← queryMask_eq_rectDOn]
      exact h.norm_hadamard_queryMask_le_ratio hF v) A t hA
  rwa [mn_div_ratio hs hnum] at key

/-- **Theorem 6.1** [CGKLPZ26], value oracle: for a finite field with `q ≥ 2^20` elements, every
algorithm computing graph collision on `G_q` with error at most `1/3` in `t` queries, on every
finite workspace, has `q √(ln q)/5000 ≤ t`. -/
theorem theorem_6_1 (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t := by
  have h := paramCond_of_le hq
  have key := h.le_of_computes rfl A t hA
  have hs := (mn_cast_mul_sqrt_pos h).le
  linarith

/-- **Theorem 6.1** [CGKLPZ26], query complexity: `Q₂(gc_{G_q}) ≥ q √(ln q)/5000` for `q ≥ 2^20`. -/
theorem theorem_6_1_boundedErrorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤
      boundedErrorQQuery (graphCollision (incGraph F)) := by
  exact le_qQueryOn_real (queryCounts_nonempty (fun _ _ hxy => congrArg _ hxy) (by norm_num))
    fun t _ _ _ A hA => theorem_6_1 hq A t hA

/-- **Theorem 6.1** [CGKLPZ26], XOR oracle: `q √(ln q)/10000 ≤ t`, through the library's
simulation of an XOR query by two value queries. -/
theorem theorem_6_1_xor (hq : 2 ^ 20 ≤ Fintype.card F) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (IncVertex F) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (incGraph F)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤ t := by
  obtain ⟨W', _, _, A', hA'⟩ := two_mul_mem_queryCounts_of_xor (mem_xorQueryCounts hA)
  have key := theorem_6_1 hq A' (2 * t) hA'
  push_cast at key
  linarith

/-- **Theorem 6.1** [CGKLPZ26], XOR-oracle query complexity: at least `q √(ln q)/10000`. -/
theorem theorem_6_1_xorQQuery (hq : 2 ^ 20 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 10000 ≤
      xorQQueryOn id (graphCollision (incGraph F)) (1 / 3) := by
  have hne : (XorQueryCounts id (graphCollision (incGraph F)) (1 / 3)).Nonempty :=
    xorQueryCounts_nonempty (fun _ _ hxy => congrArg _ hxy) (by norm_num)
  obtain ⟨W, _, _, A, hA⟩ := Nat.sInf_mem hne
  exact theorem_6_1_xor hq A _ hA

/-- **Theorem 6.1 with isolated vertices** [CGKLPZ26, proof of Theorem 6.1]: for an embedding
`e` of the vertices of `G_q` into a finite type `V`, every algorithm computing graph collision on
the padded graph `G_q.map e` with error at most `1/3` in `t` value queries has
`q √(ln q)/5000 ≤ t`. -/
theorem theorem_6_1_map (hq : 2 ^ 20 ≤ Fintype.card F) {V : Type} [Fintype V] [DecidableEq V]
    (e : IncVertex F ↪ V) {W : Type} [Fintype W] [DecidableEq W] (A : QAlg V Bool Bool W)
    (t : ℕ) (hA : ComputesWithErrorOn A t id (graphCollision ((incGraph F).map e)) (1 / 3)) :
    (Fintype.card F : ℝ) * √(Real.log (Fintype.card F)) / 5000 ≤ t := by
  have h := paramCond_of_le hq
  have hnum := h.div_three_le_norm rfl
  have hs := mn_cast_mul_sqrt_pos h
  set Γ := adversaryGamma F (gcR (Fintype.card F)) (gcP (Fintype.card F)) (gcK (Fintype.card F))
  set s := (Fintype.card F : ℝ) * √(Real.log (Fintype.card F))
  have hc : 0 < ‖Γ‖ * (130 / s) := mul_pos (by linarith) (div_pos (by norm_num) hs)
  have hmask : ∀ w, ‖Γ ⊙ rectDOn (fun y => padInput e (posRead y))
      (fun x => padInput e (negRead x)) w‖ ≤ ‖Γ‖ * (130 / s) := by
    intro w
    by_cases hw : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := hw
      rw [rectDOn_padInput_apply, ← queryMask_eq_rectDOn]
      exact h.norm_hadamard_queryMask_le_ratio rfl v
    · push Not at hw
      rw [rectDOn_padInput_of_forall_ne _ _ e hw, hadamard_zero, norm_zero]
      exact hc.le
  have key := le_of_computes_rect (graphCollision ((incGraph F).map e))
    (fun y => padInput e (posRead y)) (fun x => padInput e (negRead x))
    (fun y => by rw [graphCollision_map_padInput]; exact graphCollision_posRead y)
    (fun x => by rw [graphCollision_map_padInput]; exact graphCollision_negRead x)
    Γ hc hmask A t hA
  rw [mn_div_ratio hs hnum] at key
  linarith

end

end QuantumQueryProblems.GraphCollision.Lower
