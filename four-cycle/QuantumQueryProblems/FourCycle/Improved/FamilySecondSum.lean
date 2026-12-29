import QuantumQueryProblems.FourCycle.Improved.FamilySecond
import QuantumQueryProblems.FourCycle.Improved.FamilySums

/-!
# The second-difference family bound P₂(h)

This file assembles the per-block second-difference machinery of `FamilySecond.lean` into
the family bounds of RESOLVENT §3 (reconstructing the parts of the old `FamilyBound.lean`
lost to the round-26 build crash):

* the energy family sum `sum_re_jInner_rectOp_condDiff_rectSmooth_family_le`: the sum of
  the block energies of the conditioned first differences `ℰ_C(D_k h_C)` over an
  admissible family of rectangles (both slots);
* `P₂(h)`, the second-difference family bound `sum_jNormSq_condDiff_condDiff_rectSmooth_
  family_le`: the sum of the squared second differences `‖D_j D_i h_C‖²` over the family.

For one block `C` with `h = F_C f`, the per-slot energy lemma of `FamilySecond.lean` gives
`ℰ_C(D_k h) ≤ 2R ⟨D_k f, F_w D_k f⟩.re + 16Rt²‖F_C D_k f‖² + (32Rt⁴p + 4Rt²p) ℰ_C(h)
+ (16Rt⁴ + 2Rt²) c_err b ‖f‖∞²`; summing over the family, the star-average forms are
bounded by the energy sums of `FamilySums.lean` (at `u` for the first slot, at `v i` for
the second), the `F_C D_k f` parts by eq:before1, the order-zero energies by
`ℰ_C(h) ≤ (R/4)‖f‖²` over at most `n²` blocks, and the error terms by `t ≤ 1` and the
same count. `P₂(h)` then sums the per-block second-difference bound of
`FamilySecond.lean`, with the `F_C D_j D_i f` parts bounded by eq:before2 and the
first-difference and energy parts by `B₁(h)` and the energy family sum.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## The star-energy double sum -/

/-- **The star-energy double sum**: for first slots `B` contained in the star of `u` and
second slots `S i` contained in the star of `v i`, the sum over all pairs of both slots'
star-average energies of the conditioned vectors — the first slot at the star of `u`, the
second at the star of `v i` — obeys
`∑_{i ∈ B} ∑_{j ∈ S i} (⟨D_i f, F_u D_i f⟩.re + ⟨D_j f, F_{v i} D_j f⟩.re)
≤ 14 n R ‖f‖² + 12 p² (9D² + n) n³ b ‖f‖∞²`.

Route: the first-slot term is independent of `j`, so the inner sum is at most `n` copies
of it, and `sum_family_energy_le` sums the energies over `B ⊆ star u`; the second-slot
term is summed by `sum_family_energy_le` at `v i` over `S i ⊆ star (v i)`, and there are
at most `n` first slots. -/
private lemma sum_re_jInner_starAvg_condDiff_slots_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, ((jInner ((negDist n q).condDiff i * f)
        (starAvg n q R u * ((negDist n q).condDiff i * f))).re
      + (jInner ((negDist n q).condDiff j * f)
        (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re)
      ≤ 14 * (n : ℝ) * R * jNormSq f
        + 12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hcardB : (B.card : ℝ) ≤ (n : ℝ) := by
    have hc : B.card ≤ (star u).card := Finset.card_le_card hB
    rw [card_star] at hc
    exact_mod_cast hc
  -- the first-slot energies: independent of j, so at most n copies, then the star sum
  have hfirst : ∑ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff i * f)
      (starAvg n q R u * ((negDist n q).condDiff i * f))).re
      ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
    have hper : ∀ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R u * ((negDist n q).condDiff i * f))).re
        ≤ (n : ℝ) * (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re := by
      intro i hi
      have hcard : ((S i).card : ℝ) ≤ (n : ℝ) := by
        have hc : (S i).card ≤ n := by
          have hc2 : (S i).card ≤ (star (v i)).card := Finset.card_le_card (hfam i hi)
          rwa [card_star] at hc2
        exact_mod_cast hc
      have hEnn : 0 ≤ (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
        jInner_starAvg_nonneg hR0 u ((negDist n q).condDiff i * f)
      calc ∑ j ∈ S i, (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re
          = ((S i).card : ℝ) * (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
              by simp [Finset.sum_const]
        _ ≤ (n : ℝ) * (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
              mul_le_mul_of_nonneg_right hcard hEnn
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re
        ≤ ∑ i ∈ B, ((n : ℝ) * (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re) :=
          Finset.sum_le_sum hper
      _ = (n : ℝ) * ∑ i ∈ B, (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re :=
          (Finset.mul_sum B (fun i => (jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re) (n : ℝ)).symm
      _ ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
          mul_le_mul_of_nonneg_left (sum_family_energy_le hbg h1 h2 hR hB f) hN0
  -- the second-slot energies: the star sum at v i per group, then at most n groups
  have hsecond : ∑ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff j * f)
      (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re
      ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
    have hper : ∀ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff j * f)
        (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re
        ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f := by
      intro i hi
      calc ∑ j ∈ S i, (jInner ((negDist n q).condDiff j * f)
            (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re
          ≤ ∑ j ∈ star (v i), (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re :=
              Finset.sum_le_sum_of_subset_of_nonneg (hfam i hi)
                fun j _ _ => jInner_starAvg_nonneg hR0 (v i)
                  ((negDist n q).condDiff j * f)
        _ ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
              * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f :=
              sum_family_energy_le hbg h1 h2 hR (subset_rfl) f
    have hcardnn : 0 ≤ 7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
        * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f := by
      have hD20 : (0 : ℝ) ≤ ((dThr n q : ℝ) ^ 2) := sq_nonneg _
      have hX : 0 ≤ (negDist n q).infNormSq f := (negDist n q).infNormSq_nonneg f
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0.le)
        (jNormSq_nonneg f))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sq_nonneg _)) (by linarith)) (sq_nonneg _)) hb0) hX)
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner ((negDist n q).condDiff j * f)
          (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re
        ≤ ∑ i ∈ B, (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
          Finset.sum_le_sum hper
      _ = (B.card : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2)
            + (n : ℝ)) * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) := by
            simp [Finset.sum_const]
            ring
      _ ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
            mul_le_mul_of_nonneg_right hcardB hcardnn
  -- combine the two parts
  simp only [Finset.sum_add_distrib]
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  ring

/-! ## The energy family sum -/

/-- **The energy family sum** (RESOLVENT §3): for an admissible family of rectangles, the sum
of both slots' block energies of the conditioned first differences obeys
`∑_{i ∈ B} ∑_{j ∈ S i} (ℰ_C(D_i h_C) + ℰ_C(D_j h_C)) ≤ (28nR² + 224n + 2pn² + 16pn²t²)‖f‖²
+ (24Rp²(9D² + n)n³ + 192p²(9D² + n)n³ + 864pn³ + 2304p²n⁴) b ‖f‖∞²`.

Route: the per-slot energy lemma bounds each `ℰ_C(D_k h)` by `2R` times the star-average
energy of `D_k f` at a block vertex, `16Rt²` times the smoothed first difference,
`(32Rt⁴p + 4Rt²p)` times the order-zero energy, and an error; summing over the family,
the star parts form the star-energy double sum times `2R`, the smoothed first differences
are bounded by eq:before1 scaled by `16Rt²` (using `R²t² = 1` and `Rt² ≤ 1`), the
order-zero energies by `(R/4)‖f‖²` over at most `n²` blocks, and the errors by
`32Rt⁴ + 4Rt² ≤ 36` (from `t ≤ 1`). -/
private lemma sum_re_jInner_rectOp_condDiff_rectSmooth_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR2 : 8 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, ((jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))).re
      + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))).re)
      ≤ (28 * (n : ℝ) * R ^ 2 + 224 * (n : ℝ) + 2 * q.p * (n : ℝ) ^ 2
          + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2) * jNormSq f
        + (24 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
          + 864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ q.p := q.pos.le
  have hX : 0 ≤ (negDist n q).infNormSq f := (negDist n q).infNormSq_nonneg f
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  -- the scalar facts
  have hD20 : (0 : ℝ) ≤ ((dThr n q : ℝ) ^ 2) := sq_nonneg _
  have hD2 : (0 : ℝ) ≤ 9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ) := by linarith
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  have htinv : 0 ≤ (R⁻¹ : ℝ) := inv_nonneg.mpr hR0.le
  have ht2le1 : (R⁻¹ : ℝ) ^ 2 ≤ 1 := by
    have hinv1 : (R⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hR
    have h2 : (R⁻¹ : ℝ) * (R⁻¹ : ℝ) ≤ (R⁻¹ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hinv1 htinv
    rw [mul_one] at h2
    rw [pow_two]
    linarith
  have hRt2 : R * (R⁻¹ : ℝ) ^ 2 ≤ 1 := by
    have hrw : R * (R⁻¹ : ℝ) ^ 2 = (R⁻¹ : ℝ) * (R * (R⁻¹ : ℝ)) := by ring
    rw [hrw, mul_inv_cancel₀ (ne_of_gt hR0), mul_one]
    exact inv_le_one_of_one_le₀ hR
  have hRt4 : R * (R⁻¹ : ℝ) ^ 4 ≤ 1 := by
    have hrw : R * (R⁻¹ : ℝ) ^ 4 = (R⁻¹ : ℝ) ^ 2 * (R * (R⁻¹ : ℝ) ^ 2) := by ring
    rw [hrw]
    have h2 := mul_le_mul_of_nonneg_left hRt2 (sq_nonneg (R⁻¹ : ℝ))
    rw [mul_one] at h2
    exact h2.trans ht2le1
  have hnn2R : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR0.le
  have hnn16Rt2 : 0 ≤ 16 * R * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hR0.le) (sq_nonneg (R⁻¹ : ℝ))
  have ht4nn : 0 ≤ (R⁻¹ : ℝ) ^ 4 := pow_nonneg htinv 4
  have hnncoe3 : 0 ≤ 64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0.le) ht4nn) hp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0.le)
        (sq_nonneg (R⁻¹ : ℝ))) hp)
  have hcoe4nn : 0 ≤ 32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0.le) ht4nn)
      (mul_nonneg (mul_nonneg (by norm_num) hR0.le) (sq_nonneg (R⁻¹ : ℝ)))
  -- per-point bound: both slots
  have hpp : ∀ i ∈ B, ∀ j ∈ S i,
      (jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))).re
        + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))).re
      ≤ 2 * R * ((jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re
          + (jInner ((negDist n q).condDiff j * f)
            (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re)
        + 16 * R * (R⁻¹ : ℝ) ^ 2 * (jNormSq (rectAvg n q R (C i j)
              * ((negDist n q).condDiff i * f))
            + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
        + (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
            * (jInner (rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        + (32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
            * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
            * (negDist n q).infNormSq f := by
    intro i hi j hj
    have hsi := re_jInner_rectOp_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR2 (C i j)
      ((hfam i hi).2 j hj).1 i f
    have hsj := re_jInner_rectOp_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR2 (C i j)
      ((hfam i hi).2 j hj).2 j f
    calc (jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))).re
          + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))).re
        ≤ (2 * R * (jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re
            + 16 * R * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectAvg n q R (C i j)
                * ((negDist n q).condDiff i * f))
            + (32 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 4 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
              * (jInner (rectSmooth n q R (C i j) f)
                  (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
            + (16 * R * (R⁻¹ : ℝ) ^ 4 + 2 * R * (R⁻¹ : ℝ) ^ 2)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq f)
          + (2 * R * (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re
            + 16 * R * (R⁻¹ : ℝ) ^ 2 * jNormSq (rectAvg n q R (C i j)
                * ((negDist n q).condDiff j * f))
            + (32 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 4 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
              * (jInner (rectSmooth n q R (C i j) f)
                  (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
            + (16 * R * (R⁻¹ : ℝ) ^ 4 + 2 * R * (R⁻¹ : ℝ) ^ 2)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq f) := add_le_add hsi hsj
      _ = 2 * R * ((jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re
            + (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re)
          + 16 * R * (R⁻¹ : ℝ) ^ 2 * (jNormSq (rectAvg n q R (C i j)
                * ((negDist n q).condDiff i * f))
              + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
          + (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
              * (jInner (rectSmooth n q R (C i j) f)
                  (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
          + (32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq f := by ring
  -- sum over the family and split into the four parts
  have hsum : ∑ i ∈ B, ∑ j ∈ S i, ((jInner ((negDist n q).condDiff i
          * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))).re
        + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))).re)
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (2 * R * ((jInner ((negDist n q).condDiff i * f)
              (starAvg n q R u * ((negDist n q).condDiff i * f))).re
            + (jInner ((negDist n q).condDiff j * f)
              (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re)
          + 16 * R * (R⁻¹ : ℝ) ^ 2 * (jNormSq (rectAvg n q R (C i j)
                * ((negDist n q).condDiff i * f))
              + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
          + (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
              * (jInner (rectSmooth n q R (C i j) f)
                  (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
          + (32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
              * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
                * (negDist n q).infNormSq f) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpp i hi j hj
  simp only [Finset.sum_add_distrib] at hsum
  -- part 1: the star energies
  have hpull1 : ∑ i ∈ B, ∑ j ∈ S i, (2 * R * ((jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re
        + (jInner ((negDist n q).condDiff j * f)
          (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re))
      = 2 * R * ∑ i ∈ B, ∑ j ∈ S i, ((jInner ((negDist n q).condDiff i * f)
            (starAvg n q R u * ((negDist n q).condDiff i * f))).re
          + (jInner ((negDist n q).condDiff j * f)
            (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re) :=
    sum_sum_mul_left_eq (2 * R) B S (fun i j => (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R u * ((negDist n q).condDiff i * f))).re
      + (jInner ((negDist n q).condDiff j * f)
        (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re)
  have hS1 : ∑ i ∈ B, ∑ j ∈ S i, (2 * R * ((jInner ((negDist n q).condDiff i * f)
          (starAvg n q R u * ((negDist n q).condDiff i * f))).re
        + (jInner ((negDist n q).condDiff j * f)
          (starAvg n q R (v i) * ((negDist n q).condDiff j * f))).re))
      ≤ 28 * (n : ℝ) * R ^ 2 * jNormSq f
        + 24 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
    have hst := sum_re_jInner_starAvg_condDiff_slots_family_le hb0 hbg h1 h2 hR hB
      (fun i hi => (hfam i hi).1) f
    rw [hpull1]
    have hmul := mul_le_mul_of_nonneg_left hst hnn2R
    have hrw : 2 * R * (14 * (n : ℝ) * R * jNormSq f
        + 12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f)
        = 28 * (n : ℝ) * R ^ 2 * jNormSq f
          + 24 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
            * (negDist n q).infNormSq f := by ring
    rwa [hrw] at hmul
  -- part 2: the smoothed first differences
  have hpull2 : ∑ i ∈ B, ∑ j ∈ S i, (16 * R * (R⁻¹ : ℝ) ^ 2 * (jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
        + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f))))
      = 16 * R * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i, (jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
        + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f))) :=
    sum_sum_mul_left_eq (16 * R * (R⁻¹ : ℝ) ^ 2) B S (fun i j => jNormSq (rectAvg n q R (C i j)
        * ((negDist n q).condDiff i * f))
      + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f)))
  have hEq1 := sum_jNormSq_rectAvg_firstDiff_family_le hb0 hbg h1 h2 hR hB hfam f
  have hS2 : ∑ i ∈ B, ∑ j ∈ S i, (16 * R * (R⁻¹ : ℝ) ^ 2 * (jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff i * f))
        + jNormSq (rectAvg n q R (C i j) * ((negDist n q).condDiff j * f))))
      ≤ 224 * (n : ℝ) * jNormSq f
        + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
    rw [hpull2]
    have hmul := mul_le_mul_of_nonneg_left hEq1 hnn16Rt2
    have hsplit : 16 * R * (R⁻¹ : ℝ) ^ 2 * (14 * (n : ℝ) * R * jNormSq f
        + 12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f)
        = 16 * R * (R⁻¹ : ℝ) ^ 2 * (14 * (n : ℝ) * R * jNormSq f)
          + 16 * R * (R⁻¹ : ℝ) ^ 2 * (12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
              * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f) := by ring
    rw [hsplit] at hmul
    have hrwN : 16 * R * (R⁻¹ : ℝ) ^ 2 * (14 * (n : ℝ) * R * jNormSq f)
        = 224 * (n : ℝ) * jNormSq f := by
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR0
      field_simp
      ring
    rw [hrwN] at hmul
    have hYnn : 0 ≤ 12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
        * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sq_nonneg q.p)) hD2) (pow_nonneg hN0 3)) hb0) hX
    have hscale : 16 * R * (R⁻¹ : ℝ) ^ 2 * (12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
          * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f)
        ≤ 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
          * (negDist n q).infNormSq f := by
      have hrwA : 16 * R * (R⁻¹ : ℝ) ^ 2 * (12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 3 * b * (negDist n q).infNormSq f)
          = 16 * ((12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
              * (negDist n q).infNormSq f) * (R * (R⁻¹ : ℝ) ^ 2)) := by ring
      rw [hrwA]
      calc 16 * ((12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
              * (negDist n q).infNormSq f) * (R * (R⁻¹ : ℝ) ^ 2))
          ≤ 16 * ((12 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
              * (negDist n q).infNormSq f) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRt2 hYnn) (by norm_num)
        _ = 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3 * b
            * (negDist n q).infNormSq f := by ring
    linarith
  -- part 3: the order-zero energies
  have hEsum : ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
      (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
      ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (R / 4 * jNormSq f) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            re_jInner_rectOp_rectSmooth_le hR0 (C i j) f
      _ ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
          refine sum_sum_const_le B S (R / 4 * jNormSq f) hcardB hcardS ?_
          exact mul_nonneg (div_nonneg hR0.le (by norm_num)) (jNormSq_nonneg f)
  have hpull3 : ∑ i ∈ B, ∑ j ∈ S i, ((64 * R * (R⁻¹ : ℝ) ^ 4 * q.p
          + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * (jInner (rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
      = (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re :=
    sum_sum_mul_left_eq (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p) B S
      (fun i j => (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
  have hS3 : ∑ i ∈ B, ∑ j ∈ S i, ((64 * R * (R⁻¹ : ℝ) ^ 4 * q.p
          + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
          * (jInner (rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
      ≤ (2 * q.p * (n : ℝ) ^ 2 + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2) * jNormSq f := by
    rw [hpull3]
    have hmul := mul_le_mul_of_nonneg_left hEsum hnncoe3
    have hrw : (64 * R * (R⁻¹ : ℝ) ^ 4 * q.p + 8 * R * (R⁻¹ : ℝ) ^ 2 * q.p)
        * ((n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f))
        = (2 * q.p * (n : ℝ) ^ 2 + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2) * jNormSq f := by
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR0
      field_simp
      ring
    rwa [hrw] at hmul
  -- part 4: the error terms
  have hcoe : 32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2 ≤ 36 := by
    have h1' : 32 * R * (R⁻¹ : ℝ) ^ 4 = 32 * (R * (R⁻¹ : ℝ) ^ 4) := by ring
    have h2' : 4 * R * (R⁻¹ : ℝ) ^ 2 = 4 * (R * (R⁻¹ : ℝ) ^ 2) := by ring
    rw [h1', h2']
    have g1 : 32 * (R * (R⁻¹ : ℝ) ^ 4) ≤ 32 * 1 :=
      mul_le_mul_of_nonneg_left hRt4 (by norm_num)
    have g2 : 4 * (R * (R⁻¹ : ℝ) ^ 2) ≤ 4 * 1 :=
      mul_le_mul_of_nonneg_left hRt2 (by norm_num)
    linarith
  have hS4 : ∑ i ∈ B, ∑ j ∈ S i, ((32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f)
      ≤ (864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by
    have hcT4 : 0 ≤ (32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
        * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
        * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg hcoe4nn hc1) hb0) hX
    have hcount := sum_sum_const_le B S ((32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
      * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
      * (negDist n q).infNormSq f) hcardB hcardS hcT4
    refine hcount.trans ?_
    have hnn' : 0 ≤ (n : ℝ) * (n : ℝ) * (6 * q.p * (4 * (n : ℝ))
        + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN0 hN0) hc1) hb0) hX
    calc (n : ℝ) * (n : ℝ) * ((32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2)
          * (6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b
          * (negDist n q).infNormSq f)
        = ((n : ℝ) * (n : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f)
          * (32 * R * (R⁻¹ : ℝ) ^ 4 + 4 * R * (R⁻¹ : ℝ) ^ 2) := by ring
      _ ≤ ((n : ℝ) * (n : ℝ) * (6 * q.p * (4 * (n : ℝ))
            + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) * b * (negDist n q).infNormSq f) * 36 :=
            mul_le_mul_of_nonneg_left hcoe hnn'
      _ = (864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4) * b
          * (negDist n q).infNormSq f := by ring
  -- combine
  simp only [Finset.sum_add_distrib]
  refine hsum.trans ((add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4).trans
    (le_of_eq ?_))
  ring

/-! ## The second-difference family bound P₂(h) -/

set_option maxHeartbeats 8000000 in
/-- **P₂(h), the second-difference family bound** (RESOLVENT §3): for an admissible family
of rectangles with DISTINCT slots, the sum of the squared second differences of the
smoothed vectors `h_C = F_C f` obeys `∑_{i ∈ B} ∑_{j ∈ S i} ‖D_j D_i h_{C(i,j)}‖²
≤ K₁ ‖f‖² + K₂ b ‖f‖∞²` with `K₁ = 4704R² + 192pt²(56nR + 4pn²t) + 1600p²n²t²
+ 32pt²(28nR² + 224n + 2pn² + 16pn²t²) + 48p²n²t` and `K₂ = 4(57456Rp²(D² + n)n³
+ 256pn⁴) + 192pt²(48p²(9D² + n)n³ + 192pn³ + 512p²n⁴) + 32pt²(24Rp²(9D² + n)n³
+ 192p²(9D² + n)n³ + 864pn³ + 2304p²n⁴) + 4t²(120(6p·4n + 4p²(4n)²) + 32p³·4n)n²`,
where `D = dThr n q` and `t = 1/R`.

Route: per pair, the per-block second-difference bound of `FamilySecond.lean` splits the
term into six parts; summing over the family, the smoothed second-difference parts are
bounded by eq:before2 scaled by `4`, the first-difference parts by `B₁(h)` scaled by
`192pt²`, the constant part by the block count `n²`, the energies of the conditioned first
differences by the energy family sum scaled by `32pt²`, the order-zero energies by
`ℰ_C(h) ≤ (R/4)‖f‖²` over at most `n²` blocks (contracted to `48p²n²t‖f‖²` by `Rt² = t`),
and the error parts by the block count. -/
theorem sum_jNormSq_condDiff_condDiff_rectSmooth_family_le {b : ℝ} (hb0 : 0 ≤ b)
    (hbg : (negCB n q).dist.prob (Finset.univ.filter
      fun x : (negCB n q).dist.Supp => ¬ maxDegIn x.1 ≤ dThr n q) ≤ b)
    (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hR96 : 96 ≤ R ^ 2) {u : Vert n}
    {B : Finset (Fin n × Fin n)} (hB : B ⊆ star u)
    {v : (Fin n × Fin n) → Vert n}
    {S : (Fin n × Fin n) → Finset (Fin n × Fin n)}
    {C : (Fin n × Fin n) → (Fin n × Fin n) → Rect (Fin n) (Fin n)}
    (hfam : ∀ i ∈ B, S i ⊆ star (v i)
      ∧ ∀ j ∈ S i, u ∈ rectVerts (C i j) ∧ v i ∈ rectVerts (C i j))
    (hne : ∀ i ∈ B, ∀ j ∈ S i, i ≠ j)
    (f : JVec (negDist n q).Supp A) :
    ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
      ≤ (4704 * R ^ 2 + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) + 1600 * q.p ^ 2 * (n : ℝ) ^ 2
            * (R⁻¹ : ℝ) ^ 2 + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * (28 * (n : ℝ) * R ^ 2
            + 224 * (n : ℝ) + 2 * q.p * (n : ℝ) ^ 2 + 16 * q.p * (n : ℝ) ^ 2
              * (R⁻¹ : ℝ) ^ 2) + 48 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
        + (4 * (57456 * R * q.p ^ 2 * ((dThr n q : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ) ^ 3
            + 256 * q.p * (n : ℝ) ^ 4)
            + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (48 * q.p ^ 2
                * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * (24 * R * q.p ^ 2
                * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4)
            + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)))
              * (n : ℝ) ^ 2) * b * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h8 : (8 : ℝ) ≤ 96 := by norm_num
  have hR2 : 8 ≤ R ^ 2 := le_trans h8 hR96
  have hcardB : B.card ≤ n := by
    have hc := Finset.card_le_card hB
    rwa [card_star] at hc
  have hcardS : ∀ i ∈ B, (S i).card ≤ n := by
    intro i hi
    have hc := Finset.card_le_card (hfam i hi).1
    rwa [card_star] at hc
  -- the per-point second-difference bound, summed over the family
  have hsum : ∑ i ∈ B, ∑ j ∈ S i, jNormSq ((negDist n q).condDiff j
        * ((negDist n q).condDiff i * rectSmooth n q R (C i j) f))
      ≤ ∑ i ∈ B, ∑ j ∈ S i, (4 * jNormSq (rectAvg n q R (C i j)
            * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f)))
          + 192 * q.p * (R⁻¹ : ℝ) ^ 2 * (jNormSq ((negDist n q).condDiff i
                * rectSmooth n q R (C i j) f)
              + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
          + 1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f
          + 32 * q.p * (R⁻¹ : ℝ) ^ 2 * ((jInner ((negDist n q).condDiff i
                * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff i
                  * rectSmooth n q R (C i j) f))).re
              + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff j
                  * rectSmooth n q R (C i j) f))).re)
          + 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * (jInner (rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
          + 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
                + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
              * (negDist n q).infNormSq f) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      jNormSq_condDiff_condDiff_rectSmooth_le hb0 hbg h1 h2 hR hR96 (C i j) i j
        (hne i hi j hj) f
  simp only [Finset.sum_add_distrib] at hsum
  -- part A: the smoothed second differences, via eq:before2
  have hpullA : ∑ i ∈ B, ∑ j ∈ S i, (4 * jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))))
      = 4 * ∑ i ∈ B, ∑ j ∈ S i, jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))) :=
    sum_sum_mul_left_eq 4 B S (fun i j => jNormSq (rectAvg n q R (C i j)
      * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))))
  have hEq2 := sum_jNormSq_rectAvg_secondDiff_family_le hb0 hbg h1 h2 hR hB hfam f
  have hPA : ∑ i ∈ B, ∑ j ∈ S i, (4 * jNormSq (rectAvg n q R (C i j)
          * ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))))
      ≤ 4 * (1176 * R ^ 2 * jNormSq f
          + (57456 * R * q.p ^ 2 * ((dThr n q : ℝ) ^ 2 + (n : ℝ)) * (n : ℝ) ^ 3
            + 256 * q.p * (n : ℝ) ^ 4) * b * (negDist n q).infNormSq f) := by
    rw [hpullA]
    exact mul_le_mul_of_nonneg_left hEq2 (by norm_num)
  -- part B: the first differences, via B₁(h)
  have hnn192 : 0 ≤ 192 * q.p * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg _)
  have hB1 := sum_jNormSq_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR2 hB hfam f
  have hpullB : ∑ i ∈ B, ∑ j ∈ S i, (192 * q.p * (R⁻¹ : ℝ) ^ 2
          * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)))
      = 192 * q.p * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          (jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)) :=
    sum_sum_mul_left_eq (192 * q.p * (R⁻¹ : ℝ) ^ 2) B S
      (fun i j => jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
        + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f))
  have hPB : ∑ i ∈ B, ∑ j ∈ S i, (192 * q.p * (R⁻¹ : ℝ) ^ 2
          * (jNormSq ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
            + jNormSq ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)))
      ≤ 192 * q.p * (R⁻¹ : ℝ) ^ 2 * ((56 * (n : ℝ) * R
            + 4 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ)) * jNormSq f
          + (48 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
              + 192 * q.p * (n : ℝ) ^ 3 + 512 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f) := by
    rw [hpullB]
    exact mul_le_mul_of_nonneg_left hB1 hnn192
  -- part C: the constant part, by the block count
  have hnnC : 0 ≤ 1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg _))
      (jNormSq_nonneg f)
  have hPC : ∑ i ∈ B, ∑ j ∈ S i, (1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f)
      ≤ (n : ℝ) * (n : ℝ) * (1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f) :=
    sum_sum_const_le B S (1600 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * jNormSq f) hcardB hcardS hnnC
  -- part D: the energies of the conditioned first differences
  have hnn32 : 0 ≤ 32 * q.p * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) q.pos.le) (sq_nonneg _)
  have hDfam := sum_re_jInner_rectOp_condDiff_rectSmooth_family_le hb0 hbg h1 h2 hR hR2
    hB hfam f
  have hpullD : ∑ i ∈ B, ∑ j ∈ S i, (32 * q.p * (R⁻¹ : ℝ) ^ 2
          * ((jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff i
                  * rectSmooth n q R (C i j) f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff j
                  * rectSmooth n q R (C i j) f))).re))
      = 32 * q.p * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          ((jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * ((negDist n q).condDiff i
                * rectSmooth n q R (C i j) f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
              (rectOp n q (C i j) * ((negDist n q).condDiff j
                * rectSmooth n q R (C i j) f))).re) :=
    sum_sum_mul_left_eq (32 * q.p * (R⁻¹ : ℝ) ^ 2) B S
      (fun i j => (jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff i
            * rectSmooth n q R (C i j) f))).re
        + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * ((negDist n q).condDiff j
            * rectSmooth n q R (C i j) f))).re)
  have hPD : ∑ i ∈ B, ∑ j ∈ S i, (32 * q.p * (R⁻¹ : ℝ) ^ 2
          * ((jInner ((negDist n q).condDiff i * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff i
                  * rectSmooth n q R (C i j) f))).re
            + (jInner ((negDist n q).condDiff j * rectSmooth n q R (C i j) f)
                (rectOp n q (C i j) * ((negDist n q).condDiff j
                  * rectSmooth n q R (C i j) f))).re))
      ≤ 32 * q.p * (R⁻¹ : ℝ) ^ 2 * ((28 * (n : ℝ) * R ^ 2 + 224 * (n : ℝ)
            + 2 * q.p * (n : ℝ) ^ 2 + 16 * q.p * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) ^ 2)
            * jNormSq f
          + (24 * R * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 192 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ)) * (n : ℝ) ^ 3
            + 864 * q.p * (n : ℝ) ^ 3 + 2304 * q.p ^ 2 * (n : ℝ) ^ 4) * b
            * (negDist n q).infNormSq f) := by
    rw [hpullD]
    exact mul_le_mul_of_nonneg_left hDfam hnn32
  -- part E: the order-zero energies
  have hEsum : ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
      (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
      ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
    calc ∑ i ∈ B, ∑ j ∈ S i, (jInner (rectSmooth n q R (C i j) f)
          (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re
        ≤ ∑ i ∈ B, ∑ j ∈ S i, (R / 4 * jNormSq f) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            re_jInner_rectOp_rectSmooth_le hR0 (C i j) f
      _ ≤ (n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f) := by
          refine sum_sum_const_le B S (R / 4 * jNormSq f) hcardB hcardS ?_
          exact mul_nonneg (div_nonneg hR0.le (by norm_num)) (jNormSq_nonneg f)
  have hnn192E : 0 ≤ 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg _)
  have hpullE : ∑ i ∈ B, ∑ j ∈ S i, (192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2
          * (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
      = 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * ∑ i ∈ B, ∑ j ∈ S i,
          (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re :=
    sum_sum_mul_left_eq (192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2) B S
      (fun i j => (jInner (rectSmooth n q R (C i j) f)
        (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
  have hPE : ∑ i ∈ B, ∑ j ∈ S i, (192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2
          * (jInner (rectSmooth n q R (C i j) f)
            (rectOp n q (C i j) * rectSmooth n q R (C i j) f)).re)
      ≤ 48 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) * jNormSq f := by
    rw [hpullE]
    have hmul := mul_le_mul_of_nonneg_left hEsum hnn192E
    have hrw : 192 * q.p ^ 2 * (R⁻¹ : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) * (R / 4 * jNormSq f))
        = 48 * q.p ^ 2 * (n : ℝ) ^ 2 * (R⁻¹ : ℝ) * jNormSq f := by
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hR0
      field_simp
      ring
    rwa [hrw] at hmul
  -- part F: the error terms
  have hc1 : 0 ≤ 6 * q.p * (4 * (n : ℝ)) + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 := by
    have hp : 0 ≤ q.p := q.pos.le
    have hn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q.p)) (sq_nonneg (4 * (n : ℝ))))
  have hcerr2 : 0 ≤ 120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ)) :=
    add_nonneg (mul_nonneg (by norm_num) hc1)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg q.pos.le 3)) (by positivity))
  have hnnF : 0 ≤ 4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
      * (negDist n q).infNormSq f :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcerr2)
      hb0) ((negDist n q).infNormSq_nonneg f)
  have hPF : ∑ i ∈ B, ∑ j ∈ S i, (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
          * (negDist n q).infNormSq f)
      ≤ (n : ℝ) * (n : ℝ) * (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
          + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
          * (negDist n q).infNormSq f) :=
    sum_sum_const_le B S (4 * (R⁻¹ : ℝ) ^ 2 * (120 * (6 * q.p * (4 * (n : ℝ))
      + 4 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2) + 32 * q.p ^ 3 * (4 * (n : ℝ))) * b
      * (negDist n q).infNormSq f) hcardB hcardS hnnF
  -- combine the six parts
  refine hsum.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hPA hPB)
    hPC) hPD) hPE) hPF).trans (le_of_eq ?_))
  ring

end QuantumQueryProblems.FourCycle.Improved
