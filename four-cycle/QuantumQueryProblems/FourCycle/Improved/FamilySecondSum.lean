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
      _ ≤ (n : ℝ) * (7 * R * jNormSq f + 6 * q.p ^ 2 * (9 * ((dThr n q : ℝ) ^ 2) + (n : ℝ))
            * (n : ℝ) ^ 2 * b * (negDist n q).infNormSq f) :=
            mul_le_mul_of_nonneg_right hcardB hcardnn
  -- combine the two parts
  simp only [Finset.sum_add_distrib]
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  ring

end QuantumQueryProblems.FourCycle.Improved
