import QuantumQueryProblems.FourCycle.Improved.ResolventSums

/-!
# Moving block operators past the resolvent (array identities, RESOLVENT §3)

The comparison argument of the improved bound propagates conditional differences through
the block resolvents. Let `H = varOp w` with nonnegative weights, `F = (I + H/R)⁻¹` the
resolvent at scale `R > 0`, and let `g = F b`. Then for **every** square block operator
`B` (in particular `B = D_i` and `B = D_j D_i`) the array identity of RESOLVENT §3 holds:

  `B g = F (B b) + R⁻¹ • (F ([H, B] g))`,

a direct consequence of the library's commutator identity `commutator_resolvent`
(`[B, F] = R⁻¹ F [H, B] F`) applied to `b`. At order one this reads
`D_i g = F (D_i b) + t F ([H, D_i] g)` and at order two
`D_j D_i g = F (D_j D_i b) + t F ([H, D_j D_i] g)` with `t = 1/R`, which is exactly the
manuscript's `𝓓_r g = F 𝓓_r b + t F 𝓡_r(g)` with `𝓡_r(g)` the array of commutators
`[H, D] g_C`. The order-two commutator expands by eq:splitcomm into the three terms
`A_j D_i + A_i D_j + [D_j, A_i]` (with `A_i = [D_i, H]`) bounded by `SecondComm.lean`.

Everything is stated for a general conditional-Bernoulli structure `μ : CondBern ι` on an
arbitrary finite coordinate set `ι` and an arbitrary finite workspace `A`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-! ## The general array identity -/

/-- **The general array identity** (RESOLVENT §3): if `g = F b` then
`B g = F (B b) + R⁻¹ • (F ([H, B] g))` for every block operator `B`. This is the
library's `commutator_resolvent` (`B F − F B = R⁻¹ F [H, B] F`) applied to `b`,
rearranged; the manuscript's `𝓓_r g = F 𝓓_r b + t F 𝓡_r(g)` is the case
`B = D_i` (order one) and `B = D_j D_i` (order two). -/
theorem op_resolvent_vec_eq (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    {R : ℝ} (hR : 0 < R) (B : Matrix μ.dist.Supp μ.dist.Supp ℂ)
    (b g : JVec μ.dist.Supp A) (hg : resolvent R (μ.dist.varOp w) * b = g) :
    B * g = resolvent R (μ.dist.varOp w) * (B * b)
      + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
        * ((μ.dist.varOp w * B - B * μ.dist.varOp w) * g)) := by
  have hH : (μ.dist.varOp w).PosSemidef := μ.dist.varOp_posSemidef hw
  have h := commutator_resolvent hR hH B
  have hBF : B * resolvent R (μ.dist.varOp w)
      = resolvent R (μ.dist.varOp w) * B
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.varOp w * B - B * μ.dist.varOp w)
          * resolvent R (μ.dist.varOp w)) := by
    rw [← h]
    abel
  calc B * g = (B * resolvent R (μ.dist.varOp w)) * b := by
        rw [← hg, ← Matrix.mul_assoc]
    _ = (resolvent R (μ.dist.varOp w) * B) * b
        + (((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * (μ.dist.varOp w * B - B * μ.dist.varOp w)
          * resolvent R (μ.dist.varOp w))) * b := by
        rw [hBF, Matrix.add_mul]
    _ = resolvent R (μ.dist.varOp w) * (B * b)
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * ((μ.dist.varOp w * B - B * μ.dist.varOp w) * g)) := by
        rw [Matrix.mul_assoc (resolvent R (μ.dist.varOp w)) B b, Matrix.smul_mul,
          Matrix.mul_assoc (resolvent R (μ.dist.varOp w)
            * (μ.dist.varOp w * B - B * μ.dist.varOp w))
            (resolvent R (μ.dist.varOp w)) b,
          hg,
          Matrix.mul_assoc (resolvent R (μ.dist.varOp w))
            (μ.dist.varOp w * B - B * μ.dist.varOp w) g]

/-! ## The first and second difference identities -/

/-- **The order-one array identity**: if `g = F b` then
`D_i g = F (D_i b) + R⁻¹ • (F ([H, D_i] g))`. -/
theorem condDiff_resolvent_vec_eq (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    {R : ℝ} (hR : 0 < R) (i : ι) (b g : JVec μ.dist.Supp A)
    (hg : resolvent R (μ.dist.varOp w) * b = g) :
    μ.dist.condDiff i * g
      = resolvent R (μ.dist.varOp w) * (μ.dist.condDiff i * b)
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * ((μ.dist.varOp w * μ.dist.condDiff i
              - μ.dist.condDiff i * μ.dist.varOp w) * g)) :=
  op_resolvent_vec_eq μ w hw hR (μ.dist.condDiff i) b g hg

/-- **The order-two array identity**: if `g = F b` then
`D_j D_i g = F (D_j D_i b) + R⁻¹ • (F ([H, D_j D_i] g))`. The commutator
`[H, D_j D_i] = A_j D_i + A_i D_j + [D_j, A_i]` (eq:splitcomm, `A_i = [D_i, H]`) is bounded
by `SecondComm.lean`'s `jNormSq_comm_two_le`. -/
theorem condDiff_condDiff_resolvent_vec_eq (μ : CondBern ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    {R : ℝ} (hR : 0 < R) (i j : ι) (b g : JVec μ.dist.Supp A)
    (hg : resolvent R (μ.dist.varOp w) * b = g) :
    μ.dist.condDiff j * (μ.dist.condDiff i * g)
      = resolvent R (μ.dist.varOp w) * (μ.dist.condDiff j * (μ.dist.condDiff i * b))
        + ((R⁻¹ : ℝ) : ℂ) • (resolvent R (μ.dist.varOp w)
          * ((μ.dist.varOp w * (μ.dist.condDiff j * μ.dist.condDiff i)
              - μ.dist.condDiff j * μ.dist.condDiff i * μ.dist.varOp w) * g)) := by
  rw [← Matrix.mul_assoc (μ.dist.condDiff j) (μ.dist.condDiff i) g,
    ← Matrix.mul_assoc (μ.dist.condDiff j) (μ.dist.condDiff i) b]
  exact op_resolvent_vec_eq μ w hw hR (μ.dist.condDiff j * μ.dist.condDiff i) b g hg

end QuantumQueryProblems.FourCycle.Improved
