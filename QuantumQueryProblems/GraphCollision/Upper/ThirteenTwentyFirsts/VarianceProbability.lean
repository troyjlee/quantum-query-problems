import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceControl

set_option linter.style.header false

/-!
# Probability of a large coordinate error

The estimate uses two independent Bernoulli samples. A single pair of
samples works for every row with its own mean and error scale. The
failure probability proved here is per row, before taking medians.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths

variable {Ω : Type} [Fintype Ω]
variable {P F R h U W : ℝ}

theorem proxy_bound (hp : 1 ≤ P) (hh : 0 < h) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    100 * P * (h * (h + U)) + 4 * W ≤ 104 * P * proxy h U W ^ 2 := by
  have h1 : h * (h + U) ≤ proxy h U W ^ 2 := by
    rw [sq]
    unfold proxy
    have hx := Real.sqrt_nonneg W
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : W ≤ proxy h U W ^ 2 := by
    calc
      _ = Real.sqrt W ^ 2 := (Real.sq_sqrt hw).symm
      _ ≤ _ := by
        unfold proxy
        gcongr
        linarith
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ P by positivity),
    h2,le_mul_of_one_le_left (sq_nonneg (proxy h U W)) hp]

theorem batch_failure {p f : Ω → ℝ} {μ x : ℝ}
    (hprob : ∀ i, 0 ≤ p i)
    (hp : 1 ≤ P) (hh : 0 < h) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hf : 0 < F) (hr : 10000 * P * F ^ 2 ≤ R)
    (bias : 2 * F * |μ - x| ≤ h)
    (variance : R * avg p (fun i => (f i - μ) ^ 2) ≤ 100 * P * (h * (h + U)) + 4 * W) :
    ∑ i, (if proxy h U W < F * |f i - x| then p i else 0) ≤ 1 / 16 := by
  have h0 : 0 < proxy h U W := by unfold proxy; positivity
  have hle : h ≤ proxy h U W := by unfold proxy; linarith [Real.sqrt_nonneg W]
  have hpos : 0 ≤ avg p (fun i => (f i - μ) ^ 2) :=
    sum_nonneg fun i _ => mul_nonneg (hprob i) (sq_nonneg _)
  have h1 : (∑ i, if proxy h U W < F * |f i - x| then p i else 0) * proxy h U W ^ 2 ≤
      4 * F ^ 2 * avg p (fun i => (f i - μ) ^ 2) := by
    rw [sum_mul,avg,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi := hprob i
    split
    next hbad =>
      have hstep : proxy h U W ≤ 2 * F * |f i - μ| := by
        linarith only [hbad,hle,bias,
          mul_le_mul_of_nonneg_left (abs_sub_le (f i) μ x) hf.le]
      have hsq := pow_le_pow_left₀ h0.le hstep 2
      rw [mul_pow,sq_abs] at hsq
      linarith only [mul_le_mul_of_nonneg_left hsq hi]
    · rw [zero_mul]
      positivity
  apply le_of_mul_le_mul_right _ (show 0 < P * proxy h U W ^ 2 by positivity)
  have h2 := (mul_le_mul_of_nonneg_right hr hpos).trans
    (variance.trans (proxy_bound hp hh hu hw))
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ P by positivity), h2,
    show 0 ≤ P * proxy h U W ^ 2 by positivity]

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]

/-- Error scale computed from the graph and counts *before* the last removal. -/
def allowance (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (y : V → ℝ)
    (θ M A₀ B₀ h : ℝ) :=
  proxy h (∑ u ∈ G.neighborFinset i, y u ^ 2)
    (globalPart (G.neighborFinset i) (rowCodegree G) θ A₀ B₀ (split θ M h) y)

theorem graph_failure {θ M H A₀ B₀ Z ρ : ℝ} (sub : G ≤ G₀) {T W B : Finset V}
    {J : Finset V} (hj : J ⊆ T) (ht : T ⊆ W) {i : V} (hi : G₀.neighborFinset i ⊆ B)
    {z z₀ : V → ℝ} (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ Z)
    (hz₀ : ∀ u ∈ B, z₀ u ≤ Z)
    (bounds : Bounds θ M H A₀ B₀ h) (hp : 1 ≤ P)
    (hzp : 0 ≤ Z) (hz1 : Z ≤ P * H) (hz2 : Z ^ 2 ≤ P * H ^ 2)
    (tail : Tail B (rowCodegree G₀) (split θ M h) P A₀ B₀)
    (mass : ∑ j ∈ J, rowCodegree G i j ^ 2 ≤ 5 * M)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 1 ≤ R) (hr : R ≤ θ * ρ)
    (hF : 0 < F) (hRF : 10000 * P * F ^ 2 ≤ R)
    (hk : ∀ u ∈ G.neighborFinset i, prediction G T u ≤ θ)
    (hzθ : ∀ u ∈ G.neighborFinset i, z u ≤ θ)
    (homit : 2 * F * (2 * θ * ∑ j ∈ T \ J, rowCodegree G i j) ≤ h) :
    (∑ w, if allowance G₀ i (fun u => |prediction G₀ W u - z₀ u|) θ M A₀ B₀ h <
      F * |batch (G.neighborFinset i) (estimate ρ J (entry G) z) w -
          ∑ u ∈ G.neighborFinset i, (prediction G T u - z u) ^ 2|
      then twice (law ρ) w else 0) ≤ 1 / 16 := by
  let y := fun u => |prediction G₀ W u - z₀ u|
  have var := graph_variance sub (hj.trans ht) hi hz hz₀ bounds hp hzp hz1 hz2 tail mass
    hρ hρ' hR hr
  have hprob (w : (V → Bool) × (V → Bool)) : 0 ≤ twice (law ρ) w :=
    mul_nonneg (law_nonneg hρ.le hρ' _) (law_nonneg hρ.le hρ' _)
  have bias := (mul_le_mul_of_nonneg_left
    (omission_bias hj i z hk (fun u hu =>
      ⟨(hz u (hi (rect_neighbors_mono sub i hu))).1,hzθ u hu⟩))
    (show 0 ≤ 2 * F by positivity)).trans homit
  have hlow := batch_failure hprob hp bounds.h_pos (by positivity)
    (globalPart_nonneg _ _ _ _ bounds.A_pos bounds.B_pos y) hF hRF bias var
  have hmono := proxy_mono sub bounds.A_pos bounds.B_pos θ (split θ M h) h y i
  refine le_trans (sum_le_sum fun w _ => ?_) hlow
  unfold allowance
  split_ifs with hbad hbad'
  · exact le_rfl
  · exact (hbad' (hmono.trans_lt hbad)).elim
  · exact hprob _
  · exact le_rfl

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
