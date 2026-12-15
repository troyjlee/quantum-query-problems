import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicProcedure

set_option linter.style.header false

/-!
# Enlarging the frozen set of row pairs

The exceptional-row measurement controls the energy only below the first
threshold. The deterministic tail supplies the energy in the interval
between the two thresholds. The second threshold has a smaller omitted
mass, as needed for the cubic estimate.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset Variance

variable {V : Type} {P θ M u v x w c : ℝ} {L : ℕ}

def band (x u v : ℝ) := if x < v then if u ≤ x then x ^ 2 else 0 else 0

def layer (x u v : ℝ) := if u < v then if u ≤ x then 2 * u * x else 0 else 0

theorem layer_nonneg (hx : 0 ≤ x) (hu : 0 ≤ u) (v : ℝ) : 0 ≤ layer x u v := by
  unfold layer
  split_ifs <;> positivity

theorem band_dyadic (hx : 0 ≤ x) (hu : 0 < u) (hv : x < u * 2 ^ L) (w : ℝ) :
    band x u w ≤ ∑ j ∈ range L, layer x (u * 2 ^ j) w := by
  induction L with
  | zero =>
    rw [pow_zero,mul_one] at hv
    simp [band,hv.not_ge]
  | succ L ih =>
    rw [sum_range_succ]
    rcases lt_or_ge x (u * 2 ^ L) with h | h
    · exact le_add_of_le_of_nonneg (ih h) (layer_nonneg hx (by positivity) w)
    have h0 := sum_nonneg (s := range L) fun j _ => layer_nonneg hx
      (show 0 ≤ u * 2 ^ j by positivity) w
    by_cases h' : x < w ∧ u ≤ x
    · refine le_add_of_nonneg_of_le h0 ?_
      rw [band,layer,ite_eq_left h'.1,ite_eq_left h'.2,ite_eq_left (h.trans_lt h'.1),
        ite_eq_left h]
      rw [pow_succ,← mul_assoc] at hv
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hx
    · have hb : band x u w = 0 := by unfold band; split_ifs <;> tauto
      rw [hb]
      exact add_nonneg h0 (layer_nonneg hx (by positivity) w)

theorem band_bound (A : Finset V) (f : V → ℝ)
    (hf : ∀ i ∈ A, 0 ≤ f i) (hcap : ∀ i ∈ A, f i < u * 2 ^ L)
    (hu : 0 < u) (hc : 0 < c) (hM : 0 < M)
    (hv : 0 ≤ v) (hvM : v ≤ u * M)
    (hp : 128 ≤ P) (hl : (L : ℝ) ≤ P)
    (tail : ∀ z, u ≤ z → ∑ i ∈ A with z ≤ f i, f i ≤ (c + v / z ^ 2) / P ^ 2500) :
    ∑ i ∈ A, band (f i) u (M / c) ≤ M := by
  have hp' : 1 ≤ P := by linarith
  refine (sum_le_sum fun i hi => band_dyadic (hf i hi) hu (hcap i hi) (M / c)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range L, 4 * M / P ^ 2500 := by
      refine sum_le_sum fun j _ => ?_
      let z := u * 2 ^ j
      have hz : u ≤ z := le_mul_of_one_le_right hu.le (one_le_pow₀ (by norm_num))
      have hz' := hu.trans_le hz
      unfold layer
      rw [sum_ite_irrel]
      split
      next h =>
        rw [← sum_filter,← mul_sum]
        refine (mul_le_mul_of_nonneg_left (tail z hz) (by positivity : 0 ≤ 2 * z)).trans ?_
        have h1 := (lt_div_iff₀ hc).mp h
        have h2 : v / z ≤ M := (div_le_iff₀ hz').mpr (hvM.trans
          (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hz hM.le))
        change z * c < M at h1
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [show 2 * z * (c + v / z ^ 2) = 2 * (z * c) + 2 * (v / z) by field_simp]
        linarith
      · rw [sum_const_zero]
        positivity
    _ = 4 * L * M / P ^ 2500 := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),mul_comm M]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (by linarith : (4 : ℝ) ≤ P) hl (by positivity) (by positivity)).trans
          (by rw [← sq]; exact pow_le_pow_right₀ hp' (by decide))) hM.le

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {m s t e d D C h : ℝ}

def partners (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (w : ℝ) (i : V) :=
  A.filter fun j => rowCodegree G i j < w

/-- Structural data on the public graph after deleting rectangles. -/
structure Pruned (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (P d C s θ e : ℝ) : Prop where
  energy : ∀ i ∈ A, ∑ j ∈ A, rowCodegree G i j ^ 2 ≤ (e ^ 2 / θ) / (s ^ 2 * P ^ 501)
  tail : ∀ i ∈ A, ∀ z, C ≤ z → ∑ j ∈ A with z ≤ rowCodegree G i j, rowCodegree G i j ≤
    (d * C + d ^ 2 * s ^ 2 * C ^ 3 / z ^ 2) / P ^ 2500

theorem Pruned.middle (p : Pruned G A P d C s θ e) (pre : Preliminary d D C s θ e)
    (hd : 0 < d) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hp : 128 ≤ P) (hl : (L : ℝ) ≤ P) (hL : (Fintype.card V : ℝ) < 2 ^ L)
    {i : V} (hi : i ∈ A) :
    ∑ j ∈ A, band (rowCodegree G i j) (e / θ) (e ^ 2 / θ / (d * C)) ≤ e ^ 2 / θ := by
  have h0 : C ≤ e / θ := (le_div_iff₀ hθ).mpr (by rw [mul_comm]; exact pre.threshold)
  have he := pre.pos
  have h1 : d ^ 2 * s ^ 2 * C ^ 3 ≤ e / θ * (e ^ 2 / θ) := by
    field_simp
    linarith only [pre.tail_two]
  refine band_bound A (rowCodegree G i) (fun _ _ => Nat.cast_nonneg _) ?_ (by positivity)
    (by positivity) (by positivity) (by positivity) h1 hp hl
    (fun z hz => p.tail _ hi z (h0.trans hz))
  · intro j _
    exact lt_of_le_of_lt (by exact_mod_cast card_le_univ (commonNeighbors G i j))
      (hL.trans_le (le_mul_of_one_le_left (by positivity) (hC.trans h0)))

theorem Pruned.omitted (p : Pruned G A P d C s θ e) (pre : Preliminary d D C s θ e)
    (hc : Cubic d D C s θ e h) (hd : 0 < d) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hp : 128 ≤ P) {i : V} (hi : i ∈ A) :
    2 * P ^ 820 * (2 * θ * ∑ j ∈ A \ partners G A (e ^ 2 / θ / (d * C)) i,
      rowCodegree G i j) ≤ h := by
  have hp' : 1 ≤ P := by linarith
  have he := pre.pos
  let w := e ^ 2 / θ / (d * C)
  have h0 : C ≤ e / θ := (le_div_iff₀ hθ).mpr (by rw [mul_comm]; exact pre.threshold)
  have h1 : e / θ ≤ w := by unfold w; field_simp; exact pre.tail_one
  have h2 : d ^ 2 * s ^ 2 * C ^ 3 / w ^ 2 ≤ d * C := by
    have hw : 0 < w := (by positivity : 0 < e / θ).trans_le h1
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ e ^ 3 / θ ^ 2 := (le_div_iff₀ (by positivity)).mpr pre.tail_two
      _ = e * (e ^ 2 / θ) / θ := by ring
      _ ≤ (e ^ 2 / θ) * w :=
        (by rw [show e * (e ^ 2 / θ) / θ = (e ^ 2 / θ) * (e / θ) by ring]; gcongr)
      _ = _ := by unfold w; field_simp
  have h3 : A \ partners G A w i = A.filter fun j => w ≤ rowCodegree G i j := by
    ext j
    simp [partners]
    tauto
  change 2 * P ^ 820 * (2 * θ * ∑ j ∈ A \ partners G A w i, rowCodegree G i j) ≤ h
  rw [h3]
  have h4 := (p.tail i hi w (h0.trans h1)).trans
    (div_le_div_of_nonneg_right (add_le_add le_rfl h2) (by positivity))
  refine le_trans ?_ hc.dc
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * θ))
      (by positivity : 0 ≤ 2 * P ^ 820)) ?_
  have hm : 8 * P ^ 820 ≤ P ^ 2500 := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ P)
      (by positivity : 0 ≤ P ^ 820)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp' (by decide)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ θ * d * C)]

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
