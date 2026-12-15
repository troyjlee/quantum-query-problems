import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceTrim

set_option linter.style.header false

/-!
# The preliminary fit supplies both global controls

The names of the row and column sets refer to the graph immediately before
the centered estimate. Its public graph parameters can be larger.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {θ P L M E R d D C s e h a : ℝ}

theorem control_of_fit (bip : Sides G A B)
    (hc : Cubic d D C s θ e h)
    (hD : 0 < D) (hC : 0 < C) (hs : 0 < s) (hs1 : s ^ 2 ≤ 1)
    (ha : (A.card : ℝ) ≤ a) (hp : 1 ≤ P) (he : P ^ 2 ≤ E)
    (hr : 0 ≤ R) (hre : R ≤ E)
    (tail : Tail B (rowCodegree G) L R (D * C) (D ^ 2 * s ^ 2 * C ^ 3))
    (degree : ∀ u ∈ B, (G.degree u : ℝ) ≤ P * D)
    (y : V → ℝ) (fit : ∑ u ∈ B, y u ^ 2 ≤ rowCap a s P * e / E ^ 2) :
    Control A (fun i => ∑ u ∈ G.neighborFinset i, y u ^ 2)
      (fun i => globalPart (G.neighborFinset i) (rowCodegree G) θ (D * C)
        (D ^ 2 * s ^ 2 * C ^ 3) L y) a (rowCap a s P) h E := by
  have h1 := (one_le_pow₀ (n := 2) hp).trans he
  have ha0 := (Nat.cast_nonneg _).trans ha
  have hh := hc.pos
  have hrow : 0 ≤ rowCap a s P := by unfold rowCap; positivity
  refine ⟨fun _ _ => by positivity,
    fun i _ => globalPart_nonneg _ _ _ _ (by positivity) (by positivity) _,
    ha,hrow,hh,h1,?_,?_,?_⟩
  · unfold rowCap
    rw [mul_comm P]
    exact mul_le_mul (mul_le_of_le_one_right ha0 hs1)
      ((le_self_pow₀ hp (n := 2) (by decide)).trans he) (by positivity) ha0
  · calc
      _ ≤ P * D * ∑ u ∈ B, y u ^ 2 := sum_local_error bip degree y
      _ ≤ P * D * (rowCap a s P * e / E ^ 2) := mul_le_mul_of_nonneg_left fit (by positivity)
      _ = P ^ 2 * a * (s ^ 2 * D * e) / E ^ 2 := by unfold rowCap; ring
      _ ≤ E * a * h / E ^ 2 := by
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hc.he
          (by positivity : 0 ≤ P ^ 2 * a)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ha0) hh.le)) (sq_nonneg _)
      _ = _ := by field_simp
  · have hx : ∑ u ∈ B, y u ^ 2 ≤ (rowCap a s P / E ^ 2) * e :=
      fit.trans_eq (by ring)
    calc
      _ ≤ R * (rowCap a s P / E ^ 2) * h ^ 2 :=
        global_error bip hc tail hD hC hs hr (by positivity) hx
      _ ≤ E * (rowCap a s P / E ^ 2) * h ^ 2 := by gcongr
      _ = _ := by field_simp

omit [Fintype V] [DecidableEq V] in
theorem globalPart_mono {U W : Finset V} {A₀ B₀ : ℝ} (c : V → V → ℝ)
    (hU : U ⊆ W) (ha : 0 < A₀) (hb : 0 < B₀) (θ L : ℝ) (y : V → ℝ) :
    globalPart U c θ A₀ B₀ L y ≤ globalPart W c θ A₀ B₀ L y := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (share_nonneg ha hb))
  let f (u v : V) := if L ≤ c u v then y u ^ 2 else (0 : ℝ)
  have hf (u v : V) : 0 ≤ f u v := by unfold f; split <;> positivity
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ W, f u v := sum_le_sum fun u _ =>
      sum_le_sum_of_subset_of_nonneg hU (fun v _ _ => hf u v)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU (fun u _ _ => sum_nonneg fun v _ => hf u v)

theorem proxy_mono {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {A₀ B₀ : ℝ} (sub : G ≤ G₀)
    (ha : 0 < A₀) (hb : 0 < B₀) (θ L h : ℝ) (y : V → ℝ) (i : V) :
    proxy h (∑ u ∈ G.neighborFinset i, y u ^ 2)
      (globalPart (G.neighborFinset i) (rowCodegree G₀) θ A₀ B₀ L y) ≤
    proxy h (∑ u ∈ G₀.neighborFinset i, y u ^ 2)
      (globalPart (G₀.neighborFinset i) (rowCodegree G₀) θ A₀ B₀ L y) := by
  have hU := rect_neighbors_mono sub i
  exact add_le_add (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hU
      (fun _ _ _ => sq_nonneg _)))
    (Real.sqrt_le_sqrt (globalPart_mono _ hU ha hb θ L y))

theorem quadraticGradient_eq (bip : Sides G A B) (W : Finset V) {i : V} (hi : i ∈ A) :
    quadraticGradient G B W i =
      ∑ u ∈ G.neighborFinset i, (prediction G W u - (0 : ℝ)) ^ 2 := by
  rw [quadraticGradient,← sum_filter]
  have he : B.filter (fun u => G.Adj u i) = G.neighborFinset i := by
    ext u
    simp only [mem_filter,SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2.symm,fun h => ⟨bip.row hi h,h.symm⟩⟩
  simp only [he,sub_zero]

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
