import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Bucket

set_option linter.style.header false

/-!
# Signed extraction with different mark bounds

The agreement term is charged at the original mark bound R and the
neighbor term at the smaller active mark bound r. Only negative inputs
need to satisfy the latter bound, so no active count check is required.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset ActiveVolume

namespace Active

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : (V → Bool) → V → Bool} {a r ρ U : ℝ}

open FiveEighths.Signed

theorem wide_factor {X Y : Type} {B : ℝ} (e : Local F B) (hB : 0 ≤ B)
    {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}
    (fixed : ∀ x, ∀ i ∈ C, x i = F x i)
    {l : X → V → Bool} {r : Y → V → Bool} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (w : ∀ y, Hit G A C (F (r y))) (d : V → ℝ) {R R' D T L : ℝ}
    (hR : 0 ≤ R) (hRR : R ≤ R') (hD : 0 ≤ D) (hT : 0 < T) (hL : 0 ≤ L)
    (hdegree : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) (hd : ∀ u ∈ C, T ≤ d u)
    (hl : ∀ x, ((markedIn A (F (l x))).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (F (r y))).card : ℝ) ≤ R')
    (hneg : ∀ x, ¬ HasCollision G (F (l x)))
    (hres : ∀ x, residual G A C d (F (l x)) ≤ L) :
    Factor l r (fun _ _ => 1)
      (B * (2 * p * Real.sqrt (A.card * R') + Real.sqrt A.card +
        Real.sqrt (R * D / (p * T ^ 2))) + Real.sqrt L) := by
  have h₀ := complement_factor hp hp' A (fun x => F (l x)) (fun y => F (r y))
    (hR.trans hRR) (fun x => (hl x).trans hRR) hr
  have h₁ := row_factor hp hp' (fun x => F (l x)) w
  have h₂ := neighbor_factor (l := fun x => F (l x)) hp hp' w d hR hD hT hdegree hd hl
  have h₃ := column_factor l r (l := fun x => F (l x)) (r := fun y => F (r y))
    (fun x => fixed (l x)) (fun y => fixed (r y)) hp hp' w d hL hneg hres
  refine ((e.substitute hB (l := l) (r := r) ((h₀.add h₁).add h₂)).add h₃).congr
    fun x y => ?_
  by_cases h : F (l x) (w y).row = true
  · simp only [ite_eq_left h]
    ring
  · simp [h]


def wideCharge (a b B r R D τ θ δ p : ℝ) (last : Bool) :=
  B * (2 * p * Real.sqrt (a * R) + Real.sqrt a + Real.sqrt (r * D / (p * τ ^ 2))) +
    Real.sqrt (9 * (b * (1 + extra τ last) + θ / τ ^ 2 * (4 * r * δ)))

def wideQueries (a b B r R D τ θ δ p : ℝ) (last : Bool) (l : ℕ) :=
  4 * l * ⌊8192 * (1 + wideCharge a b B r R D τ θ δ p last)⌋₊


variable {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}
variable {R θ D τ δ : ℝ}

theorem wide_test (bip : Sides G A C) {F : (V → Bool) → V → Bool} {B p : ℝ}
    (d : Local F B) (fixed : ∀ x, ∀ u ∈ C, x u = F x u)
    (w : V → ℝ) (last : Bool) (hB : 0 ≤ B) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hD : 0 ≤ D)
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p ≤ 1)
    (hdeg : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) {l : ℕ} (hl : 1 ≤ l) :
    Procedure (wideQueries A.card C.card B r R D τ θ δ p last l) ((1 / 2) ^ l)
      (fun x => ((markedIn A (F x)).card : ℝ) ≤ R ∧ Thin G A C (F x) ∧
        (¬HasCollision G (F x) → Eligible G A C r θ δ w (F x)))
      (fun x => Progress G A C r τ δ w last (F x)) := by
  classical
  let S := estimate G A C r w
  let L := kept G S C τ last
  let N := {x : V → Bool // ¬HasCollision G (F x) ∧ Eligible G A C r θ δ w (F x)}
  let Y := {x : V → Bool // signedPositive G A (C \ L) (F x) ∧
    ((markedIn A (F x)).card : ℝ) ≤ R}
  have hR := hr.trans hrR
  have hex : 0 ≤ extra τ last := by unfold extra; split <;> positivity
  have hf : Factor (fun x : N => x.1) (fun y : Y => y.1) (fun _ _ => 1)
      (wideCharge A.card C.card B r R D τ θ δ p last) := by
    refine wide_factor d hB (fun x u hu => fixed x u (mem_sdiff.mp hu).1)
      hp hp' (fun y => hitOfPositive y.2.1) (floorPred G S τ) hr hrR hD hτ (by positivity)
      (fun u hu => hdeg u (mem_sdiff.mp hu).1) (fun u _ => le_max_left _ _)
      (fun x => x.2.2.1) (fun y => y.2.2) (fun x => x.2.1) ?_
    intro x
    obtain ⟨ha, hc⟩ := x.2.2.2.2 x.2.1
    exact floor_residual bip S last (F x.1) hτ hθ hc (ha.prediction bip hr hδ x.2.2.1)
  obtain ⟨P, hP, hn, hy⟩ := hf.realizesAmplified (by unfold wideCharge; positivity) hl
  refine Procedure.test hP id (by positivity) fun x hx i hi => ?_
  by_cases hc : HasCollision G (F x)
  · obtain ⟨u, hu, v, hv, e, hxu, hxv, huv⟩ := hx.2.1.positive bip hc
    have huL : u ∉ L := by
      intro h
      have hlast : last = false := by
        cases last
        · rfl
        · simp [L, kept] at h
      exact hi ⟨fun h' => (h' hc).elim, fun _ => Or.inr ⟨hlast,
        ⟨u, v, ⟨e, fun he => (mem_sdiff.mp he).2 h,
          fun he => disjoint_left.mp bip.disj hv (mem_sdiff.mp he).1⟩, hxu, hxv⟩⟩⟩
    have hi' : i = false := by
      cases i
      · rfl
      · exact (hi ⟨fun h' => (h' hc).elim, fun _ => Or.inl rfl⟩).elim
    subst i
    exact ⟨⟨fun h' => (h' hc).elim, fun _ => Or.inl rfl⟩,
      hy ⟨x, ⟨u, mem_sdiff.mpr ⟨hu, huL⟩, v, hv, e, hxu, hxv, huv⟩, hx.1⟩⟩
  · have hx := hx.2.2 hc
    have hv : (markedVol (remainder G A C r τ w last) A (F x) : ℝ) ≤
        C.card * τ + Real.sqrt (C.card * (4 * r * δ)) := by
      refine (bip.vol_low (F x) L).trans ?_
      have he := (hx.2.2 hc).1.prediction bip hr hδ hx.1
      have hle : L ⊆ lowSet G S C τ := by
        unfold L kept
        split
        · exact empty_subset _
        · exact Subset.refl _
      exact (sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => by positivity)).trans
        ((ls_low_sum_le G S C (F x) hτ.le).trans
          (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity)))))
    have hi' : i = true := by
      cases i
      · exact (hi ⟨fun _ => ⟨rfl, hv⟩, fun h => (hc h).elim⟩).elim
      · rfl
    subst i
    exact ⟨⟨fun _ => ⟨rfl, hv⟩, fun h => (hc h).elim⟩, hn ⟨x, hc, hx⟩⟩

end Active

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
