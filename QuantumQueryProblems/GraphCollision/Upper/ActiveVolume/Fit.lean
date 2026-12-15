import QuantumQueryProblems.GraphCollision.Upper.ActiveVolume.Filter
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Reduction
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Thin

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# From a one-sided estimate to a quantum test of filtered marks

The coefficients may underestimate the true gradient arbitrarily at unmarked
rows. This allows high codegrees to be omitted after filtering. The last
round floors every prediction and tests the entire graph.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ActiveVolume

open QuantumQueryComplexity Finset FiveEighths FiveEighths.Signed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}
variable {r θ D τ δ E : ℝ}

noncomputable section

def estimate (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (r : ℝ) (w : V → ℝ) := psiMin G C A 0 r w

def Accurate (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (δ : ℝ) (w : V → ℝ) (x : V → Bool) : Prop :=
  (∀ v ∈ A, w v - coefSum G v (A ∩ marked x) ≤ δ) ∧
  (∀ v ∈ A ∩ marked x, (coefSum G v (A ∩ marked x) : ℝ) - w v ≤ δ)

theorem Accurate.prediction (bip : Sides G A C) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    {w : V → ℝ} {x : V → Bool} (h : Accurate G A δ w x)
    (hc : ((markedIn A x).card : ℝ) ≤ r) :
    ∑ u ∈ C, ((nbrCount G (estimate G A C r w) u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤
      4 * r * δ := by
  rw [markedIn_eq] at hc
  refine oneSide_sqErr_le_asymmetric G C A bip.disj.symm (fun u v e => (bip.bip _ _ e).symm)
    x w hc hδ ?_ ?_ (psiMin_spec G C A le_rfl hr w)
  · intro v hv
    rw [bip.sumErr_eq x w hv]
    exact h.1 v hv
  · intro v hv
    rw [bip.sumErr_eq x w (mem_inter.mp hv).1, neg_sub]
    exact h.2 v hv

def kept (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V)
    (τ : ℝ) (last : Bool) := if last then ∅ else lowSet G S C τ

lemma kept_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V)
    (τ : ℝ) (last : Bool) : kept G S C τ last ⊆ C := by
  cases last
  · exact filter_subset _ _
  · exact empty_subset _

/-- Overhead from flooring is only needed in the last round. -/
def extra (τ : ℝ) (last : Bool) : ℝ := if last then τ else 0

private lemma floor_term {k : ℕ} {z : ℝ} {last : Bool}
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hcap : (k : ℝ) ≤ θ)
    (h : last = true ∨ τ ≤ z) :
    (k : ℝ) * (1 - ((k : ℝ) - 1) / max τ z) ^ 2 ≤
      9 * (1 + extra τ last + θ / τ ^ 2 * (z - k) ^ 2) := by
  have hex : 0 ≤ extra τ last := by unfold extra; split <;> positivity
  have hk : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.eq_zero_or_pos k)
  have he := residual_term hk hθ hτ (le_max_left τ z) hcap
  rcases le_total τ z with hz | hz
  · rw [max_eq_right hz] at *
    linarith
  rw [max_eq_left hz] at *
  rcases le_total τ (k : ℝ) with hl | hl
  · have e := mul_le_mul_of_nonneg_left (show (τ - k) ^ 2 ≤ (z - k) ^ 2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hl)])
      (show 0 ≤ θ / τ ^ 2 by positivity)
    linarith
  rcases h with h | h
  · rw [h, show extra τ true = τ from rfl]
    have hn : 0 ≤ θ / τ ^ 2 * (z - k) ^ 2 := by positivity
    rcases hk with hk | hk
    · rw [hk, zero_mul]
      positivity
    have h₁ : 0 ≤ ((k : ℝ) - 1) / τ := div_nonneg (sub_nonneg.mpr hk) hτ.le
    have h₂ : ((k : ℝ) - 1) / τ ≤ 1 := (div_le_iff₀ hτ).mpr (by linarith)
    have h₃ : (1 - ((k : ℝ) - 1) / τ) ^ 2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h₂) (sub_le_self 1 h₁)
    nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (k : ℝ) by positivity)]
  · rw [le_antisymm hz h]
    linarith

def floorPred (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (τ : ℝ)
    (u : V) := max τ (nbrCount G S u : ℝ)

theorem floor_residual (bip : Sides G A C) (S : Finset V) (last : Bool)
    (x : V → Bool) (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (cap : ∀ u ∈ C, ((markedNbrs G A x u).card : ℝ) ≤ θ)
    (err : ∑ u ∈ C, ((nbrCount G S u : ℝ) - nbrCount G (marked x) u) ^ 2 ≤ E) :
    residual G A (C \ kept G S C τ last) (floorPred G S τ) x ≤
      9 * (C.card * (1 + extra τ last) + θ / τ ^ 2 * E) := by
  have hex : 0 ≤ extra τ last := by unfold extra; split <;> positivity
  have he (u : V) (hu : u ∈ C) :
      markedNbrs G A x u = G.neighborFinset u ∩ marked x := by
    ext v
    simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, bip.col hu h.1, h.2⟩⟩
  have hsum := mul_le_mul_of_nonneg_left err (show 0 ≤ θ / τ ^ 2 by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) hsum) (by norm_num : (0 : ℝ) ≤ 9))
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun _ _ _ => by positivity))
  intro u hu
  obtain ⟨hc, hn⟩ := mem_sdiff.mp hu
  have hor : last = true ∨ τ ≤ (nbrCount G S u : ℝ) := by
    cases last
    · exact Or.inr (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hc, h⟩)).le
    · exact Or.inl rfl
  have ht := floor_term hτ hθ (cap u hc) hor
  rw [he u hc] at ht
  unfold coeff
  rw [he u hc]
  exact ht


def signedCharge (a b B r D τ θ δ p : ℝ) (last : Bool) :=
  B * (2 * p * Real.sqrt (a * r) + Real.sqrt a + Real.sqrt (r * D / (p * τ ^ 2))) +
    Real.sqrt (9 * (b * (1 + extra τ last) + θ / τ ^ 2 * (4 * r * δ)))

def scheduleQueries (a b B r D τ θ δ p : ℝ) (last : Bool) (l : ℕ) :=
  4 * l * ⌊8192 * (1 + signedCharge a b B r D τ θ δ p last)⌋₊

abbrev remainder (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (r τ : ℝ) (w : V → ℝ) (last : Bool) :=
  isolate G (C \ kept G (estimate G A C r w) C τ last)

def Eligible (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V) (r θ δ : ℝ)
    (w : V → ℝ) (x : V → Bool) : Prop :=
  ((markedIn A x).card : ℝ) ≤ r ∧ Thin G A C x ∧
    (¬ HasCollision G x → Accurate G A δ w x ∧
      ∀ u ∈ C, ((markedNbrs G A x u).card : ℝ) ≤ θ)

def Progress (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V)
    (r τ δ : ℝ) (w : V → ℝ) (last : Bool) (x : V → Bool) (found : Bool) : Prop :=
  (¬ HasCollision G x → found = false ∧
    (markedVol (remainder G A C r τ w last) A x : ℝ) ≤
      C.card * τ + Real.sqrt (C.card * (4 * r * δ))) ∧
  (HasCollision G x → found = true ∨
    (last = false ∧ HasCollision (remainder G A C r τ w last) x))

/-- A fixed-budget algorithm for one filtered bucket, including its last round. -/
theorem filteredTest (bip : Sides G A C) {F : (V → Bool) → V → Bool} {B p : ℝ}
    (d : Local F B) (fixed : ∀ x, ∀ u ∈ C, x u = F x u)
    (w : V → ℝ) (last : Bool) (hB : 0 ≤ B) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p ≤ 1)
    (hdeg : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) {l : ℕ} (hl : 1 ≤ l) :
    Procedure (scheduleQueries A.card C.card B r D τ θ δ p last l) ((1 / 2) ^ l)
      (fun x => Eligible G A C r θ δ w (F x))
      (fun x => Progress G A C r τ δ w last (F x)) := by
  classical
  let S := estimate G A C r w
  let L := kept G S C τ last
  let N := {x : V → Bool // ¬HasCollision G (F x) ∧ Eligible G A C r θ δ w (F x)}
  let Y := {x : V → Bool // signedPositive G A (C \ L) (F x) ∧
    ((markedIn A (F x)).card : ℝ) ≤ r}
  have hex : 0 ≤ extra τ last := by unfold extra; split <;> positivity
  have hf : Factor (fun x : N => x.1) (fun y : Y => y.1) (fun _ _ => 1)
      (signedCharge A.card C.card B r D τ θ δ p last) := by
    refine d.factor hB (fun x u hu => fixed x u (mem_sdiff.mp hu).1)
      hp hp' (fun y => hitOfPositive y.2.1) (floorPred G S τ) hr hD hτ (by positivity)
      (fun u hu => hdeg u (mem_sdiff.mp hu).1) (fun u _ => le_max_left _ _)
      (fun x => x.2.2.1) (fun y => y.2.2) (fun x => x.2.1) ?_
    intro x
    obtain ⟨ha, hc⟩ := x.2.2.2.2 x.2.1
    exact floor_residual bip S last (F x.1) hτ hθ hc (ha.prediction bip hr hδ x.2.2.1)
  obtain ⟨P, hP, hn, hy⟩ := hf.realizesAmplified (by unfold signedCharge; positivity) hl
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
  · have hv : (markedVol (remainder G A C r τ w last) A (F x) : ℝ) ≤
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

end
end QuantumQueryProblems.GraphCollision.Upper.ActiveVolume
