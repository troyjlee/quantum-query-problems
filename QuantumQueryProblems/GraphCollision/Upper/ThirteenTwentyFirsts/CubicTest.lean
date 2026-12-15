import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CubicFit
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Reduction
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Thin

set_option linter.style.header false

/-!
# The signed test after the cubic fit

Only the total error on small row supports is required on negatives.
An isolated collision is detected or is preserved in the low child.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths QuantumQueryComplexity

lemma weighted_term {z k : ℕ} {τ : ℝ} (hτ : 0 < τ) (hz : τ ≤ z) :
    (k : ℝ) * (1 - ((k : ℝ) - 1) / z) ^ 2 ≤
      1 + 4 * (k * ((z : ℝ) - k) ^ 2) / τ ^ 2 := by
  have hz' := hτ.trans_le hz
  rw [show 1 - ((k : ℝ) - 1) / z = ((z : ℝ) - k + 1) / z by field_simp; ring,
    div_pow, ← mul_div_assoc]
  rcases lt_trichotomy k z with h | h | h
  · have hle : (k : ℝ) + 1 ≤ z := by exact_mod_cast (show k + 1 ≤ z from h)
    have hsq : ((z : ℝ) - k + 1) ^ 2 ≤ 4 * ((z : ℝ) - k) ^ 2 := by
      nlinarith [sq_nonneg ((z : ℝ) - k - 1)]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [mul_left_comm (4 : ℝ)]
    gcongr
  · subst k
    norm_num
    have h1 : (1 : ℝ) ≤ z := by
      exact_mod_cast (Nat.succ_le_of_lt (show 0 < z by exact_mod_cast hz'))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hle : (z : ℝ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ k from h)
    have hsq : ((z : ℝ) - k + 1) ^ 2 ≤ 4 * ((z : ℝ) - k) ^ 2 := by
      nlinarith [sq_nonneg ((z : ℝ) - k)]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [mul_left_comm (4 : ℝ)]
    gcongr

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A B : Finset V} {τ r D p δ : ℝ}

theorem high_residual (A B S : Finset V) (x : V → Bool) (hτ : 0 < τ) :
    Signed.residual G A (B \ lowSet G S B τ) (prediction G S) x ≤
      B.card + 4 * weightedError G B (A ∩ marked x) S / τ ^ 2 := by
  unfold Signed.residual Signed.coeff
  calc
    _ ≤ ∑ u ∈ B \ lowSet G S B τ, (1 + 4 * (prediction G (A ∩ marked x) u *
        (prediction G S u - prediction G (A ∩ marked x) u) ^ 2) / τ ^ 2) := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hu
      have hz : τ ≤ (nbrCount G S u : ℝ) :=
        (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hb,h⟩)).le
      exact weighted_term (k := (markedNbrs G A x u).card) hτ hz
    _ ≤ ∑ u ∈ B, (1 + 4 * (prediction G (A ∩ marked x) u *
        (prediction G S u - prediction G (A ∩ marked x) u) ^ 2) / τ ^ 2) := by
      refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun u _ _ => ?_
      have := prediction_nonneg G (A ∩ marked x) u
      positivity
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div,
        ← mul_sum, weightedError]

abbrev lowChild (A B : Finset V) (r τ : ℝ) (w : V → ℝ) :=
  isolate G (B \ lowSet G (cubicMin G A B r w) B τ)

def cubicCost (a b : ℕ) (r D τ δ p : ℝ) : ℝ :=
  2 * p * Real.sqrt (a * r) + Real.sqrt a +
    Real.sqrt (r * D / (p * τ ^ 2)) + Real.sqrt (b + 4 * (3 * δ) / τ ^ 2)

def cubicBudget (a b : ℕ) (r D τ δ p : ℝ) (l : ℕ) : ℕ :=
  4 * l * ⌊8192 * (1 + cubicCost a b r D τ δ p)⌋₊

/-- The public assumptions on the high test are the checked row cap, a
hereditary isolation promise, and gradient accuracy only on negatives. -/
def FitPromise (A B : Finset V) (r δ : ℝ) (w : V → ℝ) (x : V → Bool) : Prop :=
  ((A ∩ marked x).card : ℝ) ≤ r ∧ Thin G A B x ∧
    (¬ HasCollision G x → GradientGood G A B r δ w x)

def FitResult (A B : Finset V) (r τ U : ℝ) (w : V → ℝ)
    (x : V → Bool) (found : Bool) : Prop :=
  (¬HasCollision G x → found = false ∧
    (markedVol (lowChild G A B r τ w) A x : ℝ) ≤ U) ∧
  (HasCollision G x → found = true ∨ HasCollision (lowChild G A B r τ w) x)

theorem cubicHighTest (bip : Sides G A B) (w : V → ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p ≤ 1)
    (hdeg : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) {l : ℕ} (hl : 1 ≤ l) :
    Procedure (cubicBudget A.card B.card r D τ δ p l) ((1 / 2) ^ l)
      (FitPromise G A B r δ w)
      (FitResult G A B r τ (2 * B.card * τ + 3 * δ / τ ^ 2) w) := by
  classical
  let S := cubicMin G A B r w
  let L := lowSet G S B τ
  let N := {x : V → Bool // ¬HasCollision G x ∧ FitPromise G A B r δ w x}
  let Y := {x : V → Bool // signedPositive G A (B \ L) x ∧ ((A ∩ marked x).card : ℝ) ≤ r}
  have hweight (x : N) : weightedError G B (A ∩ marked x.1) S ≤ 3 * δ :=
    weightedError_le G A B hr w x.1 x.2.2.1 (x.2.2.2.2 x.2.1)
  have hf : Signed.Factor (fun x : N => x.1) (fun y : Y => y.1) (fun _ _ => 1)
      (cubicCost A.card B.card r D τ δ p) := by
    refine Signed.factor hp hp' (fun y => Signed.hitOfPositive y.2.1)
      (prediction G S) hr hD hτ (by positivity) ?_ ?_ ?_ ?_ (fun x => x.2.1) ?_
    · exact fun u hu => hdeg u (mem_sdiff.mp hu).1
    · intro u hu
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hu
      exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hb,h⟩)).le
    · intro x
      rw [markedIn_eq]
      exact x.2.2.1
    · intro y
      rw [markedIn_eq]
      exact y.2.2
    · intro x
      refine (high_residual G A B S x.1 hτ).trans ?_
      have := hweight x
      gcongr
  obtain ⟨P,hP,hn,hy⟩ := hf.realizesAmplified (by unfold cubicCost; positivity) hl
  refine Procedure.test hP id (by positivity) fun x hx i hi => ?_
  by_cases hc : HasCollision G x
  · have hlow : ¬HasCollision (lowChild G A B r τ w) x := by
      intro h
      exact hi ⟨fun h' => (h' hc).elim,fun _ => Or.inr h⟩
    obtain ⟨u,hu,v,hv,e,hxu,hxv,huv⟩ := hx.2.1.positive bip hc
    have huL : u ∉ L := by
      intro h
      exact hlow ⟨u,v,⟨e,fun he => (mem_sdiff.mp he).2 h,
        fun he => disjoint_left.mp bip.disj hv (mem_sdiff.mp he).1⟩,hxu,hxv⟩
    have hi' : i = false := by
      cases i
      · rfl
      · exact (hi ⟨fun h' => (h' hc).elim,fun _ => Or.inl rfl⟩).elim
    subst i
    exact ⟨⟨fun h' => (h' hc).elim,fun _ => Or.inl rfl⟩,
      hy ⟨x,⟨u,mem_sdiff.mpr ⟨hu,huL⟩,v,hv,e,hxu,hxv,huv⟩,hx.1⟩⟩
  · have hvol : (markedVol (lowChild G A B r τ w) A x : ℝ) ≤
        2 * B.card * τ + 3 * δ / τ ^ 2 := by
      refine (low_volume G bip x S hτ).trans ?_
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (hweight ⟨x,hc,hx⟩) (sq_nonneg _))
    have hi' : i = true := by
      cases i
      · exact (hi ⟨fun _ => ⟨rfl,hvol⟩,fun h => (hc h).elim⟩).elim
      · rfl
    subst i
    exact ⟨⟨fun _ => ⟨rfl,hvol⟩,fun h => (hc h).elim⟩,hn ⟨x,hc,hx⟩⟩

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
