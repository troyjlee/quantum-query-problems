import QuantumQueryProblems.MinimumCut.Lower.Transfer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Abstract counting transfer for fixed-terminal cut lower bounds

This module separates the adversary argument from the graph gadget. A reading may be an
ordered adjacency array, or any other bit-local encoding. Every valid output must determine
which of the two Hamming layers contains the hidden input. The output relation is arbitrary,
so the same theorem applies to exact cut values and to any minimum terminal-separating shore.
No graph classification or locality of a particular gadget is assumed as an axiom here:
those facts are explicit hypotheses of the wrapper.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut.Lower
open scoped Matrix Matrix.Norms.L2Operator

variable {U ι σ : Type} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ]

/-- The two separated counting layers used by the fixed-terminal reduction. -/
abbrev CountPromise (U : Type) [Fintype U] (d : ℕ) :=
  {x : U → Bool // hw x = d + 1 ∨ hw x = d - 1}

private lemma hw_ind (S : Finset U) : hw (ind S) = S.card := by
  have h : ones (ind S) = S := by
    ext u
    simp [ones, ind]
  rw [hw, h]

/-- The counting lower bound transfers unchanged through any bit-local reading. -/
theorem count_lower_of_isLocal {k : ℕ} (hk : 1 ≤ k)
    (hN : 2 * k + 1 ≤ Fintype.card U)
    {enc : (U → Bool) → ι → σ} (henc : IsLocal enc)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun x : CountPromise U k => enc x.1)
      (fun x => decide (hw x.1 = k + 1)) (1 / 3)) :
    √((Fintype.card U : ℝ) * k) / 102 ≤ q := by
  have hcomp : ComputesWithErrorOn A q
      (Sum.elim (fun y => enc (subRead (k + 1) y))
        (fun x => enc (subRead (k - 1) x)))
      (Sum.elim (fun _ => true) (fun _ => false)) (1 / 3) := by
    rintro (S | S)
    · have h := hA ⟨ind S.1, Or.inl (by rw [hw_ind, S.2])⟩
      simpa [hw_ind, S.2, subRead] using h
    · have h := hA ⟨ind S.1, Or.inr (by rw [hw_ind, S.2])⟩
      have hne : k - 1 ≠ k + 1 := by omega
      simpa [hw_ind, S.2, subRead, hne] using h
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set K : ℝ := (k : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast hk
  have hnK : 2 * K + 1 ≤ n := by rw [hn, hK]; exact_mod_cast hN
  set c := √(K * (n - K)) with hc_def
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hq : (1 / 36 : ℝ) * (‖countGamma U k‖ / c) ≤ q :=
    le_of_computes_rect_local henc (subRead (k + 1)) (subRead (k - 1))
      (countGamma U k) hc (fun u => countGamma_mask_le hk u) A q hcomp
  set a : ℝ := ((k + 1).choose 2 : ℝ) with ha
  set b : ℝ := ((Fintype.card U - k + 1).choose 2 : ℝ) with hb_def
  have hnorm : √(a * b) ≤ ‖countGamma U k‖ := countGamma_norm_ge hk (by omega)
  have ha' : a = (K + 1) * K / 2 := by
    rw [ha, Nat.cast_choose_two]
    push_cast
    ring
  have hb' : b = (n - K + 1) * (n - K) / 2 := by
    rw [hb_def, Nat.cast_choose_two]
    push_cast [Nat.cast_sub (show k ≤ Fintype.card U by omega)]
    ring
  have hab : 0 ≤ a * b := by rw [ha', hb']; nlinarith
  have key : 36 * (c * √(n * K)) ≤ 102 * √(a * b) := by
    have hL : 0 ≤ 36 * (c * √(n * K)) := by positivity
    have hR : 0 ≤ 102 * √(a * b) := by positivity
    refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).mp ?_
    have inner : 1296 * n * K ≤ 2601 * (K + 1) * (n - K + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : 0 ≤ n - 2 * K - 1)]
    have hKn : 0 ≤ K * (n - K) := mul_nonneg (by linarith) (by linarith)
    calc (36 * (c * √(n * K))) ^ 2 = 1296 * c ^ 2 * √(n * K) ^ 2 := by ring
      _ = K * (n - K) * (1296 * n * K) := by
          rw [hc_def, Real.sq_sqrt hKn, Real.sq_sqrt (by nlinarith)]
          ring
      _ ≤ K * (n - K) * (2601 * (K + 1) * (n - K + 1)) := mul_le_mul_of_nonneg_left inner hKn
      _ = (102 * √(a * b)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hab, ha', hb']
          ring
  calc √(n * K) / 102 = 36 * (c * √(n * K)) / (36 * 102 * c) := by
        field_simp
    _ ≤ 102 * √(a * b) / (36 * 102 * c) := div_le_div_of_nonneg_right key (by positivity)
    _ = 1 / 36 * (√(a * b) / c) := by
        field_simp
    _ ≤ 1 / 36 * (‖countGamma U k‖ / c) := by
        gcongr
    _ ≤ q := hq

/-- Any valid output that publicly determines the counting layer has the same lower bound.
The decoder is independent of the hidden input, and the conclusion quantifies over every
algorithm and every finite workspace. In particular no uniqueness of a valid shore is needed. -/
theorem relation_lower_of_isLocal {d : ℕ} (hd : 1 ≤ d)
    (hN : 2 * d + 1 ≤ Fintype.card U)
    {enc : (U → Bool) → ι → σ} (henc : IsLocal enc)
    {O : Type} {Good : CountPromise U d → O → Prop}
    [∀ x, DecidablePred (Good x)] (decode : O → Bool)
    (hdecode : ∀ x o, Good x o → decode o = decide (hw x.1 = d + 1))
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ O W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1) Good (1 / 3)) :
    √((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  exact count_lower_of_isLocal hd hN henc (A.postcomp decode) q
    (computesWithErrorOn_postcomp_of_solves hA decode hdecode)

/-- Convenient gadget-facing form: prove the decoder on each layer separately for every
valid output of the unpromised relation. Neither the graph gadget nor its output relation
needs to be defined in this module. -/
theorem relation_lower_of_layer_decoder {d : ℕ} (hd : 1 ≤ d)
    (hN : 2 * d + 1 ≤ Fintype.card U)
    {enc : (U → Bool) → ι → σ} (henc : IsLocal enc)
    {O : Type} (Good : (U → Bool) → O → Prop) [∀ x, DecidablePred (Good x)]
    (decode : O → Bool)
    (hupper : ∀ x o, hw x = d + 1 → Good x o → decode o = true)
    (hlower : ∀ x o, hw x = d - 1 → Good x o → decode o = false)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ O W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x o => Good x.1 o) (1 / 3)) :
    √((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  refine relation_lower_of_isLocal hd hN henc decode ?_ A q hA
  intro x o ho
  rcases x.2 with h | h
  · rw [hupper x.1 o h ho, decide_eq_true h]
  · rw [hlower x.1 o h ho, decide_eq_false (show ¬ hw x.1 = d + 1 by omega)]

end QuantumQueryProblems.MinimumSTCut.Lower
