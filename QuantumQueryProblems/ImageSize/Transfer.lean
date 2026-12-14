import QuantumQueryProblems.ImageSize.Profile

set_option linter.style.header false

/-! # From constant-error lower bounds to arbitrary accuracy

For each change, the extra degree at a smaller error follows from
surjectivity, unless a nearby change already supplies the required scale.
-/

namespace QuantumQueryProblems.ImageSize

open Finset Surjectivity.SmallError

noncomputable section

variable {N R t p k : ℕ} {g : ℕ → Bool} {ε : ℝ} {L : ℝ}

/-- Either a change lies in the middle quarter of the remaining interval,
or we may reduce surjectivity on a quarter of the remaining labels. -/
theorem change_or_surjection (hN : 2 * R ≤ N) (hc : Changes R g t)
    (hr : 8 ≤ R - (t + 1)) (he : 0 ≤ ε) :
    let r := R - (t + 1)
    (∃ p, Changes R g p ∧ t + r / 4 ≤ p ∧ p ≤ t + r / 2) ∨
    (∃ n, N ≤ 2 * n ∧ 2 * (r / 4) ≤ n ∧
      Surjectivity.approxDegree n (r / 4) ε ≤ approxDegree N R g ε) := by
  classical
  intro r
  have hrt : r = R - (t + 1) := rfl
  let s := (Icc t (t + r / 2)).filter (Changes R g)
  have hs : s.Nonempty := ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, hc⟩⟩
  let p := s.max' hs
  obtain ⟨hi, hg⟩ := mem_filter.mp (s.max'_mem hs)
  have hp : t ≤ p ∧ p ≤ t + r / 2 := mem_Icc.mp hi
  by_cases h : t + r / 4 ≤ p
  · exact Or.inl ⟨p, hg, h, hp.2⟩
  let l := R - (p + r / 4)
  have hl : l = R - (p + r / 4) := rfl
  right
  refine ⟨N - l, by omega, by omega, ?_⟩
  apply surj_le (l := l) (t := p) (by omega) (by omega) (by omega) (by omega) _ he
  intro j hj hj'
  have heq : g (p + 1) = g (p + j) := by
    apply constant_interval (by omega)
    intro i hi' hi''
    by_contra hne
    have hl' : i ≤ p := s.le_max' i
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hne⟩)
    omega
  rw [← heq]
  exact hg.2

private theorem small_range (N k : ℕ) (hr : R - (t + 1) ≤ 8 * k) :
    jump N R k t ≤ 4 * accuracyTerm N k := by
  let r := R - (t + 1)
  change slackTerm N r (min (t + 1 + k) r) ≤ _
  rw [← slack_self]
  apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
    (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
  rw [slack_fourth, mul_pow, slack_fourth]
  have hh : (r : ℝ) * (min (t + 1 + k) r : ℕ) ≤ (8 * (k : ℝ)) * (8 * k) := by
    exact_mod_cast Nat.mul_le_mul hr ((min_le_right _ _).trans hr)
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (N : ℝ)),
    show 0 ≤ (N : ℝ) ^ 2 * k ^ 2 by positivity]

private theorem nearby (N k : ℕ)
    (hp : t + (R - (t + 1)) / 4 ≤ p)
    (hp' : p ≤ t + (R - (t + 1)) / 2) (ht : t + 1 < R) :
    jump N R k t ≤ 2 * jump N R 0 p := by
  apply slack_compare
  have h₁ : R - (t + 1) ≤ 2 * (R - (p + 1)) := by omega
  have h₂ : min (t + 1 + k) (R - (t + 1)) ≤ 8 * min (p + 1 + 0) (R - (p + 1)) := by omega
  exact (Nat.mul_le_mul h₁ h₂).trans (by apply le_of_eq; ring)

private theorem restricted (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (hek : ε ≤ err k) (hk : 1 ≤ k) (ht : t + 1 < k)
    (hr : 8 * k < R - (t + 1)) {n : ℕ} (hn : N ≤ 2 * n)
    (hl : Surjectivity.approxDegree n ((R - (t + 1)) / 4) ε ≤ approxDegree N R g ε) :
    jump N R k t ≤ 2 ^ 51 * (approxDegree N R g ε : ℝ) := by
  let r := R - (t + 1)
  let q := r / 4
  have hq : q = (R - (t + 1)) / 4 := rfl
  have hqr : r ≤ 8 * q := by unfold q r; omega
  have hh := hc.1
  have hd := (discrete_lower (by omega : 2 ≤ q) (by omega : q ≤ n) hk
    (by omega : k ≤ n)).trans
      (Nat.cast_le.mpr ((Surjectivity.approxDegree_antitone n q he hek).trans hl))
  have hs : slackTerm n q k ≤ Surjectivity.errorScale n q k :=
    (le_add_of_nonneg_right (by unfold accuracyTerm; positivity : 0 ≤ accuracyTerm n k)).trans
      (small_scale (by omega : 2 * q ≤ n) k).1
  have hcomp : jump N R k t ≤ 4 * slackTerm n q k := by
    change slackTerm N r (min (t + 1 + k) r) ≤ _
    apply (pow_le_pow_iff_left₀ (by unfold slackTerm; positivity)
      (by unfold slackTerm; positivity) (by decide : 4 ≠ 0)).mp
    rw [slack_fourth, mul_pow, slack_fourth]
    have hm : (N : ℝ) ^ 2 * r * (min (t + 1 + k) r : ℕ) ≤
        (2 * (n : ℝ)) ^ 2 * (8 * q) * (2 * k) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hqr)
        (by omega : min (t + 1 + k) r ≤ 2 * k)
    linarith [show 0 ≤ (n : ℝ) ^ 2 * q * k by positivity]
  linarith

/-- A uniform bound L on all constant-error jump scales yields the full
small-error scale at each change. No structural assumption on g is required. -/
theorem transfer_at_change (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (hek : ε ≤ err k) (hk : 1 ≤ k) (hkN : k ≤ N)
    (hL : ∀ p, Changes R g p → jump N R 0 p ≤ L) :
    changeScale N R k t ≤ 2 * L + 2 ^ 53 * (approxDegree N R g ε : ℝ) := by
  have h₀ : 0 ≤ L := (jump_nonneg ..).trans (hL t hc)
  have ha := accuracy_lower hN hc he hek hk hkN
  have hd := Nat.cast_nonneg (α := ℝ) (approxDegree N R g ε)
  unfold changeScale
  by_cases h : R - (t + 1) ≤ 8 * k
  · linarith [small_range N k h]
  by_cases ht : k ≤ t + 1
  · have hs : jump N R k t ≤ 2 * jump N R 0 t := by
      apply slack_compare
      have hm : min (t + 1 + k) (R - (t + 1)) ≤
          16 * min (t + 1 + 0) (R - (t + 1)) := by omega
      exact (Nat.mul_le_mul_left _ hm).trans (by apply le_of_eq; ring)
    linarith [hL t hc]
  rcases change_or_surjection hN hc (by omega) he with
      ⟨p, hp, hp₁, hp₂⟩ | ⟨n, hn, _, hl⟩
  · linarith [nearby N k hp₁ hp₂ hc.1, hL p hp]
  · linarith [restricted hN hc he hek hk (by omega) (by omega) hn hl]

/-- Reduction of the smaller-error lower bound to the constant-error theorem.
The constant-error premise is required only for the given N, R and g. -/
theorem lower_from_constant (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) {A : ℝ} (hA : 0 ≤ A)
    (hconst : ∀ p, Changes R g p →
      jump N R 0 p ≤ A * (approxDegree N R g (1 / 3) : ℝ)) :
    changeScale N R (accuracyIndex N ε) t ≤
      (2 * A + 2 ^ 53) * (approxDegree N R g ε : ℝ) := by
  have ht := hc.1
  obtain ⟨hk, hkN, hε, _⟩ := accuracy_bracket (by omega : 1 ≤ N) he he'
  have hm := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (approxDegree_antitone N R g he he') :
      (approxDegree N R g (1 / 3) : ℝ) ≤ approxDegree N R g ε) hA
  linarith [transfer_at_change hN hc he hε hk hkN hconst]

end
end QuantumQueryProblems.ImageSize
