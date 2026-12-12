import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuantumQueryProblems.KDistinctness.ApproxDegree.Lists

set_option linter.style.header false

/-! # Balancing the simplex radius and the endpoint estimate

Write s = k − 2, b = 2 ^ p, ρ = 2 ^ (2p − a) and D = bρ. We choose a
so that bD fits inside the available number of slots. The bound on D
gives the desired exponent, uniformly in the alphabet size.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {s a p n N R d u v k : ℕ}

def probeScale (s : ℕ) := 20 / gain s
def penalty (s v : ℕ) : ℝ := 1600 + 16 * probeScale s + 512 ^ v

theorem probe_pos (s : ℕ) : 0 < probeScale s :=
  div_pos (by norm_num) (gain_pos _)

theorem penalty_pos (s v : ℕ) : 0 < penalty s v := by
  unfold penalty; have := probe_pos s; positivity

theorem scaled (s v : ℕ) (hp : a * 2 ^ s = p)
    {D : ℝ} (he : D = (2 : ℝ) ^ p * factor p a)
    (hu : D ≤ (512 : ℝ) ^ v ∨ 9 ≤ a)
    (hn : (2 : ℝ) ^ p * D ≤ n)
    {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f) (hd : 1 ≤ d)
    (ha : ∀ x, size x ≤ n → |f x - threshold (s + 2) x| ≤ 1 / 3) :
    D ≤ penalty s v * d := by
  have hr := probe_pos s
  have hc := penalty_pos s v
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmin : penalty s v ≤ penalty s v * d := le_mul_of_one_le_right hc.le hd'
  have hc' : 1600 + 16 * probeScale s ≤ penalty s v := by
    unfold penalty; exact le_add_of_nonneg_right (by positivity)
  by_cases h : D ≤ penalty s v
  · exact h.trans hmin
  have hlarge : 9 ≤ a := hu.resolve_left (by
    intro hq; apply h; unfold penalty; linarith)
  have hD : 0 < D := hc.trans (lt_of_not_ge h)
  by_cases hb : d * (64 * 2 ^ p) ≤ n
  · have hap : a ≤ p := hp ▸ Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ s)
    have hfct : (2 : ℝ) ^ p ≤ factor p a :=
      pow_le_pow_right₀ (by norm_num) (by omega : p ≤ 2 * p - a)
    have hm : ((2 : ℝ) ^ p) ^ 2 ≤ D := by
      rw [he, sq]; exact mul_le_mul_of_nonneg_left hfct (by positivity)
    let z := probeScale s / D ^ 2
    have hz : 0 < z := by unfold z; positivity
    have hz' : 2 * ((2 : ℝ) ^ p) ^ 2 * z ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
        (by norm_num : (0 : ℝ) ≤ 2)) hz.le).trans
      unfold z
      field_simp
      linarith
    have half : z ≤ 1 / 2 := by
      have hi : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ 2 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num))
      linarith only [hz', mul_le_mul_of_nonneg_right hi hz.le]
    have ht : 100 ≤ tick p * n := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hn (tick_pos p).le)
      unfold tick; field_simp; linarith
    obtain ⟨E, hE, h0, hgap⟩ := law s hlarge hp
    have hgap' : 20 ≤ (1 - E z (allowed (s + 2))) * n := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (hgap z ⟨hz.le, by linarith⟩ hz')
        (Nat.cast_nonneg n))
      have hg := gain_pos s
      have hr' : 0 < factor p a := by unfold factor; positivity
      apply le_trans _ (mul_le_mul_of_nonneg_left hn
        (show 0 ≤ gain s * factor p a * z by positivity))
      have : gain s * factor p a * z * ((2 : ℝ) ^ p * D) = gain s * z * (D * D) := by
        rw [he]; ring
      rw [this]
      unfold z probeScale
      field_simp
      norm_num
    have hlow := threshold_lower hf ha hb (by positivity) hd (tick_pos p)
      (by unfold tick; push_cast; field_simp; norm_num) ht hE.moments hE.positive hE.mass
      hE.bound h0 hz half hgap'
    unfold z at hlow
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at hlow
    have h1 : 16 * probeScale s ≤ penalty s v ^ 2 := by nlinarith
    have h2 : D ^ 2 ≤ (penalty s v * d) ^ 2 := by
      linarith only [hlow, mul_le_mul_of_nonneg_right h1 (sq_nonneg (d : ℝ))]
    nlinarith
  · have hx : (n : ℝ) < d * (64 * (2 : ℝ) ^ p) := by exact_mod_cast lt_of_not_ge hb
    apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ p by positivity)
    linarith only [hn, hx, mul_le_mul_of_nonneg_right (show 64 ≤ penalty s v by linarith)
      (show 0 ≤ (2 : ℝ) ^ p * d by positivity)]

theorem positive_degree {ε : ℝ} (he : ε < 1) (hk : 3 ≤ k) (hN : k ≤ N) (hR : N ≤ R)
    {f : (Fin N → Fin R) → ℝ} (hf : Low ind d f) (ha : ∀ x, |f x - signK k x| ≤ ε) :
    1 ≤ d := by
  let x := Fin.castLEEmb hR
  let a : Fin R := ⟨0, by omega⟩
  let y : Fin N → Fin R := fun _ => a
  have hx : signK k x = 1 := by
    rw [signK_eq, ite_eq_left_iff]
    refine fun h => (h ?_).elim
    intro b
    refine lt_of_le_of_lt (card_le_one.mpr ?_) (by omega : 1 < k)
    intro i hi j hj
    exact x.injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hy : signK k y = -1 := by
    rw [signK_eq, ite_eq_right_iff]
    intro h
    have hn : N < k := by simpa [y] using h a
    omega
  by_contra! hd
  have h1 := ha x
  have h2 := ha y
  rw [hx, low_zero_eq hf (by omega) x y] at h1
  rw [hy] at h2
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]

theorem compare_size {q : ℕ} (hu : 1 ≤ u) (h : N ≤ 2 * (2 ^ u * q ^ u)) (v : ℕ) :
    (N : ℝ) ^ ((v : ℝ) / u) ≤ 4 ^ v * (q : ℝ) ^ v := by
  have hh : (N : ℝ) ≤ (4 * (q : ℝ)) ^ u := by
    have ht : 2 ≤ (2 : ℕ) ^ u := by simpa using
      (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    have hb : N ≤ (4 * q) ^ u := by
      rw [show 4 = (2:ℕ) * 2 by decide, mul_assoc, mul_pow, mul_pow]
      exact h.trans (Nat.mul_le_mul_right _ ht)
    exact_mod_cast hb
  apply (Real.rpow_le_rpow (by positivity) hh (by positivity : (0 : ℝ) ≤ (v : ℝ) / u)).trans
  have hu' : 0 < (u : ℝ) := by positivity
  rw [← Real.rpow_natCast_mul (by positivity),
    show (u : ℝ) * ((v : ℝ) / u) = (v : ℝ) by field_simp,
    Real.rpow_natCast, mul_pow]

theorem lists_bound (hs : 1 ≤ s) (hv : v + 1 = 3 * 2 ^ s) (hu : u = v + 2 ^ s)
    (hN : s + 2 ≤ N) (hR : N ≤ R)
    {f : (Fin N → Fin R) → ℝ} (hf : Low ind d f)
    (ha : ∀ x, |f x - signK (s + 2) x| ≤ 1 / 3) :
    (N : ℝ) ^ ((v : ℝ) / u) ≤ 4 ^ v * penalty s v * d := by
  have hpos : 1 ≤ u := by have := Nat.one_le_pow s 2 (by decide); omega
  have hbase : 1 < 2 ^ u := by simpa using
    (Nat.one_lt_pow (by omega : u ≠ 0) (by decide : 1 < 2))
  have hd := positive_degree (by norm_num : (1 : ℝ) / 3 < 1) (by omega) hN hR hf ha
  let n := N / 2
  have hn : 0 < n := by unfold n; omega
  let a := Nat.log (2 ^ u) n
  let q : ℕ := 2 ^ a
  let p := a * 2 ^ s
  have hqu : q ^ u = (2 ^ u) ^ a := by unfold q; rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hnq : q ^ u ≤ n := by rw [hqu]; exact Nat.pow_log_le_self _ hn.ne'
  have hnq' : N ≤ 2 * (2 ^ u * q ^ u) := by
    have h := Nat.lt_pow_succ_log_self hbase n
    change n < (2 ^ u) ^ (a + 1) at h
    rw [pow_succ', ← hqu] at h
    unfold n at *; omega
  have he : (q : ℝ) ^ v = (2 : ℝ) ^ p * factor p a := by
    have hp : a ≤ p := Nat.le_mul_of_pos_right _ (by positivity)
    have hh : a * v + a = 3 * p := by
      rw [← mul_add_one, hv]; unfold p; ring
    unfold q factor; push_cast
    rw [← pow_mul, ← pow_add, show a * v = p + (2 * p - a) by omega]
  have hb : (2 : ℝ) ^ p * (q : ℝ) ^ v ≤ n := by
    have hh : 2 ^ p * q ^ v = q ^ u := by
      rw [hu, pow_add, mul_comm]
      unfold q p
      rw [pow_mul]
    exact_mod_cast hh.trans_le hnq
  have ha' : (q : ℝ) ^ v ≤ 512 ^ v ∨ 9 ≤ a := by
    by_cases h : 9 ≤ a
    · exact Or.inr h
    left
    have hh : q ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 9)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) v
  have red : ∃ g, Low coord d g ∧ ∀ x : Fin n → ℕ, size x ≤ n →
      |g x - threshold (s + 2) x| ≤ 1 / 3 := by
    have hgen := @reduce_k n (N - n) R d (s + 2) (by omega) (by unfold n; omega) hn (by omega)
    rw [Nat.add_sub_of_le (by unfold n; omega : n ≤ N)] at hgen
    exact hgen hf ha
  obtain ⟨g, hg, eg⟩ := red
  apply (compare_size hpos hnq' v).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled s v (a := a) (p := p) rfl he ha' hb hg hd eg)
    (by positivity)

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
