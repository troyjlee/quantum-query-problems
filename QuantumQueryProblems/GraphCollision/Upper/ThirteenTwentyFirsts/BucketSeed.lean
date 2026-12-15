import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketUpdate

set_option linter.style.header false

/-!
# Tail probabilities for a dense bucket

Normalize the large codegrees once. The resulting symmetric probabilities
are used by both the signed search and the public filter. The two tests
share the same physical marks and do not query an earlier predicate.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}

def normalizer (P Z η : ℝ) := P ^ 10 * Z * η

def probabilities (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (h s W : ℝ) (j i : V) :=
  if j ∈ A ∧ i ∈ A ∧ h ≤ rowCodegree H j i then rowCodegree H j i / (s * W) else 0

variable {h W : ℝ}

theorem prob_symm (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V)
    (h s W : ℝ) (j i : V) :
    probabilities H A h s W j i = probabilities H A h s W i j := by
  simp only [probabilities,Variance.codegree_symm H j i,and_left_comm]

theorem prob_sum (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}
    (hs : S ⊆ A) (h s W : ℝ) {i : V} (hi : i ∈ A) :
    ∑ j ∈ S, probabilities H A h s W i j =
      (∑ j ∈ S with h ≤ rowCodegree H i j, rowCodegree H i j) / (s * W) := by
  rw [sum_div,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  simp only [probabilities,hi,hs hj,true_and]

theorem prob_mass (H : SimpleGraph V) [DecidableRel H.Adj] {A : Finset V}
    (h s W : ℝ) (x : V → Bool) {i : V} (hi : i ∈ A) :
    Seed.mass A (probabilities H A h s W) x i =
      (∑ j ∈ A ∩ marked x with h ≤ rowCodegree H i j, rowCodegree H i j) / (s * W) := by
  rw [Seed.mass,markedIn_eq]
  refine Eq.trans ?_ (prob_sum H inter_subset_left h s W hi)
  exact sum_congr rfl (fun j _ => prob_symm _ _ _ _ _ j i)

theorem Frame.prob_cap (c : Frame G A B F k P m s t g v U)
    (sub : H ≤ G) (hp : 1 ≤ P) (i : V) (hi : i ∈ A) (j : V) :
    rowCodegree H i j ≤ s * normalizer P (ActiveVolume.cost A.card B.card t)
      (ActiveVolume.tolerance A.card B.card m s t g) := by
  have hs := c.dense.hs
  have ht := c.dense.ht
  have hm := c.dense.hm
  have ha := c.dense.ha
  have hg := c.group
  have he := c.tol_pos
  have hZ := c.cost_one
  have hc := c.kept
  have tail := (c.dense.budget c.group).1.tail
  refine ((rowCodegree_le_degree i j).trans ((c.degrees.mono sub).row i hi)).trans ?_
  calc
    _ ≤ P * (m / (A.card * g)) * ActiveVolume.scale m s t g :=
      le_mul_of_one_le_right (by positivity) hc
    _ = P * s ^ 2 * (m / (A.card * g) * (m / (t ^ 2 * g))) := by
      unfold ActiveVolume.scale
      ring
    _ ≤ P ^ 10 * s * (ActiveVolume.cost A.card B.card t *
        ActiveVolume.tolerance A.card B.card m s t g) := by
      have h1 := le_self_pow₀ hp (show 10 ≠ 0 by decide)
      have h2 := sq_le hs.le c.dense.small
      gcongr
    _ = _ := by unfold normalizer; ring

theorem prob_rates (hs : 0 < s) (hW : 0 < W) (hθ : 1 ≤ θ)
    (cap : ∀ i ∈ A, ∀ j, rowCodegree H i j ≤ s * W)
    (tail : ∀ i ∈ A, ∑ j ∈ A with h ≤ rowCodegree H i j, rowCodegree H i j ≤ W) :
    Seed.Rates A (probabilities H A h s W) (seedRate θ) (1 / s) ∧
      ∀ i, ∑ j ∈ A, probabilities H A h s W j i ≤ 1 / s := by
  have hs' : ∀ i, ∑ j ∈ A, probabilities H A h s W i j ≤ 1 / s := by
    intro i
    by_cases hi : i ∈ A
    · rw [prob_sum H (Subset.refl _) h s W hi]
      refine (div_le_div_of_nonneg_right (tail i hi) (by positivity)).trans_eq ?_
      field_simp
    · simp [probabilities,hi,hs.le]
  constructor
  · refine ⟨by unfold seedRate; positivity,
      (one_div_le_one_div_of_le zero_lt_one hθ).trans (by norm_num),?_,?_,?_⟩
    · intro i j
      unfold probabilities; split <;> positivity
    · intro i j
      unfold probabilities
      split
      next hx => exact (div_le_one (by positivity)).mpr (cap i hx.1 j)
      · exact zero_le_one
    · intro i _
      have he : (∑ j, probabilities H A h s W i j) =
          ∑ j ∈ A, probabilities H A h s W i j :=
        (sum_subset (subset_univ _) (fun j _ hj => by simp [probabilities,hj])).symm
      exact he.le.trans (hs' i)
  · intro i
    exact le_trans (sum_le_sum fun j _ => (prob_symm H A h s W j i).le) (hs' i)

theorem heavy_threshold (hp : 128 ≤ P) (hs : 0 < s) (hZ : 1 ≤ Z) :
    (draws P Z : ℝ) * (heavy P s Z / (1 / s)) ≤ 1 / 6 := by
  have hp1 : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  unfold heavy
  refine (mul_le_mul_of_nonneg_right (draws_bound hp1 hZ).2 (by positivity)).trans ?_
  field_simp
  linarith only [hp,le_self_pow₀ hp1 (show 10 ≠ 0 by decide)]

theorem clear_threshold (hp : 128 ≤ P) (he : 0 < η) (hs : 0 < s) (hZ : 1 ≤ Z) {a : ℝ}
    (h : (draws P Z : ℝ) * (a / (s * normalizer P Z η) / (1 / s)) < 6) :
    a ≤ η / P ^ 80 := by
  have hp1 : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  by_contra! ha
  apply h.not_ge
  calc
    6 ≤ P ^ 10 := (by linarith : (6 : ℝ) ≤ P).trans (le_self_pow₀ hp1 (by decide))
    _ = P ^ 100 * Z * (η / P ^ 80 / (s * normalizer P Z η) / (1 / s)) := by
      unfold normalizer
      field_simp
    _ ≤ _ := by
      have hW : 0 < normalizer P Z η := by unfold normalizer; positivity
      gcongr
      exact (draws_bound hp1 hZ).1

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
