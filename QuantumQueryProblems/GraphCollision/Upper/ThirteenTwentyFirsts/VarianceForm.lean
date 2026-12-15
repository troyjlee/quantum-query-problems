import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceScale

set_option linter.style.header false

/-!
# Quadratic forms of truncated column overlaps

We only need symmetry, nonnegativity and a bound on the full tail
of each column. Positive semidefiniteness is used later for centering.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset

variable {V : Type}

def form (U : Finset V) (s : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, s u v * (f u * f v)

def small (s c : V → V → ℝ) (L : ℝ) (u v : V) := if L ≤ c u v then 0 else s u v

def large (s c : V → V → ℝ) (L : ℝ) (u v : V) := if L ≤ c u v then s u v else 0

def pairs (U : Finset V) (c : V → V → ℝ) (L : ℝ) (y : V → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, if L ≤ c u v then y u ^ 2 else 0

def globalPart (U : Finset V) (c : V → V → ℝ) (θ A B L : ℝ) (y : V → ℝ) : ℝ :=
  θ ^ 2 * share A B L * pairs U c L y

variable {U : Finset V} {s c : V → V → ℝ} {θ M H A B h P L : ℝ}

theorem pairs_nonneg (U : Finset V) (c : V → V → ℝ) (L : ℝ) (y : V → ℝ) :
    0 ≤ pairs U c L y := by
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  split <;> positivity

theorem globalPart_nonneg (U : Finset V) (c : V → V → ℝ) (θ L : ℝ)
    (hA : 0 < A) (hB : 0 < B) (y : V → ℝ) :
    0 ≤ globalPart U c θ A B L y :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (share_nonneg hA hB)) (pairs_nonneg _ _ _ _)

/-- Tail required at just one threshold, for the full column codegrees. -/
def Tail (U : Finset V) (c : V → V → ℝ) (L P A B : ℝ) : Prop :=
  ∀ u ∈ U, ∑ v ∈ U, large c c L u v ≤ P * (A + B / L ^ 2)

theorem Tail.mono {W : Finset V} (t : Tail W c L P A B) (hU : U ⊆ W) (hl : 0 < L) :
    Tail U c L P A B := by
  intro u hu
  refine le_trans (sum_le_sum_of_subset_of_nonneg hU fun v _ _ => ?_) (t u (hU hu))
  unfold large
  split
  · exact hl.le.trans ‹L ≤ c u v›
  · exact le_rfl

theorem Tail.count (t : Tail U c L P A B) (y : V → ℝ) :
    L * pairs U c L y ≤ P * (A + B / L ^ 2) * ∑ u ∈ U, y u ^ 2 := by
  rw [pairs, mul_sum, mul_sum]
  refine sum_le_sum fun u hu => le_trans ?_ (mul_le_mul_of_nonneg_right (t u hu) (sq_nonneg _))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun v _ => ?_
  unfold large
  split
  · exact mul_le_mul_of_nonneg_right ‹L ≤ c u v› (sq_nonneg _)
  · simp

theorem form_split (U : Finset V) (s c : V → V → ℝ) (L : ℝ) (y : V → ℝ) :
    form U s y = form U (small s c L) y + form U (large s c L) y := by
  unfold form small large
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by split <;> simp

lemma form_schur {R : ℝ} (sym : ∀ u v, s u v = s v u)
    (pos : ∀ u v, 0 ≤ s u v) (tail : ∀ u ∈ U, ∑ v ∈ U, s u v ≤ R) (y : V → ℝ) :
    form U s y ≤ R * ∑ u ∈ U, y u ^ 2 := by
  have ht : ∑ u ∈ U, ∑ v ∈ U, s u v * y u ^ 2 ≤ R * ∑ u ∈ U, y u ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (tail u hu) (sq_nonneg _)
  have hs : ∑ u ∈ U, ∑ v ∈ U, s u v * y v ^ 2 = ∑ u ∈ U, ∑ v ∈ U, s u v * y u ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sym v u]
  have hq : 2 * form U s y ≤
      (∑ u ∈ U, ∑ v ∈ U, s u v * y u ^ 2) + ∑ u ∈ U, ∑ v ∈ U, s u v * y v ^ 2 := by
    rw [form, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by
      linarith only [mul_nonneg (pos u v) (sq_nonneg (y u - y v))]
  linarith only [hs,hq,ht]

lemma form_large (t : Tail U c L P A B) (sym : ∀ u v, s u v = s v u)
    (csym : ∀ u v, c u v = c v u) (pos : ∀ u v, 0 ≤ s u v)
    (hs : ∀ u v, s u v ≤ c u v) (y : V → ℝ) :
    form U (large s c L) y ≤ P * (A + B / L ^ 2) * ∑ u ∈ U, y u ^ 2 := by
  refine form_schur ?_ ?_ ?_ y
  · intro u v
    unfold large
    rw [sym u v,csym u v]
  · intro u v
    unfold large
    split
    · exact pos _ _
    · exact le_rfl
  · intro u hu
    refine le_trans (sum_le_sum fun v _ => ?_) (t u hu)
    unfold large
    split
    · exact hs _ _
    · exact le_rfl

lemma form_sq (U : Finset V) (s : V → V → ℝ) (y : V → ℝ) :
    form U s y ^ 2 ≤
      (∑ u ∈ U, ∑ v ∈ U, s u v ^ 2) * (∑ u ∈ U, y u ^ 2) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (U ×ˢ U)
    (fun p => s p.1 p.2) (fun p => y p.1 * y p.2)
  simp only [sum_product, mul_pow] at h
  rw [form, sq (∑ u ∈ U, y u ^ 2), sum_mul_sum]
  exact h

lemma small_mass (pos : ∀ u v, 0 ≤ s u v) (hs : ∀ u v, s u v ≤ c u v) (hl : 0 < L)
    (mass : ∑ u ∈ U, ∑ v ∈ U, s u v ≤ 5 * M) :
    ∑ u ∈ U, ∑ v ∈ U, small s c L u v ^ 2 ≤ L * (5 * M) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass hl.le)
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  unfold small
  split
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg hl.le (pos _ _)
  next h =>
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hs u v).trans (le_of_not_ge h)) (pos _ _)

lemma Bounds.form_bound (b : Bounds θ M H A B h) (hp : 1 ≤ P)
    (t : Tail U c (split θ M h) P A B) (sym : ∀ u v, s u v = s v u)
    (csym : ∀ u v, c u v = c v u) (pos : ∀ u v, 0 ≤ s u v)
    (hs : ∀ u v, s u v ≤ c u v) (mass : ∑ u ∈ U, ∑ v ∈ U, s u v ≤ 5 * M)
    (y : V → ℝ) :
    θ * form U s y ≤ 5 * P * h * ∑ u ∈ U, y u ^ 2 := by
  let L := split θ M h
  let Y := ∑ u ∈ U, y u ^ 2
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hh := b.h_pos
  have hθ := b.θ_pos
  have h1 : θ * form U (small s c L) y ≤ 3 * h * Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ θ ^ 2 * ((L * (5 * M)) * Y ^ 2) := by
        exact mul_le_mul_of_nonneg_left ((form_sq _ _ _).trans
          (mul_le_mul_of_nonneg_right (small_mass pos hs b.split_pos mass)
            (sq_nonneg _))) (sq_nonneg _)
      _ = 5 * (θ ^ 2 * (split θ M h * M)) * Y ^ 2 := by unfold L; ring
      _ ≤ _ := by rw [b.split_eq]; nlinarith [sq_nonneg (h * Y)]
  have h2 : θ * form U (large s c L) y ≤ 2 * P * h * Y := by
    calc
      _ ≤ θ * (P * (A + B / L ^ 2) * Y) :=
        mul_le_mul_of_nonneg_left (form_large t sym csym pos hs y) hθ.le
      _ = P * Y * (θ * (A + B / L ^ 2)) := by ring
      _ ≤ P * Y * (2 * h) := mul_le_mul_of_nonneg_left b.row (by positivity)
      _ = _ := by ring
  rw [form_split U s c L]
  change _ ≤ 5 * P * h * Y
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hh.le hy)]

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
