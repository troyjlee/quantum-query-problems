import QuantumQueryProblems.GraphCollision.Lower.Tree.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Operator estimates for the tree inclusions

Each newly imposed set of conditions expands along disjoint column supports.
Thus the norm of a weighted inclusion is controlled by an individual column.
We use this for cutoff commutators and for transitions between separated counts.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Each output coordinate is read from at most one column. -/
def Separated (U : Matrix I J ℝ) : Prop :=
  ∀ ⦃i j l⦄, U i j ≠ 0 → U i l ≠ 0 → j = l

theorem Separated.gram {U : Matrix I J ℝ} (hs : Separated U) :
    Uᵀ * U = diagonal (fun j => ∑ i, U i j ^ 2) := by
  ext j l
  by_cases he : j = l
  · subst l
    simp [mul_apply, sq]
  rw [diagonal_apply_ne _ he, mul_apply]
  apply sum_eq_zero
  intro i _
  by_cases hu : U i j = 0
  · simp [hu]
  have : U i l = 0 := by_contra fun h => he (hs hu h)
  simp [this]

theorem Separated.bound {U : Matrix I J ℝ} (hs : Separated U) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ j, ∑ i, U i j ^ 2 ≤ c ^ 2) : ‖U‖ ≤ c := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [conjTranspose_eq_transpose_of_trivial, hs.gram, l2_opNorm_diagonal] at h
  have h' : ‖fun j => ∑ i, U i j ^ 2‖ ≤ c ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg c)).mpr fun j => ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
    exact hb j
  nlinarith [norm_nonneg U]

/-- A scaled partial matching is a contraction. -/
theorem Separated.partialMatching {U : Matrix I J ℝ} (hs : Separated U)
    (ht : Separated Uᵀ) (hb : ∀ i j, |U i j| ≤ 1) : ‖U‖ ≤ 1 := by
  apply hs.bound zero_le_one
  intro j
  by_cases he : ∃ i, U i j ≠ 0
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single i]
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
    · intro l _ hli
      have : U l j = 0 := by_contra fun h => hli (ht (i := j) (j := l) (l := i) h hi)
      simp [this]
    · simp
  push Not at he
  simp [he]

theorem Separated.weight {U : Matrix I J ℝ} (hs : Separated U) (a : I → J → ℝ) :
    Separated (of fun i j => a i j * U i j) := by
  intro i j l hj hl
  exact hs (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hl)

/-- The linear cutoff is one on the inner interval and vanishes outside the outer interval. -/
def phi (x : ℝ) := max 0 (min 1 (2 - x))

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := le_max_left _ _

theorem phi_le_one (x : ℝ) : phi x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem phi_eq_one {x : ℝ} (hx : x ≤ 1) : phi x = 1 := by
  rw [phi, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem phi_eq_zero {x : ℝ} (hx : 2 ≤ x) : phi x = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

theorem phi_lip (x y : ℝ) : |phi x - phi y| ≤ |x - y| := by
  have h : |max 0 (min 1 (2 - x)) - max 0 (min 1 (2 - y))| ≤
      |min 1 (2 - x) - min 1 (2 - y)| := by
    simpa using abs_max_sub_max_le_max 0 (min 1 (2 - x)) 0 (min 1 (2 - y))
  have h₂ := abs_min_sub_min_le_max 1 (2 - x) 1 (2 - y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h₂
  refine h.trans (h₂.trans ?_)
  rw [show (2 - x) - (2 - y) = -(x - y) by ring, abs_neg]

/-- A diagonal cutoff at scale h. -/
def cut (w : I → ℝ) (h : ℝ) : Matrix I I ℝ := diagonal (fun i => phi (w i / h))

theorem norm_cut_le (w : I → ℝ) (h : ℝ) : ‖cut w h‖ ≤ 1 := by
  rw [cut, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_of_nonneg (phi_nonneg _)]
  exact phi_le_one _

/-- The exact hypothesis on the second moment, including the column norm. -/
def SecondMoment (U : Matrix I J ℝ) (w : I → ℝ) (w' : J → ℝ) (b : ℝ) : Prop :=
  ∀ j, ∑ i, (w i - w' j) ^ 2 * U i j ^ 2 ≤ b ^ 2

theorem Separated.cut_bound {U : Matrix I J ℝ} (hs : Separated U)
    {w : I → ℝ} {w' : J → ℝ} {b h : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (hh : 0 < h) : ‖cut w h * U - U * cut w' h‖ ≤ b / h := by
  let a (i : I) (j : J) := phi (w i / h) - phi (w' j / h)
  have eq : cut w h * U - U * cut w' h = of (fun i j => a i j * U i j) := by
    ext i j
    simp only [cut, diagonal_mul, mul_diagonal, of_apply, Matrix.sub_apply, a]
    ring
  rw [eq]
  refine (hs.weight a).bound (by positivity) fun j => ?_
  rw [div_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_right (hm j) (sq_nonneg h))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i _
  have h1 : |a i j| ≤ |(w i - w' j) / h| := by rw [sub_div]; exact phi_lip _ _
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, sq_abs, div_pow] at h2
  rw [of_apply, mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- Delete all entries outside designated sets of rows and columns. -/
def restrict (U : Matrix I J ℝ) (A : Finset I) (B : Finset J) : Matrix I J ℝ :=
  of fun i j => if i ∈ A ∧ j ∈ B then U i j else 0

/-- A tail estimate on each expansion column. -/
def JumpTail (U : Matrix I J ℝ) (w : I → ℝ) (w' : J → ℝ) (gap b : ℝ) : Prop :=
  ∀ j, ∑ i ∈ univ.filter (fun i => gap ≤ |w i - w' j|), U i j ^ 2 ≤ b ^ 2

theorem Separated.jump {U : Matrix I J ℝ} (hs : Separated U)
    {w : I → ℝ} {w' : J → ℝ} {gap b : ℝ} (ht : JumpTail U w w' gap b)
    (hb : 0 ≤ b) (A : Finset I) (B : Finset J)
    (hgap : ∀ i ∈ A, ∀ j ∈ B, gap ≤ |w i - w' j|) : ‖restrict U A B‖ ≤ b := by
  have hr : Separated (restrict U A B) := by
    intro i j l hj hl
    simp only [restrict, of_apply, ne_eq, ite_eq_right_iff, not_imp] at hj hl
    exact hs hj.2 hl.2
  refine hr.bound hb fun j => le_trans ?_ (ht j)
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ A ∧ j ∈ B
  · simp [restrict, hi, hgap i hi.1 j hi.2]
  simp only [restrict, of_apply, ite_eq_right hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  split <;> positivity

/-- Inclusions with disjoint supports and normalized columns are isometries. -/
theorem Separated.isometry {U : Matrix I J ℝ} (hs : Separated U)
    (h : ∀ j, ∑ i, U i j ^ 2 = 1) : Uᵀ * U = 1 := by
  rw [hs.gram, funext h, diagonal_one]

theorem transpose_norm (A : Matrix I J ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

/-- The projection onto a column space pays at most twice the inclusion commutator. -/
theorem projection_commutator {U : Matrix I J ℝ} (hi : Uᵀ * U = 1)
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ‖A * (U * Uᵀ) - U * Uᵀ * A‖ ≤ 2 * ‖A * U - U * B‖ := by
  have hn := norm_le_one_of_transpose_mul hi
  have eq : A * (U * Uᵀ) - U * Uᵀ * A =
      (A * U - U * B) * Uᵀ - U * (A * U - U * B)ᵀ := by
    rw [transpose_sub, transpose_mul, transpose_mul, hA, hB, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc U B, ← Matrix.mul_assoc U Uᵀ,
      Matrix.mul_assoc A]
    abel
  rw [eq, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans ?_)
    ((l2_opNorm_mul _ _).trans ?_))
  · rw [transpose_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) hn
  · rw [transpose_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hn

theorem Separated.projection_cut_bound {U : Matrix I J ℝ} (hs : Separated U)
    (hi : Uᵀ * U = 1) {w : I → ℝ} {w' : J → ℝ} {b h : ℝ} (hm : SecondMoment U w w' b)
    (hb : 0 ≤ b) (hh : 0 < h) :
    ‖cut w h * (U * Uᵀ) - U * Uᵀ * cut w h‖ ≤ 2 * (b / h) := by
  exact (projection_commutator hi (cut w h) (cut w' h) (by simp [cut])
    (by simp [cut])).trans (by gcongr; exact hs.cut_bound hm hb hh)

/-- An additional present-sector identity column has zero movement. The mixing
coefficient on the absent sector then contributes exactly a factor √p. -/
theorem point_moment {U : Matrix I J ℝ} {w : I → ℝ} {w' : J → ℝ} {b p : ℝ}
    (hp : 0 ≤ p) (hm : SecondMoment U w w' b) :
    SecondMoment (fromRows (√p • U) (√(1 - p) • (1 : Matrix J J ℝ)))
      (Sum.elim w w') w' (√p * b) := by
  intro j
  rw [Fintype.sum_sum_type, mul_pow, Real.sq_sqrt hp]
  have hzero : ∑ l : J, (w' l - w' j) ^ 2 * (√(1 - p) * (1 : Matrix J J ℝ) l j) ^ 2 = 0 := by
    apply sum_eq_zero
    intro l _
    by_cases he : l = j
    · simp [he]
    simp [he]
  simp only [fromRows_apply_inr, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul, hzero, add_zero,
    fromRows_apply_inl, Sum.elim_inl]
  simp only [mul_pow, Real.sq_sqrt hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm j) hp)
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

/-- The isometry for one compatible orientation of a queried point. -/
def mix (p : ℝ) (U : Matrix I J ℝ) : Matrix (I ⊕ J) J ℝ :=
  fromRows (√p • U) (√(1 - p) • (1 : Matrix J J ℝ))

theorem Separated.mix {U : Matrix I J ℝ} (hs : Separated U) (p : ℝ) :
    Separated (Tree.mix p U) := by
  rintro (i | i) j l hj hl
  · simp only [Tree.mix, fromRows_apply_inl, Matrix.smul_apply, smul_eq_mul] at hj hl
    exact hs (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hl)
  have h1 : i = j := by_contra fun h => hj (by simp [Tree.mix, h])
  have h2 : i = l := by_contra fun h => hl (by simp [Tree.mix, h])
  exact h1.symm.trans h2

theorem mix_isometry {U : Matrix I J ℝ} (hi : Uᵀ * U = 1)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (mix p U)ᵀ * mix p U = 1 := by
  rw [mix, transpose_fromRows, fromCols_mul_fromRows, transpose_smul, transpose_smul,
    transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hi,
    Matrix.one_mul, smul_smul, smul_smul, ← sq, ← sq, Real.sq_sqrt hp,
    Real.sq_sqrt (sub_nonneg.mpr hp'), ← add_smul, add_sub_cancel, one_smul]

/-- The point query cutoff bound for a fixed orientation. -/
theorem Separated.mix_cut_bound {U : Matrix I J ℝ} (hs : Separated U)
    (hi : Uᵀ * U = 1) {w : I → ℝ} {w' : J → ℝ} {b h p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : SecondMoment U w w' b) (hb : 0 ≤ b) (hh : 0 < h) :
    ‖cut (Sum.elim w w') h * (Tree.mix p U * (Tree.mix p U)ᵀ) -
      Tree.mix p U * (Tree.mix p U)ᵀ * cut (Sum.elim w w') h‖ ≤ 2 * (√p * b / h) :=
  (hs.mix _).projection_cut_bound (mix_isometry hi hp hp') (point_moment hp hm)
    (by positivity) hh

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
