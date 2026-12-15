import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedMask
import QuantumQueryProblems.GraphCollision.Upper.MarkedSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A signed certificate for graph collision from predicted neighbor counts

The graph may have labels outside the row and column sets. The positive promise only
requires a single marked column with exactly one marked row neighbor. The predictions
are public and need to satisfy an accuracy condition on negative inputs only.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

variable {V X Y : Type} [Fintype V] [DecidableEq V]

/-- Some marked column has exactly one marked neighbor among the rows. -/
def signedPositive (G : SimpleGraph V) (A B : Finset V) (x : V → Bool) : Prop :=
  ∃ u ∈ B, ∃ v ∈ A, G.Adj u v ∧ x u = true ∧ x v = true ∧
    ∀ i ∈ A, G.Adj u i → x i = true → i = v

theorem signedPositive.hasCollision {G : SimpleGraph V} {A B : Finset V} {x : V → Bool}
    (h : signedPositive G A B x) : HasCollision G x := by
  obtain ⟨u, _, v, _, hG, hu, hv, _⟩ := h
  exact ⟨u, v, hG, hu, hv⟩

namespace Signed

noncomputable section

/-- A choice of the marked edge of a positive input. -/
structure Hit (G : SimpleGraph V) (A B : Finset V) (y : V → Bool) where
  col : V
  row : V
  memCol : col ∈ B
  memRow : row ∈ A
  edge : G.Adj col row
  markedCol : y col = true
  markedRow : y row = true
  uniqueRow : ∀ i ∈ A, G.Adj col i → y i = true → i = row

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    {l : X → V → Bool} {r : Y → V → Bool} {p : ℝ}

def hitOfPositive {y : V → Bool} (h : signedPositive G A B y) : Hit G A B y :=
  Classical.choice (by
    obtain ⟨u, hu, v, hv, hadj, hyu, hyv, huniq⟩ := h
    exact ⟨⟨u, v, hu, hv, hadj, hyu, hyv, huniq⟩⟩)

/-- The multiplier left over after paying for disagreements at the other neighbors. -/
def coeff (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (d : V → ℝ)
    (x : V → Bool) (u : V) : ℝ :=
  1 - (((markedNbrs G A x u).card : ℝ) - 1) / d u

/-- The square of the negative vector norm in the column term. -/
def residual (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (d : V → ℝ)
    (x : V → Bool) : ℝ :=
  ∑ u ∈ B, ((markedNbrs G A x u).card : ℝ) * (coeff G A d x u) ^ 2

lemma row_factor (hp : 0 < p) (hp' : p ≤ 1) (l : X → V → Bool)
    (w : ∀ y, Hit G A B (r y)) :
    Factor l r (fun x y => if l x (w y).row = true then 0 else mask p A (l x) (r y))
      (Real.sqrt A.card) := by
  rw [← mul_one (A.card : ℝ)]
  refine Factor.support (fun _ => A) (fun y => {(w y).row})
    (fun x _ => vec p A (l x)) (fun y _ => vec p A (r y))
    ?_ (by positivity) (by norm_num) ?_ ?_
  · intro x y
    simp [inter_eq_right.mpr (singleton_subset_iff.mpr (w y).memRow),
      (w y).markedRow, vec_dot hp hp']
  · intro x
    simp [vec_mass hp hp']
  · intro y
    simp [vec_mass hp hp']

private lemma hit_inter (x : V → Bool) {y : V → Bool} (w : Hit G A B y) :
    markedIn A x ∩ (G.neighborFinset w.col).erase w.row =
      (markedNbrs G A x w.col).erase w.row := by
  ext i
  simp only [markedIn, markedNbrs, marked, mem_inter, mem_filter, mem_erase, mem_univ, true_and]
  tauto

private lemma hit_mem (x : V → Bool) {y : V → Bool} (w : Hit G A B y) :
    w.row ∈ markedNbrs G A x w.col ↔ x w.row = true := by
  simp [markedNbrs, marked, w.edge, w.memRow]

private lemma hit_ne {x y : V → Bool} (w : Hit G A B y) {i : V}
    (hi : i ∈ (markedNbrs G A x w.col).erase w.row) : x i ≠ y i := by
  simp only [markedNbrs, marked, mem_erase, mem_inter, mem_filter,
    mem_univ, SimpleGraph.mem_neighborFinset, true_and] at hi
  obtain ⟨hne, hadj, hiA, hx⟩ := hi
  exact fun heq => hne (w.uniqueRow i hiA hadj (heq.symm.trans hx))

private lemma nbr_sum (hp : 0 < p) (hp' : p ≤ 1) (x y : V → Bool)
    (w : Hit G A B y) (d : V → ℝ) :
    (∑ i ∈ markedIn A x ∩ (G.neighborFinset w.col).erase w.row,
        if x i = y i then 0 else
          dot (vec p A x) (fun k => (1 / d w.col) * pin p A y w.row k)) =
      if x w.row = true then (1 - coeff G A d x w.col) * mask p A x y else 0 := by
  rw [hit_inter x w]
  have hdot : dot (vec p A x) (fun k => (1 / d w.col) * pin p A y w.row k) =
      (1 / d w.col) * (if x w.row = true then mask p A x y else 0) := by
    rw [← vec_pin hp hp' A x y w.memRow w.markedRow, dot, dot, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [hdot]
  rw [sum_congr rfl (fun i hi => ite_eq_right (hit_ne w hi)), sum_const, nsmul_eq_mul]
  by_cases hx : x w.row = true
  · have hm := (hit_mem x w).mpr hx
    rw [ite_eq_left hx, ite_eq_left hx, card_erase_of_mem hm,
      Nat.cast_sub (card_pos.mpr ⟨_, hm⟩), Nat.cast_one, coeff]
    ring
  · simp [hx]

lemma neighbor_factor (hp : 0 < p) (hp' : p ≤ 1)
    (w : ∀ y, Hit G A B (r y)) (d : V → ℝ) {R D T : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hT : 0 < T)
    (hdegree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hd : ∀ u ∈ B, T ≤ d u)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R) :
    Factor l r (fun x y => if l x (w y).row = true then
      (1 - coeff G A d (l x) (w y).col) * mask p A (l x) (r y) else 0)
      (Real.sqrt (R * D / (p * T ^ 2))) := by
  rw [mul_div_assoc]
  refine Factor.support (fun x => markedIn A (l x))
    (fun y => (G.neighborFinset (w y).col).erase (w y).row)
    (fun x _ => vec p A (l x))
    (fun y _ k => (1 / d (w y).col) * pin p A (r y) (w y).row k)
    (fun x y => nbr_sum hp hp' (l x) (r y) (w y) d) hR (by positivity) ?_ ?_
  · intro x
    simpa only [vec_mass hp hp', sum_const, nsmul_eq_mul, mul_one] using hl x
  · intro y
    have hsize : (((G.neighborFinset (w y).col).erase (w y).row).card : ℝ) ≤ D := by
      refine le_trans ?_ (hdegree _ (w y).memCol)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast card_erase_le
    have hdu := hd _ (w y).memCol
    simp only [dot_mul, pin_mass hp hp', sum_const, nsmul_eq_mul]
    rw [show (1 / d (w y).col) * (1 / d (w y).col) * (1 / p) =
      1 / (p * d (w y).col ^ 2) by ring, ← mul_div_assoc, mul_one]
    exact div_le_div₀ hD hsize (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hdu 2) hp.le)

private def setVec (S : Finset V) (a : ℝ) (i : V) : ℝ := if i ∈ S then a else 0

private lemma setVec_mass (S : Finset V) (a : ℝ) :
    dot (setVec S a) (setVec S a) = S.card * a ^ 2 := by
  rw [dot, ← nsmul_eq_mul, ← sum_const, ← sum_ite_mem_eq S]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [setVec, hi, sq]

private lemma setVec_hit (S : Finset V) (a : ℝ) (v : V) :
    dot (setVec S a) (setVec {v} 1) = if v ∈ S then a else 0 := by
  simp [dot, setVec]

/-- The column component can charge the physical column bits directly. -/
lemma column_factor (l₀ : X → V → Bool) (r₀ : Y → V → Bool)
    (left : ∀ x, ∀ i ∈ B, l₀ x i = l x i) (right : ∀ y, ∀ i ∈ B, r₀ y i = r y i)
    (hp : 0 < p) (hp' : p ≤ 1)
    (w : ∀ y, Hit G A B (r y)) (d : V → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hneg : ∀ x, ¬ HasCollision G (l x))
    (hres : ∀ x, residual G A B d (l x) ≤ L) :
    Factor l₀ r₀ (fun x y => if l x (w y).row = true then
      coeff G A d (l x) (w y).col * mask p A (l x) (r y) else 0)
      (Real.sqrt L) := by
  rw [← mul_one L]
  refine Factor.support (fun _ => B) (fun y => {(w y).col})
    (fun x u (k : (V → Option Bool) × V) => vec p A (l x) k.1 *
      setVec (markedNbrs G A (l x) u) (coeff G A d (l x) u) k.2)
    (fun y _ k => vec p A (r y) k.1 * setVec {(w y).row} 1 k.2)
    ?_ hL (by norm_num) ?_ ?_
  · intro x y
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (w y).memCol), sum_singleton,
      dot_prod, vec_dot hp hp', setVec_hit]
    simp only [hit_mem (l x) (w y), left x _ (w y).memCol, right y _ (w y).memCol]
    by_cases hx : l x (w y).row = true
    · have hne : l x (w y).col ≠ r y (w y).col := by
        intro heq
        exact hneg x ⟨_, _, (w y).edge, heq.trans (w y).markedCol, hx⟩
      simp [hx, hne, mul_comm]
    · simp [hx]
  · intro x
    simpa only [dot_prod, vec_mass hp hp', one_mul, setVec_mass, residual] using hres x
  · intro y
    simp [dot_prod, vec_mass hp hp', setVec_mass]

/-- The exact signed certificate with a weighted residual bound. -/
theorem factor (hp : 0 < p) (hp' : p ≤ 1) (w : ∀ y, Hit G A B (r y))
    (d : V → ℝ) {R D T L : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hT : 0 < T) (hL : 0 ≤ L)
    (hdegree : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hd : ∀ u ∈ B, T ≤ d u)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (r y)).card : ℝ) ≤ R)
    (hneg : ∀ x, ¬ HasCollision G (l x))
    (hres : ∀ x, residual G A B d (l x) ≤ L) :
    Factor l r (fun _ _ => 1)
      (2 * p * Real.sqrt (A.card * R) + Real.sqrt A.card +
        Real.sqrt (R * D / (p * T ^ 2)) + Real.sqrt L) := by
  have h₀ := complement_factor hp hp' A l r hR hl hr
  have h₁ := row_factor hp hp' l w
  have h₂ := neighbor_factor hp hp' w d hR hD hT hdegree hd hl
  have h₃ := column_factor l r (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp hp' w d hL hneg hres
  refine (((h₀.add h₁).add h₂).add h₃).congr fun x y => ?_
  by_cases h : l x (w y).row = true
  · simp only [ite_eq_left h]
    ring
  · simp [h]

end

end Signed

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
