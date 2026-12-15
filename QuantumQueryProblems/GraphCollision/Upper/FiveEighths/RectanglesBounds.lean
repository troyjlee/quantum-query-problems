import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RectanglesSelection

/-!
# Row codegrees after testing the selected rectangles

The degree bounds always refer to the original piece. A threshold is
cumulative and includes the diagonal. A list can contain its own center.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B : Finset V} {d d' P C q c h : ℝ} {L : ℕ}

/-- Codegree as a real number, including the diagonal. -/
abbrev rowCodegree (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  ((commonNeighbors G u v).card : ℝ)

/-- The rows in the rectangle at a given center and cumulative threshold. -/
def rectangleRows (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (u : V) (c : ℝ) : Finset V :=
  A.filter (fun v => c ≤ rowCodegree G u v)

/-- Row and column degree caps inherited from an initial bipartite piece. -/
structure RectangleFrame (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (P d d' : ℝ) : Prop where
  nbrs : ∀ u ∈ A, G.neighborFinset u ⊆ B
  row : ∀ u ∈ A, (G.degree u : ℝ) ≤ P * d
  col : ∀ w ∈ B, (G.degree w : ℝ) ≤ P * d'

theorem rect_neighbors_mono (le : H ≤ G) (u : V) : H.neighborFinset u ⊆ G.neighborFinset u :=
  fun w hv => (G.mem_neighborFinset _ w).mpr (le ((H.mem_neighborFinset _ w).mp hv))

theorem RectangleFrame.mono (fr : RectangleFrame G A B P d d') (le : H ≤ G) :
    RectangleFrame H A B P d d' := by
  have aux (u : V) : (H.degree u : ℝ) ≤ G.degree u := by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    exact_mod_cast card_le_card (rect_neighbors_mono le u)
  exact ⟨fun u hu => (rect_neighbors_mono le u).trans (fr.nbrs u hu),
    fun u hu => (aux u).trans (fr.row u hu), fun w hw => (aux w).trans (fr.col w hw)⟩

theorem rectangleRows_mono (le : H ≤ G) (u : V) :
    rectangleRows H A u c ⊆ rectangleRows G A u c := by
  intro v hv
  obtain ⟨hvA, hcv⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hvA, hcv.trans ?_⟩
  exact_mod_cast card_le_card (inter_subset_inter
    (rect_neighbors_mono le u) (rect_neighbors_mono le v))

theorem rowCodegree_le_degree (u v : V) : rowCodegree G u v ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact_mod_cast card_le_card (inter_subset_left : commonNeighbors G u v ⊆ G.neighborFinset u)

/-- Double count the length-two walks. -/
theorem sum_rowCodegree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (u : V) :
    ∑ v ∈ A, rowCodegree G u v =
      ∑ w ∈ G.neighborFinset u, ((A ∩ G.neighborFinset w).card : ℝ) := by
  have aux (v : V) : rowCodegree G u v =
      ∑ w ∈ G.neighborFinset u, if G.Adj v w then (1 : ℝ) else 0 := by
    rw [sum_boole]
    have eq : commonNeighbors G u v = (G.neighborFinset u).filter (G.Adj v) := by
      ext
      simp [commonNeighbors]
    rw [rowCodegree, eq]
  simp_rw [aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_boole]
  congr 2
  ext v
  simp [G.adj_comm]

theorem RectangleFrame.twoStep (fr : RectangleFrame G A B P d d')
    (dc : 0 ≤ P * d') {u : V} (hu : u ∈ A) :
    ∑ v ∈ A, rowCodegree G u v ≤ (P * d) * (P * d') := by
  rw [sum_rowCodegree_eq]
  have du := fr.row u hu
  rw [← G.card_neighborFinset_eq_degree] at du
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset u, P * d' := by
      refine sum_le_sum fun w hw => le_trans ?_ (fr.col w (fr.nbrs u hu hw))
      rw [← G.card_neighborFinset_eq_degree]
      exact_mod_cast card_le_card (inter_subset_right : A ∩ G.neighborFinset w ⊆ _)
    _ = ((G.neighborFinset u).card : ℝ) * (P * d') := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right du dc

theorem rectangleRows_mass (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (u : V) (c : ℝ) :
    ((rectangleRows G A u c).card : ℝ) * c ≤ ∑ v ∈ A, rowCodegree G u v := by
  calc
    _ = ∑ _v ∈ rectangleRows G A u c, c := by simp
    _ ≤ ∑ v ∈ rectangleRows G A u c, rowCodegree G u v :=
      sum_le_sum (fun _ hv => (mem_filter.mp hv).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

/-- Half the target cap for the number of rows at threshold c. -/
def rectangleCut (d C q c : ℝ) : ℝ :=
  max (d * C / c) (d ^ 2 * q * C ^ 3 / c ^ 3)

/-- The invariant required from the deletion steps, through all L thresholds. -/
def RectangleCaps (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (d C q : ℝ) (L : ℕ) : Prop :=
  ∀ k < L, ∀ u ∈ A,
    ((rectangleRows G A u (C * 2 ^ k)).card : ℝ) ≤ 2 * rectangleCut d C q (C * 2 ^ k)

theorem RectangleCaps.mono (caps : RectangleCaps G A d C q L) (le : H ≤ G) :
    RectangleCaps H A d C q L :=
  fun k hk u hu => le_trans (by exact_mod_cast card_le_card (rectangleRows_mono
    (A := A) (c := C * 2 ^ k) le u)) (caps k hk u hu)

private theorem bucket_energy {r : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (hp : 0 ≤ P) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (walk : r * c ≤ (P * d) * (P * d')) (deg : 0 < r → c ≤ P * d)
    (cap : r ≤ 2 * rectangleCut d C q c) :
    r * (4 * c ^ 2) ≤ 8 * P * (d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3)) := by
  rcases hr.eq_or_lt with hz | hp'
  · rw [← hz]; simp only [zero_mul]; positivity
  unfold rectangleCut at cap
  rcases max_choice (d * C / c) (d ^ 2 * q * C ^ 3 / c ^ 3) with h | h
  · rw [h, ← mul_div_assoc] at cap
    have h1 := (le_div_iff₀ hc).mp cap
    calc
      _ = 4 * (r * c) * c := by ring
      _ ≤ 4 * (2 * (d * C)) * (P * d) := by gcongr; exact deg hp'
      _ = 8 * P * (d ^ 2 * C) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · rw [h, ← mul_div_assoc] at cap
    have h1 := (le_div_iff₀ (by positivity : 0 < c ^ 3)).mp cap
    have sq : (r * c ^ 2) ^ 2 ≤ (2 * P * Real.sqrt (d ^ 3 * d' * q * C ^ 3)) ^ 2 := by
      calc
        _ = (r * c) * (r * c ^ 3) := by ring
        _ ≤ ((P * d) * (P * d')) * (2 * (d ^ 2 * q * C ^ 3)) := by gcongr
        _ ≤ _ := by
          rw [mul_pow (2 * P), Real.sq_sqrt (by positivity)]
          nlinarith only [show 0 ≤ P ^ 2 * d ^ 3 * d' * q * C ^ 3 by positivity]
    have h2 : r * c ^ 2 ≤ 2 * P * Real.sqrt (d ^ 3 * d' * q * C ^ 3) :=
      le_of_sq_le_sq sq (by positivity)
    have h3 : 0 ≤ P * (d ^ 2 * C) := by positivity
    linarith

private theorem bucket_tail {r : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hq : 0 ≤ q) (hhc : h ≤ 2 * c)
    (cap : r ≤ 2 * rectangleCut d C q c) :
    r * (2 * c) ≤ 4 * d * C + 16 * d ^ 2 * q * C ^ 3 / h ^ 2 := by
  unfold rectangleCut at cap
  rcases max_choice (d * C / c) (d ^ 2 * q * C ^ 3 / c ^ 3) with hs | hs
  · rw [hs, ← mul_div_assoc] at cap
    have h1 := (le_div_iff₀ hc).mp cap
    have h2 : 0 ≤ 16 * d ^ 2 * q * C ^ 3 / h ^ 2 := by positivity
    linarith
  · rw [hs, ← mul_div_assoc] at cap
    have h1 := (le_div_iff₀ (by positivity : 0 < c ^ 3)).mp cap
    calc
      _ ≤ 4 * d ^ 2 * q * C ^ 3 / c ^ 2 := by
        apply (le_div_iff₀ (by positivity : 0 < c ^ 2)).mpr
        linarith
      _ = 16 * d ^ 2 * q * C ^ 3 / (2 * c) ^ 2 := by ring
      _ ≤ 16 * d ^ 2 * q * C ^ 3 / h ^ 2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)


private theorem dyadic_energy {x : ℝ} (hx : 0 ≤ x) (hC : 0 < C) (hL : x < C * 2 ^ L) :
    x ^ 2 ≤ C * x + ∑ k ∈ range L, if C * 2 ^ k ≤ x then 4 * (C * 2 ^ k) ^ 2 else 0 := by
  induction L with
  | zero => simp at hL ⊢; nlinarith
  | succ L ih =>
    rw [sum_range_succ]
    by_cases hi : C * 2 ^ L ≤ x
    · rw [ite_eq_left hi]
      have hn : 0 ≤ ∑ k ∈ range L, if C * 2 ^ k ≤ x then 4 * (C * 2 ^ k) ^ 2 else 0 :=
        sum_nonneg (fun _ _ => by split <;> positivity)
      rw [pow_succ, ← mul_assoc] at hL
      have he := pow_le_pow_left₀ hx hL.le 2
      nlinarith [mul_nonneg hC.le hx]
    · rw [ite_eq_right hi, add_zero]
      exact ih (lt_of_not_ge hi)

private theorem dyadic_tail {x : ℝ} (hC : 0 < C) (hh : 2 * C ≤ h) (hL : x < C * 2 ^ L) :
    (if h ≤ x then x else 0) ≤ ∑ k ∈ range L,
      if h ≤ 2 * (C * 2 ^ k) then (if C * 2 ^ k ≤ x then 2 * (C * 2 ^ k) else 0) else 0 := by
  induction L with
  | zero =>
    simp at hL
    rw [ite_eq_right (by linarith : ¬ h ≤ x)]
    simp
  | succ L ih =>
    have nn (k : ℕ) : 0 ≤ if h ≤ 2 * (C * 2 ^ k) then
        (if C * 2 ^ k ≤ x then 2 * (C * 2 ^ k) else 0) else 0 := by split_ifs <;> positivity
    by_cases hi : C * 2 ^ L ≤ x
    · by_cases hhx : h ≤ x
      · rw [pow_succ, ← mul_assoc] at hL
        rw [ite_eq_left hhx, sum_range_succ,
          ite_eq_left (by linarith : h ≤ 2 * (C * 2 ^ L)), ite_eq_left hi]
        exact le_add_of_nonneg_of_le (sum_nonneg fun k _ => nn k) (by linarith)
      · rw [ite_eq_right hhx]
        exact sum_nonneg fun k _ => nn k
    · rw [sum_range_succ]
      exact le_add_of_le_of_nonneg (ih (lt_of_not_ge hi)) (nn L)

theorem rect_energy_simplify (hd : 0 ≤ d) (hd' : 0 ≤ d') (hC : 0 ≤ C)
    (hP : 8 ≤ P) (hLP : (L : ℝ) ≤ P) :
    C * ((P * d) * (P * d')) + L * (8 * P * (d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3))) ≤
      P ^ 6 * (d * d' * C + d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3)) := by
  have hp : 1 ≤ P := by linarith
  have h1 : P ^ 2 ≤ P ^ 6 := pow_le_pow_right₀ hp (by norm_num)
  have h2 : (L : ℝ) * (8 * P) ≤ P ^ 6 := by
    calc
      _ ≤ P * (P * P) := by gcongr
      _ = P ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ d * d' * C)
  have h4 := mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3))
  linarith

theorem rect_tail_simplify (hd : 0 ≤ d) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hP : 8 ≤ P) (hLP : (L : ℝ) ≤ P) :
    (L : ℝ) * (4 * d * C + 16 * d ^ 2 * q * C ^ 3 / h ^ 2) ≤
      P ^ 3 * (d * C + d ^ 2 * q * C ^ 3 / h ^ 2) := by
  have hp : 0 ≤ P := by linarith
  have h1 : (L : ℝ) * 16 ≤ P ^ 3 := by
    calc
      _ ≤ P * P ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ d * C + d ^ 2 * q * C ^ 3 / h ^ 2)
  have hl : 0 ≤ (L : ℝ) * d * C := by positivity
  simp only [div_eq_mul_inv] at hm ⊢
  linarith

/-- The sum of squares bound in Theorem 1, including the diagonal. -/
theorem RectangleCaps.energy (caps : RectangleCaps G A d C q L)
    (fr : RectangleFrame G A B P d d') (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hC : 0 < C) (hq : 0 ≤ q) (hP : 8 ≤ P) (hLP : (L : ℝ) ≤ P)
    (hL : (Fintype.card V : ℝ) < C * 2 ^ L) {u : V} (hu : u ∈ A) :
    ∑ v ∈ A, rowCodegree G u v ^ 2 ≤
      P ^ 6 * (d * d' * C + d ^ 2 * C + Real.sqrt (d ^ 3 * d' * q * C ^ 3)) := by
  have hp : 0 ≤ P := by linarith
  have walk := fr.twoStep (by positivity) hu
  have hx (v : V) : rowCodegree G u v < C * 2 ^ L :=
    lt_of_le_of_lt (by exact_mod_cast card_le_univ (commonNeighbors G u v)) hL
  apply le_trans _ (rect_energy_simplify hd hd' hC.le hP hLP)
  apply le_trans (sum_le_sum (s := A) fun v _ => dyadic_energy (Nat.cast_nonneg _) hC (hx v))
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  apply add_le_add (mul_le_mul_of_nonneg_left walk hC.le)
  rw [← card_range L, ← nsmul_eq_mul, ← sum_const, card_range]
  apply sum_le_sum
  intro k hk
  let w := C * 2 ^ k
  have hw : 0 < w := by unfold w; positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have cap := caps k (mem_range.mp hk) u hu
  refine bucket_energy (Nat.cast_nonneg _) hw hd hd' hp hC.le hq
    ((rectangleRows_mass G A u w).trans walk) ?_ cap
  intro hne
  change 0 < ((rectangleRows G A u w).card : ℝ) at hne
  obtain ⟨v, hv⟩ := card_pos.mp (by
    exact_mod_cast hne : 0 < (rectangleRows G A u w).card)
  exact (mem_filter.mp hv).2.trans ((rowCodegree_le_degree u v).trans (fr.row u hu))

/-- The high-codegree tail in Theorem 1, for every cutoff above twice C. -/
theorem RectangleCaps.tail (caps : RectangleCaps G A d C q L)
    (hd : 0 ≤ d) (hC : 0 < C) (hq : 0 ≤ q) (hP : 8 ≤ P) (hLP : (L : ℝ) ≤ P)
    (hL : (Fintype.card V : ℝ) < C * 2 ^ L) {u : V} (hu : u ∈ A) (hh : 2 * C ≤ h) :
    ∑ v ∈ A with h ≤ rowCodegree G u v, rowCodegree G u v ≤
      P ^ 3 * (d * C + d ^ 2 * q * C ^ 3 / h ^ 2) := by
  have hx (v : V) : rowCodegree G u v < C * 2 ^ L :=
    lt_of_le_of_lt (by exact_mod_cast card_le_univ (commonNeighbors G u v)) hL
  rw [sum_filter]
  apply le_trans _ (rect_tail_simplify hd hC.le hq hP hLP)
  apply le_trans (sum_le_sum (s := A) fun v _ => dyadic_tail hC hh (hx v))
  rw [sum_comm, ← card_range L, ← nsmul_eq_mul, ← sum_const, card_range]
  apply sum_le_sum
  intro k hk
  rw [sum_ite_irrel]
  split_ifs with hhc
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact bucket_tail (by positivity) (by linarith) hd hC.le hq hhc (caps k (mem_range.mp hk) u hu)
  · simp only [sum_const_zero]; positivity

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
