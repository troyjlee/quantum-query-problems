import QuantumQueryProblems.GraphCollision.Lower.Tree.Movement

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Expansion of a tree inclusion in independent binary registers

A newly free inactive child expands with probabilities 1−r,r. A label required
to be unmarked expands with probabilities 1−s,s. A path node becoming free
can instead have reversed probabilities. The second moment and the exponential
tail below allow all these registers to have different probabilities.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {H I J : Type} [DecidableEq H] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Product amplitude with the coordinates of S in their nondefault state. -/
def tensor (a b : H → ℝ) (L S : Finset H) : ℝ :=
  (∏ i ∈ S, b i) * ∏ i ∈ L \ S, a i

private theorem tensor_step (a b : H → ℝ) (L : Finset H) (h : H) (hh : h ∉ L)
    (f : ℕ → ℝ) :
    ∑ S ∈ (insert h L).powerset, tensor a b (insert h L) S ^ 2 * f S.card =
      ∑ S ∈ L.powerset, tensor a b L S ^ 2 *
        (a h ^ 2 * f S.card + b h ^ 2 * f (S.card + 1)) := by
  rw [sum_powerset_insert hh, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hn : h ∉ S := fun h' => hh (mem_powerset.mp hS h')
  have h1 : insert h L \ S = insert h (L \ S) := by
    ext i
    by_cases hi : i = h <;> simp [hi, hn]
  have h2 : insert h L \ insert h S = L \ S := by
    ext i
    by_cases hi : i = h <;> simp [hi, hh]
  have hm : h ∉ L \ S := by simp [hh]
  simp only [tensor, h1, h2, prod_insert hn, prod_insert hm, card_insert_of_notMem hn]
  ring

theorem tensor_mass {a b : H → ℝ} (hn : ∀ i, a i ^ 2 + b i ^ 2 = 1) (L : Finset H) :
    ∑ S ∈ L.powerset, tensor a b L S ^ 2 = 1 := by
  induction L using Finset.induction_on with
  | empty => simp [tensor]
  | insert h L hh ih =>
    have hstep := tensor_step a b L h hh (fun _ => 1)
    simpa only [mul_one, hn, ih] using hstep

/-- A second moment bound in terms of the sum of the excitation probabilities. -/
theorem tensor_second {a b : H → ℝ} (hn : ∀ i, a i ^ 2 + b i ^ 2 = 1) (L : Finset H)
    (c : ℝ) :
    ∑ S ∈ L.powerset, tensor a b L S ^ 2 * (c + S.card) ^ 2 ≤
      (c + ∑ i ∈ L, b i ^ 2) ^ 2 + ∑ i ∈ L, b i ^ 2 := by
  induction L using Finset.induction_on generalizing c with
  | empty => simp [tensor]
  | insert h L hh ih =>
    have step := tensor_step a b L h hh (fun t => (c + t) ^ 2)
    rw [step, sum_insert hh]
    calc
      _ = a h ^ 2 * (∑ S ∈ L.powerset, tensor a b L S ^ 2 * (c + S.card) ^ 2) +
          b h ^ 2 * (∑ S ∈ L.powerset, tensor a b L S ^ 2 * (c + 1 + S.card) ^ 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun S _ => by push_cast; ring
      _ ≤ a h ^ 2 * ((c + ∑ i ∈ L, b i ^ 2) ^ 2 + ∑ i ∈ L, b i ^ 2) +
          b h ^ 2 * ((c + 1 + ∑ i ∈ L, b i ^ 2) ^ 2 + ∑ i ∈ L, b i ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih c) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (ih (c + 1)) (sq_nonneg _))
      _ ≤ _ := by
        rw [show a h ^ 2 = 1 - b h ^ 2 by linarith [hn h]]
        nlinarith [sq_nonneg (b h ^ 2)]

/-- Evaluation of the generating function at two. -/
theorem tensor_mgf {a b : H → ℝ} (hn : ∀ i, a i ^ 2 + b i ^ 2 = 1) (L : Finset H) :
    ∑ S ∈ L.powerset, tensor a b L S ^ 2 * 2 ^ S.card ≤ Real.exp (∑ i ∈ L, b i ^ 2) := by
  induction L using Finset.induction_on with
  | empty => simp [tensor]
  | insert h L hh ih =>
    have step := tensor_step a b L h hh (fun t => 2 ^ t)
    rw [step, sum_insert hh, Real.exp_add]
    calc
      _ = (1 + b h ^ 2) * ∑ S ∈ L.powerset, tensor a b L S ^ 2 * 2 ^ S.card := by
        rw [mul_sum, show a h ^ 2 = 1 - b h ^ 2 by linarith [hn h]]
        exact sum_congr rfl fun S _ => by rw [pow_succ]; ring
      _ ≤ _ := by
        gcongr
        simpa only [add_comm] using Real.add_one_le_exp (b h ^ 2)

theorem tensor_tail {a b : H → ℝ} (hn : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (L : Finset H) (t : ℕ) :
    ∑ S ∈ L.powerset.filter (fun S => t ≤ S.card), tensor a b L S ^ 2 ≤
      Real.exp (∑ i ∈ L, b i ^ 2) / 2 ^ t := by
  rw [le_div_iff₀ (by positivity), sum_mul, sum_filter]
  apply le_trans _ (tensor_mgf hn L)
  refine sum_le_sum fun S _ => ?_
  split
  · gcongr
    norm_num
  positivity

/-- A column expands independently over the newly free coordinates. A target
retains the old column and the set of excitations in the new coordinates. -/
structure Expansion (H I J : Type) [DecidableEq H] where
  free : J → Finset H
  first : J → H → ℝ
  second : J → H → ℝ
  unit : ∀ j g, first j g ^ 2 + second j g ^ 2 = 1
  push : J → Finset H → I
  unique : ∀ j l S T, S ⊆ free j → T ⊆ free l → push j S = push l T → j = l ∧ S = T

namespace Expansion

variable (E : Expansion H I J)

/-- The expansion matrix, from restricted to less restricted registers. -/
def mat : Matrix I J ℝ := of fun i j =>
  ∑ S ∈ (E.free j).powerset,
    if E.push j S = i then tensor (E.first j) (E.second j) (E.free j) S else 0

theorem mat_push (j : J) {S : Finset H} (h : S ⊆ E.free j) :
    E.mat (E.push j S) j = tensor (E.first j) (E.second j) (E.free j) S := by
  rw [mat, of_apply, sum_eq_single_of_mem S (mem_powerset.mpr h), ite_eq_left_iff]
  · simp
  intro T ht hts
  exact ite_eq_right fun he => hts (E.unique j j T S (mem_powerset.mp ht) h he).2

theorem mem_of_ne_zero {i : I} {j : J} (h : E.mat i j ≠ 0) :
    ∃ S ⊆ E.free j, E.push j S = i := by
  by_contra! hno
  apply h
  rw [mat, of_apply]
  exact sum_eq_zero fun S hs => ite_eq_right (hno S (mem_powerset.mp hs))

theorem separated : Separated E.mat := by
  intro i j l hj hl
  obtain ⟨S, hs, hsi⟩ := E.mem_of_ne_zero hj
  obtain ⟨T, ht, hti⟩ := E.mem_of_ne_zero hl
  exact (E.unique j l S T hs ht (hsi.trans hti.symm)).1

/-- Integrating any weight against one squared column reduces to a Bernoulli product. -/
theorem weighted_column (j : J) (f : I → ℝ) :
    ∑ i, E.mat i j ^ 2 * f i =
    ∑ S ∈ (E.free j).powerset,
      tensor (E.first j) (E.second j) (E.free j) S ^ 2 * f (E.push j S) := by
  let p := (E.free j).powerset
  have hinj : Set.InjOn (E.push j) (↑p : Set (Finset H)) := by
    intro S hs T ht he
    exact (E.unique j j S T (mem_powerset.mp hs) (mem_powerset.mp ht) he).2
  calc
    _ = ∑ i ∈ p.image (E.push j), E.mat i j ^ 2 * f i := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have hh : E.mat i j = 0 := by
        by_contra h
        obtain ⟨S, hS, hsi⟩ := E.mem_of_ne_zero h
        exact hi (mem_image.mpr ⟨S, mem_powerset.mpr hS, hsi⟩)
      simp [hh]
    _ = _ := by
      rw [sum_image hinj]
      exact sum_congr rfl fun S hs => by rw [E.mat_push j (mem_powerset.mp hs)]

theorem isometry : E.matᵀ * E.mat = 1 := by
  refine E.separated.isometry fun j => ?_
  simpa only [mul_one] using (E.weighted_column j (fun _ => 1)).trans
    (by simpa only [mul_one] using tensor_mass (E.unit j) (E.free j))

/-- Expected number of newly excited registers in a column. -/
def mean (j : J) := ∑ i ∈ E.free j, E.second j i ^ 2

theorem mean_nonneg (j : J) : 0 ≤ E.mean j := sum_nonneg fun _ _ => sq_nonneg _

/-- Introducing the point itself or a bounded number of path coordinates costs c.
All other changes are charged to the inserted excitations. -/
def Moves (w : I → ℝ) (w' : J → ℝ) (c : ℝ) : Prop :=
  ∀ j S, S ⊆ E.free j → |w (E.push j S) - w' j| ≤ c + S.card

theorem second_moment {w : I → ℝ} {w' : J → ℝ} {c μ : ℝ}
    (hc : 0 ≤ c) (hm : ∀ j, E.mean j ≤ μ) (h : E.Moves w w' c) :
    SecondMoment E.mat w w' (c + μ + 1) := by
  intro j
  have ht := tensor_second (E.unit j) (E.free j) c
  have hnn := E.mean_nonneg j
  calc
    _ = ∑ i, E.mat i j ^ 2 * (w i - w' j) ^ 2 := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := E.weighted_column j (fun i => (w i - w' j) ^ 2)
    _ ≤ _ := by
      refine le_trans (b := (c + E.mean j) ^ 2 + E.mean j) (le_trans ?_ ht) ?_
      · refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j S (mem_powerset.mp hs)) 2
      have hle := pow_le_pow_left₀ (add_nonneg hc hnn) (add_le_add_right (hm j) c) 2
      nlinarith [hm j]

theorem jump_tail {w : I → ℝ} {w' : J → ℝ} {c μ gap b : ℝ} (t : ℕ)
    (hm : ∀ j, E.mean j ≤ μ) (h : E.Moves w w' c) (hgap : c + t ≤ gap)
    (hb : Real.exp μ / 2 ^ t ≤ b ^ 2) : JumpTail E.mat w w' gap b := by
  intro j
  let f (i : I) : ℝ := if gap ≤ |w i - w' j| then 1 else 0
  calc
    _ = ∑ i, E.mat i j ^ 2 * f i := by simp [sum_filter, f]
    _ = _ := E.weighted_column j f
    _ ≤ ∑ S ∈ (E.free j).powerset.filter (fun S => t ≤ S.card),
        tensor (E.first j) (E.second j) (E.free j) S ^ 2 := by
      rw [sum_filter]
      refine sum_le_sum fun S hs => ?_
      unfold f
      split
      · next he =>
        have hst : (t : ℝ) ≤ S.card := by linarith [h j S (mem_powerset.mp hs)]
        have hle : t ≤ S.card := by exact_mod_cast hst
        simp [hle]
      rw [mul_zero]
      split <;> positivity
    _ ≤ _ := (tensor_tail (E.unit j) (E.free j) t).trans
      ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hm j)) (by positivity)).trans hb)

end Expansion

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
