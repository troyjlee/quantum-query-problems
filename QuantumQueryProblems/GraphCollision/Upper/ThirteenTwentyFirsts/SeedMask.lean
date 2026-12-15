import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedRow

set_option linter.style.header false

/-!
# The two-level sampling mask

Sample a seed at rate ρ. Its bit decides whether the secondary list is
read. All masks and costs in this development refer to physical bits.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

abbrev Index (V : Type) := Bool ⊕ RowIndex V
abbrev Full (V : Type) := V → Index V

def state (p : V → V → ℝ) (q : ℝ) (x : V → Bool) (j : V) : Index V → ℝ
  | .inl false => Real.sqrt (1 - q)
  | .inl true => if x j then 0 else Real.sqrt q
  | .inr z => if x j then Real.sqrt q * rowState p univ x j z else 0

def event (p : V → V → ℝ) (ρ : ℝ) (y : V → Bool) (j i : V) : Index V → ℝ
  | .inl _ => 0
  | .inr z => Real.sqrt ρ * rowProbe p y j i z

def branch (p : V → V → ℝ) (x y : V → Bool) (j : V) : ℝ :=
  if x j = y j then (if x j then rowMask p univ x y j else 1) else 0

def agree (p : V → V → ℝ) (ρ : ℝ) (x y : V → Bool) (j : V) :=
  1 - ρ + ρ * branch p x y j

def full (p : V → V → ℝ) (ρ : ℝ) (S : Finset V) (x y : V → Bool) :=
  ∏ j ∈ S, agree p ρ x y j

def coord (p : V → V → ℝ) (ρ : ℝ) (S : Finset V) (x : V → Bool) (j : V) :=
  state p (if j ∈ S then ρ else 0) x j

def register (p : V → V → ℝ) (ρ : ℝ) (S : Finset V) (x : V → Bool) : Full V → ℝ :=
  tensor (coord p ρ S x)

def detected (p : V → V → ℝ) (ρ : ℝ) (A : Finset V) (y : V → Bool) (j i : V) : Full V → ℝ :=
  tensor (fun k => if k = j then event p ρ y j i else coord p ρ A y k)

omit [DecidableEq V] in
theorem branch_comm (p : V → V → ℝ) (x y : V → Bool) (j : V) :
    branch p x y j = branch p y x j := by
  cases hx : x j <;> cases hy : y j <;> simp [branch,hx,hy,rowMask_comm p univ x y]

omit [DecidableEq V] in
theorem agree_refl (p : V → V → ℝ) (ρ : ℝ) (x : V → Bool) (j : V) :
    agree p ρ x x j = 1 := by simp [agree,branch,rowMask_refl]

omit [DecidableEq V] in
theorem full_comm (p : V → V → ℝ) (ρ : ℝ) (S : Finset V) (x y : V → Bool) :
    full p ρ S x y = full p ρ S y x := by simp only [full,agree,branch_comm p x y]

omit [DecidableEq V] in
theorem full_refl (p : V → V → ℝ) (ρ : ℝ) (S : Finset V) (x : V → Bool) :
    full p ρ S x x = 1 := by simp [full,agree_refl]

variable (D : Rates A p ρ L)
include D

theorem state_dot {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) (x y : V → Bool) (j : V) :
    dot (state p q x j) (state p q y j) = agree p q x y j := by
  have h := dot_mul (Real.sqrt q) (Real.sqrt q)
    (rowState p univ x j) (rowState p univ y j)
  rw [row_dot D,Real.mul_self_sqrt hq] at h
  unfold dot at h
  cases hx : x j <;> cases hy : y j <;>
    simp [dot,Fintype.sum_sum_type,state,hx,hy,Real.mul_self_sqrt hq,agree,branch,
      Real.mul_self_sqrt (sub_nonneg.mpr h1),h]

theorem coord_dot (S : Finset V) (x y : V → Bool) (j : V) :
    dot (coord p ρ S x j) (coord p ρ S y j) =
      if j ∈ S then agree p ρ x y j else 1 := by
  by_cases h : j ∈ S
  · simp only [coord,ite_eq_left h,state_dot D D.pos.le D.small]
  · simp [coord,h,state_dot D (q := 0) (by norm_num) (by norm_num),agree]

theorem register_dot (S : Finset V) (x y : V → Bool) :
    dot (register p ρ S x) (register p ρ S y) = full p ρ S x y := by
  simp only [register,tensor_dot,coord_dot D,prod_ite_mem,univ_inter,full]

theorem register_mass (S : Finset V) (x : V → Bool) :
    dot (register p ρ S x) (register p ρ S x) = 1 := by
  rw [register_dot D,full_refl]

theorem event_mass (y : V → Bool) (j i : V) :
    dot (event p ρ y j i) (event p ρ y j i) = ρ * p j i := by
  have h := dot_mul (Real.sqrt ρ) (Real.sqrt ρ) (rowProbe p y j i) (rowProbe p y j i)
  rw [Real.mul_self_sqrt D.pos.le,row_probe_mass D] at h
  simpa only [dot,Fintype.sum_sum_type,event,zero_mul,sum_const_zero,zero_add] using h

theorem event_dot (x y : V → Bool) {j i : V} (ha : j ∈ A) (hj : y j = true)
    (hi : y i = true) :
    dot (coord p ρ A x j) (event p ρ y j i) =
      if x i = true then ρ * p j i * branch p x y j else 0 := by
  have h := dot_mul (Real.sqrt ρ) (Real.sqrt ρ) (rowState p univ x j) (rowProbe p y j i)
  rw [Real.mul_self_sqrt D.pos.le,row_probe D x y j hi] at h
  unfold dot at h
  cases hx : x j <;>
    simp [dot,Fintype.sum_sum_type,event,coord,ha,state,hx,hj,h,branch]
  split <;> ring

theorem detected_dot (x y : V → Bool) {j i : V} (ha : j ∈ A) (hj : y j = true)
    (hi : y i = true) :
    dot (register p ρ A x) (detected p ρ A y j i) =
      (if x i = true then ρ * p j i * branch p x y j else 0) *
        full p ρ (A \ {j}) x y := by
  rw [register,detected,tensor_dot,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) _,
    ite_eq_left rfl,event_dot D x y ha hj hi]
  congr 1
  rw [full,← prod_ite_mem_eq (s := A \ {j})]
  rw [← prod_ite_mem_eq (s := univ \ {j})]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = j
  · subst k; simp
  · simp [hk,coord_dot D]

theorem detected_mass (y : V → Bool) (j i : V) :
    dot (detected p ρ A y j i) (detected p ρ A y j i) = ρ * p j i := by
  rw [detected,tensor_dot,prod_eq_single j]
  · simp [event_mass D]
  · intro k _ hk
    simp [hk,coord_dot D,agree_refl]
  · simp

theorem detected_cross (y : V → Bool) {j k i : V} (hj : j ∈ A) (hk : k ∈ A)
    (hj' : y j = true) (hk' : y k = true) (hi : y i = true) (hne : j ≠ k) :
    dot (detected p ρ A y j i) (detected p ρ A y k i) = (ρ * p j i) * (ρ * p k i) := by
  have dj : dot (event p ρ y j i) (coord p ρ A y j) = ρ * p j i := by
    rw [show dot (event p ρ y j i) (coord p ρ A y j) = dot (coord p ρ A y j) (event p ρ y j i)
      by simp only [dot,mul_comm],event_dot D y y hj hj' hi]
    simp [hi,branch,rowMask_refl]
  have dk : dot (coord p ρ A y k) (event p ρ y k i) = ρ * p k i := by
    rw [event_dot D y y hk hk' hi]
    simp [hi,branch,rowMask_refl]
  rw [detected,detected,tensor_dot,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) _,
    ite_eq_left rfl,ite_eq_right hne,dj,prod_eq_single k]
  · simp [hne.symm,dk]
  · intro b hb hb'
    have hb'' : b ≠ j := fun h => (mem_sdiff.mp hb).2 (by simp [h])
    simp [hb'',hb',coord_dot D,agree_refl]
  · simp [hne.symm]

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
