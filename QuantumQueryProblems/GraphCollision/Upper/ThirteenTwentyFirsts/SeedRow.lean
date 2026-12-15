import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BernoulliMedian
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Reduction

set_option linter.style.header false

/-!
# A weighted agreement mask for a single seed

Each seed has its own list of sampling probabilities. Probes are
unnormalized projections to the outcome at one designated label. This
keeps all formulas valid when a sampling probability vanishes.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

/-- The expected number of secondary labels per selected marked seed is at most L. -/
structure Rates (A : Finset V) (p : V → V → ℝ) (ρ L : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  rate : ∀ j i, 0 ≤ p j i
  cap : ∀ j i, p j i ≤ 1
  length : ∀ j ∈ A, ∑ i, p j i ≤ L

variable {K : Type} [Fintype K]

def tensor (f : V → K → ℝ) (v : V → K) := ∏ i, f i (v i)

theorem tensor_dot (f g : V → K → ℝ) :
    dot (tensor f) (tensor g) = ∏ i, dot (f i) (g i) := by
  simp only [dot,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => f i k * g i k)).symm

def bit (q : ℝ) (x : Bool) : Option Bool → ℝ
  | none => Real.sqrt (1 - q)
  | some b => if x = b then Real.sqrt q else 0

def probe (q : ℝ) : Option Bool → ℝ
  | some true => Real.sqrt q
  | _ => 0

theorem bit_dot {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) (x y : Bool) :
    dot (bit q x) (bit q y) = if x = y then 1 else 1 - q := by
  cases x <;> cases y <;>
    simp [dot,Fintype.sum_option,bit,Real.mul_self_sqrt hq,
      Real.mul_self_sqrt (sub_nonneg.mpr h1)]

theorem bit_probe {q : ℝ} (hq : 0 ≤ q) (x : Bool) :
    dot (bit q x) (probe q) = if x = true then q else 0 := by
  cases x <;> simp [dot,Fintype.sum_option,bit,probe,Real.mul_self_sqrt hq]

theorem probe_mass {q : ℝ} (hq : 0 ≤ q) : dot (probe q) (probe q) = q := by
  simp [dot,Fintype.sum_option,probe,Real.mul_self_sqrt hq]

def rowMask (p : V → V → ℝ) (S : Finset V) (x y : V → Bool) (j : V) :=
  ∏ i ∈ S, if x i = y i then 1 else 1 - p j i

abbrev RowIndex (V : Type) := V → Option Bool

def rowState (p : V → V → ℝ) (S : Finset V) (x : V → Bool) (j : V) : RowIndex V → ℝ :=
  tensor fun i => bit (if i ∈ S then p j i else 0) (x i)

def rowProbe (p : V → V → ℝ) (x : V → Bool) (j i : V) : RowIndex V → ℝ :=
  tensor fun k => if k = i then probe (p j k) else bit (p j k) (x k)

omit [Fintype V] [DecidableEq V] in
theorem rowMask_comm (p : V → V → ℝ) (S : Finset V) (x y : V → Bool) (j : V) :
    rowMask p S x y j = rowMask p S y x j := by simp only [rowMask,eq_comm]

omit [Fintype V] [DecidableEq V] in
theorem rowMask_refl (p : V → V → ℝ) (S : Finset V) (x : V → Bool) (j : V) :
    rowMask p S x x j = 1 := by simp [rowMask]

variable (D : Rates A p ρ L)
include D

theorem row_dot (S : Finset V) (x y : V → Bool) (j : V) :
    dot (rowState p S x j) (rowState p S y j) = rowMask p S x y j := by
  rw [rowState,rowState,tensor_dot,rowMask]
  conv_rhs => rw [← prod_ite_mem_eq]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi,bit_dot (D.rate j i) (D.cap j i)]
  · simp [hi,bit_dot (q := 0) (by norm_num) (by norm_num)]

theorem row_mass (S : Finset V) (x : V → Bool) (j : V) :
    dot (rowState p S x j) (rowState p S x j) = 1 := by
  rw [row_dot D,rowMask_refl]

theorem row_probe (x y : V → Bool) (j : V) {i : V} (hi : y i = true) :
    dot (rowState p univ x j) (rowProbe p y j i) =
      if x i = true then p j i * rowMask p univ x y j else 0 := by
  simp only [rowState,rowProbe,tensor_dot,mem_univ,ite_true]
  by_cases hx : x i = true
  · rw [ite_eq_left hx,rowMask,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) _,
      prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) ( fun k =>
        if x k = y k then (1 : ℝ) else 1 - p j k)]
    simp only [ite_true,bit_probe (D.rate j i),hx,hi,one_mul]
    refine congrArg (p j i * ·) (prod_congr rfl fun k hk => ?_)
    rw [ite_eq_right (show k ≠ i from fun he => (mem_sdiff.mp hk).2 (by simp [he])),
      bit_dot (D.rate j k) (D.cap j k)]
  · rw [ite_eq_right hx]
    exact prod_eq_zero (mem_univ i) (by simp [bit_probe (D.rate j i),hx])

theorem row_probe_mass (x : V → Bool) (j i : V) :
    dot (rowProbe p x j i) (rowProbe p x j i) = p j i := by
  rw [rowProbe,tensor_dot,prod_eq_single i]
  · simp [probe_mass (D.rate j i)]
  · intro k _ h
    simp [h,bit_dot (D.rate j k) (D.cap j k)]
  · simp

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
