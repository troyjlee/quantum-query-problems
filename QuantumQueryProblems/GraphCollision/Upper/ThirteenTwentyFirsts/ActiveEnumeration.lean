import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedFilter
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Bucket

set_option linter.style.header false

/-!
# Reading active labels from a sample

The agreement complement at full sampling rate gives a dual for the
entire transcript at the sampled marked rows. Thus the support size U
is charged per sampled mark, independently of the search cost.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset ActiveVolume

namespace Active

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : (V → Bool) → V → Bool} {a r ρ U : ℝ}

def supports (S : V → Finset V) (j i : V) : ℝ := if i ∈ S j then 1 else 0

theorem rates (A : Finset V) (d : Local F U) : Seed.Rates A (supports d.support) 1 U := by
  refine ⟨zero_lt_one,le_rfl,?_,?_,?_⟩
  · intro j i; unfold supports; split <;> norm_num
  · intro j i; unfold supports; split <;> norm_num
  · intro j _
    simpa only [supports,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] using d.small j

abbrev View (V : Type) := V → Option (Finset V)

def view (S : V → Finset V) (A : Finset V) (x : V → Bool) (j : V) :=
  if j ∈ A ∧ x j = true then some (S j ∩ marked x) else none

theorem full_eq (S : V → Finset V) (A : Finset V) (x y : V → Bool) :
    1 - Seed.full (supports S) 1 A x y =
      if view S A x = view S A y then (0 : ℝ) else 1 := by
  have hr (j : V) : Seed.rowMask (supports S) univ x y j = Signed.mask 1 (S j) x y := by
    unfold Seed.rowMask Signed.mask
    conv_rhs => rw [← prod_ite_mem_eq]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ S j <;> simp [supports,h]
  have h (j : V) (hj : j ∈ A) : Seed.agree (supports S) 1 x y j =
      if view S A x j = view S A y j then 1 else 0 := by
    have hmask : Signed.mask 1 (S j) x y =
        if (S j ∩ marked x) = (S j ∩ marked y) then 1 else 0 := by
      have he := Variance.mask_ineq (S j) x y
      split <;> split at he <;> first | contradiction | linarith
    cases hx : x j <;> cases hy : y j <;>
      simp [view,hj,hx,hy,Seed.agree,Seed.branch,hr,hmask]
  rw [Seed.full,prod_congr rfl h]
  split
  next he => simp [he]
  next he =>
    have hn : ∃ j ∈ A, view S A x j ≠ view S A y j := by
      by_contra! same
      apply he
      funext j
      by_cases hj : j ∈ A
      · exact same j hj
      · simp [view,hj]
    obtain ⟨j,hj,hne⟩ := hn
    rw [prod_eq_zero hj (ite_eq_right hne),sub_zero]

def decode (F : (V → Bool) → V → Bool) (w : View V) :=
  univ.filter fun i => (w i).elim false (fun T => F (fun j => decide (j ∈ T)) i) = true

theorem decode_view (d : Local F U) (hF : ∀ x i, F x i = true → x i = true)
    (A : Finset V) (x : V → Bool) :
    decode F (view d.support A x) = A ∩ marked (F x) := by
  ext j
  rw [decode,mem_filter,and_iff_right (mem_univ j),mem_inter,marked,mem_filter,
    and_iff_right (mem_univ j),view]
  by_cases h : j ∈ A ∧ x j = true
  · have he : F (fun i => decide (i ∈ d.support j ∩ marked x)) j = F x j :=
      d.apply_eq j _ _ (fun i hi => by simp [hi,marked])
    rw [ite_eq_left h,Option.elim,he,and_iff_right h.1]
  · have he : ¬(j ∈ A ∧ F x j = true) := fun h' => h ⟨h'.1,hF x j h'.2⟩
    simp only [ite_eq_right h,Option.elim,Bool.false_eq_true,he]

def charge (a r U : ℝ) := 2 * Real.sqrt (a * r) + r * U

theorem dual (d : Local F U) (hU : 0 ≤ U) (A : Finset V) (ha : (A.card : ℝ) ≤ a)
    (hr : 0 ≤ r) :
    HasDualOn (fun x : {x : V → Bool // ((A ∩ marked x).card : ℝ) ≤ r} => x.1)
      (fun x => view d.support A x.1) (charge a r U) := by
  let X := {x : V → Bool // ((A ∩ marked x).card : ℝ) ≤ r}
  have h (x : X) : ((markedIn A x.val).card : ℝ) ≤ r := by rw [markedIn_eq]; exact x.2
  obtain ⟨K,_,u,v,h₁,h₂,h₃⟩ := Seed.complement (rates A d) hr hU h h
  refine HasDualOn.mono (c := Seed.complementCost A.card r 1 U)
    ⟨K,inferInstance,⟨u,v,fun x y => ?_⟩,h₂,h₃⟩ ?_
  · exact (h₁ x y).trans (full_eq _ _ _ _)
  · unfold Seed.complementCost charge
    simp only [one_pow,one_mul,Real.sqrt_mul_self (show 0 ≤ r * U by positivity)]
    rw [← two_mul]
    gcongr

def enumerationBudget (a r U : ℝ) := ⌊8192 * (1 + charge a r U)⌋₊

theorem enumerate (d : Local F U) (hU : 0 ≤ U) (hF : ∀ x i, F x i = true → x i = true)
    (S : Finset V) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ∃ P : (V → Bool) → Finset V → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (enumerationBudget a r U) P ∧
      ∀ x, (S.card : ℝ) ≤ a → ((S ∩ marked x).card : ℝ) ≤ r →
        1 - 1 / 16 ≤ P x (S ∩ marked (F x)) := by
  classical
  let T := if (S.card : ℝ) ≤ a then S else ∅
  have ht : (T.card : ℝ) ≤ a := by unfold T; split <;> simp_all
  obtain ⟨W,_,_,alg,h⟩ := exists_alg_of_hasDualOn (dual d hU T ht hr)
    (by unfold charge; positivity)
  have hP : Realizes (id : (V → Bool) → V → Bool) (enumerationBudget a r U)
      (fun x o => alg.prob x _ o) := ⟨W,inferInstance,inferInstance,alg,fun _ _ => rfl⟩
  refine ⟨_,hP.map (decode F),?_⟩
  intro x hx hs
  have he : T = S := ite_eq_left hx
  have h' := h ⟨x,by simpa [he] using hs⟩
  exact h'.trans (single_le_sum (fun i _ => hP.nonneg x i) (mem_filter.mpr
    ⟨mem_univ _,(decode_view d hF T x).trans (by rw [he])⟩))

end Active

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
