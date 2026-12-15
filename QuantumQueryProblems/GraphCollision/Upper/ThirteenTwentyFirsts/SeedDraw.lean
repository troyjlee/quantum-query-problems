import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedFactor

set_option linter.style.header false

/-!
# Public sampling for the row predicate

At each label a single batch reads independent draws from the normalized
secondary weights with one dummy label. The readout is one exactly when
all the draws miss the marked set.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

open Variance

def draw (A : Finset V) (p : V → V → ℝ) (L : ℝ) (i : V) : Option V → ℝ
  | none => 1 - ∑ j ∈ A, p j i / L
  | some j => if j ∈ A then p j i / L else 0

def missed (x : V → Bool) : Option V → ℝ
  | none => 1
  | some j => if x j then 0 else 1

abbrev Batch (V : Type) (n : ℕ) := Fin n → V → Option V

def law (A : Finset V) (p : V → V → ℝ) (L : ℝ) {n : ℕ} (w : Batch V n) :=
  ∏ k, ∏ i, draw A p L i (w k i)

def read {n : ℕ} (x : V → Bool) (i : V) (w : Batch V n) := ∏ k, missed x (w k i)

variable {n : ℕ} {x : V → Bool} {i : V}

omit [Fintype V] [DecidableEq V] in
theorem read_bit (x : V → Bool) (i : V) (w : Batch V n) :
    read x i w = 0 ∨ read x i w = 1 := by
  by_cases h : ∃ k, missed x (w k i) = 0
  · obtain ⟨k,hk⟩ := h
    exact .inl (prod_eq_zero (mem_univ k) hk)
  right
  refine prod_eq_one fun k _ => ?_
  have hn : missed x (w k i) ≠ 0 := fun h' => h ⟨k,h'⟩
  cases he : w k i with
  | none => rfl
  | some j =>
    rw [he,missed] at hn
    rw [missed]
    split
    next hj => exact (hn (ite_eq_left hj)).elim
    · rfl

theorem draw_mass (A : Finset V) (p : V → V → ℝ) (L : ℝ) (i : V) :
    ∑ b, draw A p L i b = 1 := by
  rw [Fintype.sum_option]
  simp only [draw,sum_ite_mem,univ_inter]
  ring

theorem draw_nonneg (d : Rates A p ρ L) (hL : 0 < L)
    (h : ∀ i, ∑ j ∈ A, p j i ≤ L) (i : V) (b : Option V) :
    0 ≤ draw A p L i b := by
  cases b with
  | none => rw [draw,← sum_div]; exact sub_nonneg.mpr ((div_le_one hL).mpr (h i))
  | some j =>
    rw [draw]
    split
    · exact div_nonneg (d.rate j i) hL.le
    · exact le_rfl

theorem law_nonneg (d : Rates A p ρ L) (hL : 0 < L)
    (h : ∀ i, ∑ j ∈ A, p j i ≤ L) (w : Batch V n) : 0 ≤ law A p L w :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => draw_nonneg d hL h _ _

theorem law_mass (A : Finset V) (p : V → V → ℝ) (L : ℝ) (n : ℕ) :
    ∑ w : Batch V n, law A p L w = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : Fin n) (w : V → Option V) => ∏ i, draw A p L i (w i))]
  simp only [← Fintype.prod_sum (draw A p L),draw_mass,prod_const_one]

theorem missed_mean (A : Finset V) (p : V → V → ℝ) (L : ℝ) (i : V) (x : V → Bool) :
    ∑ b, draw A p L i b * missed x b = 1 - mass A p x i / L := by
  rw [Fintype.sum_option,draw,missed,mul_one,mass,markedIn,sum_filter,sum_div]
  have h : (∑ j, draw A p L i (some j) * missed x (some j)) +
      (∑ j ∈ A, (if x j then p j i else 0) / L) = ∑ j ∈ A, p j i / L := by
    rw [← sum_ite_mem_eq A,← sum_ite_mem_eq A,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A <;> cases hx : x j <;> simp [draw,missed,hj,hx]
  linarith only [h]

theorem missed_batch (A : Finset V) (p : V → V → ℝ) (L : ℝ) (i : V) (x : V → Bool) :
    ∑ w : V → Option V, (∏ j, draw A p L j (w j)) * missed x (w i) =
      1 - mass A p x i / L := by
  let f := fun (j : V) (b : Option V) => draw A p L j b *
    (if j = i then missed x b else 1)
  have h := Fintype.prod_sum f
  simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at h
  rw [← h,Fintype.prod_eq_single i (fun j hj => by simp only [ite_eq_right hj,mul_one,draw_mass])]
  simp only [ite_true,missed_mean]

theorem read_mean (A : Finset V) (p : V → V → ℝ) (L : ℝ) (i : V) (x : V → Bool) (n : ℕ) :
    ∑ w : Batch V n, law A p L w * read x i w = (1 - mass A p x i / L) ^ n := by
  unfold law read
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (w : V → Option V) =>
    (∏ j, draw A p L j (w j)) * missed x (w i))]
  simp only [missed_batch,prod_const,card_univ,Fintype.card_fin]

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
