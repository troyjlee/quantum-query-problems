import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Concentration
import QuantumQueryProblems.GraphCollision.Lower.Tree.Design

set_option linter.style.header false

/-!
# Sampling a fixed number of children

Divide each alphabet into slots of equal size and sample one member per
slot. A specified child in a different slot retains its full probability
after conditioning on a hit. A second child in the same slot is excluded.
-/

open Finset Real
open scoped BigOperators
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Z : ι → Type} [∀ i, Fintype (Z i)]

theorem avg_extra (f : ∀ i, Z i → ℝ) (i : ι) (g : Z i → ℝ) :
    (𝔼 w : (∀ j, Z j), (∏ j, f j (w j)) * g (w i)) =
      (∏ j ∈ univ.erase i, 𝔼 x, f j x) * (𝔼 x, f i x * g x) := by
  let F := Function.update f i (fun x => f i x * g x)
  have hF (w : ∀ j, Z j) : (∏ j, f j (w j)) * g (w i) = ∏ j, F j (w j) := by
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => F j (w j)) (mem_univ i),
      mul_assoc]
    congr 1
    · exact prod_congr rfl fun j hj => by
        simp [F,Function.update_of_ne (mem_erase.mp hj).1]
    · simp [F]
  simp_rw [hF]
  rw [avg_prod, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [F,Function.update_of_ne (mem_erase.mp hj).1]
  · simp [F]

theorem avg_extra_le (f : ∀ i, Z i → ℝ) (i : ι) (g : Z i → ℝ) {p : ℝ}
    (hf : ∀ j x, 0 ≤ f j x) (hg : (𝔼 x, f i x * g x) ≤ (𝔼 x, f i x) * p) :
    (𝔼 w : (∀ j, Z j), (∏ j, f j (w j)) * g (w i)) ≤
      (∏ j, 𝔼 x, f j x) * p := by
  rw [avg_extra, ← prod_erase_mul univ (fun j => 𝔼 x, f j x) (mem_univ i),mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (prod_nonneg fun j _ => expect_nonneg fun x _ => hf j x)

variable {G : Type} [Fintype G] [Nonempty G]

theorem avg_single (i : ι) (f : G → ℝ) :
    (𝔼 w : ι → G, f (w i)) = (𝔼 x, f x) := by
  simpa [Fintype.expect_const] using
    (avg_extra (Z := fun _ : ι => G) (fun _ _ => 1) i f)

theorem avg_two (i j : ι) (hne : i ≠ j) (f g : G → ℝ) :
    (𝔼 w : ι → G, f (w i) * g (w j)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  let F (t : ι) (x : G) := if i = t then f x else 1
  have hF (w : ι → G) : (∏ t, F t (w t)) = f (w i) := by
    simp [F]
  have hprod : (∏ t ∈ univ.erase j, 𝔼 x, F t x) = (𝔼 x, f x) := by
    rw [prod_eq_single_of_mem i (mem_erase.mpr ⟨hne,mem_univ _⟩)]
    · simp [F]
    · intro t _ h
      simp [F,Ne.symm h]
  simpa only [hF,hprod,show F j = (fun _ => 1) from by funext x; simp [F,hne],one_mul]
    using avg_extra (Z := fun _ : ι => G) F j g

omit [Nonempty G] in
theorem avg_is (x : G) : (𝔼 y : G, bit (y = x)) = 1 / Fintype.card G := by
  classical
  simp [bit]

theorem avg_equal (i j : ι) (hne : i ≠ j) :
    (𝔼 w : ι → G, bit (w i = w j)) = 1 / Fintype.card G := by
  classical
  have hpair (x y : G) : bit (x = y) = ∑ a : G, bit (x = a) * bit (y = a) := by
    simp [bit]
  have hd : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have htwo (a : G) : (𝔼 w : ι → G, bit (w i = a) * bit (w j = a)) =
      (1 / Fintype.card G : ℝ) * (1 / Fintype.card G) := by
    rw [avg_two i j hne (fun x => bit (x = a)) (fun y => bit (y = a)), avg_is]
  conv_lhs => arg 2; ext w; rw [hpair]
  rw [expect_sum_comm]
  simp_rw [htwo]
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

/-- A slot and the group element selected in that slot. -/
def slots (f : ι → G) : Finset (ι × G) :=
  univ.map ⟨fun i => (i,f i),fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq ι] [Fintype G] [Nonempty G] in
@[simp] theorem mem_slots (f : ι → G) (x : ι × G) : x ∈ slots f ↔ f x.1 = x.2 := by
  rcases x with ⟨i,x⟩
  rw [slots,mem_map]
  change (∃ a ∈ (univ : Finset ι), (a,f a) = (i,x)) ↔ f i = x
  simp

omit [DecidableEq ι] [Fintype G] [Nonempty G] in
@[simp] theorem card_slots (f : ι → G) : (slots f).card = Fintype.card ι := by
  simp [slots]

omit [Nonempty G] [Fintype G] in
theorem slots_overlap [DecidableEq G] (f g : ι → G) :
    ((slots f ∩ slots g).card : ℝ) = ∑ i, bit (f i = g i) := by
  have h : slots f ∩ slots g =
      (univ.filter fun i => f i = g i).map
        (⟨fun i => (i,f i),fun _ _ h => congrArg Prod.fst h⟩ : ι ↪ ι × G) := by
    ext ⟨i,x⟩
    rw [mem_inter,mem_slots,mem_slots,mem_map]
    change f i = x ∧ g i = x ↔ ∃ a ∈ (univ.filter fun a => f a = g a), (a,f a) = (i,x)
    simp
    aesop
  rw [h,card_map,bit_sum]

theorem slots_prob (x : ι × G) :
    (𝔼 f : ι → G, bit (x ∈ slots f)) = 1 / Fintype.card G := by
  simp_rw [mem_slots]
  exact (avg_single x.1 (fun t => bit (t = x.2))).trans (avg_is _)

theorem slots_joint (x y : ι × G) (h : x ≠ y) :
    (𝔼 f : ι → G, bit (x ∈ slots f) * bit (y ∈ slots f)) ≤
      (𝔼 f : ι → G, bit (x ∈ slots f)) * (1 / Fintype.card G) := by
  rw [slots_prob]
  simp_rw [mem_slots]
  by_cases hij : x.1 = y.1
  · have hne : x.2 ≠ y.2 := fun e => h (Prod.ext hij e)
    have hz (f : ι → G) : bit (f x.1 = x.2) * bit (f y.1 = y.2) = 0 := by
      rw [hij, ← bit_and]
      exact bit_of_false fun k => hne (k.1.symm.trans k.2)
    simp_rw [hz]
    simp only [expect_const_zero]
    positivity
  · exact le_of_eq ((avg_two x.1 y.1 hij (fun t => bit (t = x.2))
      (fun t => bit (t = y.2))).trans (by rw [avg_is,avg_is]))

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
