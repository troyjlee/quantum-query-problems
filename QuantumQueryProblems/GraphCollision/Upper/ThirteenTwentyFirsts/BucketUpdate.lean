import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BucketSchedule
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Split

set_option linter.style.header false

/-!
# The cumulative active predicate

A new predicate only tests the original mark bits at publicly drawn
positions. Its support therefore adds to the previous support at one
row. Inactive rows stay inactive, and all columns stay unchanged.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset

namespace Bucket

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
variable {A B X Y : Finset V} {F F' : Filter V}
variable {P m s t g v U ε η θ a b Z : ℝ} {k L l : ℕ}

open Variance

variable {n j : ℕ}

def labels (w : Seed.Draws V n j) (i : V) : Finset V :=
  eraseNone (univ.image (fun t : Fin (2 * j + 1) × Fin n => w t.1 t.2 i))

omit [Fintype V] in
theorem labels_card (w : Seed.Draws V n j) (i : V) :
    (labels w i).card ≤ (2 * j + 1) * n := by
  unfold labels
  exact card_eraseNone_le _ |>.trans (card_image_le.trans (by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]))

omit [Fintype V] in
theorem same_labels (w : Seed.Draws V n j) (i : V) (x y : V → Bool)
    (h : ∀ k ∈ labels w i, x k = y k) : Seed.keep w x i = Seed.keep w y i := by
  have eq : ∀ l, Seed.read x i (w l) = Seed.read y i (w l) := by
    intro l
    refine prod_congr rfl fun k _ => ?_
    cases he : w l k i with
    | none => rfl
    | some v =>
      have hv : v ∈ labels w i := mem_eraseNone.mpr
        (mem_image.mpr ⟨(l,k),mem_univ _,he⟩)
      rw [Seed.missed,Seed.missed,h v hv]
  simp only [Seed.keep,eq]

def update (F : Filter V) (A : Finset V) (w : Seed.Draws V n j) : Filter V :=
  fun x i => if i ∈ A then F x i && Seed.keep w x i else F x i

omit [Fintype V] in
theorem update_subset (w : Seed.Draws V n j) (x : V → Bool) (i : V) :
    update F A w x i = true → F x i = true := by
  unfold update
  split
  · exact fun h => (Bool.and_eq_true _ _ |>.mp h).1
  · exact id

theorem draws_bound (hp : 1 ≤ P) (hZ : 1 ≤ Z) :
    P ^ 100 * Z ≤ draws P Z ∧ (draws P Z : ℝ) ≤ 2 * P ^ 100 * Z := by
  have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := 100)) hZ
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

theorem labels_bound {N : ℕ} (o : Overhead N P ε 400 L l) (hZ : 1 ≤ Z) :
    (((2 * repeats L l + 1) * draws P Z : ℕ) : ℝ) ≤ P ^ 500 * Z := by
  have hp := o.pos
  have hp1 := o.one
  have hj : ((2 * repeats L l + 1 : ℕ) : ℝ) ≤ 10 * P := by
    unfold repeats
    push_cast
    linarith [o.levels,o.amp_le]
  rw [Nat.cast_mul]
  have hd := (draws_bound hp1 hZ).2
  calc
    _ ≤ 10 * P * (2 * P ^ 100 * Z) := by gcongr
    _ = 20 * P ^ 101 * Z := by ring
    _ ≤ P * P ^ 101 * Z := by gcongr; linarith [o.large]
    _ = P ^ 102 * Z := by ring
    _ ≤ _ := by gcongr; norm_num

omit [Fintype V] in
theorem valid_update (hf : Valid F B U) (hab : Disjoint A B)
    (w : Seed.Draws V n j)
    (hn : (((2 * j + 1) * n : ℕ) : ℝ) ≤ P ^ 500 * Z) :
    Valid (update F A w) B (carried U P Z) := by
  obtain ⟨⟨d⟩,hF,hB⟩ := hf
  refine ⟨⟨⟨fun i => d.support i ∪ labels w i,?_,?_⟩⟩,
    fun x i h => hF x i (update_subset w x i h),?_⟩
  · intro i
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (d.support i) (labels w i))
    rw [Nat.cast_add] at h
    exact h.trans (add_le_add (d.small i)
      ((Nat.cast_le.mpr (labels_card w i)).trans hn))
  · intro i x y h
    have h₁ := d.apply_eq i x y (fun k hk => h k (mem_union_left _ hk))
    have h₂ := same_labels w i x y (fun k hk => h k (mem_union_right _ hk))
    rw [update,update,h₁,h₂]
  · intro x i hi
    rw [update,ite_eq_right (show i ∉ A from fun h => disjoint_left.mp hab h hi)]
    exact hB x i hi

omit [DecidableEq V] in
theorem subset_marks (h : ∀ x i, F' x i = true → F x i = true)
    (x : V → Bool) : marked (F' x) ⊆ marked (F x) := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,h x i (mem_filter.mp hi).2⟩

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
