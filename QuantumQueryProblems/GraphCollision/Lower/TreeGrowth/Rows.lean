import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Sampling

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Local probabilities in a random regular branching design

The random seed of a row has one independent component per level and one
for the terminal labels. Interchanging the order of the terminal slots
and the points gives independent trials for the agreement of any two rows.
-/

open Finset Real
open scoped BigOperators
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type}

abbrev Picks (X : Fin k → Type) (z : ℕ) := ∀ i, Fin z → X i
abbrev Row (X : Fin k → Type) (Y : Type) (z d : ℕ) := Picks X z × (Fin d → Y)
abbrev Columns (X : Fin k → Type) (Y : Type) (z d : ℕ) :=
  Tree.Path (fun i => Fin z × X i) × (Fin d × Y)

def design (f : A → Row X Y z d) : Tree.Design A (fun i => Fin z × X i) (Fin d × Y) :=
  ⟨fun i a => slots ((f a).1 i), fun a => slots (f a).2⟩

theorem regular (f : A → Row X Y z d) : (design f).Regular z d :=
  ⟨fun _ _ => by simp [design], fun _ => by simp [design]⟩

def matchRow (y : Columns X Y z d) (w : Row X Y z d) : Prop :=
  (∀ i, y.1 i ∈ slots (w.1 i)) ∧ y.2 ∈ slots w.2

variable [∀ i, Fintype (X i)] [Fintype Y] [∀ i, Nonempty (X i)] [Nonempty Y]

def density (X : Fin k → Type) (Y : Type) [∀ i, Fintype (X i)] [Fintype Y] :=
  (∏ i, (1 : ℝ) / Fintype.card (X i)) * (1 / Fintype.card Y)

theorem avg_match (y : Columns X Y z d) :
    (𝔼 w, bit (matchRow y w)) = density X Y := by
  simp only [matchRow,bit_and,bit_forall]
  rw [avg_pair (fun f : Picks X z => ∏ i, bit (y.1 i ∈ slots (f i)))
    (fun f : Fin d → Y => bit (y.2 ∈ slots f)),
    avg_prod (Z := fun i => Fin z → X i) (fun i f => bit (y.1 i ∈ slots f))]
  simp only [slots_prob,density]

theorem avg_sibling (y : Columns X Y z d) (i : Fin k)
    (g : Fin z × X i) (h : g ≠ y.1 i) :
    (𝔼 w, bit (matchRow y w ∧ g ∈ slots (w.1 i))) ≤
      density X Y * (1 / Fintype.card (X i)) := by
  let f (j : Fin k) (t : Fin z → X j) := bit (y.1 j ∈ slots t)
  let l (t : Fin d → Y) := bit (y.2 ∈ slots t)
  let u (t : Fin z → X i) := bit (g ∈ slots t)
  have hh : (𝔼 w, bit (matchRow y w ∧ g ∈ slots (w.1 i))) =
      (𝔼 w : Picks X z, (∏ j, f j (w j)) * u (w i)) * (𝔼 w, l w) := by
    rw [← avg_pair (fun w : Picks X z => (∏ j, f j (w j)) * u (w i)) l]
    apply expect_congr rfl
    intro w _
    simp only [bit_and,matchRow,bit_forall,f,l,u]
    ring
  rw [hh]
  have hi := avg_extra_le (Z := fun j => Fin z → X j) f i u
    (fun _ _ => bit_nonneg _) (slots_joint (y.1 i) g h.symm)
  refine (mul_le_mul_of_nonneg_right hi (expect_nonneg (fun _ _ => bit_nonneg _))).trans ?_
  simp only [f,slots_prob,density]
  exact le_of_eq (by ring)

theorem avg_other (y : Columns X Y z d) (g : Fin d × Y) (h : g ≠ y.2) :
    (𝔼 w, bit (matchRow y w ∧ g ∈ slots w.2)) ≤ density X Y * (1 / Fintype.card Y) := by
  simp only [matchRow,bit_and,bit_forall,mul_assoc]
  rw [avg_pair (fun f : Picks X z => ∏ i, bit (y.1 i ∈ slots (f i)))
      (fun f : Fin d → Y => bit (y.2 ∈ slots f) * bit (g ∈ slots f)),
    avg_prod (Z := fun i => Fin z → X i) (fun i f => bit (y.1 i ∈ slots f))]
  simp_rw [slots_prob]
  unfold density
  rw [mul_assoc]
  have hi := slots_joint y.2 g h.symm
  rw [slots_prob] at hi
  exact mul_le_mul_of_nonneg_left hi (prod_nonneg fun _ _ => by positivity)

variable [Fintype A] [DecidableEq A] [DecidableEq Y]

/-- Write all the final-label samples in slot-major order. -/
def rearrange (A : Type) (X : Fin k → Type) (Y : Type) (z d : ℕ) :
    (A → Row X Y z d) ≃ ((A → Picks X z) × (Fin d → A → Y)) where
  toFun f := (fun a => (f a).1, fun i a => (f a).2 i)
  invFun g a := (g.1 a, fun i => g.2 i a)
  left_inv _ := rfl
  right_inv _ := rfl

theorem risk_overlap (a u : A) (hne : a ≠ u) {μ : ℝ}
    (hμ : (d : ℝ) / Fintype.card Y ≤ μ) :
    Risk (fun f : A → Row X Y z d =>
      (((design f).last a ∩ (design f).last u).card : ℝ) ≤ 2 * μ) (exp (-μ/6)) := by
  let P (_ : Fin d) (w : A → Y) := w a = w u
  let H (g : Fin d → A → Y) := bit (2 * μ < ∑ i, bit (P i (g i)))
  have hh := count_tail P (fun _ => (avg_equal (G := Y) a u hne).le)
    (μ := μ) (by simpa [div_eq_mul_inv] using hμ)
  unfold Risk
  rw [Fintype.expect_equiv (rearrange A X Y z d) _ (fun g => 1 * H g.2) (by
    intro f
    simp [design,slots_overlap,H,P,rearrange])]
  rw [avg_pair (fun _ : A → Picks X z => 1) H, Fintype.expect_const,one_mul]
  exact hh

omit [DecidableEq Y] in
theorem risk_at {p μ r : ℝ} (P : Row X Y z d → Prop)
    (hp : (𝔼 w, bit (P w)) ≤ p) (hμ : (Fintype.card A : ℝ) * p ≤ μ) (hr : r ≤ μ) :
    Risk (fun f : A → Row X Y z d => (∑ a, bit (P (f a))) ≤ 2 * μ) (exp (-r/6)) := by
  simp only [Risk,not_le]
  exact (count_tail (fun _ : A => P) (fun _ => hp) hμ).trans
    (exp_le_exp.mpr (by linarith))

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
