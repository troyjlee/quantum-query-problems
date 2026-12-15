import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Children
import QuantumQueryProblems.GraphCollision.Upper.CoverTest
import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Terminal tests for the two-volume recurrence

The cover algorithm handles a side of small marked volume. The bipartite
algorithm with the sides reversed handles a bound on the number of marked
rows. Taking that bound to be the row count also solves every graph with
at most `t` rows. Vertices outside the two sides affect only the logarithm.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {P t ε R : ℝ} {a b n : ℕ}

noncomputable def elementaryBudget (P t : ℝ) : ℕ := ⌈10 ^ 30 * P ^ 10 * t⌉₊

theorem Sides.flip (s : Sides G A B) : Sides G B A :=
  ⟨s.disj.symm, fun u v e => (s.bip u v e).symm⟩

private theorem elementary_law {q q' : ℕ} {pre neg : (V → Bool) → Prop}
    (law : ∃ Q, Realizes (id : (V → Bool) → V → Bool) q Q ∧
      IsPromiseLaw Q (HasCollision G) neg ε) (budget : q ≤ q')
    (sound : ∀ x, pre x → ¬ HasCollision G x → neg x) :
    Procedure q' ε pre (fun x out => out = true ↔ HasCollision G x) := by
  obtain ⟨Q,hQ,hyes,hno⟩ := law
  have test : Procedure q ε pre (fun x out => out = true ↔ HasCollision G x) := by
    refine Procedure.of_bit hQ id ?_
    intro x hx
    by_cases h : HasCollision G x
    · exact ⟨true, by simp [h], hyes x h⟩
    · exact ⟨false, by simp [h], hno x (sound x hx h)⟩
  exact test.weaken (fun _ => id) (fun _ _ _ => id) budget le_rfl

private theorem elementary_allowance (hp : 128 ≤ P) (ht : 1 ≤ t) :
    10 ^ 13 * P ^ 3 * t ≤ 10 ^ 30 * P ^ 10 * t := by
  have h1 : 1 ≤ P := by linarith
  gcongr <;> norm_num

theorem elementaryBudget_le (hp : 128 ≤ P) (ht : 1 ≤ t) :
    (elementaryBudget P t : ℝ) ≤ 10 ^ 31 * P ^ 10 * t := by
  unfold elementaryBudget
  have h1 : 1 ≤ P := by linarith
  have h : 1 ≤ P ^ 10 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) ht
  refine (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10 ^ 30 * P ^ 10 * t)).le.trans ?_
  linarith

private theorem elementary_cover_budget (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hn : 1 + Real.log (n + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) :
    coverBudget n a ⌊t ^ 2⌋₊ ε ≤ elementaryBudget P t := by
  have h1 : Real.sqrt a ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, ha⟩
  have h2 : Real.sqrt ⌊t ^ 2⌋₊ ≤ t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, Nat.floor_le (sq_nonneg _)⟩
  have h3 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  apply Nat.ceil_mono
  refine le_trans ?_ (elementary_allowance hp ht)
  calc
    _ ≤ 10 ^ 6 * (Real.sqrt a + Real.sqrt ⌊t ^ 2⌋₊) * (1 + Real.log (n + 1)) ^ 2 * P :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 10 ^ 6 * (t + t) * P ^ 2 * P := by gcongr
    _ ≤ 10 ^ 13 * P ^ 3 * t := by linarith [show 0 ≤ P ^ 3 * t by positivity]

/-- Terminate on a side of small marked volume. Only negative inputs need
the volume promise. Apply to `s.flip` to test the other side. -/
theorem Sides.exists_cover (s : Sides G A B) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (A.card : ℝ) ≤ t ^ 2) (hε : 0 < ε)
    (hn : 1 + Real.log (Fintype.card V + 1) ≤ P) (hl : 1 + Real.log (1 / ε) ≤ P) :
    Procedure (elementaryBudget P t) ε (fun x => ¬HasCollision G x → volume G A x ≤ t ^ 2)
      (fun x out => out = true ↔ HasCollision G x) := by
  classical
  have cover : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A :=
    fun u v e => (s.bip u v e).imp And.left And.right
  refine elementary_law (exists_coverTest G A cover ⌊t ^ 2⌋₊ hε)
    (elementary_cover_budget hp ht ha hn hl) ?_
  intro x hx h
  refine ⟨h,Nat.le_floor ?_⟩
  rw [← volume_eq]
  exact hx h

private theorem elementary_direct_budget (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (a : ℝ) ≤ t ^ 2) (hb : (b : ℝ) ≤ t ^ 2)
    (hR : 0 ≤ R) (hsize : (b : ℝ) ^ 2 * a * R ≤ P * t ^ 6)
    (hab : b + a ≤ n) (hn : 1 + Real.log (n + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) :
    bipartiteBudget b a ⌊R⌋₊ ε ≤ elementaryBudget P t := by
  have hp1 : 1 ≤ P := by linarith
  have h1 : Real.sqrt a ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, ha⟩
  have h2 : Real.sqrt b ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, hb⟩
  let M := (b : ℝ) ^ 2 * a * ⌊R⌋₊
  have hM : 0 ≤ M := by unfold M; positivity
  have h3 : M ^ ((1 : ℝ) / 6) ≤ P * t := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hM]
    norm_num
    calc
      M ≤ (b : ℝ) ^ 2 * a * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by positivity)
      _ ≤ P * t ^ 6 := hsize
      _ ≤ (P * t) ^ 6 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp1 (by decide)) (by positivity)
  have h4 : 0 ≤ Real.log ((b : ℝ) + a + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have h5 : 1 + Real.log ((b : ℝ) + a + 1) ≤ P := by
    refine le_trans ?_ hn
    have hh : (b : ℝ) + a ≤ n := by exact_mod_cast hab
    gcongr
  have h6 : 10 ^ 12 * (Real.sqrt b + Real.sqrt a + M ^ ((1 : ℝ) / 6))
      ≤ 10 ^ 13 * P * t := by
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ t) hp1]
  apply Nat.ceil_mono
  refine le_trans ?_ (elementary_allowance hp ht)
  calc
    _ ≤ 10 ^ 12 * (Real.sqrt b + Real.sqrt a + M ^ ((1 : ℝ) / 6)) *
        (1 + Real.log ((b : ℝ) + a + 1)) * P :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 10 ^ 13 * P * t * P * P := by gcongr
    _ = 10 ^ 13 * P ^ 3 * t := by ring

/-- The bipartite test using a real bound on the number of marked rows
in negative inputs. -/
theorem Sides.exists_direct (s : Sides G A B) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hR : 0 ≤ R) (hsize : (B.card : ℝ) ^ 2 * A.card * R ≤ P * t ^ 6)
    (hε : 0 < ε) (hn : 1 + Real.log (Fintype.card V + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) :
    Procedure (elementaryBudget P t) ε
      (fun x => ¬HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ R)
      (fun x out => out = true ↔ HasCollision G x) := by
  classical
  have hab : B.card + A.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint s.disj.symm]
    exact card_le_univ _
  exact elementary_law (exists_bipartiteTest G B A s.flip.bip ⌊R⌋₊ hε)
    (elementary_direct_budget hp ht ha hb hR hsize hab hn hl)
    (fun _ hx h => ⟨h,Nat.le_floor (hx h)⟩)

/-- If there are at most `t` rows, take their cardinality for the mark bound. -/
theorem Sides.exists_small (s : Sides G A B) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (hsmall : (A.card : ℝ) ≤ t) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hε : 0 < ε) (hn : 1 + Real.log (Fintype.card V + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) :
    Procedure (elementaryBudget P t) ε (fun _ => True)
      (fun x out => out = true ↔ HasCollision G x) := by
  have hsize : (B.card : ℝ) ^ 2 * A.card * A.card ≤ P * t ^ 6 := by
    calc
      _ ≤ (t ^ 2) ^ 2 * t * t := by gcongr
      _ = t ^ 6 := by ring
      _ ≤ P * t ^ 6 := le_mul_of_one_le_left (by positivity) (by linarith)
  have ha := hsmall.trans (le_self_pow₀ ht (by decide : (2 : ℕ) ≠ 0))
  exact (s.exists_direct hp ht ha hb (Nat.cast_nonneg _) hsize hε hn hl).weaken
    (fun _ _ _ => Nat.cast_le.mpr (card_le_card inter_subset_left)) (fun _ _ _ => id) le_rfl le_rfl

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
