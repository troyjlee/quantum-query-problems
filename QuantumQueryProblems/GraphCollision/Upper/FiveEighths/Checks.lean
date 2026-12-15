import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Step
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PieceCost
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PreprocessSampling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Checking the row count and obtaining the neighbor cap
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


open QuantumQueryComplexity
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P m s q t σ ε R : ℝ} {J L l : ℕ}

/-- Parameters shared by all calls, including calls on smaller sides. -/
structure Overhead (n : ℕ) (P ε : ℝ) (J L l : ℕ) : Prop where
  large : 128 ≤ P
  log : 1 + Real.log (n + 1) ≤ P
  error : 0 < ε
  error_one : ε ≤ 1
  log_error : 1 + Real.log (1 / ε) ≤ P
  level : (n : ℝ) < 2 ^ L
  levels : (L : ℝ) + 1 ≤ P
  amp : 1 ≤ l
  amp_le : (l : ℝ) ≤ P
  amp_small : (1 / 2 : ℝ) ^ l ≤ ε
  count : (partCount n : ℝ) ≤ P
  gamma : 4 * (partGamma n : ℝ) ≤ P
  events : (n : ℝ) + 1 + n * (n : ℝ) < Real.exp P
  power : 70 ≤ J

namespace Overhead
variable {n : ℕ} (h : Overhead n P ε J L l)
include h

theorem one : 1 ≤ P := by linarith [h.large]
theorem pos : 0 < P := zero_lt_one.trans_le h.one

theorem slack : Slack P (P ^ J) (1 / (P ^ J) ^ 2) :=
  ⟨h.large,pow_le_pow_right₀ h.one h.power,by have := h.pos; field_simp; exact le_rfl⟩

end Overhead

/-- A count above R/2 reports overflow. On non-overflow branches we can rely on
the cap R on both signs of the input. -/
theorem count_check (A : Finset V) (R : ℝ) (he : 0 < ε) :
    Procedure (labelCountBudget A.card ε) ε (fun _ => True)
      (fun x (overflow : Bool) =>
        (overflow = true → R / 4 < ((A ∩ marked x).card : ℝ)) ∧
        (overflow = false → ((A ∩ marked x).card : ℝ) ≤ R)) := by
  classical
  obtain ⟨Q,hQ,_,hc⟩ := exists_count A he
  refine Procedure.of_success_if hQ (fun i => decide (R / 2 < (i.val : ℝ)))
    (fun x i => CountGood (markedIn A x).card i) (fun x _ => ?_) ?_
  · exact (hc x).trans (sum_le_sum fun _ _ => by split_ifs <;> exact le_rfl)
  · intro x _ i hi
    rw [markedIn_eq] at hi
    have h1 := Nat.cast_le (α := ℝ) |>.mpr hi.2.1
    have h2 := Nat.cast_le (α := ℝ) |>.mpr hi.2.2.1
    push_cast at h1 h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> intro h <;> linarith

theorem Sides.support (hg : Sides G A B) (u v : V) (e : G.Adj u v) :
    u ∈ A ∪ B ∧ v ∈ A ∪ B := by
  rcases hg.bip u v e with h | h
  · exact ⟨mem_union_left _ h.1,mem_union_right _ h.2⟩
  · exact ⟨mem_union_right _ h.1,mem_union_left _ h.2⟩

theorem Sides.no_collision (hg : Sides G A B) {x : V → Bool}
    (hb : NbrBounded G A x (1 / 2)) : ¬HasCollision G x := by
  intro hc
  obtain ⟨u,_,v,hv,e,_,hx⟩ := hg.collision hc
  have h1 : (1 : ℝ) ≤ (markedNbrs G A x u).card := by
    have h : (markedNbrs G A x u).Nonempty :=
      ⟨v,by simp [markedNbrs,marked,e,hv,hx]⟩
    exact_mod_cast h.card_pos
  linarith [hb u]

/-- Sample and test either all marked neighborhoods or enough to impose θ.
If θ is small, imposing the stronger cap 1/2 suffices to solve the piece. -/
noncomputable def sampleCap (P θ : ℝ) := if 4 * P ^ 120 ≤ θ then θ else 1 / 2

theorem sampleCap_pos {θ : ℝ} (hp : 0 < P) : 0 < sampleCap P θ := by
  unfold sampleCap
  split
  · exact lt_of_lt_of_le (by positivity : 0 < 4 * P ^ 120) (by assumption)
  · norm_num

theorem Sides.sample (hg : Sides G A B) (hp : 0 < P) (he : 0 < ε) (s t : ℝ) :
    Procedure (sampleNbrBudget (A ∪ B).card A.card (A.card * (P * s ^ 2))
      (sampleCap P (A.card * s / t)) ε) ε
      (fun x => ¬HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2))
      (fun x (o : Option (Finset V)) => match o with
        | none => HasCollision G x
        | some D => (HasCollision G x → HasCollision (isolate G D) x) ∧
            (¬HasCollision G x → NbrBounded (isolate G D) A x
              (sampleCap P (A.card * s / t)))) :=
  exists_localSample subset_union_left hg.support (sampleCap_pos hp) he _

theorem check_budget (o : Overhead (Fintype.card V) P ε J L l)
    (ht : 1 ≤ t) (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2) (hs : 0 < s) :
    ((labelCountBudget A.card ε +
      sampleNbrBudget (A ∪ B).card A.card (A.card * (P * s ^ 2))
        (sampleCap P (A.card * s / t)) ε : ℕ) : ℝ) ≤ 2000000 * P ^ 123 * t := by
  have hp := o.pos
  have hp1 := o.one
  have ht' := zero_lt_one.trans_le ht
  have he := o.error
  have he1 := o.error_one
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using he1))
  have hn : (((A ∪ B).card : ℝ)) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ _)
  have h1 : Real.sqrt (A ∪ B).card ≤ 2 * t := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_union_le A B)
    push_cast at h
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h2 : Real.sqrt (A.card * (A.card * (P * s ^ 2))) / sampleCap P (A.card * s / t) ≤
      8 * P ^ 121 * t := by
    have hroot := sqrt_rows (a := A.card) hp1 hs ht'
    rw [div_le_iff₀ (sampleCap_pos hp)]
    unfold sampleCap
    refine hroot.trans ?_
    split
    · calc
        _ = P * t * (A.card * s / t) := by ring
        _ ≤ _ := by
          have hp2 : P ≤ 8 * P ^ 121 := by
            linarith [le_self_pow₀ hp1 (show 121 ≠ 0 by decide)]
          gcongr
    next hn =>
      calc
        _ ≤ P * (4 * P ^ 120) * t := by gcongr; linarith
        _ = _ := by ring
  have h3 : 1 + Real.log ((A ∪ B).card + 1) ≤ P := by
    refine le_trans ?_ o.log
    gcongr
  have h4 : 0 ≤ Real.log ((A ∪ B).card + 1) := Real.log_nonneg (by simp)
  have h5 := Real.sqrt_le_iff.mpr ⟨ht'.le,ha⟩
  have h6 := o.log_error
  rw [Nat.cast_add,sampleNbrBudget]
  refine (add_le_add (labelCountBudget_le A.card he he1)
    (Nat.ceil_lt_add_one (by
      have := sampleCap_pos (θ := A.card * s / t) hp
      positivity)).le).trans ?_
  calc
    _ ≤ 3000 * (t + t) * P + (10 ^ 5 * (2 * t + 8 * P ^ 121 * t) * P * P + t) := by gcongr
    _ = 6000 * P * t + 200000 * P ^ 2 * t + 800000 * P ^ 123 * t + t := by ring
    _ ≤ _ := by
      have h7 := mul_le_mul_of_nonneg_right (le_self_pow₀ hp1 (show 123 ≠ 0 by decide)) ht'.le
      have h8 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (show 2 ≤ 123 by decide)) ht'.le
      have h9 := le_mul_of_one_le_left ht'.le hp1
      linarith

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
