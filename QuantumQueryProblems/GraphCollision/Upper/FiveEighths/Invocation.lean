import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.OneRound
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Steps
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Preprocess

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# One invocation on a rectangular graph

Only the smaller-row tests are supplied by the induction hypothesis. All
graphs and subgraphs query the same oracle. The orientation of the rows
stays fixed even if preprocessing is performed on the column side.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P ε δ ζ t X Y : ℝ} {J L l b r : ℕ}

open Classical in
theorem afterPreprocess (o : Overhead (Fintype.card V) P ε J L l) (hg : Sides G A B)
    (ht : Target X Y P t J) (hs : FitsSides A B X Y)
    (hm : (G.edgeFinset.card : ℝ) ≤ (X * Y) ^ 2 / t ^ 4)
    (sub : Smaller A B P J b δ) (he : 0 ≤ δ)
    (hζ : P * (P ^ 4 * ε + δ + ε) ≤ ζ) (hl : 1 + Real.log (1 / ζ) ≤ P)
    (h₁ : elementaryBudget P t ≤ r)
    (h₂ : partCount (Fintype.card V) * pieceRoundBudget P t J b ≤ r) :
    Decides G A B ((2 * L + 1) ^ 2 * r) (((2 * (L : ℝ) + 1) ^ 2) * ζ) := by
  classical
  have hp := o.pos
  have he' := o.error
  have ht' := zero_lt_one.trans_le ht.one
  have hz : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
  obtain ⟨ha,hb⟩ := hs.both ht.order ht.size
  have hcount : (A.card : ℝ) * B.card ≤ 2 ^ (2 * L) := by
    have hA := (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ A)).trans o.level.le
    have hB := (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ B)).trans o.level.le
    rw [two_mul,pow_add]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  unfold Decides
  rw [show 2 * (L : ℝ) = ↑(2 * L : ℕ) by push_cast; rfl]
  refine hg.exists_steps o.large ht.one ha hb hz o.log hl hcount h₁ fun H hH U W hu hw => ?_
  have hu' := (sq_nonneg _).trans hu.le
  have hw' := (sq_nonneg _).trans hw.le
  refine (roundPartition (hg.mono hH) o.count o.one hu' hw' (by positivity : 0 ≤
    P ^ 4 * ε + δ + ε) (q := pieceRoundBudget P t J b) ?_).weaken
      (fun _ => id) (fun _ _ _ => id) h₂ hζ
  intro F inst le hf dA dB piece
  have hfg := le.trans hH
  have hm' :=
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (SimpleGraph.edgeFinset_mono hfg))).trans hm
  exact incident_step o (hg.mono hfg) ht hs hf ((le_div_iff₀ (by positivity)).mp hm')
    piece hu hw sub he

/-- Either side may contain more vertices than the other. -/
theorem preprocess_oriented (o : Overhead (Fintype.card V) P ε J L l) (hg : Sides G A B)
    (ht : Target X Y P t J) (hs : FitsSides A B X Y) :
    ∃ S, Procedure (preprocessBudget (Fintype.card V) L t ε) (((L : ℝ) + 1) * ε)
      (Thin G A B) (Preprocessed G S X Y t) := by
  rcases hs with h | h
  · have hd : DegreeParams A B X Y t := ⟨h.1,h.2,ht.small,ht.order,ht.one,ht.size⟩
    exact ⟨A,(preprocess hd hg o.level.le o.error o.error_one).weaken
      (fun _ _ => trivial) (fun _ _ _ => id) le_rfl le_rfl⟩
  · have hd : DegreeParams B A X Y t := ⟨h.2,h.1,ht.small,ht.order,ht.one,ht.size⟩
    exact ⟨B,(preprocess hd hg.flip o.level.le o.error o.error_one).weaken
      (fun _ _ => trivial) (fun _ _ _ => id) le_rfl le_rfl⟩

theorem invocation (o : Overhead (Fintype.card V) P ε J L l) (hg : Sides G A B)
    (ht : Target X Y P t J) (hs : FitsSides A B X Y)
    (sub : Smaller A B P J b δ) (he : 0 ≤ δ)
    (hζ : P * (P ^ 4 * ε + δ + ε) ≤ ζ) (hl : 1 + Real.log (1 / ζ) ≤ P)
    (h₁ : elementaryBudget P t ≤ r)
    (h₂ : partCount (Fintype.card V) * pieceRoundBudget P t J b ≤ r) :
    Decides G A B (preprocessBudget (Fintype.card V) L t ε + (2 * L + 1) ^ 2 * r)
      (((L : ℝ) + 1) * ε + (2 * (L : ℝ) + 1) ^ 2 * ζ) := by
  classical
  have he' := o.error
  have hp := o.pos
  have hz : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
  obtain ⟨S,pr⟩ := preprocess_oriented o hg ht hs
  unfold Decides
  refine Procedure.bind pr (by positivity) fun D => ?_
  cases D
  case none =>
    exact Procedure.ret true (fun x hx => iff_of_true rfl hx.2) (by positivity)
  case some D =>
    have le : isolate G D ≤ G := fun _ _ e => e.1
    by_cases hm : ((isolate G D).edgeFinset.card : ℝ) ≤ (X * Y) ^ 2 / t ^ 4
    · have p := afterPreprocess o (hg.mono le) ht hs hm sub he hζ hl h₁ h₂
      unfold Decides at p
      refine p.weaken (fun _ hx => hx.1.mono le (Subset.refl _) (Subset.refl _))
        ?_ le_rfl le_rfl
      intro x hx out hout
      refine hout.trans ⟨?_,hx.2.2.2⟩
      rintro ⟨u,v,e,hm,hn⟩
      exact ⟨u,v,le e,hm,hn⟩
    · exact Procedure.ret false (fun _ hx => (hm hx.2.2.1).elim) (by positivity)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
