import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Checks
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Elementary
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PreprocessDegree

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Processing the incident vertices of a regular piece
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


open QuantumQueryComplexity
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {A B : Finset V}
variable {P m s q t σ ε U W : ℝ} {J L l : ℕ}

def RegularInput (G : SimpleGraph V) (A B : Finset V) (P m s q : ℝ) (x : V → Bool) : Prop :=
  Thin G A B x ∧ (¬HasCollision G x →
    ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) / 4 ∧
    ((B ∩ marked x).card : ℝ) ≤ P * B.card * q ∧ volume G A x ≤ s ^ 2 * m ∧
    volume G B x ≤ q * m)

theorem ChildrenGood.lift {x : V → Bool} {o : Children V} (le : H ≤ G)
    (survive : HasCollision G x → HasCollision H x)
    (ok : ChildrenGood H A B P W U q x o) : ChildrenGood G A B P W U q x o := by
  rcases o with _ | ⟨X,F,K⟩
  · obtain ⟨u,v,e,hu,hv⟩ := (show HasCollision H x from ok)
    exact ⟨u,v,le e,hu,hv⟩
  obtain ⟨ha,hb,hF,hK,hn,hy⟩ := ok
  exact ⟨ha,hb,hF.trans le,hK.trans le,fun h => hn (noCollision_mono le h),
    fun h => (hy (survive h)).imp (fun i => i.mono le (Subset.refl _)) id⟩

def solved (V : Type) (b : Bool) : Children V :=
  if b then none else some (∅,⊥,⊥)

theorem solved_good {x : V → Bool} {b : Bool}
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hp : 0 < P) (hq : 0 ≤ q)
    (h : b = true ↔ HasCollision G x) :
    ChildrenGood G A B P W U q x (solved V b) := by
  cases b
  · have hn : ¬HasCollision G x := fun hg => Bool.false_ne_true (h.mpr hg)
    simp only [solved, Bool.false_eq_true, ite_false, ChildrenGood,card_empty,Nat.cast_zero,
      bottom_volume]
    exact ⟨empty_subset _,by positivity,bot_le,bot_le,
      fun _ => ⟨by positivity,hq,hu,by positivity⟩,fun h => (hn h).elim⟩
  · exact h.mp rfl

noncomputable def regularBudget (P t : ℝ) (J : ℕ) : ℕ :=
  ⌈10 ^ 33 * P ^ (J + 123) * t⌉₊

/-- Query ceiling before rounding up to the common piece budget. -/
noncomputable def regularRaw (n a b c : ℕ) (P m s q t ε : ℝ) (J l : ℕ) :=
  labelCountBudget a ε + (sampleNbrBudget c a (a * (P * s ^ 2)) (sampleCap P (a * s / t)) ε +
    (pieceBudget n a b P m s q t ε J l + elementaryBudget P t))

theorem regularRaw_le (oh : Overhead (Fintype.card V) P ε J L l)
    (h : Scale A.card B.card m s q t σ) (ht : 1 ≤ t) (ha : (A.card : ℝ) ≤ t ^ 2)
    (hb : (B.card : ℝ) ≤ t ^ 2) :
    regularRaw (Fintype.card V) A.card B.card (A ∪ B).card P m s q t ε J l ≤
      regularBudget P t J := by
  have h1 := check_budget oh ht ha hb h.hs
  have h2 := pieceBudget_le (J := J) h oh.large ht ha hb oh.error oh.error_one
    oh.log oh.log_error oh.amp_le
  have h3 := elementaryBudget_le oh.large ht
  have ht' := zero_lt_one.trans_le ht
  have hp := oh.pos
  have h4 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ oh.one (show 123 ≤ J + 123 by omega)) ht'.le
  have h5 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ oh.one (show 10 ≤ J + 123 by omega)) ht'.le
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold regularRaw
  push_cast at h1 ⊢
  linarith [show 0 ≤ P ^ (J + 123) * t by positivity]

theorem param_of_scale (o : Overhead (Fintype.card V) P ε J L l)
    (h : Scale A.card B.card m s q t σ) (ha : (A.card : ℝ) ≤ t ^ 2)
    (hb : (B.card : ℝ) ≤ t ^ 2) :
    RectangleParams A B P (m / A.card) (m / B.card) (m / t ^ 2) q J L := by
  have hm := h.cols.trans (mul_le_of_le_one_left h.hm.le h.hq1)
  have ht := h.ht
  have ha' := h.ha
  have hb' := h.hb
  refine ⟨by linarith [o.large],by linarith [o.levels],o.level,?_,
    (one_le_div ha').mpr (ha.trans hm), (one_le_div hb').mpr (hb.trans hm), h.hq.le,
    (one_le_div (by positivity)).mpr hm,by field_simp⟩
  refine lt_of_le_of_lt ?_ o.events
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ A)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ B)
  gcongr

open Classical in
theorem afterSample (o : Overhead (Fintype.card V) P ε J L l) (hg : Sides G A B)
    (fr : RectangleFrame G A B P (m / A.card) (m / B.card))
    (h : Scale A.card B.card m s q t (1 / (P ^ J) ^ 2))
    (ht : 1 ≤ t) (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2) :
    Procedure (pieceBudget (Fintype.card V) A.card B.card P m s q t ε J l + elementaryBudget P t)
      (P ^ 3 * ε)
      (fun x => RegularInput G A B P m s q x ∧
        ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) ∧
        (¬HasCollision G x → NbrBounded G A x (sampleCap P (A.card * s / t))))
      (ChildrenGood G A B P (P ^ J) (s ^ 2 * m) (q * m)) := by
  classical
  have hp := o.pos
  have he := o.error
  have hm := h.hm
  have hq := h.hq
  have herr : ε ≤ P ^ 3 * ε := le_mul_of_one_le_left he.le (one_le_pow₀ o.one)
  by_cases hd : t ^ 3 ≤ A.card * (B.card : ℝ) * s
  · by_cases hθ : 4 * P ^ 120 ≤ A.card * s / t
    · have pr := exists_piece hg fr (param_of_scale o h ha hb) h o.slack hd ht hθ he o.amp
      refine pr.weaken (fun x hx => ⟨hx.1.1,hx.2.1,?_,fun hn => (hx.1.2 hn).2⟩)
        (fun _ _ _ => id) (Nat.le_add_right _ _) ?_
      · simpa [sampleCap,hθ] using hx.2.2
      · have hL : (L : ℝ) ≤ P := by linarith [o.levels]
        have h1 := o.amp_small
        have h2 : P ^ 2 + 3 ≤ P ^ 3 := by
          nlinarith [o.large,mul_le_mul_of_nonneg_right o.large (sq_nonneg P)]
        calc
          _ ≤ P ^ 2 * ε + (ε + (ε + ε)) := by gcongr
          _ = (P ^ 2 + 3) * ε := by ring
          _ ≤ _ := by gcongr
    · have pr := hg.exists_cover o.large ht ha he o.log o.log_error
      refine Procedure.map (pr.weaken ?_ (fun _ _ _ => id) (Nat.le_add_left _ _) herr)
        (solved V) (fun _ _ _ ho => solved_good (by positivity) (by positivity) hp
          (by positivity) ho)
      intro x hx hn
      have hcap := hx.2.2 hn
      rw [sampleCap,ite_eq_right hθ] at hcap
      rw [volume_eq]
      exact (hg.volume_le_B (Subset.refl _) hcap).trans (by linarith)
  · have hr : (B.card : ℝ) ^ 2 * A.card * (A.card * (P * s ^ 2)) ≤ P * t ^ 6 := by
      have hs := h.hs
      calc
        _ = P * (A.card * (B.card : ℝ) * s) ^ 2 := by ring
        _ ≤ P * (t ^ 3) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have pr := hg.exists_direct o.large ht ha hb (by positivity) hr he o.log o.log_error
    refine Procedure.map (pr.weaken (fun _ hx _ => hx.2.1) (fun _ _ _ => id)
      (Nat.le_add_left _ _) herr) (solved V) ?_
    exact fun _ _ _ ho => solved_good (by positivity) (by positivity) hp (by positivity) ho

open Classical in
theorem regular_piece (o : Overhead (Fintype.card V) P ε J L l) (hg : Sides G A B)
    (fr : RectangleFrame G A B P (m / A.card) (m / B.card))
    (h : Scale A.card B.card m s q t (1 / (P ^ J) ^ 2))
    (ht : 1 ≤ t) (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2) :
    Procedure (regularBudget P t J) (P ^ 4 * ε) (RegularInput G A B P m s q)
      (ChildrenGood G A B P (P ^ J) (s ^ 2 * m) (q * m)) := by
  classical
  have hp := o.pos
  have he := o.error
  have h1 : ε + (ε + P ^ 3 * ε) ≤ P ^ 4 * ε := by
    have h2 := o.large
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ P ^ 3 by positivity)
    have h4 := one_le_pow₀ o.one (n := 3)
    have h5 : 2 + P ^ 3 ≤ P ^ 4 := by linarith
    linarith [mul_le_mul_of_nonneg_right h5 he.le]
  refine Procedure.weaken ?_ (fun _ => id) (fun _ _ _ => id)
    (regularRaw_le o h ht ha hb) h1
  unfold regularRaw
  refine Procedure.bind ((count_check A (A.card * (P * s ^ 2)) he).weaken
    (fun _ _ => trivial) (fun _ _ _ => id) le_rfl le_rfl) (by positivity) fun overflow => ?_
  cases overflow
  case true =>
    exact Procedure.ret none (fun x hx => by
      change HasCollision G x
      by_contra hn
      exact (not_lt_of_ge (hx.1.2 hn).1) (hx.2.1 rfl)) (by positivity)
  case false =>
    have sam := hg.sample hp he s t
    refine Procedure.bind (sam.weaken (fun x hx _ => hx.2.2 rfl)
      (fun _ _ _ => id) le_rfl le_rfl) (by positivity) fun D => ?_
    cases D
    case none => exact Procedure.ret none (fun _ hx => hx.2) (by positivity)
    case some D =>
      have le : isolate G D ≤ G := fun _ _ e => e.1
      have sub : Sides (isolate G D) A B := hg.mono le
      refine (afterSample o sub (fr.mono le) h ht ha hb).weaken ?_ ?_ le_rfl le_rfl
      · intro x hx
        obtain ⟨⟨⟨hthin,hneg⟩,hc⟩,hx',hn⟩ := hx
        refine ⟨⟨hthin.mono le (Subset.refl _) (Subset.refl _),fun hno => ?_⟩,
          hc.2 rfl,fun hno => hn (mt hx' hno)⟩
        obtain ⟨hra,hrb,hva,hvb⟩ := hneg (mt hx' hno)
        exact ⟨hra,hrb,(volume_mono le A x).trans hva,(volume_mono le B x).trans hvb⟩
      · exact fun _ hx _ ho => ho.lift le hx.2.1

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
