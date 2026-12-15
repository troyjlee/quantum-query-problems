import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Regular
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartitionVolume

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Passing to incident sides and capping the two volumes separately
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {P m ε t X Y U W : ℝ} {dA dB J L l : ℕ}

theorem Sides.volume_le_edges (h : Sides G A B) (x : V → Bool) :
    volume G A x ≤ (G.edgeFinset.card : ℝ) := by
  rw [volume_eq, ← h.degree_sum]
  exact Nat.cast_le.mpr (sum_le_sum_of_subset inter_subset_left)

/-- The degree cap and marked count depend only on the volume of this side. -/
theorem degree_control (h : Sides G A B) {d γ : ℕ} (hg : 4 * (γ : ℝ) ≤ P)
    (hm : 0 < G.edgeFinset.card)
    (hd : ∀ u ∈ A, d ≤ γ * G.degree u ∧ G.degree u ≤ d) :
    0 < (A.card : ℝ) ∧
    (∀ u ∈ A, (G.degree u : ℝ) ≤ P * (G.edgeFinset.card / (A.card : ℝ))) ∧
    (∀ (x : V → Bool) (r : ℝ), volume G A x ≤ r * G.edgeFinset.card →
      ((A ∩ marked x).card : ℝ) ≤ A.card * (P * r) / 4) := by
  have hsum := h.degree_sum
  have hA : 0 < A.card := by
    by_contra! he
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he),sum_empty] at hsum
    omega
  have h₁ : G.edgeFinset.card ≤ A.card * d := by
    rw [← hsum, ← smul_eq_mul]
    exact sum_le_card_nsmul A _ d (fun i hi => (hd i hi).2)
  have h₂ : A.card * d ≤ γ * G.edgeFinset.card := by
    rw [← hsum,mul_sum,← smul_eq_mul]
    exact card_nsmul_le_sum A _ d (fun i hi => (hd i hi).1)
  have h₁' := Nat.cast_le (α := ℝ) |>.mpr h₁
  have h₂' := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at h₁' h₂'
  have hA' : 0 < (A.card : ℝ) := by exact_mod_cast hA
  refine ⟨hA',fun u hu => ?_,fun x r hr => ?_⟩
  · refine (Nat.cast_le.mpr (hd u hu).2).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ hA',mul_comm]
    exact h₂'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h₃ : (A ∩ marked x).card * d ≤ γ * markedVol G A x := by
      rw [markedVol,mul_sum,← smul_eq_mul]
      exact card_nsmul_le_sum _ _ d fun i hi => (hd i (mem_inter.mp hi).1).1
    have h₃' := Nat.cast_le (α := ℝ) |>.mpr h₃
    push_cast at h₃'
    rw [volume_eq] at hr
    have hm' : 0 < (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
    have hr' := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hr) hm'
    apply le_of_mul_le_mul_right _ hm'
    calc
      _ ≤ ((A ∩ marked x).card : ℝ) * (A.card * (d : ℝ)) := by gcongr
      _ = A.card * (((A ∩ marked x).card : ℝ) * d) := by ring
      _ ≤ A.card * ((γ : ℝ) * (markedVol G A x : ℝ)) := by gcongr
      _ ≤ A.card * (P / 4 * (r * G.edgeFinset.card)) := by
        have hg' : (γ : ℝ) ≤ P / 4 := by linarith
        have hp := (Nat.cast_nonneg (α := ℝ) γ).trans hg'
        gcongr
      _ = _ := by ring

theorem regular_data (h : Sides G A B)
    (hm : 0 < G.edgeFinset.card) (hg : 4 * (partGamma (Fintype.card V) : ℝ) ≤ P)
    (piece : IsPiece G A B (partGamma (Fintype.card V)) dA dB) :
    let R := pieceSide G A
    let S := pieceSide G B
    let m : ℝ := G.edgeFinset.card
    0 < (R.card : ℝ) ∧ 0 < (S.card : ℝ) ∧
    RectangleFrame G R S P (m / R.card) (m / S.card) ∧
    ∀ (s q : ℝ), 0 ≤ q → ∀ x, StepInput G R S (s ^ 2 * m) (q * m) x →
      RegularInput G R S P m s q x := by
  dsimp only
  obtain ⟨ha,da,ma⟩ := degree_control h.pieceSide (d := dA) hg hm
    (fun u hu => piece.1 u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
  obtain ⟨hb,db,mb⟩ := degree_control h.pieceSide.flip (d := dB) hg hm
    (fun u hu => piece.2.1 u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
  refine ⟨ha,hb,⟨fun u hu v hv => h.pieceSide.row hu ((G.mem_neighborFinset _ _).mp hv),da,db⟩,
    fun s q hq x hx => ⟨hx.1,fun hn => ?_⟩⟩
  obtain ⟨v1,v2⟩ := hx.2 hn
  have hP : 0 ≤ P := by linarith [Nat.cast_nonneg (α := ℝ) (partGamma (Fintype.card V))]
  exact ⟨ma x _ v1,(mb x _ v2).trans (by
    linarith [show 0 ≤ P * (pieceSide G B).card * q by positivity]),v1,v2⟩

theorem StepInput.cap {x : V → Bool} (inp : StepInput G A B U W x) (h : Sides G A B) :
    StepInput G A B (min U G.edgeFinset.card) (min W G.edgeFinset.card) x :=
  ⟨inp.1,fun hn => ⟨le_min (inp.2 hn).1 (h.volume_le_edges x),
    le_min (inp.2 hn).2 (h.flip.volume_le_edges x)⟩⟩

theorem capped_scale (o : Overhead (Fintype.card V) P ε J L l)
    (ha : 0 < (A.card : ℝ)) (hb : 0 < (B.card : ℝ)) (ht : 0 < t)
    (hy : 0 < Y) (hxy : Y ≤ X) (hrect : X ≤ Y ^ 2)
    (hsizes : (A.card : ℝ) ≤ X ∧ (B.card : ℝ) ≤ Y ∨
      (A.card : ℝ) ≤ Y ∧ (B.card : ℝ) ≤ X)
    (hm0 : m * t ^ 4 ≤ (X * Y) ^ 2)
    (h8 : X ^ 3 * Y ^ 2 * (P ^ J) ^ 2 ≤ t ^ 8)
    (hu : t ^ 2 < U) (hw : t ^ 2 < W) (hm : t ^ 2 < m) :
    ∃ s q : ℝ, Scale A.card B.card m s q t (1 / (P ^ J) ^ 2) ∧
      s ^ 2 * m = min U m ∧ q * m = min W m := by
  have hp := o.pos
  have hp1 := o.one
  have hm' : 0 < m := lt_trans (by positivity) hm
  have hu' : 0 < min U m := lt_trans (by positivity) (lt_min hu hm)
  have hw' : 0 < min W m := lt_trans (by positivity) (lt_min hw hm)
  let s := Real.sqrt (min U m / m)
  let q := min W m / m
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := by unfold q; positivity
  have h1 : s ^ 2 * m = min U m := by
    unfold s
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hm'.ne']
  have h2 : q * m = min W m := div_mul_cancel₀ _ hm'.ne'
  refine ⟨s,q,scale_of_sizes ha hb hm' hs hq ht (by positivity) ?_ ?_ ?_ ?_
    hy hxy hrect hsizes hm0 ?_ ?_,h1,h2⟩
  · refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow]
    exact (div_le_one hm').mpr (min_le_right _ _)
  · exact (div_le_one hm').mpr (min_le_right _ _)
  · rw [h1]; exact le_min hu.le hm.le
  · rw [h2]; exact le_min hw.le hm.le
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact h8
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (one_le_pow₀ hp1))

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
