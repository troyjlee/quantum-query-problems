import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Bucket
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.CenterProcedure

set_option linter.style.header false

/-!
# Dense row peeling

Within a degree bucket the total bound for row degrees is m/g, even
though the column bound still uses m. Transposed lists need only the row
bound for their sampling rate. The surviving graph has both a squared
codegree bound and a linear bound above the gradient cutoff.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace Bucket

variable {F : Filter V} {g d D C θ η R : ℝ}

private theorem energy_le (e : ActiveVolume.Estimates d D C s θ η R)
    (hp : 8 ≤ P) (hs : 0 < s) (hθ : 0 < θ) :
    P ^ 6 * (d * D * C + d ^ 2 * C + Real.sqrt (d ^ 3 * D * s ^ 2 * C ^ 3)) ≤
      P ^ 10 * η ^ 2 / (s ^ 2 * θ) := by
  have hp' : 1 ≤ P := by linarith
  let M := η ^ 2 / (s ^ 2 * θ)
  have h₁ : d * D * C ≤ M := (le_div_iff₀' (by positivity)).mpr e.walk
  have h₂ : d ^ 2 * C ≤ M := (le_div_iff₀' (by positivity)).mpr e.diagonal
  have h₃ : Real.sqrt (d ^ 3 * D * s ^ 2 * C ^ 3) ≤ M := by
    unfold M
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow, ← pow_mul, le_div_iff₀' (by positivity)]
    exact e.mixed
  have h₄ := mul_le_mul_of_nonneg_right (by linarith : 3 ≤ P)
    (by unfold M; positivity : 0 ≤ M)
  calc
    _ ≤ P ^ 6 * (P * M) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃,h₄]) (by positivity)
    _ = P ^ 7 * M := by ring
    _ ≤ P ^ 10 * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp' (by decide)) (by unfold M; positivity)
    _ = _ := by rw [← mul_div_assoc]

private theorem tail_le (e : ActiveVolume.Estimates d D C s θ η R)
    (hp : 8 ≤ P) (hθ : 0 < θ) (hη : 0 < η) (hR : 0 ≤ R) :
    P ^ 3 * (d * C + d ^ 2 * s ^ 2 * C ^ 3 / (2 * η / θ) ^ 2) ≤
      P ^ 10 * R * η := by
  have hp' : 1 ≤ P := by linarith
  have h₁ : d ^ 2 * s ^ 2 * C ^ 3 / (2 * η / θ) ^ 2 ≤ R * η := by
    calc
      _ = d ^ 2 * s ^ 2 * C ^ 3 * θ ^ 2 / (4 * η ^ 2) := by field_simp; ring
      _ ≤ R * η ^ 3 / (4 * η ^ 2) := div_le_div_of_nonneg_right e.tailSq (by positivity)
      _ = R * η / 4 := by field_simp
      _ ≤ R * η := div_le_self (by positivity) (by norm_num)
  calc
    _ ≤ P ^ 3 * (P * (R * η)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₁,e.tail,mul_le_mul_of_nonneg_right (by linarith : 2 ≤ P)
        (by positivity : 0 ≤ R * η)]
    _ = P ^ 4 * R * η := by ring
    _ ≤ P ^ 10 * R * η := by gcongr; norm_num

private theorem peel_error {n : ℕ} (o : Overhead n P ε 400 L l) :
    (L : ℝ) ^ 2 * (1 / 2) ^ (2 * L + l) ≤ ε := by
  have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  calc
    _ ≤ ((2 : ℝ) ^ L) ^ 2 * (1 / 2) ^ (2 * L + l) := by gcongr
    _ = (1 / 2) ^ l := by
      rw [pow_add,← mul_assoc,← pow_mul,mul_comm 2 L,← mul_pow]
      norm_num
    _ ≤ _ := o.amp_small

omit [DecidableEq V] in
private theorem peel_budget (o : Overhead (Fintype.card V) P ε 400 L l)
    (ha : 0 < (A.card : ℝ)) (hm : 0 < m) (ht : 1 ≤ t) (hg : 1 ≤ g) :
    rectangleTestBudget (Fintype.card V) L (2 * L + l)
      (rectangleBudget A P (m / (A.card * g)) (m / (t ^ 2 * g)) 412) ≤ ⌈P ^ 600 * t⌉₊ := by
  have hp' := o.one
  have hL : (L : ℝ) ≤ P := by linarith [o.levels]
  have hrep : ((2 * L + l : ℕ) : ℝ) ≤ 3 * P := by push_cast; linarith [o.amp_le]
  have hc : (10 : ℝ) ^ 22 * 3 ≤ P ^ 180 :=
    (by norm_num : (10 : ℝ) ^ 22 * 3 ≤ 128 ^ 180).trans
      (pow_le_pow_left₀ (by norm_num) o.large 180)
  have hg' := zero_lt_one.trans_le hg
  have ht' := zero_lt_one.trans_le ht
  classical
  rw [rectangleBudget_eq (by positivity : 0 < m / g) ht' (by field_simp) (by field_simp)]
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  refine (rectangleTestBudget_le (by linarith [o.large]) hL o.level ht).trans ?_
  calc
    _ ≤ 10 ^ 22 * (3 * P) * P ^ (412 + 7) * t := by gcongr
    _ = 10 ^ 22 * 3 * P * P ^ (412 + 7) * t := by ring
    _ ≤ P ^ 180 * P * P ^ (412 + 7) * t := by gcongr
    _ = P ^ 600 * t := by ring

omit [DecidableEq V] in
private theorem Frame.row_params (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) :
    Transpose.RowParams (Fintype.card V) P (m / (A.card * g)) (m / (t ^ 2 * g)) (s ^ 2) 412 L := by
  have ha := c.dense.ha
  have hb := c.dense.hb
  have hm := c.dense.hm
  have ht := c.dense.ht
  have hs := c.dense.hs
  have hg := zero_lt_one.trans_le c.group
  have hC : 1 ≤ m / (t ^ 2 * g) := c.kept.trans (mul_le_of_le_one_left (by positivity)
    (by simpa using pow_le_pow_left₀ hs.le c.dense.small 2))
  have hcost : 1 ≤ ActiveVolume.cost A.card B.card t := by
    have hstep := c.dense.high.trans (mul_le_of_le_one_right
      (show 0 ≤ A.card * (B.card : ℝ) by positivity) c.dense.small)
    exact Real.one_le_rpow ((one_le_div (by positivity)).mpr hstep) (by norm_num)
  have hA : (A.card : ℝ) ≤ t ^ 2 := le_trans
    (le_mul_of_one_le_left ha.le (one_le_pow₀ hcost)) (c.dense.budget c.group).2.count
  exact ⟨by linarith [o.large],by linarith [o.levels],o.level,
    hC.trans (div_le_div_of_nonneg_left hm.le (by positivity) (by gcongr)),sq_nonneg _,hC⟩

omit [DecidableRel G.Adj] in
/-- Run the rectangle tests on the graph of deleted, nonexceptional edges.
The mark count is checked on both signs, so even if this graph has no
collision on a positive input, it still satisfies the rejection promise.
A rejection leaves every active witness in the survivor graph or at an
exceptional row. -/
private theorem test_deleted {H : SimpleGraph V} {T E : ℝ}
    (plan : Transpose.Plan G H A B P q T E k) (hT : 0 ≤ T) (hl : 1 ≤ l)
    (hF : ∀ x i, F x i = true → x i = true) :
    ∃ X : Finset V, X ⊆ A ∧ (X.card : ℝ) ≤ E ∧
      Procedure (k * (4 * l * averageTestBudget (Fintype.card V) T)) (k * (1 / 2) ^ l)
        (fun x => ((A ∩ marked x).card : ℝ) ≤ P * A.card * q)
        (fun x (hit : Bool) => if hit then HasCollision G x else
          HasCollision G (F x) → HasCollision H (F x) ∨ Incident G X x) := by
  classical
  obtain ⟨X,fs,hx,hX,hlen,hfits,hcov⟩ := plan.trace
  let K := G \ Transpose.restore G H X
  have plan' : RectanglePlan K ⊥ B A P q T 0 k := by
    refine ⟨bot_le,∅,fs,empty_subset _,by simp,hlen,hfits,?_⟩
    intro u w e
    rcases hcov u w e.1 with h | hu | hw | hit
    · exact (e.2 ⟨e.1,.inl h⟩).elim
    · exact (e.2 ⟨e.1,.inr (.inl hu)⟩).elim
    · exact (e.2 ⟨e.1,.inr (.inr hw)⟩).elim
    · exact .inr (.inr (.inr hit))
  obtain ⟨Y,_,hY,proc⟩ := plan'.procedure (by positivity : (0 : ℝ) ≤ (1 / 2) ^ l)
    (fun R hR => hR.exists_averageTest_amplified K hT hl)
  refine ⟨X,hx,hX,proc.weaken (fun _ h _ => h) ?_ le_rfl le_rfl⟩
  intro x _ hit ho
  cases hit
  · rintro ⟨u,w,e,hu,hw⟩
    have mu := hF x u hu
    have mw := hF x w hw
    by_cases hh : H.Adj u w
    · exact .inl ⟨u,w,hh,hu,hw⟩
    by_cases hux : u ∈ X
    · exact .inr ⟨u,hux,w,e,mu,mw⟩
    by_cases hwx : w ∈ X
    · exact .inr ⟨w,hwx,u,e.symm,mw,mu⟩
    have hk : K.Adj u w := ⟨e, fun h => h.2.elim hh (Or.elim · hux hwx)⟩
    rcases ho ⟨u,w,hk,mu,mw⟩ with ⟨_,_,hb,_⟩ | ⟨v,hv,_⟩
    · exact False.elim hb
    · have h : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨v,hv⟩)
      exact (h.not_ge hY).elim
  · obtain ⟨u,w,e,hu,hw⟩ := ho
    exact ⟨u,w,e.1,hu,hw⟩

/-- Peel all scales with one-sided degree mass, keeping the same charged
tolerance for every surviving row. -/
theorem Frame.peel (c : Frame G A B F k P m s t g v U)
    (o : Overhead (Fintype.card V) P ε 400 L l) :
    ∃ (H : SimpleGraph V) (X : Finset V), H ≤ G ∧ X ⊆ A ∧ (X.card : ℝ) ≤ A.card / P ^ 412 ∧
      (∀ [DecidableRel H.Adj], ∀ i ∈ A,
        (∑ j ∈ A, rowCodegree H i j ^ 2 ≤
          P ^ 10 * ActiveVolume.tolerance A.card B.card m s t g ^ 2 /
            (s ^ 2 * (A.card * s / t))) ∧
        (∑ j ∈ A with 2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t) ≤
              rowCodegree H i j, rowCodegree H i j ≤
          P ^ 10 * ActiveVolume.cost A.card B.card t *
            ActiveVolume.tolerance A.card B.card m s t g)) ∧
      Procedure ⌈P ^ 600 * t⌉₊ ε (fun x => ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2))
        (fun x (hit : Bool) => if hit then HasCollision G x else
          HasCollision G (F x) → HasCollision H (F x) ∨ Incident G X x) := by
  have param := c.row_params o
  have events : (A.card : ℝ) + 1 + A.card * B.card < Real.exp P := by
    have ha := card_le_univ A
    have hb := card_le_univ B
    exact lt_of_le_of_lt (by gcongr) o.events
  obtain ⟨H,plan,caps⟩ := Transpose.pruning param events c.degrees
  have sub := plan.sub
  have hp := o.pos
  have hbudget : 0 ≤ rectangleBudget A P (m / (A.card * g)) (m / (t ^ 2 * g)) 412 := by
    have hd := param.row_degree
    have hC := param.scale
    unfold rectangleBudget
    positivity
  obtain ⟨X,hX,hcard,proc⟩ := test_deleted plan hbudget
    (show 1 ≤ 2 * L + l by have := o.amp; omega) c.active.2.1
  rw [Nat.cast_pow] at proc
  have ha := c.dense.ha
  have hb := c.dense.hb
  have hm := c.dense.hm
  have ht := c.dense.ht
  have hs := c.dense.hs
  have hg := zero_lt_one.trans_le c.group
  refine ⟨H,X,sub,hX,hcard,?_,proc.weaken ?_ (fun _ _ _ => id)
    (peel_budget o ha hm c.one c.group) (peel_error o)⟩
  · intro inst i hi
    have e := (c.dense.budget c.group).1
    have hθ : 0 < A.card * s / t := by positivity
    have hC := zero_lt_one.trans_le param.scale
    have hη := lt_of_lt_of_le (mul_pos hθ hC) e.cutoff
    have hL := param.levels.trans_le (le_mul_of_one_le_left (by positivity) param.scale)
    have hcut := mul_le_mul_of_nonneg_left e.cutoff (by norm_num : (0 : ℝ) ≤ 2)
    have hz : 2 * (m / (t ^ 2 * g)) ≤
        2 * ActiveVolume.tolerance A.card B.card m s t g / (A.card * s / t) :=
      (le_div_iff₀ hθ).mpr (by linarith only [hcut])
    constructor
    · exact (RectangleCaps.energy caps (c.degrees.mono sub) (by positivity) (by positivity)
        hC (sq_nonneg _) param.large param.logarithm hL hi).trans
        (energy_le e param.large hs hθ)
    · exact (RectangleCaps.tail caps (by positivity) hC (sq_nonneg _) param.large
        param.logarithm hL hi hz).trans (tail_le e param.large hθ hη (by
          unfold ActiveVolume.cost; positivity))
  · intro x hx
    exact hx.trans_eq (by ring)

end Bucket

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
