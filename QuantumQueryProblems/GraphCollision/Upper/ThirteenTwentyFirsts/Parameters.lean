import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.LogScale

set_option linter.style.header false

/-!
# Parameters for the non-dense branch

The density of the rows is `s ^ 2`. The preliminary scale is chosen explicitly
from the graph parameters. The cubic scale is the largest error that the
signed high-column test can tolerate in the cubic fit.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Real

/-- Local scaling hypotheses. No edge upper bound is needed for this branch. -/
structure Scale (a b m s q t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hm : 0 < m
  hs : 0 < s
  hq : 0 < q
  ht : 0 < t
  order : s ^ 2 ≤ q
  hq1 : q ≤ 1
  rows : t ^ 2 ≤ s ^ 2 * m
  size : a ≤ t ^ 2
  sizeA : a ^ 8 * b ^ 5 ≤ t ^ 21
  sizeB : a ^ 5 * b ^ 8 ≤ t ^ 21

/-- The six lower bounds on the accuracy scale in the preliminary fit. -/
structure Preliminary (d D C s θ e : ℝ) : Prop where
  pos : 0 < e
  threshold : θ * C ≤ e
  tail_one : d * C ≤ e
  tail_two : d ^ 2 * s ^ 2 * C ^ 3 * θ ^ 2 ≤ e ^ 3
  energy_one : s ^ 2 * θ * (d * D * C) ≤ e ^ 2
  energy_two : s ^ 2 * θ * (d ^ 2 * C) ≤ e ^ 2
  energy_three : (s ^ 2 * θ) ^ 2 * (d ^ 3 * D * s ^ 2 * C ^ 3) ≤ e ^ 4

/-- The eight bounds on the quadratic-gradient accuracy. Here e²/θ is the
row energy bound on marked rows, and DC and D²s²C³ are the two coefficients
in the column codegree tail. -/
structure Cubic (d D C s θ e h : ℝ) : Prop where
  pos : 0 < h
  he : s ^ 2 * D * e ≤ h
  dc : θ * d * C ≤ h
  cm : θ ^ 2 * C * (e ^ 2 / θ) ≤ h ^ 2
  hm : θ ^ 2 * (s ^ 2 * D) * (e ^ 2 / θ) ≤ h ^ 2
  a : θ * D * C ≤ h
  mb : θ ^ 5 * (e ^ 2 / θ) ^ 2 * (D ^ 2 * s ^ 2 * C ^ 3) ≤ h ^ 5
  ae : θ ^ 2 * (D * C) * e ≤ h ^ 2
  mb' : θ ^ 8 * (e ^ 2 / θ) ^ 3 * (D ^ 2 * s ^ 2 * C ^ 3) ≤ h ^ 7

/-- The preliminary scale, expressed without invoking rational root identities. -/
def accuracy (d D C s θ : ℝ) : ℝ :=
  exp (LogScale.first (log d) (log D) (log C) (log s) (log θ))

/-- The signed error tolerance in the cubic branch. -/
def cubicTolerance (a b m s t : ℝ) : ℝ :=
  t ^ 2 * (s ^ 2 * (m / b)) ^ 2 / (a * s ^ 2)

variable {a b m s q t X Y d D C θ e h : ℝ}

theorem accuracy_spec (hd : 0 < d) (hD : 0 < D) (hC : 0 < C)
    (hs : 0 < s) (hθ : 0 < θ) : Preliminary d D C s θ (accuracy d D C s θ) := by
  have he : 0 < accuracy d D C s θ := exp_pos _
  have hx : LogScale.first (log d) (log D) (log C) (log s) (log θ) ≤
      log (accuracy d D C s θ) := by rw [accuracy, log_exp]
  simp only [LogScale.first, max_le_iff] at hx
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul, log_pow, Nat.cast_ofNat]
    linarith

theorem cubic_of_logs (hd : 0 < d) (hD : 0 < D) (hC : 0 < C)
    (hs : 0 < s) (hθ : 0 < θ) (he : 0 < e) (hh : 0 < h)
    (hx : LogScale.Second (log d) (log D) (log C) (log s) (log θ) (log e) (log h)) :
    Cubic d D C s θ e h := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hx
  refine ⟨hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul, log_div, log_pow, Nat.cast_ofNat]
    assumption

theorem scale_of_sizes (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hs : 0 < s) (hq : 0 < q) (ht : 0 < t)
    (ho : s ^ 2 ≤ q) (hq1 : q ≤ 1) (hr : t ^ 2 ≤ s ^ 2 * m)
    (hy : 0 < Y) (hxy : Y ≤ X) (hX : X ≤ t ^ 2)
    (hsizes : a ≤ X ∧ b ≤ Y ∨ a ≤ Y ∧ b ≤ X)
    (h21 : X ^ 8 * Y ^ 5 ≤ t ^ 21) :
    Scale a b m s q t := by
  have hx := hy.trans_le hxy
  have hA : a ≤ X := hsizes.elim And.left fun h => h.1.trans hxy
  have hB : b ≤ X := hsizes.elim (fun h => h.2.trans hxy) And.right
  have hAB : a * b ≤ X * Y := by
    rcases hsizes with ⟨h,k⟩ | ⟨h,k⟩
    · gcongr
    · rw [mul_comm a]
      gcongr
  refine ⟨ha,hb,hm,hs,hq,ht,ho,hq1,hr,hA.trans hX,?_,?_⟩
  · calc
      _ = a ^ 3 * (a * b) ^ 5 := by ring
      _ ≤ X ^ 3 * (X * Y) ^ 5 := by gcongr
      _ = X ^ 8 * Y ^ 5 := by ring
      _ ≤ _ := h21
  · calc
      _ = b ^ 3 * (a * b) ^ 5 := by ring
      _ ≤ X ^ 3 * (X * Y) ^ 5 := by gcongr
      _ = X ^ 8 * Y ^ 5 := by ring
      _ ≤ _ := h21

namespace Scale

variable (S : Scale a b m s q t)
include S

theorem parameters (hnt : a * b ^ 2 ≤ s * t ^ 5) :
    ∃ e, Preliminary (m / a) (m / b) (m / t ^ 2) s (a * s / t) e ∧
      (e ≤ FiveEighths.tolerance a b m s q t ∨
        Cubic (m / a) (m / b) (m / t ^ 2) s (a * s / t) e (cubicTolerance a b m s t)) := by
  obtain ⟨ha,hb,hm,hs,hq,ht,ho,_,hr,has,hA,hB⟩ := S
  let e := accuracy (m / a) (m / b) (m / t ^ 2) s (a * s / t)
  have he : Preliminary (m / a) (m / b) (m / t ^ 2) s (a * s / t) e :=
    accuracy_spec (by positivity) (by positivity) (by positivity) hs (by positivity)
  refine ⟨e,he,or_iff_not_imp_left.mpr fun hh => ?_⟩
  simp only [FiveEighths.tolerance, FiveEighths.crossTolerance, FiveEighths.signedTolerance,
    not_le, max_lt_iff] at hh
  have hep := he.pos
  have hl := Real.log_lt_log (by positivity) hh.1
  have hs' := Real.log_lt_log (by positivity) hh.2
  have hlA := Real.log_le_log (by positivity) hA
  have hlB := Real.log_le_log (by positivity) hB
  have hla := Real.log_le_log ha has
  have hlr := Real.log_le_log (by positivity) hr
  have hlo := Real.log_le_log (by positivity) ho
  have hlt := Real.log_le_log (by positivity) hnt
  have hlog : log e ≤ LogScale.first (log (m / a)) (log (m / b)) (log (m / t ^ 2))
      (log s) (log (a * s / t)) := by unfold e accuracy; rw [log_exp]
  apply cubic_of_logs (by positivity) (by positivity) (by positivity) hs
    (by positivity) hep (by unfold cubicTolerance; positivity)
  unfold cubicTolerance
  simp (disch := positivity) only [log_mul, log_div, log_pow, Nat.cast_ofNat]
    at hl hs' hlA hlB hla hlr hlo hlt hlog ⊢
  exact LogScale.choice hlA hlB hla hlr hlo hlt hlog hl hs'


/-- The non-dense hypothesis is exactly the row codegree comparison. -/
theorem nondense_iff :
    m / a * (m / t ^ 2) ≤ FiveEighths.signedTolerance a b m s t ↔
      a * b ^ 2 ≤ s * t ^ 5 := by
  obtain ⟨ha,hb,hm,hs,hq,ht,_⟩ := S
  unfold FiveEighths.signedTolerance
  field_simp

theorem signed_size : a ^ 2 * b ≤ t ^ 5 := by
  obtain ⟨ha,hb,_,_,_,ht,_,_,_,has,hA,_⟩ := S
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  calc
    _ = a ^ 2 * (a ^ 8 * b ^ 5) := by ring
    _ ≤ (t ^ 2) ^ 2 * t ^ 21 := by gcongr
    _ = _ := by ring

theorem signed_row :
    a * s ^ 2 * (m / b) * (a * s / t) / (s ^ 2 * (m / b)) ^ 2 ≤ t ^ 2 := by
  have hsize := S.signed_size
  have hs1 : s ≤ 1 := le_of_sq_le_sq (by simpa using S.order.trans S.hq1) zero_le_one
  have hrow : t ^ 2 ≤ s * m := S.rows.trans
    (mul_le_mul_of_nonneg_right (sq_le S.hs.le hs1) S.hm.le)
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  field_simp
  refine hsize.trans ?_
  calc
    _ = t ^ 2 * t ^ 3 := by ring
    _ ≤ s * m * t ^ 3 := by gcongr
    _ = _ := by ring

theorem signed_error :
    a * s / t * (a * s ^ 2) * FiveEighths.signedTolerance a b m s t /
      (s ^ 2 * (m / b)) ^ 2 = t ^ 2 := by
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  unfold FiveEighths.signedTolerance
  field_simp

theorem cross_error :
    m / b * (a * s ^ 2) * FiveEighths.crossTolerance a b m s q /
      (s ^ 2 * (m / b)) ^ 2 = q * m := by
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  unfold FiveEighths.crossTolerance
  field_simp

theorem sampling : a * (a * s ^ 2) / (a * s / t) ^ 2 = t ^ 2 := by
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  field_simp

theorem cap (hdirect : t ^ 3 ≤ a * b * s) :
    a * b * s ^ 2 * FiveEighths.tolerance a b m s q t ≤ (s ^ 2 * m) ^ 2 := by
  obtain ⟨ha,hb,hm,hs,hq,ht,_,hq1,_⟩ := S
  unfold FiveEighths.tolerance FiveEighths.crossTolerance FiveEighths.signedTolerance
  rw [mul_max_of_nonneg _ _ (by positivity), max_le_iff]
  constructor
  · field_simp
    exact hq1
  · field_simp
    exact hdirect

theorem cubic_eq :
    a * s ^ 2 * cubicTolerance a b m s t = t ^ 2 * (s ^ 2 * (m / b)) ^ 2 := by
  obtain ⟨ha,hb,hm,hs,_,ht,_⟩ := S
  unfold cubicTolerance
  field_simp

theorem cubic_mass :
    a * s ^ 2 * cubicTolerance a b m s t ≤ b * (s ^ 2 * (m / b)) ^ 3 := by
  rw [S.cubic_eq]
  obtain ⟨ha,hb,hm,hs,_,ht,_,_,hr,_⟩ := S
  calc
    _ ≤ s ^ 2 * m * (s ^ 2 * (m / b)) ^ 2 := by gcongr
    _ = _ := by field_simp

end Scale

def rectCost (X Y : ℝ) := X ^ ((8 : ℝ) / 21) * Y ^ ((5 : ℝ) / 21)

theorem rectCost_pow (hx : 0 ≤ X) (hy : 0 ≤ Y) : rectCost X Y ^ 21 = X ^ 8 * Y ^ 5 := by
  unfold rectCost
  rw [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy]
  norm_num [show (8 : ℝ) / 21 * 21 = 8 by norm_num, show (5 : ℝ) / 21 * 21 = 5 by norm_num]

theorem rectCost_balanced (hx : 0 ≤ X) : rectCost X X = X ^ ((13 : ℝ) / 21) := by
  unfold rectCost
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

theorem rectCost_size (hx : 0 ≤ X) (hy : 0 ≤ Y) (hrect : X ≤ Y ^ 2) :
    X ≤ rectCost X Y ^ 2 := by
  apply le_of_pow_le_pow_left₀ (n := 21) (by decide) (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul, rectCost_pow hx hy]
  calc
    _ = X ^ 16 * X ^ 5 := by ring
    _ ≤ X ^ 16 * (Y ^ 2) ^ 5 := by gcongr
    _ = _ := by ring

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
