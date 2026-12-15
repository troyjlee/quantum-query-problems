import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Choosing the depth of the tree for every ambient size

The exact size of a side is z^F with F = 300 (k+1) (2^(k+1)-1).
Rounding the logarithm of the base would lose a factor exponential in F.
Instead we round the base itself, and control the total loss in log size by one.
-/

open Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

/-- The number of powers of the branching parameter on either side. -/
def exponent (k : ℕ) : ℕ := 300 * (k + 1) * (2 ^ (k + 1) - 1)

/-- Number of columns, also the number of points. -/
def side (z k : ℕ) : ℕ := z ^ exponent k

def depth (L : ℝ) : ℕ := ⌊L / (2 * log 2)⌋₊

theorem log_two_range : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  · linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem depth_bounds {L : ℝ} (hL : 4 ≤ L) :
    1 ≤ depth L ∧ (depth L : ℝ) ≤ L ∧
    (depth L : ℝ) * log 2 ≤ L/2 ∧ L ≤ 2 * log 2 * ((depth L : ℝ) + 1) := by
  obtain ⟨ha,hb⟩ := log_two_range
  have hp : 0 < 2 * log 2 := by linarith
  have hlo : (depth L : ℝ) ≤ L / (2 * log 2) :=
    Nat.floor_le (div_nonneg (by linarith) hp.le)
  have hhi : L / (2 * log 2) < (depth L : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 ≤ depth L := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hp]
    linarith)
  rw [le_div_iff₀ hp] at hlo
  rw [div_lt_iff₀ hp] at hhi
  refine ⟨h1,?_,by linarith,by linarith⟩
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hlo

theorem exponent_pos (k : ℕ) : 0 < exponent k := by
  have h : 1 < 2 ^ (k+1) := one_lt_pow₀ (by norm_num) (by omega)
  unfold exponent
  exact Nat.mul_pos (by positivity) (by omega)

theorem exponent_log {L : ℝ} (hL : 4 ≤ L) :
    log (exponent (depth L)) ≤ log 1200 + log L + L/2 := by
  obtain ⟨_,hk,hk',_⟩ := depth_bounds hL
  have hl : 0 < L := by linarith
  have hp : (0 : ℝ) < exponent (depth L) := by exact_mod_cast exponent_pos _
  have hF : (exponent (depth L) : ℝ) ≤ 1200 * L * 2 ^ depth L := by
    have h : exponent (depth L) ≤ 300 * (depth L + 1) * 2 ^ (depth L+1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
    push_cast
    rw [pow_succ]
    calc
      _ = 600 * ((depth L : ℝ) + 1) * 2 ^ depth L := by ring
      _ ≤ 1200 * L * 2 ^ depth L := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
  refine (log_le_log hp hF).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hl.ne',log_pow]
  linarith

/-- A lower bound for the rounded base and a uniform bound for the logarithmic loss. -/
theorem log_floor_exp {x : ℝ} {F : ℕ} (hF : 0 < F)
    (hx : log F + 1 ≤ x) :
    let z := ⌊exp x⌋₊
    F ≤ z ∧ log z ≤ x ∧ (F : ℝ) * (x - log z) ≤ 1 := by
  intro z
  have hp : (0 : ℝ) < F := by exact_mod_cast hF
  have hz : F ≤ z := Nat.le_floor ((log_le_iff_le_exp hp).mp (by linarith))
  have hfz : (F : ℝ) ≤ z := by exact_mod_cast hz
  have hz' := hp.trans_le hfz
  have hu : (z : ℝ) ≤ exp x := Nat.floor_le (exp_pos x).le
  have hl : exp x < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := log_le_sub_one_of_pos (div_pos (exp_pos x) hz')
  rw [log_div (exp_pos x).ne' hz'.ne', log_exp, div_sub_one hz'.ne'] at h
  refine ⟨hz,(log_le_log hz' hu).trans_eq (log_exp _),?_⟩
  calc
    _ ≤ (F : ℝ) * ((exp x - z) / z) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ (z : ℝ) * (1 / z) :=
      mul_le_mul hfz (div_le_div_of_nonneg_right (by linarith) hz'.le)
        (div_nonneg (by linarith) hz'.le) hz'.le
    _ = 1 := by field_simp


/-- Exact finite data used at the transition from the tree to a graph on Fin n. -/
structure Choice (n z k : ℕ) (δ : ℝ) : Prop where
  zpos : 0 < z
  kpos : 1 ≤ k
  depth_le : (k : ℝ) ≤ log z
  size : 2 * side z k ≤ n
  retained : log n - 2 ≤ log (side z k)
  depth_ge : log (log n) ≤ 2 * log 2 * ((k : ℝ) + 1)
  gain : (1/2 - δ) * log (log n) ≤ log (log z / 10)

/-- Parameter selection with a prescribed logarithmic loss. -/
theorem choose_at {n z₀ : ℕ} {δ : ℝ} (hn : 2 < (n : ℝ))
    (hL : 4 ≤ log (log n)) (hz₀ : (z₀ : ℝ) ≤ log (log n))
    (hsmall : log 1200 + log (log (log n)) + 6 ≤ log (log n) / 8)
    (hloss : log 1200 + log (log (log n)) + log 2 + log 20 ≤ δ * log (log n)) :
    ∃ z k, z₀ ≤ z ∧ Choice n z k δ := by
  let L := log (log n)
  let k := depth L
  let F := exponent k
  let x := log (n / 2 : ℝ) / F
  let z := ⌊exp x⌋₊
  have hp : 0 < (n : ℝ) := by linarith
  have hl : 0 < L := by dsimp [L]; linarith
  have hlog := log_pos (show (1 : ℝ) < n by linarith)
  have hl' : L ≤ log n - 1 := log_le_sub_one_of_pos hlog
  have hL' : 4 ≤ L := hL
  have he : 0 < F := exponent_pos _
  have hf : (0 : ℝ) < F := by exact_mod_cast he
  have hf' : 1 ≤ (F : ℝ) := by exact_mod_cast he
  have hlogF : log F ≤ log 1200 + log L + L/2 := exponent_log hL'
  obtain ⟨h2,h2'⟩ := log_two_range
  have hx : 0 < x := div_pos (log_pos (by linarith : 1 < (n : ℝ)/2)) hf
  have hxlog : L/2 - (log 1200 + log L) - log 2 ≤ log x := by
    have hb : log n / 2 ≤ log (n / 2 : ℝ) := by
      rw [log_div hp.ne' (by norm_num)]
      linarith
    have hi := log_le_log (by positivity) hb
    rw [log_div hlog.ne' (by norm_num)] at hi
    rw [show x = log (n/2 : ℝ) / F from rfl, log_div (by linarith) hf.ne']
    change L - log 2 ≤ _ at hi
    linarith
  change log 1200 + log L + 6 ≤ L / 8 at hsmall
  have h1200 : 0 ≤ log 1200 := log_nonneg (by norm_num)
  have hlarge : 2 * L ≤ x := by
    rw [← log_le_log_iff (by positivity) hx, log_mul (by norm_num) hl.ne']
    linarith
  obtain ⟨hFz,hzu,hzl⟩ := log_floor_exp he (show log F + 1 ≤ x by linarith)
  change F ≤ z at hFz
  change log z ≤ x at hzu
  change (F : ℝ) * (x - log z) ≤ 1 at hzl
  have hzp : 0 < z := he.trans_le hFz
  have hzp' : 0 < (z : ℝ) := by exact_mod_cast hzp
  have hxl : x - log z ≤ 1 :=
    (le_mul_of_one_le_left (sub_nonneg.mpr hzu) hf').trans hzl
  have hzl' : L ≤ log z := by linarith
  have hFx : (F : ℝ) * x = log n - log 2 := by
    dsimp [x]
    rw [mul_div_cancel₀ _ hf.ne', log_div hp.ne' (by norm_num)]
  obtain ⟨hk,hle,_,hk'⟩ := depth_bounds hL'
  have hside : log (side z k) = (F : ℝ) * log z := by
    rw [side,Nat.cast_pow,log_pow]
  refine ⟨z,k,?_,hzp,hk,hle.trans hzl',?_,?_,hk',?_⟩
  · have hz : (z₀ : ℝ) ≤ z := hz₀.trans (hzl'.trans
      ((log_le_sub_one_of_pos hzp').trans (by linarith)))
    exact_mod_cast hz
  · have h : (2 : ℝ) * side z k ≤ n := by
      have hsp : (0 : ℝ) < side z k := by unfold side; positivity
      rw [← log_le_log_iff (by positivity) hp,log_mul (by norm_num) hsp.ne',hside]
      linarith [mul_le_mul_of_nonneg_left hzu hf.le]
    exact_mod_cast h
  · rw [hside]
    linarith
  · have hxz : x / 20 ≤ log z / 10 := by linarith
    have hi := log_le_log (by positivity) hxz
    rw [log_div hx.ne' (by norm_num)] at hi
    change log 1200 + log L + log 2 + log 20 ≤ δ * L at hloss
    change (1/2 - δ) * L ≤ _
    linarith

theorem tendsto_loglog :
    Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_log_add_le {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, log L + C ≤ δ * L := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C / (δ/2)),
    isLittleO_log_id_atTop.def (half_pos hδ)] with L h1 h2 h3
  change ‖log L‖ ≤ δ / 2 * ‖L‖ at h3
  rw [Real.norm_of_nonneg (log_nonneg h1),Real.norm_of_nonneg (by linarith : 0 ≤ L)] at h3
  linarith [(div_le_iff₀ (half_pos hδ)).mp h2]

theorem choose_eventually (z₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ z k, z₀ ≤ z ∧ Choice n z k δ := by
  filter_upwards [tendsto_loglog.eventually (eventually_ge_atTop 4),
    tendsto_loglog.eventually (eventually_ge_atTop (z₀ : ℝ)),
    tendsto_loglog.eventually (eventually_log_add_le (by norm_num : (0 : ℝ) < 1/8)
      (log 1200 + 6)),
    tendsto_loglog.eventually (eventually_log_add_le hδ (log 1200 + log 2 + log 20)),
    eventually_gt_atTop 2] with n hl hz hs hg hn
  exact choose_at (by exact_mod_cast hn) hl hz (by linarith) (by linarith)

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
