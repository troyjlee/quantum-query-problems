import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Existence
import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Depth

set_option linter.style.header false

/-!
# The integer parameters of the branching design

Let q = R^100 and L = A₀. The last nodes have q groups in each terminal
slot. At each internal level the alphabet size q^(2^(k-i)) is divisible by z.
The telescoping product of the alphabet sizes gives L/q paths.
-/

open Finset Real
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

def radix (z k : ℕ) := z ^ (k + 1)
def terminal (z k : ℕ) := radix z k ^ 100
def width (z k : ℕ) := terminal z k ^ (2 ^ (k + 1) - 1)
def labels (z k : ℕ) := width z k ^ 2
def branch (z k : ℕ) (i : Fin k) := terminal z k ^ (2 ^ (k - i.val))
def groups (z k : ℕ) (i : Fin k) := branch z k i / z

abbrev Alphabet (z k : ℕ) (i : Fin k) := Fin z × Fin (groups z k i)
abbrev Terminal (z k : ℕ) := Fin (labels z k) × Fin (terminal z k)
abbrev Point (z k : ℕ) := Fin (side z k)
abbrev Column (z k : ℕ) := Tree.Path (Alphabet z k) × Terminal z k
abbrev Shape (z k : ℕ) := Tree.Design (Point z k) (Alphabet z k) (Terminal z k)
abbrev Vertex (z k : ℕ) := Point z k ⊕ Column z k

variable {z k : ℕ}

theorem width_cube (z k : ℕ) : width z k ^ 3 = side z k := by
  unfold width terminal radix side exponent
  simp only [← pow_mul]
  congr 1
  ring

theorem terminal_dvd (z k : ℕ) : z ∣ terminal z k :=
  dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) (dvd_pow_self _ (by decide : 100 ≠ 0))

theorem branch_eq (z k : ℕ) (i : Fin k) : z * groups z k i = branch z k i :=
  Nat.mul_div_cancel' (dvd_trans (terminal_dvd z k) (dvd_pow_self _ (by positivity)))

theorem terminal_le_width (_hz : 1 ≤ z) (k : ℕ) : terminal z k ≤ width z k := by
  have h : 1 < 2 ^ (k+1) := one_lt_pow₀ (by norm_num) (by omega)
  exact Nat.le_self_pow (by omega) _

theorem z_le_terminal (hz : 1 ≤ z) (k : ℕ) : z ≤ terminal z k := by
  apply Nat.le_of_dvd _ (terminal_dvd z k)
  unfold terminal radix
  positivity

theorem branch_le_width (hz : 1 ≤ z) (i : Fin k) : branch z k i ≤ width z k := by
  have hp := hz.trans (z_le_terminal hz k)
  apply Nat.pow_le_pow_right hp
  have h : 2 ^ (k - i.val) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  rw [pow_succ]
  have hp' : 0 < 2 ^ k := by positivity
  omega

theorem groups_pos (hz : 1 ≤ z) (i : Fin k) : 0 < groups z k i := by
  have hh : 0 < z * groups z k i := by
    rw [branch_eq]
    unfold branch terminal radix
    positivity
  exact Nat.pos_of_mul_pos_left hh

theorem level_sum (k : ℕ) : (∑ i : Fin k, 2 ^ (k - i.val)) + 1 = 2 ^ (k+1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [add_assoc,ih,pow_succ _ (k+1)]
    have hp : 0 < 2 ^ (k+1) := by positivity
    omega

theorem path_product (z k : ℕ) :
    (∏ i : Fin k, branch z k i) * terminal z k = width z k := by
  unfold branch width
  rw [prod_pow_eq_pow_sum,← pow_succ,level_sum]

theorem column_card (z k : ℕ) : Fintype.card (Column z k) = side z k := by
  simp only [Column,Tree.Path,Alphabet,Terminal,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_pi,branch_eq]
  rw [← width_cube,labels,← mul_assoc, mul_right_comm, path_product]
  ring

theorem vertex_card (z k : ℕ) : Fintype.card (Vertex z k) = 2 * side z k := by
  rw [Fintype.card_sum,column_card,Fintype.card_fin,two_mul]

/-- Existence at the exact scale z^F without rounding the number of children. -/
theorem sparse_at {z k : ℕ} (hz : 1000000 ≤ z) (hk : (k : ℝ) ≤ log z) :
    ∃ D : Shape z k, D.Regular z (labels z k) ∧ D.Sparse z (labels z k) := by
  have hz' : 1 ≤ z := by omega
  have hzt := z_le_terminal hz' k
  have htw := terminal_le_width hz' k
  have hw : 1 ≤ width z k := hz'.trans (hzt.trans htw)
  have hws : width z k ≤ side z k := by
    rw [← width_cube]
    exact Nat.le_self_pow (by decide) _
  let instG (i : Fin k) : Nonempty (Fin (groups z k i)) :=
    Fin.pos_iff_nonempty.mp (groups_pos hz' i)
  let instY : Nonempty (Fin (terminal z k)) := Fin.pos_iff_nonempty.mp (hz'.trans hzt)
  have hw' : (1000000 : ℝ) ≤ width z k := by exact_mod_cast hz.trans (hzt.trans htw)
  refine exists_sparse (A := Point z k) (X := fun i => Fin (groups z k i))
    (Y := Fin (terminal z k)) (z := z) (d := labels z k) (width z k) hw'
    (by rw [Fintype.card_fin]; exact column_card z k)
    (by rw [Fintype.card_fin, ← width_cube, Nat.cast_pow]) hz'
    (by simp [labels]) ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_fin]
    refine hk.trans ((log_le_sub_one_of_pos (by positivity : (0 : ℝ) < z)).trans ?_)
    exact (sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr (hzt.trans (htw.trans hws)))
  · intro i
    rw [Fintype.card_fin]
    exact Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (branch_le_width hz' i))
  · rw [Fintype.card_fin]
    exact Nat.cast_le.mpr htw
  · intro i
    rw [Fintype.card_fin,Fintype.card_fin,← Nat.cast_mul,branch_eq]
    exact Nat.cast_le.mpr ((branch_le_width hz' i).trans hws)
  · rw [Fintype.card_fin,Fintype.card_fin,← Nat.cast_mul,← width_cube,labels,pow_succ _ 2]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ htw)

end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
