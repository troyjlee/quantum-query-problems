import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Parameters
import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.TwoSide
import QuantumQueryProblems.GraphCollision.Upper.ActiveVolume.Budget

set_option linter.style.header false

/-!
# Local problems entering the rectangular recursion

The row count is checked on both signs of the input. The neighbor cap
is needed only on negative inputs. After these checks the local solver
can return exceptional vertices on either side, along with two subgraphs.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {a b m s q P t ε : ℝ} {k L l : ℕ}

/-- The larger sampling budget allows a polynomially smaller neighbor cap. -/
def sampleTime (k : ℕ) (P t : ℝ) := P ^ (k + 10) * t

def coreBudget (k : ℕ) (P t : ℝ) := ⌈P ^ (k + 300) * t⌉₊

def pieceQuota (k : ℕ) (P t : ℝ) := ⌈P ^ (k + 550) * t⌉₊

/-- The side bounds and the edge count refer to the original regular piece.
The input graph G may have lost edges to the initial neighborhood test. -/
structure Context (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (k : ℕ) (P m s q t : ℝ) : Prop where
  sides : Sides G A B
  degrees : RectangleFrame G A B P (m / A.card) (m / B.card)
  scale : Scale A.card B.card m s q t
  size : m ≤ A.card * (B.card : ℝ)
  cols : (B.card : ℝ) ≤ t ^ 2
  one : 1 ≤ t
  high : t ^ 3 ≤ A.card * (B.card : ℝ) * s
  cap : s * m * t ≤ A.card * (B.card : ℝ)
  sample : 4 * P ^ 120 ≤ A.card * s / sampleTime k P t

def LocalInput (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (k : ℕ) (P m s q t : ℝ) (x : V → Bool) :=
  RegularInput G A B P m s q x ∧
  ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) ∧
  (¬HasCollision G x → NbrBounded G A x (A.card * s / sampleTime k P t))

open Classical in
def LocalGoal (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (k : ℕ) (P m s q t ε : ℝ) :=
  Procedure (coreBudget k P t) (P ^ 3 * ε) (LocalInput G A B k P m s q t)
    (SplitGood G A B P (s ^ 2 * m) (q * m))

/-- The remaining local tasks consist of three separate fixed-budget procedures.
No recursion is needed to construct any of these procedures. -/
structure LocalMethods (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) : Prop where
  dense : ∀ {P ε m s q t : ℝ} {L l : ℕ}, Overhead (Fintype.card V) P ε 400 L l →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V},
      Context G A B k P m s q t → ActiveVolume.Scale A.card B.card m s t →
      LocalGoal G A B k P m s q t ε
  quadratic : ∀ {P ε m s q t e : ℝ} {L l : ℕ}, Overhead (Fintype.card V) P ε 400 L l →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V},
      Context G A B k P m s q t → A.card * (B.card : ℝ) ^ 2 ≤ s * t ^ 5 →
      Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e →
      e ≤ tolerance A.card B.card m s q t → LocalGoal G A B k P m s q t ε
  cubic : ∀ {P ε m s q t e : ℝ} {L l : ℕ}, Overhead (Fintype.card V) P ε 400 L l →
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V},
      Context G A B k P m s q t → A.card * (B.card : ℝ) ^ 2 ≤ s * t ^ 5 →
      Preliminary (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e →
      Cubic (m / A.card) (m / B.card) (m / t ^ 2) s (A.card * s / t) e
        (cubicTolerance A.card B.card m s t) → LocalGoal G A B k P m s q t ε

theorem LocalMethods.apply (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (c : Context G A B k P m s q t) :
    LocalGoal G A B k P m s q t ε := by
  rcases le_total (s * t ^ 5) (A.card * (B.card : ℝ) ^ 2) with h | h
  · have S := c.scale
    have hs : s ≤ 1 := le_of_sq_le_sq (by simpa using S.order.trans S.hq1) zero_le_one
    exact methods.dense o c ⟨S.ha,S.hb,S.hm,S.hs,S.ht,hs,c.size,S.rows,c.high,h,c.cap,
      S.sizeA,S.sizeB⟩
  obtain ⟨e,he,h' | h'⟩ := c.scale.parameters h
  · exact methods.quadratic o c h he h'
  · exact methods.cubic o c h he h'

theorem sampleTime_le (k : ℕ) (hp : 1 ≤ P) (ht : 0 < t) : t ≤ sampleTime k P t :=
  le_mul_of_one_le_left ht.le (one_le_pow₀ hp)

theorem sample_shrink (S : Scale a b m s q t) (hp : 1 ≤ P) (k : ℕ)
    (h : a * b ≤ s * m * t) :
    b * (a * s / sampleTime k P t) ≤ s ^ 2 * m / P ^ 10 := by
  have ht := S.ht
  have hs := S.hs
  have hm := S.hm
  have hp' := zero_lt_one.trans_le hp
  unfold sampleTime
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = a * b * s * P ^ 10 := by ring
    _ ≤ s * m * t * s * P ^ (k + 10) := by gcongr; omega
    _ = _ := by ring

theorem core_budget_le (o : Overhead (Fintype.card V) P ε 400 L l)
    (h : Scale A.card B.card m s q t) (ht : 1 ≤ t) (hb : (B.card : ℝ) ≤ t ^ 2) (k : ℕ) :
    labelCountBudget A.card ε +
      (sampleNbrBudget (A ∪ B).card A.card (A.card * (P * s ^ 2))
        (sampleCap P (A.card * s / sampleTime k P t)) ε +
        (coreBudget k P t + elementaryBudget P t)) ≤ pieceQuota k P t := by
  have hp := o.pos
  have hp1 := o.one
  have ht' := h.ht
  have htime := sampleTime_le k o.one ht'
  have hc := check_budget o (ht.trans htime)
    (h.size.trans (pow_le_pow_left₀ ht'.le htime 2)) (hb.trans (pow_le_pow_left₀ ht'.le htime 2))
    h.hs
  have he := elementaryBudget_le o.large ht
  have h₁ : P ^ 123 * sampleTime k P t ≤ P ^ (k + 300) * t := by
    unfold sampleTime
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (by omega)) ht'.le
  have h₂ : P ^ 10 * t ≤ P ^ (k + 300) * t := by gcongr; omega
  have h₃ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P ^ (k + 300) * t)).le
  have h₄ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1 (n := k + 300)) ht
  have h₅ : (10 : ℝ) ^ 33 ≤ P ^ 250 :=
    (by norm_num : (10 : ℝ) ^ 33 ≤ 128 ^ 250).trans
      (pow_le_pow_left₀ (by norm_num) o.large 250)
  rw [← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  unfold coreBudget
  push_cast at hc ⊢
  calc
    _ ≤ 10 ^ 33 * (P ^ (k + 300) * t) := by linarith
    _ ≤ P ^ 250 * (P ^ (k + 300) * t) := by gcongr
    _ = _ := by rw [← mul_assoc, ← pow_add, show 250 + (k + 300) = k + 550 by omega]

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
