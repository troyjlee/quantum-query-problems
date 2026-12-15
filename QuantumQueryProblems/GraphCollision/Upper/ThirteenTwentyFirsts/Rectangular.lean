import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Recurrence

set_option linter.style.header false

/-!
# Closing the rectangular induction

The two exceptional subgraphs can shrink different sides. Induction on
the product of the side sizes applies to both, keeping all queries on the
original ambient type.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open FiveEighths Finset QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {X Y P t ε : ℝ} {k L l : ℕ}

theorem decisions (methods : LocalMethods V k)
    (o : Overhead (Fintype.card V) P ε 400 L l) (h : Sides G A B)
    (shape : Shape X Y t) (hs : FitsSides A B X Y) (ha : 1 ≤ A.card * B.card) :
    Test G A B (totalQuota k P t) (↑(A.card * B.card) * P ^ 12 * ε) := by
  classical
  have hp := o.pos
  have he := o.error
  induction n : A.card * B.card using Nat.strong_induction_on generalizing A B G X Y t with
  | h n ih =>
    rw [← n]
    refine invocation methods o h shape hs ha ?_
    intro S hS T hT prod H hH
    by_cases small : (S.card : ℝ) ≤ t ∨ (T.card : ℝ) ≤ t
    · obtain ⟨ha',hb'⟩ := (hs.mono hS hT).both shape.order shape.size
      exact Procedure.weaken (hH.small_decides o shape.one ha' hb' small)
        (fun _ hx => hx.1) (fun _ _ _ => id) (small_quota k o.one shape.one)
        (le_add_of_nonneg_right (by positivity))
    push Not at small
    obtain ⟨x,y,shape',hs'⟩ := shape.shrink hs o.one hS hT prod small.1 small.2
    have hpos : 1 ≤ S.card * T.card := by
      have h₁ : 1 ≤ S.card := by exact_mod_cast shape.one.trans small.1.le
      have h₂ : 1 ≤ T.card := by exact_mod_cast shape.one.trans small.2.le
      exact Nat.mul_pos h₁ h₂
    have hprod : (↑(S.card * T.card) : ℝ) ≤ ↑(A.card * B.card) / P ^ 400 := by
      simpa only [Nat.cast_mul] using prod
    have hlt : S.card * T.card < A.card * B.card := by
      rw [← Nat.cast_lt (α := ℝ)]
      have hpos' : (0 : ℝ) < ↑(A.card * B.card) := by exact_mod_cast ha
      exact hprod.trans_lt (div_lt_self hpos' (by linarith [power_four o.large]))
    have pr := ih (S.card * T.card) (hlt.trans_eq n) hH shape' hs' hpos rfl
    refine pr.weaken (quota_scale _ hp _).le ?_
    unfold localError
    refine le_trans ?_ (le_add_of_nonneg_left he.le)
    gcongr

theorem matching_test (methods : LocalMethods V k) (h : Sides G A B)
    (shape : Shape X Y t) (hs : FitsSides A B X Y) :
    Test G A B (totalQuota k (overheadN (Fintype.card V)) t) (1 / 3) := by
  classical
  let n := Fintype.card V
  let P := overheadN n
  let ε := errorN n
  have o : Overhead n P ε 400 (levelN n) (amplificationN n) := overheadN_spec n
  have hp := o.pos
  have he := o.error
  by_cases ha : 1 ≤ A.card * B.card
  · refine (decisions methods o h shape hs ha).weaken le_rfl ?_
    refine le_trans ?_ (errorN_product n)
    have h₁ : (A.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ A)
    have h₂ : (B.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ B)
    change ↑(A.card * B.card) * P ^ 12 * ε ≤ (n : ℝ) ^ 2 * P ^ 12 * ε
    rw [Nat.cast_mul,sq]
    gcongr
  · refine Procedure.ret false ?_ (by norm_num)
    intro x _
    refine iff_of_false Bool.false_ne_true fun hc => ?_
    obtain ⟨u,hu,v,hv,_⟩ := h.collision hc
    exact ha (Nat.mul_pos (card_pos.mpr ⟨v,hv⟩) (card_pos.mpr ⟨u,hu⟩))

def rectTarget (X Y : ℝ) := max (Real.sqrt X) (rectCost X Y)

theorem shape_of_sizes (hy : 1 ≤ Y) (hxy : Y ≤ X) : Shape X Y (rectTarget X Y) := by
  have hx := hy.trans hxy
  have h₁ := Real.one_le_sqrt.mpr hx
  have h₂ := zero_le_one.trans hx
  have h₃ := zero_le_one.trans hy
  refine ⟨hy,hxy,h₁.trans (le_max_left _ _),?_,?_⟩
  · exact (Real.sq_sqrt h₂).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  · exact (rectCost_pow h₂ h₃).symm.le.trans
      (pow_le_pow_left₀ (by unfold rectCost; positivity) (le_max_right _ _) 21)

theorem rectTarget_balanced (hx : 1 ≤ X) : rectTarget X X = X ^ ((13 : ℝ) / 21) := by
  have hmax : Real.sqrt X ≤ X ^ ((13 : ℝ) / 21) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [rectTarget,rectCost_balanced (zero_le_one.trans hx),max_eq_right hmax]

def unrestrictedBudget (n k : ℕ) (t : ℝ) :=
  isolationBudget n (isolationBudget n (totalQuota k (overheadN n) t))

theorem rectangular (methods : LocalMethods V k) (h : Sides G A B)
    (hs : FitsSides A B X Y) (hy : 1 ≤ Y) (hxy : Y ≤ X) :
    ∃ Q : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (unrestrictedBudget (Fintype.card V) k (rectTarget X Y)) Q ∧
      IsPromiseLaw Q (HasCollision G) (fun x => ¬HasCollision G x) (1 / 16) := by
  classical
  exact both_isolation h (fun _ le => matching_test methods (h.mono le)
    (shape_of_sizes hy hxy) hs) le_rfl

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
