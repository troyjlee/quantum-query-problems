import QuantumQueryProblems.GraphCollision.Lower.Tree.CoinError
import QuantumQueryProblems.GraphCollision.Lower.Tree.HeldNorm
import QuantumQueryProblems.GraphCollision.Lower.Tree.PartialTransfer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


/-!
# Direct point-query error of the physical correction

For a queried point not incident to the planted label, we can retain
all exposed constraints and intertwine exactly. The difference between
the two corrections costs only the common terminal labels unless the
points also select a common sibling.
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y) {p r s : ℝ} {e : D.edges} {y : Path X × Y}

variable {u : A}

theorem point_coin_model (p : ℝ) (e : D.edges) (u : A)
    (f : D.Row e → A ⊕ Register X Y → Bool → ℝ)
    (hcoin : ∀ i, f i (.inl u) = rot p (i.1.1 u).isSome)
    (hforce : ∀ (i : D.Row e) g b, D.negative.forced i.1.1 g b →
      ∀ d, f i (.inr g) d = if d = b then 1 else 0) :
    CoinModel (.inl u) p (fun x => D.negRead (raw x) (.inl u))
      (fun i : D.Row e => (i.1.1 u).isSome) (prodMat f) := by
  apply CoinModel.prod f hcoin
  intro x i hi hx hn
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hi
  refine (D.neg_point _ _).mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,t,
    (D.fits_point _ _ (i.2.1 _ _ ht).1).mp ?_⟩
  intro g b hg
  by_contra he
  apply hn
  rw [prodMat,of_apply]
  refine prod_eq_zero (mem_univ (.inr g)) ?_
  rw [hforce i g b (.inr ⟨u,t,ht,hg⟩),ite_eq_right he]

theorem partial_coin (p r s : ℝ) (e : D.edges) (u : A) (H : Register X Y → Prop) :
    CoinModel (.inl u) p (fun x => D.negRead (raw x) (.inl u))
      (fun i : D.Row e => (i.1.1 u).isSome) (D.partialCorrection H p r s e) :=
  D.point_coin_model p e u _ (fun _ => rfl) (fun _ _ _ hf => D.partial_forced H p r s hf)

theorem positive_coin (p r s : ℝ) (e : D.edges) (u : A) :
    CoinModel (.inl u) p (fun x => D.negRead (raw x) (.inl u))
      (fun i : D.Row e => (i.1.1 u).isSome) (D.positiveMat p r s e) :=
  D.point_coin_model p e u _ (fun _ => rfl) (fun i _ _ hf =>
    (D.positive e).hidden_forced _ (s := i) (.inr (hf.resolve_left id)))

open Classical in
theorem direct_point_le (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (u : A) (e : D.edges) (ha : ¬ D.Hit u e.1.2) :
    ‖(D.correction p r s e)ᵀ * D.negMarks.P (.inl u) -
      (D.positiveMat p r s e)ᵀ * D.readOp (.inl u) e * D.positiveMat p r s e *
        (D.correction p r s e)ᵀ‖ ≤
      if D.sharedSibling u e then 4 * √p else
        if e.1.2.1 ∈ D.paths u then 8 * √p * √(s * ((d : ℝ) ^ 2 / Fintype.card Y)) else 0 := by
  let C := D.correction p r s e
  let V := D.partialCorrection (D.Touched u) p r s e
  let U := D.positiveMat p r s e
  let P := D.negMarks.P (.inl u)
  let m (x : StringIdx A X Y) := D.negRead (raw x) (.inl u)
  let tag (i : D.Row e) := (i.1.1 u).isSome
  have hc : CoinModel (.inl u) p m tag C := by
    simpa only [D.partial_none] using D.partial_coin p r s e u (fun _ => False)
  have hv : CoinModel (.inl u) p m tag V := D.partial_coin p r s e u (D.Touched u)
  have hm (x : StringIdx A X Y) (hx : m x = true) : x (.inl u) = true :=
    (mem_filter.mp ((D.neg_point _ _).mp hx).1).2
  have herr (F : Matrix (StringIdx A X Y) (D.Row e) ℝ) (hf : CoinModel (.inl u) p m tag F) :
      ‖Fᵀ * P - Uᵀ * P * U * Fᵀ‖ ≤ 2 * √p * ‖F‖ :=
    hf.norm_transfer (D.positive_coin p r s e u) hm hp hp'
      (D.positiveMat_iso hp hp' hr hr' hs hs' e)
  rw [D.point_read_eq ha]
  by_cases h : D.sharedSibling u e
  · rw [ite_eq_left h]
    exact (herr C hc).trans ((mul_le_of_le_one_right (by positivity)
      (norm_le_one_of_transpose_mul (D.correction_iso hp hp' hr hr' hs hs' e))).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  rw [ite_eq_right h]
  have he : (C - V)ᵀ * P - Uᵀ * P * U * (C - V)ᵀ = Cᵀ * P - Uᵀ * P * U * Cᵀ := by
    have ht : Uᵀ * P * U * Vᵀ = Vᵀ * P := D.partial_intertwine hp hp' hr hr' hs hs' ha
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,ht]
    abel
  refine le_trans (le_of_eq (congrArg (‖·‖) he.symm)) ((herr (C - V) (hc.sub hv)).trans ?_)
  have hb := D.hold_bound sp hp hp' hr hr' hs hs' ha h
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg p]) (by positivity)
  · rw [mul_zero]

end Design

end

end QuantumQueryProblems.GraphCollision.Lower.Tree
