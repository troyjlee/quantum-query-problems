import QuantumQueryProblems.GraphCollision.Lower.Tree.Item

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Charging a weighted prefix block to its assigned points or marked labels
-/

namespace QuantumQueryProblems.GraphCollision.Lower.Tree

open Finset Matrix QuantumQueryComplexity QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k z d : ℕ} {X : Fin k → Type} {A Y : Type} [Fintype A] [DecidableEq A]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype Y] [DecidableEq Y]

namespace Design

variable (D : Design A X Y)

variable {p r s : ℝ} {e : D.edges} {i : Fin (k + 1)} {t : Path X}

def incident (S : Finset (Path X × Y)) : Finset D.edges :=
  univ.filter fun e => e.1.2 ∈ S

lemma incident_le (sp : D.Sparse z d) (S : Finset (Path X × Y)) :
    ((D.incident S).card : ℝ) ≤ 2 * ((z : ℝ) ^ k * d) * S.card := by
  let L (y : Path X × Y) := (D.points y).map
    (⟨fun a => (a, y), fun _ _ h => congrArg Prod.fst h⟩ : A ↪ A × (Path X × Y))
  have hsub : (D.incident S).map (Function.Embedding.subtype (fun e => e ∈ D.edges)) ⊆
      S.biUnion L := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_map.mp hx
    exact mem_biUnion.mpr ⟨_, (mem_filter.mp he).2, mem_map.mpr
      ⟨_, (D.mem_points _ _).mpr (D.edge_hit e), rfl⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_map] at h1
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_sum, mul_comm _ (S.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun y _ => by rw [show L y = _ from rfl, card_map]; exact sp.degree _

def occupied (i : Fin (k + 1)) (t : Path X) (j : D.Col) : Finset D.edges :=
  univ.filter fun e => e.1.1 ∈ assignments i t j.1.1 ∧ j.1.1 e.1.1 = some e.1.2.1

lemma occupied_le (reg : D.Regular z d) (i : Fin (k + 1)) (t : Path X) (j : D.Col) :
    ((D.occupied i t j).card : ℝ) ≤ (d : ℝ) * (assignments i t j.1.1).card := by
  let L (a : A) := (D.last a).map (encode a ((j.1.1 a).getD t))
  have hsub : (D.occupied i t j).map (Function.Embedding.subtype (fun e => e ∈ D.edges)) ⊆
      (assignments i t j.1.1).biUnion L := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_map.mp hx
    obtain ⟨ha, ht⟩ := (mem_filter.mp he).2
    refine mem_biUnion.mpr ⟨_, ha, mem_map.mpr ⟨_, (D.edge_hit e).2, ?_⟩⟩
    change (e.1.1, (j.1.1 e.1.1).getD t, e.1.2.2) = e.1
    rw [ht]
    rfl
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_map] at h1
  refine (Nat.cast_le.mpr h1).trans ?_
  simp [L, reg.2, mul_comm]

lemma excited_basis (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (e : D.edges) :
    (D.plantOne p r s e)ᵀ * D.negativeMat p r s * (D.negativeMat p r s)ᵀ =
      (D.plantOne p r s e)ᵀ := by
  rw [plantOne, transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  ext i x
  rw [mul_apply]
  simp only [D.excited_pair hp hp' hr hr' hs hs', one_apply, ite_mul, one_mul,
    zero_mul, transpose_apply, D.excited_extend]
  simp

variable {D} {F : D.LeftFamily} {H b : ℝ}

lemma LeftBound.assigned (L : D.LeftBound F t i H b) (hh : 1 ≤ H) (reg : D.Regular z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖stack (fun e => F e * (D.plantOne p r s e)ᵀ)‖ ≤ √(d * H * b ^ 2) := by
  classical
  refine L.item hh hp hp' hr hr' hs hs' _ ?_ (D.excited_basis hp hp' hr hr' hs hs')
    (fun j => (assignments i t j.1.1).card)
    (fun e l => (assignments i e.1.2.1 l.1.1).card) (D.occupied i t)
    (fun _ l => D.card_assigned l i) ?_ (by positivity) (D.occupied_le reg _ _)
  · intro e
    rw [plantOne, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have he : √(1 - p) ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
      (norm_le_one_of_transpose_mul (D.excited_iso hp hp' hr hr' hs hs' e))
  · intro e he l j hn
    rw [plantOne, transpose_smul, Matrix.smul_mul, Matrix.smul_apply,
      D.excited_pair hp hp' hr hr' hs hs'] at hn
    have heq : D.extend l = j := by
      by_contra hne
      exact hn (by rw [one_apply_ne hne, smul_zero])
    subst j
    exact ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, _, D.extend_at l, he⟩,
      D.extend_at l⟩, D.assignments_add he l⟩

lemma LeftBound.marked (L : D.LeftBound F t i H b) (hh : 1 ≤ H) (sp : D.Sparse z d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖stack (fun e => F e * (D.correction p r s e)ᵀ)‖ ≤
      √(2 * ((z : ℝ) ^ k * d) * H * b ^ 2) := by
  classical
  refine L.item hh hp hp' hr hr' hs hs' _
    (fun e => norm_le_one_of_transpose_mul (D.correction_iso hp hp' hr hr' hs hs' e))
    (D.correction_basis hp hp' hr hr' hs hs') (fun j => (markers i t j.1.2).card)
    (fun e l => (markers i e.1.2.1 l.1.2).card) (fun j => D.incident (markers i t j.1.2))
    (fun _ l => D.card_markers l i) ?_ (by positivity) (fun j => D.incident_le sp _)
  intro e he l j hn
  have h := D.correction_read hp hp' hr hr' hs hs' hn
  refine ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, he⟩⟩, D.markers_add he h⟩
  rw [h.2, ite_eq_left rfl]

end Design

end
end QuantumQueryProblems.GraphCollision.Lower.Tree
