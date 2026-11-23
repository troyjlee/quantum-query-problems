import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Counting embeddings

Three counting facts behind Kutin's symmetrization (`Collision/Symmetrize.lean`).

* `card_embedding_mul_sum_perm`: averaging a function of `π • e` over the permutations `π` of
  `α` is averaging it over all embeddings `δ ↪ α`, for any fixed embedding `e`. The sum over `π`
  does not depend on `e`, since the permutations act transitively on the embeddings
  (`Equiv.Perm.exists_smul_eq_embedding`).
* `card_embedding_mem_disjoint`: the embeddings `φ : δ ↪ β` sending each `d` into a prescribed
  set `A (c d)`, with the sets `A l` pairwise disjoint, number `∏_l |A l|^{(s_l)}`, a product of
  falling factorials, where `s_l` is the number of `d` with `c d = l`.
* `cast_descFactorial_eq_prod`: the falling factorial as a real product, `∏_{r < s} (x - r)`.
-/

namespace QuantumQueryProblems.Collision

open Finset

/-- **Averaging over permutations is averaging over embeddings.** For any embedding
`e : δ ↪ α`, `|δ ↪ α| · ∑_π G(π • e) = |Perm α| · ∑_φ G(φ)`. -/
theorem card_embedding_mul_sum_perm {δ α : Type} [Fintype δ] [DecidableEq δ] [Fintype α]
    [DecidableEq α] (e : δ ↪ α) (G : (δ ↪ α) → ℝ) :
    (Fintype.card (δ ↪ α) : ℝ) * ∑ π : Equiv.Perm α, G (π • e) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ φ : δ ↪ α, G φ := by
  have key : ∀ e' : δ ↪ α, ∑ π : Equiv.Perm α, G (π • e') = ∑ π : Equiv.Perm α, G (π • e) := by
    intro e'
    obtain ⟨π₀, hπ₀⟩ := Equiv.Perm.exists_smul_eq_embedding e e'
    rw [← hπ₀]
    exact Fintype.sum_equiv (Equiv.mulRight π₀) (fun π => G (π • π₀ • e)) (fun π => G (π • e))
      (fun π => by simp [mul_smul])
  have h1 : ∑ e' : δ ↪ α, ∑ π : Equiv.Perm α, G (π • e') =
      (Fintype.card (δ ↪ α) : ℝ) * ∑ π : Equiv.Perm α, G (π • e) := by
    simp [key, Finset.sum_const, Finset.card_univ]
  have h2 : ∑ e' : δ ↪ α, ∑ π : Equiv.Perm α, G (π • e') =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ φ, G φ := by
    rw [Finset.sum_comm]
    have : ∀ π : Equiv.Perm α, ∑ e' : δ ↪ α, G (π • e') = ∑ φ, G φ := fun π =>
      Fintype.sum_equiv (MulAction.toPerm π) (fun e' => G (π • e')) G (fun _ => rfl)
    simp [this, Finset.sum_const, Finset.card_univ]
  rw [← h1, h2]

/-- Splitting an embedding with prescribed pairwise disjoint targets `A (c d)` into one
embedding `{d // c d = l} ↪ A l` per class `l`. -/
private def embSplit {δ κ β : Type} (c : δ → κ) (A : κ → Finset β)
    (hA : Pairwise fun l l' => Disjoint (A l) (A l')) :
    {φ : δ ↪ β // ∀ d, φ d ∈ A (c d)} ≃ ∀ l, ({d // c d = l} ↪ A l) where
  toFun φ l := ⟨fun x => ⟨φ.1 x.1, by obtain ⟨d, rfl⟩ := x; exact φ.2 d⟩,
    fun _ _ h => Subtype.ext (φ.1.injective (congrArg Subtype.val h))⟩
  invFun F := by
    have tr : ∀ l e (h : c e = l), (F l ⟨e, h⟩ : β) = F (c e) ⟨e, rfl⟩ := by
      intro l e h; subst h; rfl
    refine ⟨⟨fun d => (F (c d) ⟨d, rfl⟩ : β), fun d d' h => ?_⟩, fun d => (F (c d) ⟨d, rfl⟩).2⟩
    have heq : c d = c d' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hA hne) (F (c d) ⟨d, rfl⟩).2
        ((congrArg (· ∈ A (c d')) h).mpr (F (c d') ⟨d', rfl⟩).2)
    have := (F (c d)).injective (Subtype.ext (h.trans (tr (c d) d' heq.symm).symm))
    exact congrArg Subtype.val this
  left_inv _ := rfl
  right_inv F := funext fun l => Function.Embedding.ext fun ⟨d, hd⟩ =>
    Subtype.ext (by subst hd; rfl)

/-- **Embeddings into disjoint targets.** If the sets `A l` are pairwise disjoint, the embeddings
`φ : δ ↪ β` with `φ d ∈ A (c d)` for every `d` number `∏_l |A l|^{(s_l)}`, where
`s_l = #{d | c d = l}` and `m^{(s)} = m (m - 1) ⋯ (m - s + 1)` is the falling factorial. -/
theorem card_embedding_mem_disjoint {δ κ β : Type} [Fintype δ] [DecidableEq δ] [Fintype κ]
    [DecidableEq κ] [Fintype β] [DecidableEq β] (c : δ → κ) (A : κ → Finset β)
    (hA : Pairwise fun l l' => Disjoint (A l) (A l')) :
    #{φ : δ ↪ β | ∀ d, φ d ∈ A (c d)} = ∏ l, (#(A l)).descFactorial #{d | c d = l} := by
  rw [← Fintype.card_subtype, Fintype.card_congr (embSplit c A hA), Fintype.card_pi]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_subtype]

/-- The falling factorial as a real product: `x^{(s)} = ∏_{r < s} (x - r)`. -/
theorem cast_descFactorial_eq_prod (x s : ℕ) :
    ((x.descFactorial s : ℕ) : ℝ) = ∏ r ∈ range s, ((x : ℝ) - r) := by
  rw [← descPochhammer_eval_eq_descFactorial ℝ, descPochhammer_eval_eq_prod_range]

end QuantumQueryProblems.Collision
