import QuantumQueryComplexity.Quantum.AlphabetPolynomialMethod

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The collision problem

An input is a function `x : ι → σ` with `n = |ι|` positions over the alphabet `σ`, read through
the library's value oracle. It is promised to be one-to-one or two-to-one (`Promise`), and the
problem is to decide which (`collFun`, `true` on two-to-one inputs).

* `IsTwoToOne x`: every value taken by `x` is taken by exactly two positions;
* `Promise ι σ`: the inputs that are injective or two-to-one, observed through `Subtype.val`;
* `collFun`: the collision problem on the promise.

The two cases are disjoint as soon as there is a position (`not_isTwoToOne_of_injective`); with
no position the single input counts as two-to-one.
-/

namespace QuantumQueryProblems.Collision

open Finset QuantumQueryComplexity

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- **Two-to-one**: every value taken by `x` is taken by exactly two positions. -/
def IsTwoToOne (x : ι → σ) : Prop := ∀ i, #{j | x j = x i} = 2

instance (x : ι → σ) : Decidable (IsTwoToOne x) := by
  unfold IsTwoToOne
  infer_instance

variable (ι σ) in
/-- **The collision promise**: the inputs that are one-to-one or two-to-one. They are observed
through `Subtype.val`. -/
abbrev Promise : Type := {x : ι → σ // Function.Injective x ∨ IsTwoToOne x}

/-- **The collision problem**: `true` on two-to-one inputs, `false` on one-to-one inputs. -/
def collFun (x : Promise ι σ) : Bool := decide (IsTwoToOne x.1)

/-- An injective input with at least one position is not two-to-one. -/
theorem not_isTwoToOne_of_injective [Nonempty ι] {x : ι → σ} (hx : Function.Injective x) :
    ¬ IsTwoToOne x := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : (univ.filter fun j => x j = x i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => hx hj, fun hj => hj ▸ rfl⟩
  have := h i
  rw [h1, card_singleton] at this
  omega

/-- The collision problem is `false` on the injective inputs (with at least one position). -/
theorem collFun_of_injective [Nonempty ι] (x : Promise ι σ) (hx : Function.Injective x.1) :
    collFun x = false := by
  simp [collFun, not_isTwoToOne_of_injective hx]

/-- The collision problem is `true` on the two-to-one inputs. -/
theorem collFun_of_isTwoToOne (x : Promise ι σ) (hx : IsTwoToOne x.1) : collFun x = true := by
  simp [collFun, hx]

/-- Relabelling positions and values preserves injectivity. -/
theorem injective_perm_comp {x : ι → σ} (hx : Function.Injective x) (π : Equiv.Perm ι)
    (τ : Equiv.Perm σ) : Function.Injective (τ ∘ x ∘ π) :=
  τ.injective.comp (hx.comp π.injective)

/-- Relabelling positions and values preserves two-to-one inputs. -/
theorem IsTwoToOne.perm_comp {x : ι → σ} (hx : IsTwoToOne x) (π : Equiv.Perm ι)
    (τ : Equiv.Perm σ) : IsTwoToOne (τ ∘ x ∘ π) := by
  intro i
  have h1 : (univ.filter fun j => (τ ∘ x ∘ π) j = (τ ∘ x ∘ π) i)
      = (univ.filter fun j => x j = x (π i)).map π.symm.toEmbedding := by
    ext j
    simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq, mem_filter, mem_univ,
      true_and, mem_map_equiv, Equiv.symm_symm]
  rw [h1, card_map]
  exact hx (π i)

/-- The collision problem is determined by the observed input. -/
theorem collFun_det :
    ∀ x y : Promise ι σ, (Subtype.val x : ι → σ) = Subtype.val y → collFun x = collFun y :=
  fun x y h => by rw [Subtype.ext h]

end QuantumQueryProblems.Collision
