import QuantumOracle.Model.ExtensionCount
import QuantumOracle.Model.KnowledgeSpace
import QuantumOracle.Model.WorkspaceKnowledge

/-!
# Injective databases and level spaces (milestone P1b on Kim's databases)

The partial-injection database calculus of [WT26, §2] ("Injective databases"), as a small
interface over the vendored `QuantumOracle.Database` of Kim's formalization
(`vendor/kim-cpo/`), which is a finite set of edges `(x, y)` on `Fin s` that is functional and
injective; so every database construction preserves injectivity by its type. Here `s` is the size
of the permuted set ([WT26] writes `[s]`).

* `diagProj p`: the diagonal orthogonal projector onto the basis states satisfying `p`;
  `SupportedOn p ψ`: `ψ` vanishes off `p`. Database projectors such as `Π_{≤t,I}` are of this form.
* `ext I`: the databases `J ⪰ I` ([WT26]: `J ⪰ I` iff `I(x) = J(x)` for every `x ∈ Dom(I)`),
  `mem_ext_iff`.
* `lookup_set`, `lookup_erase`: the paper's three-case update `I[x → y]` (`Database.set`, which
  evicts a conflicting preimage of `y`) and `I[x → ⊥]` (`Database.erase`); `lookup_inverse`:
  `I⁻¹(y) = x` iff `I(x) = y`.
* `card_completions`: a size-`r` database on `s` points has `(s − r)!` completions to
  permutations.
* `levelLE s t`: the level space `H_{s,≤t} = Span{|T_I⟩ : |I| = t}` of [WT26, §2] (Kim's
  `KnowledgeSpace.K s t`), extended by `H_{s,≤t} = H_{s,≤s}` (the whole space) for `t ≥ s`;
  `levelLE_eq_span` describes it as the span of `|T_I⟩` over `|I| ≤ t`.
* `extendsProjP I` (`Π_{⪰I,P}`) and `extendsProjD I` (`Π_{⪰I,I}`), with an arbitrary workspace
  register; `supported_extendsProjP`: `Π_{⪰I,P} H_{s,≤t} ⊆ H_{s,≤t+|I|}`, the third part of
  [WT26, Observation 2.7].
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.PermOracle

open QuantumOracle

attribute [local instance] Classical.propDecidable

section Diag

variable {X : Type*} [Fintype X]

/-- The diagonal orthogonal projector onto the basis states satisfying `p`. -/
def diagProj (p : X → Prop) : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun x => if p x then ψ x else 0
      map_add' := fun ψ φ => by
        ext x
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem diagProj_apply (p : X → Prop) (ψ : EuclideanSpace ℂ X) (x : X) :
    diagProj p ψ x = if p x then ψ x else 0 := rfl

/-- `ψ` vanishes at every basis state that does not satisfy `p`. -/
def SupportedOn (p : X → Prop) (ψ : EuclideanSpace ℂ X) : Prop :=
  ∀ x, ¬ p x → ψ x = 0

end Diag

variable {s : ℕ}

/-- The databases that extend `I`: `Ext(I) = {J : J ⪰ I}` of [WT26, §2]. -/
def ext (I : Database s) : Finset (Database s) :=
  Finset.univ.filter fun J => I.edges ⊆ J.edges

/-- `J ⪰ I` iff `J` agrees with `I` on the domain of `I` ([WT26, §2]). -/
theorem mem_ext_iff (I J : Database s) :
    J ∈ ext I ↔ ∀ x ∈ I.domain, J.lookup x = I.lookup x := by
  sorry

/-- The update `I[x → y]` of [WT26, §2]: `x` is sent to `y`, a previous preimage of `y` becomes
undefined, and all other values are kept. -/
theorem lookup_set (I : Database s) (x y x' : Fin s) :
    (I.set x y).lookup x' =
      if x' = x then some y else if I.lookup x' = some y then none else I.lookup x' := by
  sorry

/-- The update `I[x → ⊥]` of [WT26, §2]. -/
theorem lookup_erase (I : Database s) (x x' : Fin s) :
    (I.erase x).lookup x' = if x' = x then none else I.lookup x' := by
  sorry

/-- The inverse database: `I⁻¹(y) = x` iff `I(x) = y`. -/
theorem lookup_inverse (I : Database s) (x y : Fin s) :
    I.inverse.lookup y = some x ↔ I.lookup x = some y := by
  sorry

/-- A database of size `r` on `s` points has `(s − r)!` completions to a permutation. -/
theorem card_completions (I : Database s) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin s) => PermutationExtensions.Extends I π).card =
      (s - I.size).factorial := by
  sorry

/-- The level space `H_{s,≤t}` of [WT26, §2]: the span of the completion states `|T_I⟩` with
`|I| = t` (Kim's `KnowledgeSpace.K`), and the whole space for `t ≥ s`. -/
def levelLE (s t : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin s))) :=
  KnowledgeSpace.K s (min t s)

/-- `H_{s,≤t}` is spanned by the completion states `|T_I⟩` of the databases with `|I| ≤ t`. -/
theorem levelLE_eq_span (s t : ℕ) :
    levelLE s t =
      Submodule.span ℂ {v | ∃ I : Database s, I.size ≤ t ∧ v = ConsistentState.vector I} := by
  sorry

theorem levelLE_mono {s t t' : ℕ} (h : t ≤ t') : levelLE s t ≤ levelLE s t' := by
  sorry

variable (W : Type*) [Fintype W]

/-- `Π_{⪰I,P}`: the projector onto the permutations extending `I`, with a workspace register. -/
def extendsProjP (I : Database s) :
    EuclideanSpace ℂ (W × Equiv.Perm (Fin s)) →L[ℂ] EuclideanSpace ℂ (W × Equiv.Perm (Fin s)) :=
  diagProj fun p => PermutationExtensions.Extends I p.2

/-- `Π_{⪰I,I}`: the projector onto the databases extending `I`, with a workspace register. -/
def extendsProjD (I : Database s) :
    EuclideanSpace ℂ (W × Database s) →L[ℂ] EuclideanSpace ℂ (W × Database s) :=
  diagProj fun p => I.edges ⊆ p.2.edges

/-- **[WT26, Observation 2.7]**, third part: `Π_{⪰I,P} H_{s,≤t} ⊆ H_{s,≤t+|I|}`, with an
arbitrary workspace. -/
theorem supported_extendsProjP {t : ℕ} (I : Database s)
    {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    WorkspaceKnowledge.Supported (levelLE s (t + I.size)) (extendsProjP W I ψ) := by
  sorry

end QuantumQueryProblems.WeldedTrees.PermOracle
