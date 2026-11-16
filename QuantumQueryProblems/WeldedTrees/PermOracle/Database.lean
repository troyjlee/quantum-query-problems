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
  simp only [ext, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := (Database.mem_domain I x).mp hx
    rw [(Database.lookup_eq_some I x y).mpr hy, Database.lookup_eq_some]
    exact h hy
  · rintro h ⟨x, y⟩ hxy
    have hJ := h x ((Database.mem_domain I x).mpr ⟨y, hxy⟩)
    rw [(Database.lookup_eq_some I x y).mpr hxy, Database.lookup_eq_some] at hJ
    exact hJ

/-- The update `I[x → y]` of [WT26, §2]: `x` is sent to `y`, a previous preimage of `y` becomes
undefined, and all other values are kept. -/
theorem lookup_set (I : Database s) (x y x' : Fin s) :
    (I.set x y).lookup x' =
      if x' = x then some y else if I.lookup x' = some y then none else I.lookup x' := by
  apply Option.ext
  intro b
  rw [Database.lookup_eq_some, Database.mem_set]
  split_ifs with hx hy
  · simp [hx, eq_comm]
  · rw [Database.lookup_eq_some] at hy
    simp only [hx, false_and, false_or, iff_false]
    rintro ⟨hb, -, hby⟩
    exact hby (I.functional hb hy rfl)
  · rw [Database.lookup_eq_some] at hy ⊢
    simp only [hx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    refine ⟨fun h => h.1, fun hb => ⟨hb, ?_⟩⟩
    rintro rfl
    exact hy hb

/-- The update `I[x → ⊥]` of [WT26, §2]. -/
theorem lookup_erase (I : Database s) (x x' : Fin s) :
    (I.erase x).lookup x' = if x' = x then none else I.lookup x' := by
  apply Option.ext
  intro b
  rw [Database.lookup_eq_some, Database.mem_erase]
  split_ifs with hx
  · simp [hx]
  · simp [hx, Database.lookup_eq_some]

/-- The inverse database: `I⁻¹(y) = x` iff `I(x) = y`. -/
theorem lookup_inverse (I : Database s) (x y : Fin s) :
    I.inverse.lookup y = some x ↔ I.lookup x = some y := by
  simp only [Database.lookup_eq_some, Database.mem_inverse]

/-- A database of size `r` on `s` points has `(s − r)!` completions to a permutation. -/
theorem card_completions (I : Database s) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin s) => PermutationExtensions.Extends I π).card =
      (s - I.size).factorial := by
  rw [← PermutationExtensions.card_extensions I, Fintype.card_subtype]

/-- The level space `H_{s,≤t}` of [WT26, §2]: the span of the completion states `|T_I⟩` with
`|I| = t` (Kim's `KnowledgeSpace.K`), and the whole space for `t ≥ s`. -/
def levelLE (s t : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin s))) :=
  KnowledgeSpace.K s (min t s)

/-- `H_{s,≤t}` is spanned by the completion states `|T_I⟩` of the databases with `|I| ≤ t`. -/
theorem levelLE_eq_span (s t : ℕ) :
    levelLE s t =
      Submodule.span ℂ {v | ∃ I : Database s, I.size ≤ t ∧ v = ConsistentState.vector I} := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨I, rfl⟩
    exact ⟨I.val, I.property.trans_le (min_le_left t s), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    exact KnowledgeSpace.mono (le_min hI I.size_le) (min_le_right t s)
      (KnowledgeSpace.vector_mem I rfl)

theorem levelLE_mono {s t t' : ℕ} (h : t ≤ t') : levelLE s t ≤ levelLE s t' := by
  rw [levelLE_eq_span, levelLE_eq_span]
  apply Submodule.span_mono
  rintro _ ⟨I, hI, rfl⟩
  exact ⟨I, hI.trans h, rfl⟩

variable (W : Type*) [Fintype W]

/-- `Π_{⪰I,P}`: the projector onto the permutations extending `I`, with a workspace register. -/
def extendsProjP (I : Database s) :
    EuclideanSpace ℂ (W × Equiv.Perm (Fin s)) →L[ℂ] EuclideanSpace ℂ (W × Equiv.Perm (Fin s)) :=
  diagProj fun p => PermutationExtensions.Extends I p.2

/-- `Π_{⪰I,I}`: the projector onto the databases extending `I`, with a workspace register. -/
def extendsProjD (I : Database s) :
    EuclideanSpace ℂ (W × Database s) →L[ℂ] EuclideanSpace ℂ (W × Database s) :=
  diagProj fun p => I.edges ⊆ p.2.edges

/-- For a permutation `π` extending both `J` and `I`, the graph of `π` restricted to
`Dom J ∪ Dom I` is the union `J ∪ I`. -/
theorem restrict_union_domain_edges (J I : Database s) (π : Equiv.Perm (Fin s))
    (hJ : PermutationExtensions.Extends J π) (hI : PermutationExtensions.Extends I π) :
    (CommonDatabases.restrict π (J.domain ∪ I.domain)).edges = J.edges ∪ I.edges := by
  have h : (CommonDatabases.restrict π (J.domain ∪ I.domain)).edges =
      (CommonDatabases.restrict π J.domain).edges ∪
        (CommonDatabases.restrict π I.domain).edges := by
    ext ⟨x, y⟩
    simp only [CommonDatabases.mem_restrict, Finset.mem_union, or_and_right]
  rwa [CommonDatabases.restrict_domain J π hJ, CommonDatabases.restrict_domain I π hI] at h

/-- `Π_{⪰I}` maps the completion state `|T_J⟩` to a multiple of `|T_{J ∪ I}⟩` (to `0` if `J` and
`I` have no common completion), so into `H_{s,≤|J|+|I|}`. -/
theorem diagProj_extends_vector_mem (I J : Database s) :
    diagProj (fun π => PermutationExtensions.Extends I π) (ConsistentState.vector J) ∈
      levelLE s (J.size + I.size) := by
  by_cases hcommon : ∃ π, PermutationExtensions.Extends J π ∧ PermutationExtensions.Extends I π
  · obtain ⟨π, hπJ, hπI⟩ := hcommon
    let F := CommonDatabases.restrict π (J.domain ∪ I.domain)
    have hF (ρ : Equiv.Perm (Fin s)) : PermutationExtensions.Extends F ρ ↔
        PermutationExtensions.Extends J ρ ∧ PermutationExtensions.Extends I ρ := by
      unfold PermutationExtensions.Extends
      rw [restrict_union_domain_edges J I π hπJ hπI]
      simp only [Finset.mem_union, or_imp, forall_and]
    have hFsize : F.size ≤ J.size + I.size := by
      rw [CommonDatabases.size_restrict]
      exact Finset.card_union_le J.domain I.domain
    have hFne : (ConsistentState.amplitude F : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ConsistentState.amplitude_pos F).ne'
    have heq : diagProj (fun π => PermutationExtensions.Extends I π) (ConsistentState.vector J) =
        ((ConsistentState.amplitude J : ℂ) / ConsistentState.amplitude F) •
          ConsistentState.vector F := by
      ext ρ
      rw [diagProj_apply, PiLp.smul_apply, ConsistentState.vector_apply,
        ConsistentState.vector_apply, hF]
      by_cases hj : PermutationExtensions.Extends J ρ <;>
        by_cases hi : PermutationExtensions.Extends I ρ <;>
        simp [hj, hi, hFne]
    rw [heq, levelLE_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hFsize, rfl⟩)
  · have hz : diagProj (fun π => PermutationExtensions.Extends I π) (ConsistentState.vector J) =
        0 := by
      ext ρ
      rw [diagProj_apply, ConsistentState.vector_apply]
      by_cases hi : PermutationExtensions.Extends I ρ
      · have hj : ¬ PermutationExtensions.Extends J ρ := fun hj => hcommon ⟨ρ, hj, hi⟩
        simp [hj, hi]
      · simp [hi]
    rw [hz]
    exact Submodule.zero_mem _

/-- **[WT26, Observation 2.7]**, third part: `Π_{⪰I,P} H_{s,≤t} ⊆ H_{s,≤t+|I|}`, with an
arbitrary workspace. -/
theorem supported_extendsProjP {t : ℕ} (I : Database s)
    {ψ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hψ : WorkspaceKnowledge.Supported (levelLE s t) ψ) :
    WorkspaceKnowledge.Supported (levelLE s (t + I.size)) (extendsProjP W I ψ) := by
  intro a
  have hslice : WorkspaceKnowledge.slice (extendsProjP W I ψ) a =
      diagProj (fun π => PermutationExtensions.Extends I π) (WorkspaceKnowledge.slice ψ a) :=
    rfl
  have hgrowth : levelLE s t ≤ (levelLE s (t + I.size)).comap
      (diagProj (fun π => PermutationExtensions.Extends I π)).toLinearMap := by
    rw [levelLE_eq_span s t, Submodule.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    exact levelLE_mono (Nat.add_le_add_right hJ _) (diagProj_extends_vector_mem I J)
  rw [hslice]
  exact hgrowth (hψ a)

end QuantumQueryProblems.WeldedTrees.PermOracle
