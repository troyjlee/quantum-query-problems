import QuantumQueryProblems.WeldedTrees.Good.Sectors

/-!
# Transfer (WT5)

Proof-only tools for WT5: the coefficient representation of good vectors on one shape (shape
decomposition, minimal-norm lifts by Lemma 4.5, the norm of `dbMap`), and isomorphism invariance of
the coefficient spaces.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker TRANSFER. -/

section
variable {n ℓ : ℕ} {m m' m'' : ℕ} {X : Type} [Fintype X]

/-- The admissible boundary set `V_bd`. -/
theorem isBdSet_bdPts (hn : 1 ≤ n) (hℓ2 : 2 ≤ ℓ) : IsBdSet n ℓ (bdPts n ℓ) := by
  refine ⟨subset_rfl, fun x hx => ?_⟩
  simp only [bdPts, regionPts, weldPts, colPts, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  obtain ⟨v, hv, hc⟩ := hx
  refine ⟨⟨v, hv, by omega⟩, ?_⟩
  rintro ⟨w, hw, hc'⟩
  rw [hv, Option.some_inj] at hw
  subst hw
  omega

/-- `V_bd` is an admissible boundary set in the range `2 ≤ ℓ ≤ n − 4`. -/
theorem isBdSet_bdPts_of_range (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) : IsBdSet n ℓ (bdPts n ℓ) :=
  isBdSet_bdPts (by omega) hℓ2

/-- A database represented by `H` is represented by every forest isomorphic to `H`. -/
theorem shapeOf_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) {I : DbReg (regSize n ℓ)} (hI : ShapeOf ℓ H I) : ShapeOf ℓ H' I := by
  obtain ⟨ϕ, hv, hI⟩ := hI
  refine ⟨ϕ ∘ γ.symm, ⟨?_, hv.2.comp γ.symm.injective⟩,
    isDbOf_of_isIso hγ (fun u => by simp) hI⟩
  rw [refWeight_iso hγ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact hv.1

/-- Two forests representing the same database are isomorphic. -/
theorem exists_isIso_of_shapeOf {H : AbsForest n m} {H' : AbsForest n m'}
    {I : DbReg (regSize n ℓ)} (h : ShapeOf ℓ H I) (h' : ShapeOf ℓ H' I) :
    ∃ γ : Fin m ≃ Fin m', IsIso H H' γ := by
  obtain ⟨ϕ, hv, hI⟩ := h
  obtain ⟨ϕ', hv', hI'⟩ := h'
  obtain ⟨γ, hγ, -⟩ := (isDbOf_iff_isIso hv hv' hI).mp hI'
  exact ⟨γ, hγ⟩

/-- Two databases represented by one forest are represented by the same forests. -/
theorem shapeOf_iff_of_shapeOf {H₁ : AbsForest n m'} {I J : DbReg (regSize n ℓ)}
    (hI : ShapeOf ℓ H₁ I) (hJ : ShapeOf ℓ H₁ J) (H : AbsForest n m) :
    ShapeOf ℓ H I ↔ ShapeOf ℓ H J := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_isIso_of_shapeOf hI h
    exact shapeOf_of_isIso hγ hJ
  · intro h
    obtain ⟨γ, hγ⟩ := exists_isIso_of_shapeOf hJ h
    exact shapeOf_of_isIso hγ hI

/-- **Good vectors live on represented databases**: every vector of `G_B(t)` is supported on the
databases represented by a forest with at most `t` records. -/
theorem goodSpace_supportedOn_shape (B : Finset (Pt n)) {t : ℕ}
    {v : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hv : v ∈ goodSpace ℓ B t) :
    SupportedOn (fun I => ∃ (k : ℕ) (H : AbsForest n k), H.records ≤ t ∧ ShapeOf ℓ H I) v := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    intro I hI
    rw [goodVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun ϕ _ => ?_
    split_ifs with h
    · exact absurd ⟨D.m, D.H, hD, ϕ, valid_of_goodAsg h.1, h.2⟩ hI
    · rfl
  | zero =>
    intro I _
    rfl
  | add x y _ _ hx hy =>
    intro I hI
    rw [PiLp.add_apply, hx I hI, hy I hI, add_zero]
  | smul a x _ hx =>
    intro I hI
    rw [PiLp.smul_apply, hx I hI, smul_zero]

/-- **The valid assignments with a given database are at most `|Aut(H)|` many.** -/
theorem card_filter_valid_isDbOf_le (H : AbsForest n m) (I : DbReg (regSize n ℓ)) :
    (Finset.univ.filter fun ϕ : Fin m → Pt n => Valid ℓ H ϕ ∧ IsDbOf H ϕ I).card ≤
      (aut H).card := by
  set S := Finset.univ.filter fun ϕ : Fin m → Pt n => Valid ℓ H ϕ ∧ IsDbOf H ϕ I
  rcases S.eq_empty_or_nonempty with hS | ⟨ϕ₀, hϕ₀⟩
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨hv₀, hI₀⟩ := (Finset.mem_filter.mp hϕ₀).2
  calc S.card ≤ ((aut H).image fun γ : Equiv.Perm (Fin m) => ϕ₀ ∘ ⇑γ).card := by
        refine Finset.card_le_card fun ϕ hϕ => ?_
        obtain ⟨hvϕ, hIϕ⟩ := (Finset.mem_filter.mp hϕ).2
        obtain ⟨γ, hγ, hγϕ⟩ := (isDbOf_iff_isIso hv₀ hvϕ hI₀).mp hIϕ
        refine Finset.mem_image.mpr ⟨γ.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsIso.symm hγ⟩, ?_⟩
        funext u
        simp only [Function.comp_apply]
        rw [← hγϕ, Equiv.apply_symm_apply]
    _ ≤ (aut H).card := Finset.card_image_le

/-- The composition of isomorphisms of abstract forests is an isomorphism. -/
theorem IsIso.trans {H : AbsForest n m} {H' : AbsForest n m'} {H'' : AbsForest n m''}
    {γ : Fin m ≃ Fin m'} {δ : Fin m' ≃ Fin m''} (hγ : IsIso H H' γ) (hδ : IsIso H' H'' δ) :
    IsIso H H'' (γ.trans δ) := by
  refine ⟨fun u α => ?_, fun u => ?_⟩
  · rw [Equiv.trans_apply, hδ.1, hγ.1, Option.map_map]
    rfl
  · rw [Equiv.trans_apply, hδ.2, hγ.2]

/-- An isomorphism maps the neighbor of `u` along `α` to the neighbor of `γ u`. -/
private theorem transfer_nb_iff {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (u v : Fin m) (α : Color) :
    H'.nb (γ u) α = some (γ v) ↔ H.nb u α = some v := by
  rw [hγ.1 u α, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rwa [γ.injective hwv] at hw
  · intro h
    exact ⟨v, h, rfl⟩

/-- Reachability is transported along a bijection that transports adjacency. -/
private theorem transfer_reachable_iff {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    (γ : Fin m ≃ Fin m') (h : ∀ u v, G'.Adj (γ u) (γ v) ↔ G.Adj u v) (u v : Fin m) :
    G'.Reachable (γ u) (γ v) ↔ G.Reachable u v := by
  let e : G ≃g G' := ⟨γ, fun {a b} => h a b⟩
  exact e.reachable_iff (u := u) (v := v)

/-- An isomorphism is an isomorphism of the underlying graphs. -/
private theorem transfer_graph_adj_iff {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (u v : Fin m) :
    H'.graph.Adj (γ u) (γ v) ↔ H.graph.Adj u v := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, ne_eq, γ.injective.eq_iff,
    transfer_nb_iff hγ]

/-- An isomorphism maps components to components. -/
theorem mem_comp_iff_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (u v : Fin m) : γ v ∈ H'.comp (γ u) ↔ v ∈ H.comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact transfer_reachable_iff γ (transfer_graph_adj_iff hγ) u v

/-- Pulling the assignment back along an isomorphism transports the tree graph. -/
private theorem transfer_treeGraph_adj {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (u v : Fin m) :
    (treeGraph H' ϕ).Adj (γ u) (γ v) ↔ (treeGraph H (ϕ ∘ γ)).Adj u v := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, γ.injective.eq_iff, transfer_nb_iff hγ,
    Function.comp_apply]

/-- **Tree components along an isomorphism**: `C_u(ϕ ∘ γ) = γ⁻¹ C_{γ u}(ϕ)`. -/
theorem mem_treeComp_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (u v : Fin m) :
    v ∈ treeComp H (ϕ ∘ γ) u ↔ γ v ∈ treeComp H' ϕ (γ u) := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (transfer_reachable_iff γ (transfer_treeGraph_adj hγ ϕ) u v).symm

/-- **Fixed sets along an isomorphism**: `S_u(ϕ ∘ γ) = γ⁻¹ S_{γ u}(ϕ)`. -/
theorem mem_fixSet_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (u v : Fin m) :
    v ∈ fixSet H (ϕ ∘ γ) u ↔ γ v ∈ fixSet H' ϕ (γ u) := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_treeComp_comp_of_isIso' hγ]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨w, hw, hwv⟩
    exact ⟨γ w, hw, (transfer_graph_adj_iff hγ w v).mpr hwv⟩
  · rintro ⟨w, hw, hwv⟩
    refine ⟨γ.symm w, ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rw [← transfer_graph_adj_iff hγ, Equiv.apply_symm_apply]
      exact hwv

/-- **Fixed data along an isomorphism**: `W_u(ϕ ∘ γ)` is a fixed function of `W_{γ u}(ϕ)`. -/
theorem fixedData_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (u : Fin m) :
    fixedData H (ϕ ∘ γ) u = ((fixedData H' ϕ (γ u)).1.map γ.symm.toEmbedding,
      fun v => (fixedData H' ϕ (γ u)).2 (γ v)) := by
  simp only [fixedData, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext v
    rw [Finset.mem_map_equiv, Equiv.symm_symm, mem_treeComp_comp_of_isIso' hγ]
  · funext v
    simp only [mem_fixSet_comp_of_isIso' hγ, Function.comp_apply]

/-- **The outside along an isomorphism**: `out_c(ϕ ∘ γ) = out_{γ c}(ϕ) ∘ γ`. -/
theorem outside_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (c : Fin m) :
    outside H c (ϕ ∘ γ) = fun v => outside H' (γ c) ϕ (γ v) := by
  funext v
  simp only [outside, mem_comp_iff_of_isIso hγ, Function.comp_apply]

/-- Isomorphisms transport `FixedFun`: if `g` is a function of `W_u` and `out_c` in `H`, then
`ϕ ↦ g (ϕ ∘ γ)` is a function of `W_{γ u}` and `out_{γ c}` in `H'`. -/
theorem FixedFun.comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) {c u : Fin m}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H c u g) :
    FixedFun H' (γ c) (γ u) (fun ϕ => g (ϕ ∘ γ)) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨fun w o => h (w.1.map γ.symm.toEmbedding, fun v => w.2 (γ v)) (fun v => o (γ v)),
    fun ϕ => ?_⟩
  dsimp only
  rw [hh, fixedData_comp_of_isIso' hγ, outside_comp_of_isIso' hγ]

/-- The transported boundary pattern on a component: `γ F ∩ U_{γ c} = γ (F ∩ U_c)`. -/
private theorem transfer_mem_inter_iff {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (F : Finset (Fin m)) (c : Fin m) (w : Fin m') :
    w ∈ F.map γ.toEmbedding ∩ H'.comp (γ c) ↔ γ.symm w ∈ F ∩ H.comp c := by
  rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_map_equiv,
    ← mem_comp_iff_of_isIso hγ c (γ.symm w), Equiv.apply_symm_apply]

/-- On a set of vertices lying in one tree component, the anchor does not matter. -/
private theorem transfer_subset_treeComp_iff {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {A : Finset (Fin m)} {a b : Fin m} (ha : a ∈ A) (hb : b ∈ A) :
    A ⊆ treeComp H ϕ a ↔ A ⊆ treeComp H ϕ b := by
  have key : ∀ a b, a ∈ A → b ∈ A → A ⊆ treeComp H ϕ a → A ⊆ treeComp H ϕ b := by
    intro a b _ hb hA
    rw [treeComp_eq_of_mem (hA hb)]
    exact hA
  exact ⟨key a b ha hb, key b a hb ha⟩

/-- **Isomorphisms transport the coefficient space of a component**: for `γ : H ≅ H'`,
`ϕ ↦ f (ϕ ∘ γ)` lies in the coefficient space of `γ c` in `H'` for the pattern `γ F`. -/
theorem compCoef_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) {F : Finset (Fin m)} {c : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    (fun ϕ => f (ϕ ∘ γ)) ∈ compCoef H' (F.map γ.toEmbedding) (γ c) X := by
  have hiff : (F.map γ.toEmbedding ∩ H'.comp (γ c)).Nonempty ↔ (F ∩ H.comp c).Nonempty := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨γ.symm w, (transfer_mem_inter_iff hγ F c w).mp hw⟩
    · rintro ⟨v, hv⟩
      refine ⟨γ v, (transfer_mem_inter_iff hγ F c (γ v)).mpr ?_⟩
      rwa [Equiv.symm_apply_apply]
  by_cases hne : (F ∩ H.comp c).Nonempty
  · have hne' := hiff.mpr hne
    obtain ⟨g, ⟨h, hh⟩, hfg⟩ := (mem_compCoef_of_nonempty hne).mp hf
    set d := (F ∩ H.comp c).min' hne with hd_def
    set d' := (F.map γ.toEmbedding ∩ H'.comp (γ c)).min' hne' with hd'_def
    have hd : γ d ∈ F.map γ.toEmbedding ∩ H'.comp (γ c) := by
      rw [transfer_mem_inter_iff hγ, Equiv.symm_apply_apply]
      exact Finset.min'_mem _ hne
    have hd' : d' ∈ F.map γ.toEmbedding ∩ H'.comp (γ c) := Finset.min'_mem _ hne'
    refine (mem_compCoef_of_nonempty hne').mpr
      ⟨fun ϕ => h ((fixedData H' ϕ d').1.map γ.symm.toEmbedding,
          fun v => (fixedData H' ϕ d').2 (γ v)) (fun v => outside H' (γ c) ϕ (γ v)),
       ⟨fun w o => h (w.1.map γ.symm.toEmbedding, fun v => w.2 (γ v)) (fun v => o (γ v)),
        fun _ => rfl⟩, fun ϕ => ?_⟩
    have hev : F ∩ H.comp c ⊆ treeComp H (ϕ ∘ γ) d ↔
        F.map γ.toEmbedding ∩ H'.comp (γ c) ⊆ treeComp H' ϕ d' := by
      rw [← transfer_subset_treeComp_iff hd hd']
      constructor
      · intro hA w hw
        have := hA ((transfer_mem_inter_iff hγ F c w).mp hw)
        rwa [mem_treeComp_comp_of_isIso' hγ, Equiv.apply_symm_apply] at this
      · intro hA v hv
        rw [mem_treeComp_comp_of_isIso' hγ]
        refine hA ((transfer_mem_inter_iff hγ F c (γ v)).mpr ?_)
        rwa [Equiv.symm_apply_apply]
    simp only [hfg (ϕ ∘ γ)]
    by_cases hE : F.map γ.toEmbedding ∩ H'.comp (γ c) ⊆ treeComp H' ϕ d'
    · rw [ite_eq_left (hev.mpr hE), ite_eq_left hE, hh, fixedData_comp_of_isIso' hγ,
        outside_comp_of_isIso' hγ, fixedData_eq_of_mem (hE hd)]
    · rw [ite_eq_right (mt hev.mp hE), ite_eq_right hE]
  · have hne' : ¬ (F.map γ.toEmbedding ∩ H'.comp (γ c)).Nonempty := mt hiff.mp hne
    obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hne).mp hf
    refine (mem_compCoef_of_not_nonempty hne').mpr
      ⟨fun u ϕ => g (γ.symm u) (ϕ ∘ γ), fun u => ?_, fun ϕ => ?_⟩
    · have := FixedFun.comp_of_isIso' hγ (hg (γ.symm u))
      rwa [Equiv.apply_symm_apply] at this
    · rw [hfg (ϕ ∘ γ)]
      refine Finset.sum_equiv γ (fun v => (mem_comp_iff_of_isIso hγ c v).symm) fun v _ => ?_
      dsimp only
      rw [Equiv.symm_apply_apply]

/-- The boundary set along an isomorphism: `bdSet B (ϕ ∘ γ) = F ↔ bdSet B ϕ = γ F`. -/
private theorem transfer_bdSet_iff (B : Finset (Pt n)) (F : Finset (Fin m))
    (γ : Fin m ≃ Fin m') (ϕ : Fin m' → Pt n) :
    bdSet B (ϕ ∘ γ) = F ↔ bdSet B ϕ = F.map γ.toEmbedding := by
  constructor
  · intro h
    ext v
    have hv := Finset.ext_iff.mp h (γ.symm v)
    simpa [bdSet, Function.comp_def] using hv
  · intro h
    ext u
    have hu := Finset.ext_iff.mp h (γ u)
    simpa [bdSet, Function.comp_def] using hu

/-- **The conditional distribution along an isomorphism**: `μ^H_F(ϕ ∘ γ) = μ^{H'}_{γ F}(ϕ)` for
`γ : H ≅ H'`. -/
theorem condDist_comp_of_isIso' {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m' → Pt n) :
    condDist ℓ H B F (ϕ ∘ γ) = condDist ℓ H' B (F.map γ.toEmbedding) ϕ := by
  have hterm : ∀ ψ : Fin m' → Pt n,
      (if bdSet B (ψ ∘ γ) = F then refWeight ℓ H (ψ ∘ γ) else 0) =
        if bdSet B ψ = F.map γ.toEmbedding then refWeight ℓ H' ψ else 0 := by
    intro ψ
    exact if_congr (transfer_bdSet_iff B F γ ψ) (refWeight_iso hγ ψ).symm rfl
  unfold condDist
  rw [hterm]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr γ (Equiv.refl (Pt n))) _ _ fun ψ => ?_
  have hψ : (Equiv.arrowCongr γ (Equiv.refl (Pt n)) ψ) ∘ γ = ψ := by
    funext u
    simp [Equiv.arrowCongr_apply]
  rw [← hterm, hψ]

/-- **Isomorphisms transport the coefficient spaces** [WT26, proof of Observation 4.2]: for
`γ : H ≅ H'`, `ξ ↦ ξ(· ∘ γ)` maps the coefficient vectors of `H` for the boundary pattern `F` to
those of `H'` for `γ(F)`. -/
theorem rename_mem_coefSub_of_isIso {H : AbsForest n m} {H' : AbsForest n m'}
    {γ : Fin m ≃ Fin m'} (hγ : IsIso H H' γ) (B : Finset (Pt n)) (F : Finset (Fin m))
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ coefSub ℓ H B F X) :
    (WithLp.toLp 2 fun p : (Fin m' → Pt n) × X => ξ (p.1 ∘ γ, p.2)) ∈
      coefSub ℓ H' B (F.map γ.toEmbedding) X := by
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hξ
  refine Submodule.mem_map.mpr ⟨fun ϕ => f (ϕ ∘ γ), ?_, ?_⟩
  · refine Submodule.mem_iInf _ |>.mpr fun c => ?_
    have := compCoef_comp_of_isIso' hγ (Submodule.mem_iInf _ |>.mp hf (γ.symm c))
    rwa [Equiv.apply_symm_apply] at this
  · ext p
    simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, condDist_comp_of_isIso' hγ]

/-- Validity along an isomorphism: `ϕ ∘ γ` is valid for `H` iff `ϕ` is valid for `H'`. -/
theorem valid_comp_iff_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) : Valid ℓ H (ϕ ∘ γ) ↔ Valid ℓ H' ϕ := by
  unfold Valid
  rw [← refWeight_iso hγ, γ.injective_comp]

/-- Databases along an isomorphism: `I_{ϕ ∘ γ}(H) = I_ϕ(H')`. -/
theorem isDbOf_comp_iff_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (ϕ : Fin m' → Pt n) (I : DbReg (regSize n ℓ)) :
    IsDbOf H (ϕ ∘ γ) I ↔ IsDbOf H' ϕ I :=
  ⟨fun h => isDbOf_of_isIso hγ (fun _ => rfl) h,
    fun h => isDbOf_of_isIso (IsIso.symm hγ) (fun u => by simp) h⟩

/-- **`dbMap` along an isomorphism**: for `γ : H ≅ H'`, the coefficient vector `ξ(· ∘ γ)` of `H'`
gives the same databases as `ξ` for `H`. -/
theorem dbMap_rename_of_isIso {H : AbsForest n m} {H' : AbsForest n m'} {γ : Fin m ≃ Fin m'}
    (hγ : IsIso H H' γ) (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    dbMap ℓ H' X (WithLp.toLp 2 fun p : (Fin m' → Pt n) × X => ξ (p.1 ∘ γ, p.2)) =
      dbMap ℓ H X ξ := by
  ext ⟨x, I⟩
  rw [dbMap_apply_eq_sum, dbMap_apply_eq_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr γ.symm (Equiv.refl (Pt n))) _ _ fun ϕ => ?_
  have hϕ : Equiv.arrowCongr γ.symm (Equiv.refl (Pt n)) ϕ = ϕ ∘ γ := by
    funext u
    simp [Equiv.arrowCongr_apply]
  rw [hϕ, valid_comp_iff_of_isIso hγ, isDbOf_comp_iff_of_isIso hγ]

/-- `dbMap` ignores the non-injective assignments: `dbMap ∘ Π^{inj} = dbMap`. -/
theorem dbMap_injProj (H : AbsForest n m) (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    dbMap ℓ H X (injProj n m X ζ) = dbMap ℓ H X ζ := by
  ext ⟨x, I⟩
  rw [dbMap_apply_eq_sum, dbMap_apply_eq_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases h : Valid ℓ H ϕ ∧ IsDbOf H ϕ I
  · rw [ite_eq_left h, ite_eq_left h]
    exact ite_eq_left h.1.2
  · rw [ite_eq_right h, ite_eq_right h]

/-- **Support of coefficient vectors**: a vector of `coefSub ℓ H B F X` vanishes off the
assignments with boundary set `F` and positive reference weight. -/
theorem coefSub_apply_ne_zero {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ coefSub ℓ H B F X)
    {ϕ : Fin m → Pt n} {x : X} (h : ξ (ϕ, x) ≠ 0) : bdSet B ϕ = F ∧ 0 < refWeight ℓ H ϕ := by
  obtain ⟨f, _, rfl⟩ := Submodule.mem_map.mp hξ
  have hμ : condDist ℓ H B F ϕ ≠ 0 := by
    intro h0
    apply h
    simp [weightMap, h0]
  by_cases hbd : bdSet B ϕ = F
  · refine ⟨hbd, lt_of_le_of_ne (Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _)
      fun hw => hμ ?_⟩
    simp [condDist, hbd, ← hw]
  · exact absurd (by simp [condDist, hbd]) hμ

/-- The vectors `dbMap_H ξ` live on the databases represented by `H`. -/
theorem diagProj_shapeOf_dbMap (H : AbsForest n m) (ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) (dbMap ℓ H X ξ) =
      dbMap ℓ H X ξ := by
  ext ⟨x, I⟩
  rw [diagProj_apply]
  split_ifs with h
  · rfl
  · rw [dbMap_apply_eq_sum]
    exact (Finset.sum_eq_zero fun ϕ _ => ite_eq_right fun hϕ => absurd ⟨ϕ, hϕ.1, hϕ.2⟩ h).symm

/-- **Disjoint shapes**: the vectors `dbMap_{H'} ξ` vanish on the databases of a forest `H` not
isomorphic to `H'`. -/
theorem diagProj_shapeOf_dbMap_eq_zero {H : AbsForest n m} {H' : AbsForest n m'}
    (h : ∀ γ : Fin m' ≃ Fin m, ¬ IsIso H' H γ) (ξ : EuclideanSpace ℂ ((Fin m' → Pt n) × X)) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) (dbMap ℓ H' X ξ) = 0 := by
  ext ⟨x, I⟩
  rw [diagProj_apply, PiLp.zero_apply]
  split_ifs with hI
  · rw [dbMap_apply_eq_sum]
    refine Finset.sum_eq_zero fun ϕ _ => ite_eq_right fun hϕ => ?_
    obtain ⟨γ, hγ⟩ := exists_isIso_of_shapeOf ⟨ϕ, hϕ.1, hϕ.2⟩ hI
    exact absurd hγ (h γ)
  · rfl

/-- **The part of a good vector on one shape** is a sum of coefficient vectors of `H`:
`Π_{shape H} (G_B(t) ⊗ ℂ^X) ⊆ ⨆_F dbMap_H(coefSub ℓ H B F X)`. -/
theorem diagProj_shapeOf_mem_iSup_coefSub {B : Finset (Pt n)} {t : ℕ} (H : AbsForest n m)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ ∈
      ⨆ F, (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _) := by
  have hle : goodSpaceW X ℓ B t ≤
      (⨆ F, (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _)).comap
        (diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2)).toLinearMap := by
    rw [goodSpaceW_eq_iSup]
    refine iSup_le fun m' => iSup_le fun H' => iSup_le fun _ => iSup_le fun F' => ?_
    rintro _ ⟨ξ', hξ', rfl⟩
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    by_cases hiso : ∃ γ : Fin m' ≃ Fin m, IsIso H' H γ
    · obtain ⟨γ, hγ⟩ := hiso
      rw [← dbMap_rename_of_isIso hγ ξ', diagProj_shapeOf_dbMap]
      exact Submodule.mem_iSup_of_mem (F'.map γ.toEmbedding)
        (Submodule.mem_map_of_mem (rename_mem_coefSub_of_isIso hγ B F' hξ'))
    · rw [diagProj_shapeOf_dbMap_eq_zero fun γ hγ => hiso ⟨γ, hγ⟩]
      exact Submodule.zero_mem _
  exact hle hψ

/-- An element of `⨆_F dbMap_H(coefSub ℓ H B F X)` is `∑_F dbMap_H ζ_F` with
`ζ_F ∈ coefSub ℓ H B F X` (used by both lifting arguments, here and in `Good/BoundaryAdjust`). -/
theorem exists_sum_dbMap_of_mem_iSup {H : AbsForest n m} {B : Finset (Pt n)}
    {v : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hv : v ∈ ⨆ F, (coefSub ℓ H B F X).map (dbMap ℓ H X : _ →ₗ[ℂ] _)) :
    ∃ ζ : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × X),
      (∀ F, ζ F ∈ coefSub ℓ H B F X) ∧ v = ∑ F, dbMap ℓ H X (ζ F) := by
  refine Submodule.iSup_induction _ (motive := fun v => ∃ ζ : Finset (Fin m) →
      EuclideanSpace ℂ ((Fin m → Pt n) × X), (∀ F, ζ F ∈ coefSub ℓ H B F X) ∧
        v = ∑ F, dbMap ℓ H X (ζ F)) hv (fun F₀ w hw => ?_) ?_ fun w₁ w₂ h₁ h₂ => ?_
  · obtain ⟨ξ, hξ, rfl⟩ := hw
    refine ⟨fun F => if F = F₀ then ξ else 0, fun F => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · subst h
        exact hξ
      · exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single F₀]
      · simp
      · intro F _ hF
        simp [hF]
      · simp
  · exact ⟨0, fun F => Submodule.zero_mem _, by simp⟩
  · obtain ⟨ζ₁, hζ₁, rfl⟩ := h₁
    obtain ⟨ζ₂, hζ₂, rfl⟩ := h₂
    exact ⟨ζ₁ + ζ₂, fun F => Submodule.add_mem _ (hζ₁ F) (hζ₂ F),
      by simp [Finset.sum_add_distrib]⟩

/-- Pythagoras for a family of vectors supported on the fibers of a key function: if `v k` vanishes
off `κ⁻¹(k)`, then `‖∑_k v k‖² = ∑_k ‖v k‖²`. -/
theorem norm_sum_sq_of_supportedOn_fiber {Y K : Type*} [Fintype Y] [Fintype K] (κ : Y → K)
    (v : K → EuclideanSpace ℂ Y) (hv : ∀ k y, v k y ≠ 0 → κ y = k) :
    ‖∑ k, v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  have hz : ∀ k y, k ≠ κ y → v k y = 0 := fun k y hk => by
    by_contra h
    exact hk (hv k y h).symm
  have hpt : ∀ y, (∑ k, v k) y = v (κ y) y := by
    intro y
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (κ y)]
    · exact fun k _ hk => hz k y hk
    · simp
  have hpt2 : ∀ y, ∑ k, ‖v k y‖ ^ 2 = ‖v (κ y) y‖ ^ 2 := by
    intro y
    rw [Finset.sum_eq_single (κ y)]
    · intro k _ hk
      rw [hz k y hk, norm_zero, zero_pow two_ne_zero]
    · simp
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [hpt, hpt2]

/-- **Symmetrization over `Aut(H)`** [WT26, proof of Observation 4.2]: a sum of coefficient vectors
`∑_F dbMap_H ζ_F` is also `∑_F dbMap_H η_F` with `η_F ∈ Π^{inj}(coefSub ℓ H B F X)` such that
`η = ∑_F η_F` is `Aut(H)`-invariant and supported on valid assignments, so that
`‖∑_F dbMap_H η_F‖² = |Aut(H)| ∑_F ‖η_F‖²`. -/
theorem exists_aut_symm_coef (H : AbsForest n m) (B : Finset (Pt n))
    {ζ : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hζ : ∀ F, ζ F ∈ coefSub ℓ H B F X) :
    ∃ η : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × X),
      (∀ F, η F ∈ (coefSub ℓ H B F X).map (injProj n m X).toLinearMap) ∧
      ∑ F, dbMap ℓ H X (η F) = ∑ F, dbMap ℓ H X (ζ F) ∧
      ‖∑ F, dbMap ℓ H X (η F)‖ ^ 2 = (aut H).card * ∑ F, ‖η F‖ ^ 2 := by
  have hA1 : (1 : Equiv.Perm (Fin m)) ∈ aut H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u α => by simp, fun u => rfl⟩
  have hA : ((aut H).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, hA1⟩)
  -- the symmetrized coefficient vectors `(1/|Aut|) ∑_γ ζ_{γ⁻¹ F}(· ∘ γ)`
  set sym : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × X) := fun F =>
    ((aut H).card : ℂ)⁻¹ • ∑ γ ∈ aut H, WithLp.toLp 2 fun p : (Fin m → Pt n) × X =>
      ζ (F.map γ.symm.toEmbedding) (p.1 ∘ γ, p.2) with hsym_def
  have hmap : ∀ (γ : Equiv.Perm (Fin m)) (F : Finset (Fin m)),
      (F.map γ.symm.toEmbedding).map γ.toEmbedding = F := by
    intro γ F
    ext v
    simp [Finset.mem_map_equiv]
  have hsym : ∀ F, sym F ∈ coefSub ℓ H B F X := by
    intro F
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ hγ => ?_)
    have := rename_mem_coefSub H hγ B _ (hζ (F.map γ.symm.toEmbedding))
    rwa [hmap] at this
  have hsymapp : ∀ F ϕ x, sym F (ϕ, x) =
      ((aut H).card : ℂ)⁻¹ * ∑ γ ∈ aut H, ζ (F.map γ.symm.toEmbedding) (ϕ ∘ γ, x) := by
    intro F ϕ x
    simp only [hsym_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hsuppF : ∀ F ϕ x, injProj n m X (sym F) (ϕ, x) ≠ 0 → Valid ℓ H ϕ ∧ bdSet B ϕ = F := by
    intro F ϕ x h
    simp only [injProj, diagProj_apply] at h
    split_ifs at h with hinj
    · obtain ⟨hbd, hw⟩ := coefSub_apply_ne_zero (hsym F) h
      exact ⟨⟨hw, hinj⟩, hbd⟩
    · exact absurd rfl h
  refine ⟨fun F => injProj n m X (sym F), fun F => ⟨sym F, hsym F, rfl⟩, ?_, ?_⟩
  · simp only [dbMap_injProj]
    calc ∑ F, dbMap ℓ H X (sym F) = ∑ F : Finset (Fin m), ((aut H).card : ℂ)⁻¹ •
          ∑ γ ∈ aut H, dbMap ℓ H X (ζ (F.map γ.symm.toEmbedding)) := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [hsym_def]
          simp only [map_smul, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun γ hγ =>
            dbMap_rename_of_isIso (Finset.mem_filter.mp hγ).2 _
      _ = ((aut H).card : ℂ)⁻¹ • ∑ γ ∈ aut H, ∑ F : Finset (Fin m),
          dbMap ℓ H X (ζ (F.map γ.symm.toEmbedding)) := by
          rw [← Finset.smul_sum, Finset.sum_comm]
      _ = ((aut H).card : ℂ)⁻¹ • ∑ _γ ∈ aut H, ∑ F, dbMap ℓ H X (ζ F) := by
          congr 1
          exact Finset.sum_congr rfl fun γ _ =>
            Fintype.sum_equiv (Equiv.finsetCongr γ.symm) _ _ fun F => rfl
      _ = ∑ F, dbMap ℓ H X (ζ F) := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hA,
            one_smul]
  · set η := ∑ F, injProj n m X (sym F) with hη_def
    have happ : ∀ ϕ x, η (ϕ, x) = if Function.Injective ϕ then
        ((aut H).card : ℂ)⁻¹ * ∑ γ ∈ aut H, ∑ F, ζ F (ϕ ∘ γ, x) else 0 := by
      intro ϕ x
      rw [hη_def, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [injProj, diagProj_apply, hsymapp]
      split_ifs
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun γ _ =>
          Fintype.sum_equiv (Equiv.finsetCongr γ.symm) _ _ fun F => rfl
      · simp
    have hinv : ∀ δ ∈ aut H, ∀ ϕ x, η (ϕ ∘ δ, x) = η (ϕ, x) := by
      intro δ hδ ϕ x
      have hδ' : IsIso H H δ := (Finset.mem_filter.mp hδ).2
      have hsum : ∑ γ ∈ aut H, ∑ F, ζ F ((ϕ ∘ δ) ∘ γ, x) =
          ∑ γ ∈ aut H, ∑ F, ζ F (ϕ ∘ γ, x) := by
        refine Finset.sum_nbij' (fun γ => δ * γ) (fun γ => δ⁻¹ * γ) (fun γ hγ => ?_)
          (fun γ hγ => ?_) (fun γ _ => inv_mul_cancel_left δ γ)
          (fun γ _ => mul_inv_cancel_left δ γ) (fun γ _ => ?_)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Equiv.Perm.mul_def]
          exact IsIso.trans (Finset.mem_filter.mp hγ).2 hδ'
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
          exact IsIso.trans (Finset.mem_filter.mp hγ).2 (IsIso.symm hδ')
        · simp only [Equiv.Perm.coe_mul, Function.comp_assoc]
      rw [happ, happ, hsum]
      exact if_congr (δ.injective_comp ϕ) rfl rfl
    have hsupp : ∀ p, η p ≠ 0 → Valid ℓ H p.1 := by
      rintro ⟨ϕ, x⟩ h
      rw [hη_def, WithLp.ofLp_sum, Finset.sum_apply] at h
      obtain ⟨F, -, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (hsuppF F ϕ x hF).1
    rw [← map_sum, observation_4_2 H η hsupp hinv, hη_def,
      norm_sum_sq_of_supportedOn_fiber (fun p : (Fin m → Pt n) × X => bdSet B p.1)
        (fun F => injProj n m X (sym F)) fun F p hp => (hsuppF F p.1 p.2 hp).2]

end

/-! From worker TRANSFER. -/

section
variable {n ℓ : ℕ}
variable {m : ℕ} {X : Type} [Fintype X]

theorem dbMap_mem_goodSpaceW (B : Finset (Pt n)) {t : ℕ} (H : AbsForest n m) (ht : H.records ≤ t)
    (F : Finset (Fin m)) {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hξ : ξ ∈ coefSub ℓ H B F X) : dbMap ℓ H X ξ ∈ goodSpaceW X ℓ B t := by
  rw [goodSpaceW_eq_iSup]
  exact Submodule.mem_iSup_of_mem m <| Submodule.mem_iSup_of_mem H <|
    Submodule.mem_iSup_of_mem ht <| Submodule.mem_iSup_of_mem F <|
      Submodule.mem_map_of_mem hξ

theorem norm_dbMap_sq_le (H : AbsForest n m) (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    ‖dbMap ℓ H X ζ‖ ^ 2 ≤ (aut H).card * ‖ζ‖ ^ 2 := by
  have hCS : ∀ x (I : DbReg (regSize n ℓ)),
      ‖dbMap ℓ H X ζ (x, I)‖ ^ 2 ≤ (aut H).card *
        ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ‖ζ (ϕ, x)‖ ^ 2 else 0 := by
    intro x I
    rw [dbMap_apply_eq_sum, ← Finset.sum_filter, ← Finset.sum_filter]
    set S := Finset.univ.filter fun ϕ : Fin m → Pt n => Valid ℓ H ϕ ∧ IsDbOf H ϕ I
    have hcard : (S.card : ℝ) ≤ (aut H).card := by
      exact_mod_cast card_filter_valid_isDbOf_le H I
    calc ‖∑ ϕ ∈ S, ζ (ϕ, x)‖ ^ 2 ≤ (∑ ϕ ∈ S, ‖ζ (ϕ, x)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ S.card * ∑ ϕ ∈ S, ‖ζ (ϕ, x)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (aut H).card * ∑ ϕ ∈ S, ‖ζ (ϕ, x)‖ ^ 2 := by
          gcongr
  have hone : ∀ x ϕ, (∑ I : DbReg (regSize n ℓ),
      if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ‖ζ (ϕ, x)‖ ^ 2 else 0) ≤ ‖ζ (ϕ, x)‖ ^ 2 := by
    intro x ϕ
    by_cases hv : Valid ℓ H ϕ
    · obtain ⟨I₀, hI₀, huniq⟩ := existsUnique_isDbOf (ℓ := ℓ) hv
      rw [Finset.sum_eq_single I₀]
      · simp [hv, hI₀]
      · intro I _ hI
        simp only [hv, true_and, ite_eq_right_iff]
        exact fun h => absurd (huniq I h) hI
      · simp
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ‖dbMap ℓ H X ζ‖ ^ 2 = ∑ x, ∑ I, ‖dbMap ℓ H X ζ (x, I)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    _ ≤ ∑ x, ∑ I : DbReg (regSize n ℓ), (aut H).card *
          ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then ‖ζ (ϕ, x)‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun I _ => hCS x I
    _ ≤ ∑ x, (aut H).card * ∑ ϕ, ‖ζ (ϕ, x)‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϕ _ => hone x ϕ)
          (Nat.cast_nonneg _)
    _ = (aut H).card * ‖ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ),
          Finset.mul_sum]

theorem exists_shape_decomp (B : Finset (Pt n)) {t : ℕ}
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    ∃ (ι : Type) (_ : Fintype ι) (ms : ι → ℕ) (Hs : ∀ i, AbsForest n (ms i)),
      (∀ i, (Hs i).records ≤ t) ∧
      (∀ i j, i ≠ j → ∀ I, ShapeOf ℓ (Hs i) I → ¬ ShapeOf ℓ (Hs j) I) ∧
      ψ = ∑ i, diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) p.2) ψ := by
  -- the databases represented by a forest with at most `t` records, up to isomorphism of shapes
  let s : Setoid {I : DbReg (regSize n ℓ) //
      ∃ (k : ℕ) (H : AbsForest n k), H.records ≤ t ∧ ShapeOf ℓ H I} :=
    { r := fun I J => ∀ (k : ℕ) (H : AbsForest n k), ShapeOf ℓ H I.1 ↔ ShapeOf ℓ H J.1
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h k H => (h k H).symm,
        fun h h' k H => (h k H).trans (h' k H)⟩ }
  choose ms Hs hrec hsh using fun i : Quotient s => i.out.2
  have key : ∀ (i : Quotient s) (J : {I : DbReg (regSize n ℓ) //
      ∃ (k : ℕ) (H : AbsForest n k), H.records ≤ t ∧ ShapeOf ℓ H I}),
      ShapeOf ℓ (Hs i) J.1 ↔ Quotient.mk s J = i := by
    intro i J
    constructor
    · intro h
      rw [← Quotient.out_eq i]
      exact Quotient.sound fun k H => shapeOf_iff_of_shapeOf h (hsh i) H
    · rintro rfl
      have hr : s.r (Quotient.mk s J).out J := Quotient.exact (Quotient.out_eq _)
      exact (hr _ _).mp (hsh _)
  refine ⟨Quotient s, inferInstance, ms, Hs, hrec, fun i j hij I hi hj => ?_, ?_⟩
  · have hI : ∃ (k : ℕ) (H : AbsForest n k), H.records ≤ t ∧ ShapeOf ℓ H I :=
      ⟨ms i, Hs i, hrec i, hi⟩
    exact hij (((key i ⟨I, hI⟩).mp hi).symm.trans ((key j ⟨I, hI⟩).mp hj))
  · ext ⟨x, I⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [diagProj_apply]
    by_cases hI : ∃ (k : ℕ) (H : AbsForest n k), H.records ≤ t ∧ ShapeOf ℓ H I
    · rw [Finset.sum_eq_single (Quotient.mk s ⟨I, hI⟩)]
      · rw [ite_eq_left ((key _ ⟨I, hI⟩).mpr rfl)]
      · intro i _ hi
        exact ite_eq_right fun h => hi ((key i ⟨I, hI⟩).mp h).symm
      · simp
    · have h0 : ψ (x, I) = 0 :=
        goodSpace_supportedOn_shape B (mem_goodSpaceW_iff.mp hψ x) I hI
      simp [h0]

theorem exists_coef_repr (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ (bdPts n ℓ) t)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n)
    (hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n) :
    ∃ f : Finset (Fin m) → (Fin m → Pt n) → EuclideanSpace ℂ X,
      (∀ F, f F ∈ coefS H F X) ∧
      (∀ F, weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F) ∈
        (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ) ∧
      diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ =
        ∑ F, dbMap ℓ H X (injProj n m X (weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F))) ∧
      ((aut H).card : ℝ) * ∑ F, ‖weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F)‖ ^ 2 ≤
        2 * ‖diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ‖ ^ 2 := by
  obtain ⟨ζ, hζ, hψζ⟩ := exists_sum_dbMap_of_mem_iSup (diagProj_shapeOf_mem_iSup_coefSub H hψ)
  obtain ⟨η, hη, hsum, hnorm⟩ := exists_aut_symm_coef H (bdPts n ℓ) hζ
  have hB : IsBdSet n ℓ (bdPts n ℓ) := isBdSet_bdPts (by omega) hℓ2
  choose ξ hξmem hξinj hξnorm _huniq using
    fun F => lemma_4_5_lift hn hℓ2 hℓn hB H hm hm' F (hη F)
  choose f hf hfξ using fun F => Submodule.mem_map.mp (Submodule.mem_inf.mp (hξmem F)).1
  refine ⟨f, hf, fun F => ?_, ?_, ?_⟩
  · rw [hfξ F]
    exact (Submodule.mem_inf.mp (hξmem F)).2
  · simp only [hfξ, hξinj]
    rw [hψζ, hsum]
  · calc ((aut H).card : ℝ) * ∑ F, ‖weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F)‖ ^ 2
        = (aut H).card * ∑ F, ‖ξ F‖ ^ 2 := by simp only [hfξ]
      _ ≤ (aut H).card * ∑ F, 2 * ‖η F‖ ^ 2 := by
          gcongr with F
          exact hξnorm F
      _ = 2 * ((aut H).card * ∑ F, ‖η F‖ ^ 2) := by
          rw [← Finset.mul_sum]
          ring
      _ = 2 * ‖diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ‖ ^ 2 := by
          rw [← hnorm, hsum, ← hψζ]

end

end QuantumQueryProblems.WeldedTrees.Good
