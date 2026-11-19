import QuantumQueryProblems.WeldedTrees.Good.Coefficients
import QuantumQueryProblems.WeldedTrees.Operator

/-!
# Sectors (WT5)

Proof-only tools for WT5 ([WT26, Section 4.2]): the sectors `H₀`, `H₁` and the insertion operator
`J` of the proof of Lemma 4.6; criteria for the norm bounds and sector reductions; databases of
valid assignments, the geometry of permuted edges, pinning outside `V_mid`, constancy of the sector
predicates on good vectors; good-vector transformations (relabelling, adding and removing an
isolated vertex) and the action of the compression on basis states.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ## Shared definitions (proof-only) -/

/-- The view of edge register `b` used by a query from the tail side (`inv = false`: `C_b`) or the
head side (`inv = true`: `C_b⁻¹`). -/
def regView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool) :
    Database (regSize n ℓ (some b)) :=
  if inv then (D (some b)).inverse else D (some b)

/-- The database `D` with the record `e ↦ f` set in the view `inv` of edge register `b`. -/
def setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) : DbReg (regSize n ℓ) :=
  Function.update D (some b)
    (if inv then (((D (some b)).inverse).set e f).inverse else (D (some b)).set e f)

/-- **The edge query of `pC_edge`** on the database `D` for the query `(l, α)`: the instruction
`edgeInstr (L⁻¹(l)) α` (with `L⁻¹(0) = 0`), `none` if `l ∉ Im(L) ∪ {0}`. -/
def edgeQ (D : DbReg (regSize n ℓ)) (l : Label n) (α : Color) : Instr (regSize n ℓ) :=
  match labelInv D l with
  | none => none
  | some v => edgeInstr (ℓ := ℓ) v α

/-- **`H₀`** [WT26, proof of Lemma 4.6] for the query `(l, α)`: the queried edge is permuted and
not recorded. -/
def EdgeAbsent (l : Label n) (α : Color) (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ b inv e, edgeQ D l α = some ⟨some b, inv, e⟩ ∧ (regView D b inv).lookup e = none

/-- **`H₁`** [WT26, proof of Lemma 4.6] for the query `(l, α)`: the queried edge is permuted and
recorded. -/
def EdgePresent (l : Label n) (α : Color) (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ b inv e f, edgeQ D l α = some ⟨some b, inv, e⟩ ∧ (regView D b inv).lookup e = some f

variable {W : Type} [Fintype W] [DecidableEq W]

/-- `H₀` on the algorithm basis: the query of the algorithm register is `(l, α)` and its edge is
permuted and absent. -/
def EdgeAbsentQ (p : QB n W × DbReg (regSize n ℓ)) : Prop :=
  ∃ l α, queryOf p.1 = some (l, α) ∧ EdgeAbsent l α p.2

/-- `H₁` on the algorithm basis. -/
def EdgePresentQ (p : QB n W × DbReg (regSize n ℓ)) : Prop :=
  ∃ l α, queryOf p.1 = some (l, α) ∧ EdgePresent l α p.2

/-- The matrix entry `⟨x', D'| J |x, D⟩` of the insertion operator `J`. -/
def edgeJEntry (x' : QB n W) (D' : DbReg (regSize n ℓ)) (x : QB n W)
    (D : DbReg (regSize n ℓ)) : ℂ :=
  match queryOf x with
  | none => 0
  | some (l, α) =>
    match edgeQ D l α with
    | some ⟨some b, inv, e⟩ =>
      if x' = x ∧ (regView D b inv).lookup e = none ∧
          ∃ f, f ∉ (regView D b inv).image ∧ D' = setView D b inv e f
      then (((Real.sqrt ((edgeSet n ℓ b).card : ℝ))⁻¹ : ℝ) : ℂ) else 0
    | _ => 0

/-- **The insertion operator `J`** [WT26, proof of Lemma 4.6]:
`J|x, I⟩ = s(x_I)^{-1/2} ∑_{I' ∈ A(I)} |x, I'⟩` on `H₀` (`A(I)`: the databases with the queried
edge recorded to a free value, `s(x_I) = |E_b|` for its class `b`), and `0` outside `H₀`. -/
def edgeJ (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin fun q p =>
    edgeJEntry (n := n) (ℓ := ℓ) (W := W) q.1 q.2 p.1 p.2

/-! From worker FRAME. -/

section Frame

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- The compression of one register keeps the algorithm register. -/
private theorem frame_supportedOn_compressReg_fst (j : Reg ℓ) (inv : Bool)
    (x : Fin (regSize n ℓ j)) (x₀ : QB n W)
    {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) φ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀)
      (compressReg (QB n W) j inv x φ) :=
  supportedOn_compressReg _ j inv x _ (fun _ _ e1 _ _ hc => e1 ▸ hc) hφ

/-- **Criterion for the norm bounds**: if every `z ∈ K` is within `c ‖z‖` of `K'` after `T`, then
`‖(1 − P_{K'}) T P_K‖ ≤ c`. -/
theorem norm_sub_comp_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K K' : Submodule ℂ E) (T : E →L[ℂ] E)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ K, ∃ w ∈ K', ‖T z - w‖ ≤ c * ‖z‖) :
    ‖(1 - K'.starProjection) ∘L T ∘L K.starProjection‖ ≤ c := by
  rw [← Submodule.starProjection_orthogonal']
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ψ => ?_
  obtain ⟨w, hw, hle⟩ := h _ (K.starProjection_apply_mem ψ)
  have hw0 : K'ᗮ.starProjection w = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hw
  calc ‖(K'ᗮ.starProjection ∘L T ∘L K.starProjection) ψ‖
      = ‖K'ᗮ.starProjection (T (K.starProjection ψ) - w)‖ := by
        rw [map_sub, hw0, sub_zero]
        rfl
    _ ≤ ‖T (K.starProjection ψ) - w‖ := K'ᗮ.norm_starProjection_apply_le _
    _ ≤ c * ‖K.starProjection ψ‖ := hle
    _ ≤ c * ‖ψ‖ := mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le ψ) hc

/-- **Criterion for the exact statements**: if `T` maps `K` into `K'`, then
`(1 − P_{K'}) T P_K = 0`. -/
theorem sub_comp_starProjection_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K K' : Submodule ℂ E) (T : E →L[ℂ] E)
    (h : ∀ z ∈ K, T z ∈ K') :
    (1 - K'.starProjection) ∘L T ∘L K.starProjection = 0 := by
  ext1 ψ
  have hm : K'.starProjection (T (K.starProjection ψ)) = T (K.starProjection ψ) :=
    Submodule.starProjection_eq_self_iff.mpr (h _ (K.starProjection_apply_mem ψ))
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, hm, sub_self,
    zero_apply]

/-- The norm square of the restriction of `v` to the sector `κ = k`. -/
private theorem frame_norm_sq_diagProj {Y K : Type*} [Fintype Y] (κ : Y → K) (k : K)
    (v : EuclideanSpace ℂ Y) :
    ‖diagProj (fun y => κ y = k) v‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y => κ y = k), ‖v y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diagProj_apply]
  split_ifs <;> simp

/-- **Sector reduction**: if `T` keeps the sectors `κ = k`, both subspaces are invariant under the
sector projections, and the approximation holds sector by sector, then it holds. -/
theorem approx_of_sectors {Y K : Type*} [Fintype Y] (κ : Y → K)
    (S S' : Submodule ℂ (EuclideanSpace ℂ Y)) (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)
    (hS : ∀ k, ∀ ψ ∈ S, diagProj (fun y => κ y = k) ψ ∈ S)
    (hS' : ∀ k, ∀ ψ ∈ S', diagProj (fun y => κ y = k) ψ ∈ S')
    (hT : ∀ k ψ, SupportedOn (fun y => κ y = k) ψ → SupportedOn (fun y => κ y = k) (T ψ))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ∀ ψ ∈ S, SupportedOn (fun y => κ y = k) ψ → ∃ φ ∈ S', ‖T ψ - φ‖ ≤ c * ‖ψ‖) :
    ∀ ψ ∈ S, ∃ φ ∈ S', ‖T ψ - φ‖ ≤ c * ‖ψ‖ := by
  intro ψ hψ
  set P : K → EuclideanSpace ℂ Y → EuclideanSpace ℂ Y := fun k => diagProj (fun y => κ y = k)
    with hP
  have hsupp : ∀ k (v : EuclideanSpace ℂ Y), SupportedOn (fun y => κ y = k) (P k v) :=
    fun k v y hy => by rw [hP, diagProj_apply, ite_eq_right hy]
  choose φ hφS hφ using fun k => h k _ (hS k ψ hψ) (hsupp k ψ)
  set ks := Finset.univ.image κ with hks
  have hmem : ∀ y, κ y ∈ ks := fun y => Finset.mem_image_of_mem κ (Finset.mem_univ y)
  -- the value at `y` of a sum over the sectors is the value of the `κ y` term
  have hsum : ∀ (v : K → EuclideanSpace ℂ Y), (∀ k, SupportedOn (fun y => κ y = k) (v k)) →
      ∀ y, (∑ k ∈ ks, v k) y = v (κ y) y := by
    intro v hv y
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_single_of_mem _ (hmem y) fun k _ hk => hv k y fun e => hk e.symm
  have hψsum : ψ = ∑ k ∈ ks, P k ψ := by
    ext y
    rw [hsum _ (fun k => hsupp k ψ), hP, diagProj_apply, ite_eq_left rfl]
  refine ⟨∑ k ∈ ks, P k (φ k), Submodule.sum_mem _ fun k _ => hS' k _ (hφS k), ?_⟩
  have hTψ : T ψ = ∑ k ∈ ks, T (P k ψ) := by
    conv_lhs => rw [hψsum]
    exact map_sum T _ _
  have hval : ∀ y, (T ψ - ∑ k ∈ ks, P k (φ k)) y = (T (P (κ y) ψ) - φ (κ y)) y := by
    intro y
    rw [PiLp.sub_apply, hTψ, hsum _ (fun k => hT k _ (hsupp k ψ)),
      hsum _ (fun k => hsupp k (φ k)), PiLp.sub_apply, hP, diagProj_apply, ite_eq_left rfl]
  have hsq : ‖T ψ - ∑ k ∈ ks, P k (φ k)‖ ^ 2 ≤ (c * ‖ψ‖) ^ 2 := by
    have hfib : ∀ f : Y → ℝ, ∑ k ∈ ks, ∑ y ∈ Finset.univ.filter (fun y => κ y = k), f y =
        ∑ y, f y := fun f => Finset.sum_fiberwise_of_maps_to (fun y _ => hmem y) f
    calc ‖T ψ - ∑ k ∈ ks, P k (φ k)‖ ^ 2
        = ∑ k ∈ ks, ∑ y ∈ Finset.univ.filter (fun y => κ y = k),
            ‖(T (P k ψ) - φ k) y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← hfib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => ?_
          rw [hval, (Finset.mem_filter.mp hy).2]
      _ ≤ ∑ k ∈ ks, ‖T (P k ψ) - φ k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ ks, (c * ‖P k ψ‖) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hφ k) 2
      _ = (c * ‖ψ‖) ^ 2 := by
          simp only [mul_pow]
          rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq ψ, ← hfib]
          congr 1
          exact Finset.sum_congr rfl fun k _ => frame_norm_sq_diagProj κ k ψ
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hsq

variable {X : Type} [Fintype X]

/-- Projections on the algorithm register keep the good space. -/
theorem diagProj_fst_mem_goodSpaceW (B : Finset (Pt n)) (t : ℕ) (P : X → Prop)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => P p.1) ψ ∈ goodSpaceW X ℓ B t := by
  rw [mem_goodSpaceW_iff] at hψ ⊢
  intro x
  by_cases hx : P x
  · have hs : slice x (diagProj (fun p : X × DbReg (regSize n ℓ) => P p.1) ψ) = slice x ψ := by
      ext I
      change diagProj (fun p : X × DbReg (regSize n ℓ) => P p.1) ψ (x, I) = ψ (x, I)
      rw [diagProj_apply, ite_eq_left hx]
    rw [hs]
    exact hψ x
  · have hs : slice x (diagProj (fun p : X × DbReg (regSize n ℓ) => P p.1) ψ) = 0 := by
      ext I
      change diagProj (fun p : X × DbReg (regSize n ℓ) => P p.1) ψ (x, I) = 0
      rw [diagProj_apply, ite_eq_right hx]
    rw [hs]
    exact Submodule.zero_mem _

/-- A database predicate that is constant on the support of every canonical good vector gives a
projection that keeps the good space. -/
theorem diagProj_mem_goodSpaceW_of_const {B : Finset (Pt n)} {t : ℕ}
    {P : DbReg (regSize n ℓ) → Prop}
    (hP : ∀ (D : Desc n) (ϕ ψ : Fin D.m → Pt n) (I J : DbReg (regSize n ℓ)),
      GoodAsg ℓ B D ϕ → GoodAsg ℓ B D ψ → IsDbOf D.H ϕ I → IsDbOf D.H ψ J → (P I ↔ P J))
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => P p.2) ψ ∈ goodSpaceW X ℓ B t := by
  refine diagProj_mem_goodSpaceW (fun D hD => ?_) hψ
  have hsupp : SupportedOn (fun J => ∃ ϕ, GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ J)
      (goodVec ℓ B D) := by
    intro J hJ
    rw [goodVec_apply_eq_sum]
    refine Finset.sum_eq_zero fun ϕ _ => ?_
    rw [ite_eq_right_iff]
    exact fun h' => absurd ⟨ϕ, h'⟩ hJ
  by_cases hex : ∃ ϕ I, GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I ∧ P I
  · obtain ⟨ϕ, I, hg, hI, hPI⟩ := hex
    rw [diagProj_eq_self_of_supportedOn hsupp
      fun J ⟨ϕ', hg', hJ⟩ => (hP D ϕ ϕ' I J hg hg' hI hJ).mp hPI]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  · rw [diagProj_eq_zero_of_supportedOn hsupp
      fun J ⟨ϕ', hg', hJ⟩ hPJ => hex ⟨ϕ', J, hg', hJ, hPJ⟩]
    exact Submodule.zero_mem _

/-- `pC_edge` keeps the algorithm register. -/
theorem supportedOn_edgeComp_fst (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) (edgeComp n ℓ W ψ) := by
  unfold edgeComp
  refine supportedOn_basisCtrl _ (fun b φ hφ => ?_) hψ
  repeat' split
  all_goals first | exact hφ | exact frame_supportedOn_compressReg_fst _ _ _ x₀ hφ

/-- `pC^{inv}_{lab}` keeps the algorithm register. -/
theorem supportedOn_invLabelComp_fst (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) (invLabelComp n ℓ W ψ) := by
  unfold invLabelComp
  refine supportedOn_basisCtrl _ (fun b φ hφ => ?_) hψ
  repeat' split
  all_goals first | exact hφ | exact frame_supportedOn_compressReg_fst _ _ _ x₀ hφ

/-- `pC^{for}_{lab}` keeps the algorithm register. -/
theorem supportedOn_forLabelComp_fst (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) (forLabelComp n ℓ W ψ) := by
  unfold forLabelComp
  refine supportedOn_basisCtrl _ (fun b φ hφ => ?_) hψ
  repeat' split
  all_goals first | exact hφ | exact frame_supportedOn_compressReg_fst _ _ _ x₀ hφ

end Frame

/-! From worker SECTOR. -/

section
variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]
variable {m : ℕ}

/-- The label register of `I_ϕ` at a placed vertex. -/
theorem label_lookup_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (u : Fin m) :
    (I none).lookup (ϕ u) = H.lab u := by
  cases hl : H.lab u with
  | some y =>
    rw [Database.lookup_eq_some, hI.1]
    exact mem_labRecs_iff.2 ⟨u, rfl, hl⟩
  | none =>
    rw [Option.eq_none_iff_forall_ne_some]
    intro y hy
    rw [Database.lookup_eq_some, hI.1] at hy
    obtain ⟨u', hu', hy'⟩ := mem_labRecs_iff.1 hy
    rw [hϕ hu'] at hy'
    rw [hl] at hy'
    cases hy'

/-- The label register of `I_ϕ` is undefined away from the placed vertices. -/
theorem label_lookup_eq_none_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {x : Pt n} (hx : ∀ u, ϕ u ≠ x) :
    (I none).lookup x = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro y hy
  rw [Database.lookup_eq_some, hI.1] at hy
  obtain ⟨u, hu, -⟩ := mem_labRecs_iff.1 hy
  exact hx u hu

/-- The inverse label register of `I_ϕ` at a label of `H`. -/
theorem label_inverse_lookup_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m} {p : Pt n}
    (hu : H.lab u = some p) : (I none).inverse.lookup p = some (ϕ u) := by
  rw [Database.lookup_eq_some, Database.mem_inverse, hI.1]
  exact mem_labRecs_iff.2 ⟨u, rfl, hu⟩

/-- The inverse label register of `I_ϕ` at a label outside `Im(λ_H)`. -/
theorem label_inverse_lookup_eq_none_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {p : Pt n} (hp : ∀ u, H.lab u ≠ some p) :
    (I none).inverse.lookup p = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro y hy
  rw [Database.lookup_eq_some, Database.mem_inverse, hI.1] at hy
  obtain ⟨u, -, hu⟩ := mem_labRecs_iff.1 hy
  exact hp u hu

/-- The edge record of `I_ϕ` at the `α`-slot of a vertex without an `α`-edge is missing. -/
theorem edge_lookup_eq_none_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m} {α : Color}
    {b : EdgeClass ℓ} {s : Bool} {e : Fin (regSize n ℓ (some b))}
    (hs : slot (ℓ := ℓ) (ϕ u) α = some ⟨b, s, e⟩) (hu : H.nb u α = none) :
    (regView I b s).lookup e = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro f hf
  cases s with
  | false =>
    rw [regView, ite_eq_right Bool.false_ne_true, Database.lookup_eq_some, hI.2 b] at hf
    obtain ⟨u', v', α', huv, hu', -⟩ := mem_edgeRecs_iff.1 hf
    obtain ⟨hx, rfl⟩ := slot_inj hu' hs
    rw [hϕ.2 hx, hu] at huv
    cases huv
  | true =>
    rw [regView, ite_eq_left rfl, Database.lookup_eq_some, Database.mem_inverse, hI.2 b] at hf
    obtain ⟨u', v', α', huv, -, hv'⟩ := mem_edgeRecs_iff.1 hf
    obtain ⟨hx, rfl⟩ := slot_inj hv' hs
    have h1 := H.nb_symm _ _ _ huv
    rw [hϕ.2 hx, hu] at h1
    cases h1

/-- The edge record of `I_ϕ` at the `α`-slot of a vertex with an `α`-edge is that edge. -/
theorem edge_lookup_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u y : Fin m} {α : Color}
    {b : EdgeClass ℓ} {s : Bool} {e : Fin (regSize n ℓ (some b))}
    (hs : slot (ℓ := ℓ) (ϕ u) α = some ⟨b, s, e⟩) (hu : H.nb u α = some y) :
    ∃ f, slot (ℓ := ℓ) (ϕ y) α = some ⟨b, !s, f⟩ ∧ (regView I b s).lookup e = some f := by
  obtain ⟨b', s', e', f, hu', hy⟩ := exists_slot_of_valid hϕ hu
  rw [hs] at hu'
  injection hu' with h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
  refine ⟨f, hy, ?_⟩
  cases s with
  | false =>
    rw [regView, ite_eq_right Bool.false_ne_true, Database.lookup_eq_some, hI.2 b]
    exact mem_edgeRecs_iff.2 ⟨u, y, α, hu, hs, hy⟩
  | true =>
    rw [regView, ite_eq_left rfl, Database.lookup_eq_some, Database.mem_inverse, hI.2 b]
    exact mem_edgeRecs_iff.2 ⟨y, u, α, H.nb_symm _ _ _ hu, hy, hs⟩

/-- The edge instruction at a point is its slot. -/
theorem edgeInstr_labelOfPt (x : Pt n) (α : Color) :
    edgeInstr (ℓ := ℓ) (labelOfPt x) α =
      (slot (ℓ := ℓ) x α).map fun s => ⟨some s.1, s.2.1, s.2.2⟩ := by
  unfold edgeInstr slot ptVert
  rcases labelSV? (labelOfPt x) with _ | v
  · rfl
  · dsimp only
    rcases edgeAt v α with _ | ⟨t, isHead⟩
    · rfl
    · dsimp only
      rcases edgeClassAt (ℓ := ℓ) t α with _ | b
      · rfl
      · dsimp only
        split_ifs <;> rfl

/-- Away from permuted edges, the partial neighbor map does not read the supplied edge values. -/
theorem nbVia_congr_of_edgeInstr_eq_none {v : Label n} {α : Color}
    (h : edgeInstr (ℓ := ℓ) v α = none)
    (look look' : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b)))) :
    nbVia look v α = nbVia look' v α := by
  revert h
  unfold edgeInstr nbVia
  rcases labelSV? v with _ | s
  · intro _
    rfl
  · dsimp only
    rcases edgeAt s α with _ | ⟨t, isHead⟩
    · intro _
      rfl
    · dsimp only
      rcases edgeClassAt (ℓ := ℓ) t α with _ | b
      · intro _
        rfl
      · dsimp only
        by_cases ht : t ∈ edgeSet n ℓ b
        · simp only [ht, ↓reduceDIte]
          intro h
          cases h
        · intro _
          simp only [ht, ↓reduceDIte]

/-- The value of the partial neighbor map away from permuted edges: the vertex itself, or the
other endpoint of an unpermuted template edge. -/
theorem nbVia_of_edgeInstr_eq_none {v w : Label n} {α : Color}
    (h : edgeInstr (ℓ := ℓ) v α = none)
    {look : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b)))} (hw : nbVia look v α = some w) :
    w = v ∨ ∃ s t isHead, labelSV? v = some s ∧ edgeAt s α = some (t, isHead) ∧
      edgeClassAt (ℓ := ℓ) t α = none ∧ w = svLabel (if isHead then t else edgeHead t α) := by
  revert h hw
  unfold edgeInstr nbVia
  rcases hs : labelSV? v with _ | s
  · intro _ hw
    exact Or.inl (Option.some.inj hw).symm
  · dsimp only
    rcases he : edgeAt s α with _ | ⟨t, isHead⟩
    · intro _ hw
      exact Or.inl (Option.some.inj hw).symm
    · dsimp only
      rcases hb : edgeClassAt (ℓ := ℓ) t α with _ | b
      · intro _ hw
        exact Or.inr ⟨s, t, isHead, rfl, he, hb, (Option.some.inj hw).symm⟩
      · dsimp only
        by_cases ht : t ∈ edgeSet n ℓ b
        · simp only [ht, ↓reduceDIte]
          intro h
          cases h
        · simp only [ht, ↓reduceDIte]
          intro _ hw
          exact Or.inl (Option.some.inj hw).symm

/-- `Nb_C` of `I_ϕ` along a recorded edge. -/
theorem nbC_of_isDbOf_some {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u y : Fin m} {α : Color}
    (h : H.nb u α = some y) : nbC I (labelOfPt (ϕ u)) α = some (labelOfPt (ϕ y)) := by
  obtain ⟨b, s, e, -, hs, -⟩ := exists_slot_of_valid hϕ h
  obtain ⟨f, hy, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs h
  have hi : edgeInstr (ℓ := ℓ) (labelOfPt (ϕ u)) α = some ⟨some b, s, e⟩ := by
    rw [edgeInstr_labelOfPt, hs]
    rfl
  rw [nbC, nbVia_of_edgeInstr hi]
  change ((regView I b s).lookup e).map _ = _
  rw [hf, Option.map_some, Option.some.injEq]
  obtain ⟨w, t, hw, het, -, ht, rfl⟩ := slot_eq_some_iff_edgeAt.1 hy
  rw [Equiv.apply_symm_apply, ← svLabel_of_labelSV? hw]
  cases s with
  | false =>
    rcases edgeAt_spec het with ⟨h1, -⟩ | ⟨-, h2⟩
    · cases h1
    · exact congrArg svLabel h2
  | true =>
    rcases edgeAt_spec het with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact congrArg svLabel h1
    · cases h2

/-- `Nb_C` of `I_ϕ` along a permuted edge that is not recorded. -/
theorem nbC_of_isDbOf_none {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m} {α : Color}
    (h : H.nb u α = none) (hs : slot (ℓ := ℓ) (ϕ u) α ≠ none) :
    nbC I (labelOfPt (ϕ u)) α = none := by
  obtain ⟨⟨b, s, e⟩, hs'⟩ := Option.ne_none_iff_exists'.1 hs
  have hi : edgeInstr (ℓ := ℓ) (labelOfPt (ϕ u)) α = some ⟨some b, s, e⟩ := by
    rw [edgeInstr_labelOfPt, hs']
    rfl
  rw [nbC, nbVia_of_edgeInstr hi]
  change ((regView I b s).lookup e).map _ = _
  rw [edge_lookup_eq_none_of_isDbOf hϕ hI hs' h, Option.map_none]

/-- Away from permuted edges, `Nb_C` does not read the databases. -/
theorem nbC_eq_of_slot_eq_none {x : Pt n} {α : Color} (hs : slot (ℓ := ℓ) x α = none)
    (I I' : DbReg (regSize n ℓ)) : nbC I (labelOfPt x) α = nbC I' (labelOfPt x) α := by
  refine nbVia_congr_of_edgeInstr_eq_none ?_ _ _
  rw [edgeInstr_labelOfPt, hs, Option.map_none]

/-- The tails of the edges of a permuted class lie in the middle columns `[n − ℓ, n + ℓ]`. -/
private theorem sector_col_of_mem_edgeSet (hℓ : ℓ ≤ n) {t : SVert n} {b : EdgeClass ℓ}
    (ht : t ∈ edgeSet n ℓ b) : n - ℓ ≤ t.col ∧ t.col ≤ n + ℓ := by
  rcases b with ⟨k, α'⟩ | α'
  · have hmem : ¬ t.IsRoot ∧ t.col = n - ℓ + k ∧ t.parentColor = α' := by
      simpa [edgeSet] using ht
    have hk := k.isLt
    omega
  · have hmem : t.InT1 ∧ t.IsLeaf ∧ t.parentColor ≠ α' := by simpa [edgeSet] using ht
    have := (SVert.col_leaf hmem.2.1).1 hmem.1
    omega

/-- The structural vertex of the label `0` is the entrance. -/
private theorem sector_eq_entrance {s : SVert n} (hs : labelSV? (0 : Label n) = some s) :
    s = SVert.entrance := by
  unfold labelSV? at hs
  split_ifs at hs
  cases hs
  rfl

/-- The entrance is in `T₁`. -/
private theorem sector_entrance_inT1 : (SVert.entrance : SVert n).InT1 := by
  simp only [SVert.InT1, SVert.entrance]
  have := one_le_treeSize n
  omega

/-- The partner of the entrance is the exit. -/
private theorem sector_swapSide_entrance : (SVert.entrance : SVert n).swapSide = SVert.exit := by
  apply Fin.ext
  simp only [SVert.swapSide, sector_entrance_inT1, ↓reduceDIte, SVert.exit]
  simp [SVert.entrance]

/-- **No permuted edge at the entrance** (when `ℓ + 2 ≤ n`). -/
theorem edgeInstr_zero_eq_none (hℓ : ℓ + 2 ≤ n) (α : Color) :
    edgeInstr (ℓ := ℓ) (0 : Label n) α = none := by
  unfold edgeInstr
  rcases hs : labelSV? (0 : Label n) with _ | s
  · rfl
  · dsimp only
    rcases he : edgeAt s α with _ | ⟨t, isHead⟩
    · rfl
    · dsimp only
      rcases hb : edgeClassAt (ℓ := ℓ) t α with _ | b
      · rfl
      · dsimp only
        have ht : t ∉ edgeSet n ℓ b := by
          intro ht
          have hcol := sector_col_of_mem_edgeSet (by omega) ht
          obtain rfl := sector_eq_entrance hs
          have h0 := SVert.col_entrance (n := n)
          rcases edgeAt_spec he with ⟨-, rfl⟩ | ⟨-, hh⟩
          · omega
          · unfold edgeHead at hh
            split_ifs at hh
            · cases hp : t.parent? with
              | none =>
                rw [hp, Option.getD_none] at hh
                subst hh
                omega
              | some p =>
                rw [hp, Option.getD_some] at hh
                subst hh
                obtain ⟨h1, h2, -⟩ := SVert.col_parent hp
                have := h2 (h1.1 sector_entrance_inT1)
                omega
            · have htx : t = SVert.exit := by
                rw [← sector_swapSide_entrance, ← hh, SVert.swapSide_swapSide]
              rw [htx, SVert.col_exit] at hcol
              omega
        simp only [ht, ↓reduceDIte]

/-- At the entrance, `Nb_C` does not read the databases. -/
theorem nbC_zero_eq (hn : 16 ≤ n) (hℓn : ℓ ≤ n - 4) (α : Color) (I I' : DbReg (regSize n ℓ)) :
    nbC I 0 α = nbC I' 0 α :=
  nbVia_congr_of_edgeInstr_eq_none (edgeInstr_zero_eq_none (by omega) α) _ _

/-- Every edge at a point of `V_mid` is permuted. -/
theorem slot_ne_none_of_mem_mid (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {x : Pt n}
    (hx : x ∈ regionPts n ℓ \ bdPts n ℓ) (α : Color) : slot (ℓ := ℓ) x α ≠ none := by
  intro hs
  have h1 := sum_kappa_eq_one (ℓ := ℓ) hn hℓ2 hℓn α (Finset.mem_sdiff.1 hx).1
    (Finset.mem_sdiff.1 hx).2
  simp only [kappa_eq_zero_of_slot_eq_none hs, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- The column of a point of `V_mid` lies in `[n − ℓ + 1, n + ℓ − 1]`. -/
private theorem sector_col_of_mem_mid {y : Pt n} {z : SVert n} (hz : ptVert y = some z)
    (hy : y ∈ regionPts n ℓ \ bdPts n ℓ) : n - ℓ + 1 ≤ z.col ∧ z.col + 1 ≤ n + ℓ := by
  simp only [regionPts, bdPts, colPts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_exists,
    not_and] at hy
  obtain ⟨⟨v, hv, h1, h2⟩, h3⟩ := hy
  obtain rfl : v = z := Option.some.inj (hv.symm.trans hz)
  have := h3 v hv
  omega

/-- The far endpoint of an unpermuted template edge at `s` is `s` itself (at a root) or lies
outside the columns `[n − ℓ, n + ℓ]`. -/
private theorem sector_unpermuted_endpoint {s t : SVert n} {isHead : Bool} {α : Color}
    (he : edgeAt s α = some (t, isHead)) (hb : edgeClassAt (ℓ := ℓ) t α = none) :
    (if isHead then t else edgeHead t α) = s ∨
      (if isHead then t else edgeHead t α).col + 1 ≤ n - ℓ ∨
      n + ℓ + 1 ≤ (if isHead then t else edgeHead t α).col := by
  unfold edgeClassAt at hb
  split_ifs at hb with hα
  have htc : t.IsRoot ∨ t.col < n - ℓ ∨ n + ℓ < t.col := by
    unfold tailClass at hb
    split_ifs at hb with hc
    by_cases hr : t.IsRoot
    · exact Or.inl hr
    · right
      by_contra hcon
      exact hc ⟨hr, by omega, by omega⟩
  have hhead : edgeHead t α = (t.parent?).getD t := by
    unfold edgeHead
    rw [ite_eq_left hα]
  have hT := SVert.InT1_iff_col t
  rcases edgeAt_spec he with ⟨rfl, rfl⟩ | ⟨rfl, hh⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hhead]
    cases hp : t.parent? with
    | none => exact Or.inl rfl
    | some p =>
      right
      obtain ⟨-, h2, h3⟩ := SVert.col_parent hp
      have hr := SVert.not_isRoot_of_parent? hp
      rw [Option.getD_some]
      rcases htc with h | h | h
      · exact absurd h hr
      · have := h2 (hT.2 (by omega))
        omega
      · have := h3 (fun h' => by have := hT.1 h'; omega)
        omega
  · simp only [↓reduceIte]
    rw [hhead] at hh
    cases hp : t.parent? with
    | none =>
      rw [hp, Option.getD_none] at hh
      exact Or.inl hh
    | some p =>
      right
      have hr := SVert.not_isRoot_of_parent? hp
      rcases htc with h | h | h
      · exact absurd h hr
      · omega
      · omega

/-- The point of a structural vertex given by its label (for `n ≥ 2`). -/
private theorem sector_ptVert_of_labelOfPt_eq (hn : 2 ≤ n) {y : Pt n} {z : SVert n}
    (h : labelOfPt y = svLabel z) : ptVert y = some z := by
  rw [ptVert, h, labelSV?_svLabel hn]

/-- An unpermuted edge has its other end outside `V_mid`. -/
theorem nbC_not_mem_mid_of_slot_eq_none (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {x : Pt n} {α : Color} (hs : slot (ℓ := ℓ) x α = none) (I : DbReg (regSize n ℓ))
    {w : Label n} (hw : nbC I (labelOfPt x) α = some w) {y : Pt n} (hy : ptOfLabel? w = some y) :
    y ∉ regionPts n ℓ \ bdPts n ℓ := by
  intro hmid
  have hi : edgeInstr (ℓ := ℓ) (labelOfPt x) α = none := by
    rw [edgeInstr_labelOfPt, hs, Option.map_none]
  have hwy : w = labelOfPt y := ptOfLabel_eq_some hy
  have hself : w = labelOfPt x → False := by
    intro h
    obtain rfl : y = x := Fin.succ_injective _ (hwy.symm.trans h)
    exact slot_ne_none_of_mem_mid hn hℓ2 hℓn hmid α hs
  rcases nbVia_of_edgeInstr_eq_none hi hw with h | ⟨s, t, isHead, hsv, het, hb, hz⟩
  · exact hself h
  · have hend := sector_unpermuted_endpoint het hb
    generalize (if isHead then t else edgeHead t α) = z at hz hend
    rcases hend with h | h | h
    · rw [h, svLabel_of_labelSV? hsv] at hz
      exact hself hz
    · have := sector_col_of_mem_mid (sector_ptVert_of_labelOfPt_eq (by omega)
        (hwy.symm.trans hz)) hmid
      omega
    · have := sector_col_of_mem_mid (sector_ptVert_of_labelOfPt_eq (by omega)
        (hwy.symm.trans hz)) hmid
      omega

/-- The neighbors of the entrance are outside `V_mid`. -/
theorem nbC_zero_not_mem_mid (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {α : Color}
    (I : DbReg (regSize n ℓ)) {w : Label n} (hw : nbC I 0 α = some w) {y : Pt n}
    (hy : ptOfLabel? w = some y) : y ∉ regionPts n ℓ \ bdPts n ℓ := by
  intro hmid
  have hi := edgeInstr_zero_eq_none (ℓ := ℓ) (n := n) (by omega) α
  have hwy : w = labelOfPt y := ptOfLabel_eq_some hy
  have hself : w = 0 → False := by
    intro h
    rw [h, ptOfLabel?_zero] at hy
    cases hy
  rcases nbVia_of_edgeInstr_eq_none hi hw with h | ⟨s, t, isHead, hsv, het, hb, hz⟩
  · exact hself h
  · have hend := sector_unpermuted_endpoint het hb
    generalize (if isHead then t else edgeHead t α) = z at hz hend
    rcases hend with h | h | h
    · rw [h, svLabel_of_labelSV? hsv] at hz
      exact hself hz
    · have := sector_col_of_mem_mid (sector_ptVert_of_labelOfPt_eq (by omega)
        (hwy.symm.trans hz)) hmid
      omega
    · have := sector_col_of_mem_mid (sector_ptVert_of_labelOfPt_eq (by omega)
        (hwy.symm.trans hz)) hmid
      omega

/-- **Pinning outside `V_mid`**: a vertex placed outside `V_mid` by a good assignment lies in a
chosen tree component and has the same location under every good assignment. -/
theorem pinned_outside_mid {D : Desc n} {ϕ : Fin D.m → Pt n}
    (hg : GoodAsg ℓ (bdPts n ℓ) D ϕ) (u : Fin D.m) (hout : ϕ u ∉ regionPts n ℓ \ bdPts n ℓ) :
    ∃ r ∈ D.reps, u ∈ treeComp D.H ϕ r ∧
      ∀ ψ, GoodAsg ℓ (bdPts n ℓ) D ψ → ψ u = ϕ u := by
  obtain ⟨r, ⟨hr, hur⟩, -⟩ := D.reps_spec u
  have ht : u ∈ treeComp D.H ϕ r := by
    by_contra hnt
    have hb := hg.2.2.1 r hr u hur.symm hnt
    have hne : u ≠ r := by
      rintro rfl
      exact hnt (mem_treeComp_self _ _ _)
    obtain ⟨p⟩ := hur
    cases p with
    | nil => exact hne rfl
    | cons ha _ =>
      obtain ⟨-, h⟩ := ha
      have hei : ∃ j α, D.H.nb u α = some j := by
        rcases h with ⟨α, h⟩ | ⟨α, h⟩
        · exact ⟨_, α, h⟩
        · exact ⟨_, α, D.H.nb_symm _ _ _ h⟩
      obtain ⟨j, α, he⟩ := hei
      obtain ⟨b, d, i, -, hs, -⟩ := exists_slot_of_valid (valid_of_goodAsg hg) he
      exact hout (Finset.mem_sdiff.mpr ⟨mem_regionPts_of_slot (by rw [hs]; simp), hb⟩)
  refine ⟨r, hr, ht, fun ψ hψ => ?_⟩
  have hfix := (hψ.2.1 r hr).trans (hg.2.1 r hr).symm
  have he : treeComp D.H ψ r = treeComp D.H ϕ r := congrArg Prod.fst hfix
  have hψt : u ∈ treeComp D.H ψ r := by rw [he]; exact ht
  have hh := congrFun (congrArg Prod.snd hfix) u
  simpa only [fixedData, ite_eq_left (treeComp_subset_fixSet _ _ _ ht),
    ite_eq_left (treeComp_subset_fixSet _ _ _ hψt), Option.some.injEq] using hh

/-- Occupancy of a point outside `V_mid` is the same under all good assignments. -/
theorem stable_occupancy {D : Desc n} {ϕ ψ : Fin D.m → Pt n} {w : Pt n}
    (hw : w ∉ regionPts n ℓ \ bdPts n ℓ) (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ)
    (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ) (u : Fin D.m) : ϕ u = w ↔ ψ u = w := by
  have fwd {ξ ζ : Fin D.m → Pt n} (hξ : GoodAsg ℓ (bdPts n ℓ) D ξ)
      (hζ : GoodAsg ℓ (bdPts n ℓ) D ζ) (he : ξ u = w) : ζ u = w := by
    obtain ⟨-, -, -, h⟩ := pinned_outside_mid hξ u (he ▸ hw)
    exact (h ζ hζ).trans he
  exact ⟨fwd hϕ hψ, fwd hψ hϕ⟩

/-- `L⁻¹` of `I_ϕ` at the label of a placed vertex. -/
theorem labelInv_labelOfPt_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m} {p : Pt n}
    (hu : H.lab u = some p) : labelInv I (labelOfPt p) = some (labelOfPt (ϕ u)) := by
  simp only [labelInv, ptOfLabel?_labelOfPt, label_inverse_lookup_of_isDbOf hI hu,
    Option.map_some]

/-- `L⁻¹` of `I_ϕ` at a label outside `Im(λ_H)`. -/
theorem labelInv_labelOfPt_eq_none_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {p : Pt n} (hp : ∀ u, H.lab u ≠ some p) :
    labelInv I (labelOfPt p) = none := by
  simp only [labelInv, ptOfLabel?_labelOfPt, label_inverse_lookup_eq_none_of_isDbOf hI hp,
    Option.map_none]

/-- Whether the queried label is recorded is constant on the support of a good vector. -/
theorem labelInv_eq_none_const {B : Finset (Pt n)} {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (_hϕ : GoodAsg ℓ B D ϕ) (_hψ : GoodAsg ℓ B D ψ) {I J : DbReg (regSize n ℓ)}
    (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) (l : Label n) :
    labelInv I l = none ↔ labelInv J l = none := by
  rcases hl : ptOfLabel? l with _ | p
  · simp only [labelInv, hl]
  · obtain rfl := ptOfLabel_eq_some hl
    by_cases hp : ∃ u, D.H.lab u = some p
    · obtain ⟨u, hu⟩ := hp
      rw [labelInv_labelOfPt_of_isDbOf hI hu, labelInv_labelOfPt_of_isDbOf hJ hu]
      exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
    · have hp' : ∀ u, D.H.lab u ≠ some p := fun u hu => hp ⟨u, hu⟩
      rw [labelInv_labelOfPt_eq_none_of_isDbOf hI hp',
        labelInv_labelOfPt_eq_none_of_isDbOf hJ hp']

/-- The edge query of `I_ϕ` at the label of a placed vertex is the slot of its location. -/
theorem edgeQ_labelOfPt_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m} {p : Pt n} (hu : H.lab u = some p)
    (α : Color) :
    edgeQ I (labelOfPt p) α = (slot (ℓ := ℓ) (ϕ u) α).map fun s => ⟨some s.1, s.2.1, s.2.2⟩ := by
  unfold edgeQ
  rw [labelInv_labelOfPt_of_isDbOf hI hu]
  exact edgeInstr_labelOfPt (ϕ u) α

/-- The edge query of `I_ϕ` at a label outside `Im(λ_H)` is empty. -/
theorem edgeQ_labelOfPt_eq_none_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {p : Pt n} (hp : ∀ u, H.lab u ≠ some p)
    (α : Color) : edgeQ I (labelOfPt p) α = none := by
  unfold edgeQ
  rw [labelInv_labelOfPt_eq_none_of_isDbOf hI hp]

/-- The edge query at the entrance label is empty (when `ℓ + 2 ≤ n`). -/
theorem edgeQ_zero_eq_none (hℓ : ℓ + 2 ≤ n) (I : DbReg (regSize n ℓ)) (α : Color) :
    edgeQ I 0 α = none := by
  have h0 : labelInv I 0 = some 0 := by simp only [labelInv, ptOfLabel?_zero]
  unfold edgeQ
  rw [h0]
  exact edgeInstr_zero_eq_none hℓ α

/-- Decoding a permuted edge query of `I_ϕ`: the queried label is the label of a placed vertex
`u`, and the query is the slot of `ϕ(u)`. -/
private theorem sector_edgeQ_eq_some (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {l : Label n} {α : Color} {b : EdgeClass ℓ}
    {inv : Bool} {e : Fin (regSize n ℓ (some b))} (hq : edgeQ I l α = some ⟨some b, inv, e⟩) :
    ∃ p u, l = labelOfPt p ∧ H.lab u = some p ∧ slot (ℓ := ℓ) (ϕ u) α = some ⟨b, inv, e⟩ := by
  by_cases hl0 : l = 0
  · rw [hl0, edgeQ_zero_eq_none hℓ] at hq
    cases hq
  obtain ⟨p, hl⟩ := exists_ptOfLabel hl0
  obtain rfl := ptOfLabel_eq_some hl
  by_cases hp : ∃ u, H.lab u = some p
  · obtain ⟨u, hu⟩ := hp
    rw [edgeQ_labelOfPt_of_isDbOf hI hu, Option.map_eq_some_iff] at hq
    obtain ⟨⟨b', inv', e'⟩, hs, heq⟩ := hq
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 heq
    obtain rfl := Option.some.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
    exact ⟨p, u, rfl, hu, hs⟩
  · have hp' : ∀ u, H.lab u ≠ some p := fun u hu => hp ⟨u, hu⟩
    rw [edgeQ_labelOfPt_eq_none_of_isDbOf hI hp'] at hq
    cases hq

/-- **`H₀` on `I_ϕ`**: the queried label is the label of a placed vertex `u` without an `α`-edge
whose `α`-edge is permuted. -/
theorem edgeAbsent_iff_of_isDbOf (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (l : Label n)
    (α : Color) :
    EdgeAbsent l α I ↔ ∃ p u, l = labelOfPt p ∧ H.lab u = some p ∧ H.nb u α = none ∧
      slot (ℓ := ℓ) (ϕ u) α ≠ none := by
  constructor
  · rintro ⟨b, inv, e, hq, hlk⟩
    obtain ⟨p, u, rfl, hu, hs⟩ := sector_edgeQ_eq_some hℓ hI hq
    refine ⟨p, u, rfl, hu, ?_, by rw [hs]; exact Option.some_ne_none _⟩
    cases hnb : H.nb u α with
    | none => rfl
    | some y =>
      obtain ⟨f, -, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs hnb
      rw [hf] at hlk
      cases hlk
  · rintro ⟨p, u, rfl, hu, hnb, hs⟩
    obtain ⟨⟨b, s, e⟩, hs'⟩ := Option.ne_none_iff_exists'.1 hs
    refine ⟨b, s, e, ?_, edge_lookup_eq_none_of_isDbOf hϕ hI hs' hnb⟩
    rw [edgeQ_labelOfPt_of_isDbOf hI hu, hs']
    rfl

/-- **`H₁` on `I_ϕ`**: the queried label is the label of a placed vertex with an `α`-edge. -/
theorem edgePresent_iff_of_isDbOf (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (l : Label n)
    (α : Color) :
    EdgePresent l α I ↔ ∃ p u, l = labelOfPt p ∧ H.lab u = some p ∧ H.nb u α ≠ none := by
  constructor
  · rintro ⟨b, inv, e, f, hq, hlk⟩
    obtain ⟨p, u, rfl, hu, hs⟩ := sector_edgeQ_eq_some hℓ hI hq
    refine ⟨p, u, rfl, hu, fun hnb => ?_⟩
    rw [edge_lookup_eq_none_of_isDbOf hϕ hI hs hnb] at hlk
    cases hlk
  · rintro ⟨p, u, rfl, hu, hnb⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hnb
    obtain ⟨b, s, e, -, hs, -⟩ := exists_slot_of_valid hϕ hy
    obtain ⟨f, -, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs hy
    refine ⟨b, s, e, f, ?_, hf⟩
    rw [edgeQ_labelOfPt_of_isDbOf hI hu, hs]
    rfl

/-- `H₀` is constant on the support of a good vector. -/
theorem edgeAbsent_const (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {D : Desc n}
    {ϕ ψ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) (l : Label n)
    (α : Color) : EdgeAbsent l α I ↔ EdgeAbsent l α J := by
  rw [edgeAbsent_iff_of_isDbOf (by omega) (valid_of_goodAsg hϕ) hI,
    edgeAbsent_iff_of_isDbOf (by omega) (valid_of_goodAsg hψ) hJ]
  refine exists_congr fun p => exists_congr fun u => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h1 : ϕ u ∈ regionPts n ℓ \ bdPts n ℓ
  · by_cases h2 : ψ u ∈ regionPts n ℓ \ bdPts n ℓ
    · exact iff_of_true (slot_ne_none_of_mem_mid hn hℓ2 hℓn h1 α)
        (slot_ne_none_of_mem_mid hn hℓ2 hℓn h2 α)
    · obtain ⟨-, -, -, hpin⟩ := pinned_outside_mid hψ u h2
      rw [hpin ϕ hϕ]
  · obtain ⟨-, -, -, hpin⟩ := pinned_outside_mid hϕ u h1
    rw [hpin ψ hψ]

/-- `H₁` is constant on the support of a good vector. -/
theorem edgePresent_const (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {D : Desc n}
    {ϕ ψ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) (l : Label n)
    (α : Color) : EdgePresent l α I ↔ EdgePresent l α J := by
  rw [edgePresent_iff_of_isDbOf (by omega) (valid_of_goodAsg hϕ) hI,
    edgePresent_iff_of_isDbOf (by omega) (valid_of_goodAsg hψ) hJ]

end

/-! From worker GOODOPS. -/

section

/-! ### Graphs embedded along an injective map -/

/-- Adjacency of `fromRel` relations related along an injective map. -/
private theorem goodops_fromRel_adj_iff {V V' : Type*} {r : V → V → Prop} {r' : V' → V' → Prop}
    {e : V' → V} (he : Function.Injective e)
    (hr : ∀ a b, r a b ↔ ∃ u u', e u = a ∧ e u' = b ∧ r' u u') (a b : V) :
    (SimpleGraph.fromRel r).Adj a b ↔
      ∃ u u', e u = a ∧ e u' = b ∧ (SimpleGraph.fromRel r').Adj u u' := by
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hab, h1 | h1⟩
    · obtain ⟨u, u', rfl, rfl, h⟩ := (hr a b).1 h1
      exact ⟨u, u', rfl, rfl, fun huu => hab (huu ▸ rfl), Or.inl h⟩
    · obtain ⟨u, u', rfl, rfl, h⟩ := (hr b a).1 h1
      exact ⟨u', u, rfl, rfl, fun huu => hab (huu ▸ rfl), Or.inr h⟩
  · rintro ⟨u, u', rfl, rfl, hne, h1 | h1⟩
    · exact ⟨fun h => hne (he h), Or.inl ((hr _ _).2 ⟨u, u', rfl, rfl, h1⟩)⟩
    · exact ⟨fun h => hne (he h), Or.inr ((hr _ _).2 ⟨u', u, rfl, rfl, h1⟩)⟩

/-- Reachability from an embedded vertex, when the adjacency of `G` is that of `G'` transported
along an injective map. -/
private theorem goodops_reachable_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {e : V' → V} (he : Function.Injective e)
    (hadj : ∀ a b, G.Adj a b ↔ ∃ u u', e u = a ∧ e u' = b ∧ G'.Adj u u') (u : V') (b : V) :
    G.Reachable (e u) b ↔ ∃ u', e u' = b ∧ G'.Reachable u u' := by
  constructor
  · rintro ⟨p⟩
    suffices h : ∀ a (q : G.Walk a b) u, e u = a → ∃ u', e u' = b ∧ G'.Reachable u u' from
      h _ p u rfl
    clear p
    intro a q
    induction q with
    | nil => exact fun u hu => ⟨u, hu, .refl _⟩
    | cons hadj' _ ih =>
      intro u hu
      obtain ⟨v, v', hv, hv', hG'⟩ := (hadj _ _).1 hadj'
      obtain rfl := he (hv.trans hu.symm)
      obtain ⟨w, hw, hr⟩ := ih v' hv'
      exact ⟨w, hw, hG'.reachable.trans hr⟩
  · rintro ⟨u', rfl, hr⟩
    exact hr.map ⟨e, fun h => (hadj _ _).2 ⟨_, _, rfl, rfl, h⟩⟩

/-- An isolated vertex reaches only itself. -/
private theorem goodops_reachable_isolated {V : Type*} {G : SimpleGraph V} {c : V}
    (hc : ∀ b, ¬ G.Adj c b) (b : V) : G.Reachable c b ↔ b = c := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hc _)
  · rintro rfl
    exact .refl _

/-- Acyclicity transfers to a graph whose adjacency is that of an acyclic graph transported along
an injective map. -/
private theorem goodops_isAcyclic {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {e : V' → V} (he : Function.Injective e)
    (hadj : ∀ a b, G.Adj a b ↔ ∃ u u', e u = a ∧ e u' = b ∧ G'.Adj u u')
    (h : G'.IsAcyclic) : G.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun a b hab => ?_
  obtain ⟨u, u', rfl, rfl, h'⟩ := (hadj _ _).1 hab
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h h'
  rw [SimpleGraph.isBridge_iff] at hb ⊢
  intro hr
  apply hb
  have hsym : ∀ v v' : V', s(e v, e v') = s(e u, e u') ↔ s(v, v') = s(u, u') := by
    intro v v'
    simp only [Sym2.eq_iff, he.eq_iff]
  have hadj2 : ∀ a b, (G.deleteEdges {s(e u, e u')}).Adj a b ↔
      ∃ v v', e v = a ∧ e v' = b ∧ (G'.deleteEdges {s(u, u')}).Adj v v' := by
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hab, hne⟩
      obtain ⟨v, v', rfl, rfl, hv⟩ := (hadj _ _).1 hab
      exact ⟨v, v', rfl, rfl, hv, fun h => hne ((hsym v v').2 h)⟩
    · rintro ⟨v, v', rfl, rfl, hv, hne⟩
      exact ⟨(hadj _ _).2 ⟨v, v', rfl, rfl, hv⟩, fun h => hne ((hsym v v').1 h)⟩
  obtain ⟨w, hw, hr'⟩ := (goodops_reachable_iff he hadj2 u (e u')).1 hr
  obtain rfl := he hw
  exact hr'

/-- The neighbor relation `(partialInv e a).bind (nb' · α |>.map e)` transported along an
injective map. -/
private theorem goodops_bind_partialInv_eq_some {k k' : ℕ} {e : Fin k' → Fin k}
    (he : Function.Injective e) (nb' : Fin k' → Color → Option (Fin k')) (a b : Fin k)
    (α : Color) :
    ((Function.partialInv e a).bind fun u => (nb' u α).map e) = some b ↔
      ∃ u u', e u = a ∧ e u' = b ∧ nb' u α = some u' := by
  by_cases ha : ∃ u, e u = a
  · obtain ⟨u, rfl⟩ := ha
    rw [Function.partialInv_left he, Option.bind_some, Option.map_eq_some_iff]
    constructor
    · rintro ⟨u', h1, h2⟩
      exact ⟨u, u', rfl, h2, h1⟩
    · rintro ⟨v, u', hv, h2, h1⟩
      obtain rfl := he hv
      exact ⟨u', h1, h2⟩
  · have hnone : Function.partialInv e a = none := by
      cases hp : Function.partialInv e a with
      | none => rfl
      | some u => exact absurd ⟨u, (he.isPartialInv u a).1 hp⟩ ha
    rw [hnone, Option.bind_none]
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro u _ hu _ _
    exact ha ⟨u, hu⟩

end

/-! From worker GOODOPS. -/

section

/-! ### Forests with one extra isolated vertex -/

variable {n ℓ : ℕ}

/-- **`H` is `H'` plus one isolated vertex `c`**: the strictly monotone map `e` sends the vertices
of `H'` onto the vertices of `H` other than `c`, preserving the colored edges and the labels, and
`c` has no edge. -/
structure AbsForest.IsIsolatedExt {m m' : ℕ} (H : AbsForest n m) (H' : AbsForest n m')
    (e : Fin m' → Fin m) (c : Fin m) : Prop where
  strictMono : StrictMono e
  ne : ∀ u, e u ≠ c
  cover : ∀ v, v ≠ c → ∃ u, e u = v
  nb_emb : ∀ u α, H.nb (e u) α = (H'.nb u α).map e
  nb_new : ∀ α, H.nb c α = none
  lab_emb : ∀ u, H.lab (e u) = H'.lab u

/-- The assignment equal to `ψ ∘ e⁻¹` on the range of `e` and to `z` elsewhere. -/
def extendAsg {m m' : ℕ} (e : Fin m' → Fin m) (z : Pt n) (ψ : Fin m' → Pt n) : Fin m → Pt n :=
  fun v => ((Function.partialInv e v).map ψ).getD z

section extendAsg

variable {m m' : ℕ} {e : Fin m' → Fin m}

theorem extendAsg_apply_emb (he : Function.Injective e) (z : Pt n) (ψ : Fin m' → Pt n)
    (u : Fin m') : extendAsg e z ψ (e u) = ψ u := by
  simp only [extendAsg, Function.partialInv_left he, Option.map_some, Option.getD_some]

theorem extendAsg_comp (he : Function.Injective e) (z : Pt n) (ψ : Fin m' → Pt n) :
    extendAsg e z ψ ∘ e = ψ :=
  funext (extendAsg_apply_emb he z ψ)

theorem extendAsg_apply_of_forall_ne (he : Function.Injective e) {v : Fin m}
    (hv : ∀ u, e u ≠ v) (z : Pt n) (ψ : Fin m' → Pt n) : extendAsg e z ψ v = z := by
  have hnone : Function.partialInv e v = none := by
    cases hp : Function.partialInv e v with
    | none => rfl
    | some u => exact absurd ((he.isPartialInv u v).1 hp) (hv u)
  simp only [extendAsg, hnone, Option.map_none, Option.getD_none]

end extendAsg

namespace AbsForest.IsIsolatedExt

variable {m m' : ℕ} {H : AbsForest n m} {H' : AbsForest n m'} {e : Fin m' → Fin m} {c : Fin m}
  (h : AbsForest.IsIsolatedExt H H' e c)
include h

theorem injective : Function.Injective e := h.strictMono.injective

theorem cases (v : Fin m) : v = c ∨ ∃ u, e u = v := by
  by_cases hv : v = c
  · exact Or.inl hv
  · exact Or.inr (h.cover v hv)

theorem nb_eq_some_iff {a b : Fin m} {α : Color} :
    H.nb a α = some b ↔ ∃ u u', e u = a ∧ e u' = b ∧ H'.nb u α = some u' := by
  rcases h.cases a with rfl | ⟨u, rfl⟩
  · rw [h.nb_new]
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro u _ hu
    exact absurd hu (h.ne u)
  · rw [h.nb_emb, Option.map_eq_some_iff]
    constructor
    · rintro ⟨u', h1, h2⟩
      exact ⟨u, u', rfl, h2, h1⟩
    · rintro ⟨v, u', hv, h2, h1⟩
      obtain rfl := h.injective hv
      exact ⟨u', h1, h2⟩

theorem graph_adj_iff (a b : Fin m) :
    H.graph.Adj a b ↔ ∃ u u', e u = a ∧ e u' = b ∧ H'.graph.Adj u u' := by
  refine goodops_fromRel_adj_iff h.injective (fun a b => ?_) a b
  simp only [h.nb_eq_some_iff]
  constructor
  · rintro ⟨α, u, u', h1, h2, h3⟩
    exact ⟨u, u', h1, h2, α, h3⟩
  · rintro ⟨u, u', h1, h2, α, h3⟩
    exact ⟨α, u, u', h1, h2, h3⟩

theorem treeGraph_adj_iff (ϕ : Fin m → Pt n) (a b : Fin m) :
    (treeGraph H ϕ).Adj a b ↔ ∃ u u', e u = a ∧ e u' = b ∧ (treeGraph H' (ϕ ∘ e)).Adj u u' := by
  refine goodops_fromRel_adj_iff h.injective (fun a b => ?_) a b
  simp only [h.nb_eq_some_iff, Function.comp_apply]
  constructor
  · rintro ⟨α, ⟨u, u', rfl, rfl, h3⟩, hw⟩
    exact ⟨u, u', rfl, rfl, α, h3, hw⟩
  · rintro ⟨u, u', rfl, rfl, α, h3, hw⟩
    exact ⟨α, ⟨u, u', rfl, rfl, h3⟩, hw⟩

theorem reachable_emb_iff (u : Fin m') (b : Fin m) :
    H.graph.Reachable (e u) b ↔ ∃ u', e u' = b ∧ H'.graph.Reachable u u' :=
  goodops_reachable_iff h.injective h.graph_adj_iff u b

theorem not_adj_new (b : Fin m) : ¬ H.graph.Adj c b := by
  rw [h.graph_adj_iff]
  rintro ⟨u, _, hu, _, _⟩
  exact h.ne u hu

theorem reachable_new_iff (b : Fin m) : H.graph.Reachable c b ↔ b = c :=
  goodops_reachable_isolated h.not_adj_new b

theorem mem_map_emb (S : Finset (Fin m')) (u : Fin m') :
    e u ∈ S.map ⟨e, h.injective⟩ ↔ u ∈ S :=
  Finset.mem_map' ⟨e, h.injective⟩

theorem new_notMem_map (S : Finset (Fin m')) : c ∉ S.map ⟨e, h.injective⟩ := by
  intro hc
  obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hc
  exact h.ne u hu

theorem treeComp_emb (ϕ : Fin m → Pt n) (u : Fin m') :
    treeComp H ϕ (e u) = (treeComp H' (ϕ ∘ e) u).map ⟨e, h.injective⟩ := by
  ext b
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rw [goodops_reachable_iff h.injective (h.treeGraph_adj_iff ϕ)]
  constructor
  · rintro ⟨u', rfl, hr⟩
    exact ⟨u', hr, rfl⟩
  · rintro ⟨u', hr, rfl⟩
    exact ⟨u', rfl, hr⟩

theorem treeComp_new (ϕ : Fin m → Pt n) : treeComp H ϕ c = {c} := by
  ext b
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine goodops_reachable_isolated (fun b hb => ?_) b
  obtain ⟨u, _, hu, _, _⟩ := (h.treeGraph_adj_iff ϕ c b).1 hb
  exact h.ne u hu

theorem fixSet_emb (ϕ : Fin m → Pt n) (u : Fin m') :
    fixSet H ϕ (e u) = (fixSet H' (ϕ ∘ e) u).map ⟨e, h.injective⟩ := by
  ext b
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, h.treeComp_emb]
  constructor
  · rintro (⟨u', hu', rfl⟩ | ⟨w, ⟨w', hw', rfl⟩, hadj⟩)
    · exact ⟨u', Or.inl hu', rfl⟩
    · obtain ⟨v, v', hv, rfl, hadj'⟩ := (h.graph_adj_iff _ _).1 hadj
      obtain rfl := h.injective hv
      exact ⟨v', Or.inr ⟨v, hw', hadj'⟩, rfl⟩
  · rintro ⟨u', hu' | ⟨w', hw', hadj'⟩, rfl⟩
    · exact Or.inl ⟨u', hu', rfl⟩
    · exact Or.inr ⟨e w', ⟨w', hw', rfl⟩, (h.graph_adj_iff _ _).2 ⟨w', u', rfl, rfl, hadj'⟩⟩

theorem fixSet_new (ϕ : Fin m → Pt n) : fixSet H ϕ c = {c} := by
  ext b
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, h.treeComp_new,
    Finset.mem_singleton, exists_eq_left]
  exact or_iff_left (h.not_adj_new b)

theorem fixedData_emb_eq_iff (ϕ ψ : Fin m → Pt n) (u : Fin m') :
    fixedData H ϕ (e u) = fixedData H ψ (e u) ↔
      fixedData H' (ϕ ∘ e) u = fixedData H' (ψ ∘ e) u := by
  simp only [fixedData, h.treeComp_emb, h.fixSet_emb, Prod.mk.injEq, Finset.map_inj]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hf
    funext v'
    have hv := congrFun hf (e v')
    simp only [h.mem_map_emb] at hv
    exact hv
  · intro hf
    funext v
    rcases h.cases v with rfl | ⟨v', rfl⟩
    · simp only [h.new_notMem_map, ↓reduceIte]
    · have hv := congrFun hf v'
      simp only [h.mem_map_emb]
      exact hv

theorem fixedData_new_eq_iff (ϕ ψ : Fin m → Pt n) :
    fixedData H ϕ c = fixedData H ψ c ↔ ϕ c = ψ c := by
  simp only [fixedData, h.fixSet_new, h.treeComp_new, Finset.mem_singleton, Prod.mk.injEq,
    true_and]
  constructor
  · intro hf
    have hc := congrFun hf c
    simpa only [↓reduceIte, Option.some.injEq] using hc
  · intro hc
    funext v
    split_ifs with hv
    · subst hv
      rw [hc]
    · rfl

/-- The edge triples of `H'` transported along `e`. -/
def edgeEmb : Fin m' × Color × Fin m' ↪ Fin m × Color × Fin m :=
  ⟨fun p => (e p.1, p.2.1, e p.2.2), fun p q hpq => by
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (h.injective hpq.1) (Prod.ext hpq.2.1 (h.injective hpq.2.2))⟩

theorem edgeEmb_apply (p : Fin m' × Color × Fin m') :
    h.edgeEmb p = (e p.1, p.2.1, e p.2.2) := rfl

theorem edges_eq : H.edges = H'.edges.map h.edgeEmb := by
  ext ⟨a, α, b⟩
  simp only [AbsForest.edges, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    edgeEmb_apply, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hnb, hlt⟩
    obtain ⟨u, u', rfl, rfl, h'⟩ := h.nb_eq_some_iff.1 hnb
    exact ⟨u, α, u', ⟨h', h.strictMono.lt_iff_lt.1 hlt⟩, rfl, rfl, rfl⟩
  · rintro ⟨u, β, u', ⟨h', hlt⟩, rfl, rfl, rfl⟩
    exact ⟨h.nb_eq_some_iff.2 ⟨u, u', rfl, rfl, h'⟩, h.strictMono hlt⟩

theorem refWeight_eq (ϕ : Fin m → Pt n) : refWeight ℓ H ϕ = refWeight ℓ H' (ϕ ∘ e) := by
  unfold refWeight
  rw [h.edges_eq, Finset.prod_map]
  rfl

theorem numEdges_eq : H.numEdges = H'.numEdges := by
  unfold AbsForest.numEdges
  rw [h.edges_eq, Finset.card_map]

theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ∑ v, f v = f c + ∑ u, f (e u) := by
  have huniv : (Finset.univ : Finset (Fin m)) =
      Finset.cons c (Finset.univ.map ⟨e, h.injective⟩) (h.new_notMem_map _) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, true_and,
      Function.Embedding.coeFn_mk, true_iff]
    rcases h.cases v with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr hv
  rw [huniv, Finset.sum_cons, Finset.sum_map]
  rfl

theorem numLabels_eq : H.numLabels = H'.numLabels + if H.lab c = none then 0 else 1 := by
  unfold AbsForest.numLabels
  rw [Finset.card_filter, Finset.card_filter, h.sum_univ]
  simp only [h.lab_emb]
  by_cases hc : H.lab c = none
  · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero]
  · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
    ring

theorem records_eq : H.records = H'.records + if H.lab c = none then 0 else 1 := by
  unfold AbsForest.records
  rw [h.numEdges_eq, h.numLabels_eq, add_assoc]

theorem mem_labRecs_iff (ϕ : Fin m → Pt n) (a b : Pt n) :
    (a, b) ∈ labRecs H ϕ ↔ (ϕ c = a ∧ H.lab c = some b) ∨ (a, b) ∈ labRecs H' (ϕ ∘ e) := by
  simp only [Good.mem_labRecs_iff, Function.comp_apply]
  constructor
  · rintro ⟨v, rfl, hv⟩
    rcases h.cases v with rfl | ⟨u, rfl⟩
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨u, rfl, (h.lab_emb u) ▸ hv⟩
  · rintro (⟨rfl, hv⟩ | ⟨u, rfl, hu⟩)
    · exact ⟨c, rfl, hv⟩
    · exact ⟨e u, rfl, (h.lab_emb u).symm ▸ hu⟩

theorem edgeRecs_eq (ϕ : Fin m → Pt n) (b : EdgeClass ℓ) :
    edgeRecs H ϕ b = edgeRecs H' (ϕ ∘ e) b := by
  ext ⟨f, g⟩
  rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
  constructor
  · rintro ⟨u, v, α, hnb, h1, h2⟩
    obtain ⟨u', v', rfl, rfl, h'⟩ := h.nb_eq_some_iff.1 hnb
    exact ⟨u', v', α, h', h1, h2⟩
  · rintro ⟨u', v', α, h', h1, h2⟩
    exact ⟨e u', e v', α, h.nb_eq_some_iff.2 ⟨u', v', rfl, rfl, h'⟩, h1, h2⟩

theorem injective_iff (ϕ : Fin m → Pt n) :
    Function.Injective ϕ ↔ Function.Injective (ϕ ∘ e) ∧ ∀ u, ϕ (e u) ≠ ϕ c := by
  constructor
  · intro hϕ
    exact ⟨hϕ.comp h.injective, fun u hu => h.ne u (hϕ hu)⟩
  · rintro ⟨hinj, hne⟩ a b hab
    rcases h.cases a with rfl | ⟨u, rfl⟩ <;> rcases h.cases b with rfl | ⟨u', rfl⟩
    · rfl
    · exact absurd hab.symm (hne u')
    · exact absurd hab (hne u)
    · exact congrArg e (hinj hab)

theorem extendAsg_emb (z : Pt n) (ψ : Fin m' → Pt n) (u : Fin m') :
    extendAsg e z ψ (e u) = ψ u :=
  extendAsg_apply_emb h.injective z ψ u

theorem extendAsg_comp_self (z : Pt n) (ψ : Fin m' → Pt n) : extendAsg e z ψ ∘ e = ψ :=
  extendAsg_comp h.injective z ψ

theorem extendAsg_new (z : Pt n) (ψ : Fin m' → Pt n) : extendAsg e z ψ c = z :=
  extendAsg_apply_of_forall_ne h.injective h.ne z ψ

theorem sum_asg {M : Type*} [AddCommMonoid M] (F : (Fin m → Pt n) → M) :
    ∑ ϕ, F ϕ = ∑ z, ∑ ψ, F (extendAsg e z ψ) := by
  let E : Pt n × (Fin m' → Pt n) ≃ (Fin m → Pt n) :=
    { toFun := fun p => extendAsg e p.1 p.2
      invFun := fun ϕ => (ϕ c, ϕ ∘ e)
      left_inv := fun p => by
        simp only [extendAsg_comp h.injective,
          extendAsg_apply_of_forall_ne h.injective h.ne]
      right_inv := fun ϕ => by
        funext v
        rcases h.cases v with rfl | ⟨u, rfl⟩
        · exact extendAsg_apply_of_forall_ne h.injective h.ne _ _
        · exact extendAsg_apply_emb h.injective _ _ u }
  rw [← E.sum_comp, ← Fintype.sum_prod_type']
  rfl

theorem refDist_eq (ϕ : Fin m → Pt n) :
    refDist ℓ H ϕ = refDist ℓ H' (ϕ ∘ e) / (Fintype.card (Pt n) : ℝ) := by
  have hsum : ∑ ψ, refWeight ℓ H ψ = (Fintype.card (Pt n) : ℝ) * ∑ ψ, refWeight ℓ H' ψ := by
    rw [h.sum_asg]
    simp only [h.refWeight_eq, extendAsg_comp h.injective, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  unfold refDist
  rw [h.refWeight_eq, hsum, div_div, mul_comm]

theorem reps_spec_ext {reps' : Finset (Fin m')}
    (hr' : ∀ u, ∃! r, r ∈ reps' ∧ H'.graph.Reachable u r) {reps : Finset (Fin m)}
    (hc : c ∈ reps) (hreps : ∀ u, e u ∈ reps ↔ u ∈ reps') :
    ∀ v, ∃! r, r ∈ reps ∧ H.graph.Reachable v r := by
  intro v
  rcases h.cases v with rfl | ⟨u, rfl⟩
  · exact ⟨v, ⟨hc, .refl _⟩, fun r hr => (h.reachable_new_iff r).1 hr.2⟩
  · obtain ⟨r', ⟨hr'm, hr'r⟩, huniq⟩ := hr' u
    refine ⟨e r', ⟨(hreps r').2 hr'm, (h.reachable_emb_iff u _).2 ⟨r', rfl, hr'r⟩⟩, ?_⟩
    rintro r ⟨hrm, hrr⟩
    obtain ⟨r'', rfl, hr''⟩ := (h.reachable_emb_iff u r).1 hrr
    rw [huniq r'' ⟨(hreps r'').1 hrm, hr''⟩]

theorem reps_spec_restrict {reps : Finset (Fin m)}
    (hr : ∀ v, ∃! r, r ∈ reps ∧ H.graph.Reachable v r) {reps' : Finset (Fin m')}
    (hreps : ∀ u, e u ∈ reps ↔ u ∈ reps') :
    ∀ u, ∃! r', r' ∈ reps' ∧ H'.graph.Reachable u r' := by
  intro u
  obtain ⟨r, ⟨hrm, hrr⟩, huniq⟩ := hr (e u)
  obtain ⟨r', rfl, hr'⟩ := (h.reachable_emb_iff u r).1 hrr
  refine ⟨r', ⟨(hreps r').1 hrm, hr'⟩, fun r'' hr'' => h.injective ?_⟩
  exact huniq (e r'') ⟨(hreps r'').2 hr''.1, (h.reachable_emb_iff u _).2 ⟨r'', rfl, hr''.2⟩⟩

/-- The database after adding the isolated vertex `c`, labelled `p`, at the point `x`. -/
theorem isDbOf_set {p x : Pt n} (hlab : H.lab c = some p) (hp : ∀ u, H'.lab u ≠ some p)
    {ψ : Fin m' → Pt n} (hx : ∀ u, ψ u ≠ x) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H' ψ I) :
    IsDbOf H (extendAsg e x ψ) (Function.update I none ((I none).set x p)) := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Function.update_self]
    ext ⟨a, b⟩
    rw [Database.mem_set, h.mem_labRecs_iff, extendAsg_apply_of_forall_ne h.injective h.ne,
      extendAsg_comp h.injective, hlab, hI.1, Good.mem_labRecs_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hab, -, -⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr hab
    · rintro (⟨rfl, hb⟩ | ⟨u, rfl, hu⟩)
      · exact Or.inl ⟨rfl, (Option.some.inj hb).symm⟩
      · exact Or.inr ⟨⟨u, rfl, hu⟩, hx u, fun hb => hp u (hb ▸ hu)⟩
  · rw [Function.update_of_ne (Option.some_ne_none b), hI.2 b, h.edgeRecs_eq,
      extendAsg_comp h.injective]

/-- The database after removing the isolated vertex `c`. -/
theorem isDbOf_erase {ϕ : Fin m → Pt n} (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) :
    IsDbOf H' (ϕ ∘ e) (Function.update I none ((I none).erase (ϕ c))) := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Function.update_self]
    ext ⟨a, b⟩
    rw [Database.mem_erase, hI.1, h.mem_labRecs_iff]
    constructor
    · rintro ⟨(⟨rfl, -⟩ | hab), hne⟩
      · exact absurd rfl hne
      · exact hab
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      obtain ⟨u, rfl, -⟩ := Good.mem_labRecs_iff.1 hab
      exact fun he => h.ne u (hϕ he)
  · rw [Function.update_of_ne (Option.some_ne_none b), hI.2 b, h.edgeRecs_eq]

omit h in
/-- **Good assignments of a description with one extra isolated vertex** `c` (a representative,
with reference location `D.ϕ₀ c`). -/
theorem goodAsg_iff {B : Finset (Pt n)} {D D' : Desc n} {e : Fin D'.m → Fin D.m} {c : Fin D.m}
    (h : AbsForest.IsIsolatedExt D.H D'.H e c) (hc : c ∈ D.reps)
    (hreps : ∀ u, e u ∈ D.reps ↔ u ∈ D'.reps) (hϕ₀ : ∀ u, D.ϕ₀ (e u) = D'.ϕ₀ u)
    (ϕ : Fin D.m → Pt n) :
    GoodAsg ℓ B D ϕ ↔ GoodAsg ℓ B D' (ϕ ∘ e) ∧ ϕ c = D.ϕ₀ c ∧ ∀ u, ϕ (e u) ≠ ϕ c := by
  have hϕ₀' : D.ϕ₀ ∘ e = D'.ϕ₀ := funext hϕ₀
  have hfix : (∀ r ∈ D.reps, fixedData D.H ϕ r = fixedData D.H D.ϕ₀ r) ↔
      (∀ r ∈ D'.reps, fixedData D'.H (ϕ ∘ e) r = fixedData D'.H D'.ϕ₀ r) ∧
        ϕ c = D.ϕ₀ c := by
    constructor
    · intro hf
      refine ⟨fun r hr => ?_, (h.fixedData_new_eq_iff _ _).1 (hf c hc)⟩
      rw [← hϕ₀']
      exact (h.fixedData_emb_eq_iff _ _ r).1 (hf (e r) ((hreps r).2 hr))
    · rintro ⟨hf, hfc⟩ r hr
      rcases h.cases r with rfl | ⟨r', rfl⟩
      · exact (h.fixedData_new_eq_iff _ _).2 hfc
      · refine (h.fixedData_emb_eq_iff _ _ r').2 ?_
        rw [hϕ₀']
        exact hf r' ((hreps r').1 hr)
  have hbd : (∀ r ∈ D.reps, ∀ v, D.H.graph.Reachable r v → v ∉ treeComp D.H ϕ r → ϕ v ∉ B) ↔
      (∀ r ∈ D'.reps, ∀ v, D'.H.graph.Reachable r v → v ∉ treeComp D'.H (ϕ ∘ e) r →
        (ϕ ∘ e) v ∉ B) := by
    constructor
    · intro hb r hr v hrv hv
      refine hb (e r) ((hreps r).2 hr) (e v) ((h.reachable_emb_iff r _).2 ⟨v, rfl, hrv⟩) ?_
      rw [h.treeComp_emb, h.mem_map_emb]
      exact hv
    · intro hb r hr v hrv hv
      rcases h.cases r with rfl | ⟨r', rfl⟩
      · rw [h.reachable_new_iff] at hrv
        subst hrv
        rw [h.treeComp_new] at hv
        exact absurd (Finset.mem_singleton_self _) hv
      · obtain ⟨v', rfl, hv'⟩ := (h.reachable_emb_iff r' v).1 hrv
        rw [h.treeComp_emb, h.mem_map_emb] at hv
        exact hb r' ((hreps r').1 hr) v' hv' hv
  unfold GoodAsg
  rw [h.refWeight_eq, h.injective_iff, hfix, hbd]
  tauto

omit h in
/-- `goodAsg_iff` for an assignment glued from `ψ` and the location `z` of `c`. -/
theorem goodAsg_extendAsg_iff {B : Finset (Pt n)} {D D' : Desc n} {e : Fin D'.m → Fin D.m}
    {c : Fin D.m} (h : AbsForest.IsIsolatedExt D.H D'.H e c) (hc : c ∈ D.reps)
    (hreps : ∀ u, e u ∈ D.reps ↔ u ∈ D'.reps) (hϕ₀ : ∀ u, D.ϕ₀ (e u) = D'.ϕ₀ u)
    (z : Pt n) (ψ : Fin D'.m → Pt n) :
    GoodAsg ℓ B D (extendAsg e z ψ) ↔ (GoodAsg ℓ B D' ψ ∧ ∀ u, ψ u ≠ z) ∧ z = D.ϕ₀ c := by
  rw [goodAsg_iff h hc hreps hϕ₀, h.extendAsg_comp_self, h.extendAsg_new]
  simp only [h.extendAsg_emb]
  exact ⟨fun hh => ⟨⟨hh.1, hh.2.2⟩, hh.2.1⟩, fun hh => ⟨hh.1.1, hh.2, hh.1.2⟩⟩

end AbsForest.IsIsolatedExt

/-- `∑_I [I = I_ϕ] |f(I)⟩` is `|I_{ϕ₂}⟩` when `f` maps `I_ϕ` to the database of `(H₂, ϕ₂)`. -/
theorem sum_isDbOf_single_eq_dbVec {m₁ m₂ : ℕ} {H₁ : AbsForest n m₁} {ϕ₁ : Fin m₁ → Pt n}
    (hϕ₁ : Function.Injective ϕ₁) {H₂ : AbsForest n m₂} {ϕ₂ : Fin m₂ → Pt n}
    (f : DbReg (regSize n ℓ) → DbReg (regSize n ℓ))
    (hf : ∀ I, IsDbOf H₁ ϕ₁ I → IsDbOf H₂ ϕ₂ (f I)) :
    (∑ I, if IsDbOf H₁ ϕ₁ I then EuclideanSpace.single (f I) (1 : ℂ) else 0) =
      dbVec ℓ H₂ ϕ₂ := by
  obtain ⟨I₀, hI₀⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := H₁) hϕ₁
  have hJ := hf I₀ hI₀
  unfold dbVec
  rw [Finset.sum_eq_single I₀, Finset.sum_eq_single (f I₀)]
  · simp only [hI₀, hJ, ↓reduceIte]
  · intro J _ hJ'
    simp only [ite_eq_right_iff]
    intro hJ''
    exact absurd (isDbOf_unique hJ'' hJ) hJ'
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro I _ hI
    simp only [ite_eq_right_iff]
    intro hI'
    exact absurd (isDbOf_unique hI' hI₀) hI
  · intro h
    exact absurd (Finset.mem_univ _) h

end

/-! From worker GOODOPS. -/

section

/-! ### Relabelling, adding and removing an isolated vertex -/

variable {n ℓ : ℕ}

/-- **Relabelling a vertex**: `H` with the label of `y` replaced by `p` (labels kept injective and
`y` kept recorded); same edges. -/
def AbsForest.setLab {m : ℕ} (H : AbsForest n m) (y : Fin m) (p : Option (Pt n))
    (hinj : ∀ q, p = some q → ∀ u, u ≠ y → H.lab u ≠ some q)
    (hrec : p ≠ none ∨ ∃ α, H.nb y α ≠ none) : AbsForest n m where
  nb := H.nb
  nb_symm := H.nb_symm
  nb_irrefl := H.nb_irrefl
  nb_simple := H.nb_simple
  acyclic := H.acyclic
  lab := Function.update H.lab y p
  lab_inj u v q hu hv := by
    by_cases huy : u = y <;> by_cases hvy : v = y
    · rw [huy, hvy]
    · subst huy
      rw [Function.update_self] at hu
      rw [Function.update_of_ne hvy] at hv
      exact absurd hv (hinj q hu v hvy)
    · subst hvy
      rw [Function.update_self] at hv
      rw [Function.update_of_ne huy] at hu
      exact absurd hu (hinj q hv u huy)
    · rw [Function.update_of_ne huy] at hu
      rw [Function.update_of_ne hvy] at hv
      exact H.lab_inj u v q hu hv
  recorded u := by
    by_cases huy : u = y
    · subst huy
      rw [Function.update_self]
      exact hrec
    · rw [Function.update_of_ne huy]
      exact H.recorded u

/-- **Relabelling a vertex of a description** (same representatives and reference assignment). -/
def Desc.setLab (D : Desc n) (y : Fin D.m) (p : Option (Pt n))
    (hinj : ∀ q, p = some q → ∀ u, u ≠ y → D.H.lab u ≠ some q)
    (hrec : p ≠ none ∨ ∃ α, D.H.nb y α ≠ none) : Desc n where
  m := D.m
  H := AbsForest.setLab D.H y p hinj hrec
  reps := D.reps
  reps_spec := D.reps_spec
  ϕ₀ := D.ϕ₀

theorem AbsForest.records_setLab {m : ℕ} (H : AbsForest n m) (y : Fin m) (p : Option (Pt n))
    (hinj : ∀ q, p = some q → ∀ u, u ≠ y → H.lab u ≠ some q)
    (hrec : p ≠ none ∨ ∃ α, H.nb y α ≠ none) :
    (AbsForest.setLab H y p hinj hrec).records + (if H.lab y = none then 0 else 1) =
      H.records + (if p = none then 0 else 1) := by
  have hE : (AbsForest.setLab H y p hinj hrec).numEdges = H.numEdges := rfl
  have hL : (AbsForest.setLab H y p hinj hrec).numLabels + (if H.lab y = none then 0 else 1) =
      H.numLabels + (if p = none then 0 else 1) := by
    unfold AbsForest.numLabels
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_eq_add_sum_compl y,
      Fintype.sum_eq_add_sum_compl y (fun u => if H.lab u ≠ none then 1 else 0)]
    have hrest : ∑ u ∈ {y}ᶜ,
        (if (AbsForest.setLab H y p hinj hrec).lab u ≠ none then 1 else 0) =
        ∑ u ∈ {y}ᶜ, (if H.lab u ≠ none then 1 else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huy : u ≠ y := by simpa using hu
      change (if Function.update H.lab y p u ≠ none then 1 else 0) = _
      rw [Function.update_of_ne huy]
    rw [hrest]
    change (if Function.update H.lab y p y ≠ none then 1 else 0) + _ + _ = _
    rw [Function.update_self]
    by_cases hp : p = none <;> by_cases hy : H.lab y = none <;> simp only [hp, hy, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  unfold AbsForest.records
  omega

theorem isDbOf_setLab {m : ℕ} {H : AbsForest n m} {y : Fin m} {p : Option (Pt n)}
    {hinj : ∀ q, p = some q → ∀ u, u ≠ y → H.lab u ≠ some q}
    {hrec : p ≠ none ∨ ∃ α, H.nb y α ≠ none} {ϕ : Fin m → Pt n} (hϕ : Function.Injective ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) :
    IsDbOf (AbsForest.setLab H y p hinj hrec) ϕ
      (Function.update I none ((I none).update (ϕ y) p)) := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Function.update_self]
    ext ⟨a, b⟩
    rw [mem_labRecs_iff]
    change _ ↔ ∃ u, ϕ u = a ∧ Function.update H.lab y p u = some b
    cases p with
    | none =>
      rw [Database.update_none, Database.mem_erase, hI.1, mem_labRecs_iff]
      constructor
      · rintro ⟨⟨u, rfl, hu⟩, hne⟩
        have huy : u ≠ y := fun h => hne (h ▸ rfl)
        exact ⟨u, rfl, by rw [Function.update_of_ne huy]; exact hu⟩
      · rintro ⟨u, rfl, hu⟩
        by_cases huy : u = y
        · subst huy
          rw [Function.update_self] at hu
          exact absurd hu (by simp)
        · rw [Function.update_of_ne huy] at hu
          exact ⟨⟨u, rfl, hu⟩, fun h => huy (hϕ h)⟩
    | some q =>
      rw [Database.update_some, Database.mem_set, hI.1, mem_labRecs_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨⟨u, rfl, hu⟩, hne, -⟩)
        · exact ⟨y, rfl, Function.update_self _ _ _⟩
        · have huy : u ≠ y := fun h => hne (h ▸ rfl)
          exact ⟨u, rfl, by rw [Function.update_of_ne huy]; exact hu⟩
      · rintro ⟨u, rfl, hu⟩
        by_cases huy : u = y
        · subst huy
          rw [Function.update_self] at hu
          exact Or.inl ⟨rfl, (Option.some.inj hu).symm⟩
        · rw [Function.update_of_ne huy] at hu
          refine Or.inr ⟨⟨u, rfl, hu⟩, fun h => huy (hϕ h), ?_⟩
          rintro rfl
          exact hinj _ rfl u huy hu
  · rw [Function.update_of_ne (Option.some_ne_none b), hI.2 b]
    rfl

/-- **Adding an isolated vertex** `Fin.last m` labelled `p` (a label not used by `H`). -/
def AbsForest.addIso {m : ℕ} (H : AbsForest n m) (p : Pt n) (hp : ∀ u, H.lab u ≠ some p) :
    AbsForest n (m + 1) where
  nb v α := (Function.partialInv Fin.castSucc v).bind fun u => (H.nb u α).map Fin.castSucc
  nb_symm u v α huv := by
    rw [goodops_bind_partialInv_eq_some (Fin.castSucc_injective m)] at huv ⊢
    obtain ⟨a, b, rfl, rfl, hab⟩ := huv
    exact ⟨b, a, rfl, rfl, H.nb_symm _ _ _ hab⟩
  nb_irrefl u α huu := by
    rw [goodops_bind_partialInv_eq_some (Fin.castSucc_injective m)] at huu
    obtain ⟨a, b, rfl, hab, h'⟩ := huu
    obtain rfl := Fin.castSucc_injective m hab
    exact H.nb_irrefl _ _ h'
  nb_simple u v α β h1 h2 := by
    rw [goodops_bind_partialInv_eq_some (Fin.castSucc_injective m)] at h1 h2
    obtain ⟨a, b, rfl, rfl, h1⟩ := h1
    obtain ⟨a', b', ha, hb, h2⟩ := h2
    obtain rfl := Fin.castSucc_injective m ha
    obtain rfl := Fin.castSucc_injective m hb
    exact H.nb_simple _ _ _ _ h1 h2
  acyclic := by
    refine goodops_isAcyclic (Fin.castSucc_injective m) (G' := H.graph) (fun a b => ?_) H.acyclic
    refine goodops_fromRel_adj_iff (Fin.castSucc_injective m) (fun a b => ?_) a b
    simp only [goodops_bind_partialInv_eq_some (Fin.castSucc_injective m)]
    constructor
    · rintro ⟨α, u, u', h1, h2, h3⟩
      exact ⟨u, u', h1, h2, α, h3⟩
    · rintro ⟨u, u', h1, h2, α, h3⟩
      exact ⟨α, u, u', h1, h2, h3⟩
  lab := Fin.snoc H.lab (some p)
  lab_inj u v q hu hv := by
    rcases Fin.eq_castSucc_or_eq_last u with ⟨u, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last v with ⟨v, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc] at hu hv
      rw [H.lab_inj u v q hu hv]
    · rw [Fin.snoc_castSucc] at hu
      rw [Fin.snoc_last] at hv
      exact absurd ((Option.some.inj hv) ▸ hu) (hp u)
    · rw [Fin.snoc_castSucc] at hv
      rw [Fin.snoc_last] at hu
      exact absurd ((Option.some.inj hu) ▸ hv) (hp v)
    · rfl
  recorded v := by
    rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]
      refine (H.recorded u).imp_right fun ⟨α, hα⟩ => ⟨α, ?_⟩
      rw [Function.partialInv_left (Fin.castSucc_injective m), Option.bind_some]
      simpa only [ne_eq, Option.map_eq_none_iff] using hα
    · rw [Fin.snoc_last]
      exact Or.inl (Option.some_ne_none p)

theorem AbsForest.addIso_isIsolatedExt {m : ℕ} (H : AbsForest n m) (p : Pt n)
    (hp : ∀ u, H.lab u ≠ some p) :
    AbsForest.IsIsolatedExt (AbsForest.addIso H p hp) H Fin.castSucc (Fin.last m) where
  strictMono := Fin.strictMono_castSucc
  ne := Fin.castSucc_ne_last
  cover _ hv := Fin.exists_castSucc_eq.2 hv
  nb_emb u α := by
    change (Function.partialInv Fin.castSucc (Fin.castSucc u)).bind _ = _
    rw [Function.partialInv_left (Fin.castSucc_injective m), Option.bind_some]
  nb_new α := by
    change (Function.partialInv Fin.castSucc (Fin.last m)).bind _ = _
    have hnone : Function.partialInv Fin.castSucc (Fin.last m) = none := by
      cases hq : Function.partialInv Fin.castSucc (Fin.last m) with
      | none => rfl
      | some u =>
        exact absurd (((Fin.castSucc_injective m).isPartialInv u _).1 hq) (Fin.castSucc_ne_last u)
    rw [hnone, Option.bind_none]
  lab_emb u := Fin.snoc_castSucc (α := fun _ => Option (Pt n)) ..

/-- **Adding an isolated vertex to a description**: the new vertex `Fin.last D.m`, labelled `p`,
is its own representative with reference location `x`. -/
def Desc.addIso (D : Desc n) (p x : Pt n) (hp : ∀ u, D.H.lab u ≠ some p) : Desc n where
  m := D.m + 1
  H := AbsForest.addIso D.H p hp
  reps := insert (Fin.last D.m) (D.reps.map Fin.castSuccEmb)
  reps_spec := (AbsForest.addIso_isIsolatedExt D.H p hp).reps_spec_ext D.reps_spec
    (Finset.mem_insert_self _ _) fun u => by
      rw [Finset.mem_insert, or_iff_right (Fin.castSucc_ne_last u)]
      exact Finset.mem_map' Fin.castSuccEmb
  ϕ₀ := Fin.snoc D.ϕ₀ x

/-- The vertex `y` mapped to the index of the forest without `y`. -/
private theorem goodops_removeIso_nb_map {m : ℕ} (H : AbsForest n (m + 1)) (y : Fin (m + 1))
    (hy : ∀ α, H.nb y α = none) (u : Fin m) (α : Color) :
    ((H.nb (y.succAbove u) α).bind (Function.partialInv y.succAbove)).map y.succAbove =
      H.nb (y.succAbove u) α := by
  cases hv : H.nb (y.succAbove u) α with
  | none => rfl
  | some v =>
    have hvy : v ≠ y := by
      rintro rfl
      have := H.nb_symm _ _ _ hv
      rw [hy] at this
      simp at this
    obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hvy
    rw [Option.bind_some, Function.partialInv_left (Fin.succAbove_right_injective (p := y)),
      Option.map_some]

private theorem goodops_removeIso_nb_eq_some {m : ℕ} (H : AbsForest n (m + 1)) (y : Fin (m + 1))
    (hy : ∀ α, H.nb y α = none) (u u' : Fin m) (α : Color) :
    (H.nb (y.succAbove u) α).bind (Function.partialInv y.succAbove) = some u' ↔
      H.nb (y.succAbove u) α = some (y.succAbove u') := by
  have hmap := goodops_removeIso_nb_map H y hy u α
  constructor
  · intro h
    rw [← hmap, h, Option.map_some]
  · intro h
    rw [← hmap] at h
    obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 h
    rw [hw, Fin.succAbove_right_injective hw']

/-- **Removing an isolated vertex** `y`, reindexing the other vertices by `y.succAbove`. -/
def AbsForest.removeIso {m : ℕ} (H : AbsForest n (m + 1)) (y : Fin (m + 1))
    (hy : ∀ α, H.nb y α = none) : AbsForest n m where
  nb u α := (H.nb (y.succAbove u) α).bind (Function.partialInv y.succAbove)
  nb_symm u v α huv := by
    rw [goodops_removeIso_nb_eq_some H y hy] at huv ⊢
    exact H.nb_symm _ _ _ huv
  nb_irrefl u α huu := by
    rw [goodops_removeIso_nb_eq_some H y hy] at huu
    exact H.nb_irrefl _ _ huu
  nb_simple u v α β h1 h2 := by
    rw [goodops_removeIso_nb_eq_some H y hy] at h1 h2
    exact H.nb_simple _ _ _ _ h1 h2
  acyclic := by
    refine H.acyclic.comap ⟨y.succAbove, fun {a b} hab => ?_⟩ Fin.succAbove_right_injective
    rw [SimpleGraph.fromRel_adj] at hab
    refine ⟨fun h => hab.1 (Fin.succAbove_right_injective h), ?_⟩
    simp only [goodops_removeIso_nb_eq_some H y hy] at hab
    exact hab.2
  lab := H.lab ∘ y.succAbove
  lab_inj u v q hu hv := Fin.succAbove_right_injective (H.lab_inj _ _ q hu hv)
  recorded u := by
    refine (H.recorded (y.succAbove u)).imp_right fun ⟨α, hα⟩ => ⟨α, fun h => hα ?_⟩
    rw [← goodops_removeIso_nb_map H y hy u α, h, Option.map_none]

theorem AbsForest.removeIso_isIsolatedExt {m : ℕ} (H : AbsForest n (m + 1)) (y : Fin (m + 1))
    (hy : ∀ α, H.nb y α = none) :
    AbsForest.IsIsolatedExt H (AbsForest.removeIso H y hy) y.succAbove y where
  strictMono := Fin.strictMono_succAbove y
  ne := Fin.succAbove_ne y
  cover _ hv := Fin.exists_succAbove_eq hv
  nb_emb u α := (goodops_removeIso_nb_map H y hy u α).symm
  nb_new := hy
  lab_emb _ := rfl

/-- **Removing an isolated vertex `y` of a description** (reindexing by `y.succAbove`). -/
def Desc.removeIso : (D : Desc n) → (y : Fin D.m) → (∀ α, D.H.nb y α = none) → Desc n
  | ⟨0, _, _, _, _⟩, y, _ => y.elim0
  | ⟨k + 1, H, reps, hreps, ϕ₀⟩, y, hy =>
    { m := k
      H := AbsForest.removeIso H y hy
      reps := Finset.univ.filter fun u => y.succAbove u ∈ reps
      reps_spec := (AbsForest.removeIso_isIsolatedExt H y hy).reps_spec_restrict hreps fun u => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ϕ₀ := ϕ₀ ∘ y.succAbove }

/-- `removeIso_mem_goodSpace` for a description with an explicit number of vertices. -/
private theorem goodops_removeIso_aux {k : ℕ} (H : AbsForest n (k + 1))
    (reps : Finset (Fin (k + 1))) (hreps : ∀ u, ∃! r, r ∈ reps ∧ H.graph.Reachable u r)
    (ϕ₀ : Fin (k + 1) → Pt n) (y : Fin (k + 1)) (hy : ∀ α, H.nb y α = none)
    (hw : ϕ₀ y ∉ regionPts n ℓ \ bdPts n ℓ) {t : ℕ} (ht : H.records ≤ t + 1) :
    (∑ ϕ, if GoodAsg ℓ (bdPts n ℓ) ⟨k + 1, H, reps, hreps, ϕ₀⟩ ϕ then
        ((Real.sqrt (refDist ℓ H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf H ϕ I then
          EuclideanSpace.single (Function.update I none ((I none).erase (ϕ y))) (1 : ℂ)
        else 0
      else 0) ∈ goodSpace ℓ (bdPts n ℓ) t := by
  set D : Desc n := ⟨k + 1, H, reps, hreps, ϕ₀⟩ with hD
  set D' : Desc n := Desc.removeIso D y hy with hD'
  have h : AbsForest.IsIsolatedExt D.H D'.H y.succAbove y :=
    AbsForest.removeIso_isIsolatedExt H y hy
  have hc : y ∈ D.reps := by
    obtain ⟨r, ⟨hr, hyr⟩, -⟩ := hreps y
    rw [(h.reachable_new_iff r).1 hyr] at hr
    exact hr
  have hreps' : ∀ u, y.succAbove u ∈ D.reps ↔ u ∈ D'.reps := fun u => by
    change _ ↔ u ∈ Finset.univ.filter fun u => y.succAbove u ∈ reps
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hgood := AbsForest.IsIsolatedExt.goodAsg_extendAsg_iff (ℓ := ℓ) (B := bdPts n ℓ) h hc
    hreps' fun _ => rfl
  have hM : 0 < (Fintype.card (Pt n) : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ϕ₀ y⟩)
  have hrecs : D'.H.records ≤ t := by
    have h1 := h.records_eq
    have hlab : H.lab y ≠ none := by
      rcases H.recorded y with h2 | ⟨α, h2⟩
      · exact h2
      · exact absurd (hy α) h2
    change H.records = D'.H.records + (if H.lab y = none then 0 else 1) at h1
    simp only [hlab, ↓reduceIte] at h1
    omega
  rw [h.sum_asg, Finset.sum_eq_single (ϕ₀ y)]
  · by_cases hocc : ∀ ψ, GoodAsg ℓ (bdPts n ℓ) D' ψ → ∀ u, ψ u ≠ ϕ₀ y
    · have hmem : (((Real.sqrt (Fintype.card (Pt n)))⁻¹ : ℝ) : ℂ) • goodVec ℓ (bdPts n ℓ) D' ∈
          goodSpace ℓ (bdPts n ℓ) t :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨D', hrecs, rfl⟩)
      convert hmem using 1
      unfold goodVec
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [hgood]
      by_cases hg : GoodAsg ℓ (bdPts n ℓ) D' ψ
      · have hg' := (hgood (ϕ₀ y) ψ).2 ⟨⟨hg, hocc ψ hg⟩, rfl⟩
        rw [ite_eq_left ⟨⟨hg, hocc ψ hg⟩, rfl⟩, ite_eq_left hg, h.refDist_eq,
          h.extendAsg_comp_self, smul_smul, ← Complex.ofReal_mul, Real.sqrt_div' _ hM.le,
          div_eq_inv_mul]
        congr 1
        refine sum_isDbOf_single_eq_dbVec hg'.2.2.2 _ fun I hI => ?_
        have hI' := h.isDbOf_erase hg'.2.2.2 hI
        rwa [h.extendAsg_comp_self] at hI'
      · rw [ite_eq_right fun h' => hg h'.1.1, ite_eq_right hg, smul_zero]
    · push Not at hocc
      obtain ⟨ψ₁, hg₁, u₁, hu₁⟩ := hocc
      convert Submodule.zero_mem (goodSpace ℓ (bdPts n ℓ) t) using 1
      refine Finset.sum_eq_zero fun ψ _ => ite_eq_right fun hg => ?_
      rw [hgood] at hg
      exact absurd ((stable_occupancy hw hg₁ hg.1.1 u₁).1 hu₁) (hg.1.2 u₁)
  · intro z _ hz
    refine Finset.sum_eq_zero fun ψ _ => ite_eq_right fun hg => ?_
    rw [hgood] at hg
    exact absurd hg.2 hz
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end

/-! From worker GOODOPS. -/

section

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {X : Type*} [Fintype X]

/-- Embedding of a state of database register `j` into the full space, with the workspace `z`
and the other registers of `D` fixed: `|I⟩ ↦ |z, D[j: I]⟩`. -/
def embedRegAt (j : κ) (z : X) (D : DbReg s) :
    EuclideanSpace ℂ (Database (s j)) →ₗ[ℂ] EuclideanSpace ℂ (X × DbReg s) where
  toFun v := ∑ I, v I • EuclideanSpace.single (z, Function.update D j I) (1 : ℂ)
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

omit [Fintype X] in
theorem embedRegAt_single (j : κ) (z : X) (D : DbReg s) (I : Database (s j)) :
    embedRegAt j z D (EuclideanSpace.single I 1) =
      EuclideanSpace.single (z, Function.update D j I) (1 : ℂ) := by
  simp only [embedRegAt, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply, ite_smul, one_smul,
    zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ I]
  simp

/-- **The compression of register `j` on a basis state** acts on register `j` alone. -/
theorem compressAt_single_eq_embedRegAt (j : κ) (x : Fin (s j)) (z : X) (D : DbReg s) :
    compressAt s X j x (EuclideanSpace.single (z, D) 1) =
      embedRegAt j z D (Compression.pC x (EuclideanSpace.single (D j) 1)) := by
  ext ⟨w, D'⟩
  rw [compressAt_apply]
  simp only [embedRegAt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : w = z ∧ ∀ i, i ≠ j → D' i = D i
  · obtain ⟨rfl, h⟩ := h
    have hD : ∀ I : Database (s j), Function.update D' j I = D ↔ I = D j := by
      intro I
      constructor
      · rintro rfl
        simp
      · rintro rfl
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Function.update_of_ne hi, h i hi]
    have hfun : (WithLp.toLp 2 fun I => if (w, Function.update D' j I) = (w, D) then (1 : ℂ)
        else 0) = EuclideanSpace.single (D j) 1 := by
      ext I
      simp only [PiLp.single_apply, Prod.mk.injEq, true_and, hD]
    rw [hfun]
    have hD' : ∀ I : Database (s j), D' = Function.update D j I ↔ I = D' j := by
      intro I
      constructor
      · rintro rfl
        simp
      · rintro rfl
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Function.update_of_ne hi, h i hi]
    simp only [Prod.mk.injEq, true_and, hD']
    rw [Finset.sum_ite_eq' Finset.univ (D' j)]
    simp
  · have hfun : (WithLp.toLp 2 fun I => if (w, Function.update D' j I) = (z, D) then (1 : ℂ)
        else 0) = 0 := by
      ext I
      simp only [PiLp.zero_apply, Prod.mk.injEq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_and]
      rintro rfl hI
      refine h ⟨rfl, fun i hi => ?_⟩
      rw [← hI, Function.update_of_ne hi]
    rw [hfun, map_zero, PiLp.zero_apply]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    simp only [Prod.mk.injEq, ite_eq_right_iff, and_imp]
    rintro rfl hI
    refine absurd ⟨rfl, fun i hi => ?_⟩ h
    rw [hI, Function.update_of_ne hi]

end

/-! From worker GOODOPS. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Relabelling a vertex** keeps goodness: changing the label of `y` to `p` (keeping labels
injective and `y` recorded) maps the canonical good vector of `D` to a good vector. -/
theorem relabel_mem_goodSpace (B : Finset (Pt n)) (D : Desc n) (y : Fin D.m) (p : Option (Pt n))
    (hinj : ∀ q, p = some q → ∀ u, u ≠ y → D.H.lab u ≠ some q)
    (hrec : p ≠ none ∨ ∃ α, D.H.nb y α ≠ none) {t : ℕ}
    (ht : D.H.records - (if D.H.lab y = none then 0 else 1) + (if p = none then 0 else 1) ≤ t) :
    (∑ ϕ, if GoodAsg ℓ B D ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf D.H ϕ I then
          EuclideanSpace.single (Function.update I none ((I none).update (ϕ y) p)) (1 : ℂ)
        else 0
      else 0) ∈ goodSpace ℓ B t := by
  have hrecs : (Desc.setLab D y p hinj hrec).H.records ≤ t := by
    have h1 := AbsForest.records_setLab D.H y p hinj hrec
    have h2 : (if D.H.lab y = none then 0 else 1) ≤ D.H.records := by
      split_ifs with hy
      · exact Nat.zero_le _
      · have hpos : 0 < D.H.numLabels :=
          Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩⟩
        unfold AbsForest.records
        omega
    change (AbsForest.setLab D.H y p hinj hrec).records ≤ t
    omega
  have hmem : goodVec ℓ B (Desc.setLab D y p hinj hrec) ∈ goodSpace ℓ B t :=
    Submodule.subset_span ⟨_, hrecs, rfl⟩
  convert hmem using 1
  unfold goodVec
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  change _ = if GoodAsg ℓ B D ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
    dbVec ℓ (AbsForest.setLab D.H y p hinj hrec) ϕ else 0
  split_ifs with hg
  · rw [sum_isDbOf_single_eq_dbVec hg.2.2.2 _ fun I hI => isDbOf_setLab hg.2.2.2 hI]
  · rfl

/-- **Adding an isolated labelled vertex** at a point `x` keeps goodness. -/
theorem addIso_mem_goodSpace (B : Finset (Pt n)) (D : Desc n) (p x : Pt n)
    (hp : ∀ u, D.H.lab u ≠ some p) {t : ℕ} (ht : D.H.records + 1 ≤ t) :
    (∑ ϕ, if GoodAsg ℓ B D ϕ ∧ ∀ u, ϕ u ≠ x then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf D.H ϕ I then
          EuclideanSpace.single (Function.update I none ((I none).set x p)) (1 : ℂ)
        else 0
      else 0) ∈ goodSpace ℓ B t := by
  have h : AbsForest.IsIsolatedExt (Desc.addIso D p x hp).H D.H Fin.castSucc (Fin.last D.m) :=
    AbsForest.addIso_isIsolatedExt D.H p hp
  have hlab : (Desc.addIso D p x hp).H.lab (Fin.last D.m) = some p :=
    Fin.snoc_last (α := fun _ => Option (Pt n)) ..
  have hx0 : (Desc.addIso D p x hp).ϕ₀ (Fin.last D.m) = x :=
    Fin.snoc_last (α := fun _ => Pt n) ..
  have hreps : ∀ u, Fin.castSucc u ∈ (Desc.addIso D p x hp).reps ↔ u ∈ D.reps := fun u => by
    change Fin.castSucc u ∈ insert (Fin.last D.m) (D.reps.map Fin.castSuccEmb) ↔ _
    rw [Finset.mem_insert, or_iff_right (Fin.castSucc_ne_last u)]
    exact Finset.mem_map' Fin.castSuccEmb
  have hgood : ∀ z ψ, GoodAsg ℓ B (Desc.addIso D p x hp) (extendAsg Fin.castSucc z ψ) ↔
      (GoodAsg ℓ B D ψ ∧ ∀ u, ψ u ≠ x) ∧ z = x := by
    intro z ψ
    rw [AbsForest.IsIsolatedExt.goodAsg_iff h (Finset.mem_insert_self _ _) hreps
      (fun u => Fin.snoc_castSucc (α := fun _ => Pt n) ..), h.extendAsg_comp_self,
      h.extendAsg_new, hx0]
    simp only [h.extendAsg_emb]
    constructor
    · rintro ⟨hg, rfl, hne⟩
      exact ⟨⟨hg, hne⟩, rfl⟩
    · rintro ⟨⟨hg, hne⟩, rfl⟩
      exact ⟨hg, rfl, hne⟩
  have hM : 0 < (Fintype.card (Pt n) : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have hrecs : (Desc.addIso D p x hp).H.records ≤ t := by
    rw [h.records_eq, hlab]
    simpa only [reduceCtorEq, ↓reduceIte] using ht
  have hmem : ((Real.sqrt (Fintype.card (Pt n)) : ℝ) : ℂ) • goodVec ℓ B (Desc.addIso D p x hp) ∈
      goodSpace ℓ B t :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hrecs, rfl⟩)
  convert hmem using 1
  unfold goodVec
  rw [h.sum_asg, Finset.sum_eq_single x, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [hgood, and_true]
    split_ifs with hg
    · have hc : Real.sqrt (Fintype.card (Pt n)) * Real.sqrt (refDist ℓ D.H ψ /
          Fintype.card (Pt n)) = Real.sqrt (refDist ℓ D.H ψ) := by
        rw [← Real.sqrt_mul hM.le, mul_div_cancel₀ _ hM.ne']
      rw [h.refDist_eq, h.extendAsg_comp_self, smul_smul, ← Complex.ofReal_mul, hc,
        ← sum_isDbOf_single_eq_dbVec hg.1.2.2.2 _ fun I hI => h.isDbOf_set hlab hp hg.2 hI]
    · rw [smul_zero]
  · intro z _ hz
    refine Finset.sum_eq_zero fun ψ _ => ?_
    simp only [hgood, hz, and_false, ↓reduceIte]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- **Removing an isolated vertex placed outside `V_mid`** keeps goodness (its location is pinned,
and whether another vertex occupies it is the same for all good assignments). -/
theorem removeIso_mem_goodSpace (D : Desc n) (y : Fin D.m) (hy : ∀ α, D.H.nb y α = none)
    (hw : D.ϕ₀ y ∉ regionPts n ℓ \ bdPts n ℓ) {t : ℕ} (ht : D.H.records ≤ t + 1) :
    (∑ ϕ, if GoodAsg ℓ (bdPts n ℓ) D ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf D.H ϕ I then
          EuclideanSpace.single (Function.update I none ((I none).erase (ϕ y))) (1 : ℂ)
        else 0
      else 0) ∈ goodSpace ℓ (bdPts n ℓ) t := by
  obtain ⟨_ | k, H, reps, hreps, ϕ₀⟩ := D
  · exact y.elim0
  · exact goodops_removeIso_aux H reps hreps ϕ₀ y hy hw ht

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {X : Type*} [Fintype X]

/-- **The compression on a basis state with the point undefined**:
`pC_x |z, D⟩ = (s_j − |D_j|)^{-1/2} ∑_{y free} |z, D[j: x ↦ y]⟩`. -/
theorem compressAt_single_of_lookup_eq_none (j : κ) (x : Fin (s j)) (z : X) (D : DbReg s)
    (hx : (D j).lookup x = none) :
    compressAt s X j x (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((s j - (D j).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ (D j).image),
          EuclideanSpace.single (z, Function.update D j ((D j).set x y)) 1 := by
  rw [compressAt_single_eq_embedRegAt, pC_single_of_not_mem x (D j)
    ((Database.lookup_eq_none _ _).mp hx), plusState, map_smul, map_sum]
  simp only [embedRegAt_single, Complex.ofReal_inv]

/-- **The compression on a basis state with the point defined**: with `D⁻ = D[j: x ↦ ⊥]` and
`r = |D⁻_j|`, `pC_x |z, D⟩ = (s_j − r)^{-1/2} |z, D⁻⟩ + |z, D⟩ −
(s_j − r)^{-1} ∑_{y free in D⁻} |z, D⁻[j: x ↦ y]⟩`. -/
theorem compressAt_single_of_lookup_eq_some (j : κ) (x : Fin (s j)) (z : X) (D : DbReg s)
    {y₀ : Fin (s j)} (hx : (D j).lookup x = some y₀) :
    compressAt s X j x (EuclideanSpace.single (z, D) 1) =
      (((Real.sqrt ((s j - ((D j).erase x).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          EuclideanSpace.single (z, Function.update D j ((D j).erase x)) 1 +
        EuclideanSpace.single (z, D) 1 -
        ((((s j - ((D j).erase x).size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ y ∈ Finset.univ.filter (fun y => y ∉ ((D j).erase x).image),
            EuclideanSpace.single (z, Function.update D j (((D j).erase x).set x y)) 1 := by
  have hmem : (x, y₀) ∈ (D j).edges := (Database.lookup_eq_some _ _ _).mp hx
  have hset : ((D j).erase x).set x y₀ = D j := Database.set_erase_of_mem _ x y₀ hmem
  rw [compressAt_single_eq_embedRegAt, ← hset, pC_single_set x y₀ ((D j).erase x)
    (Database.erase_undefined _ x) (Database.erased_value_fresh _ x y₀ hmem), hset, plusState]
  simp only [map_add, map_sub, map_smul, map_sum, embedRegAt_single, Function.update_eq_self]
  set k : ℝ := ((s j - ((D j).erase x).size : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hc : ((Real.sqrt k : ℂ))⁻¹ * ((Real.sqrt k : ℂ))⁻¹ = ((k⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hk0, Complex.ofReal_inv]
  rw [smul_smul, hc]
  simp only [Complex.ofReal_inv]
  abel

end

section

/-! ### Views of an edge register and the size of the standard boundary -/

variable {n ℓ : ℕ}

/-- Writing an entry through a view of an edge register sets that entry of the view. -/
theorem regView_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) :
    regView (setView D b inv e f) b inv = (regView D b inv).set e f := by
  cases inv <;> simp [regView, setView]

/-- Writing through a view of an edge register keeps the label register. -/
theorem setView_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) : setView D b inv e f none = D none := by
  simp [setView]

/-- The number of points in one column. -/
theorem card_colPts_singleton (hn : 2 ≤ n) {c : ℕ} (hc : 0 < c) (hcn : c ≤ 2 * n + 1) :
    (colPts n {c}).card = 2 ^ min c (2 * n + 1 - c) := by
  rw [← SVert.card_col c hcn]
  have get (x : Pt n) (hx : x ∈ colPts n {c}) : ∃ v, ptVert x = some v ∧ v.col = c := by
    simpa [colPts] using hx
  apply Finset.card_bij (fun x hx => (get x hx).choose)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (get x hx).choose_spec.2⟩
  · intro x hx y hy e
    exact ptVert_inj ((get x hx).choose_spec.1.trans (congrArg some e)) (get y hy).choose_spec.1
  · intro v hv
    have hcol := (Finset.mem_filter.mp hv).2
    have hpos : 0 < (v : ℕ) := by
      by_contra! hz
      have he : v = SVert.entrance := Fin.ext (show (v : ℕ) = 0 by omega)
      rw [he, SVert.col_entrance] at hcol
      omega
    have hsize : (v : ℕ) < labelMax n := by
      have h := v.isLt
      have hp : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      have he : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
      unfold treeSize at h
      unfold labelMax
      omega
    let x : Pt n := ⟨v.val - 1, by omega⟩
    have hx : ptVert x = some v := ptVert_eq_some_iff_val.mpr (by dsimp [x]; omega)
    have hmem : x ∈ colPts n {c} := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, v, hx, Finset.mem_singleton.mpr hcol⟩
    exact ⟨x, hmem, Option.some.inj ((get x hmem).choose_spec.1.symm.trans hx)⟩

/-- The points of a disjoint union of columns. -/
theorem card_colPts_insert (c : ℕ) (S : Finset ℕ) (hc : c ∉ S) :
    (colPts n (insert c S)).card = (colPts n {c}).card + (colPts n S).card := by
  have he : colPts n (insert c S) = colPts n {c} ∪ colPts n S := by
    ext x
    simp only [colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union]
    aesop
  rw [he]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, he⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨v, hv, hvS⟩ := (Finset.mem_filter.mp hx').2
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  exact hc ((Finset.mem_singleton.mp he) ▸ hvS)

/-- **`|V_bd| = 9 · 2^{n − ℓ − 1}`**. -/
theorem card_bdPts (hn : 16 ≤ n) (hl : 2 ≤ ℓ) (hu : ℓ ≤ n - 4) :
    (bdPts n ℓ).card = 9 * 2 ^ (n - ℓ - 1) := by
  unfold bdPts
  rw [card_colPts_insert _ _ (by simp; omega), card_colPts_insert _ _ (by simp; omega),
    card_colPts_insert _ _ (by simp)]
  rw [card_colPts_singleton (by omega) (by omega) (by omega),
    card_colPts_singleton (by omega) (by omega) (by omega),
    card_colPts_singleton (by omega) (by omega) (by omega),
    card_colPts_singleton (by omega) (by omega) (by omega)]
  rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
    min_eq_right (by omega)]
  have h1 : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  have h2 : 2 ^ (2 * n + 1 - (n + ℓ)) = 2 ^ (n - ℓ) * 2 := by
    rw [show 2 * n + 1 - (n + ℓ) = (n - ℓ) + 1 by omega, pow_succ]
  rw [show 2 * n + 1 - (n + ℓ + 1) = n - ℓ by omega, h2, h1]
  omega

end

end QuantumQueryProblems.WeldedTrees.Good
