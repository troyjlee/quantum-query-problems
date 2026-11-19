import QuantumQueryProblems.WeldedTrees.Good.Transfer

/-!
# LabelOps (WT5)

Proof-only tools for WT5, Lemmas 4.7 and 4.8: the label compressions and the answer operator on good
vectors.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker L48A. -/

section
variable {n ℓ : ℕ}

/-- Under two good assignments of one description, the label register agrees at every point
outside `V_mid`. -/
private theorem l48a_label_lookup_eq {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) {y : Pt n}
    (hy : y ∉ regionPts n ℓ \ bdPts n ℓ) : (I none).lookup y = (J none).lookup y := by
  by_cases h : ∃ u, ϕ u = y
  · obtain ⟨u, hu⟩ := h
    have hu' : ψ u = y := (stable_occupancy hy hϕ hψ u).mp hu
    calc (I none).lookup y = (I none).lookup (ϕ u) := by rw [hu]
      _ = D.H.lab u := label_lookup_of_isDbOf hϕ.2.2.2 hI u
      _ = (J none).lookup (ψ u) := (label_lookup_of_isDbOf hψ.2.2.2 hJ u).symm
      _ = (J none).lookup y := by rw [hu']
  · simp only [not_exists] at h
    have h' : ∀ u, ψ u ≠ y := fun u hu => h u ((stable_occupancy hy hϕ hψ u).mpr hu)
    rw [label_lookup_eq_none_of_isDbOf hI h, label_lookup_eq_none_of_isDbOf hJ h']

/-- `L(w)` agrees under two good assignments when `w` is not a point of `V_mid`. -/
private theorem l48a_bind_labelVal_eq {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J)
    {o : Option (Label n)}
    (ho : ∀ w y, o = some w → ptOfLabel? w = some y → y ∉ regionPts n ℓ \ bdPts n ℓ) :
    o.bind (labelVal I) = o.bind (labelVal J) := by
  cases o with
  | none => rfl
  | some w =>
    simp only [Option.bind_some, labelVal]
    cases hw : ptOfLabel? w with
    | none => rfl
    | some y =>
      dsimp only
      rw [l48a_label_lookup_eq hϕ hψ hI hJ (ho w y rfl hw)]

/-- **The answer of `P` is constant on the support of a good vector** [WT26, proof of
Lemma 4.8]: `L(sF(l, α, L, C))` is the same for the databases of all good assignments of one
description. -/
theorem sF_bind_labelVal_eq_of_goodAsg (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J)
    (l : Label n) (α : Color) :
    (sF I l α).bind (labelVal I) = (sF J l α).bind (labelVal J) := by
  unfold sF labelInv
  cases hl : ptOfLabel? l with
  | none =>
    simp only [Option.bind_some]
    rw [nbC_zero_eq hn hℓn α I J]
    exact l48a_bind_labelVal_eq hϕ hψ hI hJ fun w y hw hy =>
      nbC_zero_not_mem_mid hn hℓ2 hℓn J hw hy
  | some p =>
    dsimp only
    by_cases hp : ∃ u, D.H.lab u = some p
    · obtain ⟨u, hu⟩ := hp
      rw [label_inverse_lookup_of_isDbOf hI hu, label_inverse_lookup_of_isDbOf hJ hu]
      simp only [Option.map_some, Option.bind_some]
      cases hnb : D.H.nb u α with
      | some y =>
        rw [nbC_of_isDbOf_some (valid_of_goodAsg hϕ) hI hnb,
          nbC_of_isDbOf_some (valid_of_goodAsg hψ) hJ hnb]
        simp only [Option.bind_some, labelVal, ptOfLabel?_labelOfPt,
          label_lookup_of_isDbOf hϕ.2.2.2 hI, label_lookup_of_isDbOf hψ.2.2.2 hJ]
      | none =>
        by_cases hmid : ϕ u ∈ regionPts n ℓ \ bdPts n ℓ
        · have hψmid : ψ u ∈ regionPts n ℓ \ bdPts n ℓ := by
            by_contra hc
            obtain ⟨_, _, _, hpin⟩ := pinned_outside_mid hψ u hc
            exact hc (hpin ϕ hϕ ▸ hmid)
          rw [nbC_of_isDbOf_none (valid_of_goodAsg hϕ) hI hnb
              (slot_ne_none_of_mem_mid hn hℓ2 hℓn hmid α),
            nbC_of_isDbOf_none (valid_of_goodAsg hψ) hJ hnb
              (slot_ne_none_of_mem_mid hn hℓ2 hℓn hψmid α)]
          rfl
        · obtain ⟨_, _, _, hpin⟩ := pinned_outside_mid hϕ u hmid
          have hu' : ψ u = ϕ u := hpin ψ hψ
          rw [hu']
          by_cases hs : slot (ℓ := ℓ) (ϕ u) α = none
          · rw [nbC_eq_of_slot_eq_none hs I J]
            exact l48a_bind_labelVal_eq hϕ hψ hI hJ fun w y hw hy =>
              nbC_not_mem_mid_of_slot_eq_none hn hℓ2 hℓn hs J hw hy
          · have hJ' := nbC_of_isDbOf_none (valid_of_goodAsg hψ) hJ hnb (hu' ▸ hs)
            rw [hu'] at hJ'
            rw [nbC_of_isDbOf_none (valid_of_goodAsg hϕ) hI hnb hs, hJ']
            rfl
    · simp only [not_exists] at hp
      rw [label_inverse_lookup_eq_none_of_isDbOf hI hp,
        label_inverse_lookup_eq_none_of_isDbOf hJ hp]
      rfl

/-- **The word XORed by `P` is constant on the support of a good vector** [WT26, proof of
Lemma 4.8]. -/
theorem answerWord_eq_of_goodAsg (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ (bdPts n ℓ) D ϕ) (hψ : GoodAsg ℓ (bdPts n ℓ) D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J)
    (i : Option (Query n)) : answerWord i I = answerWord i J := by
  unfold answerWord
  rcases queryOfIdx i with _ | ⟨l, α⟩
  · rfl
  · dsimp only
    rw [sF_bind_labelVal_eq_of_goodAsg hn hℓ2 hℓn hϕ hψ hI hJ l α]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **`P` maps `G(t)` into itself** [WT26, Lemma 4.8]: slice by slice, `P` is a sum of
database projections onto the sets where the XORed word takes a given value, and these keep the
good space since the word is constant on the support of every canonical good vector. -/
theorem answerXor_mem_goodSpaceW (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    {z : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hz : z ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) :
    answerXor n ℓ W z ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t := by
  set g : DbReg (regSize n ℓ) → Equiv.Perm (QB n W) := fun D =>
    Equiv.prodShear (Equiv.refl (Option (Query n))) fun i =>
      Equiv.prodCongr (Equiv.optionCongr (BasisLookup.xorPerm (answerWord i D)))
        (Equiv.refl W) with hg
  have hconst : ∀ (D : Desc n) (ϕ ψ : Fin D.m → Pt n) (I J : DbReg (regSize n ℓ)),
      GoodAsg ℓ (bdPts n ℓ) D ϕ → GoodAsg ℓ (bdPts n ℓ) D ψ → IsDbOf D.H ϕ I →
        IsDbOf D.H ψ J → g I = g J := by
    intro D ϕ ψ I J hϕ hψ hI hJ
    simp only [hg, answerWord_eq_of_goodAsg hn hℓ2 hℓn hϕ hψ hI hJ]
  refine mem_goodSpaceW_iff.mpr fun x' => ?_
  have key : slice x' (answerXor n ℓ W z) = ∑ x, slice x
      (diagProj (fun p : QB n W × DbReg (regSize n ℓ) => (g p.2).symm x' = x) z) := by
    ext D
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, diagProj_apply]
    rw [Fintype.sum_ite_eq]
    rfl
  rw [key]
  refine Submodule.sum_mem _ fun x _ => ?_
  refine mem_goodSpaceW_iff.mp
    (diagProj_mem_goodSpaceW_of_const (P := fun D => (g D).symm x' = x) ?_ hz) x
  intro D ϕ ψ I J hϕ hψ hI hJ
  rw [hconst D ϕ ψ I J hϕ hψ hI hJ]

end

/-! From worker L48F. -/

section
variable {n ℓ : ℕ}

/-! #### Linear combinations over the good assignments -/

/-- The linear combination `∑_{ϕ good} √μ(ϕ) ∑_{I = I_ϕ} f(ϕ, I)` (the shape of the canonical
good vector, with `|I_ϕ⟩` replaced by `f(ϕ, I_ϕ)`). -/
private def l48fVec (ℓ : ℕ) {E : Type*} [AddCommGroup E] [Module ℂ E] (D : Desc n)
    (f : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) : E :=
  ∑ ϕ, if GoodAsg ℓ (bdPts n ℓ) D ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
      ∑ I, (if IsDbOf D.H ϕ I then f ϕ I else 0)
    else 0

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

private theorem l48fVec_map {F : Type*} [FunLike F E E'] [LinearMapClass F ℂ E E'] (T : F)
    (D : Desc n) (f : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    T (l48fVec ℓ D f) = l48fVec ℓ D fun ϕ I => T (f ϕ I) := by
  unfold l48fVec
  simp only [map_sum, apply_ite T, map_smul, map_zero]

private theorem l48fVec_congr (D : Desc n) {f g : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E}
    (h : ∀ ϕ I, GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I → f ϕ I = g ϕ I) :
    l48fVec ℓ D f = l48fVec ℓ D g := by
  unfold l48fVec
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hg
  · congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · exact h ϕ I hg hI
    · rfl
  · rfl

private theorem l48fVec_smul (D : Desc n) (c : ℂ)
    (f : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    l48fVec ℓ D (fun ϕ I => c • f ϕ I) = c • l48fVec ℓ D f := by
  unfold l48fVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hg
  · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · rw [smul_comm]
    · simp
  · simp

private theorem l48fVec_add (D : Desc n) (f g : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    l48fVec ℓ D (fun ϕ I => f ϕ I + g ϕ I) = l48fVec ℓ D f + l48fVec ℓ D g := by
  unfold l48fVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hg
  · rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · rfl
    · simp
  · simp

private theorem l48fVec_sub (D : Desc n) (f g : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    l48fVec ℓ D (fun ϕ I => f ϕ I - g ϕ I) = l48fVec ℓ D f - l48fVec ℓ D g := by
  unfold l48fVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hg
  · rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · rfl
    · simp
  · simp

private theorem l48fVec_sum {κ : Type*} (S : Finset κ) (D : Desc n)
    (f : κ → (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    l48fVec ℓ D (fun ϕ I => ∑ q ∈ S, f q ϕ I) = ∑ q ∈ S, l48fVec ℓ D (f q) := by
  unfold l48fVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hg
  · rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · rfl
    · simp
  · simp

private theorem l48fVec_zero (D : Desc n) :
    l48fVec ℓ D (fun _ _ => (0 : E)) = 0 := by
  unfold l48fVec
  simp

/-- The canonical good vector in the form `l48fVec`. -/
private theorem l48f_goodVec_eq (D : Desc n) :
    goodVec ℓ (bdPts n ℓ) D = l48fVec ℓ D fun _ I => EuclideanSpace.single I (1 : ℂ) := rfl

/-! #### Embedding at one algorithm basis state -/

/-- `g ↦ |x⟩ ⊗ g`. -/
private def l48fEmbed {X Y : Type*} [Fintype X] [Fintype Y] (x : X) :
    EuclideanSpace ℂ Y →ₗ[ℂ] EuclideanSpace ℂ (X × Y) where
  toFun g := WithLp.toLp 2 fun p => if p.1 = x then g p.2 else 0
  map_add' g h := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c g := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private theorem l48fEmbed_apply {X Y : Type*} [Fintype X] [Fintype Y] (x : X)
    (g : EuclideanSpace ℂ Y) (p : X × Y) :
    l48fEmbed x g p = if p.1 = x then g p.2 else 0 := rfl

private theorem l48fEmbed_single {X Y : Type*} [Fintype X] [Fintype Y] (x : X) (y : Y) (c : ℂ) :
    l48fEmbed x (EuclideanSpace.single y c) = EuclideanSpace.single (x, y) c := by
  ext p
  rw [l48fEmbed_apply]
  obtain ⟨p1, p2⟩ := p
  by_cases h1 : p1 = x
  · subst h1
    by_cases h2 : p2 = y
    · subst h2
      simp
    · simp [h2]
  · simp [h1]

private theorem l48f_sum_embed_slice {X Y : Type*} [Fintype X] [Fintype Y]
    (ψ : EuclideanSpace ℂ (X × Y)) : ψ = ∑ x, l48fEmbed x (slice x ψ) := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [l48fEmbed_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [slice]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem l48fEmbed_mem {X : Type} [Fintype X] {t : ℕ} (x : X)
    {g : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hg : g ∈ goodSpace ℓ (bdPts n ℓ) t) :
    l48fEmbed x g ∈ goodSpaceW X ℓ (bdPts n ℓ) t := by
  rw [mem_goodSpaceW_iff]
  intro x'
  by_cases hx : x' = x
  · subst hx
    convert hg using 1
    ext y
    simp [slice, l48fEmbed_apply]
  · convert (goodSpace ℓ (bdPts n ℓ) t).zero_mem using 1
    ext y
    simp [slice, l48fEmbed_apply, hx]

end

/-! From worker L48F. -/

section

/-! #### The forward-label compression on a basis state -/

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

private theorem l48f_diagProj_single {Y : Type*} [Fintype Y] (b y : Y) (c : ℂ) :
    diagProj (fun z => z = b) (EuclideanSpace.single y c) =
      if y = b then EuclideanSpace.single y c else 0 := by
  ext z
  rw [diagProj_apply]
  by_cases hy : y = b
  · subst hy
    by_cases hz : z = y
    · simp [hz]
    · simp [hz]
  · by_cases hz : z = b
    · subst hz
      simp [hy, Ne.symm hy]
    · simp [hy, hz]

private theorem l48f_basisCtrl_single {Y : Type*} [Fintype Y]
    (op : Y → (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)) (y : Y) (c : ℂ) :
    basisCtrl op (EuclideanSpace.single y c) = op y (EuclideanSpace.single y c) := by
  rw [basisCtrl_apply, Finset.sum_eq_single y]
  · rw [l48f_diagProj_single, ite_eq_left rfl]
  · intro b _ hb
    rw [l48f_diagProj_single, ite_eq_right (Ne.symm hb), map_zero]
  · simp

private theorem l48f_single_comp (x : QB n W) (I : DbReg (regSize n ℓ)) {l : Label n}
    {α : Color} {w : Label n} {xw : Pt n} (hq : queryOf x = some (l, α))
    (hs : sF I l α = some w) (hne : some w ≠ labelInv I l) (hx : ptOfLabel? w = some xw) :
    forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1) =
      compressAt (regSize n ℓ) (QB n W) none xw (EuclideanSpace.single (x, I) 1) := by
  unfold forLabelComp
  rw [l48f_basisCtrl_single]
  simp only [hq, hs, hne, hx, ↓reduceIte, compressReg_false]

private theorem l48f_single_id (x : QB n W) (I : DbReg (regSize n ℓ))
    (h : ∀ l α w xw, queryOf x = some (l, α) → sF I l α = some w → some w ≠ labelInv I l →
      ptOfLabel? w = some xw → False) :
    forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1) = EuclideanSpace.single (x, I) 1 := by
  unfold forLabelComp
  rw [l48f_basisCtrl_single]
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · rfl
  · rcases hs : sF I l α with _ | w
    · simp only [hs]
      rfl
    · by_cases hne : some w = labelInv I l
      · simp only [hs]
        rw [ite_eq_left hne]
        rfl
      · rcases hx : ptOfLabel? w with _ | xw
        · simp only [hs, hne, hx, ↓reduceIte]
          rfl
        · exact (h l α w xw hq hs hne hx).elim

end

/-! From worker L48F. -/

section
variable {n ℓ m : ℕ}

/-! #### Database facts -/

private theorem l48f_size_eq {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) :
    (I none).size = H.numLabels := by
  rw [Database.size_eq_card_edges, hI.1, card_labRecs hϕ]

private theorem l48f_mem_image_iff {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (q : Pt n) :
    q ∈ (I none).image ↔ ∃ u, H.lab u = some q := by
  rw [Database.mem_image, hI.1]
  simp only [mem_labRecs_iff]
  constructor
  · rintro ⟨_, u, _, hu⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨ϕ u, u, rfl, hu⟩

private theorem l48f_mem_erase_image_iff {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (y : Fin m)
    (q : Pt n) : q ∈ ((I none).erase (ϕ y)).image ↔ ∃ u, u ≠ y ∧ H.lab u = some q := by
  rw [Database.mem_image]
  simp only [Database.mem_erase, hI.1, mem_labRecs_iff]
  constructor
  · rintro ⟨_, ⟨u, rfl, hu⟩, hne⟩
    exact ⟨u, fun h => hne (h ▸ rfl), hu⟩
  · rintro ⟨u, hne, hu⟩
    exact ⟨ϕ u, ⟨u, rfl, hu⟩, fun h => hne (hϕ h)⟩

private theorem l48f_erase_size_eq {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {y : Fin m}
    {q₀ : Pt n} (hy : H.lab y = some q₀) :
    ((I none).erase (ϕ y)).size = H.numLabels - 1 := by
  have hmem : ϕ y ∈ (I none).domain := by
    rw [Database.mem_domain]
    exact ⟨q₀, by rw [hI.1, mem_labRecs_iff]; exact ⟨y, rfl, hy⟩⟩
  rw [Database.size, Database.erase_domain, Finset.card_erase_of_mem hmem, ← Database.size,
    l48f_size_eq hϕ hI]

private theorem l48f_set_erase {N : ℕ} (J : Database N) (x q : Fin N) :
    (J.erase x).set x q = J.set x q := by
  ext ⟨a, b⟩
  simp only [Database.mem_set, Database.mem_erase]
  tauto

private theorem l48f_labelInv_of_lab {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {l : Label n} {p : Pt n}
    (hp : ptOfLabel? l = some p) {u : Fin m} (hu : H.lab u = some p) :
    labelInv I l = some (labelOfPt (ϕ u)) := by
  unfold labelInv
  simp only [hp, label_inverse_lookup_of_isDbOf hI hu, Option.map_some]

private theorem l48f_labelInv_of_not_lab {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {l : Label n} {p : Pt n}
    (hp : ptOfLabel? l = some p) (h : ∀ u, H.lab u ≠ some p) : labelInv I l = none := by
  unfold labelInv
  simp only [hp, label_inverse_lookup_eq_none_of_isDbOf hI h, Option.map_none]

private theorem l48f_labelInv_zero (I : DbReg (regSize n ℓ)) {l : Label n}
    (hp : ptOfLabel? l = none) : labelInv I l = some 0 := by
  unfold labelInv
  simp only [hp]

private theorem l48f_ptOfLabel_labelOfPt (x : Pt n) : ptOfLabel? (labelOfPt x) = some x := by
  simp [ptOfLabel?, labelOfPt]

/-- A vertex placed outside `V_mid` by a good assignment sits where the reference assignment
puts it. -/
private theorem l48f_phi0_eq {D : Desc n} {ϕ : Fin D.m → Pt n}
    (hg : GoodAsg ℓ (bdPts n ℓ) D ϕ) {y : Fin D.m} (hout : ϕ y ∉ regionPts n ℓ \ bdPts n ℓ) :
    D.ϕ₀ y = ϕ y := by
  obtain ⟨r, hr, hyr, -⟩ := pinned_outside_mid hg y hout
  have h := congrArg (fun d : FixedData n D.m => d.2 y) (hg.2.1 r hr)
  simp only [fixedData] at h
  rw [ite_eq_left (treeComp_subset_fixSet _ _ _ hyr)] at h
  by_cases h' : y ∈ fixSet D.H D.ϕ₀ r
  · rw [ite_eq_left h'] at h
    exact (Option.some.inj h).symm
  · rw [ite_eq_right h'] at h
    exact absurd h (Option.some_ne_none _)

end

/-! From worker L48F. -/

section
variable {n ℓ : ℕ} {W : Type} [Fintype W]

/-! #### The three kinds of terms -/

private theorem l48fEmbed_single_db (x : QB n W) (I : DbReg (regSize n ℓ)) :
    l48fEmbed x (EuclideanSpace.single I (1 : ℂ)) = EuclideanSpace.single (x, I) 1 := by
  ext p
  rw [l48fEmbed_apply]
  obtain ⟨p1, p2⟩ := p
  by_cases h1 : p1 = x
  · subst h1
    by_cases h2 : p2 = I
    · subst h2
      simp
    · simp [h2]
  · simp [h1]

private theorem l48f_compress_none (x : QB n W) (I : DbReg (regSize n ℓ)) (z : Pt n)
    (hz : (I none).lookup z = none) :
    compressAt (regSize n ℓ) (QB n W) none z (EuclideanSpace.single (x, I) 1) =
      (((Real.sqrt ((regSize n ℓ none - (I none).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ (I none).image),
          EuclideanSpace.single (x, Function.update I none ((I none).set z y)) 1 := by
  convert compressAt_single_of_lookup_eq_none (s := regSize n ℓ) (X := QB n W) none z x I hz

private theorem l48f_compress_some (x : QB n W) (I : DbReg (regSize n ℓ)) (z : Pt n)
    {y₀ : Pt n} (hz : (I none).lookup z = some y₀) :
    compressAt (regSize n ℓ) (QB n W) none z (EuclideanSpace.single (x, I) 1) =
      (((Real.sqrt ((regSize n ℓ none - ((I none).erase z).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          EuclideanSpace.single (x, Function.update I none ((I none).erase z)) 1 +
        EuclideanSpace.single (x, I) 1 -
        ((((regSize n ℓ none - ((I none).erase z).size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ y ∈ Finset.univ.filter (fun y => y ∉ ((I none).erase z).image),
            EuclideanSpace.single (x, Function.update I none (((I none).erase z).set z y)) 1 := by
  convert compressAt_single_of_lookup_eq_some (s := regSize n ℓ) (X := QB n W) none z x I hz

private theorem l48fVec_single_mem (x : QB n W) (D : Desc n) {t : ℕ}
    {G : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → DbReg (regSize n ℓ)}
    (hG : l48fVec ℓ D (fun ϕ I => EuclideanSpace.single (G ϕ I) (1 : ℂ)) ∈
      goodSpace ℓ (bdPts n ℓ) t) :
    l48fVec ℓ D (fun ϕ I => EuclideanSpace.single (x, G ϕ I) (1 : ℂ)) ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) t := by
  have h := l48fEmbed_mem x hG
  rw [l48fVec_map (l48fEmbed x)] at h
  simpa only [l48fEmbed_single_db] using h

private theorem l48fVec_of_and {E : Type*} [AddCommGroup E] [Module ℂ E] (D : Desc n)
    (xw : Pt n) (hP : ∀ ϕ, GoodAsg ℓ (bdPts n ℓ) D ϕ → ∀ u, ϕ u ≠ xw)
    (f : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → E) :
    (∑ ϕ, if GoodAsg ℓ (bdPts n ℓ) D ϕ ∧ ∀ u, ϕ u ≠ xw then
        ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) • ∑ I, (if IsDbOf D.H ϕ I then f ϕ I else 0)
      else 0) = l48fVec ℓ D f := by
  unfold l48fVec
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases hg : GoodAsg ℓ (bdPts n ℓ) D ϕ
  · rw [ite_eq_left ⟨hg, hP ϕ hg⟩, ite_eq_left hg]
  · rw [ite_eq_right (fun h => hg h.1), ite_eq_right hg]

/-- **Compression at the location of a vertex `y`**: the label of `y` is removed, kept, or
replaced by a free label. -/
private theorem l48f_vertex_mem (x : QB n W) (D : Desc n) {t : ℕ} (ht : D.H.records ≤ t)
    (y : Fin D.m) (hy : (∃ α, D.H.nb y α ≠ none) ∨ D.ϕ₀ y ∉ regionPts n ℓ \ bdPts n ℓ) :
    l48fVec ℓ D (fun ϕ I => compressAt (regSize n ℓ) (QB n W) none (ϕ y)
        (EuclideanSpace.single (x, I) 1)) ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  rcases hlab : D.H.lab y with _ | q₀
  · set c : ℂ := (((Real.sqrt ((regSize n ℓ none - D.H.numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
    set S : Finset (Pt n) := Finset.univ.filter fun q => ¬ ∃ u, D.H.lab u = some q with hS
    have hcongr : l48fVec ℓ D (fun ϕ I => compressAt (regSize n ℓ) (QB n W) none (ϕ y)
        (EuclideanSpace.single (x, I) 1)) = l48fVec ℓ D (fun ϕ I => c • ∑ q ∈ S,
          EuclideanSpace.single (x, Function.update I none ((I none).update (ϕ y) (some q)))
            (1 : ℂ)) := by
      refine l48fVec_congr D fun ϕ I hg hI => ?_
      have hinj := hg.2.2.2
      rw [l48f_compress_none x I (ϕ y) (by rw [label_lookup_of_isDbOf hinj hI, hlab]),
        l48f_size_eq hinj hI]
      congr 1
      refine Finset.sum_congr ?_ fun q _ => rfl
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, l48f_mem_image_iff hI]
    rw [hcongr, l48fVec_smul, l48fVec_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_)
    rw [hS, Finset.mem_filter] at hq
    refine l48fVec_single_mem x D
      (G := fun ϕ I => Function.update I none ((I none).update (ϕ y) (some q))) ?_
    refine relabel_mem_goodSpace (bdPts n ℓ) D y (some q) ?_ (Or.inl (Option.some_ne_none _)) ?_
    · rintro q' hq' u - hu
      cases hq'
      exact hq.2 ⟨u, hu⟩
    · simp only [hlab, ↓reduceIte, reduceCtorEq]
      omega
  · set c₁ : ℂ :=
      (((Real.sqrt ((regSize n ℓ none - (D.H.numLabels - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
    set c₂ : ℂ := ((((regSize n ℓ none - (D.H.numLabels - 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    set S : Finset (Pt n) :=
      Finset.univ.filter fun q => ¬ ∃ u, u ≠ y ∧ D.H.lab u = some q with hS
    have hcongr : l48fVec ℓ D (fun ϕ I => compressAt (regSize n ℓ) (QB n W) none (ϕ y)
        (EuclideanSpace.single (x, I) 1)) = l48fVec ℓ D (fun ϕ I =>
          c₁ • EuclideanSpace.single (x, Function.update I none ((I none).erase (ϕ y))) (1 : ℂ) +
            EuclideanSpace.single (x, I) 1 -
          c₂ • ∑ q ∈ S, EuclideanSpace.single
            (x, Function.update I none ((I none).update (ϕ y) (some q))) (1 : ℂ)) := by
      refine l48fVec_congr D fun ϕ I hg hI => ?_
      have hinj := hg.2.2.2
      rw [l48f_compress_some x I (ϕ y) (y₀ := q₀) (by rw [label_lookup_of_isDbOf hinj hI, hlab]),
        l48f_erase_size_eq hinj hI hlab]
      congr 2
      refine Finset.sum_congr ?_ fun q _ => ?_
      · ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS,
          l48f_mem_erase_image_iff hinj hI]
      · rw [l48f_set_erase]
        rfl
    rw [hcongr, l48fVec_sub, l48fVec_add, l48fVec_smul, l48fVec_smul, l48fVec_sum]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_))
    · refine l48fVec_single_mem x D
        (G := fun ϕ I => Function.update I none ((I none).erase (ϕ y))) ?_
      by_cases he : ∃ α, D.H.nb y α ≠ none
      · refine relabel_mem_goodSpace (bdPts n ℓ) D y none (fun q' hq' => by cases hq')
          (Or.inr he) ?_
        simp only [hlab, reduceCtorEq, ↓reduceIte]
        omega
      · push Not at he
        exact removeIso_mem_goodSpace D y he (hy.resolve_left (by simpa using he))
          (by omega)
    · refine l48fVec_single_mem x D (G := fun _ I => I) ?_
      rw [← l48f_goodVec_eq]
      exact Submodule.subset_span ⟨D, by omega, rfl⟩
    · rw [hS, Finset.mem_filter] at hq
      refine l48fVec_single_mem x D
        (G := fun ϕ I => Function.update I none ((I none).update (ϕ y) (some q))) ?_
      refine relabel_mem_goodSpace (bdPts n ℓ) D y (some q) ?_ (Or.inl (Option.some_ne_none _))
        ?_
      · rintro q' hq' u hu hu'
        cases hq'
        exact hq.2 ⟨u, hu, hu'⟩
      · simp only [hlab, reduceCtorEq, ↓reduceIte]
        omega

/-- **Compression at a free point**: an isolated labelled vertex is added there. -/
private theorem l48f_free_mem (x : QB n W) (D : Desc n) {t : ℕ} (ht : D.H.records ≤ t)
    (xw : Pt n) (hfree : ∀ ϕ, GoodAsg ℓ (bdPts n ℓ) D ϕ → ∀ u, ϕ u ≠ xw) :
    l48fVec ℓ D (fun _ I => compressAt (regSize n ℓ) (QB n W) none xw
        (EuclideanSpace.single (x, I) 1)) ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  set c : ℂ := (((Real.sqrt ((regSize n ℓ none - D.H.numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  set S : Finset (Pt n) := Finset.univ.filter fun q => ¬ ∃ u, D.H.lab u = some q with hS
  have hcongr : l48fVec ℓ D (fun _ I => compressAt (regSize n ℓ) (QB n W) none xw
      (EuclideanSpace.single (x, I) 1)) = l48fVec ℓ D (fun _ I => c • ∑ q ∈ S,
        EuclideanSpace.single (x, Function.update I none ((I none).set xw q)) (1 : ℂ)) := by
    refine l48fVec_congr D fun ϕ I hg hI => ?_
    have hinj := hg.2.2.2
    rw [l48f_compress_none x I xw (label_lookup_eq_none_of_isDbOf hI (hfree ϕ hg)),
      l48f_size_eq hinj hI]
    congr 1
    refine Finset.sum_congr ?_ fun q _ => rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, l48f_mem_image_iff hI]
  rw [hcongr, l48fVec_smul, l48fVec_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq => ?_)
  rw [hS, Finset.mem_filter] at hq
  refine l48fVec_single_mem x D (G := fun _ I => Function.update I none ((I none).set xw q)) ?_
  have h := addIso_mem_goodSpace (ℓ := ℓ) (bdPts n ℓ) D q xw (fun u hu => hq.2 ⟨u, hu⟩)
    (by omega : D.H.records + 1 ≤ t + 1)
  rwa [l48fVec_of_and D xw hfree] at h

end

/-! From worker L48F. -/

section
variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The identity terms: the canonical good vector itself. -/
private theorem l48f_mem_of_id (x : QB n W) (D : Desc n) {t : ℕ} (ht : D.H.records ≤ t)
    (h : ∀ ϕ I, GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
      forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1) = EuclideanSpace.single (x, I) 1) :
    l48fVec ℓ D (fun _ I => forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1)) ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  rw [l48fVec_congr D h]
  refine l48fVec_single_mem x D (G := fun _ I => I) ?_
  rw [← l48f_goodVec_eq]
  exact Submodule.subset_span ⟨D, by omega, rfl⟩

end

/-! From worker L48F. -/

section
variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-! #### Case analysis on one canonical good vector -/

/-- **Compression at a point outside `V_mid` determined by the description** (the queried
vertex is the entrance, or its queried edge is not permuted): the point is occupied by the same
vertex under every good assignment, or by none. -/
private theorem l48f_fixed_mem (x : QB n W) (D : Desc n) {t : ℕ} (ht : D.H.records ≤ t)
    {l : Label n} {α : Color} (hq : queryOf x = some (l, α)) {ϕ₁ : Fin D.m → Pt n}
    (hg₁ : GoodAsg ℓ (bdPts n ℓ) D ϕ₁) (v₀ : Label n) (w : Option (Label n))
    (hinv : ∀ ϕ (I : DbReg (regSize n ℓ)), GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
      labelInv I l = some v₀)
    (hsF : ∀ ϕ (I : DbReg (regSize n ℓ)), GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
      sF I l α = w)
    (hmid : ∀ w' xw, w = some w' → ptOfLabel? w' = some xw →
      xw ∉ regionPts n ℓ \ bdPts n ℓ) :
    l48fVec ℓ D (fun _ I => forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1)) ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  by_cases hc : ∃ w' xw, w = some w' ∧ some w' ≠ some v₀ ∧ ptOfLabel? w' = some xw
  · obtain ⟨w', xw, hw, hne, hxw⟩ := hc
    have hcomp : ∀ ϕ I, GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
        forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1) =
          compressAt (regSize n ℓ) (QB n W) none xw (EuclideanSpace.single (x, I) 1) :=
      fun ϕ I hg hI => l48f_single_comp x I hq ((hsF ϕ I hg hI).trans hw)
        (by rw [hinv ϕ I hg hI]; exact hne) hxw
    rw [l48fVec_congr D hcomp]
    have hout := hmid w' xw hw hxw
    by_cases hocc : ∃ y, ϕ₁ y = xw
    · obtain ⟨y, hy⟩ := hocc
      have hall : ∀ ϕ, GoodAsg ℓ (bdPts n ℓ) D ϕ → ϕ y = xw :=
        fun ϕ hg => (stable_occupancy hout hg₁ hg y).mp hy
      rw [l48fVec_congr D (g := fun ϕ I => compressAt (regSize n ℓ) (QB n W) none (ϕ y)
        (EuclideanSpace.single (x, I) 1)) fun ϕ I hg _ => by rw [hall ϕ hg]]
      refine l48f_vertex_mem x D ht y (Or.inr ?_)
      rw [l48f_phi0_eq hg₁ (by rw [hy]; exact hout), hy]
      exact hout
    · push Not at hocc
      exact l48f_free_mem x D ht xw fun ϕ hg u h =>
        hocc u ((stable_occupancy hout hg₁ hg u).mpr h)
  · refine l48f_mem_of_id x D ht fun ϕ I hg hI =>
      l48f_single_id x I fun l' α' w'' xw hq' hs hne hx => ?_
    rw [hq, Option.some.injEq, Prod.mk.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    exact hc ⟨w'', xw, (hsF ϕ I hg hI).symm.trans hs, by rwa [← hinv ϕ I hg hI], hx⟩

/-- **[WT26, Lemma 4.8], on one canonical good vector**: `pC^{for}_{lab} (|x⟩ ⊗ |g_D⟩)` is good
with one more record. -/
private theorem l48f_goodVec_mem (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (x : QB n W)
    (D : Desc n) {t : ℕ} (ht : D.H.records ≤ t) :
    forLabelComp n ℓ W (l48fEmbed x (goodVec ℓ (bdPts n ℓ) D)) ∈
      goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  rw [l48f_goodVec_eq, l48fVec_map (l48fEmbed x), l48fVec_map (forLabelComp n ℓ W)]
  simp only [l48fEmbed_single_db]
  by_cases hex : ∃ ϕ₁, GoodAsg ℓ (bdPts n ℓ) D ϕ₁
  swap
  · push Not at hex
    rw [l48fVec_congr D (g := fun _ _ => 0) fun ϕ _ hg _ => (hex ϕ hg).elim, l48fVec_zero]
    exact zero_mem _
  obtain ⟨ϕ₁, hg₁⟩ := hex
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · refine l48f_mem_of_id x D ht fun ϕ I _ _ =>
      l48f_single_id x I fun l' α' w xw hq' => ?_
    rw [hq] at hq'
    cases hq'
  -- the queried label `l`
  have hid : (∀ ϕ (I : DbReg (regSize n ℓ)), GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
      sF I l α = none) →
      l48fVec ℓ D (fun _ I => forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1)) ∈
        goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
    intro hnone
    refine l48f_mem_of_id x D ht fun ϕ I hg hI =>
      l48f_single_id x I fun l' α' w xw hq' hs _ _ => ?_
    rw [hq, Option.some.injEq, Prod.mk.injEq] at hq'
    obtain ⟨rfl, rfl⟩ := hq'
    rw [hnone ϕ I hg hI] at hs
    cases hs
  rcases hp : ptOfLabel? l with _ | p
  · -- the entrance
    refine l48f_fixed_mem x D ht hq hg₁ 0 (nbC (fun _ => Database.empty) 0 α)
      (fun ϕ I _ _ => l48f_labelInv_zero I hp) (fun ϕ I _ _ => ?_)
      (fun w' xw hw hxw => nbC_zero_not_mem_mid hn hℓ2 hℓn _ hw hxw)
    unfold sF
    rw [l48f_labelInv_zero I hp, Option.bind_some]
    exact nbC_zero_eq hn hℓn α I _
  by_cases hlab : ∃ u, D.H.lab u = some p
  swap
  · -- `l ∉ Im(λ)`: `sF = ⊥`
    push Not at hlab
    refine hid fun ϕ I _ hI => ?_
    unfold sF
    rw [l48f_labelInv_of_not_lab hI hp hlab, Option.bind_none]
  obtain ⟨u, hu⟩ := hlab
  rcases hnb : D.H.nb u α with _ | y
  swap
  · -- a recorded edge `(u, y)`: compression at the location of `y`
    have hyu : D.H.nb y α = some u := D.H.nb_symm _ _ _ hnb
    have hcomp : ∀ ϕ I, GoodAsg ℓ (bdPts n ℓ) D ϕ → IsDbOf D.H ϕ I →
        forLabelComp n ℓ W (EuclideanSpace.single (x, I) 1) =
          compressAt (regSize n ℓ) (QB n W) none (ϕ y) (EuclideanSpace.single (x, I) 1) := by
      intro ϕ I hg hI
      refine l48f_single_comp x I hq (w := labelOfPt (ϕ y)) ?_ ?_
        (l48f_ptOfLabel_labelOfPt _)
      · unfold sF
        rw [l48f_labelInv_of_lab hI hp hu, Option.bind_some]
        exact nbC_of_isDbOf_some (valid_of_goodAsg hg) hI hnb
      · rw [l48f_labelInv_of_lab hI hp hu]
        intro h
        have hyu' : y = u := hg.2.2.2 (Fin.succ_injective _ (Option.some.inj h))
        rw [hyu'] at hnb
        exact D.H.nb_irrefl u α hnb
    rw [l48fVec_congr D hcomp]
    exact l48f_vertex_mem x D ht y (Or.inl ⟨α, by rw [hyu]; exact Option.some_ne_none _⟩)
  by_cases hs : slot (ℓ := ℓ) (ϕ₁ u) α = none
  · -- an unpermuted edge: compression at a point outside `V_mid`
    have hout : ϕ₁ u ∉ regionPts n ℓ \ bdPts n ℓ :=
      fun h => slot_ne_none_of_mem_mid hn hℓ2 hℓn h α hs
    obtain ⟨-, -, -, hpin⟩ := pinned_outside_mid hg₁ u hout
    refine l48f_fixed_mem x D ht hq hg₁ (labelOfPt (ϕ₁ u))
      (nbC (fun _ => Database.empty) (labelOfPt (ϕ₁ u)) α)
      (fun ϕ I hg hI => by rw [l48f_labelInv_of_lab hI hp hu, hpin ϕ hg]) (fun ϕ I hg hI => ?_)
      (fun w' xw hw hxw => nbC_not_mem_mid_of_slot_eq_none hn hℓ2 hℓn hs _ hw hxw)
    unfold sF
    rw [l48f_labelInv_of_lab hI hp hu, hpin ϕ hg, Option.bind_some]
    exact nbC_eq_of_slot_eq_none hs I _
  · -- a permuted edge that is not recorded: `sF = ⊥`
    refine hid fun ϕ I hg hI => ?_
    have hs' : slot (ℓ := ℓ) (ϕ u) α ≠ none := by
      intro h0
      have hout : ϕ u ∉ regionPts n ℓ \ bdPts n ℓ :=
        fun h => slot_ne_none_of_mem_mid hn hℓ2 hℓn h α h0
      obtain ⟨-, -, -, hpin⟩ := pinned_outside_mid hg u hout
      exact hs (by rw [hpin ϕ₁ hg₁]; exact h0)
    unfold sF
    rw [l48f_labelInv_of_lab hI hp hu, Option.bind_some]
    exact nbC_of_isDbOf_none (valid_of_goodAsg hg) hI hnb hs'

end

/-! From worker L48F. -/

section
variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **[WT26, Lemma 4.8], forward labels**, as a statement about vectors: the forward-label
compression maps `G(t) ⊗ ℂ^X` into `G(t + 1) ⊗ ℂ^X`. -/
theorem forLabelComp_mem_goodSpaceW (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) :
    forLabelComp n ℓ W ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) := by
  rw [l48f_sum_embed_slice ψ, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  have hle : goodSpace ℓ (bdPts n ℓ) t ≤ (goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1)).comap
      ((forLabelComp n ℓ W).toLinearMap ∘ₗ l48fEmbed x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact l48f_goodVec_mem hn hℓ2 hℓn x D hD
  exact hle (mem_goodSpaceW_iff.mp hψ x)

end

/-! From worker L47. -/

section

/-- Basis expansion of a vector. -/
private theorem l47_eq_sum_single {Y : Type*} [Fintype Y] [DecidableEq Y] (ψ : EuclideanSpace ℂ Y) :
    ψ = ∑ c, ψ c • EuclideanSpace.single c (1 : ℂ) := by
  ext c
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

private theorem l47_supportedOn_smul {Y : Type*} {p : Y → Prop} (a : ℂ) {ψ : EuclideanSpace ℂ Y}
    (hψ : SupportedOn p ψ) : SupportedOn p (a • ψ) := by
  intro c hc
  rw [PiLp.smul_apply, hψ c hc, smul_zero]

private theorem l47_supportedOn_zero {Y : Type*} (p : Y → Prop) :
    SupportedOn p (0 : EuclideanSpace ℂ Y) := fun _ _ => rfl

private theorem l47_supportedOn_single {Y : Type*} [DecidableEq Y] {p : Y → Prop} {c : Y} (hc : p c)
    (a : ℂ) : SupportedOn p (EuclideanSpace.single c a) := by
  intro d hd
  have hdc : d ≠ c := fun h => hd (h ▸ hc)
  simp [hdc]

private theorem l47_diagProj_single {Y : Type*} [Fintype Y] [DecidableEq Y] (p : Y → Prop) (c : Y)
    (a : ℂ) :
    diagProj p (EuclideanSpace.single c a) = if p c then EuclideanSpace.single c a else 0 := by
  ext d
  rw [diagProj_apply]
  by_cases hdc : d = c
  · subst hdc
    split_ifs <;> simp
  · split_ifs <;> simp [hdc]

/-- Sector decomposition by one coordinate. -/
private theorem l47_sum_diagProj_eq {Y : Type*} [Fintype Y] (ψ : EuclideanSpace ℂ Y) :
    ∑ b, diagProj (fun c => c = b) ψ = ψ := by
  ext c
  simp [WithLp.ofLp_sum, diagProj_apply]

end

/-! From worker L47. -/

section CompressBlock

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {X : Type*} [Fintype X]

/-- **The compression maps the sector `x ∉ Dom(D_j)` into the sector `x ∈ Dom(D_j)`.** -/
private theorem l47_compressAt_supportedOn_lookup_ne_none (j : κ) (x : Fin (s j))
    {ψ : EuclideanSpace ℂ (X × DbReg s)}
    (hψ : SupportedOn (fun c : X × DbReg s => (c.2 j).lookup x = none) ψ) :
    SupportedOn (fun c : X × DbReg s => (c.2 j).lookup x ≠ none) (compressAt s X j x ψ) := by
  rw [l47_eq_sum_single ψ, map_sum]
  refine supportedOn_sum _ _ fun c _ => ?_
  rw [map_smul]
  by_cases hc : (c.2 j).lookup x = none
  · refine l47_supportedOn_smul _ ?_
    obtain ⟨z, D⟩ := c
    rw [compressAt_single_of_lookup_eq_none j x z D hc]
    refine l47_supportedOn_smul _ (supportedOn_sum _ _ fun y _ => l47_supportedOn_single ?_ _)
    simp [Function.update_self, lookup_set]
  · rw [hψ c hc, zero_smul]
    exact l47_supportedOn_zero _

private theorem l47_inv_sqrt_mul_self (r : ℕ) :
    (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) =
      ((((r : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg r)]

/-- The block identity on a basis state with `x ∈ Dom(D_j)`. -/
private theorem l47_compressAt_single_block (j : κ) (x : Fin (s j)) (z : X) (D : DbReg s)
    (hx : (D j).lookup x ≠ none) :
    compressAt s X j x (EuclideanSpace.single (z, D) 1) =
      EuclideanSpace.single (z, D) 1 +
        diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none)
          (compressAt s X j x (EuclideanSpace.single (z, D) 1)) -
        compressAt s X j x (diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none)
          (compressAt s X j x (EuclideanSpace.single (z, D) 1))) := by
  obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.mp hx
  set E := (D j).erase x with hE
  set Dm := Function.update D j E with hDm
  have hDmj : Dm j = E := Function.update_self _ _ _
  have hDm0 : (Dm j).lookup x = none := by
    rw [hDmj, hE, lookup_erase, ite_eq_left rfl]
  have hT := compressAt_single_of_lookup_eq_some (X := X) j x z D hy₀
  have hT2 := compressAt_single_of_lookup_eq_none (X := X) j x z Dm hDm0
  rw [hDmj] at hT2
  simp only [hDm, Function.update_idem] at hT2
  rw [← hE] at hT
  set a : ℂ := (((Real.sqrt ((s j - E.size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) with ha
  set b : ℂ := ((((s j - E.size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) with hb
  set Sg := ∑ y ∈ Finset.univ.filter (fun y => y ∉ E.image),
    EuclideanSpace.single (z, Function.update D j (E.set x y)) (1 : ℂ) with hSg
  set P := diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none) with hP
  have hP1 : P (EuclideanSpace.single (z, Dm) 1) = EuclideanSpace.single (z, Dm) 1 := by
    rw [hP, l47_diagProj_single, ite_eq_left hDm0]
  have hP2 : P (EuclideanSpace.single (z, D) 1) = 0 := by
    rw [hP, l47_diagProj_single, ite_eq_right hx]
  have hP3 : P Sg = 0 := by
    rw [hSg, map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hP, l47_diagProj_single, ite_eq_right]
    simp [Function.update_self, lookup_set]
  have hPT : P (compressAt s X j x (EuclideanSpace.single (z, D) 1)) =
      a • EuclideanSpace.single (z, Dm) 1 := by
    rw [hT, map_sub, map_add, map_smul, map_smul, hP1, hP2, hP3, smul_zero, add_zero, sub_zero]
  have hab : a * a = b := by
    rw [ha, hb]
    exact l47_inv_sqrt_mul_self _
  rw [hPT, map_smul, hT2, hT, smul_smul, hab, hDm]
  abel

/-- **The block identity** `pC = V† + 1 − VV†` on the sector `x ∈ Dom(D_j)`: with `P` the
projection onto `x ∉ Dom(D_j)`, `pC ψ = ψ + P pC ψ − pC P pC ψ`. -/
private theorem l47_compressAt_block_of_lookup_ne_none (j : κ) (x : Fin (s j))
    {ψ : EuclideanSpace ℂ (X × DbReg s)}
    (hψ : SupportedOn (fun c : X × DbReg s => (c.2 j).lookup x ≠ none) ψ) :
    compressAt s X j x ψ = ψ +
      diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none) (compressAt s X j x ψ) -
      compressAt s X j x (diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none)
        (compressAt s X j x ψ)) := by
  set P := diagProj (fun c : X × DbReg s => (c.2 j).lookup x = none) with hP
  set T : EuclideanSpace ℂ (X × DbReg s) →L[ℂ] EuclideanSpace ℂ (X × DbReg s) :=
    ((compressAt s X j x).toContinuousLinearEquiv :
      EuclideanSpace ℂ (X × DbReg s) →L[ℂ] EuclideanSpace ℂ (X × DbReg s)) with hTdef
  have hT : ∀ φ, compressAt s X j x φ = T φ := fun φ => rfl
  simp only [hT]
  set L : EuclideanSpace ℂ (X × DbReg s) →L[ℂ] EuclideanSpace ℂ (X × DbReg s) :=
    T - 1 - P ∘L T + T ∘L P ∘L T with hL
  have hLapp : ∀ φ, L φ = T φ - φ - P (T φ) + T (P (T φ)) := fun φ => rfl
  have hLψ : L ψ = 0 := by
    rw [l47_eq_sum_single ψ, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_smul]
    by_cases hc : (c.2 j).lookup x = none
    · rw [hψ c (not_not.mpr hc), zero_smul]
    · obtain ⟨z, D⟩ := c
      have hb := l47_compressAt_single_block (X := X) j x z D hc
      simp only [hT] at hb
      rw [← hP] at hb
      rw [hLapp]
      nth_rw 1 [hb]
      rw [show EuclideanSpace.single (z, D) (1 : ℂ) + P (T (EuclideanSpace.single (z, D) 1)) -
          T (P (T (EuclideanSpace.single (z, D) 1))) - EuclideanSpace.single (z, D) 1 -
          P (T (EuclideanSpace.single (z, D) 1)) + T (P (T (EuclideanSpace.single (z, D) 1))) = 0
        by abel, smul_zero]
  have : L ψ = T ψ - ψ - P (T ψ) + T (P (T ψ)) := hLapp ψ
  rw [this] at hLψ
  rw [← sub_eq_zero, ← hLψ]
  abel

end CompressBlock

/-! From worker L47. -/

section Flip

variable {n ℓ : ℕ} {X : Type*} [Fintype X]

private theorem l47_flipLift_apply (j : Reg ℓ) (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (c : X × DbReg (regSize n ℓ)) :
    Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j)) φ c =
      φ (c.1, flipReg j c.2) := rfl

private theorem l47_flipReg_apply (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg j D = Function.update D j (D j).inverse := rfl

private theorem l47_flipReg_flipReg (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg j (flipReg j D) = D :=
  (flipReg j).left_inv D

private theorem l47_flipLift_flipLift (j : Reg ℓ)
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j))
      (Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) φ) = φ := by
  ext c
  simp only [l47_flipLift_apply, l47_flipReg_flipReg]

private theorem l47_flipLift_diagProj (j : Reg ℓ) (Q : X × DbReg (regSize n ℓ) → Prop)
    (φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j)) (diagProj Q φ) =
      diagProj (fun c => Q (c.1, flipReg j c.2))
        (Query.linearLift ((Equiv.refl X).prodCongr (flipReg j)) φ) := by
  ext c
  simp only [l47_flipLift_apply, diagProj_apply]

private theorem l47_flipLift_supportedOn (j : Reg ℓ) {Q : X × DbReg (regSize n ℓ) → Prop}
    {φ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hφ : SupportedOn Q φ) :
    SupportedOn (fun c => Q (c.1, flipReg j c.2))
      (Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j)) φ) := by
  intro c hc
  rw [l47_flipLift_apply]
  exact hφ _ hc

private theorem l47_flip_lookup (j : Reg ℓ) (x : Fin (regSize n ℓ j)) (D : DbReg (regSize n ℓ)) :
    ((flipReg j D) j).lookup x = (D j).inverse.lookup x := by
  rw [l47_flipReg_apply, Function.update_self]

private theorem l47_flip_inverse_lookup (j : Reg ℓ) (x : Fin (regSize n ℓ j))
    (D : DbReg (regSize n ℓ)) : ((flipReg j D) j).inverse.lookup x = (D j).lookup x := by
  rw [l47_flipReg_apply, Function.update_self, Database.inverse_inverse]

/-- **The inverse compression maps the sector `x ∉ Im(D_j)` into the sector `x ∈ Im(D_j)`.** -/
private theorem l47_compressReg_true_supportedOn (j : Reg ℓ) (x : Fin (regSize n ℓ j))
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x = none) ψ) :
    SupportedOn (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x ≠ none)
      (compressReg X j true x ψ) := by
  rw [compressReg_true]
  have h1 := l47_flipLift_supportedOn (X := X) j hψ
  simp only [l47_flip_inverse_lookup] at h1
  have h2 := l47_compressAt_supportedOn_lookup_ne_none j x h1
  have h3 := l47_flipLift_supportedOn (X := X) j h2
  simpa only [l47_flip_lookup] using h3

/-- **The block identity for the inverse compression**: on the sector `x ∈ Im(D_j)`, with `P` the
projection onto `x ∉ Im(D_j)`, `pC ψ = ψ + P pC ψ − pC P pC ψ`. -/
private theorem l47_compressReg_true_block (j : Reg ℓ) (x : Fin (regSize n ℓ j))
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x ≠ none) ψ) :
    compressReg X j true x ψ = ψ +
      diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x = none)
        (compressReg X j true x ψ) -
      compressReg X j true x
        (diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x = none)
          (compressReg X j true x ψ)) := by
  set F := Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) j)) with hF
  have h1 := l47_flipLift_supportedOn (X := X) j hψ
  simp only [l47_flip_inverse_lookup] at h1
  have hb := l47_compressAt_block_of_lookup_ne_none j x h1
  have hP : ∀ φ, F (diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 j).lookup x = none) φ) =
      diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 j).inverse.lookup x = none) (F φ) := by
    intro φ
    rw [hF, l47_flipLift_diagProj]
    simp only [l47_flip_lookup]
  simp only [compressReg_true]
  rw [← hF] at hb ⊢
  conv_lhs => rw [hb]
  rw [map_sub, map_add, l47_flipLift_flipLift, hP]
  congr 1
  rw [← hP, l47_flipLift_flipLift]

end Flip

/-! From worker L47. -/

section Slice

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- On one algorithm basis state querying `l = p + 1`, `pC^{inv}_{lab}` is the inverse
compression of the label register at `p`. -/
private theorem l47_invLabelComp_eq_compressReg_of_supportedOn {x₀ : QB n W} {l : Label n}
    {α : Color}
    {p : Fin (labelMax n)} (hq : queryOf x₀ = some (l, α)) (hp : ptOfLabel? l = some p)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun c : QB n W × DbReg (regSize n ℓ) => c.1 = x₀) ψ) :
    invLabelComp n ℓ W ψ = compressReg (QB n W) none true p ψ := by
  unfold invLabelComp
  rw [basisCtrl_apply]
  have hterm : ∀ b : QB n W × DbReg (regSize n ℓ),
      (match queryOf b.1 with
        | some (l, _) =>
          match ptOfLabel? l with
          | some x => compressReg (QB n W) none true x
          | none => ContinuousLinearMap.id ℂ _
        | none => ContinuousLinearMap.id ℂ _) (diagProj (fun c => c = b) ψ) =
      compressReg (QB n W) none true p (diagProj (fun c => c = b) ψ) := by
    intro b
    by_cases hb : b.1 = x₀
    · rw [hb, hq]
      simp only [hp]
    · have h0 : diagProj (fun c => c = b) ψ = 0 := by
        ext c
        rw [diagProj_apply, PiLp.zero_apply]
        split_ifs with hc
        · exact hψ c (by rw [hc]; exact hb)
        · rfl
      rw [h0, map_zero, map_zero]
  refine (Finset.sum_congr rfl fun b _ => hterm b).trans ?_
  rw [← map_sum, l47_sum_diagProj_eq]

/-- On one algorithm basis state that does not query a nonzero label, `pC^{inv}_{lab}` is the
identity. -/
private theorem l47_invLabelComp_eq_self_of_supportedOn {x₀ : QB n W}
    (hq : ∀ l α p, queryOf x₀ = some (l, α) → ptOfLabel? l ≠ some p)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun c : QB n W × DbReg (regSize n ℓ) => c.1 = x₀) ψ) :
    invLabelComp n ℓ W ψ = ψ := by
  unfold invLabelComp
  rw [basisCtrl_apply]
  have hterm : ∀ b : QB n W × DbReg (regSize n ℓ),
      (match queryOf b.1 with
        | some (l, _) =>
          match ptOfLabel? l with
          | some x => compressReg (QB n W) none true x
          | none => ContinuousLinearMap.id ℂ _
        | none => ContinuousLinearMap.id ℂ _) (diagProj (fun c => c = b) ψ) =
      diagProj (fun c => c = b) ψ := by
    intro b
    by_cases hb : b.1 = x₀
    · rw [hb]
      rcases hqx : queryOf x₀ with _ | ⟨l, α⟩
      · rfl
      · rcases hpl : ptOfLabel? l with _ | p
        · simp only [hpl]
          rfl
        · exact absurd hpl (hq l α p hqx)
    · have h0 : diagProj (fun c => c = b) ψ = 0 := by
        ext c
        rw [diagProj_apply, PiLp.zero_apply]
        split_ifs with hc
        · exact hψ c (by rw [hc]; exact hb)
        · rfl
      rw [h0, map_zero]
  refine (Finset.sum_congr rfl fun b _ => hterm b).trans ?_
  rw [l47_sum_diagProj_eq]

end Slice

/-! From worker L47. -/

section DropIso

variable {n ℓ m : ℕ}

/-- The neighbor map of `H − y`, reindexed along `y.succAbove`. -/
private def l47_dropNb (H : AbsForest n (m + 1)) (y : Fin (m + 1)) (u : Fin m) (α : Color) :
    Option (Fin m) :=
  (H.nb (y.succAbove u) α).bind (finSuccEquiv' y)

private theorem l47_nb_ne_of_iso {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
    (hy : ∀ α, H.nb y α = none) (w : Fin (m + 1)) (α : Color) : H.nb w α ≠ some y := by
  intro h
  have := H.nb_symm _ _ _ h
  rw [hy] at this
  cases this

private theorem l47_dropNb_eq_some {H : AbsForest n (m + 1)} {y : Fin (m + 1)} {u v : Fin m}
    {α : Color} : l47_dropNb H y u α = some v ↔ H.nb (y.succAbove u) α = some (y.succAbove v) := by
  unfold l47_dropNb
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rw [finSuccEquiv'_eq_some] at hwv
    rw [hw, hwv]
  · intro h
    exact ⟨_, h, finSuccEquiv'_succAbove y v⟩

private theorem l47_nb_succAbove_eq_some {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
    (hy : ∀ α, H.nb y α = none) {u : Fin m} {α : Color} {w : Fin (m + 1)}
    (h : H.nb (y.succAbove u) α = some w) :
    ∃ v, w = y.succAbove v ∧ l47_dropNb H y u α = some v := by
  have hw : w ≠ y := fun hwy => l47_nb_ne_of_iso hy _ α (hwy ▸ h)
  obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hw
  exact ⟨v, rfl, l47_dropNb_eq_some.mpr h⟩

private theorem l47_dropNb_eq_none {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
    (hy : ∀ α, H.nb y α = none) {u : Fin m} {α : Color} :
    l47_dropNb H y u α = none ↔ H.nb (y.succAbove u) α = none := by
  constructor
  · intro h
    rcases hw : H.nb (y.succAbove u) α with _ | w
    · rfl
    · obtain ⟨v, -, hv⟩ := l47_nb_succAbove_eq_some hy hw
      rw [h] at hv
      cases hv
  · intro h
    unfold l47_dropNb
    rw [h, Option.bind_none]

/-- **The forest `H − y`** for an isolated vertex `y`, on the vertices `Fin m`
(`u ↦ y.succAbove u`). -/
private def l47_dropIso (H : AbsForest n (m + 1)) (y : Fin (m + 1)) (hy : ∀ α, H.nb y α = none) :
    AbsForest n m where
  nb := l47_dropNb H y
  nb_symm u v α h := l47_dropNb_eq_some.mpr (H.nb_symm _ _ _ (l47_dropNb_eq_some.mp h))
  nb_irrefl u α h := H.nb_irrefl _ α (l47_dropNb_eq_some.mp h)
  nb_simple u v α β h1 h2 :=
    H.nb_simple _ _ α β (l47_dropNb_eq_some.mp h1) (l47_dropNb_eq_some.mp h2)
  acyclic := by
    let f : SimpleGraph.fromRel (fun u v => ∃ α, l47_dropNb H y u α = some v) →g
        SimpleGraph.fromRel (fun u v => ∃ α, H.nb u α = some v) :=
      { toFun := y.succAbove
        map_rel' := by
          intro u v huv
          rw [SimpleGraph.fromRel_adj] at huv ⊢
          refine ⟨fun h => huv.1 (Fin.succAbove_right_inj.mp h), ?_⟩
          rcases huv.2 with ⟨α, h⟩ | ⟨α, h⟩
          · exact Or.inl ⟨α, l47_dropNb_eq_some.mp h⟩
          · exact Or.inr ⟨α, l47_dropNb_eq_some.mp h⟩ }
    exact SimpleGraph.IsAcyclic.comap f (Fin.succAbove_right_injective) H.acyclic
  lab u := H.lab (y.succAbove u)
  lab_inj u v z hu hv := Fin.succAbove_right_injective (H.lab_inj _ _ z hu hv)
  recorded u := by
    rcases H.recorded (y.succAbove u) with h | ⟨α, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨α, fun h' => h ?_⟩
      exact (l47_dropNb_eq_none hy).mp h'

variable {H : AbsForest n (m + 1)} {y : Fin (m + 1)} {hy : ∀ α, H.nb y α = none}

private theorem l47_dropIso_nb (u : Fin m) (α : Color) :
    (l47_dropIso H y hy).nb u α = l47_dropNb H y u α := rfl

private theorem l47_dropIso_lab (u : Fin m) :
    (l47_dropIso H y hy).lab u = H.lab (y.succAbove u) := rfl

/-! ### Edges, records, reference weights -/

/-- The edges of `H` are the images of the edges of `H − y`. -/
private theorem l47_edges_dropIso :
    H.edges = (l47_dropIso H y hy).edges.image
      (fun q => (y.succAbove q.1, q.2.1, y.succAbove q.2.2)) := by
  ext ⟨a, α, b⟩
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, hlt⟩
    have ha : a ≠ y := by
      rintro rfl
      rw [hy] at hab
      cases hab
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨v, rfl, hv⟩ := l47_nb_succAbove_eq_some hy hab
    exact ⟨u, α, v, ⟨hv, Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl, rfl, rfl⟩
  · rintro ⟨u, β, v, ⟨huv, hlt⟩, rfl, rfl, rfl⟩
    exact ⟨l47_dropNb_eq_some.mp huv, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩

private theorem l47_numEdges_dropIso : H.numEdges = (l47_dropIso H y hy).numEdges := by
  unfold AbsForest.numEdges
  rw [l47_edges_dropIso (hy := hy), Finset.card_image_of_injective]
  rintro ⟨u, α, v⟩ ⟨u', α', v'⟩ h
  simp only [Prod.mk.injEq, Fin.succAbove_right_inj] at h
  rw [h.1, h.2.1, h.2.2]

private theorem l47_numLabels_dropIso {p : Pt n} (hp : H.lab y = some p) :
    H.numLabels = (l47_dropIso H y hy).numLabels + 1 := by
  unfold AbsForest.numLabels
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ y, hp, add_comm]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, l47_dropIso_lab]
  congr 1

private theorem l47_records_dropIso {p : Pt n} (hp : H.lab y = some p) :
    H.records = (l47_dropIso H y hy).records + 1 := by
  unfold AbsForest.records
  rw [l47_numEdges_dropIso (hy := hy), l47_numLabels_dropIso (hy := hy) hp]
  ring

/-- **Reference weights**: the isolated vertex does not enter. -/
private theorem l47_refWeight_insertNth (x : Pt n) (ϕ : Fin m → Pt n) :
    refWeight ℓ H (y.insertNth x ϕ) = refWeight ℓ (l47_dropIso H y hy) ϕ := by
  unfold refWeight
  rw [l47_edges_dropIso (hy := hy), Finset.prod_image]
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Fin.insertNth_apply_succAbove]
  · rintro ⟨u, α, v⟩ _ ⟨u', α', v'⟩ _ h
    simp only [Prod.mk.injEq, Fin.succAbove_right_inj] at h
    rw [h.1, h.2.1, h.2.2]

private theorem l47_injective_insertNth_iff (x : Pt n) (ϕ : Fin m → Pt n) :
    Function.Injective (y.insertNth x ϕ) ↔ Function.Injective ϕ ∧ ∀ u, ϕ u ≠ x := by
  constructor
  · intro h
    refine ⟨fun u v huv => ?_, fun u hu => ?_⟩
    · have := @h (y.succAbove u) (y.succAbove v)
      simp only [Fin.insertNth_apply_succAbove] at this
      exact Fin.succAbove_right_injective (this huv)
    · have := @h (y.succAbove u) y
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at this
      exact Fin.succAbove_ne y u (this hu)
  · rintro ⟨hinj, hx⟩ a b hab
    rcases eq_or_ne a y with rfl | ha
    · rcases eq_or_ne b a with rfl | hb
      · rfl
      · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hab
        exact absurd hab.symm (hx v)
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ha
      rcases eq_or_ne b y with rfl | hb
      · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hab
        exact absurd hab (hx u)
      · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_succAbove] at hab
        rw [hinj hab]

private theorem l47_valid_insertNth_iff (x : Pt n) (ϕ : Fin m → Pt n) :
    Valid ℓ H (y.insertNth x ϕ) ↔ Valid ℓ (l47_dropIso H y hy) ϕ ∧ ∀ u, ϕ u ≠ x := by
  unfold Valid
  rw [l47_refWeight_insertNth (hy := hy), l47_injective_insertNth_iff]
  tauto

/-! ### Databases -/

private theorem l47_labRecs_insertNth {p : Pt n} (hp : H.lab y = some p) (x : Pt n)
    (ϕ : Fin m → Pt n) :
    labRecs H (y.insertNth x ϕ) = insert (x, p) (labRecs (l47_dropIso H y hy) ϕ) := by
  ext ⟨a, b⟩
  simp only [mem_labRecs_iff, Finset.mem_insert, Prod.mk.injEq, l47_dropIso_lab]
  constructor
  · rintro ⟨u, hu, hl⟩
    rcases eq_or_ne u y with rfl | hne
    · rw [Fin.insertNth_apply_same] at hu
      rw [hp] at hl
      exact Or.inl ⟨hu.symm, (Option.some.inj hl).symm⟩
    · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.insertNth_apply_succAbove] at hu
      exact Or.inr ⟨v, hu, hl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨v, hv, hl⟩)
    · exact ⟨y, Fin.insertNth_apply_same _ _ _, hp⟩
    · exact ⟨y.succAbove v, by rw [Fin.insertNth_apply_succAbove, hv], hl⟩

private theorem l47_edgeRecs_insertNth (x : Pt n) (ϕ : Fin m → Pt n) (b : EdgeClass ℓ) :
    edgeRecs H (y.insertNth x ϕ) b = edgeRecs (l47_dropIso H y hy) ϕ b := by
  ext ⟨e, f⟩
  rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
  constructor
  · rintro ⟨u, v, α, huv, hu, hv⟩
    have hu' : u ≠ y := by
      rintro rfl
      rw [hy] at huv
      cases huv
    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu'
    obtain ⟨v', rfl, hv'⟩ := l47_nb_succAbove_eq_some hy huv
    rw [Fin.insertNth_apply_succAbove] at hu hv
    exact ⟨u', v', α, hv', hu, hv⟩
  · rintro ⟨u, v, α, huv, hu, hv⟩
    refine ⟨y.succAbove u, y.succAbove v, α, l47_dropNb_eq_some.mp huv, ?_, ?_⟩
    · rw [Fin.insertNth_apply_succAbove]
      exact hu
    · rw [Fin.insertNth_apply_succAbove]
      exact hv

private theorem l47_not_mem_labRecs_fst {ϕ : Fin m → Pt n} {x : Pt n} (hx : ∀ u, ϕ u ≠ x)
    (b : Pt n) :
    (x, b) ∉ labRecs (l47_dropIso H y hy) ϕ := by
  simp only [mem_labRecs_iff, not_exists, not_and]
  intro u hu
  exact absurd hu (hx u)

/-- **Deleting the label of the isolated vertex**: the database of `ϕ = ϕ⁻ ∪ {y ↦ x}` minus the
label record at `x` is the database of `ϕ⁻` for `H − y`. -/
private theorem l47_isDbOf_dropIso_of_isDbOf {p : Pt n} (hp : H.lab y = some p) {x : Pt n}
    {ϕ : Fin m → Pt n} (hx : ∀ u, ϕ u ≠ x) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H (y.insertNth x ϕ) I) :
    IsDbOf (l47_dropIso H y hy) ϕ (Function.update I none ((I none).erase x)) := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Function.update_self]
    ext ⟨a, c⟩
    rw [Database.mem_erase, hI.1, l47_labRecs_insertNth (hy := hy) hp, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact absurd (Prod.mk.inj h).1 hne
      · exact h
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro rfl
      exact l47_not_mem_labRecs_fst hx c h
  · rw [Function.update_of_ne (by simp), hI.2 b, l47_edgeRecs_insertNth (hy := hy)]

/-- **Adding the label back**: from a database of `H − y`, setting the label `p` at a free point `x`
gives the database of `ϕ⁻ ∪ {y ↦ x}`. -/
private theorem l47_isDbOf_of_isDbOf_dropIso {p : Pt n} (hp : H.lab y = some p) {x : Pt n}
    {ϕ : Fin m → Pt n} (hx : ∀ u, ϕ u ≠ x) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf (l47_dropIso H y hy) ϕ I) :
    IsDbOf H (y.insertNth x ϕ) (Function.update I none ((I none).set x p)) := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Function.update_self, Database.set_edges_of_fresh, hI.1,
      l47_labRecs_insertNth (hy := hy) hp]
    · rw [Database.mem_domain]
      rintro ⟨c, hc⟩
      rw [hI.1] at hc
      exact l47_not_mem_labRecs_fst hx c hc
    · rw [Database.mem_image]
      rintro ⟨a, ha⟩
      rw [hI.1] at ha
      simp only [mem_labRecs_iff, l47_dropIso_lab] at ha
      obtain ⟨u, -, hu⟩ := ha
      exact Fin.succAbove_ne y u (H.lab_inj _ _ p hu hp)
  · rw [Function.update_of_ne (by simp), hI.2 b, l47_edgeRecs_insertNth (hy := hy)]

end DropIso

/-! From worker L47. -/

section GraphSucc

variable {m : ℕ}

/-- Walks from `y.succAbove u` avoid an isolated vertex `y`. -/
private theorem l47_reachable_succAbove {G : SimpleGraph (Fin (m + 1))} {G' : SimpleGraph (Fin m)}
    {y : Fin (m + 1)} (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (hy : ∀ v, ¬ G.Adj y v) {u : Fin m} {w : Fin (m + 1)} (h : G.Reachable (y.succAbove u) w) :
    ∃ v, w = y.succAbove v ∧ G'.Reachable u v := by
  obtain ⟨p⟩ := h
  suffices hs : ∀ a b (p : G.Walk a b) (u : Fin m), a = y.succAbove u →
      ∃ v, b = y.succAbove v ∧ G'.Reachable u v from hs _ _ p u rfl
  intro a b p
  induction p with
  | nil => exact fun u hu => ⟨u, hu, SimpleGraph.Reachable.refl _⟩
  | @cons a c b hac p ih =>
    intro u hu
    subst hu
    have hc : c ≠ y := fun hcy => by subst hcy; exact hy _ hac.symm
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨v, hv, hr⟩ := ih c' rfl
    exact ⟨v, hv, ((hadj u c').mpr hac).reachable.trans hr⟩

private theorem l47_reachable_succAbove_iff {G : SimpleGraph (Fin (m + 1))}
    {G' : SimpleGraph (Fin m)}
    {y : Fin (m + 1)} (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (hy : ∀ v, ¬ G.Adj y v) (u v : Fin m) :
    G.Reachable (y.succAbove u) (y.succAbove v) ↔ G'.Reachable u v := by
  constructor
  · intro h
    obtain ⟨v', hv', hr⟩ := l47_reachable_succAbove hadj hy h
    rwa [Fin.succAbove_right_inj.mp hv']
  · intro h
    let f : G' →g G := ⟨y.succAbove, fun {a b} hab => (hadj a b).mp hab⟩
    exact h.map f

private theorem l47_filter_reachable_succAbove {G : SimpleGraph (Fin (m + 1))}
    {G' : SimpleGraph (Fin m)} {y : Fin (m + 1)}
    (hadj : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (hy : ∀ v, ¬ G.Adj y v) (u : Fin m) :
    Finset.univ.filter (G.Reachable (y.succAbove u)) =
      (Finset.univ.filter (G'.Reachable u)).image y.succAbove := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨v, rfl, hr⟩ := l47_reachable_succAbove hadj hy h
    exact ⟨v, hr, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (l47_reachable_succAbove_iff hadj hy u v).mpr hv

end GraphSucc

/-! From worker L47. -/

section DropIsoComp

variable {n ℓ m : ℕ} {H : AbsForest n (m + 1)} {y : Fin (m + 1)} {hy : ∀ α, H.nb y α = none}

private theorem l47_graph_adj_dropIso (u v : Fin m) :
    (l47_dropIso H y hy).graph.Adj u v ↔ H.graph.Adj (y.succAbove u) (y.succAbove v) := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, ne_eq, Fin.succAbove_right_inj,
    l47_dropIso_nb, l47_dropNb_eq_some]

private theorem l47_graph_not_adj_iso (hy : ∀ α, H.nb y α = none) (v : Fin (m + 1)) :
    ¬ H.graph.Adj y v := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, not_and, not_or, not_exists]
  intro _
  exact ⟨fun α h => (by rw [hy] at h; cases h), fun α h => l47_nb_ne_of_iso hy _ α h⟩

private theorem l47_treeGraph_adj_dropIso (x : Pt n) (ϕ : Fin m → Pt n) (u v : Fin m) :
    (treeGraph (l47_dropIso H y hy) ϕ).Adj u v ↔
      (treeGraph H (y.insertNth x ϕ)).Adj (y.succAbove u) (y.succAbove v) := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.succAbove_right_inj,
    l47_dropIso_nb, l47_dropNb_eq_some, Fin.insertNth_apply_succAbove]

private theorem l47_treeGraph_not_adj_iso (hy : ∀ α, H.nb y α = none) (ϕ : Fin (m + 1) → Pt n)
    (v : Fin (m + 1)) : ¬ (treeGraph H ϕ).Adj y v := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, not_and, not_or, not_exists]
  intro _
  exact ⟨fun α h => (by rw [hy] at h; cases h), fun α h => absurd h (l47_nb_ne_of_iso hy _ α)⟩

private theorem l47_comp_dropIso (c : Fin m) :
    H.comp (y.succAbove c) = ((l47_dropIso H y hy).comp c).image y.succAbove :=
  l47_filter_reachable_succAbove (fun u v => l47_graph_adj_dropIso u v)
    (l47_graph_not_adj_iso hy) c

private theorem l47_treeComp_dropIso (x : Pt n) (ϕ : Fin m → Pt n) (u : Fin m) :
    treeComp H (y.insertNth x ϕ) (y.succAbove u) =
      (treeComp (l47_dropIso H y hy) ϕ u).image y.succAbove :=
  l47_filter_reachable_succAbove (fun u v => l47_treeGraph_adj_dropIso x ϕ u v)
    (l47_treeGraph_not_adj_iso hy _) u

private theorem l47_fixSet_dropIso (x : Pt n) (ϕ : Fin m → Pt n) (u : Fin m) :
    fixSet H (y.insertNth x ϕ) (y.succAbove u) =
      (fixSet (l47_dropIso H y hy) ϕ u).image y.succAbove := by
  ext v
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    l47_treeComp_dropIso (hy := hy) x ϕ u]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨w, ⟨a, ha, rfl⟩, hadj⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · have hv : v ≠ y := fun hvy => by
        subst hvy
        exact l47_graph_not_adj_iso hy _ hadj.symm
      obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
      exact ⟨v', Or.inr ⟨a, ha, (l47_graph_adj_dropIso a v').mpr hadj⟩, rfl⟩
  · rintro ⟨a, ha | ⟨w, hw, hadj⟩, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨y.succAbove w, ⟨w, hw, rfl⟩, (l47_graph_adj_dropIso w a).mp hadj⟩

/-- Fixed data of `H − y` transported to `H`. -/
private def l47_liftFD (y : Fin (m + 1)) (d : FixedData n m) : FixedData n (m + 1) :=
  (d.1.image y.succAbove, fun v => (finSuccEquiv' y v).bind d.2)

/-- The outside of `H − y` transported to `H`, with `y ↦ x`. -/
private def l47_liftOut (y : Fin (m + 1)) (x : Pt n) (o : Fin m → Option (Pt n)) :
    Fin (m + 1) → Option (Pt n) :=
  fun v => (finSuccEquiv' y v).elim (some x) o

private theorem l47_fixedData_dropIso (x : Pt n) (ϕ : Fin m → Pt n) (u : Fin m) :
    fixedData H (y.insertNth x ϕ) (y.succAbove u) =
      l47_liftFD y (fixedData (l47_dropIso H y hy) ϕ u) := by
  unfold fixedData l47_liftFD
  refine Prod.ext (l47_treeComp_dropIso (hy := hy) x ϕ u) (funext fun v => ?_)
  simp only [l47_fixSet_dropIso (hy := hy) x ϕ u]
  rcases eq_or_ne v y with rfl | hv
  · simp [finSuccEquiv'_at, Fin.succAbove_ne]
  · obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
    simp [finSuccEquiv'_succAbove, Fin.insertNth_apply_succAbove, Finset.mem_image]

private theorem l47_outside_dropIso (x : Pt n) (ϕ : Fin m → Pt n) (c : Fin m) :
    outside H (y.succAbove c) (y.insertNth x ϕ) =
      l47_liftOut y x (outside (l47_dropIso H y hy) c ϕ) := by
  funext v
  unfold outside l47_liftOut
  rw [l47_comp_dropIso (hy := hy) c]
  rcases eq_or_ne v y with rfl | hv
  · simp [finSuccEquiv'_at, Fin.succAbove_ne]
  · obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
    simp [finSuccEquiv'_succAbove, Fin.insertNth_apply_succAbove, Finset.mem_image]

private theorem l47_fixedFun_dropIso {X : Type} [Fintype X] {c u : Fin m}
    {g : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hg : FixedFun H (y.succAbove c) (y.succAbove u) g) (x : Pt n) :
    FixedFun (l47_dropIso H y hy) c u (fun ϕ => g (y.insertNth x ϕ)) := by
  obtain ⟨h, hh⟩ := hg
  exact ⟨fun d o => h (l47_liftFD y d) (l47_liftOut y x o), fun ϕ =>
    (hh _).trans (by rw [l47_fixedData_dropIso (hy := hy), l47_outside_dropIso (hy := hy)])⟩

/-- The boundary pattern of `H − y` induced by a pattern of `H`. -/
private abbrev l47_dropF (y : Fin (m + 1)) (F : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun u => y.succAbove u ∈ F

private theorem l47_inter_comp_dropIso (F : Finset (Fin (m + 1))) (c : Fin m) :
    F ∩ H.comp (y.succAbove c) =
      (l47_dropF y F ∩ (l47_dropIso H y hy).comp c).image y.succAbove := by
  rw [l47_comp_dropIso (hy := hy) c]
  ext v
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hF, v', hv', rfl⟩
    exact ⟨v', ⟨hF, hv'⟩, rfl⟩
  · rintro ⟨v', ⟨hF, hv'⟩, rfl⟩
    exact ⟨hF, v', hv', rfl⟩

/-- **Coefficient spaces of one component restrict to `H − y`** for each fixed location of `y`. -/
private theorem l47_compCoef_dropIso {X : Type} [Fintype X] {F : Finset (Fin (m + 1))} {c : Fin m}
    {f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F (y.succAbove c) X)
    (x : Pt n) :
    (fun ϕ => f (y.insertNth x ϕ)) ∈ compCoef (l47_dropIso H y hy) (l47_dropF y F) c X := by
  have hS := l47_inter_comp_dropIso (hy := hy) F c
  by_cases hc : (F ∩ H.comp (y.succAbove c)).Nonempty
  · have hc' : (l47_dropF y F ∩ (l47_dropIso H y hy).comp c).Nonempty := by
      rw [hS] at hc
      exact Finset.image_nonempty.mp hc
    have hmin : (F ∩ H.comp (y.succAbove c)).min' hc =
        y.succAbove ((l47_dropF y F ∩ (l47_dropIso H y hy).comp c).min' hc') := by
      have key : ∀ (T : Finset (Fin (m + 1))) (hT : T.Nonempty),
          T = (l47_dropF y F ∩ (l47_dropIso H y hy).comp c).image y.succAbove →
          T.min' hT =
            y.succAbove ((l47_dropF y F ∩ (l47_dropIso H y hy).comp c).min' hc') := by
        intro T hT hTe
        subst hTe
        exact Finset.min'_image (Fin.strictMono_succAbove y).monotone _ hT
      exact key _ hc hS
    rw [mem_compCoef_of_nonempty hc] at hf
    obtain ⟨g, hg, hfg⟩ := hf
    rw [hmin] at hg hfg
    rw [mem_compCoef_of_nonempty hc']
    refine ⟨fun ϕ => g (y.insertNth x ϕ), l47_fixedFun_dropIso hg x, fun ϕ => ?_⟩
    rw [hfg]
    simp only [hS, l47_treeComp_dropIso (hy := hy),
      Finset.image_subset_image_iff Fin.succAbove_right_injective]
  · have hc' : ¬ (l47_dropF y F ∩ (l47_dropIso H y hy).comp c).Nonempty := by
      rw [hS] at hc
      exact fun h => hc (h.image _)
    rw [mem_compCoef_of_not_nonempty hc] at hf
    obtain ⟨g, hg, hfg⟩ := hf
    rw [mem_compCoef_of_not_nonempty hc']
    refine ⟨fun u ϕ => g (y.succAbove u) (y.insertNth x ϕ),
      fun u => l47_fixedFun_dropIso (hg _) x, fun ϕ => ?_⟩
    rw [hfg, l47_comp_dropIso (hy := hy), Finset.sum_image]
    exact fun a _ b _ h => Fin.succAbove_right_injective h

/-- **Coefficient spaces restrict to `H − y`** for each fixed location `x` of `y`. -/
private theorem l47_coefS_dropIso {X : Type} [Fintype X] {F : Finset (Fin (m + 1))}
    {f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) (x : Pt n) :
    (fun ϕ => f (y.insertNth x ϕ)) ∈ coefS (l47_dropIso H y hy) (l47_dropF y F) X := by
  unfold coefS at hf ⊢
  rw [Submodule.mem_iInf] at hf ⊢
  exact fun c => l47_compCoef_dropIso (hf _) x

/-! ### Conditional reference distributions -/

private theorem l47_bdSet_insertNth_eq_iff (B : Finset (Pt n)) (F : Finset (Fin (m + 1))) (x : Pt n)
    (ϕ : Fin m → Pt n) :
    bdSet B (y.insertNth x ϕ) = F ↔ bdSet B ϕ = l47_dropF y F ∧ (x ∈ B ↔ y ∈ F) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_⟩
    · ext u
      simp [bdSet, Fin.insertNth_apply_succAbove]
    · simp [bdSet, Fin.insertNth_apply_same]
  · rintro ⟨h1, h2⟩
    ext v
    rcases eq_or_ne v y with rfl | hv
    · simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.insertNth_apply_same]
      exact h2
    · obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
      have := Finset.ext_iff.mp h1 v'
      simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      rw [Fin.insertNth_apply_succAbove]
      exact this

/-- The admissible locations of `y` for a pattern `F`. -/
private abbrev l47_locSet (B : Finset (Pt n)) (y : Fin (m + 1)) (F : Finset (Fin (m + 1))) :
    Finset (Pt n) :=
  if y ∈ F then B else Bᶜ

private theorem l47_mem_locSet (B : Finset (Pt n)) (F : Finset (Fin (m + 1))) (x : Pt n) :
    x ∈ l47_locSet B y F ↔ (x ∈ B ↔ y ∈ F) := by
  unfold l47_locSet
  split_ifs with h <;> simp [h]

private theorem l47_condDist_norm_dropIso (B : Finset (Pt n)) (F : Finset (Fin (m + 1))) :
    (∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0) =
      ((l47_locSet B y F).card : ℝ) *
        ∑ ψ, if bdSet B ψ = l47_dropF y F then refWeight ℓ (l47_dropIso H y hy) ψ else 0 := by
  calc (∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0)
      = ∑ q : Pt n × (Fin m → Pt n), (if q.1 ∈ l47_locSet B y F then (1 : ℝ) else 0) *
          (if bdSet B q.2 = l47_dropF y F then refWeight ℓ (l47_dropIso H y hy) q.2 else 0) := by
        refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Pt n) y) _ _ fun q => ?_).symm
        have he : (Fin.insertNthEquiv (fun _ => Pt n) y) q = y.insertNth q.1 q.2 :=
          funext fun j => Fin.insertNthEquiv_apply _ _ _ _
        simp only [he, l47_bdSet_insertNth_eq_iff,
          l47_refWeight_insertNth (hy := hy), l47_mem_locSet]
        by_cases h1 : bdSet B q.2 = l47_dropF y F <;> by_cases h2 : (q.1 ∈ B ↔ y ∈ F) <;>
          simp [h1, h2]
    _ = ∑ x : Pt n, (if x ∈ l47_locSet B y F then (1 : ℝ) else 0) *
          ∑ ψ, (if bdSet B ψ = l47_dropF y F then refWeight ℓ (l47_dropIso H y hy) ψ else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The conditional reference distribution with an isolated vertex**: `y` is uniform on the
admissible set of its pattern, independently of the rest. -/
private theorem l47_condDist_insertNth (B : Finset (Pt n)) (F : Finset (Fin (m + 1))) (x : Pt n)
    (ϕ : Fin m → Pt n) :
    condDist ℓ H B F (y.insertNth x ϕ) =
      if x ∈ l47_locSet B y F then
        condDist ℓ (l47_dropIso H y hy) B (l47_dropF y F) ϕ / ((l47_locSet B y F).card : ℝ)
      else 0 := by
  unfold condDist
  rw [l47_condDist_norm_dropIso (hy := hy), l47_refWeight_insertNth (hy := hy)]
  simp only [l47_bdSet_insertNth_eq_iff, l47_mem_locSet]
  by_cases h1 : bdSet B ϕ = l47_dropF y F <;> by_cases h2 : (x ∈ B ↔ y ∈ F) <;>
    simp [h1, h2, div_div, mul_comm]

/-! ### Automorphisms -/

/-- Extension of a permutation of `Fin m` fixing `y`. -/
private def l47_extPerm (y : Fin (m + 1)) (γ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  ((finSuccEquiv' y).trans γ.optionCongr).trans (finSuccEquiv' y).symm

private theorem l47_extPerm_self (γ : Equiv.Perm (Fin m)) : l47_extPerm y γ y = y := by
  simp [l47_extPerm, finSuccEquiv'_at]

private theorem l47_extPerm_succAbove (γ : Equiv.Perm (Fin m)) (u : Fin m) :
    l47_extPerm y γ (y.succAbove u) = y.succAbove (γ u) := by
  simp [l47_extPerm, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

private theorem l47_isIso_extPerm {γ : Equiv.Perm (Fin m)}
    (hγ : IsIso (l47_dropIso H y hy) (l47_dropIso H y hy) γ) :
    IsIso H H (l47_extPerm y γ) := by
  refine ⟨fun u α => ?_, fun u => ?_⟩
  · rcases eq_or_ne u y with rfl | hu
    · rw [l47_extPerm_self, hy, Option.map_none]
    · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
      rw [l47_extPerm_succAbove]
      have h1 := hγ.1 u' α
      simp only [l47_dropIso_nb] at h1
      rcases hv : l47_dropNb H y u' α with _ | v'
      · rw [hv, Option.map_none] at h1
        rw [(l47_dropNb_eq_none hy).mp h1, (l47_dropNb_eq_none hy).mp hv, Option.map_none]
      · rw [hv, Option.map_some] at h1
        rw [l47_dropNb_eq_some.mp h1, l47_dropNb_eq_some.mp hv, Option.map_some,
          l47_extPerm_succAbove]
  · rcases eq_or_ne u y with rfl | hu
    · rw [l47_extPerm_self]
    · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
      rw [l47_extPerm_succAbove]
      exact hγ.2 u'

private theorem l47_card_aut_dropIso_le : (aut (l47_dropIso H y hy)).card ≤ (aut H).card := by
  refine Finset.card_le_card_of_injOn (l47_extPerm y) (fun γ hγ => ?_) (fun γ _ γ' _ h => ?_)
  · rw [Finset.mem_coe] at hγ ⊢
    simp only [aut, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact l47_isIso_extPerm hγ
  · ext u
    have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (y.succAbove u)) h
    simp only [l47_extPerm_succAbove, Fin.succAbove_right_inj] at this
    rw [this]

end DropIsoComp

/-! From worker L47. -/

section LabelFormulas

variable {n ℓ : ℕ} {X : Type} [Fintype X]

/-- Removing the record `x₀ ↦ p` through the inverse database. -/
private theorem l47_inverse_erase_inverse {N : ℕ} {L : Database N} {x₀ p : Fin N}
    (h : L.lookup x₀ = some p) : (L.inverse.erase p).inverse = L.erase x₀ := by
  rw [Database.lookup_eq_some] at h
  ext ⟨a, b⟩
  simp only [Database.mem_inverse, Database.mem_erase]
  constructor
  · rintro ⟨hab, hb⟩
    exact ⟨hab, fun ha => hb (L.functional hab h ha)⟩
  · rintro ⟨hab, ha⟩
    exact ⟨hab, fun hb => ha (L.injective hab h hb)⟩

private theorem l47_flipReg_none_flipReg (D : DbReg (regSize n ℓ)) :
    flipReg (none : Reg ℓ) (flipReg none D) = D :=
  (flipReg none).left_inv D

private theorem l47_flipLift_single (a : X) (D : DbReg (regSize n ℓ)) :
    Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) (none : Reg ℓ)))
      (EuclideanSpace.single (a, D) 1) = EuclideanSpace.single (a, flipReg none D) 1 := by
  ext ⟨c1, c2⟩
  change EuclideanSpace.single (a, D) (1 : ℂ) (c1, flipReg none c2) =
    EuclideanSpace.single (a, flipReg none D) (1 : ℂ) (c1, c2)
  have key : (c1, flipReg (none : Reg ℓ) c2) = (a, D) ↔ (c1, c2) = (a, flipReg none D) := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [← h2, l47_flipReg_none_flipReg]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2, l47_flipReg_none_flipReg]⟩
  simp only [PiLp.single_apply, key]

private theorem l47_flipReg_none (D : DbReg (regSize n ℓ)) :
    flipReg (none : Reg ℓ) D = Function.update D none (D none).inverse := rfl

private theorem l47_flip_update_set (D : DbReg (regSize n ℓ)) (x p : Pt n) :
    flipReg (none : Reg ℓ)
        (Function.update (flipReg none D) none (((flipReg none D) none).set p x)) =
      Function.update D none ((D none).set x p) := by
  funext j
  cases j with
  | none =>
    simp only [l47_flipReg_none, Function.update_self]
    rw [Database.inverse_set, Database.inverse_inverse]
  | some b =>
    simp only [l47_flipReg_none]
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
      Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

/-- **Insertion of the label `p`**: on a basis state with `p ∉ Im(L)`, the inverse compression is
`(M − |L|)^{-1/2} ∑_{x ∉ Dom(L)} |L[x ↦ p]⟩`. -/
private theorem l47_compressReg_single_none (p : Pt n) (a : X) (D : DbReg (regSize n ℓ))
    (hD : (D none).inverse.lookup p = none) :
    compressReg X none true p (EuclideanSpace.single (a, D) 1) =
      (((Real.sqrt ((labelMax n - (D none).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ Finset.univ.filter (fun x => x ∉ (D none).domain),
          EuclideanSpace.single (a, Function.update D none ((D none).set x p)) 1 := by
  rw [compressReg_true, l47_flipLift_single]
  have hl : ((flipReg (none : Reg ℓ) D) none).lookup p = none := by
    rw [l47_flipReg_none, Function.update_self]
    exact hD
  have hf := compressAt_single_of_lookup_eq_none (s := regSize n ℓ) (X := X) (none : Reg ℓ) p a
    (flipReg none D) hl
  have hf' : compressAt (regSize n ℓ) X none p
      (EuclideanSpace.single (a, flipReg (none : Reg ℓ) D) 1) =
      (((Real.sqrt ((labelMax n - ((flipReg (none : Reg ℓ) D) none).size : ℕ) : ℝ))⁻¹ : ℝ) :
          ℂ) •
        ∑ y ∈ Finset.univ.filter (fun y => y ∉ ((flipReg (none : Reg ℓ) D) none).image),
          EuclideanSpace.single (a, Function.update (flipReg none D) none
            (((flipReg none D) none).set p y)) 1 := by
    convert hf
  rw [hf', map_smul, map_sum]
  have hsz : ((flipReg (none : Reg ℓ) D) none).size = (D none).size := by
    rw [l47_flipReg_none, Function.update_self, Database.inverse_size]
  have him : ((flipReg (none : Reg ℓ) D) none).image = (D none).domain := by
    rw [l47_flipReg_none, Function.update_self, Database.inverse_image]
  rw [hsz, him]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [l47_flipLift_single, l47_flip_update_set]

/-- **Deletion of the label `p`**: on a basis state with `L(x₀) = p`, the part of the inverse
compression with `p ∉ Im(L)` is `(M − |L| + 1)^{-1/2} |L[x₀ ↦ ⊥]⟩`. -/
private theorem l47_diagProj_compressReg_single_some (p : Pt n) (a : X) (D : DbReg (regSize n ℓ))
    {x₀ : Pt n} (hD : (D none).inverse.lookup p = some x₀) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
        (compressReg X none true p (EuclideanSpace.single (a, D) 1)) =
      (((Real.sqrt ((labelMax n - ((D none).erase x₀).size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        EuclideanSpace.single (a, Function.update D none ((D none).erase x₀)) 1 := by
  rw [compressReg_true, l47_flipLift_single]
  have hl : ((flipReg (none : Reg ℓ) D) none).lookup p = some x₀ := by
    rw [l47_flipReg_none, Function.update_self]
    exact hD
  have hx₀ : (D none).lookup x₀ = some p := (lookup_inverse _ _ _).mp hD
  set E := ((flipReg (none : Reg ℓ) D) none).erase p with hE
  have hEinv : E.inverse = (D none).erase x₀ := by
    rw [hE, l47_flipReg_none, Function.update_self]
    exact l47_inverse_erase_inverse hx₀
  have hf := compressAt_single_of_lookup_eq_some (s := regSize n ℓ) (X := X) (none : Reg ℓ) p a
    (flipReg none D) hl
  have hf' : compressAt (regSize n ℓ) X none p
      (EuclideanSpace.single (a, flipReg (none : Reg ℓ) D) 1) =
      (((Real.sqrt ((labelMax n - E.size : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          EuclideanSpace.single (a, Function.update (flipReg none D) none E) 1 +
        EuclideanSpace.single (a, flipReg none D) 1 -
        ((((labelMax n - E.size : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ y ∈ Finset.univ.filter (fun y => y ∉ E.image),
            EuclideanSpace.single (a, Function.update (flipReg none D) none (E.set p y)) 1 := by
    convert hf
  rw [hf', map_sub, map_add, map_smul, map_smul, map_sum, map_sub, map_add, map_smul, map_smul,
    map_sum, l47_flipLift_single, l47_flipLift_single, l47_diagProj_single, l47_diagProj_single,
    l47_flipReg_none_flipReg]
  have h1 : flipReg (none : Reg ℓ) (Function.update (flipReg none D) none E) =
      Function.update D none ((D none).erase x₀) := by
    funext j
    cases j with
    | none => simp only [l47_flipReg_none, Function.update_self, hEinv]
    | some b =>
      simp only [l47_flipReg_none]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
        Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
  have hsz : E.size = ((D none).erase x₀).size := by
    rw [← hEinv, Database.inverse_size]
  rw [h1, hsz]
  have hc1 : ((Function.update D none ((D none).erase x₀)) none).inverse.lookup p = none := by
    rw [Function.update_self, ← hEinv, Database.inverse_inverse, hE, lookup_erase,
      ite_eq_left rfl]
  have hc3 : ∀ y ∈ Finset.univ.filter (fun y => y ∉ E.image),
      diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
        (Query.linearLift ((Equiv.refl X).prodCongr (flipReg (n := n) (none : Reg ℓ)))
          (EuclideanSpace.single (a, Function.update (flipReg none D) none (E.set p y)) 1)) =
        0 := by
    intro y _
    rw [l47_flipLift_single, l47_diagProj_single, ite_eq_right]
    simp [l47_flipReg_none, lookup_set]
  rw [Finset.sum_congr rfl hc3, Finset.sum_const_zero, smul_zero, sub_zero]
  simp only [hc1, hD, ↓reduceIte, reduceCtorEq, add_zero]

end LabelFormulas

/-! From worker L47. -/

section Embed

variable {n ℓ : ℕ} {X : Type}

/-- The embedding `v ↦ |a⟩ ⊗ v`. -/
private def l47_emb (a : X) :
    EuclideanSpace ℂ (DbReg (regSize n ℓ)) →ₗ[ℂ] EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) where
  toFun v := WithLp.toLp 2 fun c => if c.1 = a then v c.2 else 0
  map_add' v w := by
    ext c
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' z v := by
    ext c
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private theorem l47_emb_apply (a : X) (v : EuclideanSpace ℂ (DbReg (regSize n ℓ)))
    (c : X × DbReg (regSize n ℓ)) : l47_emb a v c = if c.1 = a then v c.2 else 0 := rfl

private theorem l47_emb_single (a : X) (I : DbReg (regSize n ℓ)) :
    l47_emb a (EuclideanSpace.single I (1 : ℂ)) = EuclideanSpace.single (a, I) 1 := by
  ext ⟨a', J⟩
  rw [l47_emb_apply]
  by_cases ha : a' = a
  · subst ha
    by_cases hJ : J = I
    · subst hJ
      simp
    · simp [hJ]
  · simp [ha]

private theorem l47_emb_mem [Fintype X] {B : Finset (Pt n)} {t : ℕ} (a : X)
    {v : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hv : v ∈ goodSpace ℓ B t) :
    l47_emb a v ∈ goodSpaceW X ℓ B t := by
  refine mem_goodSpaceW_iff.mpr fun a' => ?_
  by_cases ha : a' = a
  · subst ha
    convert hv using 1
    ext J
    simp [slice, l47_emb_apply]
  · convert Submodule.zero_mem (goodSpace ℓ B t) using 1
    ext J
    simp [slice, l47_emb_apply, ha]

private theorem l47_eq_sum_emb [Fintype X] (ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) :
    ψ = ∑ a, l47_emb a (slice a ψ) := by
  ext c
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [l47_emb_apply, slice]

private theorem l47_map_emb_goodVec (T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) (B : Finset (Pt n)) (D : Desc n) (a : X) :
    T (l47_emb a (goodVec ℓ B D)) = ∑ ϕ, if GoodAsg ℓ B D ϕ then
      ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) • ∑ I, if IsDbOf D.H ϕ I then
        T (EuclideanSpace.single (a, I) 1) else 0 else 0 := by
  unfold goodVec dbVec
  simp only [map_sum, map_smul, apply_ite, map_zero, l47_emb_single]

private theorem l47_emb_goodOpsVec (D : Desc n) (a : X) (P : (Fin D.m → Pt n) → Prop)
    [DecidablePred P] (G : (Fin D.m → Pt n) → DbReg (regSize n ℓ) → DbReg (regSize n ℓ)) :
    l47_emb a (∑ ϕ, if P ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf D.H ϕ I then EuclideanSpace.single (G ϕ I) (1 : ℂ) else 0 else 0) =
      ∑ ϕ, if P ϕ then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) •
        ∑ I, if IsDbOf D.H ϕ I then EuclideanSpace.single (a, G ϕ I) (1 : ℂ) else 0 else 0 := by
  simp only [map_sum, map_smul, apply_ite, map_zero, l47_emb_single]

end Embed

/-! From worker L47. -/

section Algebra

/-- Regrouping a double sum whose inner terms split into two families. -/
private theorem l47_split_sum {α β γ δ E : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommGroup E] [Module ℂ E] (g : α → Prop) (r : α → ℂ) (Q : α → β → Prop)
    (P : α → γ → Prop) [∀ a, DecidablePred (P a)] (U : Finset δ) (S : α → β → γ → E)
    (R : α → β → δ → E) :
    (∑ a, if g a then r a • ∑ b, (if Q a b then
        (∑ x ∈ Finset.univ.filter (fun x => P a x), S a b x) + ∑ u ∈ U, R a b u else 0) else 0) =
      (∑ x, ∑ a, if g a ∧ P a x then r a • ∑ b, (if Q a b then S a b x else 0) else 0) +
        ∑ u ∈ U, ∑ a, if g a then r a • ∑ b, (if Q a b then R a b u else 0) else 0 := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : g a
  · simp only [hg, true_and, ↓reduceIte]
    have h1 : ∀ b, (if Q a b then (∑ x ∈ Finset.univ.filter (fun x => P a x), S a b x) +
        ∑ u ∈ U, R a b u
        else 0) = (∑ x, if P a x then (if Q a b then S a b x else 0) else 0) +
          ∑ u ∈ U, (if Q a b then R a b u else 0) := by
      intro b
      by_cases hq : Q a b
      · simp only [hq, ↓reduceIte, Finset.sum_filter]
      · simp [hq]
    simp only [h1, Finset.sum_add_distrib, smul_add]
    congr 1
    · simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hp : P a x
      · simp only [hp, ↓reduceIte]
      · simp [hp]
    · simp only [Finset.smul_sum]
      exact Finset.sum_comm
  · simp [hg]

/-- A double sum with a common scalar factor in its terms. -/
private theorem l47_dsum_smul {α β E : Type*} [Fintype α] [Fintype β] [AddCommGroup E] [Module ℂ E]
    (g : α → Prop) (r : α → ℂ) (Q : α → β → Prop) (F G : α → β → E) (c : ℂ)
    (h : ∀ a b, g a → Q a b → F a b = c • G a b) :
    (∑ a, if g a then r a • ∑ b, (if Q a b then F a b else 0) else 0) =
      c • ∑ a, if g a then r a • ∑ b, (if Q a b then G a b else 0) else 0 := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : g a
  · simp only [hg, ↓reduceIte, Finset.smul_sum, smul_comm c (r a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hq : Q a b
    · simp only [hq, ↓reduceIte, h a b hg hq]
    · simp [hq]
  · simp [hg]

end Algebra

/-! From worker L47. -/

section Predicates

variable {n ℓ m : ℕ}

/-- The point `x` carries no edge record in `D`. -/
private def l47_PtFree (D : DbReg (regSize n ℓ)) (x : Pt n) : Prop :=
  ∀ (α : Color) (b : EdgeClass ℓ) (s : Bool) (e : Fin (regSize n ℓ (some b))),
    slot (ℓ := ℓ) x α = some ⟨b, s, e⟩ → (regView D b s).lookup e = none

/-- The label `p` is recorded at a point without edge records (an isolated labelled vertex). -/
private def l47_IsoLab (p : Pt n) (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ x, (D none).inverse.lookup p = some x ∧ l47_PtFree D x

/-- The label `p` is recorded at a point with an edge record. -/
private def l47_EdgeLab (p : Pt n) (D : DbReg (regSize n ℓ)) : Prop :=
  (D none).inverse.lookup p ≠ none ∧ ¬ l47_IsoLab p D

private theorem l47_inverse_lookup_eq_none_iff {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (p : Pt n) :
    (I none).inverse.lookup p = none ↔ ∀ u, H.lab u ≠ some p := by
  constructor
  · intro h u hu
    rw [label_inverse_lookup_of_isDbOf hI hu] at h
    cases h
  · exact label_inverse_lookup_eq_none_of_isDbOf hI

private theorem l47_isoLab_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (p : Pt n) :
    l47_IsoLab p I ↔ ∃ u, H.lab u = some p ∧ ∀ α, H.nb u α = none := by
  constructor
  · rintro ⟨x, hx, hfree⟩
    have hex : ∃ u, H.lab u = some p := by
      by_contra hne
      push Not at hne
      rw [label_inverse_lookup_eq_none_of_isDbOf hI hne] at hx
      cases hx
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, hu, fun α => ?_⟩
    rcases hv : H.nb u α with _ | v
    · rfl
    · exfalso
      rw [label_inverse_lookup_of_isDbOf hI hu] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨b, s, e, e', hs, -⟩ := exists_slot_of_valid hϕ hv
      obtain ⟨f, -, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs hv
      rw [hfree α b s e hs] at hf
      cases hf
  · rintro ⟨u, hu, hnb⟩
    exact ⟨ϕ u, label_inverse_lookup_of_isDbOf hI hu,
      fun α b s e hs => edge_lookup_eq_none_of_isDbOf hϕ hI hs (hnb α)⟩

private theorem l47_edgeLab_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (p : Pt n) :
    l47_EdgeLab p I ↔ ∃ u, H.lab u = some p ∧ ∃ α, H.nb u α ≠ none := by
  unfold l47_EdgeLab
  rw [Ne, l47_inverse_lookup_eq_none_iff hI, l47_isoLab_iff hϕ hI]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, hu, h2 u hu⟩
  · rintro ⟨u, hu, hα⟩
    refine ⟨fun h => h u hu, ?_⟩
    rintro ⟨u', hu', hnb⟩
    obtain rfl := H.lab_inj _ _ p hu hu'
    obtain ⟨α, hα⟩ := hα
    exact hα (hnb α)

variable {X : Type} [Fintype X]

private theorem l47_diagProj_Q0_mem {B : Finset (Pt n)} {t : ℕ} (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none) ψ ∈
      goodSpaceW X ℓ B t :=
  diagProj_mem_goodSpaceW_of_const (P := fun I => (I none).inverse.lookup p = none)
    (fun _ _ _ _ _ _ _ hI hJ => by
      rw [l47_inverse_lookup_eq_none_iff hI, l47_inverse_lookup_eq_none_iff hJ]) hψ

private theorem l47_diagProj_isoLab_mem {B : Finset (Pt n)} {t : ℕ} (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => l47_IsoLab p c.2) ψ ∈ goodSpaceW X ℓ B t :=
  diagProj_mem_goodSpaceW_of_const (P := fun I => l47_IsoLab p I)
    (fun _ _ _ _ _ hϕ hψ hI hJ => by
      rw [l47_isoLab_iff (valid_of_goodAsg hϕ) hI, l47_isoLab_iff (valid_of_goodAsg hψ) hJ]) hψ

private theorem l47_diagProj_edgeLab_mem {B : Finset (Pt n)} {t : ℕ} (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => l47_EdgeLab p c.2) ψ ∈ goodSpaceW X ℓ B t :=
  diagProj_mem_goodSpaceW_of_const (P := fun I => l47_EdgeLab p I)
    (fun _ _ _ _ _ hϕ hψ hI hJ => by
      rw [l47_edgeLab_iff (valid_of_goodAsg hϕ) hI, l47_edgeLab_iff (valid_of_goodAsg hψ) hJ]) hψ

private theorem l47_goodVec_supportedOn (B : Finset (Pt n)) (D : Desc n) :
    SupportedOn (fun I => ∃ ϕ, GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I) (goodVec ℓ B D) := by
  intro I hI
  rw [goodVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun ϕ _ => ?_
  rw [ite_eq_right (fun h => hI ⟨ϕ, h⟩)]

private theorem l47_diagProj_goodVec_self {B : Finset (Pt n)} {D : Desc n}
    {P : DbReg (regSize n ℓ) → Prop}
    (h : ∀ ϕ I, GoodAsg ℓ B D ϕ → IsDbOf D.H ϕ I → P I) :
    diagProj P (goodVec ℓ B D) = goodVec ℓ B D :=
  diagProj_eq_self_of_supportedOn (l47_goodVec_supportedOn B D)
    fun I ⟨ϕ, hg, hI⟩ => h ϕ I hg hI

private theorem l47_diagProj_goodVec_zero {B : Finset (Pt n)} {D : Desc n}
    {P : DbReg (regSize n ℓ) → Prop}
    (h : ∀ ϕ I, GoodAsg ℓ B D ϕ → IsDbOf D.H ϕ I → ¬ P I) :
    diagProj P (goodVec ℓ B D) = 0 :=
  diagProj_eq_zero_of_supportedOn (l47_goodVec_supportedOn B D)
    fun I ⟨ϕ, hg, hI⟩ => h ϕ I hg hI

private theorem l47_size_label_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) :
    (I none).size = H.numLabels := by
  rw [Database.size_eq_card_edges, hI.1, card_labRecs hϕ]

private theorem l47_size_erase_label {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {u : Fin m}
    {p : Pt n} (hu : H.lab u = some p) : ((I none).erase (ϕ u)).size = H.numLabels - 1 := by
  have hmem : ϕ u ∈ (I none).domain := by
    rw [← not_not (a := ϕ u ∈ _), ← Database.lookup_eq_none, label_lookup_of_isDbOf hϕ hI, hu]
    simp
  unfold Database.size
  rw [Database.erase_domain, Finset.card_erase_of_mem hmem]
  rw [← l47_size_label_of_isDbOf hϕ hI]
  rfl

private theorem l47_sum_not_mem_domain {E : Type*} [AddCommMonoid E] {H : AbsForest n m}
    {ϕ : Fin m → Pt n} (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) (f : Pt n → E) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∉ (I none).domain), f x =
      ∑ x ∈ Finset.univ.filter (fun x => ∀ u, ϕ u ≠ x), f x +
        ∑ u ∈ Finset.univ.filter (fun u => H.lab u = none), f (ϕ u) := by
  have hdom : ∀ x, x ∈ (I none).domain ↔ ∃ u, ϕ u = x ∧ H.lab u ≠ none := by
    intro x
    rw [Database.mem_domain]
    simp only [hI.1, mem_labRecs_iff]
    constructor
    · rintro ⟨y, u, rfl, hu⟩
      exact ⟨u, rfl, by simp [hu]⟩
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hu
      exact ⟨y, u, rfl, hy⟩
  have hset : Finset.univ.filter (fun x => x ∉ (I none).domain) =
      Finset.univ.filter (fun x => ∀ u, ϕ u ≠ x) ∪
        (Finset.univ.filter (fun u => H.lab u = none)).image ϕ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      hdom, not_exists, not_and, not_not]
    constructor
    · intro h
      by_cases hx : ∃ u, ϕ u = x
      · obtain ⟨u, rfl⟩ := hx
        exact Or.inr ⟨u, h u rfl, rfl⟩
      · push Not at hx
        exact Or.inl hx
    · rintro (h | ⟨u, hu, rfl⟩)
      · intro u hu
        exact absurd hu (h u)
      · intro u' hu'
        rwa [hϕ hu']
  have hdisj : Disjoint (Finset.univ.filter (fun x => ∀ u, ϕ u ≠ x))
      ((Finset.univ.filter (fun u => H.lab u = none)).image ϕ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hx hx'
    obtain ⟨u, -, rfl⟩ := hx'
    exact hx u rfl
  rw [hset, Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h => hϕ h]

end Predicates

/-! From worker L47. -/

section Exact

variable {n ℓ : ℕ} {X : Type} [Fintype X]

/-- **Deleting the label from a vertex with an edge keeps goodness exactly.** -/
private theorem l47_delete_edge_mem {B : Finset (Pt n)} {t : ℕ} (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t)
    (hsupp : SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_EdgeLab p c.2) ψ) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
      (compressReg X none true p ψ) ∈ goodSpaceW X ℓ B t := by
  set T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none) ∘L
      compressReg X none true p with hT
  change T ψ ∈ _
  have hψ' : ψ = diagProj (fun c : X × DbReg (regSize n ℓ) => l47_EdgeLab p c.2) ψ :=
    ((supportedOn_iff_diagProj _ _).mp hsupp).symm
  rw [hψ', l47_eq_sum_emb (diagProj _ ψ), map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [slice_diagProj]
  have hv := mem_goodSpaceW_iff.mp hψ a
  generalize slice a ψ = v at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, rfl⟩ := hv
    by_cases hex : ∃ u, D.H.lab u = some p ∧ ∃ α, D.H.nb u α ≠ none
    · obtain ⟨u, hu, hnb⟩ := hex
      rw [l47_diagProj_goodVec_self (fun ϕ I hg hI =>
        (l47_edgeLab_iff (valid_of_goodAsg hg) hI p).mpr ⟨u, hu, hnb⟩), l47_map_emb_goodVec]
      have hc : ∀ ϕ I, GoodAsg ℓ B D ϕ → IsDbOf D.H ϕ I →
          T (EuclideanSpace.single (a, I) 1) =
            (((Real.sqrt ((labelMax n - (D.H.numLabels - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
              EuclideanSpace.single (a, Function.update I none ((I none).update (ϕ u) none)) 1 := by
        intro ϕ I hg hI
        have hinj := (valid_of_goodAsg hg).2
        rw [hT, ContinuousLinearMap.comp_apply,
          l47_diagProj_compressReg_single_some p a I (label_inverse_lookup_of_isDbOf hI hu),
          l47_size_erase_label hinj hI hu, Database.update_none]
      rw [l47_dsum_smul _ _ _ _ _ _ hc]
      refine Submodule.smul_mem _ _ ?_
      have hmem := l47_emb_mem (X := X) a (relabel_mem_goodSpace (ℓ := ℓ) B D u none
        (fun q hq => absurd hq (by simp)) (Or.inr hnb) (t := t)
        (by simp only [hu, reduceCtorEq, ↓reduceIte]; omega))
      rwa [l47_emb_goodOpsVec] at hmem
    · rw [l47_diagProj_goodVec_zero (fun ϕ I hg hI h => hex
        ((l47_edgeLab_iff (valid_of_goodAsg hg) hI p).mp h)), map_zero, map_zero]
      exact Submodule.zero_mem _
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add v w _ _ hv hw =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ hv hw
  | smul z v _ hv =>
    rw [map_smul, map_smul, map_smul]
    exact Submodule.smul_mem _ _ hv

/-- **Inserting a label keeps goodness exactly** (at an unlabelled vertex: relabelling; at a new
point: an isolated vertex). -/
private theorem l47_insert_mem {B : Finset (Pt n)} {t : ℕ} (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t)
    (hsupp : SupportedOn
      (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none) ψ) :
    compressReg X none true p ψ ∈ goodSpaceW X ℓ B (t + 1) := by
  set T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) := compressReg X none true p with hT
  change T ψ ∈ _
  have hψ' : ψ = diagProj
      (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none) ψ :=
    ((supportedOn_iff_diagProj _ _).mp hsupp).symm
  rw [hψ', l47_eq_sum_emb (diagProj _ ψ), map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [slice_diagProj (P := fun I : DbReg (regSize n ℓ) => (I none).inverse.lookup p = none)]
  have hv := mem_goodSpaceW_iff.mp hψ a
  generalize slice a ψ = v at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, rfl⟩ := hv
    by_cases hex : ∀ u, D.H.lab u ≠ some p
    · rw [l47_diagProj_goodVec_self (fun ϕ I _ hI => (l47_inverse_lookup_eq_none_iff hI p).mpr hex),
        l47_map_emb_goodVec]
      have hc : ∀ ϕ I, GoodAsg ℓ B D ϕ → IsDbOf D.H ϕ I →
          T (EuclideanSpace.single (a, I) 1) =
            (((Real.sqrt ((labelMax n - D.H.numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
              ((∑ x ∈ Finset.univ.filter (fun x => ∀ u, ϕ u ≠ x),
                EuclideanSpace.single (a, Function.update I none ((I none).set x p)) 1) +
              ∑ u ∈ Finset.univ.filter (fun u => D.H.lab u = none),
                EuclideanSpace.single
                  (a, Function.update I none ((I none).update (ϕ u) (some p))) 1) := by
        intro ϕ I hg hI
        have hinj := (valid_of_goodAsg hg).2
        rw [hT, l47_compressReg_single_none p a I ((l47_inverse_lookup_eq_none_iff hI p).mpr hex),
          l47_size_label_of_isDbOf hinj hI, l47_sum_not_mem_domain hinj hI]
        simp only [Database.update_some]
      have key := l47_split_sum (E := EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
        (fun ϕ => GoodAsg ℓ B D ϕ) (fun ϕ => ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ))
        (fun ϕ I => IsDbOf D.H ϕ I) (fun ϕ x => ∀ u, ϕ u ≠ x)
        (Finset.univ.filter fun u => D.H.lab u = none)
        (fun ϕ I x => EuclideanSpace.single (a, Function.update I none ((I none).set x p)) 1)
        (fun ϕ I u => EuclideanSpace.single
          (a, Function.update I none ((I none).update (ϕ u) (some p))) 1)
      rw [l47_dsum_smul _ _ _ _ _ _ hc]
      rw [key]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sum_mem _ fun x _ => ?_)
        (Submodule.sum_mem _ fun u hu => ?_))
      · have hmem := l47_emb_mem (X := X) a (addIso_mem_goodSpace (ℓ := ℓ) B D p x hex (t := t + 1)
          (by omega))
        rwa [l47_emb_goodOpsVec] at hmem
      · have hu' : D.H.lab u = none := (Finset.mem_filter.mp hu).2
        have hmem := l47_emb_mem (X := X) a (relabel_mem_goodSpace (ℓ := ℓ) B D u (some p)
          (fun q hq u' _ => by rw [Option.some.inj hq.symm]; exact hex u') (Or.inl (by simp))
          (t := t + 1) (by simp only [hu', ↓reduceIte, reduceCtorEq]; omega))
        rwa [l47_emb_goodOpsVec] at hmem
    · push Not at hex
      obtain ⟨u, hu⟩ := hex
      rw [l47_diagProj_goodVec_zero (fun ϕ I _ hI h =>
        ((l47_inverse_lookup_eq_none_iff hI p).mp h) u hu), map_zero, map_zero]
      exact Submodule.zero_mem _
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add v w _ _ hv hw =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ hv hw
  | smul z v _ hv =>
    rw [map_smul, map_smul, map_smul]
    exact Submodule.smul_mem _ _ hv

end Exact

/-! From worker L47. -/

section Pythagoras

/-- **Pythagoras for vectors with pairwise disjoint supports.** -/
private theorem l47_norm_sq_sum_of_disjoint {ι Y : Type*} [Fintype Y] (s : Finset ι)
    (v : ι → EuclideanSpace ℂ Y) (S : ι → Y → Prop) (hv : ∀ i ∈ s, SupportedOn (S i) (v i))
    (hS : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ c, S i c → S j c → False) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases h : ∃ i ∈ s, S i c
  · obtain ⟨i, hi, hc⟩ := h
    have h0 : ∀ j ∈ s, j ≠ i → v j c = 0 := fun j hj hji =>
      hv j hj c fun hcj => hS i hi j hj (Ne.symm hji) c hc hcj
    rw [Finset.sum_eq_single i h0 (fun h => absurd hi h),
      Finset.sum_eq_single i (fun j hj hji => by rw [h0 j hj hji, norm_zero, sq, zero_mul])
        (fun h => absurd hi h)]
  · push Not at h
    have h0 : ∀ j ∈ s, v j c = 0 := fun j hj => hv j hj c (h j hj)
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun j hj => by rw [h0 j hj, norm_zero, sq,
      zero_mul], norm_zero, sq, zero_mul]

/-- Cauchy–Schwarz for a finite sum. -/
private theorem l47_norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 := sq_sum_le_card_mul_sum_sq

end Pythagoras

/-! From worker L47. -/

section Columns

variable {n ℓ m : ℕ} {X : Type}

/-- The column `∑_{I = I_ϕ} |a, I⟩` of `dbMap` (zero for an invalid `ϕ`). -/
private def l47_dbCol (ℓ : ℕ) (H : AbsForest n m) (a : X) (ϕ : Fin m → Pt n) :
    EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
  ∑ I, if Valid ℓ H ϕ ∧ IsDbOf H ϕ I then EuclideanSpace.single (a, I) 1 else 0

private theorem l47_dbMap_eq_sum [Fintype X] (H : AbsForest n m)
    (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    dbMap ℓ H X ζ = ∑ ϕ, ∑ a, ζ (ϕ, a) • l47_dbCol ℓ H a ϕ := by
  ext ⟨a', D'⟩
  rw [dbMap_apply_eq_sum]
  simp only [l47_dbCol, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single D']
    · by_cases h : Valid ℓ H ϕ ∧ IsDbOf H ϕ D'
      · simp [h]
      · simp [h]
    · intro I _ hI
      split_ifs <;> simp [Ne.symm hI]
    · simp
  · intro a _ ha
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun I _ => ?_)
    split_ifs
    · simp [Ne.symm ha]
    · rfl
  · simp

private theorem l47_dbCol_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} (hv : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (a : X) :
    l47_dbCol ℓ H a ϕ = EuclideanSpace.single (a, I) 1 := by
  unfold l47_dbCol
  rw [Finset.sum_eq_single I]
  · rw [ite_eq_left ⟨hv, hI⟩]
  · intro J _ hJ
    rw [ite_eq_right fun h => absurd (isDbOf_unique h.2 hI) hJ]
  · simp

private theorem l47_dbCol_of_not_valid {H : AbsForest n m} {ϕ : Fin m → Pt n} (hv : ¬ Valid ℓ H ϕ)
    (a : X) : l47_dbCol ℓ H a ϕ = 0 := by
  unfold l47_dbCol
  exact Finset.sum_eq_zero fun I _ => by rw [ite_eq_right fun h => absurd h.1 hv]

/-- `dbMap` only sees injective assignments. -/
private theorem l47_dbMap_congr_inj [Fintype X] {H : AbsForest n m}
    {ζ ζ' : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (h : ∀ ϕ a, Function.Injective ϕ → ζ (ϕ, a) = ζ' (ϕ, a)) :
    dbMap ℓ H X ζ = dbMap ℓ H X ζ' := by
  ext ⟨a, D⟩
  rw [dbMap_apply_eq_sum, dbMap_apply_eq_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with hv
  · exact h ϕ a hv.1.2
  · rfl

private theorem l47_dbMap_supportedOn [Fintype X] (H : AbsForest n m)
    (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    SupportedOn (fun c : X × DbReg (regSize n ℓ) => ∃ ϕ, Valid ℓ H ϕ ∧ IsDbOf H ϕ c.2)
      (dbMap ℓ H X ζ) := by
  intro c hc
  obtain ⟨a, D⟩ := c
  rw [dbMap_apply_eq_sum]
  exact Finset.sum_eq_zero fun ϕ _ => by rw [ite_eq_right fun h => absurd ⟨ϕ, h⟩ hc]

end Columns

/-! From worker L47. -/

section Averages

variable {n m : ℕ} {X : Type}

/-- Summing a coefficient vector of `H` over the location `x ∈ S(ϕ⁻)` of the vertex `y`. -/
private def l47_avgOn (y : Fin (m + 1)) (S : (Fin m → Pt n) → Finset (Pt n)) :
    EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X) →ₗ[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) where
  toFun ζ := WithLp.toLp 2 fun q => ∑ x ∈ S q.1, ζ (y.insertNth x q.1, q.2)
  map_add' ζ ζ' := by
    ext q
    simp [Finset.sum_add_distrib]
  map_smul' z ζ := by
    ext q
    simp [Finset.mul_sum]

private theorem l47_avgOn_apply (y : Fin (m + 1)) (S : (Fin m → Pt n) → Finset (Pt n))
    (ζ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X)) (q : (Fin m → Pt n) × X) :
    l47_avgOn y S ζ q = ∑ x ∈ S q.1, ζ (y.insertNth x q.1, q.2) := rfl

/-- Reindexing a sum over assignments of `H` by the location of `y` and an assignment of
`H − y`. -/
private theorem l47_sum_insertNth {E : Type*} [AddCommMonoid E] (y : Fin (m + 1))
    (g : (Fin (m + 1) → Pt n) → E) :
    ∑ ϕ, g ϕ = ∑ x, ∑ ϕ : Fin m → Pt n, g (y.insertNth x ϕ) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Pt n) y) _ _ fun q => ?_).symm
  have he : (Fin.insertNthEquiv (fun _ => Pt n) y) q = y.insertNth q.1 q.2 :=
    funext fun j => Fin.insertNthEquiv_apply _ _ _ _
  rw [he]

private theorem l47_norm_avgIn_sq_le [Fintype X] (y : Fin (m + 1))
    (Ξ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X)) :
    ‖l47_avgOn y (fun ϕ => Finset.univ.filter fun x => ∃ u, ϕ u = x) Ξ‖ ^ 2 ≤ m * ‖Ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc ∑ q, ‖l47_avgOn y (fun ϕ => Finset.univ.filter fun x => ∃ u, ϕ u = x) Ξ q‖ ^ 2
      ≤ ∑ q : (Fin m → Pt n) × X, (m : ℝ) * ∑ x, ‖Ξ (y.insertNth x q.1, q.2)‖ ^ 2 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [l47_avgOn_apply]
        refine (l47_norm_sum_sq_le _ _).trans ?_
        have hcard : ((Finset.univ.filter fun x => ∃ u, q.1 u = x).card : ℝ) ≤ m := by
          have h1 : (Finset.univ.filter fun x => ∃ u, q.1 u = x) = Finset.univ.image q.1 := by
            ext x
            simp
          rw [h1]
          exact_mod_cast (Finset.card_image_le.trans (by simp))
        refine mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
          (Nat.cast_nonneg _)
    _ = m * ∑ q, ‖Ξ q‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Fintype.sum_prod_type]
        rw [l47_sum_insertNth (E := ℝ) y (fun ϕ => ∑ a, ‖Ξ (ϕ, a)‖ ^ 2)]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ϕ _ => Finset.sum_comm

end Averages

/-! From worker L47. -/

section IsoBase

variable {n ℓ : ℕ}

/-- **The databases from which the isolated vertex labelled `p` of `H` was removed**: databases of
some forest `K` (with few vertices) such that setting the label `p` at any free point gives a
database of `H`. Used to separate the errors of different shapes. -/
private def l47_IsoBase (ℓ : ℕ) {m : ℕ} (H : AbsForest n m) (p : Pt n) (D : DbReg (regSize n ℓ)) :
    Prop :=
  ∃ (m' : ℕ) (K : AbsForest n m') (ϕ : Fin m' → Pt n), 2 * m' < labelMax n ∧ Valid ℓ K ϕ ∧
    IsDbOf K ϕ D ∧ ∀ x, (∀ u, ϕ u ≠ x) → ShapeOf ℓ H (Function.update D none ((D none).set x p))

private theorem l47_isoBase_disjoint {m₁ m₂ : ℕ} {H₁ : AbsForest n m₁} {H₂ : AbsForest n m₂}
    (hdisj : ∀ I, ShapeOf ℓ H₁ I → ¬ ShapeOf ℓ H₂ I) {p : Pt n} {D : DbReg (regSize n ℓ)}
    (h₁ : l47_IsoBase ℓ H₁ p D) (h₂ : l47_IsoBase ℓ H₂ p D) : False := by
  obtain ⟨k₁, K₁, ϕ₁, hk₁, -, -, hs₁⟩ := h₁
  obtain ⟨k₂, K₂, ϕ₂, hk₂, -, -, hs₂⟩ := h₂
  have hcard : (Finset.univ.image ϕ₁ ∪ Finset.univ.image ϕ₂).card <
      (Finset.univ : Finset (Pt n)).card := by
    calc (Finset.univ.image ϕ₁ ∪ Finset.univ.image ϕ₂).card
        ≤ (Finset.univ.image ϕ₁).card + (Finset.univ.image ϕ₂).card := Finset.card_union_le _ _
      _ ≤ k₁ + k₂ := add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ < labelMax n := by omega
      _ = (Finset.univ : Finset (Pt n)).card := by simp
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hx
  exact hdisj _ (hs₁ x hx.1) (hs₂ x hx.2)

end IsoBase

/-! From worker L47. -/

section ShapeFormula

variable {n ℓ m : ℕ} {X : Type} [Fintype X] {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
  {hy : ∀ α, H.nb y α = none}

/-- **Deleting the label of the isolated vertex on one column**: `V†|ϕ⁻ ∪ {y ↦ x}⟩` is
`(M − |λ_{H−y}|)^{-1/2} |ϕ⁻⟩` for `H − y`, when `x ∉ ϕ⁻(U⁻)`. -/
private theorem l47_diagProj_compressReg_dbCol {p : Pt n} (hp : H.lab y = some p) (a : X) (x : Pt n)
    (ϕ : Fin m → Pt n) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
        (compressReg X none true p (l47_dbCol ℓ H a (y.insertNth x ϕ))) =
      if ∀ u, ϕ u ≠ x then
        (((Real.sqrt ((labelMax n - (l47_dropIso H y hy).numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          l47_dbCol ℓ (l47_dropIso H y hy) a ϕ
      else 0 := by
  by_cases hv : Valid ℓ H (y.insertNth x ϕ)
  · obtain ⟨hvK, hx⟩ := (l47_valid_insertNth_iff (hy := hy) x ϕ).mp hv
    obtain ⟨I, hI, -⟩ := existsUnique_isDbOf (ℓ := ℓ) hv
    rw [l47_dbCol_of_isDbOf hv hI, ite_eq_left hx]
    have hlk : (I none).inverse.lookup p = some x := by
      rw [label_inverse_lookup_of_isDbOf hI hp, Fin.insertNth_apply_same]
    rw [l47_diagProj_compressReg_single_some p a I hlk]
    have hsz : ((I none).erase x).size = (l47_dropIso H y hy).numLabels := by
      have h1 := l47_size_erase_label hv.2 hI hp
      rw [Fin.insertNth_apply_same] at h1
      rw [h1, l47_numLabels_dropIso (hy := hy) hp, Nat.add_sub_cancel]
    rw [hsz, l47_dbCol_of_isDbOf hvK (l47_isDbOf_dropIso_of_isDbOf (hy := hy) hp hx hI)]
  · rw [l47_dbCol_of_not_valid hv, map_zero, map_zero]
    split_ifs with hx
    · rw [l47_dbCol_of_not_valid (fun hvK => hv ((l47_valid_insertNth_iff x ϕ).mpr ⟨hvK, hx⟩)),
        smul_zero]
    · rfl

/-- **`V†` on the databases of `H`**: the coefficients are summed over the free locations of the
isolated vertex `y`. -/
private theorem l47_diagProj_compressReg_dbMap {p : Pt n} (hp : H.lab y = some p)
    (ζ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X)) :
    diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
        (compressReg X none true p (dbMap ℓ H X ζ)) =
      (((Real.sqrt ((labelMax n - (l47_dropIso H y hy).numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        dbMap ℓ (l47_dropIso H y hy) X
          (l47_avgOn y (fun ϕ => Finset.univ.filter fun x => ∀ u, ϕ u ≠ x) ζ) := by
  rw [l47_dbMap_eq_sum H ζ, l47_dbMap_eq_sum (l47_dropIso H y hy)]
  simp only [map_sum, map_smul]
  rw [l47_sum_insertNth y]
  simp only [l47_diagProj_compressReg_dbCol (hy := hy) hp]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [l47_avgOn_apply, Finset.sum_smul, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [smul_comm]
  · rw [smul_zero]

/-- **The averaged coefficient vector is a coefficient vector of `H − y`** (the two patterns of `y`
combine into the uniform distribution of its location). -/
private theorem l47_avgAll_mem_coefSub (B : Finset (Pt n)) {F : Finset (Fin (m + 1))}
    {f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    l47_avgOn y (fun _ => Finset.univ) (weightMap (condDist ℓ H B F) X f) ∈
      coefSub ℓ (l47_dropIso H y hy) B (l47_dropF y F) X := by
  set A := l47_locSet B y F with hA
  set c : ℂ := (((Real.sqrt (A.card : ℝ))⁻¹ : ℝ) : ℂ) with hc
  refine Submodule.mem_map.mpr ⟨∑ x ∈ A, c • fun ϕ => f (y.insertNth x ϕ), ?_, ?_⟩
  · exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (l47_coefS_dropIso hf x)
  · ext ⟨ϕ, a⟩
    simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, l47_avgOn_apply]
    rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    simp only [l47_condDist_insertNth (hy := hy), apply_ite Real.sqrt, Real.sqrt_zero,
      apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← hA]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hc,
      Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_mul_inv]
    push_cast
    ring

/-- The numerical constant of the isolated-vertex estimate. -/
private theorem l47_const_ineq {M r m t : ℕ} (hM : 4 * t ≤ M) (hr : r ≤ t) (hm : m + 1 ≤ 2 * t) :
    (((M - r : ℕ) : ℝ))⁻¹ * m * 2 ≤ 32 * t / M := by
  have h1 : ((M - r : ℕ) : ℝ) = M - r := Nat.cast_sub (by omega)
  have hM' : (4 : ℝ) * t ≤ M := by exact_mod_cast hM
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have hm' : (m : ℝ) + 1 ≤ 2 * t := by exact_mod_cast hm
  have ht : (1 : ℝ) ≤ t := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < M - r := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  rw [h1, show ((M : ℝ) - r)⁻¹ * m * 2 = 2 * m / (M - r) by ring,
    div_le_div_iff₀ hpos hMpos]
  nlinarith [mul_le_mul_of_nonneg_right hm' hMpos.le, mul_le_mul_of_nonneg_left hr'
    (show (0 : ℝ) ≤ t by linarith)]

end ShapeFormula

/-! From worker L47. -/

section ShapeEstimate

variable {n ℓ : ℕ} {X : Type} [Fintype X]

private theorem l47_injProj_apply {m : ℕ} (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X))
    (q : (Fin m → Pt n) × X) :
    injProj n m X ζ q = if Function.Injective q.1 then ζ q else 0 := by
  unfold injProj
  rw [diagProj_apply]
  split_ifs <;> rfl

/-- **The isolated-vertex estimate on one shape** [WT26, proof of Lemma 4.7]: deleting the label of
an isolated vertex from the databases of `H` lands within `√(32 t/M)` of `G(t)`, with an error
supported on the databases of `H − y`. -/
private theorem l47_iso_shape_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ (bdPts n ℓ) t)
    {m : ℕ} (H : AbsForest n m) (hrec : H.records ≤ t) (y : Fin m) (hp : H.lab y = some p)
    (hy : ∀ α, H.nb y α = none) :
    ∃ w ∈ goodSpaceW X ℓ (bdPts n ℓ) t,
      SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_IsoBase ℓ H p c.2)
        (diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
          (compressReg X none true p
            (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ)) - w) ∧
      ‖diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
          (compressReg X none true p
            (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ)) - w‖ ^ 2 ≤
        32 * t / labelMax n *
          ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2 := by
  cases m with
  | zero => exact y.elim0
  | succ m =>
  -- numerical facts
  have hm2 : m + 1 ≤ 2 * t := (AbsForest.card_le_two_mul_records H).trans (by omega)
  have hM : 4 * t ≤ labelMax n := by
    have h1 : 2 ^ n ≤ labelMax n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : t + 2 ≤ (t + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hcm : 8 * (m + 1) * (bdPts n ℓ).card ≤ 2 ^ n := by
    have : 8 * (m + 1) ≤ 16 * (t + 2) := by omega
    exact (Nat.mul_le_mul_right _ this).trans h16
  have hcm' : 64 * (n + 1) * (m + 1) ^ 3 ≤ 2 ^ n := by
    have h1 : (m + 1) ^ 3 ≤ (2 * (t + 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (2 * (t + 2)) ^ 3 = 8 * (t + 2) ^ 3 := by ring
    calc 64 * (n + 1) * (m + 1) ^ 3 ≤ 64 * (n + 1) * (8 * (t + 2) ^ 3) := by
          rw [← h2]; exact Nat.mul_le_mul_left _ h1
      _ = 512 * (n + 1) * (t + 2) ^ 3 := by ring
      _ ≤ 2 ^ n := h512
  set K := l47_dropIso H y hy with hK
  have hrK : K.numLabels ≤ t := by
    have h1 : H.numLabels = K.numLabels + 1 := l47_numLabels_dropIso (hy := hy) hp
    have h2 : H.numLabels ≤ H.records := Nat.le_add_left _ _
    omega
  have hrecK : K.records ≤ t := by
    have h1 : H.records = K.records + 1 := l47_records_dropIso (hy := hy) hp
    omega
  set cK : ℂ := (((Real.sqrt ((labelMax n - K.numLabels : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) with hcK
  obtain ⟨f, hfS, -, hrepr, hnorm⟩ := exists_coef_repr hn hℓ2 hℓn hψ H hcm hcm'
  set ξ : Finset (Fin (m + 1)) → EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X) :=
    fun F => weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F) with hξ
  set Ξ := ∑ F, ξ F with hΞ
  set Sout : (Fin m → Pt n) → Finset (Pt n) := fun ϕ => Finset.univ.filter fun x => ∀ u, ϕ u ≠ x
  set Sall : (Fin m → Pt n) → Finset (Pt n) := fun _ => Finset.univ
  set Sin : (Fin m → Pt n) → Finset (Pt n) := fun ϕ => Finset.univ.filter fun x => ∃ u, ϕ u = x
  refine ⟨cK • ∑ F, dbMap ℓ K X (l47_avgOn y Sall (ξ F)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun F _ => ?_)
    exact dbMap_mem_goodSpaceW _ K hrecK _ (l47_avgAll_mem_coefSub (hy := hy) _ (hfS F))
  -- the error identity
  have herr : diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
      (compressReg X none true p
      (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ)) -
      cK • ∑ F, dbMap ℓ K X (l47_avgOn y Sall (ξ F)) =
      -(cK • dbMap ℓ K X (l47_avgOn y Sin Ξ)) := by
    have e1 : ∑ F, dbMap ℓ H X (injProj n (m + 1) X (ξ F)) =
        dbMap ℓ H X (injProj n (m + 1) X Ξ) := by
      rw [hΞ, map_sum, map_sum]
    have e2 : ∑ F, dbMap ℓ K X (l47_avgOn y Sall (ξ F)) = dbMap ℓ K X (l47_avgOn y Sall Ξ) := by
      rw [hΞ, map_sum, map_sum]
    rw [hrepr, e1, e2, l47_diagProj_compressReg_dbMap (hy := hy) hp, ← smul_sub, ← smul_neg,
      ← map_sub, ← map_neg]
    refine congrArg (cK • ·) (l47_dbMap_congr_inj fun ϕ a hϕ => ?_)
    simp only [Sall, Sin, PiLp.sub_apply, PiLp.neg_apply, l47_avgOn_apply, l47_injProj_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ∀ u, ϕ u ≠ x)]
    have hfilt : Finset.univ.filter (fun x => ¬ ∀ u, ϕ u ≠ x) =
        Finset.univ.filter (fun x => ∃ u, ϕ u = x) := by
      ext x
      simp
    rw [hfilt]
    have hin : ∀ x ∈ Finset.univ.filter (fun x => ∀ u, ϕ u ≠ x),
        (if Function.Injective (y.insertNth x ϕ, a).1 then Ξ (y.insertNth x ϕ, a) else 0) =
          Ξ (y.insertNth x ϕ, a) := by
      intro x hx
      rw [ite_eq_left ((l47_injective_insertNth_iff x ϕ).mpr
        ⟨hϕ, (Finset.mem_filter.mp hx).2⟩)]
    rw [Finset.sum_congr rfl hin]
    abel
  refine ⟨?_, ?_⟩
  · rw [herr]
    intro c hc
    rw [PiLp.neg_apply, PiLp.smul_apply]
    by_cases hex : ∃ ϕ, Valid ℓ K ϕ ∧ IsDbOf K ϕ c.2
    · exfalso
      obtain ⟨ϕ, hv, hI⟩ := hex
      refine hc ⟨m, K, ϕ, by omega, hv, hI, fun x hx => ?_⟩
      exact ⟨y.insertNth x ϕ, (l47_valid_insertNth_iff (hy := hy) x ϕ).mpr ⟨hv, hx⟩,
        l47_isDbOf_of_isDbOf_dropIso (hy := hy) hp hx hI⟩
    · rw [l47_dbMap_supportedOn K _ c hex, smul_zero, neg_zero]
  · rw [herr, norm_neg, norm_smul, mul_pow]
    have hcK2 : ‖cK‖ ^ 2 = (((labelMax n - K.numLabels : ℕ) : ℝ))⁻¹ := by
      rw [hcK, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hΞn : ‖Ξ‖ ^ 2 = ∑ F, ‖ξ F‖ ^ 2 := by
      refine l47_norm_sq_sum_of_disjoint _ _
        (fun F q => bdSet (bdPts n ℓ) q.1 = F) (fun F _ q hq => ?_)
        (fun F _ F' _ hne q h1 h2 => hne (h1.symm.trans h2))
      simp only [hξ, weightMap, LinearMap.coe_mk, AddHom.coe_mk]
      unfold condDist
      rw [ite_eq_right hq, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    have hdb := norm_dbMap_sq_le (ℓ := ℓ) K (l47_avgOn y Sin Ξ)
    have hav := l47_norm_avgIn_sq_le y Ξ
    have haut := l47_card_aut_dropIso_le (H := H) (y := y) (hy := hy)
    have hconst := l47_const_ineq hM hrK hm2
    have hautpos : (0 : ℝ) ≤ (aut K).card := Nat.cast_nonneg _
    have hsum0 : 0 ≤ ∑ F, ‖ξ F‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have haut' : ((aut K).card : ℝ) ≤ (aut H).card := by exact_mod_cast haut
    have hstep : ‖dbMap ℓ K X (l47_avgOn y Sin Ξ)‖ ^ 2 ≤ m *
        (2 * ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2) := by
      calc ‖dbMap ℓ K X (l47_avgOn y Sin Ξ)‖ ^ 2
          ≤ (aut K).card * ‖l47_avgOn y Sin Ξ‖ ^ 2 := hdb
        _ ≤ (aut K).card * (m * ‖Ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hav hautpos
        _ = m * ((aut K).card * ∑ F, ‖ξ F‖ ^ 2) := by rw [hΞn]; ring
        _ ≤ m * ((aut H).card * ∑ F, ‖ξ F‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haut' hsum0) (Nat.cast_nonneg _)
        _ ≤ m * (2 * ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
    rw [hcK2]
    calc (((labelMax n - K.numLabels : ℕ) : ℝ))⁻¹ * ‖dbMap ℓ K X (l47_avgOn y Sin Ξ)‖ ^ 2
        ≤ (((labelMax n - K.numLabels : ℕ) : ℝ))⁻¹ * (m *
          (2 * ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ((((labelMax n - K.numLabels : ℕ) : ℝ))⁻¹ * m * 2) *
          ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2 := by ring
      _ ≤ 32 * t / labelMax n *
          ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ H c.2) ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sq_nonneg _)

end ShapeEstimate

/-! From worker L47. -/

section Assembly

variable {n ℓ : ℕ}

private theorem l47_goodSpaceW_mono {X : Type} [Fintype X] (B : Finset (Pt n)) {t t' : ℕ}
    (h : t ≤ t')
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ B t) :
    ψ ∈ goodSpaceW X ℓ B t' :=
  mem_goodSpaceW_iff.mpr fun x => goodSpace_mono B h (mem_goodSpaceW_iff.mp hψ x)

/-- **The isolated-vertex estimate** [WT26, proof of Lemma 4.7]: on good vectors whose label `p`
sits at an isolated vertex, deleting the label lands within `√(32 t/M)` of `G(t)`. -/
private theorem l47_iso_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) {X : Type} [Fintype X] (p : Pt n)
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hψ : ψ ∈ goodSpaceW X ℓ (bdPts n ℓ) t)
    (hiso : SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_IsoLab p c.2) ψ) :
    ∃ w ∈ goodSpaceW X ℓ (bdPts n ℓ) t,
      ‖diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
          (compressReg X none true p ψ) - w‖ ^ 2 ≤ 32 * t / labelMax n * ‖ψ‖ ^ 2 := by
  obtain ⟨ι, _, ms, Hs, hrec, hdisj, hsum⟩ := exists_shape_decomp (bdPts n ℓ) hψ
  have hper : ∀ i, ∃ w ∈ goodSpaceW X ℓ (bdPts n ℓ) t,
      SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_IsoBase ℓ (Hs i) p c.2)
        (diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
          (compressReg X none true p
            (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ)) - w) ∧
      ‖diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
          (compressReg X none true p
            (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ)) - w‖ ^ 2 ≤
        32 * t / labelMax n *
          ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ‖ ^ 2 := by
    intro i
    by_cases hex : ∃ y, (Hs i).lab y = some p ∧ ∀ α, (Hs i).nb y α = none
    · obtain ⟨y, hp, hy⟩ := hex
      exact l47_iso_shape_estimate hn hℓ2 hℓn h16 h512 p hψ (Hs i) (hrec i) y hp hy
    · have h0 : diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ = 0 := by
        ext c
        rw [diagProj_apply, PiLp.zero_apply]
        split_ifs with hc
        · obtain ⟨ϕ, hv, hI⟩ := hc
          refine hiso c fun h => hex ?_
          exact (l47_isoLab_iff hv hI p).mp h
        · rfl
      refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · rw [h0, map_zero, map_zero, sub_zero]
        exact l47_supportedOn_zero _
      · rw [h0, map_zero, map_zero, sub_zero, norm_zero]
        simp
  choose w hwmem hwsupp hwnorm using hper
  refine ⟨∑ i, w i, Submodule.sum_mem _ fun i _ => hwmem i, ?_⟩
  have hdecomp : diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
      (compressReg X none true p ψ) - ∑ i, w i =
      ∑ i, (diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
        (compressReg X none true p
          (diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ)) - w i) := by
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [hdecomp, l47_norm_sq_sum_of_disjoint _ _
    (fun i c => l47_IsoBase ℓ (Hs i) p c.2) (fun i _ => hwsupp i)
    (by
      intro i _ j _ hij c h1 h2
      exact l47_isoBase_disjoint (hdisj i j hij) h1 h2)]
  have hψn : ‖ψ‖ ^ 2 = ∑ i,
      ‖diagProj (fun c : X × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) c.2) ψ‖ ^ 2 := by
    conv_lhs => rw [hsum]
    refine l47_norm_sq_sum_of_disjoint _ _ (fun i c => ShapeOf ℓ (Hs i) c.2)
      (fun i _ c hc => ?_) (fun i _ j _ hij c h1 h2 => hdisj i j hij c.2 h1 h2)
    rw [diagProj_apply, ite_eq_right hc]
  rw [hψn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hwnorm i

/-- **The inverse-label compression at a fixed label** moves `G(t)` into `G(t + 1)` up to
`8 √(t/M)` [WT26, proof of Lemma 4.7]. -/
private theorem l47_compressReg_label_approx (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) {X : Type} [Fintype X] (p : Pt n)
    {z : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hz : z ∈ goodSpaceW X ℓ (bdPts n ℓ) t) :
    ∃ w ∈ goodSpaceW X ℓ (bdPts n ℓ) (t + 1),
      ‖compressReg X none true p z - w‖ ≤ 8 * Real.sqrt ((t : ℝ) / labelMax n) * ‖z‖ := by
  set C := compressReg X none true p with hC
  set P0 := diagProj (fun c : X × DbReg (regSize n ℓ) => (c.2 none).inverse.lookup p = none)
    with hP0
  set Pe := diagProj (fun c : X × DbReg (regSize n ℓ) => l47_EdgeLab p c.2) with hPe
  set Pi := diagProj (fun c : X × DbReg (regSize n ℓ) => l47_IsoLab p c.2) with hPi
  have hsplit : z = P0 z + (Pe z + Pi z) := by
    ext c
    simp only [hP0, hPe, hPi, PiLp.add_apply, diagProj_apply, l47_EdgeLab]
    by_cases h0 : (c.2 none).inverse.lookup p = none
    · have hni : ¬ l47_IsoLab p c.2 := fun ⟨x, hx, _⟩ => by rw [h0] at hx; cases hx
      simp [h0, hni]
    · by_cases hi : l47_IsoLab p c.2 <;> simp [h0, hi]
  have hz0 : P0 z ∈ goodSpaceW X ℓ (bdPts n ℓ) t := l47_diagProj_Q0_mem p hz
  have hze : Pe z ∈ goodSpaceW X ℓ (bdPts n ℓ) t := l47_diagProj_edgeLab_mem p hz
  have hzi : Pi z ∈ goodSpaceW X ℓ (bdPts n ℓ) t := l47_diagProj_isoLab_mem p hz
  have hs0 : SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p = none) (P0 z) := fun c hc => by
    rw [hP0, diagProj_apply, ite_eq_right hc]
  have hse : SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_EdgeLab p c.2) (Pe z) :=
    fun c hc => by rw [hPe, diagProj_apply, ite_eq_right hc]
  have hsi : SupportedOn (fun c : X × DbReg (regSize n ℓ) => l47_IsoLab p c.2) (Pi z) :=
    fun c hc => by rw [hPi, diagProj_apply, ite_eq_right hc]
  have hs1 : SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p ≠ none) (Pe z + Pi z) := by
    refine supportedOn_add (supportedOn_mono (fun c h => h.1) hse)
      (supportedOn_mono (fun c h => ?_) hsi)
    obtain ⟨x, hx, -⟩ := h
    rw [hx]
    simp
  obtain ⟨wi, hwi, hbound⟩ := l47_iso_estimate hn hℓ2 hℓn h16 h512 p hzi hsi
  have hde : P0 (C (Pe z)) ∈ goodSpaceW X ℓ (bdPts n ℓ) t := l47_delete_edge_mem p hze hse
  set w := P0 (C (Pe z)) + P0 wi with hw
  have hwmem : w ∈ goodSpaceW X ℓ (bdPts n ℓ) t :=
    Submodule.add_mem _ hde (l47_diagProj_Q0_mem p hwi)
  have hPP : ∀ v, P0 (P0 v) = P0 v := fun v => by
    ext c
    simp only [hP0, diagProj_apply]
    split_ifs <;> rfl
  have hsP : ∀ v, SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p = none) (P0 v) := fun v c hc => by
    rw [hP0, diagProj_apply, ite_eq_right hc]
  have hsw : SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p = none) w := supportedOn_add (hsP _) (hsP _)
  refine ⟨w + C (P0 z) + (Pe z + Pi z) - C w, ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact l47_goodSpaceW_mono _ (Nat.le_succ t) hwmem
    · exact l47_insert_mem p hz0 hs0
    · exact l47_goodSpaceW_mono _ (Nat.le_succ t) (Submodule.add_mem _ hze hzi)
    · exact l47_insert_mem p hwmem hsw
  -- the error vector
  set d := P0 (C (Pe z + Pi z)) with hd
  set e := d - w with he
  have hblock := l47_compressReg_true_block (X := X) (none : Reg ℓ) p hs1
  have hid : C z - (w + C (P0 z) + (Pe z + Pi z) - C w) = e - C e := by
    have h1 : C z = C (P0 z) + C (Pe z + Pi z) := by
      conv_lhs => rw [hsplit]
      rw [map_add]
    rw [h1, he, map_sub, hC, hblock]
    abel
  have hse' : SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p = none) e := supportedOn_sub (hsP _) hsw
  have hsCe : SupportedOn (fun c : X × DbReg (regSize n ℓ) =>
      (c.2 none).inverse.lookup p ≠ none) (C e) :=
    l47_compressReg_true_supportedOn (X := X) (none : Reg ℓ) p hse'
  have horth : inner ℂ e (C e) = 0 :=
    inner_eq_zero_of_supportedOn hse' hsCe fun c h1 h2 => h2 h1
  have hnormC : ‖C e‖ = ‖e‖ := norm_compressReg X none true p e
  have hesq : ‖e - C e‖ ^ 2 = 2 * ‖e‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, horth, hnormC]
    simp only [map_zero, mul_zero, sub_zero]
    ring
  have he_eq : e = P0 (P0 (C (Pi z)) - wi) := by
    rw [he, hd, hw, map_add, map_add, map_sub, hPP]
    abel
  have hebound : ‖e‖ ^ 2 ≤ 32 * t / labelMax n * ‖z‖ ^ 2 := by
    have h1 : ‖e‖ ≤ ‖P0 (C (Pi z)) - wi‖ := by
      rw [he_eq, hP0]
      exact norm_diagProj_le _ _
    have h2 : ‖Pi z‖ ≤ ‖z‖ := by
      rw [hPi]
      exact norm_diagProj_le _ _
    have h3 : (0 : ℝ) ≤ 32 * t / labelMax n := by positivity
    calc ‖e‖ ^ 2 ≤ ‖P0 (C (Pi z)) - wi‖ ^ 2 := by gcongr
      _ ≤ 32 * t / labelMax n * ‖Pi z‖ ^ 2 := hbound
      _ ≤ 32 * t / labelMax n * ‖z‖ ^ 2 := by gcongr
  rw [hid]
  have hrhs : (8 * Real.sqrt ((t : ℝ) / labelMax n) * ‖z‖) ^ 2 =
      2 * (32 * t / labelMax n * ‖z‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hesq, hrhs]
  linarith

end Assembly

/-! From worker L47. -/

section InvLabel

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **`pC^{inv}_{lab}` moves `G(t)` into `G(t + 1)` up to `8 √(t/M)`** [WT26, Lemma 4.7], in the
form of the criterion `norm_sub_comp_starProjection_le`. -/
theorem invLabelComp_approx_goodSpaceW (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) :
    ∀ z ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t, ∃ w ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1),
      ‖invLabelComp n ℓ W z - w‖ ≤ 8 * Real.sqrt ((t : ℝ) / labelMax n) * ‖z‖ := by
  refine approx_of_sectors (fun c : QB n W × DbReg (regSize n ℓ) => c.1) _ _ _
    (fun k ψ hψ => diagProj_fst_mem_goodSpaceW _ t (fun x => x = k) hψ)
    (fun k ψ hψ => diagProj_fst_mem_goodSpaceW _ (t + 1) (fun x => x = k) hψ)
    (fun k ψ hψ => supportedOn_invLabelComp_fst k hψ) (by positivity) ?_
  intro k ψ hψ hk
  by_cases hq : ∃ l α p, queryOf k = some (l, α) ∧ ptOfLabel? l = some p
  · obtain ⟨l, α, p, hql, hpl⟩ := hq
    rw [l47_invLabelComp_eq_compressReg_of_supportedOn hql hpl hk]
    exact l47_compressReg_label_approx hn hℓ2 hℓn h16 h512 p hψ
  · push Not at hq
    refine ⟨ψ, l47_goodSpaceW_mono _ (Nat.le_succ t) hψ, ?_⟩
    rw [l47_invLabelComp_eq_self_of_supportedOn (fun l α p h => hq l α p h) hk, sub_self, norm_zero]
    positivity

end InvLabel

end QuantumQueryProblems.WeldedTrees.Good
