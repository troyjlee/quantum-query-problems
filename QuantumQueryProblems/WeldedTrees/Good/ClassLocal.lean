import QuantumQueryProblems.WeldedTrees.Good.Preservation

/-!
# Class-local surgery (WT6)

Proof-only tools for [WT26, Lemma 4.11]: class-local parts of databases and their replacement,
locality of the local terms `T_b` of Lemma 3.8 on the supports of canonical good vectors,
restriction and enlargement of descriptions, and the surgery lemma: replacing the class-local part
of a canonical good vector gives a good vector.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker L411. -/

section
variable {n ℓ : ℕ}

/-- **The class-local part `I_b` of a database** [WT26, Lemma 3.8]: the register of class `b` and
the label records at the points of `V_class(b)` (`none` elsewhere). Two databases have the same
class-local part exactly when `SameIn b` holds (`classContent_eq_iff`). -/
def classContent (b : EdgeClass ℓ) (I : DbReg (regSize n ℓ)) :
    Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)) :=
  (I (some b), fun x => if x ∈ classPts (n := n) b then (I none).lookup x else none)

theorem classContent_eq_iff {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)} :
    classContent b I = classContent b J ↔ SameIn b I J := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, fun x hx => ?_⟩
    have := congrFun (congrArg Prod.snd h) x
    simpa only [classContent, hx, ↓reduceIte] using this
  · rintro ⟨h1, h2⟩
    refine Prod.ext h1 (funext fun x => ?_)
    simp only [classContent]
    split_ifs with hx
    · exact h2 x hx
    · rfl

/-- **The class-local replacement** [WT26, proof of Lemma 4.11]: the vector
`J ↦ [J_b = κ] ∑_{I : I_{¬b} = J_{¬b}} g(I)`. On a vector whose support has a constant class-local
part, it replaces that part by `κ` and keeps the rest of each database (databases that would have
colliding labels are dropped). -/
def classRepl (b : EdgeClass ℓ) (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    EuclideanSpace ℂ (DbReg (regSize n ℓ)) →ₗ[ℂ] EuclideanSpace ℂ (DbReg (regSize n ℓ)) where
  toFun g := WithLp.toLp 2 fun J =>
    if classContent b J = κ then ∑ I ∈ Finset.univ.filter (fun I => SameOut b I J), g I else 0
  map_add' g h := by
    ext J
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    split_ifs <;> simp
  map_smul' c g := by
    ext J
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum]

theorem classRepl_apply (b : EdgeClass ℓ)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)))
    (g : EuclideanSpace ℂ (DbReg (regSize n ℓ))) (J : DbReg (regSize n ℓ)) :
    classRepl b κ g J =
      if classContent b J = κ then ∑ I ∈ Finset.univ.filter (fun I => SameOut b I J), g I
      else 0 := rfl

/-- **A description has class-local part `κ`**: every database of a good assignment has
class-local part `κ`. -/
def HasContent (ℓ : ℕ) (B : Finset (Pt n)) (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) : Prop :=
  ∀ ϕ, GoodAsg ℓ B D ϕ → ∀ I, IsDbOf D.H ϕ I → classContent b I = κ

/-! ### Locality on the support of a good vector -/

/-- **A vertex placed in the boundary set is pinned**: if a good assignment places `u` in `B`,
then `u` lies in its chosen tree component and every good assignment places it at the same
point. -/
theorem eq_of_goodAsg_of_mem {B : Finset (Pt n)} {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (hψ : GoodAsg ℓ B D ψ) {u : Fin D.m} (hu : ϕ u ∈ B) : ϕ u = ψ u := by
  obtain ⟨r, ⟨hr, hur⟩, _⟩ := D.reps_spec u
  have ht : u ∈ treeComp D.H ϕ r := by
    by_contra hn
    exact hϕ.2.2.1 r hr u hur.symm hn hu
  have he := (hϕ.2.1 r hr).trans (hψ.2.1 r hr).symm
  have ets : treeComp D.H ϕ r = treeComp D.H ψ r := congrArg Prod.fst he
  have ht' : u ∈ treeComp D.H ψ r := ets ▸ ht
  have hv := congrFun (congrArg Prod.snd he) u
  simpa only [fixedData, ite_eq_left (treeComp_subset_fixSet _ _ _ ht),
    ite_eq_left (treeComp_subset_fixSet _ _ _ ht'), Option.some.injEq] using hv

/-- A point with a slot of class `b` lies in `V_class(b)`. -/
theorem mem_classPts_of_slot {b : EdgeClass ℓ} {x : Pt n} {α : Color} {d : Bool}
    {i : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, d, i⟩) :
    x ∈ classPts (n := n) b := by
  apply mem_classPts_of_edgeInstr (α := α) (inv := d) (x := i)
  simp [edgeInstr_labelOfPt, hs]

private theorem l411_edgeRecs_subset {B : Finset (Pt n)} {b : EdgeClass ℓ}
    (hbB : classPts (n := n) b ⊆ B) {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (hψ : GoodAsg ℓ B D ψ) :
    edgeRecs D.H ϕ b ⊆ edgeRecs D.H ψ b := by
  intro p hp
  obtain ⟨u, v, α, huv, hu, hv⟩ := mem_edgeRecs_iff.mp hp
  have eu := eq_of_goodAsg_of_mem hϕ hψ (hbB (mem_classPts_of_slot hu))
  have ev := eq_of_goodAsg_of_mem hϕ hψ (hbB (mem_classPts_of_slot hv))
  exact mem_edgeRecs_iff.mpr ⟨u, v, α, huv, eu ▸ hu, ev ▸ hv⟩

/-- **The class-local part is constant on the support of a good vector** when
`V_class(b) ⊆ B`. -/
theorem sameIn_of_goodAsg {B : Finset (Pt n)} {b : EdgeClass ℓ}
    (hbB : classPts (n := n) b ⊆ B) {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (hψ : GoodAsg ℓ B D ψ) {I J : DbReg (regSize n ℓ)}
    (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) : SameIn b I J := by
  constructor
  · apply Database.ext
    rw [hI.2 b, hJ.2 b]
    exact Finset.Subset.antisymm (l411_edgeRecs_subset hbB hϕ hψ) (l411_edgeRecs_subset hbB hψ hϕ)
  · intro x hx
    by_cases hxϕ : ∃ u, ϕ u = x
    · obtain ⟨u, rfl⟩ := hxϕ
      have e := eq_of_goodAsg_of_mem hϕ hψ (hbB hx)
      rw [label_lookup_of_isDbOf hϕ.2.2.2 hI, e, label_lookup_of_isDbOf hψ.2.2.2 hJ]
    · rw [label_lookup_eq_none_of_isDbOf hI (fun u e => hxϕ ⟨u, e⟩),
        label_lookup_eq_none_of_isDbOf hJ]
      intro u e
      exact hxϕ ⟨u, (eq_of_goodAsg_of_mem hψ hϕ (hbB (e ▸ hx))).symm.trans e⟩

/-- The labels used outside `V_class(b)` by `I_ϕ` are the labels of the vertices placed outside
`V_class(b)`. -/
theorem mem_outLabels_iff_of_isDbOf {b : EdgeClass ℓ} {m : ℕ} {H : AbsForest n m}
    {ϕ : Fin m → Pt n} {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (l : Pt n) :
    l ∈ outLabels b I ↔ ∃ u, H.lab u = some l ∧ ϕ u ∉ classPts (n := n) b := by
  simp only [outLabels, Finset.mem_image, Finset.mem_filter, hI.1]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, hout⟩, rfl⟩
    obtain ⟨u, he, hy⟩ := mem_labRecs_iff.mp h
    exact ⟨u, hy, he ▸ hout⟩
  · rintro ⟨u, h, hnot⟩
    exact ⟨(ϕ u, l), ⟨mem_labRecs_iff.mpr ⟨u, rfl, h⟩, hnot⟩, rfl⟩

/-- **The labels used outside the class are constant on the support of a good vector** when
`V_class(b) ⊆ B`. -/
theorem outLabels_eq_of_goodAsg {B : Finset (Pt n)} {b : EdgeClass ℓ}
    (hbB : classPts (n := n) b ⊆ B) {D : Desc n} {ϕ ψ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (hψ : GoodAsg ℓ B D ψ) {I J : DbReg (regSize n ℓ)}
    (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) : outLabels b I = outLabels b J := by
  ext l
  rw [mem_outLabels_iff_of_isDbOf hI, mem_outLabels_iff_of_isDbOf hJ]
  constructor
  · rintro ⟨u, hu, hn⟩
    exact ⟨u, hu, fun h => hn (eq_of_goodAsg_of_mem hψ hϕ (hbB h) ▸ h)⟩
  · rintro ⟨u, hu, hn⟩
    exact ⟨u, hu, fun h => hn (eq_of_goodAsg_of_mem hϕ hψ (hbB h) ▸ h)⟩

/-- The support of a canonical good vector consists of databases of good assignments. -/
theorem exists_goodAsg_of_goodVec_ne_zero {B : Finset (Pt n)} {D : Desc n}
    {I : DbReg (regSize n ℓ)} (h : goodVec ℓ B D I ≠ 0) :
    ∃ ϕ, GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I := by
  rw [goodVec_apply_eq_sum] at h
  obtain ⟨ϕ, -, hϕ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hϕ with h'
  · exact ⟨ϕ, h'⟩
  · exact absurd rfl hϕ

/-- **The support condition of the decomposition**: on the support of a canonical good vector for a
boundary set containing `V_class(b)`, the class-local part and the labels used outside the class
are constant. -/
theorem goodVec_support_const {B : Finset (Pt n)} {b : EdgeClass ℓ}
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n) {I J : DbReg (regSize n ℓ)}
    (hI : goodVec ℓ B D I ≠ 0) (hJ : goodVec ℓ B D J ≠ 0) :
    SameIn b I J ∧ outLabels b I = outLabels b J := by
  obtain ⟨ϕ, hϕ, hϕI⟩ := exists_goodAsg_of_goodVec_ne_zero hI
  obtain ⟨ψ, hψ, hψJ⟩ := exists_goodAsg_of_goodVec_ne_zero hJ
  exact ⟨sameIn_of_goodAsg hbB hϕ hψ hϕI hψJ, outLabels_eq_of_goodAsg hbB hϕ hψ hϕI hψJ⟩

/-- The point of a slot is the structural index of the tail of its edge (`d = false`) or of the
head (`d = true`). -/
private theorem l411_labelOfPt_of_slot {b : EdgeClass ℓ} {x : Pt n} {α : Color} {d : Bool}
    {i : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, d, i⟩) :
    labelOfPt x = svLabel (if d then edgeHead ((edgeEquiv n ℓ b) i).val α
      else ((edgeEquiv n ℓ b) i).val) := by
  obtain ⟨v, t, hv, he, _, ht, hi⟩ := slot_eq_some_iff_edgeAt.mp hs
  subst i
  simp only [Equiv.apply_symm_apply]
  rw [← svLabel_of_labelSV? hv]
  rcases edgeAt_spec he with ⟨rfl, rfl⟩ | ⟨rfl, hh⟩ <;> simp_all

/-- **Every point of `V_class(b)` is a slot of class `b`** (of the class color), when
`ℓ + 2 ≤ n`. -/
theorem exists_slot_of_mem_classPts (hr : ℓ + 2 ≤ n) {b : EdgeClass ℓ} {x : Pt n}
    (hx : x ∈ classPts (n := n) b) :
    ∃ (d : Bool) (i : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x (classColor b) = some ⟨b, d, i⟩ := by
  obtain ⟨t, ht, hx⟩ := (mem_classPts_iff x).mp hx
  let i := (edgeEquiv n ℓ b).symm ⟨t, ht⟩
  have ht' : ((edgeEquiv n ℓ b) i).val = t := by simp [i]
  rcases hx with h | h
  · obtain ⟨y, hy⟩ := exists_slot hr b false i
    have he : labelOfPt y = labelOfPt x :=
      (by simpa [ht'] using l411_labelOfPt_of_slot hy : labelOfPt y = svLabel t).trans h
    have hxy : y = x := Fin.succ_inj.mp he
    exact ⟨false, i, hxy ▸ hy⟩
  · obtain ⟨y, hy⟩ := exists_slot hr b true i
    have he : labelOfPt y = labelOfPt x :=
      (by simpa [ht'] using l411_labelOfPt_of_slot hy :
        labelOfPt y = svLabel (edgeHead t (classColor b))).trans h
    have hxy : y = x := Fin.succ_inj.mp he
    exact ⟨true, i, hxy ▸ hy⟩

/-! ### Class-local replacements: plumbing -/

/-- A database is determined by its class-local part and the rest. -/
theorem eq_of_sameIn_of_sameOut {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)}
    (hin : SameIn b I J) (hout : SameOut b I J) : I = J := by
  funext j
  cases j with
  | none =>
    apply Database.ext
    ext ⟨x, y⟩
    rw [← Database.lookup_eq_some, ← Database.lookup_eq_some]
    by_cases hx : x ∈ classPts (n := n) b
    · rw [hin.2 x hx]
    · rw [hout.2 x hx]
  | some c =>
    by_cases hc : c = b
    · subst hc
      exact hin.1
    · exact hout.1 c hc

/-- The empty class-local part. -/
abbrev emptyContent (b : EdgeClass ℓ) : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)) :=
  (Database.empty, fun _ => none)

/-- The database with the class-local part removed. -/
def classStrip (b : EdgeClass ℓ) (J : DbReg (regSize n ℓ)) : DbReg (regSize n ℓ) :=
  fun j => match j with
    | none =>
      { edges := (J none).edges.filter fun e => e.1 ∉ classPts (n := n) b
        functional := fun _ _ he hf h =>
          (J none).functional (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h
        injective := fun _ _ he hf h =>
          (J none).injective (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h }
    | some c => if c = b then Database.empty else J (some c)

theorem classStrip_lookup (b : EdgeClass ℓ) (J : DbReg (regSize n ℓ)) (x : Pt n) :
    (classStrip b J none).lookup x =
      if x ∈ classPts (n := n) b then none else (J none).lookup x := by
  split_ifs with hx
  · rw [Database.lookup_eq_none, Database.mem_domain]
    rintro ⟨y, hy⟩
    exact (Finset.mem_filter.mp hy).2 hx
  · rcases h : (J none).lookup x with _ | y
    · rw [Database.lookup_eq_none, Database.mem_domain]
      rintro ⟨y, hy⟩
      rw [Database.lookup_eq_none, Database.mem_domain] at h
      exact h ⟨y, (Finset.mem_filter.mp hy).1⟩
    · rw [Database.lookup_eq_some]
      exact Finset.mem_filter.mpr ⟨(Database.lookup_eq_some _ _ _).mp h, hx⟩

theorem classContent_classStrip (b : EdgeClass ℓ) (J : DbReg (regSize n ℓ)) :
    classContent b (classStrip b J) = emptyContent b := by
  refine Prod.ext ?_ (funext fun x => ?_)
  · change (if b = b then Database.empty else J (some b)) = Database.empty
    rw [ite_eq_left rfl]
  · simp only [classContent, classStrip_lookup]
    split_ifs <;> rfl

theorem sameOut_classStrip (b : EdgeClass ℓ) (J : DbReg (regSize n ℓ)) :
    SameOut b (classStrip b J) J := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · change (if c = b then Database.empty else J (some c)) = J (some c)
    rw [ite_eq_right hc]
  · rw [classStrip_lookup, ite_eq_right hx]

/-- **Replacing after removing**: `R_κ R_∅ = R_κ` (removing the class-local part never creates
colliding labels). -/
theorem classRepl_classRepl_empty (b : EdgeClass ℓ)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)))
    (g : EuclideanSpace ℂ (DbReg (regSize n ℓ))) :
    classRepl b κ (classRepl b (emptyContent b) g) = classRepl b κ g := by
  ext J
  simp only [classRepl_apply]
  split_ifs with hJ
  · rw [Finset.sum_eq_single (classStrip b J)]
    · rw [ite_eq_left (classContent_classStrip b J)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => sameOut_trans h (sameOut_classStrip b J),
        fun h => sameOut_trans h (sameOut_symm (sameOut_classStrip b J))⟩
    · intro I hI hne
      refine ite_eq_right fun hc => ?_
      apply hne
      refine eq_of_sameIn_of_sameOut (b := b) ?_ ?_
      · rw [← classContent_eq_iff, hc, classContent_classStrip]
      · exact sameOut_trans (Finset.mem_filter.mp hI).2 (sameOut_symm (sameOut_classStrip b J))
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact absurd (sameOut_classStrip b J) h
  · rfl

/-- **Transfer along a correspondence of good assignments**: if `Φ` is a bijection from the good
assignments of `D` to those of `D'` (with inverse `Ψ`), multiplies the reference probabilities by a
constant `c > 0`, and sends `I_ϕ` to the database with class-local part `κ` and the rest of `I_ϕ`,
then the class-local replacement of `|g_D⟩` by `κ` is `c^{-1/2} |g_{D'}⟩`. -/
theorem classRepl_goodVec_eq_smul {B : Finset (Pt n)} {b : EdgeClass ℓ}
    {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))} (D D' : Desc n)
    (Φ : (Fin D.m → Pt n) → Fin D'.m → Pt n) (Ψ : (Fin D'.m → Pt n) → Fin D.m → Pt n)
    {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ ϕ, GoodAsg ℓ B D ϕ → GoodAsg ℓ B D' (Φ ϕ) ∧ Ψ (Φ ϕ) = ϕ)
    (hΨ : ∀ ϕ', GoodAsg ℓ B D' ϕ' → GoodAsg ℓ B D (Ψ ϕ') ∧ Φ (Ψ ϕ') = ϕ')
    (hμ : ∀ ϕ, GoodAsg ℓ B D ϕ → refDist ℓ D'.H (Φ ϕ) = c * refDist ℓ D.H ϕ)
    (hdb : ∀ ϕ, GoodAsg ℓ B D ϕ → ∀ I J, IsDbOf D.H ϕ I →
      (IsDbOf D'.H (Φ ϕ) J ↔ classContent b J = κ ∧ SameOut b I J)) :
    classRepl b κ (goodVec ℓ B D) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • goodVec ℓ B D' := by
  ext J
  rw [classRepl_apply, PiLp.smul_apply, goodVec_apply_eq_sum, smul_eq_mul, Finset.mul_sum]
  simp only [goodVec_apply_eq_sum]
  -- both sides as sums over the good assignments of `D`
  have hL : (if classContent b J = κ then ∑ I ∈ Finset.univ.filter (fun I => SameOut b I J),
      ∑ ϕ, (if GoodAsg ℓ B D ϕ ∧ IsDbOf D.H ϕ I then
        ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0) else 0) =
      ∑ ϕ ∈ Finset.univ.filter (GoodAsg ℓ B D), (if classContent b J = κ then
        ∑ I ∈ Finset.univ.filter (fun I => SameOut b I J),
          (if IsDbOf D.H ϕ I then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0) else 0) := by
    split_ifs with hJ
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      split_ifs with hg
      · simp only [hg, true_and]
      · simp only [hg, false_and, ↓reduceIte, Finset.sum_const_zero]
    · simp
  have hR : (∑ ϕ', (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (if GoodAsg ℓ B D' ϕ' ∧ IsDbOf D'.H ϕ' J then
      ((Real.sqrt (refDist ℓ D'.H ϕ') : ℝ) : ℂ) else 0)) =
      ∑ ϕ' ∈ Finset.univ.filter (GoodAsg ℓ B D'), (((Real.sqrt c)⁻¹ : ℝ) : ℂ) *
        (if IsDbOf D'.H ϕ' J then ((Real.sqrt (refDist ℓ D'.H ϕ') : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ϕ' _ => ?_
    by_cases hg : GoodAsg ℓ B D' ϕ' <;> by_cases hd : IsDbOf D'.H ϕ' J <;> simp [hg, hd]
  rw [hL, hR]
  refine Finset.sum_nbij' Φ Ψ (fun ϕ hϕ => ?_) (fun ϕ' hϕ' => ?_) (fun ϕ hϕ => ?_)
    (fun ϕ' hϕ' => ?_) (fun ϕ hϕ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ ⊢
    exact (hΦ ϕ hϕ).1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ' ⊢
    exact (hΨ ϕ' hϕ').1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
    exact (hΦ ϕ hϕ).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ'
    exact (hΨ ϕ' hϕ').2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
    obtain ⟨I, hI⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := D.H) hϕ.2.2.2
    have hsum : ∑ I' ∈ Finset.univ.filter (fun I' => SameOut b I' J),
        (if IsDbOf D.H ϕ I' then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0) =
        if SameOut b I J then ((Real.sqrt (refDist ℓ D.H ϕ) : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_filter, Finset.sum_eq_single I]
      · simp only [hI, ↓reduceIte]
      · intro I' _ hne
        have : ¬ IsDbOf D.H ϕ I' := fun h => hne (isDbOf_unique h hI)
        simp [this]
      · simp
    rw [hsum, hμ ϕ hϕ, Real.sqrt_mul hc.le]
    by_cases hdbJ : IsDbOf D'.H (Φ ϕ) J
    · obtain ⟨h1, h2⟩ := (hdb ϕ hϕ I J hI).mp hdbJ
      have hs : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
      simp only [h1, h2, hdbJ, ↓reduceIte]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · have : ¬ (classContent b J = κ ∧ SameOut b I J) := fun h => hdbJ ((hdb ϕ hϕ I J hI).mpr h)
      by_cases h1 : classContent b J = κ
      · have h2 : ¬ SameOut b I J := fun h2 => this ⟨h1, h2⟩
        simp [h1, h2, hdbJ]
      · simp [h1, hdbJ]

/-! ### Good assignments described by agreement on the fixed sets -/

/-- The union `⋃_i C^tree_{u_i}(ϕ₀)` of the chosen tree components of a description (of its
reference assignment). -/
def descTreeAll (D : Desc n) : Finset (Fin D.m) := D.reps.biUnion (treeComp D.H D.ϕ₀)

/-- The union `⋃_i S^fix_{u_i}(ϕ₀)` of the fixed sets of a description. -/
def descFixAll (D : Desc n) : Finset (Fin D.m) := D.reps.biUnion (fixSet D.H D.ϕ₀)

/-- **Good assignments without fixed data**: `ϕ` is good for `D` exactly when it is valid, agrees
with the reference assignment on the fixed sets, and places the vertices outside the chosen tree
components outside `B`. -/
theorem goodAsg_iff_eqOn {B : Finset (Pt n)} {D : Desc n} {ϕ : Fin D.m → Pt n} :
    GoodAsg ℓ B D ϕ ↔ 0 < refWeight ℓ D.H ϕ ∧ Function.Injective ϕ ∧
      (∀ v ∈ descFixAll D, ϕ v = D.ϕ₀ v) ∧ ∀ v, v ∉ descTreeAll D → ϕ v ∉ B := by
  constructor
  · rintro ⟨hw, hfix, hbd, hinj⟩
    have hT : ∀ r ∈ D.reps, treeComp D.H ϕ r = treeComp D.H D.ϕ₀ r :=
      fun r hr => congrArg Prod.fst (hfix r hr)
    refine ⟨hw, hinj, fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hv
      have hS : fixSet D.H ϕ r = fixSet D.H D.ϕ₀ r := by simp only [fixSet, hT r hr]
      have h := congrFun (congrArg Prod.snd (hfix r hr)) v
      simp only [fixedData, hS, hvr, ↓reduceIte, Option.some.injEq] at h
      exact h
    · obtain ⟨r, ⟨hr, hvr⟩, -⟩ := D.reps_spec v
      refine hbd r hr v hvr.symm fun hv' => hv (Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩)
      rwa [← hT r hr]
  · rintro ⟨hw, hinj, heq, havoid⟩
    have hfix : ∀ r ∈ D.reps, ∀ v ∈ fixSet D.H D.ϕ₀ r, ϕ v = D.ϕ₀ v :=
      fun r hr v hv => heq v (Finset.mem_biUnion.mpr ⟨r, hr, hv⟩)
    refine ⟨hw, fun r hr => fixedData_eq_of_eqOn_fixSet (hfix r hr), fun r hr v hrv hv => ?_,
      hinj⟩
    rw [treeComp_eq_of_eqOn_fixSet (hfix r hr)] at hv
    refine havoid v fun hv' => ?_
    obtain ⟨r', hr', hvr'⟩ := Finset.mem_biUnion.mp hv'
    have hc : v ∈ D.H.comp r' :=
      fixSet_subset_comp D.H D.ϕ₀ r' (treeComp_subset_fixSet D.H D.ϕ₀ r' hvr')
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨r₀, -, huniq⟩ := D.reps_spec v
    have e1 := huniq r ⟨hr, hrv.symm⟩
    have e2 := huniq r' ⟨hr', hc.symm⟩
    exact hv (e1.trans e2.symm ▸ hvr')

/-- The description with the reference assignment replaced by `ϕ`. -/
def descWithRef (D : Desc n) (ϕ : Fin D.m → Pt n) : Desc n where
  m := D.m
  H := D.H
  reps := D.reps
  reps_spec := D.reps_spec
  ϕ₀ := ϕ

/-- **The reference assignment may be taken good**: replacing it by a good assignment does not
change the good assignments. -/
theorem goodAsg_withRef_iff {B : Finset (Pt n)} {D : Desc n} {ϕ₁ : Fin D.m → Pt n}
    (h₁ : GoodAsg ℓ B D ϕ₁) (ϕ : Fin D.m → Pt n) :
    GoodAsg ℓ B (descWithRef D ϕ₁) ϕ ↔ GoodAsg ℓ B D ϕ := by
  have hfix : ∀ r ∈ D.reps, fixedData D.H ϕ₁ r = fixedData D.H D.ϕ₀ r := h₁.2.1
  constructor
  · rintro ⟨hw, hf, hbd, hinj⟩
    exact ⟨hw, fun r hr => (hf r hr).trans (hfix r hr), hbd, hinj⟩
  · rintro ⟨hw, hf, hbd, hinj⟩
    exact ⟨hw, fun r hr => (hf r hr).trans (hfix r hr).symm, hbd, hinj⟩

theorem goodVec_withRef {B : Finset (Pt n)} {D : Desc n} {ϕ₁ : Fin D.m → Pt n}
    (h₁ : GoodAsg ℓ B D ϕ₁) : goodVec ℓ B (descWithRef D ϕ₁) = goodVec ℓ B D := by
  unfold goodVec
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases hg : GoodAsg ℓ B D ϕ
  · simp only [hg, (goodAsg_withRef_iff h₁ ϕ).mpr hg, ↓reduceIte]
    rfl
  · simp only [hg, mt (goodAsg_withRef_iff h₁ ϕ).mp hg, ↓reduceIte]

end

/-! From worker L411. -/

section
variable {n m : ℕ}

/-! ### Restricting a forest to some of its edges and labels -/

/-- The neighbours kept by a restriction: the edge at `(u, α)` is kept when `keepE u α`. -/
def keptNb (H : AbsForest n m) (keepE : Fin m → Color → Prop) (u : Fin m) (α : Color) :
    Option (Fin m) :=
  if keepE u α then H.nb u α else none

/-- The labels kept by a restriction: the label of `u` is kept when `keepL u`. -/
def keptLab (H : AbsForest n m) (keepL : Fin m → Prop) (u : Fin m) : Option (Pt n) :=
  if keepL u then H.lab u else none

/-- The vertices that keep a label or an edge. -/
def keptSet (H : AbsForest n m) (keepE : Fin m → Color → Prop) (keepL : Fin m → Prop) :
    Finset (Fin m) :=
  Finset.univ.filter fun u => keptLab H keepL u ≠ none ∨ ∃ α, keptNb H keepE u α ≠ none

/-- The increasing enumeration of the vertices that keep a label or an edge. -/
def keptEmb (H : AbsForest n m) (keepE : Fin m → Color → Prop) (keepL : Fin m → Prop) :
    Fin (keptSet H keepE keepL).card → Fin m :=
  (keptSet H keepE keepL).orderEmbOfFin rfl

section Kept

variable {H : AbsForest n m} {keepE : Fin m → Color → Prop} {keepL : Fin m → Prop}

theorem keptEmb_strictMono : StrictMono (keptEmb H keepE keepL) :=
  ((keptSet H keepE keepL).orderEmbOfFin rfl).strictMono

theorem keptEmb_injective : Function.Injective (keptEmb H keepE keepL) :=
  keptEmb_strictMono.injective

theorem keptEmb_mem (i : Fin (keptSet H keepE keepL).card) :
    keptEmb H keepE keepL i ∈ keptSet H keepE keepL :=
  Finset.orderEmbOfFin_mem _ rfl i

theorem exists_keptEmb_eq {u : Fin m} (hu : u ∈ keptSet H keepE keepL) :
    ∃ i, keptEmb H keepE keepL i = u := by
  have h : u ∈ Set.range ((keptSet H keepE keepL).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  exact h

theorem keptNb_eq_some {u v : Fin m} {α : Color} :
    keptNb H keepE u α = some v ↔ keepE u α ∧ H.nb u α = some v := by
  unfold keptNb
  split_ifs with h <;> simp [h]

theorem keptNb_symm (hE : ∀ u v α, H.nb u α = some v → keepE u α → keepE v α) {u v : Fin m}
    {α : Color} (h : keptNb H keepE u α = some v) : keptNb H keepE v α = some u := by
  rw [keptNb_eq_some] at h ⊢
  exact ⟨hE u v α h.2 h.1, H.nb_symm _ _ _ h.2⟩

theorem mem_keptSet_of_keptNb (hE : ∀ u v α, H.nb u α = some v → keepE u α → keepE v α)
    {u v : Fin m} {α : Color} (h : keptNb H keepE u α = some v) : v ∈ keptSet H keepE keepL := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨α, ?_⟩⟩
  rw [keptNb_symm hE h]
  exact Option.some_ne_none _

end Kept

/-- **The restricted forest**: the kept edges and labels, on the vertices that keep one of them,
renumbered increasingly. -/
def restrictForest (H : AbsForest n m) (keepE : Fin m → Color → Prop)
    (hE : ∀ u v α, H.nb u α = some v → keepE u α → keepE v α) (keepL : Fin m → Prop) :
    AbsForest n (keptSet H keepE keepL).card where
  nb u α := (keptNb H keepE (keptEmb H keepE keepL u) α).bind
    (Function.partialInv (keptEmb H keepE keepL))
  nb_symm u v α huv := by
    obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.mp huv
    have hwv' := (keptEmb_injective.isPartialInv _ _).mp hwv
    subst hwv'
    have h := keptNb_symm hE hw
    rw [h, Option.bind_some, Function.partialInv_left keptEmb_injective]
  nb_irrefl u α huu := by
    obtain ⟨w, hw, hwu⟩ := Option.bind_eq_some_iff.mp huu
    have hwu' := (keptEmb_injective.isPartialInv _ _).mp hwu
    subst hwu'
    exact H.nb_irrefl _ α (keptNb_eq_some.mp hw).2
  nb_simple u v α β h1 h2 := by
    obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨w', hw', hwv'⟩ := Option.bind_eq_some_iff.mp h2
    have e1 := (keptEmb_injective.isPartialInv _ _).mp hwv
    have e2 := (keptEmb_injective.isPartialInv _ _).mp hwv'
    subst e1
    rw [← e2] at hw'
    exact H.nb_simple _ _ α β (keptNb_eq_some.mp hw).2 (keptNb_eq_some.mp hw').2
  acyclic := by
    have hf : ∀ u v, (SimpleGraph.fromRel fun u v => ∃ α, ((keptNb H keepE
        (keptEmb H keepE keepL u) α).bind (Function.partialInv (keptEmb H keepE keepL))) =
          some v).Adj u v →
        (SimpleGraph.fromRel fun u v => ∃ α, H.nb u α = some v).Adj (keptEmb H keepE keepL u)
          (keptEmb H keepE keepL v) := by
      intro u v huv
      obtain ⟨hne, h⟩ := huv
      refine ⟨fun he => hne (keptEmb_injective he), ?_⟩
      rcases h with ⟨α, h⟩ | ⟨α, h⟩
      · obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.mp h
        have e := (keptEmb_injective.isPartialInv _ _).mp hwv
        subst e
        exact Or.inl ⟨α, (keptNb_eq_some.mp hw).2⟩
      · obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.mp h
        have e := (keptEmb_injective.isPartialInv _ _).mp hwv
        subst e
        exact Or.inr ⟨α, (keptNb_eq_some.mp hw).2⟩
    exact H.acyclic.comap ⟨keptEmb H keepE keepL, hf _ _⟩ keptEmb_injective
  lab u := keptLab H keepL (keptEmb H keepE keepL u)
  lab_inj u v y hu hv := by
    unfold keptLab at hu hv
    split_ifs at hu hv
    exact keptEmb_injective (H.lab_inj _ _ y hu hv)
  recorded u := by
    rcases (Finset.mem_filter.mp (keptEmb_mem u)).2 with h | ⟨α, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨α, ?_⟩
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨v, rfl⟩ := exists_keptEmb_eq (keepL := keepL) (mem_keptSet_of_keptNb hE hw)
      rw [hw, Option.bind_some, Function.partialInv_left keptEmb_injective]
      exact Option.some_ne_none _

section Restrict

variable {H : AbsForest n m} {keepE : Fin m → Color → Prop}
  {hE : ∀ u v α, H.nb u α = some v → keepE u α → keepE v α} {keepL : Fin m → Prop}

theorem restrict_nb_eq_some {u v : Fin (keptSet H keepE keepL).card} {α : Color} :
    (restrictForest H keepE hE keepL).nb u α = some v ↔
      keptNb H keepE (keptEmb H keepE keepL u) α = some (keptEmb H keepE keepL v) := by
  change (keptNb H keepE (keptEmb H keepE keepL u) α).bind _ = some v ↔ _
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.mp h
    rwa [(keptEmb_injective.isPartialInv _ _).mp hwv]
  · intro h
    rw [h, Option.bind_some, Function.partialInv_left keptEmb_injective]

theorem restrict_lab (u : Fin (keptSet H keepE keepL).card) :
    (restrictForest H keepE hE keepL).lab u = keptLab H keepL (keptEmb H keepE keepL u) := rfl

theorem restrict_graph_adj {u v : Fin (keptSet H keepE keepL).card} :
    (restrictForest H keepE hE keepL).graph.Adj u v ↔
      ∃ α, keptNb H keepE (keptEmb H keepE keepL u) α = some (keptEmb H keepE keepL v) := by
  constructor
  · rintro ⟨-, ⟨α, h⟩ | ⟨α, h⟩⟩
    · exact ⟨α, restrict_nb_eq_some.mp h⟩
    · exact ⟨α, keptNb_symm hE (restrict_nb_eq_some.mp h)⟩
  · rintro ⟨α, h⟩
    refine ⟨fun huv => ?_, Or.inl ⟨α, restrict_nb_eq_some.mpr h⟩⟩
    subst huv
    exact H.nb_irrefl _ α (keptNb_eq_some.mp h).2

theorem graph_adj_of_restrict {u v : Fin (keptSet H keepE keepL).card}
    (h : (restrictForest H keepE hE keepL).graph.Adj u v) :
    H.graph.Adj (keptEmb H keepE keepL u) (keptEmb H keepE keepL v) := by
  obtain ⟨α, h⟩ := restrict_graph_adj.mp h
  have h' := (keptNb_eq_some.mp h).2
  exact ⟨fun he => H.nb_irrefl _ α (he ▸ h'), Or.inl ⟨α, h'⟩⟩

end Restrict

end

/-! From worker L411. -/

section
variable {n ℓ m : ℕ}

/-- The least `P`-vertex of each connected component of `G`. -/
def minReps {k : ℕ} (G : SimpleGraph (Fin k)) (P : Fin k → Prop) : Finset (Fin k) :=
  Finset.univ.filter fun i => P i ∧ ∀ j, G.Reachable i j → P j → i ≤ j

/-- **Representatives by minimality**: if every vertex reaches a vertex with `P`, the least
`P`-vertex of each connected component gives exactly one representative per component. -/
theorem mem_minReps_iff {k : ℕ} {G : SimpleGraph (Fin k)} {P : Fin k → Prop} {i : Fin k} :
    i ∈ minReps G P ↔ P i ∧ ∀ j, G.Reachable i j → P j → i ≤ j := by
  simp only [minReps, Finset.mem_filter, Finset.mem_univ, true_and]

theorem reps_spec_of_min {k : ℕ} (G : SimpleGraph (Fin k)) (P : Fin k → Prop)
    (h : ∀ i, ∃ j, G.Reachable i j ∧ P j) (u : Fin k) :
    ∃! r, r ∈ minReps G P ∧ G.Reachable u r := by
  set S := Finset.univ.filter fun j => G.Reachable u j ∧ P j with hS
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := h u
    exact ⟨j, by simp [hS, hj]⟩
  have hmin := S.min'_mem hne
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmin
  refine ⟨S.min' hne, ⟨?_, hmin.1⟩, ?_⟩
  · simp only [minReps, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hmin.2, fun j hj hPj => S.min'_le _ ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmin.1.trans hj, hPj⟩
  · rintro r ⟨hr, hur⟩
    simp only [minReps, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine le_antisymm ?_ (S.min'_le _ ?_)
    · exact hr.2 _ (hur.symm.trans hmin.1) hmin.2
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hur, hr.1⟩

/-- **An edge of the class color at a point of `V_class(b)` is an edge of class `b`**: its other
endpoint lies in `V_class(b)` too (`ℓ + 2 ≤ n`, valid assignment). -/
theorem mem_classPts_of_nb (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ} {H : AbsForest n m}
    {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) {u v : Fin m} {α : Color} (huv : H.nb u α = some v)
    (hα : α = classColor b) (hu : ϕ u ∈ classPts (n := n) b) : ϕ v ∈ classPts (n := n) b := by
  obtain ⟨d, i, hs⟩ := exists_slot_of_mem_classPts hℓ hu
  obtain ⟨b', s, e, e', h1, h2⟩ := exists_slot_of_valid hϕ huv
  subst hα
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (hs.symm.trans h1))
  exact mem_classPts_of_slot h2

/-- **The reference weight of a restricted forest**: the weight of `H` is that of the restricted
forest times the kernel factors of the removed edges. -/
theorem refWeight_restrictForest (H : AbsForest n m) (keepE : Fin m → Color → Prop)
    (hE : ∀ u v α, H.nb u α = some v → keepE u α → keepE v α) (keepL : Fin m → Prop)
    (ϕ : Fin m → Pt n) :
    refWeight ℓ H ϕ = refWeight ℓ (restrictForest H keepE hE keepL) (ϕ ∘ keptEmb H keepE keepL) *
      ∏ p ∈ H.edges.filter (fun p => ¬ keepE p.1 p.2.1), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2) := by
  unfold refWeight
  rw [← Finset.prod_filter_mul_prod_filter_not H.edges (fun p => keepE p.1 p.2.1)]
  congr 1
  refine (Finset.prod_bij
    (fun q _ => (keptEmb H keepE keepL q.1, q.2.1, keptEmb H keepE keepL q.2.2))
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨u, α, v⟩ hq
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have h := keptNb_eq_some.mp (restrict_nb_eq_some.mp hq.1)
    exact ⟨⟨h.2, keptEmb_strictMono hq.2⟩, h.1⟩
  · rintro ⟨u, α, v⟩ - ⟨u', α', v'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, h3⟩ := h
    rw [keptEmb_injective h1, keptEmb_injective h3]
  · rintro ⟨u, α, v⟩ hp
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hk : keptNb H keepE u α = some v := keptNb_eq_some.mpr ⟨hp.2, hp.1.1⟩
    obtain ⟨i, rfl⟩ := exists_keptEmb_eq (keepL := keepL) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr ⟨α, by rw [hk]; exact Option.some_ne_none _⟩⟩)
    obtain ⟨j, rfl⟩ := exists_keptEmb_eq (keepL := keepL) (mem_keptSet_of_keptNb hE hk)
    refine ⟨(i, α, j), ?_, rfl⟩
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨restrict_nb_eq_some.mpr hk, keptEmb_strictMono.lt_iff_lt.mp hp.1.2⟩
  · intro q _
    rfl

/-- Membership in a tree component. -/
theorem mem_treeComp_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m} :
    v ∈ treeComp H ϕ u ↔ (treeGraph H ϕ).Reachable u v := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in a fixed set. -/
theorem mem_fixSet_iff {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m} :
    v ∈ fixSet H ϕ u ↔ v ∈ treeComp H ϕ u ∨ ∃ w ∈ treeComp H ϕ u, H.graph.Adj w v := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### Removing the class-local part: the stripped description -/

/-- The edges kept when the class-local part is removed: all edges except the edges of class `b`,
which are the edges of the class color at the points of `V_class(b)` (under `ϕ₀`). -/
def stripKeepE (b : EdgeClass ℓ) (D : Desc n) (u : Fin D.m) (α : Color) : Prop :=
  ¬ (α = classColor b ∧ D.ϕ₀ u ∈ classPts (n := n) b)

/-- The labels kept when the class-local part is removed: those outside `V_class(b)`. -/
def stripKeepL (b : EdgeClass ℓ) (D : Desc n) (u : Fin D.m) : Prop :=
  D.ϕ₀ u ∉ classPts (n := n) b

theorem stripKeepE_symm (hℓ : ℓ + 2 ≤ n) (b : EdgeClass ℓ) (D : Desc n)
    (hv : Valid ℓ D.H D.ϕ₀) :
    ∀ u v α, D.H.nb u α = some v → stripKeepE b D u α → stripKeepE b D v α := by
  intro u v α huv hu ⟨hα, hv'⟩
  exact hu ⟨hα, mem_classPts_of_nb hℓ hv (D.H.nb_symm _ _ _ huv) hα hv'⟩

/-- The vertices that survive the removal of the class-local part. -/
abbrev stripSet (b : EdgeClass ℓ) (D : Desc n) : Finset (Fin D.m) :=
  keptSet D.H (stripKeepE b D) (stripKeepL b D)

/-- The enumeration of the surviving vertices. -/
abbrev stripEmb (b : EdgeClass ℓ) (D : Desc n) : Fin (stripSet b D).card → Fin D.m :=
  keptEmb D.H (stripKeepE b D) (stripKeepL b D)

/-- **The stripped forest** `H⁻`: `H` without the edges of class `b` and the labels at
`V_class(b)`, and without the vertices left with neither. -/
def stripForest (hℓ : ℓ + 2 ≤ n) (b : EdgeClass ℓ) (D : Desc n) (hv : Valid ℓ D.H D.ϕ₀) :
    AbsForest n (stripSet b D).card :=
  restrictForest D.H (stripKeepE b D) (stripKeepE_symm hℓ b D hv) (stripKeepL b D)

/-- **Every vertex of the stripped forest is joined to a chosen tree component** (for a good
reference assignment, `V_class(b) ⊆ B` and `V_class(b) ∩ V_weld = ∅`).

*Route.* Let `u = e i` (`e = stripEmb b D`) and `T = descTreeAll D`. If `u ∈ T` take `j = i`.
Otherwise take an `H`-walk from `u` to its representative `r ∈ T` and its first vertex `x` in `T`.
The vertices before `x` lie outside `T`, hence outside `V_class(b)` (a vertex placed in
`V_class(b) ⊆ B` lies in `T`, `goodAsg_iff_eqOn`), so every edge of the walk up to `x` is kept
(`stripKeepE` only removes edges at points of `V_class(b)`, and it is symmetric along edges:
`stripKeepE_symm`), all these vertices survive, and the walk is a walk of the stripped forest
(`restrict_graph_adj`, `exists_keptEmb_eq`). Induct on the walk. -/
theorem exists_reachable_strip (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ}
    (_hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n) (hg : GoodAsg ℓ B D D.ϕ₀)
    (i : Fin (stripSet b D).card) :
    ∃ j, (stripForest hℓ b D (valid_of_goodAsg hg)).graph.Reachable i j ∧
      stripEmb b D j ∈ descTreeAll D := by
  have hE := stripKeepE_symm hℓ b D (valid_of_goodAsg hg)
  have hcls : ∀ x, x ∉ descTreeAll D → D.ϕ₀ x ∉ classPts (n := n) b := fun x hx hc =>
    hx (by by_contra h; exact (goodAsg_iff_eqOn.mp hg).2.2.2 x h (hbB hc))
  have key : ∀ (x y : Fin D.m) (p : D.H.graph.Walk x y), y ∈ descTreeAll D →
      ∀ i, stripEmb b D i = x → ∃ j,
        (stripForest hℓ b D (valid_of_goodAsg hg)).graph.Reachable i j ∧
          stripEmb b D j ∈ descTreeAll D := by
    intro x y p
    induction p with
    | nil => exact fun hy i hi => ⟨i, .refl _, hi ▸ hy⟩
    | @cons x x' y h q ih =>
      intro hy i hi
      by_cases hxT : x ∈ descTreeAll D
      · exact ⟨i, .refl _, hi ▸ hxT⟩
      · obtain ⟨-, hadj⟩ := h
        have hα : ∃ α, D.H.nb x α = some x' := by
          rcases hadj with ⟨α, h⟩ | ⟨α, h⟩
          · exact ⟨α, h⟩
          · exact ⟨α, D.H.nb_symm _ _ _ h⟩
        obtain ⟨α, hα⟩ := hα
        have hkn : keptNb D.H (stripKeepE b D) x α = some x' :=
          keptNb_eq_some.mpr ⟨fun h => hcls x hxT h.2, hα⟩
        obtain ⟨i', rfl⟩ := exists_keptEmb_eq (keepL := stripKeepL b D)
          (mem_keptSet_of_keptNb hE hkn)
        obtain ⟨j, hj, hjT⟩ := ih hy i' rfl
        refine ⟨j, SimpleGraph.Adj.reachable ?_ |>.trans hj, hjT⟩
        exact (restrict_graph_adj (hE := hE)).mpr
          ⟨α, (congrArg (fun z => keptNb D.H (stripKeepE b D) z α) hi).trans hkn⟩
  obtain ⟨r, ⟨hr, hxr⟩, -⟩ := D.reps_spec (stripEmb b D i)
  obtain ⟨p⟩ := hxr
  exact key _ _ p (Finset.mem_biUnion.mpr ⟨r, hr, mem_treeComp_self _ _ _⟩) i rfl

/-- **The stripped description** `D⁻`: the stripped forest, the least vertex of a chosen tree
component of `D` in each connected component as representatives, and the restricted reference
assignment. -/
def stripDesc (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ}
    (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n) (hg : GoodAsg ℓ B D D.ϕ₀) : Desc n where
  m := (stripSet b D).card
  H := stripForest hℓ b D (valid_of_goodAsg hg)
  reps := minReps (stripForest hℓ b D (valid_of_goodAsg hg)).graph
    fun i => stripEmb b D i ∈ descTreeAll D
  reps_spec := reps_spec_of_min _ _ (exists_reachable_strip hℓ hb hbB D hg)
  ϕ₀ := D.ϕ₀ ∘ stripEmb b D

/-- **The chosen tree components of the stripped description** are the surviving vertices of the
chosen tree components of `D`.

*Route.* (`⊆`) a tree-graph walk of `H⁻` from a representative `r` (with `e r ∈ T`) maps under
`e` to a tree-graph walk of `H` (same non-weld condition, `graph_adj_of_restrict`), so it stays in
the tree component of `e r`, which is part of `T` (`treeComp_eq_of_mem`). (`⊇`) for `e j ∈ T`, let
`r` be the representative of `j` (`D⁻.reps_spec`). Then `e r, e j ∈ T` are `H`-connected, so they
lie in the same chosen tree component of `D` (one per component, `D.reps_spec`), which is
connected in `treeGraph D.H D.ϕ₀`. The `H⁻`-path from `r` to `j` maps to an `H`-path; by
uniqueness of paths in the forest `H` (`SimpleGraph.IsAcyclic.path_unique`) it is the tree-graph
path, so all its edges are non-weld, and the `H⁻`-path is a tree-graph path
(`SimpleGraph.Walk.transfer`): `j ∈ treeComp D⁻.H D⁻.ϕ₀ r`. -/
theorem mem_descTreeAll_stripDesc (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ}
    (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n) (hg : GoodAsg ℓ B D D.ϕ₀)
    (j : Fin (stripSet b D).card) :
    j ∈ descTreeAll (stripDesc hℓ hb hbB D hg) ↔ stripEmb b D j ∈ descTreeAll D := by
  have hE := stripKeepE_symm hℓ b D (valid_of_goodAsg hg)
  let f : (stripDesc hℓ hb hbB D hg).H.graph →g D.H.graph :=
    ⟨stripEmb b D, fun h => graph_adj_of_restrict (hE := hE) h⟩
  -- non-weld edges of the stripped forest are non-weld edges of `H`
  have htree : ∀ i i', (treeGraph (stripDesc hℓ hb hbB D hg).H
      (stripDesc hℓ hb hbB D hg).ϕ₀).Adj i i' → (treeGraph D.H D.ϕ₀).Adj (stripEmb b D i)
        (stripEmb b D i') := by
    rintro i i' ⟨hne, h | h⟩
    · obtain ⟨α, hα, hw⟩ := h
      exact ⟨fun he => hne (keptEmb_injective he),
        Or.inl ⟨α, (keptNb_eq_some.mp ((restrict_nb_eq_some (hE := hE)).mp hα)).2, hw⟩⟩
    · obtain ⟨α, hα, hw⟩ := h
      exact ⟨fun he => hne (keptEmb_injective he),
        Or.inr ⟨α, (keptNb_eq_some.mp ((restrict_nb_eq_some (hE := hE)).mp hα)).2, hw⟩⟩
  let ft : (treeGraph (stripDesc hℓ hb hbB D hg).H (stripDesc hℓ hb hbB D hg).ϕ₀) →g
      treeGraph D.H D.ϕ₀ := ⟨stripEmb b D, fun h => htree _ _ h⟩
  have hle : treeGraph D.H D.ϕ₀ ≤ D.H.graph := by
    rintro u v ⟨hne, h | h⟩
    · obtain ⟨α, hα, -⟩ := h
      exact ⟨hne, Or.inl ⟨α, hα⟩⟩
    · obtain ⟨α, hα, -⟩ := h
      exact ⟨hne, Or.inr ⟨α, hα⟩⟩
  have hrepT : ∀ r, r ∈ (stripDesc hℓ hb hbB D hg).reps → stripEmb b D r ∈ descTreeAll D :=
    fun r hr => (mem_minReps_iff.mp hr).1
  constructor
  · intro hj
    obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨r₀, hr₀, hr0⟩ := Finset.mem_biUnion.mp (hrepT r hr)
    exact Finset.mem_biUnion.mpr ⟨r₀, hr₀, mem_treeComp_iff.mpr
      ((mem_treeComp_iff.mp hr0).trans ((mem_treeComp_iff.mp hjr).map ft))⟩
  · intro hj
    obtain ⟨r, ⟨hr, hjr⟩, -⟩ := (stripDesc hℓ hb hbB D hg).reps_spec j
    obtain ⟨r₁, hr₁, hr1⟩ := Finset.mem_biUnion.mp (hrepT r hr)
    obtain ⟨r₂, hr₂, hj2⟩ := Finset.mem_biUnion.mp hj
    rw [mem_treeComp_iff] at hr1 hj2
    have hreach : D.H.graph.Reachable (stripEmb b D j) (stripEmb b D r) := hjr.map f
    obtain ⟨r₀, -, huniq⟩ := D.reps_spec (stripEmb b D j)
    have e12 : r₁ = r₂ := (huniq r₁ ⟨hr₁, hreach.trans (hr1.mono hle).symm⟩).trans
      (huniq r₂ ⟨hr₂, (hj2.mono hle).symm⟩).symm
    subst e12
    -- the tree path and the stripped path between `e r` and `e j` coincide
    obtain ⟨Q⟩ := hr1.symm.trans hj2
    obtain ⟨P⟩ := hjr.symm
    have hP := P.toPath.2
    have hpath : (P.toPath.1.map f).IsPath := hP.map keptEmb_injective
    have hQpath : (Q.toPath.1.mapLe hle).IsPath := Q.toPath.2.mapLe hle
    have huq := @Subsingleton.elim _ (D.H.acyclic.subsingleton_path _ _) ⟨_, hpath⟩ ⟨_, hQpath⟩
    have hedges : (P.toPath.1.map f).edges = (Q.toPath.1.mapLe hle).edges :=
      congrArg (fun p : D.H.graph.Path _ _ => p.1.edges) huq
    have hall : ∀ ε ∈ P.toPath.1.edges, ε ∈ (treeGraph (stripDesc hℓ hb hbB D hg).H
        (stripDesc hℓ hb hbB D hg).ϕ₀).edgeSet := by
      intro ε hε
      induction ε using Sym2.ind with
      | h i i' =>
        have hadj := P.toPath.1.adj_of_mem_edges hε
        have hmem : s(stripEmb b D i, stripEmb b D i') ∈ (Q.toPath.1.mapLe hle).edges := by
          rw [← hedges]
          erw [SimpleGraph.Walk.edges_map]
          exact List.mem_map_of_mem hε
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
        have htadj := Q.toPath.1.adj_of_mem_edges hmem
        have hnw : ¬ (D.ϕ₀ (stripEmb b D i) ∈ weldPts n ∧ D.ϕ₀ (stripEmb b D i') ∈ weldPts n) := by
          obtain ⟨-, ⟨α, -, hw⟩ | ⟨α, -, hw⟩⟩ := htadj
          · exact hw
          · exact fun h => hw ⟨h.2, h.1⟩
        obtain ⟨hne, ⟨α, hα⟩ | ⟨α, hα⟩⟩ := hadj
        · exact ⟨hne, Or.inl ⟨α, hα, hnw⟩⟩
        · exact ⟨hne, Or.inr ⟨α, hα, fun h => hnw ⟨h.2, h.1⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, mem_treeComp_iff.mpr ⟨P.toPath.1.transfer _ hall⟩⟩

/-- **The fixed sets of the stripped description** are the surviving vertices of the fixed sets
of `D`.

*Route.* By `mem_descTreeAll_stripDesc`, the tree parts agree. A vertex of a fixed set of `D`
outside `T` is joined to a vertex `w ∈ T` by an `H`-edge that is not a tree edge, i.e. a weld;
its endpoints lie in `V_weld`, which misses `V_class(b)` (`hb`), so the edge is kept and `w`
survives; hence the vertex lies in the fixed set of `D⁻`. Conversely an `H⁻`-edge from the tree
part is an `H`-edge (`graph_adj_of_restrict`). -/
theorem mem_descFixAll_stripDesc (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ}
    (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n) (hg : GoodAsg ℓ B D D.ϕ₀)
    (j : Fin (stripSet b D).card) :
    j ∈ descFixAll (stripDesc hℓ hb hbB D hg) ↔ stripEmb b D j ∈ descFixAll D := by
  have hE := stripKeepE_symm hℓ b D (valid_of_goodAsg hg)
  have hT := mem_descTreeAll_stripDesc hℓ hb hbB D hg
  have hTF : descTreeAll D ⊆ descFixAll D := by
    intro u hu
    obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨r, hr, treeComp_subset_fixSet _ _ _ hu⟩
  have hTF' : descTreeAll (stripDesc hℓ hb hbB D hg) ⊆ descFixAll (stripDesc hℓ hb hbB D hg) := by
    intro u hu
    obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨r, hr, treeComp_subset_fixSet _ _ _ hu⟩
  constructor
  · intro hj
    obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hj
    obtain hjt | ⟨w, hw, hwj⟩ := mem_fixSet_iff.mp hjr
    · exact hTF ((hT j).mp (Finset.mem_biUnion.mpr ⟨r, hr, hjt⟩))
    · have hew : stripEmb b D w ∈ descTreeAll D := (hT w).mp (Finset.mem_biUnion.mpr ⟨r, hr, hw⟩)
      obtain ⟨r₀, hr₀, hw₀⟩ := Finset.mem_biUnion.mp hew
      exact Finset.mem_biUnion.mpr ⟨r₀, hr₀, mem_fixSet_iff.mpr
        (Or.inr ⟨_, hw₀, graph_adj_of_restrict (hE := hE) hwj⟩)⟩
  · intro hj
    by_cases hjT : stripEmb b D j ∈ descTreeAll D
    · exact hTF' ((hT j).mpr hjT)
    obtain ⟨r₀, hr₀, hj₀⟩ := Finset.mem_biUnion.mp hj
    obtain hjt | ⟨w, hw, hne, hadj⟩ := mem_fixSet_iff.mp hj₀
    · exact absurd (Finset.mem_biUnion.mpr ⟨r₀, hr₀, hjt⟩) hjT
    · have hα : ∃ α, D.H.nb w α = some (stripEmb b D j) := by
        rcases hadj with ⟨α, h⟩ | ⟨α, h⟩
        · exact ⟨α, h⟩
        · exact ⟨α, D.H.nb_symm _ _ _ h⟩
      obtain ⟨α, hα⟩ := hα
      have hweld : D.ϕ₀ w ∈ weldPts n ∧ D.ϕ₀ (stripEmb b D j) ∈ weldPts n := by
        by_contra hnw
        apply hjT
        refine Finset.mem_biUnion.mpr ⟨r₀, hr₀, ?_⟩
        simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.trans (SimpleGraph.Adj.reachable ⟨hne, Or.inl ⟨α, hα, hnw⟩⟩)
      have hkn : keptNb D.H (stripKeepE b D) w α = some (stripEmb b D j) :=
        keptNb_eq_some.mpr ⟨fun h => Finset.disjoint_left.mp hb h.2 hweld.1, hα⟩
      obtain ⟨i, rfl⟩ := exists_keptEmb_eq (keepL := stripKeepL b D)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨α, by rw [hkn]; exact Option.some_ne_none _⟩⟩)
      have hiT := (hT i).mpr (Finset.mem_biUnion.mpr ⟨r₀, hr₀, hw⟩)
      obtain ⟨r, hr, hir⟩ := Finset.mem_biUnion.mp hiT
      exact Finset.mem_biUnion.mpr ⟨r, hr, mem_fixSet_iff.mpr
        (Or.inr ⟨i, hir, (restrict_graph_adj (hE := hE)).mpr ⟨α, hkn⟩⟩)⟩

/-! ### The stripped description: correspondence of good assignments -/

/-- The kernel factors of the removed edges (the edges of class `b`). -/
def stripFactor (b : EdgeClass ℓ) (D : Desc n) (ϕ : Fin D.m → Pt n) : ℝ :=
  ∏ p ∈ D.H.edges.filter (fun p => ¬ stripKeepE b D p.1 p.2.1), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2)

/-- The assignment of `D` glued from an assignment of the surviving vertices and `ϕ₀` on the
removed ones. -/
def stripExt (b : EdgeClass ℓ) (D : Desc n) (ϕ' : Fin (stripSet b D).card → Pt n) :
    Fin D.m → Pt n :=
  fun v => ((Function.partialInv (stripEmb b D) v).map ϕ').getD (D.ϕ₀ v)

theorem stripExt_emb (b : EdgeClass ℓ) (D : Desc n) (ϕ' : Fin (stripSet b D).card → Pt n)
    (j : Fin (stripSet b D).card) : stripExt (ℓ := ℓ) b D ϕ' (stripEmb b D j) = ϕ' j := by
  simp only [stripExt, Function.partialInv_left keptEmb_injective, Option.map_some,
    Option.getD_some]

theorem stripExt_of_not_mem (b : EdgeClass ℓ) (D : Desc n) (ϕ' : Fin (stripSet b D).card → Pt n)
    {v : Fin D.m} (hv : v ∉ stripSet b D) : stripExt (ℓ := ℓ) b D ϕ' v = D.ϕ₀ v := by
  have hnone : Function.partialInv (stripEmb b D) v = none := by
    cases hp : Function.partialInv (stripEmb b D) v with
    | none => rfl
    | some j =>
      exact absurd (by rw [← (keptEmb_injective.isPartialInv _ _).mp hp]; exact keptEmb_mem j) hv
  simp only [stripExt, hnone, Option.map_none, Option.getD_none]

section StripFacts

variable {b : EdgeClass ℓ} {B : Finset (Pt n)} (hbB : classPts (n := n) b ⊆ B) (D : Desc n)
  (hg : GoodAsg ℓ B D D.ϕ₀)
include hbB hg

/-- A vertex placed in `V_class(b)` by the reference assignment lies in a chosen tree
component. -/
theorem strip_mem_treeAll {u : Fin D.m} (hu : D.ϕ₀ u ∈ classPts (n := n) b) :
    u ∈ descTreeAll D := by
  by_contra h
  exact (goodAsg_iff_eqOn.mp hg).2.2.2 u h (hbB hu)

omit hbB hg in
theorem strip_eq_of_mem_fixAll {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) {u : Fin D.m}
    (hu : u ∈ descFixAll D) : ϕ u = D.ϕ₀ u :=
  (goodAsg_iff_eqOn.mp hϕ).2.2.1 u hu

omit hbB hg in
theorem treeAll_subset_fixAll : descTreeAll D ⊆ descFixAll D := by
  intro u hu
  obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨r, hr, treeComp_subset_fixSet _ _ _ hu⟩

/-- A good assignment places a vertex in `V_class(b)` exactly when `ϕ₀` does. -/
theorem strip_mem_classPts_iff {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) (u : Fin D.m) :
    ϕ u ∈ classPts (n := n) b ↔ D.ϕ₀ u ∈ classPts (n := n) b := by
  constructor
  · intro h
    have hT : u ∈ descTreeAll D := by
      by_contra hT
      exact (goodAsg_iff_eqOn.mp hϕ).2.2.2 u hT (hbB h)
    rwa [← strip_eq_of_mem_fixAll D hϕ (treeAll_subset_fixAll D hT)]
  · intro h
    rwa [strip_eq_of_mem_fixAll D hϕ (treeAll_subset_fixAll D (strip_mem_treeAll hbB D hg h))]

omit hbB hg in
/-- A removed vertex is placed in `V_class(b)` by `ϕ₀`. -/
theorem strip_mem_classPts_of_not_mem {v : Fin D.m} (hv : v ∉ stripSet b D) :
    D.ϕ₀ v ∈ classPts (n := n) b := by
  by_contra hc
  apply hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases D.H.recorded v with hl | ⟨α, hα⟩
  · exact Or.inl (by simpa only [keptLab, stripKeepL, hc, not_false_eq_true, ↓reduceIte] using hl)
  · refine Or.inr ⟨α, ?_⟩
    have hk : stripKeepE b D v α := fun h => hc h.2
    simpa only [keptNb, hk, ↓reduceIte] using hα

end StripFacts

/-- The removed-edge factor only depends on the assignment at the points of `V_class(b)`. -/
theorem stripFactor_congr (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ} (D : Desc n)
    (hv : Valid ℓ D.H D.ϕ₀) {ϕ ψ : Fin D.m → Pt n}
    (h : ∀ u, D.ϕ₀ u ∈ classPts (n := n) b → ϕ u = ψ u) :
    stripFactor b D ϕ = stripFactor b D ψ := by
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, AbsForest.edges, Finset.mem_univ, true_and, stripKeepE,
    not_not] at hp
  rw [h _ hp.2.2, h _ (mem_classPts_of_nb hℓ hv hp.1.1 hp.2.1 hp.2.2)]

section StripCorr

private theorem l411_refWeight_nonneg {k : ℕ} (H : AbsForest n k) (ϕ : Fin k → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

private theorem l411_stripFactor_nonneg {b : EdgeClass ℓ} (D : Desc n) (ϕ : Fin D.m → Pt n) :
    0 ≤ stripFactor (ℓ := ℓ) b D ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

variable (hℓ : ℓ + 2 ≤ n) {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n))
  {B : Finset (Pt n)} (hbB : classPts (n := n) b ⊆ B) (D : Desc n) (hg : GoodAsg ℓ B D D.ϕ₀)
include hℓ hb hbB hg

theorem refWeight_strip (ϕ : Fin D.m → Pt n) :
    refWeight ℓ D.H ϕ =
      refWeight ℓ (stripDesc hℓ hb hbB D hg).H (ϕ ∘ stripEmb b D) * stripFactor b D ϕ :=
  refWeight_restrictForest D.H (stripKeepE b D) (stripKeepE_symm hℓ b D (valid_of_goodAsg hg))
    (stripKeepL b D) ϕ

theorem stripFactor_pos : 0 < stripFactor (ℓ := ℓ) b D D.ϕ₀ := by
  have h := hg.1
  rw [refWeight_strip hℓ hb hbB D hg] at h
  exact pos_of_mul_pos_right h (l411_refWeight_nonneg _ _)

/-- Good assignments of `D` restrict to good assignments of `D⁻`. -/
theorem goodAsg_stripDesc {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) :
    GoodAsg ℓ B (stripDesc hℓ hb hbB D hg) (ϕ ∘ stripEmb b D) := by
  obtain ⟨hw, hinj, heq, hav⟩ := goodAsg_iff_eqOn.mp hϕ
  rw [goodAsg_iff_eqOn]
  refine ⟨?_, hinj.comp keptEmb_injective, fun j hj => ?_, fun j hj => ?_⟩
  · rw [refWeight_strip hℓ hb hbB D hg] at hw
    exact pos_of_mul_pos_left hw (l411_stripFactor_nonneg D ϕ)
  · exact heq _ ((mem_descFixAll_stripDesc hℓ hb hbB D hg j).mp hj)
  · exact hav _ fun h => hj ((mem_descTreeAll_stripDesc hℓ hb hbB D hg j).mpr h)

/-- Good assignments of `D⁻` glue (with `ϕ₀` on the removed vertices) to good assignments
of `D`. -/
theorem goodAsg_stripExt {ϕ' : Fin (stripSet b D).card → Pt n}
    (hϕ' : GoodAsg ℓ B (stripDesc hℓ hb hbB D hg) ϕ') : GoodAsg ℓ B D (stripExt b D ϕ') := by
  obtain ⟨hw, hinj, heq, hav⟩ := goodAsg_iff_eqOn.mp hϕ'
  have heq' : ∀ j, j ∈ descFixAll (stripDesc hℓ hb hbB D hg) → ϕ' j = D.ϕ₀ (stripEmb b D j) :=
    heq
  have hcls : ∀ u, D.ϕ₀ u ∈ classPts (n := n) b → stripExt b D ϕ' u = D.ϕ₀ u := by
    intro u hu
    by_cases hs : u ∈ stripSet b D
    · obtain ⟨j, rfl⟩ := exists_keptEmb_eq hs
      rw [stripExt_emb]
      exact heq' j ((mem_descFixAll_stripDesc hℓ hb hbB D hg j).mpr
        (treeAll_subset_fixAll D (strip_mem_treeAll hbB D hg hu)))
    · exact stripExt_of_not_mem b D ϕ' hs
  have hcomp : stripExt b D ϕ' ∘ stripEmb b D = ϕ' := funext (stripExt_emb b D ϕ')
  rw [goodAsg_iff_eqOn]
  refine ⟨?_, fun u v huv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [refWeight_strip hℓ hb hbB D hg, stripFactor_congr hℓ D (valid_of_goodAsg hg) hcls]
    refine mul_pos ?_ (stripFactor_pos hℓ hb hbB D hg)
    have h2 : refWeight ℓ (stripDesc hℓ hb hbB D hg).H (stripExt b D ϕ' ∘ stripEmb b D) =
        refWeight ℓ (stripDesc hℓ hb hbB D hg).H ϕ' :=
      congrArg (refWeight ℓ (stripDesc hℓ hb hbB D hg).H) hcomp
    rw [h2]
    exact hw
  · -- a surviving vertex never takes the place of a removed one
    have cross : ∀ i v, v ∉ stripSet b D → ϕ' i ≠ D.ϕ₀ v := by
      intro i v hv hiv
      have hvc := strip_mem_classPts_of_not_mem D hv
      have hiT : i ∈ descTreeAll (stripDesc hℓ hb hbB D hg) := by
        by_contra h
        exact hav i h (hiv ▸ hbB hvc)
      have h1 := heq' i (treeAll_subset_fixAll _ hiT)
      exact hv (hg.2.2.2 (h1.symm.trans hiv) ▸ keptEmb_mem i)
    by_cases hu : u ∈ stripSet b D <;> by_cases hv : v ∈ stripSet b D
    · obtain ⟨i, rfl⟩ := exists_keptEmb_eq hu
      obtain ⟨j, rfl⟩ := exists_keptEmb_eq hv
      rw [stripExt_emb, stripExt_emb] at huv
      rw [hinj huv]
    · obtain ⟨i, rfl⟩ := exists_keptEmb_eq hu
      rw [stripExt_emb, stripExt_of_not_mem b D ϕ' hv] at huv
      exact absurd huv (cross i v hv)
    · obtain ⟨j, rfl⟩ := exists_keptEmb_eq hv
      rw [stripExt_emb, stripExt_of_not_mem b D ϕ' hu] at huv
      exact absurd huv.symm (cross j u hu)
    · rw [stripExt_of_not_mem b D ϕ' hu, stripExt_of_not_mem b D ϕ' hv] at huv
      exact hg.2.2.2 huv
  · by_cases hs : v ∈ stripSet b D
    · obtain ⟨j, rfl⟩ := exists_keptEmb_eq hs
      rw [stripExt_emb]
      exact heq' j ((mem_descFixAll_stripDesc hℓ hb hbB D hg j).mpr hv)
    · exact stripExt_of_not_mem b D ϕ' hs
  · have hs : v ∈ stripSet b D := by
      by_contra hs
      exact hv (strip_mem_treeAll hbB D hg (strip_mem_classPts_of_not_mem D hs))
    obtain ⟨j, rfl⟩ := exists_keptEmb_eq hs
    rw [stripExt_emb]
    exact hav j fun h => hv ((mem_descTreeAll_stripDesc hℓ hb hbB D hg j).mp h)

omit hℓ hb in
theorem stripExt_comp {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) :
    stripExt b D (ϕ ∘ stripEmb b D) = ϕ := by
  funext v
  by_cases hs : v ∈ stripSet b D
  · obtain ⟨j, rfl⟩ := exists_keptEmb_eq hs
    rw [stripExt_emb]
    rfl
  · rw [stripExt_of_not_mem b D _ hs]
    exact (strip_eq_of_mem_fixAll D hϕ (treeAll_subset_fixAll D
      (strip_mem_treeAll hbB D hg (strip_mem_classPts_of_not_mem D hs)))).symm

/-- The reference probabilities of `D⁻` are a constant multiple of those of `D`. -/
theorem refDist_strip : ∃ c : ℝ, 0 < c ∧ ∀ ϕ, GoodAsg ℓ B D ϕ →
    refDist ℓ (stripDesc hℓ hb hbB D hg).H (ϕ ∘ stripEmb b D) = c * refDist ℓ D.H ϕ := by
  have hK : 0 < stripFactor (ℓ := ℓ) b D D.ϕ₀ := stripFactor_pos hℓ hb hbB D hg
  have hZ : 0 < ∑ ψ, refWeight ℓ D.H ψ := lt_of_lt_of_le hg.1
    (Finset.single_le_sum (fun ψ _ => l411_refWeight_nonneg D.H ψ) (Finset.mem_univ _))
  have hZ' : 0 < ∑ ψ, refWeight ℓ (stripDesc hℓ hb hbB D hg).H ψ :=
    lt_of_lt_of_le (goodAsg_stripDesc hℓ hb hbB D hg hg).1
      (Finset.single_le_sum (fun ψ _ => l411_refWeight_nonneg _ ψ) (Finset.mem_univ _))
  refine ⟨(∑ ψ, refWeight ℓ D.H ψ) / (stripFactor (ℓ := ℓ) b D D.ϕ₀ *
    ∑ ψ, refWeight ℓ (stripDesc hℓ hb hbB D hg).H ψ), div_pos hZ (mul_pos hK hZ'),
    fun ϕ hϕ => ?_⟩
  have hfac : stripFactor (ℓ := ℓ) b D ϕ = stripFactor (ℓ := ℓ) b D D.ϕ₀ := by
    refine stripFactor_congr hℓ D (valid_of_goodAsg hg) fun u hu => ?_
    exact strip_eq_of_mem_fixAll D hϕ (treeAll_subset_fixAll D (strip_mem_treeAll hbB D hg hu))
  unfold refDist
  rw [refWeight_strip hℓ hb hbB D hg ϕ, hfac]
  field_simp

/-- The database of the restriction of a good assignment is the database with the class-local part
removed. -/
theorem isDbOf_stripDesc {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf D.H ϕ I) :
    IsDbOf (stripDesc hℓ hb hbB D hg).H (ϕ ∘ stripEmb b D) (classStrip b I) := by
  have hcls := strip_mem_classPts_iff hbB D hg hϕ
  refine ⟨?_, fun c => ?_⟩
  · ext ⟨x, y⟩
    change (x, y) ∈ (I none).edges.filter (fun e => e.1 ∉ classPts (n := n) b) ↔ _
    rw [Finset.mem_filter, hI.1, mem_labRecs_iff, mem_labRecs_iff]
    constructor
    · rintro ⟨⟨u, rfl, hu⟩, hx⟩
      have hk : keptLab D.H (stripKeepL b D) u = some y := by
        simp only [keptLab, stripKeepL, (hcls u).not.mp hx, not_false_eq_true, ↓reduceIte, hu]
      obtain ⟨j, rfl⟩ := exists_keptEmb_eq (keepE := stripKeepE b D)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (by rw [hk]; exact Option.some_ne_none _)⟩)
      exact ⟨j, rfl, hk⟩
    · rintro ⟨j, rfl, hj⟩
      change keptLab D.H (stripKeepL b D) (stripEmb b D j) = some y at hj
      unfold keptLab stripKeepL at hj
      split_ifs at hj with hc
      exact ⟨⟨_, rfl, hj⟩, fun h => hc ((hcls _).mp h)⟩
  · change (if c = b then Database.empty else I (some c)).edges = _
    ext ⟨p1, p2⟩
    rw [mem_edgeRecs_iff]
    split_ifs with hc
    · subst hc
      simp only [Database.empty_edges, Finset.notMem_empty, false_iff, not_exists, not_and]
      intro j j' α hjj' hs _
      have hk := (keptNb_eq_some.mp ((restrict_nb_eq_some
        (hE := stripKeepE_symm hℓ _ D (valid_of_goodAsg hg))).mp hjj')).1
      exact hk ⟨(classColor_of_slot hs).symm, (hcls _).mp (mem_classPts_of_slot hs)⟩
    · rw [hI.2 c, mem_edgeRecs_iff]
      constructor
      · rintro ⟨u, v, α, huv, hu, hv⟩
        have hk : stripKeepE b D u α := by
          rintro ⟨rfl, hu'⟩
          have hϕu : ϕ u ∈ classPts (n := n) b := (hcls u).mpr hu'
          obtain ⟨d, i, hs⟩ := exists_slot_of_mem_classPts hℓ hϕu
          exact hc (Sigma.mk.inj_iff.mp (Option.some.inj (hu.symm.trans hs))).1
        have hkn : keptNb D.H (stripKeepE b D) u α = some v := keptNb_eq_some.mpr ⟨hk, huv⟩
        obtain ⟨i, rfl⟩ := exists_keptEmb_eq (keepL := stripKeepL b D)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr ⟨α, by rw [hkn]; exact Option.some_ne_none _⟩⟩)
        obtain ⟨j, rfl⟩ := exists_keptEmb_eq (keepL := stripKeepL b D)
          (mem_keptSet_of_keptNb (stripKeepE_symm hℓ b D (valid_of_goodAsg hg)) hkn)
        exact ⟨i, j, α, (restrict_nb_eq_some
          (hE := stripKeepE_symm hℓ _ D (valid_of_goodAsg hg))).mpr hkn, hu, hv⟩
      · rintro ⟨i, j, α, hij, hi, hj⟩
        exact ⟨_, _, α, (keptNb_eq_some.mp ((restrict_nb_eq_some
          (hE := stripKeepE_symm hℓ _ D (valid_of_goodAsg hg))).mp hij)).2, hi, hj⟩

theorem isDbOf_stripDesc_iff {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ)
    (I J : DbReg (regSize n ℓ)) (hI : IsDbOf D.H ϕ I) :
    IsDbOf (stripDesc hℓ hb hbB D hg).H (ϕ ∘ stripEmb b D) J ↔
      classContent b J = emptyContent b ∧ SameOut b I J := by
  have h0 := isDbOf_stripDesc hℓ hb hbB D hg hϕ hI
  constructor
  · intro hJ
    obtain rfl := isDbOf_unique hJ h0
    exact ⟨classContent_classStrip b I, sameOut_symm (sameOut_classStrip b I)⟩
  · rintro ⟨h1, h2⟩
    have hJ : J = classStrip b I := by
      refine eq_of_sameIn_of_sameOut (b := b) ?_ ?_
      · rw [← classContent_eq_iff, h1, classContent_classStrip]
      · exact sameOut_trans (sameOut_symm h2) (sameOut_symm (sameOut_classStrip b I))
    rw [hJ]
    exact h0

/-- **Removing the class-local part of a good vector with a good reference assignment.** -/
theorem classRepl_empty_goodVec_strip :
    ∃ c : ℂ, classRepl b (emptyContent b) (goodVec ℓ B D) =
      c • goodVec ℓ B (stripDesc hℓ hb hbB D hg) := by
  obtain ⟨c, hc, hμ⟩ := refDist_strip hℓ hb hbB D hg
  exact ⟨_, classRepl_goodVec_eq_smul D (stripDesc hℓ hb hbB D hg) (fun ϕ => ϕ ∘ stripEmb b D)
    (stripExt b D) hc
    (fun ϕ hϕ => ⟨goodAsg_stripDesc hℓ hb hbB D hg hϕ, stripExt_comp hbB D hg hϕ⟩)
    (fun ϕ' hϕ' => ⟨goodAsg_stripExt hℓ hb hbB D hg hϕ', funext (stripExt_emb b D ϕ')⟩)
    hμ (fun ϕ hϕ I J hI => isDbOf_stripDesc_iff hℓ hb hbB D hg hϕ I J hI)⟩

theorem hasContent_stripDesc :
    HasContent ℓ B b (stripDesc hℓ hb hbB D hg) (emptyContent b) := by
  intro ϕ' hϕ' J hJ
  have hg' := goodAsg_stripExt hℓ hb hbB D hg hϕ'
  obtain ⟨I, hI⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := D.H) hg'.2.2.2
  have hcomp : stripExt b D ϕ' ∘ stripEmb b D = ϕ' := funext (stripExt_emb b D ϕ')
  have hJ' : IsDbOf (stripDesc hℓ hb hbB D hg).H (stripExt b D ϕ' ∘ stripEmb b D) J :=
    (congrArg (fun ψ => IsDbOf (stripDesc hℓ hb hbB D hg).H ψ J) hcomp).mpr hJ
  exact ((isDbOf_stripDesc_iff hℓ hb hbB D hg hg' I J hI).mp hJ').1

end StripCorr

/-- **Removing the class-local part** [WT26, proof of Lemma 4.11]: for `V_class(b) ∩ V_weld = ∅`
and `V_class(b) ⊆ B`, removing the class-local part of a canonical good vector (the records of
class `b` and the labels at `V_class(b)`) gives a multiple of a canonical good vector with empty
class-local part (`stripDesc`). -/
theorem exists_classRepl_empty_goodVec (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (_hB : IsBdSet n ℓ B) (hbB : classPts (n := n) b ⊆ B) (D : Desc n) :
    ∃ (D' : Desc n) (c : ℂ), classRepl b (emptyContent b) (goodVec ℓ B D) = c • goodVec ℓ B D' ∧
      HasContent ℓ B b D' (emptyContent b) := by
  by_cases hex : ∃ ϕ, GoodAsg ℓ B D ϕ
  · obtain ⟨ϕ₁, h₁⟩ := hex
    have hg : GoodAsg ℓ B (descWithRef D ϕ₁) (descWithRef D ϕ₁).ϕ₀ :=
      (goodAsg_withRef_iff h₁ ϕ₁).mpr h₁
    have hℓ : ℓ + 2 ≤ n := by omega
    obtain ⟨c, hc⟩ := classRepl_empty_goodVec_strip hℓ hb hbB (descWithRef D ϕ₁) hg
    refine ⟨_, c, ?_, hasContent_stripDesc hℓ hb hbB (descWithRef D ϕ₁) hg⟩
    rw [← hc, goodVec_withRef h₁]
  · push Not at hex
    have h0 : goodVec ℓ B D = 0 := Finset.sum_eq_zero fun ϕ _ => by simp [hex ϕ]
    exact ⟨D, 0, by rw [h0, map_zero, zero_smul], fun ϕ hϕ => absurd hϕ (hex ϕ)⟩

end

/-! From worker L411. -/

section
variable {n ℓ m : ℕ}

/-- **Acyclicity from a depth function**: if every edge outside a symmetric class `P` of edges is
a bridge, adjacent vertices joined by a `P`-edge have different depths, and every vertex has at
most one shallower `P`-neighbour, then the graph is acyclic (the deepest vertex of a cycle would
have two shallower neighbours on it). -/
theorem isAcyclic_of_depth {V : Type*} (G : SimpleGraph V) (P : V → V → Prop)
    (hPs : ∀ u v, P u v → P v u) (hbr : ∀ u v, G.Adj u v → ¬ P u v → G.IsBridge s(u, v))
    (d : V → ℕ) (hd : ∀ u v, G.Adj u v → P u v → d u ≠ d v)
    (hpar : ∀ u v w, G.Adj u v → P u v → G.Adj u w → P u w → d v < d u → d w < d u → v = w) :
    G.IsAcyclic := by
  intro u c hc
  -- every edge of the cycle is a `P`-edge
  have hP : ∀ x y, s(x, y) ∈ c.edges → P x y := by
    intro x y hxy
    by_contra hn
    exact (hbr x y (c.adj_of_mem_edges hxy) hn).notMem_edges_of_isCycle hc hxy
  -- a deepest vertex of the cycle
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image d
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  rw [List.mem_toFinset] at hw
  set c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hnil := hc'.not_nil
  have hmem : ∀ x, x ∈ c'.support → d x ≤ d w := fun x hx =>
    hmax x (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw).mp hx))
  have hedge : ∀ x y, s(x, y) ∈ c'.edges → P x y := fun x y h =>
    hP x y ((c.rotate_edges w hw).mem_iff.mp h)
  have h1 : P w c'.snd := hedge _ _ (c'.mk_start_snd_mem_edges hnil)
  have h2 : P c'.penultimate w := hedge _ _ (c'.mk_penultimate_end_mem_edges hnil)
  have a1 : G.Adj w c'.snd := c'.adj_snd hnil
  have a2 : G.Adj w c'.penultimate := (c'.adj_penultimate hnil).symm
  have l1 : d c'.snd < d w := lt_of_le_of_ne
    (hmem _ (c'.snd_mem_support_of_mem_edges (c'.mk_start_snd_mem_edges hnil)))
    (hd _ _ a1 h1).symm
  have l2 : d c'.penultimate < d w := lt_of_le_of_ne
    (hmem _ (c'.fst_mem_support_of_mem_edges (c'.mk_penultimate_end_mem_edges hnil)))
    (hd _ _ a2 (hPs _ _ h2)).symm
  exact hc'.snd_ne_penultimate (hpar w _ _ a1 h1 a2 (hPs _ _ h2) l1 l2)

private theorem l411_alpha_of_inl {t : SVert n} {α : Color} {p : Fin (2 * ℓ + 1) × Color}
    (h : edgeClassAt (ℓ := ℓ) t α = some (.inl p)) : α = t.parentColor := by
  unfold edgeClassAt at h
  split_ifs at h with hα
  · exact hα
  · simp at h

private theorem l411_alpha_of_inr {t : SVert n} {α β : Color}
    (h : edgeClassAt (ℓ := ℓ) t α = some (.inr β)) : α ≠ t.parentColor := by
  intro hα
  unfold edgeClassAt tailClass at h
  rw [ite_eq_left hα] at h
  split_ifs at h
  simp at h

private theorem l411_mem_weldPts {x : Pt n} {v : SVert n} (hx : ptVert x = some v)
    (hc : v.col = n ∨ v.col = n + 1) : x ∈ weldPts n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hx, ?_⟩
  rcases hc with hc | hc <;> simp [hc]

private theorem l411_depth_eq_of_col_eq {t t' : SVert n} (h : t.col = t'.col) :
    t.depth = t'.depth := by
  have h1 := SVert.depth_le t
  have h2 := SVert.depth_le t'
  have hT : t.InT1 ↔ t'.InT1 := by rw [SVert.InT1_iff_col, SVert.InT1_iff_col, h]
  by_cases ht : t.InT1
  · have ht' := hT.mp ht
    simp only [SVert.col, ht, ht', ↓reduceIte] at h
    exact h
  · have ht' : ¬ t'.InT1 := fun h' => ht (hT.mpr h')
    simp only [SVert.col, ht, ht', ↓reduceIte] at h
    omega

/-- The oriented case: `x` on the tail side, `y` on the head side. -/
private theorem l411_depth_oriented {x y : Pt n} {α : Color} {b : EdgeClass ℓ}
    {e e' : Fin (regSize n ℓ (some b))} (hx : slot (ℓ := ℓ) x α = some ⟨b, false, e⟩)
    (hy : slot (ℓ := ℓ) y α = some ⟨b, true, e'⟩) :
    (x ∈ weldPts n ∧ y ∈ weldPts n) ∨ ∃ vx vy, ptVert x = some vx ∧ ptVert y = some vy ∧
      vx.depth = vy.depth + 1 ∧ vx.parentColor = α := by
  obtain ⟨vx, t, hvx, het, hbt, ht, -⟩ := slot_eq_some_iff_edgeAt.mp hx
  obtain ⟨vy, t', hvy, het', hbt', ht', -⟩ := slot_eq_some_iff_edgeAt.mp hy
  have htx : t = vx := by
    rcases edgeAt_spec het with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by decide)
  have hty : edgeHead t' α = vy := by
    rcases edgeAt_spec het' with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact h
  subst htx hty
  cases b with
  | inl p =>
    have hα := l411_alpha_of_inl hbt
    have hα' := l411_alpha_of_inl hbt'
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨q, hq⟩ := SVert.exists_parent ht'.1
    have hd := SVert.depth_parent hq
    have hcol : t.col = t'.col := ht.2.1.trans ht'.2.1.symm
    refine Or.inr ⟨t, edgeHead t' α, hvx, hvy, ?_, hα.symm⟩
    simp only [edgeHead, ← hα', ↓reduceIte, hq, Option.getD_some]
    rw [l411_depth_eq_of_col_eq hcol]
    omega
  | inr β =>
    have hα' := l411_alpha_of_inr hbt'
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    left
    refine ⟨l411_mem_weldPts hvx (Or.inl ((SVert.col_leaf ht.2.1).1 ht.1)), ?_⟩
    refine l411_mem_weldPts hvy (Or.inr ?_)
    simp only [edgeHead, hα', ↓reduceIte]
    have hl : t'.swapSide.IsLeaf := (SVert.swapSide_IsLeaf t').mpr ht'.2.1
    have hT : ¬ t'.swapSide.InT1 := fun h => ((SVert.swapSide_InT1 t').mp h) ht'.1
    exact (SVert.col_leaf hl).2 hT

/-- **Tree edges go one level up, along the parent color of the deeper end**: a permuted edge of
color `α` (`κ_α(x, y) ≠ 0`) whose endpoints are not both in `V_weld` joins two structural vertices,
the deeper of which has parent color `α` and depth one more than the other.

*Route.* `kappa_ne_zero_iff` gives slots `⟨b, h, e⟩` at `x` and `⟨b, !h, e'⟩` at `y`; by symmetry
`h = false`. `slot_eq_some_iff_edgeAt` and `edgeAt_spec`: `x` is the tail `t ∈ E_b` of its template
edge and `y = edgeHead t' α` for some `t' ∈ E_b`. A weld class `b = .inr _` has both endpoints at
leaves (columns `n` and `n + 1`, i.e. in `V_weld`), excluded by `hw`. For a tree class
`b = .inl (k, _)`, `edgeClassAt` forces `α = χ(t) = χ(t')`, so `y` is the parent of `t'`
(`edgeHead`, `SVert.exists_parent`), of depth `t'.depth - 1` (`SVert.depth_parent`), and `t, t'`
have the same column `n - ℓ + k`, hence the same tree and the same depth. -/
theorem depth_of_kappa_ne_zero {x y : Pt n} {α : Color} (hk : kappa ℓ α x y ≠ 0)
    (hw : ¬ (x ∈ weldPts n ∧ y ∈ weldPts n)) :
    ∃ vx vy, ptVert x = some vx ∧ ptVert y = some vy ∧
      ((vx.depth = vy.depth + 1 ∧ vx.parentColor = α) ∨
        (vy.depth = vx.depth + 1 ∧ vy.parentColor = α)) := by
  obtain ⟨b, h, e, e', hx, hy⟩ := kappa_ne_zero_iff.mp hk
  cases h with
  | false =>
    rcases l411_depth_oriented hx hy with hw' | ⟨vx, vy, h1, h2, h3, h4⟩
    · exact absurd hw' hw
    · exact ⟨vx, vy, h1, h2, Or.inl ⟨h3, h4⟩⟩
  | true =>
    rcases l411_depth_oriented hy hx with hw' | ⟨vy, vx, h1, h2, h3, h4⟩
    · exact absurd ⟨hw'.2, hw'.1⟩ hw
    · exact ⟨vx, vy, h2, h1, Or.inr ⟨h3, h4⟩⟩

/-- **Compatibility of a class-local part with a description**: its labels sit at points of
`V_class(b)`, are injective, and are not used by the forest (whose labels, for an empty
class-local part, all sit outside `V_class(b)`). -/
def ClassCompat (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) : Prop :=
  (∀ x, κ.2 x ≠ none → x ∈ classPts (n := n) b) ∧
    (∀ x x' y, κ.2 x = some y → κ.2 x' = some y → x = x') ∧
    ∀ x y u, κ.2 x = some y → D.H.lab u ≠ some y

/-- **An incompatible class-local part gives zero**: if the labels of `κ` are not compatible with
a description with empty class-local part, no database of a good assignment can be completed by
`κ`, and the replacement vanishes. -/
theorem classRepl_goodVec_eq_zero_of_not_compat {B : Finset (Pt n)} {b : EdgeClass ℓ}
    (D : Desc n) (hD : HasContent ℓ B b D (emptyContent b))
    {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}
    (hκ : ¬ ClassCompat b D κ) : classRepl b κ (goodVec ℓ B D) = 0 := by
  ext J
  rw [classRepl_apply, PiLp.zero_apply]
  split_ifs with hJ
  · refine Finset.sum_eq_zero fun I hI => ?_
    by_contra hne
    obtain ⟨ϕ, hϕ, hϕI⟩ := exists_goodAsg_of_goodVec_ne_zero hne
    have hs : SameOut b I J := (Finset.mem_filter.mp hI).2
    have hI0 := hD ϕ hϕ I hϕI
    have hlook : ∀ x, κ.2 x = if x ∈ classPts (n := n) b then (J none).lookup x else none :=
      fun x => by rw [← hJ]; rfl
    apply hκ
    refine ⟨fun x hx => ?_, fun x x' y hx hx' => ?_, fun x y u hx hu => ?_⟩
    · rw [hlook] at hx
      by_contra hc
      exact hx (by simp only [hc, ↓reduceIte])
    · rw [hlook] at hx hx'
      split_ifs at hx hx'
      exact (J none).injective ((Database.lookup_eq_some _ _ _).mp hx)
        ((Database.lookup_eq_some _ _ _).mp hx') rfl
    · rw [hlook] at hx
      split_ifs at hx with hxc
      have hu' : (I none).lookup (ϕ u) = some y :=
        (label_lookup_of_isDbOf hϕ.2.2.2 hϕI u).trans hu
      have hout : ϕ u ∉ classPts (n := n) b := by
        intro hc
        have := congrFun (congrArg Prod.snd hI0) (ϕ u)
        simp only [classContent, hc, ↓reduceIte, hu'] at this
        exact absurd this (Option.some_ne_none _)
      have hJu : (J none).lookup (ϕ u) = some y := (hs.2 _ hout).symm.trans hu'
      have hxu : x = ϕ u := (J none).injective ((Database.lookup_eq_some _ _ _).mp hx)
        ((Database.lookup_eq_some _ _ _).mp hJu) rfl
      exact hout (hxu ▸ hxc)
  · rfl

/-! From follow-up worker L411A. -/

section
variable {n ℓ : ℕ}

/-! ### Partners under a class register -/

/-- **Partners under a class register** `C`: the points `x, y` are the two endpoints (the tail
point of `e` and the head point of `f`, in either order) of a record `C(e) = f` of class `b`. -/
def classPartner (b : EdgeClass ℓ) (C : Database (regSize n ℓ (some b))) (x y : Pt n) : Prop :=
  ∃ e f, (e, f) ∈ C.edges ∧
    ((slot (ℓ := ℓ) x (classColor b) = some ⟨b, false, e⟩ ∧
        slot (ℓ := ℓ) y (classColor b) = some ⟨b, true, f⟩) ∨
      (slot (ℓ := ℓ) x (classColor b) = some ⟨b, true, f⟩ ∧
        slot (ℓ := ℓ) y (classColor b) = some ⟨b, false, e⟩))

private theorem l411a_slot_eq {x : Pt n} {α : Color} {b : EdgeClass ℓ} {d d' : Bool}
    {e e' : Fin (regSize n ℓ (some b))} (h : slot (ℓ := ℓ) x α = some ⟨b, d, e⟩)
    (h' : slot (ℓ := ℓ) x α = some ⟨b, d', e'⟩) : d = d' ∧ e = e' := by
  rw [h] at h'
  simpa using h'

theorem classPartner_symm {b : EdgeClass ℓ} {C : Database (regSize n ℓ (some b))} {x y : Pt n}
    (h : classPartner b C x y) : classPartner b C y x := by
  obtain ⟨e, f, hef, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨e, f, hef, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, f, hef, Or.inl ⟨h2, h1⟩⟩

theorem classPartner_irrefl {b : EdgeClass ℓ} {C : Database (regSize n ℓ (some b))} {x : Pt n} :
    ¬ classPartner b C x x := by
  rintro ⟨e, f, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact absurd (l411a_slot_eq h1 h2).1 (by decide)
  · exact absurd (l411a_slot_eq h1 h2).1 (by decide)

theorem classPartner_unique {b : EdgeClass ℓ} {C : Database (regSize n ℓ (some b))}
    {x y y' : Pt n} (h : classPartner b C x y) (h' : classPartner b C x y') : y = y' := by
  obtain ⟨e, f, hef, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;>
    obtain ⟨e', f', hef', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := h'
  · obtain ⟨-, rfl⟩ := l411a_slot_eq h1 h1'
    have hf : f = f' := C.functional hef hef' rfl
    subst hf
    exact (slot_inj h2 h2').1
  · exact absurd (l411a_slot_eq h1 h1').1 (by decide)
  · exact absurd (l411a_slot_eq h1 h1').1 (by decide)
  · obtain ⟨-, rfl⟩ := l411a_slot_eq h1 h1'
    have he : e = e' := C.injective hef hef' rfl
    subst he
    exact (slot_inj h2 h2').1

theorem mem_classPts_of_classPartner {b : EdgeClass ℓ} {C : Database (regSize n ℓ (some b))}
    {x y : Pt n} (h : classPartner b C x y) :
    x ∈ classPts (n := n) b ∧ y ∈ classPts (n := n) b := by
  obtain ⟨e, f, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨mem_classPts_of_slot h1, mem_classPts_of_slot h2⟩
  · exact ⟨mem_classPts_of_slot h1, mem_classPts_of_slot h2⟩

theorem kappa_ne_zero_of_classPartner {b : EdgeClass ℓ} {C : Database (regSize n ℓ (some b))}
    {x y : Pt n} (h : classPartner b C x y) : kappa ℓ (classColor b) x y ≠ 0 := by
  obtain ⟨e, f, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact kappa_ne_zero_iff.mpr ⟨b, false, e, f, h1, h2⟩
  · exact kappa_ne_zero_iff.mpr ⟨b, true, f, e, h1, h2⟩

/-! ### The places of the new vertices -/

/-- **A point recorded by a class-local part** `κ = (C, L)`: it carries a label of `L` or is an
endpoint of a record of `C`. -/
def classRecorded (b : EdgeClass ℓ) (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)))
    (x : Pt n) : Prop :=
  κ.2 x ≠ none ∨ ∃ y, classPartner b κ.1 x y

/-- The points of `V_class(b)` recorded by `κ` and not occupied by the reference assignment of
`D`: the places of the new vertices of the enlarged description. -/
def classInsPts (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) : Finset (Pt n) :=
  (classPts (n := n) b).filter fun x => classRecorded b κ x ∧ ∀ i, D.ϕ₀ i ≠ x

/-- The increasing enumeration of the places of the new vertices. -/
def classInsEmb (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    Fin (classInsPts b D κ).card → Pt n :=
  (classInsPts b D κ).orderEmbOfFin rfl

/-- **The reference assignment of the enlarged description**: `ϕ₀` on the old vertices
(`Fin.castAdd`) and the new places on the new vertices (`Fin.natAdd`). -/
def classInsRef (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    Fin (D.m + (classInsPts b D κ).card) → Pt n :=
  Fin.append D.ϕ₀ (classInsEmb b D κ)

/-- **The neighbours in the enlarged forest**: along the class color at a vertex placed in
`V_class(b)`, the vertex placed at the partner point (under the class register of `κ`); otherwise
the old neighbour (none at a new vertex). -/
def classInsNb (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)))
    (u : Fin (D.m + (classInsPts b D κ).card)) (α : Color) :
    Option (Fin (D.m + (classInsPts b D κ).card)) :=
  if α = classColor b ∧ classInsRef b D κ u ∈ classPts (n := n) b then
    if h : ∃ v, classPartner b κ.1 (classInsRef b D κ u) (classInsRef b D κ v) then some h.choose
    else none
  else Fin.append (fun i => (D.H.nb i α).map (Fin.castAdd _)) (fun _ => none) u

/-- **The labels in the enlarged forest**: the labels of `κ` at the vertices placed in
`V_class(b)`, the old labels elsewhere. -/
def classInsLab (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n)))
    (u : Fin (D.m + (classInsPts b D κ).card)) : Option (Pt n) :=
  if classInsRef b D κ u ∈ classPts (n := n) b then κ.2 (classInsRef b D κ u)
  else Fin.append D.H.lab (fun _ => none) u

/-- **The hypotheses of the insertion** (bundled): `ℓ + 2 ≤ n`, `V_class(b) ∩ V_weld = ∅`,
`V_class(b) ⊆ B`, a good reference assignment, an empty class-local part and a compatible `κ`. -/
structure ClassInsHyp (ℓ : ℕ) (B : Finset (Pt n)) (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) : Prop where
  hℓ : ℓ + 2 ≤ n
  hb : Disjoint (classPts (n := n) b) (weldPts n)
  hbB : classPts (n := n) b ⊆ B
  hg : GoodAsg ℓ B D D.ϕ₀
  hD : HasContent ℓ B b D (emptyContent b)
  hκ : ClassCompat b D κ

/-! ### Generic plumbing -/

private theorem l411a_cases {m k : ℕ} (v : Fin (m + k)) :
    (∃ i, v = Fin.castAdd k i) ∨ ∃ j, v = Fin.natAdd m j := by
  induction v using Fin.addCases with
  | left i => exact Or.inl ⟨i, rfl⟩
  | right j => exact Or.inr ⟨j, rfl⟩

private theorem l411a_castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem l411a_append_none_eq_some {m k : ℕ} {β : Type*} {f : Fin m → Option β}
    {w : Fin (m + k)} {y : β} (h : Fin.append f (fun _ => none) w = some y) :
    ∃ i, w = Fin.castAdd k i ∧ f i = some y := by
  rcases l411a_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Fin.append_left] at h
    exact ⟨i, rfl, h⟩
  · rw [Fin.append_right] at h
    exact absurd h (by simp)

private theorem l411a_adj_iff_nb {m : ℕ} (H : AbsForest n m) {u v : Fin m} :
    H.graph.Adj u v ↔ ∃ α, H.nb u α = some v := by
  constructor
  · rintro ⟨-, ⟨α, hα⟩ | ⟨α, hα⟩⟩
    · exact ⟨α, hα⟩
    · exact ⟨α, H.nb_symm _ _ _ hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨fun he => H.nb_irrefl u α (he ▸ hα), Or.inl ⟨α, hα⟩⟩

/-! ### The reference assignment of the enlarged description -/

section InsRef

variable {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

@[simp] theorem classInsRef_castAdd (i : Fin D.m) :
    classInsRef b D κ (Fin.castAdd _ i) = D.ϕ₀ i :=
  Fin.append_left _ _ i

@[simp] theorem classInsRef_natAdd (j : Fin (classInsPts b D κ).card) :
    classInsRef b D κ (Fin.natAdd _ j) = classInsEmb b D κ j :=
  Fin.append_right _ _ j

theorem classInsEmb_mem (j : Fin (classInsPts b D κ).card) :
    classInsEmb b D κ j ∈ classInsPts b D κ :=
  Finset.orderEmbOfFin_mem _ rfl j

theorem classInsEmb_injective : Function.Injective (classInsEmb b D κ) :=
  ((classInsPts b D κ).orderEmbOfFin rfl).injective

theorem classInsEmb_mem_classPts (j : Fin (classInsPts b D κ).card) :
    classInsEmb b D κ j ∈ classPts (n := n) b :=
  (Finset.mem_filter.mp (classInsEmb_mem j)).1

theorem classInsEmb_ne (j : Fin (classInsPts b D κ).card) (i : Fin D.m) :
    D.ϕ₀ i ≠ classInsEmb b D κ j :=
  (Finset.mem_filter.mp (classInsEmb_mem j)).2.2 i

theorem classInsRef_natAdd_mem (j : Fin (classInsPts b D κ).card) :
    classInsRef b D κ (Fin.natAdd _ j) ∈ classPts (n := n) b := by
  rw [classInsRef_natAdd]
  exact classInsEmb_mem_classPts j

theorem classInsRef_injective (h : Function.Injective D.ϕ₀) :
    Function.Injective (classInsRef b D κ) := by
  intro u v huv
  rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases l411a_cases v with ⟨i', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [classInsRef_castAdd, classInsRef_natAdd] at huv
  · rw [h huv]
  · exact absurd huv (classInsEmb_ne j' i)
  · exact absurd huv.symm (classInsEmb_ne j i')
  · rw [classInsEmb_injective huv]

/-- Every recorded point of `V_class(b)` carries a vertex of the enlarged description. -/
theorem exists_classInsRef_eq {x : Pt n} (hx : x ∈ classPts (n := n) b)
    (hr : classRecorded b κ x) : ∃ v, classInsRef b D κ v = x := by
  by_cases hi : ∃ i, D.ϕ₀ i = x
  · obtain ⟨i, rfl⟩ := hi
    exact ⟨Fin.castAdd _ i, classInsRef_castAdd i⟩
  · push Not at hi
    have hmem : x ∈ classInsPts b D κ := Finset.mem_filter.mpr ⟨hx, hr, hi⟩
    have hr' : x ∈ Set.range (classInsEmb b D κ) := by
      unfold classInsEmb
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨j, rfl⟩ := hr'
    exact ⟨Fin.natAdd _ j, classInsRef_natAdd j⟩

end InsRef

/-! ### Facts from the hypotheses -/

section Hyp

variable {B : Finset (Pt n)} {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

theorem ClassInsHyp.valid (h : ClassInsHyp ℓ B b D κ) : Valid ℓ D.H D.ϕ₀ :=
  valid_of_goodAsg h.hg

theorem ClassInsHyp.inj (h : ClassInsHyp ℓ B b D κ) : Function.Injective D.ϕ₀ :=
  h.hg.2.2.2

/-- An old vertex placed in `V_class(b)` has no edge of the class color (empty class-local
part). -/
theorem ClassInsHyp.nb_eq_none (h : ClassInsHyp ℓ B b D κ) {i : Fin D.m}
    (hi : D.ϕ₀ i ∈ classPts (n := n) b) : D.H.nb i (classColor b) = none := by
  by_contra hne
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨I, hI⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := D.H) h.inj
  have hC : I (some b) = Database.empty := congrArg Prod.fst (h.hD D.ϕ₀ h.hg I hI)
  obtain ⟨b', s, e, e', h1, h2⟩ := exists_slot_of_valid h.valid hi'
  obtain ⟨d, j, hs⟩ := exists_slot_of_mem_classPts h.hℓ hi
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (hs.symm.trans h1))
  have key : ∃ p, p ∈ edgeRecs D.H D.ϕ₀ b := by
    cases s with
    | false => exact ⟨(e, e'), mem_edgeRecs_iff.mpr ⟨i, i', _, hi', h1, h2⟩⟩
    | true => exact ⟨(e', e), mem_edgeRecs_iff.mpr ⟨i', i, _, D.H.nb_symm _ _ _ hi', h2, h1⟩⟩
  obtain ⟨p, hp⟩ := key
  rw [← hI.2 b, hC] at hp
  simp at hp

/-- An old vertex placed in `V_class(b)` has no label (empty class-local part). -/
theorem ClassInsHyp.lab_eq_none (h : ClassInsHyp ℓ B b D κ) {i : Fin D.m}
    (hi : D.ϕ₀ i ∈ classPts (n := n) b) : D.H.lab i = none := by
  obtain ⟨I, hI⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := D.H) h.inj
  have h0 := congrFun (congrArg Prod.snd (h.hD D.ϕ₀ h.hg I hI)) (D.ϕ₀ i)
  simp only [classContent, hi, ↓reduceIte] at h0
  rw [← label_lookup_of_isDbOf h.inj hI i]
  exact h0

end Hyp

/-! ### The edges and labels of the enlarged forest -/

section Nb

variable {B : Finset (Pt n)} {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

/-- **The edges of the enlarged forest**: the new edges between partner points (of the class
color) and the old edges. -/
theorem classInsNb_eq_some_iff (h : ClassInsHyp ℓ B b D κ)
    {u v : Fin (D.m + (classInsPts b D κ).card)} {α : Color} :
    classInsNb b D κ u α = some v ↔
      (α = classColor b ∧ classPartner b κ.1 (classInsRef b D κ u) (classInsRef b D κ v)) ∨
        ∃ i i', u = Fin.castAdd _ i ∧ v = Fin.castAdd _ i' ∧ D.H.nb i α = some i' := by
  have hold : ∀ i i', u = Fin.castAdd _ i → D.H.nb i α = some i' →
      ¬ (α = classColor b ∧ classInsRef b D κ u ∈ classPts (n := n) b) := by
    rintro i i' rfl hii ⟨rfl, hc⟩
    rw [classInsRef_castAdd] at hc
    rw [h.nb_eq_none hc] at hii
    exact absurd hii (by simp)
  unfold classInsNb
  split_ifs with h1 h2
  · constructor
    · intro hv
      have hv' : h2.choose = v := Option.some.inj hv
      exact Or.inl ⟨h1.1, hv' ▸ h2.choose_spec⟩
    · rintro (⟨-, hp⟩ | ⟨i, i', rfl, rfl, hii⟩)
      · rw [classInsRef_injective h.inj (classPartner_unique h2.choose_spec hp)]
      · exact absurd h1 (hold i i' rfl hii)
  · constructor
    · intro hv
      exact absurd hv (by simp)
    · rintro (⟨-, hp⟩ | ⟨i, i', rfl, rfl, hii⟩)
      · exact absurd ⟨v, hp⟩ h2
      · exact absurd h1 (hold i i' rfl hii)
  · rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Fin.append_left]
      constructor
      · intro hv
        obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp hv
        exact Or.inr ⟨i, i', rfl, rfl, hi'⟩
      · rintro (⟨hα, hp⟩ | ⟨i₁, i', he, rfl, hii⟩)
        · exact absurd ⟨hα, (mem_classPts_of_classPartner hp).1⟩ h1
        · rw [Fin.castAdd_injective _ _ he, hii, Option.map_some]
    · rw [Fin.append_right]
      constructor
      · intro hv
        exact absurd hv (by simp)
      · rintro (⟨hα, hp⟩ | ⟨i₁, i', he, -, -⟩)
        · exact absurd ⟨hα, (mem_classPts_of_classPartner hp).1⟩ h1
        · exact absurd he.symm (l411a_castAdd_ne_natAdd i₁ j)

theorem classInsNb_castAdd (h : ClassInsHyp ℓ B b D κ) {i i' : Fin D.m} {α : Color}
    (hii : D.H.nb i α = some i') :
    classInsNb b D κ (Fin.castAdd _ i) α = some (Fin.castAdd _ i') :=
  (classInsNb_eq_some_iff h).mpr (Or.inr ⟨i, i', rfl, rfl, hii⟩)

theorem classInsNb_symm (h : ClassInsHyp ℓ B b D κ) {u v : Fin (D.m + (classInsPts b D κ).card)}
    {α : Color} (huv : classInsNb b D κ u α = some v) : classInsNb b D κ v α = some u := by
  rcases (classInsNb_eq_some_iff h).mp huv with ⟨hα, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
  · exact (classInsNb_eq_some_iff h).mpr (Or.inl ⟨hα, classPartner_symm hp⟩)
  · exact classInsNb_castAdd h (D.H.nb_symm _ _ _ hii)

theorem classInsNb_irrefl (h : ClassInsHyp ℓ B b D κ) (u : Fin (D.m + (classInsPts b D κ).card))
    (α : Color) : classInsNb b D κ u α ≠ some u := by
  intro huu
  rcases (classInsNb_eq_some_iff h).mp huu with ⟨-, hp⟩ | ⟨i, i', rfl, he, hii⟩
  · exact classPartner_irrefl hp
  · rw [← Fin.castAdd_injective _ _ he] at hii
    exact D.H.nb_irrefl _ _ hii

/-- Every edge of the enlarged forest has a nonzero kernel factor at the reference assignment. -/
theorem kappa_classInsNb_ne_zero (h : ClassInsHyp ℓ B b D κ)
    {u v : Fin (D.m + (classInsPts b D κ).card)} {α : Color}
    (huv : classInsNb b D κ u α = some v) :
    kappa ℓ α (classInsRef b D κ u) (classInsRef b D κ v) ≠ 0 := by
  rcases (classInsNb_eq_some_iff h).mp huv with ⟨rfl, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
  · exact kappa_ne_zero_of_classPartner hp
  · rw [classInsRef_castAdd, classInsRef_castAdd]
    exact kappa_ne_zero_of_valid h.valid hii

/-- Two non-weld kernel steps between the same points have the same color (the parent color of the
deeper end). -/
private theorem l411a_color_eq_of_kappa {x y : Pt n} {α β : Color} (hα : kappa ℓ α x y ≠ 0)
    (hβ : kappa ℓ β x y ≠ 0) (hw : ¬ (x ∈ weldPts n ∧ y ∈ weldPts n)) : α = β := by
  obtain ⟨vx, vy, hx, hy, h1⟩ := depth_of_kappa_ne_zero hα hw
  obtain ⟨vx', vy', hx', hy', h2⟩ := depth_of_kappa_ne_zero hβ hw
  rw [hx] at hx'
  rw [hy] at hy'
  obtain rfl := Option.some.inj hx'
  obtain rfl := Option.some.inj hy'
  rcases h1 with ⟨d1, c1⟩ | ⟨d1, c1⟩ <;> rcases h2 with ⟨d2, c2⟩ | ⟨d2, c2⟩
  · exact c1.symm.trans c2
  · omega
  · omega
  · exact c1.symm.trans c2

/-- A weld edge of the enlarged forest is an old edge. -/
theorem classInsNb_old_of_weld (h : ClassInsHyp ℓ B b D κ)
    {u v : Fin (D.m + (classInsPts b D κ).card)} {α : Color}
    (huv : classInsNb b D κ u α = some v) (hw : classInsRef b D κ u ∈ weldPts n) :
    ∃ i i', u = Fin.castAdd _ i ∧ v = Fin.castAdd _ i' ∧ D.H.nb i α = some i' := by
  rcases (classInsNb_eq_some_iff h).mp huv with ⟨-, hp⟩ | hold
  · exact absurd hw (Finset.disjoint_left.mp h.hb (mem_classPts_of_classPartner hp).1)
  · exact hold

theorem classInsNb_simple (h : ClassInsHyp ℓ B b D κ) {u v : Fin (D.m + (classInsPts b D κ).card)}
    {α β : Color} (h1 : classInsNb b D κ u α = some v) (h2 : classInsNb b D κ u β = some v) :
    α = β := by
  by_cases hw : classInsRef b D κ u ∈ weldPts n ∧ classInsRef b D κ v ∈ weldPts n
  · obtain ⟨i, i', rfl, rfl, hi⟩ := classInsNb_old_of_weld h h1 hw.1
    obtain ⟨j, j', hj, hj', hj2⟩ := classInsNb_old_of_weld h h2 hw.1
    rw [← Fin.castAdd_injective _ _ hj, ← Fin.castAdd_injective _ _ hj'] at hj2
    exact D.H.nb_simple _ _ _ _ hi hj2
  · exact l411a_color_eq_of_kappa (kappa_classInsNb_ne_zero h h1) (kappa_classInsNb_ne_zero h h2)
      hw

theorem classInsLab_inj (h : ClassInsHyp ℓ B b D κ) (u v : Fin (D.m + (classInsPts b D κ).card))
    (y : Pt n) (hu : classInsLab b D κ u = some y) (hv : classInsLab b D κ v = some y) :
    u = v := by
  unfold classInsLab at hu hv
  split_ifs at hu hv with h1 h2 h2
  · exact classInsRef_injective h.inj (h.hκ.2.1 _ _ y hu hv)
  · obtain ⟨i, rfl, hi⟩ := l411a_append_none_eq_some hv
    exact absurd hi (h.hκ.2.2 _ y i hu)
  · obtain ⟨i, rfl, hi⟩ := l411a_append_none_eq_some hu
    exact absurd hi (h.hκ.2.2 _ y i hv)
  · obtain ⟨i, rfl, hi⟩ := l411a_append_none_eq_some hu
    obtain ⟨i', rfl, hi'⟩ := l411a_append_none_eq_some hv
    rw [D.H.lab_inj i i' y hi hi']

theorem classInsNb_castAdd_of_not_mem {i : Fin D.m} (hi : D.ϕ₀ i ∉ classPts (n := n) b)
    (α : Color) :
    classInsNb b D κ (Fin.castAdd _ i) α = (D.H.nb i α).map (Fin.castAdd _) := by
  unfold classInsNb
  rw [ite_eq_right (fun h' => hi (by simpa only [classInsRef_castAdd] using h'.2)), Fin.append_left]

theorem classInsLab_castAdd_of_not_mem {i : Fin D.m} (hi : D.ϕ₀ i ∉ classPts (n := n) b) :
    classInsLab b D κ (Fin.castAdd _ i) = D.H.lab i := by
  unfold classInsLab
  rw [ite_eq_right (by simpa only [classInsRef_castAdd] using hi), Fin.append_left]

theorem classInsLab_of_mem {u : Fin (D.m + (classInsPts b D κ).card)}
    (hu : classInsRef b D κ u ∈ classPts (n := n) b) :
    classInsLab b D κ u = κ.2 (classInsRef b D κ u) := by
  unfold classInsLab
  rw [ite_eq_left hu]

theorem classInsRecorded (h : ClassInsHyp ℓ B b D κ) (u : Fin (D.m + (classInsPts b D κ).card)) :
    classInsLab b D κ u ≠ none ∨ ∃ α, classInsNb b D κ u α ≠ none := by
  rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · by_cases hi : D.ϕ₀ i ∈ classPts (n := n) b
    · rcases D.H.recorded i with hl | ⟨α, hα⟩
      · exact absurd (h.lab_eq_none hi) hl
      · obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hα
        refine Or.inr ⟨α, ?_⟩
        rw [classInsNb_castAdd h hi']
        exact Option.some_ne_none _
    · rcases D.H.recorded i with hl | ⟨α, hα⟩
      · exact Or.inl (by rwa [classInsLab_castAdd_of_not_mem hi])
      · refine Or.inr ⟨α, ?_⟩
        rw [classInsNb_castAdd_of_not_mem hi]
        simpa using hα
  · have hmem := classInsEmb_mem j
    rcases (Finset.mem_filter.mp hmem).2.1 with hl | ⟨y, hy⟩
    · refine Or.inl ?_
      rw [classInsLab_of_mem (classInsRef_natAdd_mem j), classInsRef_natAdd]
      exact hl
    · have hyS := (mem_classPts_of_classPartner hy).2
      obtain ⟨v, rfl⟩ := exists_classInsRef_eq (D := D) hyS
        (Or.inr ⟨_, classPartner_symm hy⟩)
      refine Or.inr ⟨classColor b, ?_⟩
      rw [(classInsNb_eq_some_iff h (v := v)).mpr (Or.inl ⟨rfl, by rwa [classInsRef_natAdd]⟩)]
      exact Option.some_ne_none _

end Nb

/-! ### Acyclicity of the enlarged forest -/

/-- The graph of the enlarged forest. -/
abbrev classInsGraph (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    SimpleGraph (Fin (D.m + (classInsPts b D κ).card)) :=
  SimpleGraph.fromRel fun u v => ∃ α, classInsNb b D κ u α = some v

/-- The depth of the structural vertex at a point (`0` if there is none). -/
def ptDepth (x : Pt n) : ℕ := ((ptVert x).map SVert.depth).getD 0

private theorem l411a_reach_closed {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hP : ∀ x y, P x → G.Adj x y → P y) {x y : V} (hxy : G.Reachable x y) (hx : P x) : P y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (hP _ _ hx h)

section Acyclic

variable {B : Finset (Pt n)} {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

theorem classInsGraph_adj_iff (h : ClassInsHyp ℓ B b D κ)
    {u v : Fin (D.m + (classInsPts b D κ).card)} :
    (classInsGraph b D κ).Adj u v ↔ ∃ α, classInsNb b D κ u α = some v := by
  constructor
  · rintro ⟨-, ⟨α, hα⟩ | ⟨α, hα⟩⟩
    · exact ⟨α, hα⟩
    · exact ⟨α, classInsNb_symm h hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨fun he => classInsNb_irrefl h u α (he ▸ hα), Or.inl ⟨α, hα⟩⟩

theorem classInsGraph_adj_castAdd (h : ClassInsHyp ℓ B b D κ) {i i' : Fin D.m}
    (hii : D.H.graph.Adj i i') :
    (classInsGraph b D κ).Adj (Fin.castAdd _ i) (Fin.castAdd _ i') := by
  obtain ⟨α, hα⟩ := (l411a_adj_iff_nb D.H).mp hii
  exact (classInsGraph_adj_iff h).mpr ⟨α, classInsNb_castAdd h hα⟩

/-- The neighbours of an old vertex placed outside `V_class(b)` are its old neighbours. -/
theorem classInsGraph_adj_castAdd_of_not_mem (h : ClassInsHyp ℓ B b D κ) {i : Fin D.m}
    (hi : D.ϕ₀ i ∉ classPts (n := n) b) {y : Fin (D.m + (classInsPts b D κ).card)}
    (hy : (classInsGraph b D κ).Adj (Fin.castAdd _ i) y) :
    ∃ i', y = Fin.castAdd _ i' ∧ D.H.graph.Adj i i' := by
  obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp hy
  rcases (classInsNb_eq_some_iff h).mp hα with ⟨-, hp⟩ | ⟨i₁, i', he, rfl, hii⟩
  · exact absurd (by simpa using (mem_classPts_of_classPartner hp).1) hi
  · rw [← Fin.castAdd_injective _ _ he] at hii
    exact ⟨i', rfl, (l411a_adj_iff_nb D.H).mpr ⟨α, hii⟩⟩

/-- **The welds of the enlarged forest are bridges**: removing an old weld `w₁ w₂` from `H`, the
side not containing the representative meets no chosen tree component, hence avoids `V_class(b)`,
so its vertices keep their old edges and it stays closed after the removal. -/
theorem classInsGraph_isBridge (h : ClassInsHyp ℓ B b D κ) {w₁ w₂ : Fin D.m}
    (hadj : D.H.graph.Adj w₁ w₂) (hw₁ : D.ϕ₀ w₁ ∈ weldPts n) (hw₂ : D.ϕ₀ w₂ ∈ weldPts n) :
    (classInsGraph b D κ).IsBridge s(Fin.castAdd _ w₁, Fin.castAdd _ w₂) := by
  set G₀ := D.H.graph.deleteEdges {s(w₁, w₂)} with hG₀
  have hbr₀ : ¬ G₀.Reachable w₁ w₂ :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp D.H.acyclic hadj
  obtain ⟨r, -, hruniq⟩ := D.reps_spec w₁
  -- the tree graph avoids the weld `w₁ w₂`
  have htree : treeGraph D.H D.ϕ₀ ≤ G₀ := by
    intro x y hxy
    rw [hG₀, SimpleGraph.deleteEdges_adj]
    refine ⟨?_, ?_⟩
    · obtain ⟨hne, ⟨α, hα, -⟩ | ⟨α, hα, -⟩⟩ := hxy
      · exact ⟨hne, Or.inl ⟨α, hα⟩⟩
      · exact ⟨hne, Or.inr ⟨α, hα⟩⟩
    · intro he
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      have hnw : ¬ (D.ϕ₀ x ∈ weldPts n ∧ D.ϕ₀ y ∈ weldPts n) := by
        obtain ⟨-, ⟨α, -, hw⟩ | ⟨α, -, hw⟩⟩ := hxy
        · exact hw
        · exact fun h' => hw ⟨h'.2, h'.1⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnw ⟨hw₁, hw₂⟩
      · exact hnw ⟨hw₂, hw₁⟩
  have hle : treeGraph D.H D.ϕ₀ ≤ D.H.graph := htree.trans (SimpleGraph.deleteEdges_le _)
  -- the side of `a` not containing the representative avoids `V_class(b)`
  have side : ∀ a, D.H.graph.Reachable w₁ a → ¬ G₀.Reachable a r →
      ∀ i, G₀.Reachable a i → D.ϕ₀ i ∉ classPts (n := n) b := by
    intro a hw₁a har i hai hi
    obtain ⟨r', hr', hir'⟩ := Finset.mem_biUnion.mp (strip_mem_treeAll h.hbB D h.hg hi)
    have hr'i : (treeGraph D.H D.ϕ₀).Reachable r' i := mem_treeComp_iff.mp hir'
    have hrr : r' = r := hruniq r' ⟨hr', hw₁a.trans
      ((hai.mono (SimpleGraph.deleteEdges_le _)).trans (hr'i.mono hle).symm)⟩
    subst hrr
    exact har (hai.trans (hr'i.mono htree).symm)
  -- that side stays closed in the enlarged forest without the weld
  have close : ∀ a, D.H.graph.Reachable w₁ a → ¬ G₀.Reachable a r →
      ∀ y, ((classInsGraph b D κ).deleteEdges {s(Fin.castAdd _ w₁, Fin.castAdd _ w₂)}).Reachable
        (Fin.castAdd _ a) y → ∃ i, y = Fin.castAdd _ i ∧ G₀.Reachable a i := by
    intro a hw₁a har y hy
    refine l411a_reach_closed (P := fun y => ∃ i, y = Fin.castAdd _ i ∧ G₀.Reachable a i) ?_ hy
      ⟨a, rfl, .refl _⟩
    rintro x z ⟨i, rfl, hai⟩ hxz
    rw [SimpleGraph.deleteEdges_adj] at hxz
    obtain ⟨i', rfl, hii'⟩ := classInsGraph_adj_castAdd_of_not_mem h (side a hw₁a har i hai) hxz.1
    refine ⟨i', rfl, hai.trans (SimpleGraph.Adj.reachable ?_)⟩
    rw [hG₀, SimpleGraph.deleteEdges_adj]
    refine ⟨hii', fun he => hxz.2 ?_⟩
    rw [Set.mem_singleton_iff] at he ⊢
    have := congrArg (Sym2.map (Fin.castAdd (classInsPts b D κ).card)) he
    simpa using this
  rw [SimpleGraph.isBridge_iff]
  have hcases : ¬ G₀.Reachable w₁ r ∨ ¬ G₀.Reachable w₂ r := by
    by_contra hc
    push Not at hc
    exact hbr₀ (hc.1.trans hc.2.symm)
  rcases hcases with h1 | h2
  · intro hreach
    obtain ⟨i, he, hi⟩ := close w₁ (.refl _) h1 _ hreach
    obtain rfl := Fin.castAdd_injective _ _ he
    exact hbr₀ hi
  · intro hreach
    obtain ⟨i, he, hi⟩ := close w₂ hadj.reachable h2 _ hreach.symm
    obtain rfl := Fin.castAdd_injective _ _ he
    exact hbr₀ hi.symm

/-- **The enlarged forest is acyclic** (`isAcyclic_of_depth`): its non-weld edges go one level up
the structural trees along the parent color of the deeper end, and its welds are bridges. -/
theorem classInsGraph_isAcyclic (h : ClassInsHyp ℓ B b D κ) : (classInsGraph b D κ).IsAcyclic := by
  refine isAcyclic_of_depth (classInsGraph b D κ)
    (fun u v => ¬ (classInsRef b D κ u ∈ weldPts n ∧ classInsRef b D κ v ∈ weldPts n))
    (fun u v huv hw => huv ⟨hw.2, hw.1⟩) ?_ (fun u => ptDepth (classInsRef b D κ u)) ?_ ?_
  · intro u v huv hw
    obtain ⟨hwu, hwv⟩ := not_not.mp hw
    obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp huv
    obtain ⟨i, i', rfl, rfl, hii⟩ := classInsNb_old_of_weld h hα hwu
    rw [classInsRef_castAdd] at hwu hwv
    exact classInsGraph_isBridge h ((l411a_adj_iff_nb D.H).mpr ⟨α, hii⟩) hwu hwv
  · intro u v huv hP
    obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp huv
    obtain ⟨vx, vy, hx, hy, hd⟩ := depth_of_kappa_ne_zero (kappa_classInsNb_ne_zero h hα) hP
    simp only [ptDepth, hx, hy, Option.map_some, Option.getD_some]
    rcases hd with ⟨hd, -⟩ | ⟨hd, -⟩ <;> omega
  · intro u v w huv hPv huw hPw hv hw
    obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp huv
    obtain ⟨β, hβ⟩ := (classInsGraph_adj_iff h).mp huw
    obtain ⟨vx, vy, hx, hy, hd⟩ := depth_of_kappa_ne_zero (kappa_classInsNb_ne_zero h hα) hPv
    obtain ⟨vx', vz, hx', hz, hd'⟩ := depth_of_kappa_ne_zero (kappa_classInsNb_ne_zero h hβ) hPw
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    simp only [ptDepth, hx, hy, hz, Option.map_some, Option.getD_some] at hv hw
    have hαc : vx.parentColor = α := by
      rcases hd with ⟨-, hc⟩ | ⟨hd, -⟩
      · exact hc
      · omega
    have hβc : vx.parentColor = β := by
      rcases hd' with ⟨-, hc⟩ | ⟨hd', -⟩
      · exact hc
      · omega
    obtain rfl : α = β := hαc.symm.trans hβc
    exact Option.some.inj (hα.symm.trans hβ)

/-- **The enlarged forest** `H⁺` [WT26, proof of Lemma 4.11]: the old forest (on `Fin.castAdd`),
one new vertex at each recorded point of `V_class(b)` not occupied by `ϕ₀`, the edges of the
records of the class register of `κ` and the labels of `κ`. -/
def classInsForest (h : ClassInsHyp ℓ B b D κ) : AbsForest n (D.m + (classInsPts b D κ).card) where
  nb := classInsNb b D κ
  nb_symm _ _ _ huv := classInsNb_symm h huv
  nb_irrefl := classInsNb_irrefl h
  nb_simple _ _ _ _ h1 h2 := classInsNb_simple h h1 h2
  acyclic := classInsGraph_isAcyclic h
  lab := classInsLab b D κ
  lab_inj := classInsLab_inj h
  recorded := classInsRecorded h

end Acyclic

/-! ### The enlarged description -/

/-- The vertices of the enlarged forest that may serve as representatives: the new vertices and
the old vertices of the chosen tree components of `D`. -/
def classInsTreeP (D : Desc n) (k : ℕ) (v : Fin (D.m + k)) : Prop :=
  ∀ i, v = Fin.castAdd k i → i ∈ descTreeAll D

/-- A representative of an old vertex (the one of its component). -/
private def l411a_rep (D : Desc n) (i : Fin D.m) : Fin D.m := (D.reps_spec i).exists.choose

private theorem l411a_rep_spec (D : Desc n) (i : Fin D.m) :
    l411a_rep D i ∈ D.reps ∧ D.H.graph.Reachable i (l411a_rep D i) :=
  (D.reps_spec i).exists.choose_spec

private theorem l411a_rep_eq {D : Desc n} {i r : Fin D.m} (hr : r ∈ D.reps)
    (hir : D.H.graph.Reachable i r) : r = l411a_rep D i :=
  (D.reps_spec i).unique ⟨hr, hir⟩ (l411a_rep_spec D i)

private theorem l411a_treeGraph_le {m : ℕ} (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ H.graph := by
  rintro u v ⟨hne, ⟨α, hα, -⟩ | ⟨α, hα, -⟩⟩
  · exact ⟨hne, Or.inl ⟨α, hα⟩⟩
  · exact ⟨hne, Or.inr ⟨α, hα⟩⟩

theorem classInsTreeP_castAdd {D : Desc n} {k : ℕ} {i : Fin D.m} :
    classInsTreeP D k (Fin.castAdd k i) ↔ i ∈ descTreeAll D :=
  ⟨fun hp => hp i rfl, fun hi _ he => Fin.castAdd_injective _ _ he ▸ hi⟩

theorem classInsTreeP_natAdd {D : Desc n} {k : ℕ} (j : Fin k) :
    classInsTreeP D k (Fin.natAdd D.m j) :=
  fun i he => absurd he.symm (l411a_castAdd_ne_natAdd i j)

section Desc

variable {B : Finset (Pt n)} {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

theorem classInsTreeP_of_mem (h : ClassInsHyp ℓ B b D κ)
    {y : Fin (D.m + (classInsPts b D κ).card)} (hy : classInsRef b D κ y ∈ classPts (n := n) b) :
    classInsTreeP D _ y := by
  rintro i rfl
  rw [classInsRef_castAdd] at hy
  exact strip_mem_treeAll h.hbB D h.hg hy

theorem exists_reach_classInsTreeP (h : ClassInsHyp ℓ B b D κ)
    (v : Fin (D.m + (classInsPts b D κ).card)) :
    ∃ w, (classInsForest h).graph.Reachable v w ∧ classInsTreeP D _ w := by
  rcases l411a_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨r, ⟨hr, hir⟩, -⟩ := D.reps_spec i
    refine ⟨Fin.castAdd _ r, ?_, classInsTreeP_castAdd.mpr
      (Finset.mem_biUnion.mpr ⟨r, hr, mem_treeComp_self _ _ _⟩)⟩
    exact hir.map ⟨Fin.castAdd _, fun h' => classInsGraph_adj_castAdd h h'⟩
  · exact ⟨_, .refl _, classInsTreeP_natAdd j⟩

/-- **The enlarged description** `D⁺` [WT26, proof of Lemma 4.11]: the enlarged forest, the least
new vertex or old vertex of a chosen tree component of `D` in each connected component as
representatives, and the enlarged reference assignment. -/
def classInsDesc (h : ClassInsHyp ℓ B b D κ) : Desc n where
  m := D.m + (classInsPts b D κ).card
  H := classInsForest h
  reps := minReps (classInsForest h).graph (classInsTreeP D _)
  reps_spec := reps_spec_of_min _ _ (exists_reach_classInsTreeP h)
  ϕ₀ := classInsRef b D κ

/-- The edges of the enlarged forest: new edges join points of `V_class(b)`, old edges join old
vertices. -/
theorem classInsGraph_adj_cases (h : ClassInsHyp ℓ B b D κ)
    {x y : Fin (D.m + (classInsPts b D κ).card)} (hxy : (classInsGraph b D κ).Adj x y) :
    (classInsRef b D κ x ∈ classPts (n := n) b ∧ classInsRef b D κ y ∈ classPts (n := n) b) ∨
      ∃ i i', x = Fin.castAdd _ i ∧ y = Fin.castAdd _ i' ∧ ∃ α, D.H.nb i α = some i' := by
  obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp hxy
  rcases (classInsNb_eq_some_iff h).mp hα with ⟨-, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
  · exact Or.inl (mem_classPts_of_classPartner hp)
  · exact Or.inr ⟨i, i', rfl, rfl, α, hii⟩

theorem classInsTree_adj_castAdd (h : ClassInsHyp ℓ B b D κ) {i i' : Fin D.m}
    (hii : (treeGraph D.H D.ϕ₀).Adj i i') :
    (treeGraph (classInsForest h) (classInsRef b D κ)).Adj (Fin.castAdd _ i)
      (Fin.castAdd _ i') := by
  obtain ⟨hne, ⟨α, hα, hw⟩ | ⟨α, hα, hw⟩⟩ := hii
  · exact ⟨fun he => hne (Fin.castAdd_injective _ _ he),
      Or.inl ⟨α, classInsNb_castAdd h hα, by simpa only [classInsRef_castAdd] using hw⟩⟩
  · exact ⟨fun he => hne (Fin.castAdd_injective _ _ he),
      Or.inr ⟨α, classInsNb_castAdd h hα, by simpa only [classInsRef_castAdd] using hw⟩⟩

theorem classInsTree_adj_of_adj (h : ClassInsHyp ℓ B b D κ)
    {x y : Fin (D.m + (classInsPts b D κ).card)} (hxy : (classInsGraph b D κ).Adj x y)
    (hx : classInsRef b D κ x ∉ weldPts n) :
    (treeGraph (classInsForest h) (classInsRef b D κ)).Adj x y := by
  obtain ⟨α, hα⟩ := (classInsGraph_adj_iff h).mp hxy
  exact ⟨hxy.ne, Or.inl ⟨α, hα, fun hw => hx hw.1⟩⟩

/-- Tree-graph edges of the enlarged forest: between points of `V_class(b)`, or old tree-graph
edges. -/
theorem classInsTree_adj_cases (h : ClassInsHyp ℓ B b D κ)
    {x y : Fin (D.m + (classInsPts b D κ).card)}
    (hxy : (treeGraph (classInsForest h) (classInsRef b D κ)).Adj x y) :
    (classInsRef b D κ x ∈ classPts (n := n) b ∧ classInsRef b D κ y ∈ classPts (n := n) b) ∨
      ∃ i i', x = Fin.castAdd _ i ∧ y = Fin.castAdd _ i' ∧ (treeGraph D.H D.ϕ₀).Adj i i' := by
  have key : ∀ x y α, classInsNb b D κ x α = some y →
      ¬ (classInsRef b D κ x ∈ weldPts n ∧ classInsRef b D κ y ∈ weldPts n) →
      (classInsRef b D κ x ∈ classPts (n := n) b ∧ classInsRef b D κ y ∈ classPts (n := n) b) ∨
        ∃ i i', x = Fin.castAdd _ i ∧ y = Fin.castAdd _ i' ∧ (treeGraph D.H D.ϕ₀).Adj i i' := by
    intro x y α hα hw
    rcases (classInsNb_eq_some_iff h).mp hα with ⟨-, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
    · exact Or.inl (mem_classPts_of_classPartner hp)
    · refine Or.inr ⟨i, i', rfl, rfl, fun he => D.H.nb_irrefl i α (he ▸ hii), Or.inl ⟨α, hii, ?_⟩⟩
      simpa only [classInsRef_castAdd] using hw
  obtain ⟨-, ⟨α, hα, hw⟩ | ⟨α, hα, hw⟩⟩ := hxy
  · exact key x y α hα hw
  · rcases key y x α hα hw with ⟨h1, h2⟩ | ⟨i, i', rfl, rfl, hii⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨i', i, rfl, rfl, hii.symm⟩

/-- **The chosen tree components of the enlarged description** are the new vertices and the old
vertices of the chosen tree components of `D`.

(`⊆`) the tree graph of `D⁺` stays in this set (new edges join points of `V_class(b)`, which lie in
chosen tree components; old tree edges stay in the old tree components). (`⊇`) sending each old
vertex to the representative of its component and each new vertex to itself, every edge of `D⁺`
joins tree-graph-connected images, and each vertex of the set is tree-graph-connected to its
image. -/
theorem mem_descTreeAll_classInsDesc (h : ClassInsHyp ℓ B b D κ)
    (v : Fin (D.m + (classInsPts b D κ).card)) :
    v ∈ descTreeAll (classInsDesc h) ↔ classInsTreeP D _ v := by
  constructor
  · intro hv
    obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hv
    have hrP : classInsTreeP D _ r := (mem_minReps_iff.mp hr).1
    refine l411a_reach_closed (G := treeGraph (classInsForest h) (classInsRef b D κ)) ?_
      (mem_treeComp_iff.mp hvr) hrP
    intro x y hx hxy
    rcases classInsTree_adj_cases h hxy with ⟨-, hy⟩ | ⟨i, i', rfl, rfl, hii⟩
    · exact classInsTreeP_of_mem h hy
    · obtain ⟨r₀, hr₀, hi⟩ := Finset.mem_biUnion.mp (classInsTreeP_castAdd.mp hx)
      exact classInsTreeP_castAdd.mpr (Finset.mem_biUnion.mpr ⟨r₀, hr₀,
        mem_treeComp_iff.mpr ((mem_treeComp_iff.mp hi).trans hii.reachable)⟩)
  · intro hv
    set TR := (treeGraph (classInsForest h) (classInsRef b D κ)).Reachable with hTR
    let σ : Fin (D.m + (classInsPts b D κ).card) → Fin (D.m + (classInsPts b D κ).card) :=
      Fin.append (fun i => Fin.castAdd _ (l411a_rep D i)) (fun j => Fin.natAdd _ j)
    have hσB : ∀ x, classInsTreeP D _ x → TR x (σ x) := by
      intro x hx
      rcases l411a_cases x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [σ, Fin.append_left]
        obtain ⟨r₀, hr₀, hi⟩ := Finset.mem_biUnion.mp (classInsTreeP_castAdd.mp hx)
        have hT := mem_treeComp_iff.mp hi
        rw [← l411a_rep_eq hr₀ (hT.mono (l411a_treeGraph_le _ _)).symm]
        exact (hT.map ⟨Fin.castAdd _, fun h' => classInsTree_adj_castAdd h h'⟩).symm
      · simp only [σ, Fin.append_right]
        exact .refl _
    have hσA : ∀ x y, (classInsGraph b D κ).Adj x y → TR (σ x) (σ y) := by
      intro x y hxy
      rcases classInsGraph_adj_cases h hxy with ⟨hx, hy⟩ | ⟨i, i', rfl, rfl, α, hii⟩
      · have hxw : classInsRef b D κ x ∉ weldPts n := Finset.disjoint_left.mp h.hb hx
        exact ((hσB x (classInsTreeP_of_mem h hx)).symm.trans
          (classInsTree_adj_of_adj h hxy hxw).reachable).trans (hσB y (classInsTreeP_of_mem h hy))
      · simp only [σ, Fin.append_left]
        have hadj : D.H.graph.Adj i i' := (l411a_adj_iff_nb D.H).mpr ⟨α, hii⟩
        rw [l411a_rep_eq (l411a_rep_spec D i').1 (hadj.reachable.trans (l411a_rep_spec D i').2)]
    obtain ⟨r, ⟨hr, hvr⟩, -⟩ := (classInsDesc h).reps_spec v
    have hrP : classInsTreeP D _ r := (mem_minReps_iff.mp hr).1
    have hσ : TR (σ r) (σ v) := by
      refine l411a_reach_closed (G := classInsGraph b D κ) (P := fun y => TR (σ r) (σ y)) ?_
        hvr.symm (.refl _)
      intro y z hy hyz
      exact hy.trans (hσA y z hyz)
    exact Finset.mem_biUnion.mpr ⟨r, hr, mem_treeComp_iff.mpr
      (((hσB r hrP).trans hσ).trans (hσB v hv).symm)⟩

theorem castAdd_mem_descTreeAll_classInsDesc (h : ClassInsHyp ℓ B b D κ) (i : Fin D.m) :
    Fin.castAdd _ i ∈ descTreeAll (classInsDesc h) ↔ i ∈ descTreeAll D := by
  rw [mem_descTreeAll_classInsDesc, classInsTreeP_castAdd]

theorem natAdd_mem_descFixAll_classInsDesc (h : ClassInsHyp ℓ B b D κ)
    (j : Fin (classInsPts b D κ).card) :
    Fin.natAdd _ j ∈ descFixAll (classInsDesc h) :=
  treeAll_subset_fixAll _ ((mem_descTreeAll_classInsDesc h _).mpr (classInsTreeP_natAdd j))

/-- **The fixed sets of the enlarged description** contain the new vertices, and their old
vertices are those of the fixed sets of `D`. -/
theorem castAdd_mem_descFixAll_classInsDesc (h : ClassInsHyp ℓ B b D κ) (i : Fin D.m) :
    Fin.castAdd _ i ∈ descFixAll (classInsDesc h) ↔ i ∈ descFixAll D := by
  constructor
  · intro hi
    obtain ⟨r, hr, hir⟩ := Finset.mem_biUnion.mp hi
    rcases mem_fixSet_iff.mp hir with hit | ⟨w, hw, hwi⟩
    · exact treeAll_subset_fixAll D ((castAdd_mem_descTreeAll_classInsDesc h i).mp
        (Finset.mem_biUnion.mpr ⟨r, hr, hit⟩))
    · have hwP : classInsTreeP D _ w :=
        (mem_descTreeAll_classInsDesc h w).mp (Finset.mem_biUnion.mpr ⟨r, hr, hw⟩)
      rcases classInsGraph_adj_cases h hwi with ⟨-, hiS⟩ | ⟨i₀, i', rfl, he, α, hii⟩
      · exact treeAll_subset_fixAll D (classInsTreeP_castAdd.mp (classInsTreeP_of_mem h hiS))
      · obtain rfl := Fin.castAdd_injective _ _ he
        obtain ⟨r₀, hr₀, hi₀⟩ := Finset.mem_biUnion.mp (classInsTreeP_castAdd.mp hwP)
        exact Finset.mem_biUnion.mpr ⟨r₀, hr₀, mem_fixSet_iff.mpr
          (Or.inr ⟨i₀, hi₀, (l411a_adj_iff_nb D.H).mpr ⟨α, hii⟩⟩)⟩
  · intro hi
    obtain ⟨r₀, hr₀, hir⟩ := Finset.mem_biUnion.mp hi
    rcases mem_fixSet_iff.mp hir with hit | ⟨w, hw, hwi⟩
    · exact treeAll_subset_fixAll _ ((castAdd_mem_descTreeAll_classInsDesc h i).mpr
        (Finset.mem_biUnion.mpr ⟨r₀, hr₀, hit⟩))
    · obtain ⟨r, hr, hwr⟩ := Finset.mem_biUnion.mp ((castAdd_mem_descTreeAll_classInsDesc h w).mpr
        (Finset.mem_biUnion.mpr ⟨r₀, hr₀, hw⟩))
      exact Finset.mem_biUnion.mpr ⟨r, hr, mem_fixSet_iff.mpr
        (Or.inr ⟨_, hwr, classInsGraph_adj_castAdd h hwi⟩)⟩

end Desc

/-! ### The enlarged description: weights -/

private theorem l411a_lookup_eq {N : ℕ} {A : Database N} {x : Fin N} {o : Option (Fin N)}
    (h : ∀ y, (x, y) ∈ A.edges ↔ o = some y) : A.lookup x = o := by
  cases o with
  | none =>
    rw [Database.lookup_eq_none, Database.mem_domain]
    rintro ⟨y, hy⟩
    exact absurd ((h y).mp hy) (by simp)
  | some y =>
    rw [Database.lookup_eq_some]
    exact (h y).mpr rfl

private theorem l411a_refWeight_nonneg {m : ℕ} (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

/-- The assignment of the enlarged description extending an assignment of `D` by the new
places. -/
def classInsExt (b : EdgeClass ℓ) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) (ϕ : Fin D.m → Pt n) :
    Fin (D.m + (classInsPts b D κ).card) → Pt n :=
  Fin.append ϕ (classInsEmb b D κ)

section Corr

variable {B : Finset (Pt n)} {b : EdgeClass ℓ} {D : Desc n}
  {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))}

@[simp] theorem classInsExt_castAdd (ϕ : Fin D.m → Pt n) (i : Fin D.m) :
    classInsExt b D κ ϕ (Fin.castAdd _ i) = ϕ i :=
  Fin.append_left _ _ i

@[simp] theorem classInsExt_natAdd (ϕ : Fin D.m → Pt n) (j : Fin (classInsPts b D κ).card) :
    classInsExt b D κ ϕ (Fin.natAdd _ j) = classInsEmb b D κ j :=
  Fin.append_right _ _ j

theorem classInsExt_comp (ϕ : Fin D.m → Pt n) : classInsExt b D κ ϕ ∘ Fin.castAdd _ = ϕ :=
  funext fun i => Fin.append_left _ _ i

/-- The kernel factors of the new edges (the edges of the class color at `V_class(b)`). -/
def classInsFactor (h : ClassInsHyp ℓ B b D κ) (ψ : Fin (D.m + (classInsPts b D κ).card) → Pt n) :
    ℝ :=
  ∏ q ∈ (classInsForest h).edges.filter
      (fun q => q.2.1 = classColor b ∧ classInsRef b D κ q.1 ∈ classPts (n := n) b),
    kappa ℓ q.2.1 (ψ q.1) (ψ q.2.2)

/-- **The reference weight of the enlarged forest**: the weight of the old forest times the kernel
factors of the new edges. -/
theorem refWeight_classInsForest (h : ClassInsHyp ℓ B b D κ)
    (ψ : Fin (D.m + (classInsPts b D κ).card) → Pt n) :
    refWeight ℓ (classInsForest h) ψ =
      refWeight ℓ D.H (ψ ∘ Fin.castAdd _) * classInsFactor h ψ := by
  unfold refWeight classInsFactor
  rw [← Finset.prod_filter_mul_prod_filter_not (classInsForest h).edges
    (fun q => q.2.1 = classColor b ∧ classInsRef b D κ q.1 ∈ classPts (n := n) b), mul_comm]
  congr 1
  refine (Finset.prod_bij (fun q _ => (Fin.castAdd _ q.1, q.2.1, Fin.castAdd _ q.2.2))
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨i, α, i'⟩ hq
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨⟨classInsNb_castAdd h hq.1, hq.2⟩, ?_⟩
    rintro ⟨rfl, hc⟩
    rw [classInsRef_castAdd] at hc
    exact absurd hq.1 (by rw [h.nb_eq_none hc]; simp)
  · rintro ⟨i, α, i'⟩ - ⟨j, β, j'⟩ - he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl, h3⟩ := he
    rw [Fin.castAdd_injective _ _ h1, Fin.castAdd_injective _ _ h3]
  · rintro ⟨u, α, v⟩ hq
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨⟨huv, hlt⟩, hnew⟩ := hq
    rcases (classInsNb_eq_some_iff h).mp huv with ⟨hα, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
    · exact absurd ⟨hα, (mem_classPts_of_classPartner hp).1⟩ hnew
    · refine ⟨(i, α, i'), ?_, rfl⟩
      simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hii, hlt⟩
  · intro q _
    rfl

theorem classInsFactor_nonneg (h : ClassInsHyp ℓ B b D κ)
    (ψ : Fin (D.m + (classInsPts b D κ).card) → Pt n) : 0 ≤ classInsFactor h ψ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

/-- The factor of the new edges only depends on the assignment at the vertices placed in
`V_class(b)`. -/
theorem classInsFactor_congr (h : ClassInsHyp ℓ B b D κ)
    {ψ ψ' : Fin (D.m + (classInsPts b D κ).card) → Pt n}
    (hψ : ∀ u, classInsRef b D κ u ∈ classPts (n := n) b → ψ u = ψ' u) :
    classInsFactor h ψ = classInsFactor h ψ' := by
  refine Finset.prod_congr rfl fun q hq => ?_
  simp only [Finset.mem_filter, AbsForest.edges, Finset.mem_univ, true_and] at hq
  obtain ⟨⟨hq1, -⟩, hα, hS⟩ := hq
  have hS' : classInsRef b D κ q.2.2 ∈ classPts (n := n) b := by
    rcases (classInsNb_eq_some_iff h).mp hq1 with ⟨-, hp⟩ | ⟨i, i', he, -, hii⟩
    · exact (mem_classPts_of_classPartner hp).2
    · rw [he, classInsRef_castAdd] at hS
      rw [hα, h.nb_eq_none hS] at hii
      exact absurd hii (by simp)
  rw [hψ _ hS, hψ _ hS']

theorem classInsFactor_pos (h : ClassInsHyp ℓ B b D κ) :
    0 < classInsFactor h (classInsRef b D κ) := by
  refine Finset.prod_pos fun q hq => ?_
  simp only [Finset.mem_filter, AbsForest.edges, Finset.mem_univ, true_and] at hq
  exact lt_of_le_of_ne (kappa_nonneg _ _ _) (kappa_classInsNb_ne_zero h hq.1.1).symm

/-! ### The enlarged description: correspondence of good assignments -/

/-- A good assignment of `D` agrees with the reference assignment at the vertices placed in
`V_class(b)`. -/
theorem classInsExt_eq_of_mem (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) {u : Fin (D.m + (classInsPts b D κ).card)}
    (hu : classInsRef b D κ u ∈ classPts (n := n) b) :
    classInsExt b D κ ϕ u = classInsRef b D κ u := by
  rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [classInsRef_castAdd] at hu ⊢
    rw [classInsExt_castAdd]
    exact strip_eq_of_mem_fixAll D hϕ (treeAll_subset_fixAll D (strip_mem_treeAll h.hbB D h.hg hu))
  · rw [classInsExt_natAdd, classInsRef_natAdd]

theorem classInsExt_mem_iff (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (u : Fin (D.m + (classInsPts b D κ).card)) :
    classInsExt b D κ ϕ u ∈ classPts (n := n) b ↔ classInsRef b D κ u ∈ classPts (n := n) b := by
  rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [classInsExt_castAdd, classInsRef_castAdd]
    exact strip_mem_classPts_iff h.hbB D h.hg hϕ i
  · rw [classInsExt_natAdd, classInsRef_natAdd]

theorem classInsExt_ne (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ)
    (i : Fin D.m) (j : Fin (classInsPts b D κ).card) : ϕ i ≠ classInsEmb b D κ j := by
  intro he
  have hS : ϕ i ∈ classPts (n := n) b := he ▸ classInsEmb_mem_classPts j
  have h0 := classInsExt_eq_of_mem h hϕ (u := Fin.castAdd _ i)
    (by rw [classInsRef_castAdd]; exact (strip_mem_classPts_iff h.hbB D h.hg hϕ i).mp hS)
  rw [classInsExt_castAdd, classInsRef_castAdd] at h0
  exact classInsEmb_ne j i (h0 ▸ he)

/-- Good assignments of `D` extend (by the new places) to good assignments of `D⁺`. -/
theorem goodAsg_classInsExt (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) : GoodAsg ℓ B (classInsDesc h) (classInsExt b D κ ϕ) := by
  obtain ⟨hw, hinj, heq, hav⟩ := goodAsg_iff_eqOn.mp hϕ
  refine goodAsg_iff_eqOn.mpr ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · change 0 < refWeight ℓ (classInsForest h) (classInsExt b D κ ϕ)
    rw [refWeight_classInsForest h, classInsExt_comp,
      classInsFactor_congr h (fun u hu => classInsExt_eq_of_mem h hϕ hu)]
    exact mul_pos hw (classInsFactor_pos h)
  · intro u v huv
    rcases l411a_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases l411a_cases v with ⟨i', rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [classInsExt_castAdd, classInsExt_natAdd] at huv
    · rw [hinj huv]
    · exact absurd huv (classInsExt_ne h hϕ i j')
    · exact absurd huv.symm (classInsExt_ne h hϕ i' j)
    · rw [classInsEmb_injective huv]
  · rcases l411a_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · change classInsExt b D κ ϕ (Fin.castAdd _ i) = classInsRef b D κ (Fin.castAdd _ i)
      rw [classInsExt_castAdd, classInsRef_castAdd]
      exact heq i ((castAdd_mem_descFixAll_classInsDesc h i).mp hv)
    · change classInsExt b D κ ϕ (Fin.natAdd _ j) = classInsRef b D κ (Fin.natAdd _ j)
      rw [classInsExt_natAdd, classInsRef_natAdd]
  · rcases l411a_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [classInsExt_castAdd]
      exact hav i fun hi => hv ((castAdd_mem_descTreeAll_classInsDesc h i).mpr hi)
    · exact absurd ((mem_descTreeAll_classInsDesc h _).mpr (classInsTreeP_natAdd j)) hv

/-- Good assignments of `D⁺` restrict to good assignments of `D`. -/
theorem goodAsg_classInsRestr (h : ClassInsHyp ℓ B b D κ)
    {ϕ' : Fin (D.m + (classInsPts b D κ).card) → Pt n}
    (hϕ' : GoodAsg ℓ B (classInsDesc h) ϕ') : GoodAsg ℓ B D (ϕ' ∘ Fin.castAdd _) := by
  obtain ⟨hw, hinj, heq, hav⟩ := goodAsg_iff_eqOn.mp hϕ'
  refine goodAsg_iff_eqOn.mpr ⟨?_, hinj.comp (Fin.castAdd_injective _ _), fun i hi => ?_,
    fun i hi => ?_⟩
  · change 0 < refWeight ℓ (classInsForest h) ϕ' at hw
    rw [refWeight_classInsForest h] at hw
    exact pos_of_mul_pos_left hw (classInsFactor_nonneg h ϕ')
  · exact (heq _ ((castAdd_mem_descFixAll_classInsDesc h i).mpr hi)).trans (classInsRef_castAdd i)
  · exact hav _ fun h' => hi ((castAdd_mem_descTreeAll_classInsDesc h i).mp h')

theorem classInsExt_restr (h : ClassInsHyp ℓ B b D κ)
    {ϕ' : Fin (D.m + (classInsPts b D κ).card) → Pt n}
    (hϕ' : GoodAsg ℓ B (classInsDesc h) ϕ') : classInsExt b D κ (ϕ' ∘ Fin.castAdd _) = ϕ' := by
  funext v
  rcases l411a_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [classInsExt_castAdd]
    rfl
  · rw [classInsExt_natAdd]
    exact (((goodAsg_iff_eqOn.mp hϕ').2.2.1 _ (natAdd_mem_descFixAll_classInsDesc h j)).trans
      (classInsRef_natAdd j)).symm

/-- The reference probabilities of `D⁺` are a constant multiple of those of `D` (the new edge
factors are pinned). -/
theorem refDist_classInsDesc (h : ClassInsHyp ℓ B b D κ) : ∃ c : ℝ, 0 < c ∧ ∀ ϕ,
    GoodAsg ℓ B D ϕ →
      refDist ℓ (classInsForest h) (classInsExt b D κ ϕ) = c * refDist ℓ D.H ϕ := by
  have hK := classInsFactor_pos h
  have hZ : 0 < ∑ ψ, refWeight ℓ D.H ψ := lt_of_lt_of_le h.hg.1
    (Finset.single_le_sum (fun ψ _ => l411a_refWeight_nonneg D.H ψ) (Finset.mem_univ _))
  have h' : 0 < refWeight ℓ (classInsForest h) (classInsExt b D κ D.ϕ₀) :=
    (goodAsg_classInsExt h h.hg).1
  have hZ' : 0 < ∑ ψ, refWeight ℓ (classInsForest h) ψ :=
    lt_of_lt_of_le h'
      (Finset.single_le_sum (fun ψ _ => l411a_refWeight_nonneg _ ψ) (Finset.mem_univ _))
  refine ⟨classInsFactor h (classInsRef b D κ) * (∑ ψ, refWeight ℓ D.H ψ) /
    ∑ ψ, refWeight ℓ (classInsForest h) ψ, by positivity, fun ϕ hϕ => ?_⟩
  unfold refDist
  rw [refWeight_classInsForest h, classInsExt_comp,
    classInsFactor_congr h (fun u hu => classInsExt_eq_of_mem h hϕ hu)]
  field_simp

/-! ### The enlarged description: databases -/

/-- **The database of an extended good assignment** has class-local part `κ` and the rest of the
database of the assignment. -/
theorem isDbOf_classInsExt (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I)
    (hJ : IsDbOf (classInsForest h) (classInsExt b D κ ϕ) J) :
    classContent b J = κ ∧ SameOut b I J := by
  have hC : J (some b) = κ.1 := by
    apply Database.ext
    rw [hJ.2 b]
    ext ⟨e, f⟩
    rw [mem_edgeRecs_iff]
    constructor
    · rintro ⟨u, v, α, huv, hu, hv⟩
      have hα : classColor b = α := classColor_of_slot hu
      subst hα
      have hu' := (classInsExt_mem_iff h hϕ u).mp (mem_classPts_of_slot hu)
      have hv' := (classInsExt_mem_iff h hϕ v).mp (mem_classPts_of_slot hv)
      rw [classInsExt_eq_of_mem h hϕ hu'] at hu
      rw [classInsExt_eq_of_mem h hϕ hv'] at hv
      rcases (classInsNb_eq_some_iff h).mp huv with
        ⟨-, e', f', hef, ⟨h1, h2⟩ | ⟨h1, -⟩⟩ | ⟨i, i', rfl, -, hii⟩
      · obtain ⟨-, rfl⟩ := l411a_slot_eq hu h1
        obtain ⟨-, rfl⟩ := l411a_slot_eq hv h2
        exact hef
      · exact absurd (l411a_slot_eq hu h1).1 (by decide)
      · rw [classInsRef_castAdd] at hu'
        rw [h.nb_eq_none hu'] at hii
        exact absurd hii (by simp)
    · intro hef
      obtain ⟨x, hx⟩ := exists_slot h.hℓ b false e
      obtain ⟨y, hy⟩ := exists_slot h.hℓ b true f
      have hxy : classPartner b κ.1 x y := ⟨e, f, hef, Or.inl ⟨hx, hy⟩⟩
      obtain ⟨hxS, hyS⟩ := mem_classPts_of_classPartner hxy
      obtain ⟨u, rfl⟩ := exists_classInsRef_eq (D := D) hxS (Or.inr ⟨_, hxy⟩)
      obtain ⟨v, rfl⟩ := exists_classInsRef_eq (D := D) hyS (Or.inr ⟨_, classPartner_symm hxy⟩)
      refine ⟨u, v, classColor b, (classInsNb_eq_some_iff h).mpr (Or.inl ⟨rfl, hxy⟩), ?_, ?_⟩
      · rw [classInsExt_eq_of_mem h hϕ hxS]
        exact hx
      · rw [classInsExt_eq_of_mem h hϕ hyS]
        exact hy
  have hL : ∀ x ∈ classPts (n := n) b, (J none).lookup x = κ.2 x := by
    intro x hx
    refine l411a_lookup_eq fun y => ?_
    rw [hJ.1, mem_labRecs_iff]
    constructor
    · rintro ⟨u, rfl, hu⟩
      have hu' := (classInsExt_mem_iff h hϕ u).mp hx
      rw [classInsExt_eq_of_mem h hϕ hu']
      change classInsLab b D κ u = some y at hu
      rwa [classInsLab_of_mem hu'] at hu
    · intro hy
      obtain ⟨u, rfl⟩ := exists_classInsRef_eq (D := D) hx (Or.inl (by rw [hy]; simp))
      refine ⟨u, classInsExt_eq_of_mem h hϕ hx, ?_⟩
      change classInsLab b D κ u = some y
      rwa [classInsLab_of_mem hx]
  refine ⟨Prod.ext hC (funext fun x => ?_), fun c hc => ?_, fun x hx => ?_⟩
  · change (if x ∈ classPts (n := n) b then (J none).lookup x else none) = κ.2 x
    split_ifs with hx
    · exact hL x hx
    · by_contra hne
      exact hx (h.hκ.1 x (Ne.symm hne))
  · apply Database.ext
    rw [hI.2 c, hJ.2 c]
    ext ⟨e, f⟩
    rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
    constructor
    · rintro ⟨i, i', α, hii, hi, hi'⟩
      exact ⟨_, _, α, classInsNb_castAdd h hii, by rwa [classInsExt_castAdd],
        by rwa [classInsExt_castAdd]⟩
    · rintro ⟨u, v, α, huv, hu, hv⟩
      rcases (classInsNb_eq_some_iff h).mp huv with ⟨rfl, hp⟩ | ⟨i, i', rfl, rfl, hii⟩
      · have hS := (classInsExt_mem_iff h hϕ u).mpr (mem_classPts_of_classPartner hp).1
        obtain ⟨d, j, hs⟩ := exists_slot_of_mem_classPts h.hℓ hS
        exact absurd (Sigma.mk.inj_iff.mp (Option.some.inj (hu.symm.trans hs))).1 hc
      · rw [classInsExt_castAdd] at hu hv
        exact ⟨i, i', α, hii, hu, hv⟩
  · refine l411a_lookup_eq fun y => ?_
    rw [Database.lookup_eq_some, hI.1, hJ.1, mem_labRecs_iff, mem_labRecs_iff]
    constructor
    · rintro ⟨i, rfl, hi⟩
      have hi0 : D.ϕ₀ i ∉ classPts (n := n) b := fun h' =>
        hx ((strip_mem_classPts_iff h.hbB D h.hg hϕ i).mpr h')
      exact ⟨Fin.castAdd _ i, classInsExt_castAdd ϕ i,
        (classInsLab_castAdd_of_not_mem hi0).trans hi⟩
    · rintro ⟨u, rfl, hu⟩
      have hu0 : classInsRef b D κ u ∉ classPts (n := n) b := fun h' =>
        hx ((classInsExt_mem_iff h hϕ u).mpr h')
      change classInsLab b D κ u = some y at hu
      unfold classInsLab at hu
      rw [ite_eq_right hu0] at hu
      obtain ⟨i, rfl, hi⟩ := l411a_append_none_eq_some hu
      exact ⟨i, (classInsExt_castAdd ϕ i).symm, hi⟩

theorem isDbOf_classInsExt_iff (h : ClassInsHyp ℓ B b D κ) {ϕ : Fin D.m → Pt n}
    (hϕ : GoodAsg ℓ B D ϕ) (I J : DbReg (regSize n ℓ)) (hI : IsDbOf D.H ϕ I) :
    IsDbOf (classInsDesc h).H (classInsExt b D κ ϕ) J ↔ classContent b J = κ ∧ SameOut b I J := by
  have hinj : Function.Injective (classInsExt b D κ ϕ) := (goodAsg_classInsExt h hϕ).2.2.2
  obtain ⟨J₀, hJ₀⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := classInsForest h) hinj
  have h0 := isDbOf_classInsExt h hϕ hI hJ₀
  constructor
  · intro hJ
    obtain rfl := isDbOf_unique (H := classInsForest h) hJ hJ₀
    exact h0
  · rintro ⟨h1, h2⟩
    have hJ : J = J₀ := eq_of_sameIn_of_sameOut (b := b)
      (by rw [← classContent_eq_iff, h1, h0.1]) (sameOut_trans (sameOut_symm h2) h0.2)
    rw [hJ]
    exact hJ₀

/-- **Inserting `κ` into a good vector with a good reference assignment** gives a multiple of the
canonical good vector of the enlarged description. -/
theorem classRepl_goodVec_classInsDesc (h : ClassInsHyp ℓ B b D κ) :
    ∃ c : ℂ, classRepl b κ (goodVec ℓ B D) = c • goodVec ℓ B (classInsDesc h) := by
  obtain ⟨c, hc, hμ⟩ := refDist_classInsDesc h
  exact ⟨_, classRepl_goodVec_eq_smul D (classInsDesc h) (classInsExt b D κ)
    (fun ϕ' => ϕ' ∘ Fin.castAdd _) hc
    (fun ϕ hϕ => ⟨goodAsg_classInsExt h hϕ, classInsExt_comp ϕ⟩)
    (fun ϕ' hϕ' => ⟨goodAsg_classInsRestr h hϕ', classInsExt_restr h hϕ'⟩)
    hμ (fun ϕ hϕ I J hI => isDbOf_classInsExt_iff h hϕ I J hI)⟩

end Corr

/-- **Inserting a compatible class-local part** [WT26, proof of Lemma 4.11]: for
`V_class(b) ∩ V_weld = ∅`, `V_class(b) ⊆ B`, a description `D` with empty class-local part and a
compatible `κ = (C, L)`, `R_κ |g_D⟩` is (a multiple of) a canonical good vector.

*Proof.* If `D` has no good assignment, `|g_D⟩ = 0`. Otherwise take a good reference assignment
(`descWithRef`, `goodVec_withRef`) and the enlarged description `D⁺ = classInsDesc` (one new vertex
at each recorded point of `V_class(b)` not occupied by `ϕ₀`, the edges of the records of `κ`, the
labels of `κ`; a forest by `isAcyclic_of_depth`). Then `R_κ |g_D⟩ = c |g_{D⁺}⟩`
(`classRepl_goodVec_classInsDesc`, via `classRepl_goodVec_eq_smul`). -/
theorem classRepl_goodVec_mem_of_compat (hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (_hB : IsBdSet n ℓ B) (hbB : classPts (n := n) b ⊆ B) (D : Desc n)
    (hD : HasContent ℓ B b D (emptyContent b))
    {κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))} (hκ : ClassCompat b D κ) :
    ∃ s, classRepl b κ (goodVec ℓ B D) ∈ goodSpace ℓ B s := by
  by_cases hex : ∃ ϕ, GoodAsg ℓ B D ϕ
  · obtain ⟨ϕ₁, h₁⟩ := hex
    have h : ClassInsHyp ℓ B b (descWithRef D ϕ₁) κ :=
      ⟨by omega, hb, hbB, (goodAsg_withRef_iff h₁ ϕ₁).mpr h₁,
        fun ϕ hϕ I hI => hD ϕ ((goodAsg_withRef_iff h₁ ϕ).mp hϕ) I hI, hκ⟩
    obtain ⟨c, hc⟩ := classRepl_goodVec_classInsDesc h
    refine ⟨(classInsDesc h).H.records, ?_⟩
    rw [← goodVec_withRef h₁, hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, le_rfl, rfl⟩)
  · push Not at hex
    have h0 : goodVec ℓ B D = 0 := Finset.sum_eq_zero fun ϕ _ => by simp [hex ϕ]
    exact ⟨0, by rw [h0, map_zero]; exact Submodule.zero_mem _⟩

end

/-- **Inserting a class-local part** [WT26, proof of Lemma 4.11]: for `V_class(b) ∩ V_weld = ∅` and
`V_class(b) ⊆ B`, inserting any class-local part `κ` into a canonical good vector with empty
class-local part gives a good vector (zero if `κ` is not compatible). -/
theorem classRepl_goodVec_mem_of_hasContent_empty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ)
    (hℓn : ℓ ≤ n - 4) {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n))
    {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hbB : classPts (n := n) b ⊆ B) (D : Desc n)
    (hD : HasContent ℓ B b D (emptyContent b))
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    ∃ s, classRepl b κ (goodVec ℓ B D) ∈ goodSpace ℓ B s := by
  by_cases hκ : ClassCompat b D κ
  · exact classRepl_goodVec_mem_of_compat hn hℓ2 hℓn hb hB hbB D hD hκ
  · exact ⟨0, by rw [classRepl_goodVec_eq_zero_of_not_compat D hD hκ]; exact Submodule.zero_mem _⟩

end

/-! From worker L411. -/

section
variable {n ℓ : ℕ}

/-- **The class-local surgery** [WT26, proof of Lemma 4.11]: if `V_class(b) ∩ V_weld = ∅` and
`V_class(b) ⊆ B` for an admissible `B`, every class-local replacement of a canonical good vector
is a good vector: remove the class-local part (`exists_classRepl_empty_goodVec`), then insert the
new one (`classRepl_goodVec_mem_of_hasContent_empty`). -/
theorem classRepl_goodVec_mem (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {b : EdgeClass ℓ}
    (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)} (hB : IsBdSet n ℓ B)
    (hbB : classPts (n := n) b ⊆ B) (D : Desc n)
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) :
    ∃ s, classRepl b κ (goodVec ℓ B D) ∈ goodSpace ℓ B s := by
  obtain ⟨D', c, hD', hc⟩ := exists_classRepl_empty_goodVec hn hℓ2 hℓn hb hB hbB D
  obtain ⟨s, hs⟩ := classRepl_goodVec_mem_of_hasContent_empty hn hℓ2 hℓn hb hB hbB D' hc κ
  refine ⟨s, ?_⟩
  rw [← classRepl_classRepl_empty, hD', map_smul]
  exact Submodule.smul_mem _ _ hs

/-- The projector onto the databases with at most `r` records maps every good space into the good
space with record bound `r`. -/
theorem diagProj_totalSize_le_mem_goodSpace {B : Finset (Pt n)} {s r : ℕ}
    {v : EuclideanSpace ℂ (DbReg (regSize n ℓ))} (hv : v ∈ goodSpace ℓ B s) :
    diagProj (fun I : DbReg (regSize n ℓ) => totalSize I ≤ r) v ∈ goodSpace ℓ B r := by
  have hle : goodSpace ℓ B s ≤ (goodSpace ℓ B r).comap
      (diagProj (fun I : DbReg (regSize n ℓ) => totalSize I ≤ r)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    by_cases hr : D.H.records ≤ r
    · rw [diagProj_eq_self_of_supportedOn (goodVec_supportedOn B D) fun I hI => hI ▸ hr]
      exact Submodule.subset_span ⟨D, hr, rfl⟩
    · rw [diagProj_eq_zero_of_supportedOn (goodVec_supportedOn B D) fun I hI h => hr (hI ▸ h)]
      exact Submodule.zero_mem _
  exact hle hv

end

/-! From worker L411. -/

section
variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- `g ↦ |x⟩ ⊗ g`. -/
private def l411_embed {X Y : Type*} [Fintype X] [Fintype Y] (x : X) :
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

private theorem l411_embed_apply {X Y : Type*} [Fintype X] [Fintype Y] (x : X)
    (g : EuclideanSpace ℂ Y) (p : X × Y) :
    l411_embed x g p = if p.1 = x then g p.2 else 0 := rfl

private theorem l411_embed_eq_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq (X × Y)]
    (x : X) (g : EuclideanSpace ℂ Y) :
    l411_embed x g = ∑ y, g y • EuclideanSpace.single (x, y) (1 : ℂ) := by
  ext ⟨x', y'⟩
  rw [l411_embed_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, PiLp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hx : x' = x
  · subst hx
    simp
  · simp [hx]

private theorem l411_sum_embed_slice {X Y : Type*} [Fintype X] [Fintype Y]
    (ψ : EuclideanSpace ℂ (X × Y)) : ψ = ∑ x, l411_embed x (slice x ψ) := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [l411_embed_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [slice]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- The coefficient of the class-local replacement `κ` in `⟨a'| T_b |a⟩ g`: the matrix entry
`⟨a', J| T_b |a, I⟩` for some `J` with class-local part `κ` and some `I` in the support of `g`
with `I_{¬b} = J_{¬b}` (`0` if there is none). -/
private def l411_coef (b : EdgeClass ℓ) (a a' : QB n W)
    (g : EuclideanSpace ℂ (DbReg (regSize n ℓ)))
    (κ : Database (regSize n ℓ (some b)) × (Pt n → Option (Pt n))) : ℂ :=
  if h : ∃ p : DbReg (regSize n ℓ) × DbReg (regSize n ℓ),
      classContent b p.1 = κ ∧ g p.2 ≠ 0 ∧ SameOut b p.2 p.1 then
    ⟪EuclideanSpace.single (a', h.choose.1) (1 : ℂ),
      Tdiff n W b (EuclideanSpace.single (a, h.choose.2) 1)⟫_ℂ
  else 0

/-- **The class-local decomposition of `⟨a'| T_b |a⟩`** [WT26, proof of Lemma 4.11]: on a vector
whose support has a constant class-local part and constant labels outside the class, `T_b` acts
as a combination of class-local replacements (Lemma 3.8, locality). -/
private theorem l411_slice_Tdiff_embed (hn : 2 ≤ n) (b : EdgeClass ℓ) (a a' : QB n W)
    (g : EuclideanSpace ℂ (DbReg (regSize n ℓ)))
    (hg : ∀ I J, g I ≠ 0 → g J ≠ 0 → SameIn b I J ∧ outLabels b I = outLabels b J) :
    slice a' (Tdiff n W b (l411_embed a g)) =
      ∑ κ, l411_coef b a a' g κ • classRepl b κ g := by
  ext J
  have hL : slice a' (Tdiff n W b (l411_embed a g)) J = ∑ I, g I *
      ⟪EuclideanSpace.single (a', J) (1 : ℂ), Tdiff n W b (EuclideanSpace.single (a, I) 1)⟫_ℂ := by
    change Tdiff n W b (l411_embed a g) (a', J) = _
    rw [l411_embed_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left, map_one,
      one_mul]
  have hR : (∑ κ, l411_coef b a a' g κ • classRepl b κ g) J =
      l411_coef b a a' g (classContent b J) *
        ∑ I ∈ Finset.univ.filter (fun I => SameOut b I J), g I := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (classContent b J)]
    · simp only [PiLp.smul_apply, classRepl_apply, ↓reduceIte, smul_eq_mul]
    · intro κ _ hκ
      simp only [PiLp.smul_apply, classRepl_apply, smul_eq_mul, Ne.symm hκ, ↓reduceIte,
        mul_zero]
    · simp
  rw [hL, hR, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hs : SameOut b I J
  · simp only [hs, ↓reduceIte]
    by_cases hgI : g I = 0
    · simp [hgI]
    · unfold l411_coef
      split_ifs with hex
      · obtain ⟨h1, h2, h3⟩ := hex.choose_spec
        have he := Tdiff_inner_congr hn b a a' (hg I _ hgI h2).1 (classContent_eq_iff.mp h1.symm)
          hs h3 (hg I _ hgI h2).2
        rw [← he, mul_comm]
      · exact absurd ⟨(J, I), rfl, hgI, hs⟩ hex
  · simp only [hs, ↓reduceIte]
    rw [Tdiff_inner_eq_zero hn b a a' hs, mul_zero]

private theorem l411_generator_mem (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (hbB : classPts (n := n) b ⊆ B) (a : QB n W) (D : Desc n) {t : ℕ}
    (hD : D.H.records ≤ t) :
    Tdiff n W b (l411_embed a (goodVec ℓ B D)) ∈ goodSpaceW (QB n W) ℓ B (t + 3) := by
  rw [mem_goodSpaceW_iff]
  intro a'
  have hsupp : SupportedOn (fun I => totalSize I ≤ t + 3)
      (slice a' (Tdiff n W b (l411_embed a (goodVec ℓ B D)))) := by
    have h0 : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 = D.H.records)
        (l411_embed a (goodVec ℓ B D)) := by
      intro p hp
      rw [l411_embed_apply]
      split_ifs
      · exact goodVec_supportedOn B D p.2 hp
      · rfl
    have h1 := supportedOn_Tdiff b h0
    intro I hI
    exact h1 (a', I) fun h => hI (by have h2 := h.2; dsimp only at h2; omega)
  rw [← diagProj_eq_self_of_supportedOn hsupp (fun _ h => h),
    l411_slice_Tdiff_embed (by omega) b a a' _ fun I J hI hJ => goodVec_support_const hbB D hI hJ,
    map_sum]
  refine Submodule.sum_mem _ fun κ _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨s, hs⟩ := classRepl_goodVec_mem hn hℓ2 hℓn hb hB hbB D κ
  exact diagProj_totalSize_le_mem_goodSpace hs

/-- **[WT26, Lemma 4.11] for a general boundary set**: if `V_class(b) ∩ V_weld = ∅` and `B` is an
admissible boundary set containing `V_class(b)`, the local term `T_b` of Lemma 3.8 maps
`G_B(t) ⊗ ℂ^{QB}` into `G_B(t + 3) ⊗ ℂ^{QB}`. -/
theorem Tdiff_mem_goodSpaceW_of_classPts_subset (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (hbB : classPts (n := n) b ⊆ B) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ B t) :
    Tdiff n W b ψ ∈ goodSpaceW (QB n W) ℓ B (t + 3) := by
  rw [l411_sum_embed_slice ψ, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hle : goodSpace ℓ B t ≤ (goodSpaceW (QB n W) ℓ B (t + 3)).comap
      ((Tdiff n W b).toLinearMap ∘ₗ l411_embed a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact l411_generator_mem hn hℓ2 hℓn hb hB hbB a D hD
  exact hle (mem_goodSpaceW_iff.mp hψ a)

end

end QuantumQueryProblems.WeldedTrees.Good
