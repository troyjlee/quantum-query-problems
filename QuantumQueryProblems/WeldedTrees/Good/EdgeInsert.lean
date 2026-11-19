import QuantumQueryProblems.WeldedTrees.Good.Transfer

/-!
# EdgeInsert (WT5)

WT5, Lemma 4.6: the insertion estimate [WT26, (63), first part].
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker INS. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### Definitions -/

/-- **`I' ∈ A(I)`** [WT26, proof of Lemma 4.6]: `I'` is `I` with the queried edge of the query
`(l, α)` (permuted and absent in `I`) recorded to a free value `f`. -/
def InsExt (l : Label n) (α : Color) (I I' : DbReg (regSize n ℓ)) : Prop :=
  ∃ b inv e f, edgeQ I l α = some ⟨some b, inv, e⟩ ∧ (regView I b inv).lookup e = none ∧
    f ∉ (regView I b inv).image ∧ I' = setView I b inv e f

/-- `I'` is `I` with the `α`-edge from the point `y` to the point `x'` recorded: the slots of `y`
and `x'` are on opposite sides of one permuted class `b`, and the record `e_α(y) ↦ e_α(x')` is set
in the view of `y`'s side. -/
def InsRec (α : Color) (y x' : Pt n) (I I' : DbReg (regSize n ℓ)) : Prop :=
  ∃ b inv e f, slot (ℓ := ℓ) y α = some ⟨b, inv, e⟩ ∧ slot (ℓ := ℓ) x' α = some ⟨b, !inv, f⟩ ∧
    I' = setView I b inv e f

/-- **An admissible new endpoint** for an `α`-edge: no vertex placed at `x'` already has an
`α`-edge (so the slot of `x'` is free in `I_ϕ`). -/
def InsAdm {m : ℕ} (H : AbsForest n m) (α : Color) (ϕ : Fin m → Pt n) (x' : Pt n) : Prop :=
  ∀ v, ϕ v = x' → H.nb v α = none

/-- **The insertion map at the vertex `a`** [WT26, proof of Lemma 4.6]: `|(ϕ, x'), x⟩ ↦
|x, I_ϕ + (ϕ(a) —α— x')⟩` for a valid assignment `ϕ` of `H` and an admissible point `x'` on the
other side of the `α`-class of `ϕ(a)`, and `0` otherwise. With `insCoef` it describes `J` on the
databases of `H` (`edgeJ_dbMap_eq_insMap`); its fibers have at most `|Aut(H)|` elements
(`norm_insMap_sq_le`). -/
def insMap (ℓ : ℕ) {m : ℕ} (H : AbsForest n m) (a : Fin m) (α : Color) (X : Type) [Fintype X] :
    EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin fun q p =>
    if Valid ℓ H p.1.1 ∧ p.2 = q.1 ∧ InsAdm H α p.1.1 p.1.2 ∧
        ∃ I, IsDbOf H p.1.1 I ∧ InsRec α (p.1.1 a) p.1.2 I q.2 then (1 : ℂ) else 0

/-- **The coefficients of `J`** at the vertex `a`: `(ϕ, x', x) ↦ √κ_α(ϕ(a), x') ζ(ϕ, x)` for
admissible `x'`, `0` otherwise. -/
def insCoef (ℓ : ℕ) {m : ℕ} (H : AbsForest n m) (a : Fin m) (α : Color) (X : Type) [Fintype X] :
    EuclideanSpace ℂ ((Fin m → Pt n) × X) →ₗ[ℂ] EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X) where
  toFun ζ := WithLp.toLp 2 fun q =>
    (if InsAdm H α q.1.1 q.1.2 then ((Real.sqrt (kappa ℓ α (q.1.1 a) q.1.2) : ℝ) : ℂ) else 0) *
      ζ (q.1.1, q.2)
  map_add' ζ ξ := by ext q; simp [mul_add]
  map_smul' c ζ := by ext q; simp [mul_left_comm]

/-- **`f` is fixed at the vertex `r`** for the boundary pattern `F` [WT26, (65)]: a function of the
fixed data `W^fix_r` and of the assignment outside the component of `r`, vanishing unless
`F ∩ U_r ⊆ C^tree_r`, and in the coefficient spaces of the other components. (Such an `f` lies in
`coefS H F X`: `RootFixed.mem_coefS`.) -/
def RootFixed {m : ℕ} {X : Type} [Fintype X] (H : AbsForest n m) (F : Finset (Fin m)) (r : Fin m)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) : Prop :=
  FixedFun H r r f ∧ (∀ ϕ, f ϕ ≠ 0 → F ∩ H.comp r ⊆ treeComp H ϕ r) ∧
    ∀ c ∉ H.comp r, f ∈ compCoef H F c X

/-- The largest value of `κ_α(x, ·)`: `1/|E_b|` for the class `b` of the `α`-slot of `x`, `0` if
there is no permuted `α`-slot. -/
def insKappaMax (ℓ : ℕ) (α : Color) (x : Pt n) : ℝ :=
  match slot (ℓ := ℓ) x α with
  | some s => ((edgeSet n ℓ s.1).card : ℝ)⁻¹
  | none => 0

variable {m : ℕ} {X : Type} [Fintype X]

/-! ### Database level: `J` on the databases of a forest -/

private theorem ins_edgeJ_apply (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))
    (q : QB n W × DbReg (regSize n ℓ)) :
    edgeJ n ℓ W ψ q = ∑ p, edgeJEntry q.1 q.2 p.1 p.2 * ψ p := rfl

omit [Fintype W] in
private theorem ins_edgeJEntry_ne_zero {x' x : QB n W} {D' D : DbReg (regSize n ℓ)}
    (h : edgeJEntry x' D' x D ≠ 0) :
    x' = x ∧ ∃ l α, queryOf x = some (l, α) ∧ InsExt l α D D' := by
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · simp [edgeJEntry, hq] at h
  rcases he : edgeQ D l α with _ | ⟨_ | b, inv, e⟩
  · simp [edgeJEntry, hq, he] at h
  · simp [edgeJEntry, hq, he] at h
  · simp only [edgeJEntry, hq, he] at h
    split_ifs at h with hc
    · obtain ⟨rfl, hl, f, hf, rfl⟩ := hc
      exact ⟨rfl, l, α, rfl, b, inv, e, f, he, hl, hf, rfl⟩
    · exact absurd rfl h

/-- The views of `setView` -/
private theorem ins_regView_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) :
    regView (setView D b inv e f) b inv = (regView D b inv).set e f := by
  cases inv <;> simp [regView, setView]

private theorem ins_setView_apply_ne (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) {j : Reg ℓ} (hj : j ≠ some b) :
    setView D b inv e f j = D j := by
  simp [setView, Function.update_of_ne hj]

private theorem ins_edgeQ_congr {D D' : DbReg (regSize n ℓ)} (h : D none = D' none) (l : Label n)
    (α : Color) : edgeQ D l α = edgeQ D' l α := by
  simp only [edgeQ, labelInv, h]

private theorem ins_regView_injective {D D' : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {inv : Bool}
    (h : regView D b inv = regView D' b inv) : D (some b) = D' (some b) := by
  cases inv
  · simpa [regView] using h
  · simpa [regView] using congrArg Database.inverse h

/-- **An extension determines its base**: `A(I) ∩ A(J) = ∅` for `I ≠ J` (same query). -/
theorem insExt_unique {l : Label n} {α : Color} {I J I' : DbReg (regSize n ℓ)}
    (hI : InsExt l α I I') (hJ : InsExt l α J I') : I = J := by
  obtain ⟨b, inv, e, f, hq, hl, hf, rfl⟩ := hI
  obtain ⟨b', inv', e', f', hq', hl', hf', hJI⟩ := hJ
  have hnone : I none = J none := by
    have := congrFun hJI none
    rwa [ins_setView_apply_ne _ _ _ _ _ (Option.some_ne_none b).symm,
      ins_setView_apply_ne _ _ _ _ _ (Option.some_ne_none b').symm] at this
  rw [ins_edgeQ_congr hnone, hq'] at hq
  obtain ⟨hbb, hrest⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hq)
  have hb : b = b' := (Option.some.inj hbb).symm
  subst hb
  obtain ⟨hi, he⟩ := Prod.mk.inj (eq_of_heq hrest)
  rw [hi] at hl' hf' hJI
  rw [he] at hl' hJI
  have hv := congrArg (fun D => regView D b inv) hJI
  simp only [ins_regView_setView] at hv
  have hff : f = f' := by
    have := congrArg (fun V => Database.lookup V e) hv
    simpa [lookup_set] using this
  subst hff
  have hV : regView I b inv = regView J b inv := by
    rw [← Database.erase_set_of_fresh (regView I b inv) e f
        ((Database.lookup_eq_none _ _).1 hl) hf, hv,
      Database.erase_set_of_fresh (regView J b inv) e f ((Database.lookup_eq_none _ _).1 hl') hf']
  funext j
  by_cases hj : j = some b
  · subst hj
    exact ins_regView_injective hV
  · have := congrFun hJI j
    rwa [ins_setView_apply_ne _ _ _ _ _ hj, ins_setView_apply_ne _ _ _ _ _ hj] at this

/-- The coordinates of `insMap`. -/
theorem insMap_apply (H : AbsForest n m) (a : Fin m) (α : Color)
    (c : EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X)) (q : X × DbReg (regSize n ℓ)) :
    insMap ℓ H a α X c q = ∑ p : ((Fin m → Pt n) × Pt n) × X,
      (if Valid ℓ H p.1.1 ∧ p.2 = q.1 ∧ InsAdm H α p.1.1 p.1.2 ∧
        ∃ I, IsDbOf H p.1.1 I ∧ InsRec α (p.1.1 a) p.1.2 I q.2 then (1 : ℂ) else 0) * c p :=
  rfl

private theorem ins_setView_inj {I J : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {inv : Bool}
    {e f f' : Fin (regSize n ℓ (some b))} (hl : (regView I b inv).lookup e = none)
    (hf : f ∉ (regView I b inv).image) (hl' : (regView J b inv).lookup e = none)
    (hf' : f' ∉ (regView J b inv).image) (h : setView I b inv e f = setView J b inv e f') :
    I = J ∧ f = f' := by
  have hv := congrArg (fun D => regView D b inv) h
  simp only [ins_regView_setView] at hv
  have hff : f = f' := by
    have := congrArg (fun V => Database.lookup V e) hv
    simpa [lookup_set] using this
  subst hff
  have hV : regView I b inv = regView J b inv := by
    rw [← Database.erase_set_of_fresh (regView I b inv) e f
        ((Database.lookup_eq_none _ _).1 hl) hf, hv,
      Database.erase_set_of_fresh (regView J b inv) e f ((Database.lookup_eq_none _ _).1 hl') hf']
  refine ⟨?_, rfl⟩
  funext j
  by_cases hj : j = some b
  · subst hj
    exact ins_regView_injective hV
  · have := congrFun h j
    rwa [ins_setView_apply_ne _ _ _ _ _ hj, ins_setView_apply_ne _ _ _ _ _ hj] at this

/-- `InsRec` once the slot of the queried point is known. -/
theorem insRec_iff_of_slot {α : Color} {y x' : Pt n} {I I' : DbReg (regSize n ℓ)} {b : EdgeClass ℓ}
    {inv : Bool} {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) y α = some ⟨b, inv, e⟩) :
    InsRec α y x' I I' ↔
      ∃ f, slot (ℓ := ℓ) x' α = some ⟨b, !inv, f⟩ ∧ I' = setView I b inv e f := by
  constructor
  · rintro ⟨b', inv', e', f', hs', hx', rfl⟩
    rw [hs] at hs'
    cases hs'
    exact ⟨f', hx', rfl⟩
  · rintro ⟨f, hx', rfl⟩
    exact ⟨b, inv, e, f, hs, hx', rfl⟩

/-- In `I_ϕ`, the slot of `x'` is recorded (in the image of the view of the other side) exactly
when some vertex placed at `x'` has an `α`-edge. -/
theorem mem_image_regView_iff_not_insAdm {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {α : Color} {b : EdgeClass ℓ} {inv : Bool}
    {x' : Pt n} {f : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x' α = some ⟨b, !inv, f⟩) :
    f ∈ (regView I b inv).image ↔ ¬ InsAdm H α ϕ x' := by
  constructor
  · intro hf hadm
    rw [Database.mem_image] at hf
    obtain ⟨e₀, he₀⟩ := hf
    cases inv
    · simp only [regView, Bool.false_eq_true, ↓reduceIte] at he₀
      rw [hI.2 b, mem_edgeRecs_iff] at he₀
      obtain ⟨u, v, β, huv, -, hv⟩ := he₀
      obtain ⟨hvx, hβ⟩ := slot_inj hv hs
      subst hβ
      have := hadm v hvx
      rw [H.nb_symm u v β huv] at this
      cases this
    · simp only [regView, ↓reduceIte, Database.mem_inverse] at he₀
      rw [hI.2 b, mem_edgeRecs_iff] at he₀
      obtain ⟨u, v, β, huv, hu, -⟩ := he₀
      obtain ⟨hux, hβ⟩ := slot_inj hu hs
      subst hβ
      have := hadm u hux
      rw [huv] at this
      cases this
  · intro hadm
    simp only [InsAdm, not_forall] at hadm
    obtain ⟨v, hvx, hv⟩ := hadm
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hv
    subst hvx
    obtain ⟨f', -, hf'⟩ := edge_lookup_of_isDbOf hϕ hI hs hw
    rw [Database.mem_image]
    refine ⟨f', ?_⟩
    cases inv
    · simp only [regView, Bool.not_false, ↓reduceIte, Database.lookup_eq_some,
        Database.mem_inverse] at hf'
      simpa [regView] using hf'
    · simp only [regView, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Database.lookup_eq_some] at hf'
      simpa [regView] using hf'

omit [Fintype W] in
private theorem ins_labelInv_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) {a : Fin m} {p : Pt n} (hlab : H.lab a = some p) :
    labelInv I (labelOfPt p) = some (labelOfPt (ϕ a)) := by
  simp [labelInv, labelOfPt, ptOfLabel?, label_inverse_lookup_of_isDbOf hI hlab]

private theorem ins_edgeQ_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) {a : Fin m} {p : Pt n} (hlab : H.lab a = some p) (α : Color) :
    edgeQ I (labelOfPt p) α =
      (slot (ℓ := ℓ) (ϕ a) α).map fun s => ⟨some s.1, s.2.1, s.2.2⟩ := by
  simp [edgeQ, ins_labelInv_of_isDbOf hI hlab, edgeInstr_labelOfPt]

omit [Fintype W] in
/-- The entry of `J` at a database of an assignment, as a sum over the new endpoint. -/
private theorem ins_edgeJEntry_of_isDbOf (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m} {a : Fin m} {p : Pt n}
    (hlab : H.lab a = some p) {α : Color} (ha : H.nb a α = none) {x₀ : QB n W}
    (hq : queryOf x₀ = some (labelOfPt p, α)) {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) (I' : DbReg (regSize n ℓ)) :
    edgeJEntry x₀ I' x₀ I = ∑ x', if InsAdm H α ϕ x' ∧ InsRec α (ϕ a) x' I I' then
      ((Real.sqrt (kappa ℓ α (ϕ a) x') : ℝ) : ℂ) else 0 := by
  have hQ := ins_edgeQ_of_isDbOf hI hlab α
  rcases hs : slot (ℓ := ℓ) (ϕ a) α with _ | ⟨b, inv, e⟩
  · rw [hs, Option.map_none] at hQ
    simp only [edgeJEntry, hq, hQ]
    symm
    refine Finset.sum_eq_zero fun x' _ => ite_eq_right fun h => ?_
    obtain ⟨-, b', inv', e', f', hs', -⟩ := h
    rw [hs] at hs'
    cases hs'
  · rw [hs, Option.map_some] at hQ
    have hl := edge_lookup_eq_none_of_isDbOf hϕ hI hs ha
    simp only [edgeJEntry, hq, hQ]
    have hα : classColor b = α := classColor_of_slot hs
    by_cases hex : ∃ f, f ∉ (regView I b inv).image ∧ I' = setView I b inv e f
    · obtain ⟨f, hf, rfl⟩ := hex
      obtain ⟨x'₀, hx'₀⟩ := exists_slot hℓ b (!inv) f
      rw [hα] at hx'₀
      have hadm₀ : InsAdm H α ϕ x'₀ :=
        not_not.1 ((mem_image_regView_iff_not_insAdm hϕ hI hx'₀).not.1 hf)
      rw [ite_eq_left ⟨trivial, hl, f, hf, rfl⟩, Finset.sum_eq_single x'₀]
      · rw [ite_eq_left ⟨hadm₀, (insRec_iff_of_slot hs).2 ⟨f, hx'₀, rfl⟩⟩, kappa_eq_ite_of_slot hs,
          ite_eq_left ⟨f, hx'₀⟩, Real.sqrt_inv]
      · intro x' _ hx'
        refine ite_eq_right fun h => hx' ?_
        obtain ⟨f', hx'', hI'⟩ := (insRec_iff_of_slot hs).1 h.2
        have hf' : f' ∉ (regView I b inv).image :=
          (mem_image_regView_iff_not_insAdm hϕ hI hx'').not.2
          (not_not.2 h.1)
        obtain ⟨-, rfl⟩ := ins_setView_inj hl hf hl hf' hI'
        exact (slot_inj hx'' hx'₀).1
      · simp
    · rw [ite_eq_right fun h => hex h.2.2]
      symm
      refine Finset.sum_eq_zero fun x' _ => ite_eq_right fun h => ?_
      obtain ⟨f', hx'', hI'⟩ := (insRec_iff_of_slot hs).1 h.2
      exact hex ⟨f', (mem_image_regView_iff_not_insAdm hϕ hI hx'').not.2 (not_not.2 h.1), hI'⟩

/-- A valid assignment has exactly one database: sums over databases collapse. -/
private theorem ins_exists_db {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) :
    ∃ I₀ : DbReg (regSize n ℓ), IsDbOf H ϕ I₀ ∧ ∀ I, IsDbOf H ϕ I ↔ I = I₀ := by
  obtain ⟨I₀, hI₀, hu⟩ := existsUnique_isDbOf (ℓ := ℓ) hϕ
  exact ⟨I₀, hI₀, fun I => ⟨hu I, fun h => h ▸ hI₀⟩⟩

/-- **`J` on the databases of `H`** [WT26, proof of Lemma 4.6]: for a coefficient vector on the
algorithm state `x₀` querying `(λ(a), α)` with `a` without `α`-edge,
`J (dbMap ζ) = insMap (insCoef ζ)`. -/
theorem edgeJ_dbMap_eq_insMap (hℓ : ℓ + 2 ≤ n) (H : AbsForest n m) {a : Fin m} {p : Pt n}
    (hlab : H.lab a = some p) {α : Color} (ha : H.nb a α = none) {x₀ : QB n W}
    (hq : queryOf x₀ = some (labelOfPt p, α)) {ζ : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W)}
    (hζ : ∀ ϕ x, x ≠ x₀ → ζ (ϕ, x) = 0) :
    edgeJ n ℓ W (dbMap ℓ H (QB n W) ζ) =
      insMap ℓ H a α (QB n W) (insCoef ℓ H a α (QB n W) ζ) := by
  ext ⟨x, I'⟩
  rw [ins_edgeJ_apply, insMap_apply, Fintype.sum_prod_type, Finset.sum_eq_single x₀ ?_ (by simp)]
  swap
  · intro y _ hy
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [dbMap_apply_eq_sum, Finset.sum_eq_zero fun ϕ _ => by rw [hζ ϕ y hy, ite_self], mul_zero]
  simp only [dbMap_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  by_cases hϕ : Valid ℓ H ϕ
  · obtain ⟨I₀, hI₀, hu⟩ := ins_exists_db (ℓ := ℓ) hϕ
    rw [Finset.sum_eq_single I₀ (fun I _ hI => by rw [ite_eq_right fun h => hI ((hu I).1 h.2),
      mul_zero]) (by simp), ite_eq_left ⟨hϕ, hI₀⟩]
    have hex : ∀ x', (∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I') ↔
        InsRec α (ϕ a) x' I₀ I' := fun x' =>
      ⟨fun ⟨I, hI, hR⟩ => (hu I).1 hI ▸ hR, fun hR => ⟨I₀, hI₀, hR⟩⟩
    by_cases hx : x = x₀
    · subst hx
      rw [ins_edgeJEntry_of_isDbOf hℓ hlab ha hq hϕ hI₀, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp only [hex, insCoef, LinearMap.coe_mk, AddHom.coe_mk, hϕ, true_and]
      by_cases hc : InsAdm H α ϕ x' ∧ InsRec α (ϕ a) x' I₀ I'
      · simp [hc]
      · rw [ite_eq_right hc, zero_mul]
        by_cases hadm : InsAdm H α ϕ x'
        · simp [hadm, show ¬ InsRec α (ϕ a) x' I₀ I' from fun h => hc ⟨hadm, h⟩]
        · simp [hadm]
    · have h0 : edgeJEntry x I' x₀ I₀ = 0 := by
        by_contra h
        exact hx (ins_edgeJEntry_ne_zero h).1
      rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y = x
      · subst hy
        simp [insCoef, hζ ϕ y hx]
      · simp [hy]
  · rw [Finset.sum_eq_zero fun I _ => by rw [ite_eq_right fun h => hϕ h.1, mul_zero]]
    refine (Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => ?_).symm
    simp [hϕ]

private theorem ins_supportedOn_edgeJ_fst (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) (edgeJ n ℓ W ψ) := by
  intro q hq
  rw [ins_edgeJ_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 = x₀
  · by_cases h : edgeJEntry q.1 q.2 p.1 p.2 = 0
    · rw [h, zero_mul]
    · exact absurd ((ins_edgeJEntry_ne_zero h).1.trans hp) hq
  · rw [hψ p hp, mul_zero]

/-- `J` maps vectors on databases satisfying `P` (one algorithm state) to vectors on their
extensions. -/
theorem supportedOn_edgeJ_insExt {x₀ : QB n W} {l : Label n} {α : Color}
    (hq : queryOf x₀ = some (l, α)) {P : DbReg (regSize n ℓ) → Prop}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀ ∧ P p.2) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => ∃ I, P I ∧ InsExt l α I p.2)
      (edgeJ n ℓ W ψ) := by
  intro q hq'
  rw [ins_edgeJ_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 = x₀ ∧ P p.2
  · by_cases h : edgeJEntry q.1 q.2 p.1 p.2 = 0
    · rw [h, zero_mul]
    · obtain ⟨-, l', α', hl', hext⟩ := ins_edgeJEntry_ne_zero h
      rw [hp.1, hq] at hl'
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hl')
      subst h1
      subst h2
      exact absurd ⟨p.2, hp.2, hext⟩ hq'
  · rw [hψ p hp, mul_zero]

omit [Fintype W] in
private theorem ins_exists_vertex_of_edgeAbsent (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m}
    {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {l : Label n} {α : Color}
    (h : EdgeAbsent l α I) : ∃ a p, l = labelOfPt p ∧ H.lab a = some p ∧ H.nb a α = none := by
  obtain ⟨b, inv, e, hq, hl⟩ := h
  rcases hp : ptOfLabel? l with _ | p
  · simp [edgeQ, labelInv, hp, edgeInstr_zero hℓ] at hq
  rcases hy : (I none).inverse.lookup p with _ | y
  · simp [edgeQ, labelInv, hp, hy] at hq
  have hyl : (y, p) ∈ (I none).edges := (Database.lookup_eq_some _ _ _).1
    ((lookup_inverse _ _ _).1 hy)
  rw [hI.1, mem_labRecs_iff] at hyl
  obtain ⟨a, rfl, hlab⟩ := hyl
  have hl' : l = labelOfPt p := by
    rw [ptOfLabel?] at hp
    rw [(Equiv.eq_symm_apply _).2 hp, finSuccEquiv_symm_some]
    rfl
  subst hl'
  refine ⟨a, p, rfl, hlab, ?_⟩
  rw [ins_edgeQ_of_isDbOf hI hlab] at hq
  rcases hs : slot (ℓ := ℓ) (ϕ a) α with _ | ⟨b', inv', e'⟩
  · rw [hs] at hq
    cases hq
  rw [hs] at hq
  cases hq
  by_contra hne
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨f, -, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs hw
  rw [hf] at hl
  cases hl

/-- `insMap` only sees injective assignments. -/
theorem insMap_eq_of_injective (H : AbsForest n m) (a : Fin m) (α : Color)
    {c c' : EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X)}
    (h : ∀ ϕ x' x, Function.Injective ϕ → c ((ϕ, x'), x) = c' ((ϕ, x'), x)) :
    insMap ℓ H a α X c = insMap ℓ H a α X c' := by
  ext q
  rw [insMap_apply, insMap_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hv : Valid ℓ H z.1.1
  · rw [h z.1.1 z.1.2 z.2 hv.2]
  · simp [hv]

/-- `insMap` lands in the extensions of the databases of `H`. -/
theorem supportedOn_insMap_insExt (H : AbsForest n m) {a : Fin m} {p : Pt n}
    (hlab : H.lab a = some p) {α : Color} (ha : H.nb a α = none)
    (c : EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X)) :
    SupportedOn (fun q : X × DbReg (regSize n ℓ) =>
      ∃ I, ShapeOf ℓ H I ∧ InsExt (labelOfPt p) α I q.2) (insMap ℓ H a α X c) := by
  intro q hq
  rw [insMap_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hc : Valid ℓ H z.1.1 ∧ z.2 = q.1 ∧ InsAdm H α z.1.1 z.1.2 ∧
      ∃ I, IsDbOf H z.1.1 I ∧ InsRec α (z.1.1 a) z.1.2 I q.2
  · exfalso
    obtain ⟨hv, -, hadm, I, hI, b, inv, e, f, hs, hx', hI'⟩ := hc
    refine hq ⟨I, ⟨z.1.1, hv, hI⟩, b, inv, e, f, ?_, edge_lookup_eq_none_of_isDbOf hv hI hs ha,
      (mem_image_regView_iff_not_insAdm hv hI hx').not.2 (not_not.2 hadm), hI'⟩
    rw [ins_edgeQ_of_isDbOf hI hlab, hs]
    rfl
  · rw [ite_eq_right hc, zero_mul]

/-- The relation of the fibers of `insMap`. -/
private def InsRel (ℓ : ℕ) (H : AbsForest n m) (a : Fin m) (α : Color)
    (z : (Fin m → Pt n) × Pt n) (I' : DbReg (regSize n ℓ)) : Prop :=
  Valid ℓ H z.1 ∧ InsAdm H α z.1 z.2 ∧ ∃ I, IsDbOf H z.1 I ∧ InsRec α (z.1 a) z.2 I I'

private theorem ins_rel_functional {H : AbsForest n m} {a : Fin m} {α : Color}
    {z : (Fin m → Pt n) × Pt n} {I₁ I₂ : DbReg (regSize n ℓ)} (h₁ : InsRel ℓ H a α z I₁)
    (h₂ : InsRel ℓ H a α z I₂) : I₁ = I₂ := by
  obtain ⟨-, -, J₁, hJ₁, b, inv, e, f, hs, hx, rfl⟩ := h₁
  obtain ⟨-, -, J₂, hJ₂, hR⟩ := h₂
  obtain rfl := isDbOf_unique hJ₁ hJ₂
  obtain ⟨f', hx', rfl⟩ := (insRec_iff_of_slot hs).1 hR
  rw [hx] at hx'
  cases hx'
  rfl

private theorem ins_rel_fiber {H : AbsForest n m} {a : Fin m} {p : Pt n} (hlab : H.lab a = some p)
    {α : Color} (ha : H.nb a α = none) (I' : DbReg (regSize n ℓ)) :
    (Finset.univ.filter fun z => InsRel ℓ H a α z I').card ≤ (aut H).card := by
  by_cases hne : (Finset.univ.filter fun z => InsRel ℓ H a α z I').Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨hv₀, hadm₀, I₀, hI₀, hR₀⟩ := (Finset.mem_filter.1 hz₀).2
    refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_image_le
      (s := aut H) (f := fun γ => (z₀.1 ∘ ⇑γ.symm, z₀.2)))
    obtain ⟨hv, hadm, I, hI, hR⟩ := (Finset.mem_filter.1 hz).2
    obtain ⟨b, inv, e, f, hs, hx, hI'⟩ := hR
    -- the queried point is the same
    have hnone : I none = I₀ none := by
      obtain ⟨b₀, inv₀, e₀, f₀, -, -, hI'₀⟩ := hR₀
      have h1 := congrFun hI' none
      have h2 := congrFun hI'₀ none
      rw [ins_setView_apply_ne _ _ _ _ _ (Option.some_ne_none b).symm] at h1
      rw [ins_setView_apply_ne _ _ _ _ _ (Option.some_ne_none b₀).symm] at h2
      exact h1.symm.trans h2
    have hpa : z₀.1 a = z.1 a := by
      have hmem : (z.1 a, p) ∈ (I none).edges := by
        rw [hI.1, mem_labRecs_iff]
        exact ⟨a, rfl, hlab⟩
      rw [hnone, hI₀.1, mem_labRecs_iff] at hmem
      obtain ⟨u, hu, hlu⟩ := hmem
      obtain rfl := H.lab_inj u a p hlu hlab
      exact hu
    rw [hpa] at hR₀
    obtain ⟨f₀, hx₀, hI'₀⟩ := (insRec_iff_of_slot hs).1 hR₀
    have hs₀ : slot (ℓ := ℓ) (z₀.1 a) α = some ⟨b, inv, e⟩ := by rw [hpa]; exact hs
    obtain ⟨hII, hff⟩ := ins_setView_inj (edge_lookup_eq_none_of_isDbOf hv hI hs ha)
      ((mem_image_regView_iff_not_insAdm hv hI hx).not.2 (not_not.2 hadm))
      (edge_lookup_eq_none_of_isDbOf hv₀ hI₀ hs₀ ha)
      ((mem_image_regView_iff_not_insAdm hv₀ hI₀ hx₀).not.2 (not_not.2 hadm₀)) (hI'.symm.trans hI'₀)
    subst hff
    have hz2 : z.2 = z₀.2 := (slot_inj hx hx₀).1
    rw [hII] at hI
    obtain ⟨γ, hγ, hγϕ⟩ := (isDbOf_iff_isIso hv₀ hv hI₀).1 hI
    refine Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩, ?_⟩
    refine Prod.ext (funext fun u => ?_) hz2.symm
    simp only [Function.comp_apply]
    rw [← hγϕ, Equiv.apply_symm_apply]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **The fibers of `insMap` have at most `|Aut(H)|` elements**: `‖insMap c‖² ≤ |Aut H| ‖c‖²`. -/
theorem norm_insMap_sq_le (H : AbsForest n m) {a : Fin m} {p : Pt n} (hlab : H.lab a = some p)
    {α : Color} (ha : H.nb a α = none) (c : EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X)) :
    ‖insMap ℓ H a α X c‖ ^ 2 ≤ (aut H).card * ‖c‖ ^ 2 := by
  have happ : ∀ x I', insMap ℓ H a α X c (x, I') =
      ∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), c (z, x) := by
    intro x I'
    rw [insMap_apply, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    by_cases hR : InsRel ℓ H a α z I'
    · obtain ⟨hv, hadm, hI⟩ := hR
      simp [hv, hadm, hI, InsRel]
    · rw [ite_eq_right hR, ite_eq_right fun h => hR ⟨h.1, h.2.2.1, h.2.2.2⟩, zero_mul]
  have hA : (0 : ℝ) ≤ (aut H).card := Nat.cast_nonneg _
  calc ‖insMap ℓ H a α X c‖ ^ 2 = ∑ x, ∑ I', ‖insMap ℓ H a α X c (x, I')‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    _ ≤ ∑ x, ∑ I' : DbReg (regSize n ℓ), (aut H).card *
          ∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), ‖c (z, x)‖ ^ 2 := by
        gcongr with x _ I' _
        rw [happ]
        calc ‖∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), c (z, x)‖ ^ 2
            ≤ (∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), ‖c (z, x)‖) ^ 2 := by
              gcongr
              exact norm_sum_le _ _
          _ ≤ (Finset.univ.filter (fun z => InsRel ℓ H a α z I')).card *
                ∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), ‖c (z, x)‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ ≤ (aut H).card *
                ∑ z ∈ Finset.univ.filter (fun z => InsRel ℓ H a α z I'), ‖c (z, x)‖ ^ 2 := by
              gcongr
              exact_mod_cast ins_rel_fiber hlab ha I'
    _ = (aut H).card * ∑ x, ∑ z, ∑ I' : DbReg (regSize n ℓ),
          if InsRel ℓ H a α z I' then ‖c (z, x)‖ ^ 2 else 0 := by
        simp only [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ ≤ (aut H).card * ∑ x, ∑ z, ‖c (z, x)‖ ^ 2 := by
        gcongr with x _ z _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 : (Finset.univ.filter fun I' => InsRel ℓ H a α z I').card ≤ 1 :=
          Finset.card_le_one.2 fun I₁ h₁ I₂ h₂ =>
            ins_rel_functional (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
        calc ((Finset.univ.filter fun I' => InsRel ℓ H a α z I').card : ℝ) * ‖c (z, x)‖ ^ 2
            ≤ 1 * ‖c (z, x)‖ ^ 2 := by gcongr; exact_mod_cast h1
          _ = ‖c (z, x)‖ ^ 2 := one_mul _
    _ = (aut H).card * ‖c‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]

/-! ### Remaining helpers -/

private theorem ins_fixedFun_map {H : AbsForest n m} {c u : Fin m}
    (L : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : FixedFun H c u g) : FixedFun H c u (fun ϕ => L (g ϕ)) := by
  obtain ⟨h, hh⟩ := hg
  exact ⟨fun w o => L (h w o), fun ϕ => by simp only [hh ϕ]⟩

private theorem ins_compCoef_map {H : AbsForest n m} {F : Finset (Fin m)} {c : Fin m}
    (L : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) : (fun ϕ => L (f ϕ)) ∈ compCoef H F c X := by
  by_cases hne : (F ∩ H.comp c).Nonempty
  · obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_nonempty hne).1 hf
    refine (mem_compCoef_of_nonempty hne).2 ⟨fun ϕ => L (g ϕ), ins_fixedFun_map L hg, fun ϕ => ?_⟩
    rw [hfg ϕ]
    split_ifs <;> simp
  · obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hne).1 hf
    refine (mem_compCoef_of_not_nonempty hne).2
      ⟨fun u ϕ => L (g u ϕ), fun u => ins_fixedFun_map L (hg u), fun ϕ => ?_⟩
    rw [hfg ϕ, map_sum]

private theorem ins_coefS_map {H : AbsForest n m} {F : Finset (Fin m)}
    (L : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ coefS H F X) : (fun ϕ => L (f ϕ)) ∈ coefS H F X :=
  Submodule.mem_iInf _ |>.2 fun c => ins_compCoef_map L ((Submodule.mem_iInf _).1 hf c)

private theorem ins_exists_coef_repr_single (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (x₀ : X) {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW X ℓ (bdPts n ℓ) t)
    (hx₀ : SupportedOn (fun p : X × DbReg (regSize n ℓ) => p.1 = x₀) ψ)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n)
    (hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n) :
    ∃ f : Finset (Fin m) → (Fin m → Pt n) → EuclideanSpace ℂ X,
      (∀ F, f F ∈ coefS H F X) ∧ (∀ F ϕ x, x ≠ x₀ → f F ϕ x = 0) ∧
      diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ =
        ∑ F, dbMap ℓ H X (injProj n m X (weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F))) ∧
      ((aut H).card : ℝ) * ∑ F, ‖weightMap (condDist ℓ H (bdPts n ℓ) F) X (f F)‖ ^ 2 ≤
        2 * ‖diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ‖ ^ 2 := by
  obtain ⟨f, hfS, -, hrep, hnorm⟩ := exists_coef_repr hn hℓ2 hℓn hψ H hm hm'
  set P₀ : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X := diagProj fun x => x = x₀ with hP₀
  refine ⟨fun F ϕ => P₀ (f F ϕ), fun F => ins_coefS_map P₀ (hfS F), fun F ϕ x hx => ?_, ?_, ?_⟩
  · simp [hP₀, diagProj_apply, hx]
  · have hsupp : SupportedOn (fun p : X × DbReg (regSize n ℓ) => p.1 = x₀)
        (diagProj (fun p : X × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ) := by
      intro p hp
      rw [diagProj_apply, hx₀ p hp, ite_self]
    conv_lhs => rw [← diagProj_eq_self_of_supportedOn hsupp fun p hp => hp, hrep]
    ext ⟨x, I⟩
    simp only [diagProj_apply, WithLp.ofLp_sum, Finset.sum_apply, dbMap_apply_eq_sum, injProj,
      weightMap, LinearMap.coe_mk, AddHom.coe_mk, hP₀]
    by_cases hx : x = x₀
    · simp [hx]
    · simp [hx]
  · refine le_trans ?_ hnorm
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (Nat.cast_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, hP₀, diagProj_apply]
    by_cases hp : p.2 = x₀
    · simp [hp]
    · simp only [hp, ite_false, mul_zero, norm_zero]
      rw [zero_pow two_ne_zero]
      positivity

/-- A coefficient fixed at a vertex lies in the coefficient space. -/
theorem RootFixed.mem_coefS {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (h : RootFixed H F r f) : f ∈ coefS H F X := by
  obtain ⟨⟨g, hg⟩, hbd, hother⟩ := h
  refine Submodule.mem_iInf _ |>.2 fun c => ?_
  by_cases hc : c ∈ H.comp r
  · have hcc : H.comp c = H.comp r := comp_eq_of_mem hc
    have hout : outside H c = outside H r := by
      funext ϕ v
      simp only [outside, hcc]
    by_cases hne : (F ∩ H.comp c).Nonempty
    · rw [mem_compCoef_of_nonempty hne]
      set c' := (F ∩ H.comp c).min' hne with hc'
      refine ⟨fun ϕ => if r ∈ treeComp H ϕ c' then f ϕ else 0,
        ⟨fun w o => if r ∈ w.1 then g w o else 0, fun ϕ => ?_⟩, fun ϕ => ?_⟩
      · change (if r ∈ treeComp H ϕ c' then f ϕ else 0) =
          if r ∈ (fixedData H ϕ c').1 then g (fixedData H ϕ c') (outside H c ϕ) else 0
        change _ = if r ∈ treeComp H ϕ c' then _ else _
        split_ifs with hr
        · rw [hg ϕ, fixedData_eq_of_mem hr, hout]
        · rfl
      · by_cases hf : f ϕ = 0
        · simp [hf]
        · have hsub := hbd ϕ hf
          have hc'm : c' ∈ treeComp H ϕ r := by
            have hmem : c' ∈ F ∩ H.comp c := Finset.min'_mem _ hne
            rw [hcc] at hmem
            exact hsub hmem
          have heq := treeComp_eq_of_mem hc'm
          have hr : r ∈ treeComp H ϕ c' := by rw [heq]; exact mem_treeComp_self H ϕ r
          have hsub' : F ∩ H.comp c ⊆ treeComp H ϕ c' := by rw [heq, hcc]; exact hsub
          rw [ite_eq_left hsub']
          exact (ite_eq_left hr).symm
    · rw [mem_compCoef_of_not_nonempty hne]
      refine ⟨fun u => if u = r then f else 0, fun u => ?_, fun ϕ => ?_⟩
      · by_cases hu : u = r
        · subst hu
          refine ⟨g, fun ϕ => ?_⟩
          simp only [ite_true]
          rw [hg ϕ, hout]
        · simp only [hu, ite_false]
          exact FixedFun.zero H c u
      · rw [Finset.sum_eq_single r (fun u _ hu => by simp [hu])
          (fun hr => absurd (hcc ▸ mem_comp_self H r) hr)]
        simp
  · exact hother c hc

/-! From worker INSA. -/

section
variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]
variable {m : ℕ} {X : Type} [Fintype X]

/-! ### Basic facts (graph geometry of a rooted component; copied from the private WT4 helpers) -/

/-- `V_bd` is an admissible boundary set. -/
private theorem insa_isBdSet_bdPts (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) :
    IsBdSet n ℓ (bdPts n ℓ) := by
  refine ⟨subset_rfl, fun x hx => ?_⟩
  simp only [bdPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx
  obtain ⟨v, hv, hc⟩ := hx
  refine Finset.mem_sdiff.2 ⟨?_, fun hw => ?_⟩
  · simp only [regionPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨v, hv, by omega⟩
  · simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hw
    obtain ⟨v', hv', hc'⟩ := hw
    rw [hv] at hv'
    obtain rfl := Option.some.inj hv'
    omega

private theorem insa_condDist_nonneg {B : Finset (Pt n)} (H : AbsForest n m)
    (F : Finset (Fin m)) (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  unfold condDist
  refine div_nonneg ?_ (Finset.sum_nonneg fun ψ _ => ?_)
  · split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl
  · split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl

private theorem insa_mem_comp_iff {H : AbsForest n m} {a v : Fin m} :
    v ∈ H.comp a ↔ H.graph.Reachable a v := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem insa_mem_desc_iff {H : AbsForest n m} {a v w : Fin m} :
    w ∈ desc H a v ↔
      H.graph.Reachable a w ∧ H.graph.dist a w = H.graph.dist a v + H.graph.dist v w := by
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem insa_desc_subset_comp {H : AbsForest n m} {a v : Fin m} :
    desc H a v ⊆ H.comp a := by
  intro w hw
  exact insa_mem_comp_iff.2 (insa_mem_desc_iff.1 hw).1

private theorem insa_path_length {H : AbsForest n m} {u v : Fin m} {p : H.graph.Walk u v}
    (hp : p.IsPath) : p.length = H.graph.dist u v := by
  have hG : H.graph.IsAcyclic := H.acyclic
  obtain ⟨q, hq, hql⟩ := p.reachable.exists_path_of_dist
  have := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [show p = q from congrArg Subtype.val this, hql]

private theorem insa_dist_adj {H : AbsForest n m} {a z z' : Fin m} (hz : H.graph.Reachable a z)
    (h : H.graph.Adj z z') :
    H.graph.dist a z' = H.graph.dist a z + 1 ∨ H.graph.dist a z = H.graph.dist a z' + 1 := by
  obtain ⟨P, hP, hPl⟩ := hz.exists_path_of_dist
  by_cases hz' : z' ∈ P.support
  · right
    have h1 := insa_path_length (hP.takeUntil hz')
    have h2 := insa_path_length (hP.dropUntil hz')
    have h3 : H.graph.dist z' z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    have h4 := congrArg SimpleGraph.Walk.length (P.take_spec hz')
    rw [SimpleGraph.Walk.length_append] at h4
    omega
  · left
    have := insa_path_length (hP.concat hz' h)
    rw [SimpleGraph.Walk.length_concat] at this
    omega

private theorem insa_isParent_unique {H : AbsForest n m} {a p p' v : Fin m}
    (hp : IsParent H a p v) (hp' : IsParent H a p' v) : p = p' := by
  have hG : H.graph.IsAcyclic := H.acyclic
  have hrv : H.graph.Reachable a v :=
    SimpleGraph.Reachable.of_dist_ne_zero (by have := hp.2; omega)
  obtain ⟨P, hP, hPl⟩ := (hrv.trans hp.1.symm.reachable).exists_path_of_dist
  obtain ⟨P', hP', hP'l⟩ := (hrv.trans hp'.1.symm.reachable).exists_path_of_dist
  have hv : v ∉ P.support := by
    intro hv
    have := SimpleGraph.dist_le (P.takeUntil v hv)
    have := P.length_takeUntil_le_length hv
    have := hp.2
    omega
  have hv' : v ∉ P'.support := by
    intro hv
    have := SimpleGraph.dist_le (P'.takeUntil v hv)
    have := P'.length_takeUntil_le_length hv
    have := hp'.2
    omega
  have := (hG.subsingleton_path a v).elim ⟨_, hP.concat hv hp.1⟩ ⟨_, hP'.concat hv' hp'.1⟩
  have h2 := congrArg (fun q : H.graph.Path a v => q.1.penultimate) this
  simpa using h2

private theorem insa_mem_desc_self {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a) :
    v ∈ desc H a v :=
  insa_mem_desc_iff.2 ⟨insa_mem_comp_iff.1 hv, by simp⟩

private theorem insa_root_not_mem_desc {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a)
    (hva : v ≠ a) : a ∉ desc H a v := by
  intro h
  rw [insa_mem_desc_iff, SimpleGraph.dist_self] at h
  exact hva ((insa_mem_comp_iff.1 hv).dist_eq_zero_iff.1 (by omega)).symm

/-- The only edge leaving the descendants of `v` is the edge to the parent of `v`. -/
private theorem insa_eq_of_adj_desc {H : AbsForest n m} {a v z z' : Fin m} (hv : v ∈ H.comp a)
    (hz' : z' ∈ desc H a v) (hz : z ∉ desc H a v) (h : H.graph.Adj z z') :
    z' = v ∧ IsParent H a z v := by
  have hrv : H.graph.Reachable a v := insa_mem_comp_iff.1 hv
  have hz'' := insa_mem_desc_iff.1 hz'
  have hrz : H.graph.Reachable a z := hz''.1.trans h.symm.reachable
  have hvz' : H.graph.Reachable v z' := hrv.symm.trans hz''.1
  rcases insa_dist_adj hz''.1 h.symm with h1 | h1
  · exfalso
    refine hz (insa_mem_desc_iff.2 ⟨hrz, le_antisymm (hrv.dist_triangle_left z) ?_⟩)
    have h2 := hvz'.dist_triangle_left z
    have h3 : H.graph.dist z' z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    omega
  · have hpar : IsParent H a z z' := ⟨h, h1.symm⟩
    by_cases hz'v : z' = v
    · subst hz'v
      exact ⟨rfl, hpar⟩
    exfalso
    obtain ⟨W, hW⟩ := hvz'.symm.exists_walk_length_eq_dist
    cases W with
    | nil => exact hz'v rfl
    | cons hq W' =>
      rename_i q
      have h2 := SimpleGraph.dist_le W'
      rw [SimpleGraph.Walk.length_cons] at hW
      rw [SimpleGraph.dist_comm] at h2 hW
      have hrq : H.graph.Reachable a q := hz''.1.trans hq.reachable
      have h3 := hrv.dist_triangle_left q
      have h4 := hrq.dist_triangle_left z'
      have h5 : H.graph.dist q z' = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hq.symm
      have hq' : IsParent H a q z' := ⟨hq.symm, by omega⟩
      have := insa_isParent_unique hpar hq'
      subst this
      exact hz (insa_mem_desc_iff.2 ⟨hrq, by omega⟩)

private theorem insa_treeGraph_adj {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : (treeGraph H ψ).Adj z z') :
    H.graph.Adj z z' ∧ ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n) := by
  simp only [treeGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, ⟨α, h1, h2⟩ | ⟨α, h1, h2⟩⟩ := h
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨α, h1⟩⟩,
      h2⟩
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inr ⟨α, h1⟩⟩,
      fun hw => h2 ⟨hw.2, hw.1⟩⟩

private theorem insa_treeGraph_adj_of {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : H.graph.Adj z z') (hw : ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n)) :
    (treeGraph H ψ).Adj z z' := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  simp only [treeGraph, SimpleGraph.fromRel_adj]
  obtain ⟨hne, ⟨α, h1⟩ | ⟨α, h1⟩⟩ := h
  · exact ⟨hne, Or.inl ⟨α, h1, hw⟩⟩
  · exact ⟨hne, Or.inr ⟨α, h1, fun hw' => hw ⟨hw'.2, hw'.1⟩⟩⟩

private theorem insa_reach_closed {G : SimpleGraph (Fin m)} {P : Fin m → Prop}
    (hP : ∀ z z', P z → G.Adj z z' → P z') {u w : Fin m} (hu : P u) (h : G.Reachable u w) :
    P w := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact hu
  | cons h W ih => exact ih (hP _ _ hu h)

private theorem insa_treeGraph_adj_desc_iff {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v z z' : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (h : (treeGraph H ψ).Adj z z') :
    z ∈ desc H a v ↔ z' ∈ desc H a v := by
  obtain ⟨hadj, hnw⟩ := insa_treeGraph_adj h
  constructor
  · intro hz
    by_contra hz'
    obtain ⟨h1, hpar⟩ := insa_eq_of_adj_desc hv hz hz' hadj.symm
    have h2 := insa_isParent_unique hp hpar
    subst h1 h2
    exact hnw ⟨hw.2, hw.1⟩
  · intro hz'
    by_contra hz
    obtain ⟨h1, hpar⟩ := insa_eq_of_adj_desc hv hz' hz hadj
    have h2 := insa_isParent_unique hp hpar
    subst h1 h2
    exact hnw hw

private theorem insa_mem_desc_iff_of_mem_treeComp {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v y z : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hz : z ∈ treeComp H ψ y) :
    z ∈ desc H a v ↔ y ∈ desc H a v := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact insa_reach_closed (P := fun z => z ∈ desc H a v ↔ y ∈ desc H a v)
    (fun z z' hz h => (insa_treeGraph_adj_desc_iff hv hp hw h).symm.trans hz) Iff.rfl hz

/-- Across a weld at the parent edge of `w`, the root is not in the tree component of `w`. -/
private theorem insa_root_not_mem_treeComp {H : AbsForest n m} {ϕ : Fin m → Pt n} {r w : Fin m}
    (hw : w ∈ H.comp r) (hwr : w ≠ r) (h : CrossesWeld H ϕ r w) : r ∉ treeComp H ϕ w := by
  obtain ⟨p, hp, hpw⟩ := h
  intro hr
  exact insa_root_not_mem_desc hw hwr
    ((insa_mem_desc_iff_of_mem_treeComp hw hp hpw hr).2 (insa_mem_desc_self hw))

/-- A vertex of the fixed set outside the tree component is across a weld. -/
private theorem insa_weld_of_mem_fixSet {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m}
    (hv : v ∈ fixSet H ϕ u) (hv' : v ∉ treeComp H ϕ u) : ϕ v ∈ weldPts n := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with hv | ⟨w, hw, hwv⟩
  · exact absurd hv hv'
  · by_contra hn
    refine hv' ?_
    have hadj := insa_treeGraph_adj_of (ψ := ϕ) hwv fun h => hn h.2
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans hadj.reachable

/-- If a vertex of the component is outside the tree component, some vertex is in `V_weld`. -/
private theorem insa_exists_weld {H : AbsForest n m} {ϕ : Fin m → Pt n} {u r : Fin m}
    (hr : r ∈ H.comp u) (hr' : r ∉ treeComp H ϕ u) : ∃ y, ϕ y ∈ weldPts n := by
  by_contra hno
  simp only [not_exists] at hno
  refine hr' (insa_reach_closed (G := H.graph) (P := fun z => z ∈ treeComp H ϕ u)
    (fun z z' hz h => ?_) (mem_treeComp_self H ϕ u) (insa_mem_comp_iff.1 hr))
  by_contra hz'
  have hf : z' ∈ fixSet H ϕ u := by
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨z, hz, h⟩
  exact hno z' (insa_weld_of_mem_fixSet hf hz')

/-- The tree component is symmetric. -/
private theorem insa_mem_treeComp_comm {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m} :
    v ∈ treeComp H ϕ u ↔ u ∈ treeComp H ϕ v := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem insa_root_mem_fixSet (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    u ∈ fixSet H ϕ u :=
  treeComp_subset_fixSet H ϕ u (mem_treeComp_self H ϕ u)

private theorem insa_not_mem_comp {H : AbsForest n m} {a c z : Fin m} (hc : c ∉ H.comp a)
    (hz : z ∈ H.comp a) : z ∉ H.comp c := by
  intro hz'
  have h1 : H.comp c = H.comp a := (comp_eq_of_mem hz').symm.trans (comp_eq_of_mem hz)
  exact hc (h1 ▸ mem_comp_self H c)

private theorem insa_outside_eq_iff {H : AbsForest n m} {c : Fin m} {ϕ ψ : Fin m → Pt n} :
    outside H c ϕ = outside H c ψ ↔ ∀ w ∉ H.comp c, ϕ w = ψ w := by
  constructor
  · intro h w hw
    have := congrFun h w
    simp only [outside, ite_eq_right hw] at this
    exact Option.some_injective _ this
  · intro h
    funext w
    simp only [outside]
    split_ifs with hw
    · rfl
    · rw [h w hw]

/-- A function determined by the fixed data of `u` and the outside of the component of `c` is a
function of them. -/
private theorem insa_fixedFun_of_det {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ ϕ ϕ', fixedData H ϕ u = fixedData H ϕ' u → outside H c ϕ = outside H c ϕ' →
      f ϕ = f ϕ') : FixedFun H c u f := by
  refine ⟨fun w o => if hx : ∃ ϕ, fixedData H ϕ u = w ∧ outside H c ϕ = o then f hx.choose
    else 0, fun ϕ => ?_⟩
  have hx : ∃ ϕ', fixedData H ϕ' u = fixedData H ϕ u ∧ outside H c ϕ' = outside H c ϕ :=
    ⟨ϕ, rfl, rfl⟩
  beta_reduce
  rw [dite_eq_left hx]
  exact (h _ _ hx.choose_spec.1 hx.choose_spec.2).symm

private theorem insa_det_of_fixedFun {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f) {ϕ ϕ' : Fin m → Pt n}
    (h1 : fixedData H ϕ u = fixedData H ϕ' u) (h2 : outside H c ϕ = outside H c ϕ') :
    f ϕ = f ϕ' := by
  obtain ⟨h, hh⟩ := hf
  rw [hh, hh, h1, h2]

/-- A function of the assignment on the component of `a` is a function of the outside of any
other component. -/
private theorem insa_exists_outside_fun {H : AbsForest n m} {a c : Fin m} (hc : c ∉ H.comp a)
    (θ : (Fin m → Pt n) → ℂ) (hθ : ∀ ϕ ϕ', (∀ z ∈ H.comp a, ϕ z = ϕ' z) → θ ϕ = θ ϕ') :
    ∃ θ' : (Fin m → Option (Pt n)) → ℂ, ∀ ϕ, θ ϕ = θ' (outside H c ϕ) := by
  refine ⟨fun o => if h : ∃ ϕ, outside H c ϕ = o then θ h.choose else 0, fun ϕ => ?_⟩
  have hex : ∃ ϕ', outside H c ϕ' = outside H c ϕ := ⟨ϕ, rfl⟩
  beta_reduce
  rw [dite_eq_left hex]
  exact hθ _ _ fun z hz =>
    (insa_outside_eq_iff.1 hex.choose_spec z (insa_not_mem_comp hc hz)).symm

/-- Multiplication by a function of the assignment on the component of `a` keeps the coefficient
space of every other component. -/
private theorem insa_smul_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)} {a c : Fin m}
    (hc : c ∉ H.comp a) (θ : (Fin m → Pt n) → ℂ)
    (hθ : ∀ ϕ ϕ', (∀ z ∈ H.comp a, ϕ z = ϕ' z) → θ ϕ = θ ϕ')
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ compCoef H F c X) :
    (fun ϕ => θ ϕ • g ϕ) ∈ compCoef H F c X := by
  obtain ⟨θ', hθ'⟩ := insa_exists_outside_fun hc θ hθ
  have : (fun ϕ => θ ϕ • g ϕ) = fun ϕ => θ' (outside H c ϕ) • g ϕ :=
    funext fun ϕ => by rw [hθ' ϕ]
  rw [this]
  exact compCoef_smul_outside θ' hg

/-! ### The `Q`-bound on the classes of `FixedEv` (Lemma 4.3) -/

/-- Comparison of two sums class by class (the classes of `FixedEv H · u`). -/
private theorem insa_sum_le_of_fixedEv (H : AbsForest n m) (u : Fin m)
    {a b : (Fin m → Pt n) → ℝ}
    (h : ∀ ϕ₀, ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then a ϕ else 0) ≤
      ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then b ϕ else 0)) :
    ∑ ϕ, a ϕ ≤ ∑ ϕ, b ϕ := by
  set key : (Fin m → Pt n) → FixedData n m × (Fin m → Option (Pt n)) :=
    fun ϕ => (fixedData H ϕ u, outside H u ϕ) with hkey
  have hiff : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ ↔ key ϕ = key ϕ₀ := by
    intro ϕ₀ ϕ
    simp only [hkey, Prod.mk.injEq, FixedEv, insa_outside_eq_iff]
  rw [← Finset.sum_fiberwise Finset.univ key a, ← Finset.sum_fiberwise Finset.univ key b]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : ∃ ϕ₀, key ϕ₀ = k
  · obtain ⟨ϕ₀, rfl⟩ := hk
    have e : ∀ c : (Fin m → Pt n) → ℝ, ∑ ϕ ∈ Finset.univ with key ϕ = key ϕ₀, c ϕ =
        ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then c ϕ else 0) := by
      intro c
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ϕ _ => by simp only [hiff]
    rw [e, e]
    exact h ϕ₀
  · have e : ∀ c : (Fin m → Pt n) → ℝ, ∑ ϕ ∈ Finset.univ with key ϕ = k, c ϕ = 0 := by
      intro c
      exact Finset.sum_eq_zero fun ϕ hϕ => absurd ⟨ϕ, (Finset.mem_filter.1 hϕ).2⟩ hk
    rw [e, e]

/-- **The point bound on one class** [WT26, Lemma 4.3]: given the fixed data of `u` and the
outside of its component, a vertex `r ∉ C^tree_u` of the component is either across a weld
(`Q ≤ c₀`) or free (probability `≤ 8/N` at each point). -/
private theorem insa_class_point (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m))
    {u r : Fin m} (ϕ₀ : Fin m → Pt n) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) (hr : r ∈ H.comp u)
    (hr' : r ∉ treeComp H ϕ₀ u) (Q : Pt n → ℝ) (S c₀ : ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (hS : ∑ x, Q x ≤ S) (hc : ∀ x ∈ weldPts n, Q x ≤ c₀) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) else 0) ≤
      (8 / 2 ^ n * S + c₀) *
        ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0) := by
  set M := ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun ϕ _ => by
    split_ifs
    · exact insa_condDist_nonneg H F ϕ
    · exact le_rfl
  have hc0 : 0 ≤ c₀ := by
    obtain ⟨y, hy⟩ := insa_exists_weld hr hr'
    exact (hQ _).trans (hc _ hy)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun x _ => hQ x).trans hS
  have hN : (0 : ℝ) ≤ 8 / 2 ^ n := by positivity
  by_cases hfix : r ∈ fixSet H ϕ₀ u
  · have hw := insa_weld_of_mem_fixSet hfix hr'
    have e : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) else 0) =
        Q (ϕ₀ r) * M := by
      rw [hM, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      split_ifs with h
      · rw [(fixedEv_iff.1 h).1 r hfix, mul_comm]
      · rw [mul_zero]
    rw [e]
    calc Q (ϕ₀ r) * M ≤ c₀ * M := mul_le_mul_of_nonneg_right (hc _ hw) hM0
      _ ≤ (8 / 2 ^ n * S + c₀) * M := by nlinarith [mul_nonneg (mul_nonneg hN hS0) hM0]
  · have hB := insa_isBdSet_bdPts (n := n) hℓ2 hℓn
    have e : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) else 0) =
        ∑ x, Q x * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ r = x then
          condDist ℓ H (bdPts n ℓ) F ϕ else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      split_ifs with h
      · rw [Finset.sum_eq_single (ϕ r) (fun x _ hx => by simp [h, Ne.symm hx]) (by simp)]
        simp [h, mul_comm]
      · simp [h]
    rw [e]
    calc ∑ x, Q x * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ r = x then
          condDist ℓ H (bdPts n ℓ) F ϕ else 0)
        ≤ ∑ x, Q x * (8 / 2 ^ n * M) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (lemma_4_3_point hn hℓ2 hℓn hB H hm F ϕ₀ u hF hr hfix x)
            (hQ x)
      _ = (∑ x, Q x) * (8 / 2 ^ n) * M := by rw [← Finset.sum_mul]; ring
      _ ≤ S * (8 / 2 ^ n) * M := by gcongr
      _ ≤ (8 / 2 ^ n * S + c₀) * M := by nlinarith [mul_nonneg hc0 hM0]

/-- **The `Q`-bound for one function of `W^fix_u`** (`u` in the component of `r`): if `G` is a
function of the fixed data of `u` and the outside, and `G ≠ 0` forces `F ∩ U ⊆ C^tree_u` and
`r ∉ C^tree_u`, then `E_μ[Q(X_r) ‖G‖²] ≤ (8 S/N + c₀) E_μ[‖G‖²]`. -/
private theorem insa_class_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m))
    {r u : Fin m} (hu : u ∈ H.comp r) {G : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hG : FixedFun H r u G)
    (hG0 : ∀ ϕ₀, G ϕ₀ ≠ 0 → F ∩ H.comp u ⊆ treeComp H ϕ₀ u ∧ r ∉ treeComp H ϕ₀ u)
    (Q : Pt n → (Fin m → Option (Pt n)) → ℝ) (S c₀ : ℝ) (hQ : ∀ x o, 0 ≤ Q x o)
    (hS : ∀ o, ∑ x, Q x o ≤ S) (hc : ∀ x ∈ weldPts n, ∀ o, Q x o ≤ c₀) :
    ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) * ‖G ϕ‖ ^ 2 ≤
      (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖G ϕ‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine insa_sum_le_of_fixedEv H u fun ϕ₀ => ?_
  have hcu : H.comp u = H.comp r := comp_eq_of_mem hu
  have hcl : ∀ ϕ, FixedEv H ϕ₀ u ϕ → G ϕ = G ϕ₀ ∧ outside H r ϕ = outside H r ϕ₀ := by
    intro ϕ hϕ
    have ho : outside H r ϕ = outside H r ϕ₀ :=
      insa_outside_eq_iff.2 fun w hw => hϕ.2 w (by rwa [hcu])
    exact ⟨insa_det_of_fixedFun hG hϕ.1 ho, ho⟩
  have e1 : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then
      condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) * ‖G ϕ‖ ^ 2 else 0) =
      ‖G ϕ₀‖ ^ 2 * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then
        condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ₀) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with h
    · rw [(hcl ϕ h).1, (hcl ϕ h).2]
      ring
    · rw [mul_zero]
  have e2 : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then
      (8 / 2 ^ n * S + c₀) * (condDist ℓ H (bdPts n ℓ) F ϕ * ‖G ϕ‖ ^ 2) else 0) =
      ‖G ϕ₀‖ ^ 2 * ((8 / 2 ^ n * S + c₀) *
        ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with h
    · rw [(hcl ϕ h).1]
      ring
    · rw [mul_zero, mul_zero]
  rw [e1, e2]
  by_cases h0 : G ϕ₀ = 0
  · simp [h0]
  · obtain ⟨hF, hr'⟩ := hG0 ϕ₀ h0
    have hr : r ∈ H.comp u := hcu ▸ mem_comp_self H r
    exact mul_le_mul_of_nonneg_left (insa_class_point hn hℓ2 hℓn H hm F ϕ₀ hF hr hr'
      (fun x => Q x (outside H r ϕ₀)) S c₀ (fun x => hQ x _) (hS _) (fun x hx => hc x hx _))
      (sq_nonneg _)

/-! ### Orthogonality of a decomposition with weights -/

/-- **Pythagoras for a decomposition** [WT26, Lemma 4.4]: for a weight `q` depending only on the
fixed data of the root and on the outside, the weighted norm of a partial sum of the terms is the
sum of the weighted norms of the terms (`weldDecomp_orthogonal`). -/
private theorem insa_weighted_sum {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {r : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F r f fv)
    {T : Finset (Fin m)} (hT : T ⊆ H.comp r)
    (q : FixedData n m → (Fin m → Option (Pt n)) → ℝ) :
    ∑ ϕ, condDist ℓ H B F ϕ * q (fixedData H ϕ r) (outside H r ϕ) * ‖∑ w ∈ T, fv w ϕ‖ ^ 2 =
      ∑ w ∈ T, ∑ ϕ, condDist ℓ H B F ϕ * q (fixedData H ϕ r) (outside H r ϕ) *
        ‖fv w ϕ‖ ^ 2 := by
  have key : ∀ x : EuclideanSpace ℂ X, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, key, sum_inner, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single v (fun w hw hwv => weldDecomp_orthogonal h (hT hw)
    (hT hv) hwv (fun W o => ((q W o : ℝ) : ℂ))) (fun h' => absurd hv h')]

/-! ### Case `F ∩ U ≠ ∅` -/

/-- **The root split when the component of `r` has boundary vertices** [WT26, (65)]:
`f_r = 1[r ∈ C^tree_c] f`, `g = 1[r ∉ C^tree_c] f` for the least `c ∈ F ∩ U`. -/
private theorem insa_split_nonempty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m)) (r : Fin m)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hne : (F ∩ H.comp r).Nonempty) :
    ∃ fr g : (Fin m → Pt n) → EuclideanSpace ℂ X,
      RootFixed H F r fr ∧
      (∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fr ϕ + g ϕ) ∧
      ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fr ϕ‖ ^ 2 +
          ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2 ≤
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 ∧
      (∀ (Q : Pt n → (Fin m → Option (Pt n)) → ℝ) (S c₀ : ℝ), (∀ x o, 0 ≤ Q x o) →
        (∀ o, ∑ x, Q x o ≤ S) → (∀ x ∈ weldPts n, ∀ o, Q x o ≤ c₀) →
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) * ‖g ϕ‖ ^ 2 ≤
          (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2) ∧
      ∀ c ∉ H.comp r, RootFixed H F c f → RootFixed H F c fr := by
  set c₁ := (F ∩ H.comp r).min' hne with hc₁def
  have hc₁ : c₁ ∈ H.comp r := (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
  have hcc : H.comp c₁ = H.comp r := comp_eq_of_mem hc₁
  obtain ⟨g₀, hg₀, hfg₀⟩ := (mem_compCoef_of_nonempty hne).1 ((Submodule.mem_iInf _).1 hf r)
  rw [← hc₁def] at hg₀ hfg₀
  set θ : (Fin m → Pt n) → ℂ := fun ϕ => if r ∈ treeComp H ϕ c₁ then 1 else 0 with hθdef
  have hθ : ∀ ϕ ϕ', (∀ z ∈ H.comp r, ϕ z = ϕ' z) → θ ϕ = θ ϕ' := by
    intro ϕ ϕ' h
    simp only [hθdef, treeComp_congr (u := c₁) fun v hv => h v (hcc ▸ hv)]
  refine ⟨fun ϕ => θ ϕ • f ϕ, fun ϕ => (1 - θ ϕ) • f ϕ, ?_⟩
  have hR : RootFixed H F r fun ϕ => θ ϕ • f ϕ := by
    refine ⟨insa_fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_, fun ϕ hϕ => ?_, fun c hc =>
      insa_smul_mem_compCoef hc θ hθ ((Submodule.mem_iInf _).1 hf c)⟩
    · by_cases hr : r ∈ treeComp H ϕ c₁
      · have hc' : c₁ ∈ treeComp H ϕ' r := by
          have := insa_mem_treeComp_comm.1 hr
          change c₁ ∈ (fixedData H ϕ' r).1
          rwa [← h1]
        have hr' : r ∈ treeComp H ϕ' c₁ := insa_mem_treeComp_comm.2 hc'
        have hT : treeComp H ϕ c₁ = treeComp H ϕ' c₁ := by
          rw [treeComp_eq_of_mem (insa_mem_treeComp_comm.1 hr), treeComp_eq_of_mem hc']
          exact congrArg Prod.fst h1
        have hW : fixedData H ϕ c₁ = fixedData H ϕ' c₁ := by
          rw [fixedData_eq_of_mem (insa_mem_treeComp_comm.1 hr), fixedData_eq_of_mem hc', h1]
        simp only [hθdef, ite_eq_left hr, ite_eq_left hr', hfg₀ ϕ, hfg₀ ϕ', hT,
          insa_det_of_fixedFun hg₀ hW h2]
      · have hr' : r ∉ treeComp H ϕ' c₁ := by
          intro h
          refine hr (insa_mem_treeComp_comm.2 ?_)
          change c₁ ∈ (fixedData H ϕ r).1
          rw [h1]
          exact insa_mem_treeComp_comm.1 h
        simp only [hθdef, ite_eq_right hr, ite_eq_right hr', zero_smul]
    · have hr : r ∈ treeComp H ϕ c₁ := by
        by_contra hr
        simp [hθdef, hr] at hϕ
      have hfϕ : f ϕ ≠ 0 := fun h => hϕ (by simp only [h, smul_zero])
      have hsub : F ∩ H.comp r ⊆ treeComp H ϕ c₁ := by
        by_contra hs
        rw [hfg₀ ϕ, ite_eq_right hs] at hfϕ
        exact hfϕ rfl
      rwa [← treeComp_eq_of_mem (insa_mem_treeComp_comm.1 hr)]
  refine ⟨hR, fun ϕ _ => by rw [← add_smul, add_sub_cancel, one_smul], ?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun ϕ _ => ?_)
    rw [← mul_add]
    congr 1
    by_cases hr : r ∈ treeComp H ϕ c₁ <;> simp [hθdef, hr]
  · intro Q S c₀ hQ hS hc
    refine insa_class_bound hn hℓ2 hℓn H hm F hc₁ (insa_fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_)
      (fun ϕ₀ h0 => ?_) Q S c₀ hQ hS hc
    · have hT : treeComp H ϕ c₁ = treeComp H ϕ' c₁ := congrArg Prod.fst h1
      simp only [hθdef, hfg₀ ϕ, hfg₀ ϕ', hT, insa_det_of_fixedFun hg₀ h1 h2]
    · have hr : r ∉ treeComp H ϕ₀ c₁ := by
        intro hr
        simp [hθdef, hr] at h0
      have hfϕ : f ϕ₀ ≠ 0 := fun h => h0 (by simp only [h, smul_zero])
      refine ⟨?_, hr⟩
      rw [hcc]
      by_contra hs
      rw [hfg₀ ϕ₀, ite_eq_right hs] at hfϕ
      exact hfϕ rfl
  · intro c hc hRc
    obtain ⟨θ', hθ'⟩ := insa_exists_outside_fun hc θ hθ
    refine ⟨?_, fun ϕ hϕ => hRc.2.1 ϕ fun h => hϕ (by simp only [h, smul_zero]), fun c' _ =>
      (Submodule.mem_iInf _).1 (RootFixed.mem_coefS hR) c'⟩
    have e : (fun ϕ => θ ϕ • f ϕ) =
        fun ϕ => (fun (_ : FixedData n m) o => θ' o) (fixedData H ϕ c) (outside H c ϕ) • f ϕ :=
      funext fun ϕ => by rw [hθ' ϕ]
    rw [e]
    exact FixedFun.smul_fixed hRc.1 (fun _ o => θ' o)

/-! ### Case `F ∩ U = ∅`: a linear, section-wise choice of the Lemma 4.4 decomposition -/

/-- The assignment `χ` on `U` and `ψ` elsewhere. -/
private def insa_pin (U : Finset (Fin m)) (ψ χ : Fin m → Pt n) : Fin m → Pt n :=
  fun v => if v ∈ U then χ v else ψ v

private theorem insa_pin_of_mem {U : Finset (Fin m)} {ψ χ : Fin m → Pt n} {v : Fin m}
    (hv : v ∈ U) : insa_pin U ψ χ v = χ v := by
  simp [insa_pin, hv]

private theorem insa_pin_of_not_mem {U : Finset (Fin m)} {ψ χ : Fin m → Pt n} {v : Fin m}
    (hv : v ∉ U) : insa_pin U ψ χ v = ψ v := by
  simp [insa_pin, hv]

private theorem insa_pin_pin_self (U : Finset (Fin m)) (ϕ ψ : Fin m → Pt n) :
    insa_pin U ϕ (insa_pin U ψ ϕ) = ϕ := by
  funext v
  by_cases hv : v ∈ U <;> simp [insa_pin, hv]

/-- The decompositions `(k, (k_v)_v)` of [WT26, Lemma 4.4] of the elements `k` of the coefficient
space of the component of `r`: a submodule (`IsWeldDecomp.add`, `IsWeldDecomp.smul_outside`). -/
private def insa_decSub (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (r : Fin m) (X : Type) [Fintype X] :
    Submodule ℂ (((Fin m → Pt n) → EuclideanSpace ℂ X) ×
      (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X)) where
  carrier := {p | p.1 ∈ compCoef H F r X ∧ IsWeldDecomp ℓ H B F r p.1 p.2}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => by simp, fun v _ => FixedFun.zero H r v,
    fun _ _ _ _ h => (h rfl).elim, fun _ _ _ _ => by simp⟩
  smul_mem' c _ hp := ⟨Submodule.smul_mem _ c hp.1, hp.2.smul_outside fun _ => c⟩

/-- **A linear choice of the Lemma 4.4 decomposition**: a linear map `L` on all coefficient
functions with `IsWeldDecomp (k, L k)` for every `k` in the coefficient space of the component of
`r` (a linear right inverse of the projection of the decompositions onto `k`, extended
linearly). -/
private theorem insa_exists_linear_decomp (H : AbsForest n m) (B : Finset (Pt n))
    (F : Finset (Fin m)) (r : Fin m) (hF : ¬ (F ∩ H.comp r).Nonempty) :
    ∃ L : ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ]
        (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X),
      ∀ k ∈ compCoef H F r X, IsWeldDecomp ℓ H B F r k (L k) := by
  set D := insa_decSub ℓ H B F r X
  let π : D →ₗ[ℂ] compCoef H F r X :=
    LinearMap.codRestrict _ ((LinearMap.fst ℂ _ _).comp D.subtype) fun p => p.2.1
  have hπ : LinearMap.range π = ⊤ := by
    refine LinearMap.range_eq_top.2 fun k => ?_
    have hdisj : Disjoint F (H.comp r) :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hF)
    obtain ⟨fv, hfv, -⟩ := lemma_4_4 (ℓ := ℓ) H B F r hdisj k.2
    exact ⟨⟨(k.1, fv), k.2, hfv⟩, rfl⟩
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective hπ
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((LinearMap.snd ℂ _ _).comp (D.subtype.comp s))
  refine ⟨L, fun k hk => ?_⟩
  have h1 : L k = (s ⟨k, hk⟩).val.2 := LinearMap.congr_fun hL ⟨k, hk⟩
  have h2 : (s ⟨k, hk⟩).val.1 = k := congrArg Subtype.val (LinearMap.congr_fun hs ⟨k, hk⟩)
  have h3 := (s ⟨k, hk⟩).2.2
  rw [h1]
  rwa [h2] at h3

private theorem insa_closed_comp (H : AbsForest n m) (r : Fin m) :
    ∀ u v, u ∈ H.comp r → H.graph.Adj u v → v ∈ H.comp r :=
  fun _ _ hu h => mem_comp_of_adj hu h

private theorem insa_closed_compl (H : AbsForest n m) (r : Fin m) :
    ∀ u v, u ∈ (H.comp r)ᶜ → H.graph.Adj u v → v ∈ (H.comp r)ᶜ := by
  intro u v hu h
  simp only [Finset.mem_compl] at hu ⊢
  exact fun hv => hu (mem_comp_of_adj hv h.symm)

/-- `μ` is a product over the component `U` of `r` and its complement. -/
private theorem insa_condDist_pin (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (r : Fin m) (ψ ϕ : Fin m → Pt n) :
    condDist ℓ H B F (insa_pin (H.comp r) ψ ϕ) =
      compWeight ℓ H B F (H.comp r) ϕ * compWeight ℓ H B F (H.comp r)ᶜ ψ /
        ∑ χ, (if bdSet B χ = F then refWeight ℓ H χ else 0) := by
  rw [condDist_eq_compWeight (insa_closed_comp H r),
    compWeight_congr (insa_closed_comp H r) fun v hv => insa_pin_of_mem hv,
    compWeight_congr (insa_closed_compl H r) fun v hv =>
      insa_pin_of_not_mem (Finset.mem_compl.1 hv)]

private theorem insa_condDist_pin_pos {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {r : Fin m} {ψ ϕ : Fin m → Pt n} (hψ : 0 < condDist ℓ H B F ψ)
    (hϕ : 0 < condDist ℓ H B F ϕ) : 0 < condDist ℓ H B F (insa_pin (H.comp r) ψ ϕ) := by
  rw [insa_condDist_pin]
  rw [condDist_eq_compWeight (insa_closed_comp H r)] at hϕ hψ
  have hZ0 : (0 : ℝ) ≤ ∑ χ, (if bdSet B χ = F then refWeight ℓ H χ else 0) :=
    Finset.sum_nonneg fun χ _ => by
      split_ifs
      · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
      · exact le_rfl
  have hZ : 0 < ∑ χ, (if bdSet B χ = F then refWeight ℓ H χ else 0) := by
    rcases hZ0.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hϕ
      exact absurd hϕ (lt_irrefl 0)
  have hA : 0 < compWeight ℓ H B F (H.comp r) ϕ := by
    rcases (compWeight_nonneg H B F (H.comp r) ϕ).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, zero_div] at hϕ
      exact absurd hϕ (lt_irrefl 0)
  have hB : 0 < compWeight ℓ H B F (H.comp r)ᶜ ψ := by
    rcases (compWeight_nonneg H B F (H.comp r)ᶜ ψ).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_div] at hψ
      exact absurd hψ (lt_irrefl 0)
  positivity

/-- **Reindexing a fiber by pinning the outside**: the conditional-mean condition of Lemma 4.4 on
a fiber (assignments agreeing off `D ⊆ U`) transfers along `ϕ ↦ pin ψ₀ ϕ`, since `μ` is a product
over `U` and its complement. -/
private theorem insa_fiber_reindex {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {r : Fin m} {ψ₀ : Fin m → Pt n} (hψ₀ : 0 < condDist ℓ H B F ψ₀) {D : Finset (Fin m)}
    (hD : D ⊆ H.comp r) {E : Type*} [AddCommGroup E] [Module ℂ E] (G : (Fin m → Pt n) → E)
    (ϕ₀ : Fin m → Pt n)
    (h0 : ∑ χ ∈ Finset.univ.filter (fun χ => ∀ w ∉ D, χ w = insa_pin (H.comp r) ψ₀ ϕ₀ w),
      ((condDist ℓ H B F χ : ℝ) : ℂ) • G χ = 0) :
    ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
      ((condDist ℓ H B F ϕ : ℝ) : ℂ) • G (insa_pin (H.comp r) ψ₀ ϕ) = 0 := by
  have hBψ : compWeight ℓ H B F (H.comp r)ᶜ ψ₀ ≠ 0 := by
    intro h
    rw [condDist_eq_compWeight (insa_closed_comp H r), h, mul_zero, zero_div] at hψ₀
    exact lt_irrefl 0 hψ₀
  have hscale : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
      condDist ℓ H B F ϕ = compWeight ℓ H B F (H.comp r)ᶜ ϕ₀ / compWeight ℓ H B F (H.comp r)ᶜ ψ₀ *
        condDist ℓ H B F (insa_pin (H.comp r) ψ₀ ϕ) := by
    intro ϕ hϕ
    have hϕ' := (Finset.mem_filter.1 hϕ).2
    rw [condDist_eq_compWeight (insa_closed_comp H r), insa_condDist_pin,
      compWeight_congr (insa_closed_compl H r) (ψ := ϕ₀) fun v hv =>
        hϕ' v fun hvD => Finset.mem_compl.1 hv (hD hvD)]
    field_simp
  calc ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
        ((condDist ℓ H B F ϕ : ℝ) : ℂ) • G (insa_pin (H.comp r) ψ₀ ϕ)
      = ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
          ((compWeight ℓ H B F (H.comp r)ᶜ ϕ₀ / compWeight ℓ H B F (H.comp r)ᶜ ψ₀ : ℝ) : ℂ) •
            (((condDist ℓ H B F (insa_pin (H.comp r) ψ₀ ϕ) : ℝ) : ℂ) •
              G (insa_pin (H.comp r) ψ₀ ϕ)) := by
        refine Finset.sum_congr rfl fun ϕ hϕ => ?_
        rw [hscale ϕ hϕ, Complex.ofReal_mul, mul_smul]
    _ = ((compWeight ℓ H B F (H.comp r)ᶜ ϕ₀ / compWeight ℓ H B F (H.comp r)ᶜ ψ₀ : ℝ) : ℂ) •
          ∑ χ ∈ Finset.univ.filter (fun χ => ∀ w ∉ D, χ w = insa_pin (H.comp r) ψ₀ ϕ₀ w),
            ((condDist ℓ H B F χ : ℝ) : ℂ) • G χ := by
        rw [← Finset.smul_sum]
        congr 1
        refine Finset.sum_nbij' (fun ϕ => insa_pin (H.comp r) ψ₀ ϕ)
          (fun χ => insa_pin (H.comp r) ϕ₀ χ)
          (fun ϕ hϕ => ?_) (fun χ hχ => ?_) (fun ϕ hϕ => ?_) (fun χ hχ => ?_)
          (fun _ _ => rfl)
        · have hϕ' := (Finset.mem_filter.1 hϕ).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
          by_cases hwU : w ∈ H.comp r
          · rw [insa_pin_of_mem hwU, insa_pin_of_mem hwU, hϕ' w hw]
          · rw [insa_pin_of_not_mem hwU, insa_pin_of_not_mem hwU]
        · have hχ' := (Finset.mem_filter.1 hχ).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
          by_cases hwU : w ∈ H.comp r
          · rw [insa_pin_of_mem hwU, hχ' w hw, insa_pin_of_mem hwU]
          · rw [insa_pin_of_not_mem hwU]
        · have hϕ' := (Finset.mem_filter.1 hϕ).2
          funext w
          by_cases hwU : w ∈ H.comp r
          · rw [insa_pin_of_mem hwU, insa_pin_of_mem hwU]
          · rw [insa_pin_of_not_mem hwU, hϕ' w fun hwD => hwU (hD hwD)]
        · have hχ' := (Finset.mem_filter.1 hχ).2
          funext w
          by_cases hwU : w ∈ H.comp r
          · rw [insa_pin_of_mem hwU, insa_pin_of_mem hwU]
          · rw [insa_pin_of_not_mem hwU, hχ' w fun hwD => hwU (hD hwD),
              insa_pin_of_not_mem hwU]
    _ = 0 := by rw [h0, smul_zero]

/-- **The section-wise decomposition** [WT26, Lemma 4.4]: decompose, for each value of the
outside of `U`, the section `f ∘ pin ϕ` (a function of the assignment on `U` only) by the linear
choice `L`, and evaluate at a fixed outside `ψ₀` of positive weight. This is again a
decomposition of `f`. -/
private theorem insa_sec_decomp {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {r : Fin m}
    {L : ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ]
      (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X)}
    (hL : ∀ k ∈ compCoef H F r X, IsWeldDecomp ℓ H B F r k (L k))
    {ψ₀ : Fin m → Pt n} (hψ₀ : 0 < condDist ℓ H B F ψ₀)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F r X) :
    IsWeldDecomp ℓ H B F r f
      (fun w ϕ => L (f ∘ insa_pin (H.comp r) ϕ) w (insa_pin (H.comp r) ψ₀ ϕ)) := by
  set U := H.comp r with hU
  have hk : ∀ ϕ, f ∘ insa_pin U ϕ ∈ compCoef H F r X := fun ϕ =>
    compCoef_comp _ (fun χ v hv => insa_pin_of_mem hv) (fun χ ψ _ => by
      rw [insa_outside_eq_iff]
      intro w hw
      rw [insa_pin_of_not_mem hw, insa_pin_of_not_mem hw]) hf
  have hpin : ∀ ϕ ϕ', outside H r ϕ = outside H r ϕ' → insa_pin U ϕ = insa_pin U ϕ' := by
    intro ϕ ϕ' h
    funext χ v
    by_cases hv : v ∈ U
    · rw [insa_pin_of_mem hv, insa_pin_of_mem hv]
    · rw [insa_pin_of_not_mem hv, insa_pin_of_not_mem hv, insa_outside_eq_iff.1 h v hv]
  refine ⟨fun ϕ hϕ => ?_, fun w hw => ?_, fun w hw hwr ϕ hϕ => ?_, fun w hw hwr ϕ₀ => ?_⟩
  · have := (hL _ (hk ϕ)).1 _ (insa_condDist_pin_pos (r := r) hψ₀ hϕ)
    rwa [Function.comp_apply, insa_pin_pin_self] at this
  · have hcw : H.comp w = U := comp_eq_of_mem hw
    refine insa_fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_
    beta_reduce
    rw [hpin ϕ ϕ' h2]
    refine insa_det_of_fixedFun ((hL _ (hk ϕ')).2.1 w hw) ?_ ?_
    · exact (fixedData_congr fun v hv => insa_pin_of_mem (hcw ▸ hv)).trans
        (h1.trans (fixedData_congr fun v hv => insa_pin_of_mem (hcw ▸ hv)).symm)
    · rw [insa_outside_eq_iff]
      intro v hv
      rw [insa_pin_of_not_mem hv, insa_pin_of_not_mem hv]
  · obtain ⟨p, hp, h1, h2⟩ := (hL _ (hk ϕ)).2.2.1 w hw hwr _ hϕ
    have hpU : p ∈ U := mem_comp_of_adj hw hp.1.symm
    rw [insa_pin_of_mem hpU] at h1
    rw [insa_pin_of_mem hw] at h2
    exact ⟨p, hp, h1, h2⟩
  · have hD : desc H r w \ {w} ⊆ U := fun v hv => insa_desc_subset_comp (Finset.mem_sdiff.1 hv).1
    refine (Finset.sum_congr rfl fun ϕ hϕ => ?_).trans
      (insa_fiber_reindex hψ₀ hD (L (f ∘ insa_pin U ϕ₀) w) ϕ₀ ((hL _ (hk ϕ₀)).2.2.2 w hw hwr _))
    beta_reduce
    rw [hpin ϕ ϕ₀ (insa_outside_eq_iff.2 fun v hv =>
      (Finset.mem_filter.1 hϕ).2 v fun hv' => hv (hD hv'))]

/-- For `c ∉ U`, the section-wise transform of a function of `W^fix_u` (`u` in the component of
`c`) and the outside of the component of `c` is again one. -/
private theorem insa_sec_fixedFun {H : AbsForest n m} {r : Fin m}
    (L : ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ]
      (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X))
    (ψ₀ : Fin m → Pt n) (w : Fin m) {c u : Fin m} (hc : c ∉ H.comp r) (hu : u ∈ H.comp c)
    {k : (Fin m → Pt n) → EuclideanSpace ℂ X} (hk : FixedFun H c u k) :
    FixedFun H c u (fun ϕ => L (k ∘ insa_pin (H.comp r) ϕ) w (insa_pin (H.comp r) ψ₀ ϕ)) := by
  have hcu : H.comp u = H.comp c := comp_eq_of_mem hu
  have hdisj : ∀ v ∈ H.comp c, v ∉ H.comp r := fun v hv hv' => insa_not_mem_comp hc hv' hv
  refine insa_fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_
  have h2' := insa_outside_eq_iff.1 h2
  have e1 : k ∘ insa_pin (H.comp r) ϕ = k ∘ insa_pin (H.comp r) ϕ' := by
    funext χ
    refine insa_det_of_fixedFun hk ?_ ?_
    · exact (fixedData_congr fun v hv => insa_pin_of_not_mem (hdisj v (hcu ▸ hv))).trans
        (h1.trans (fixedData_congr fun v hv => insa_pin_of_not_mem (hdisj v (hcu ▸ hv))).symm)
    · rw [insa_outside_eq_iff]
      intro v hv
      by_cases hvU : v ∈ H.comp r
      · rw [insa_pin_of_mem hvU, insa_pin_of_mem hvU]
      · rw [insa_pin_of_not_mem hvU, insa_pin_of_not_mem hvU, h2' v hv]
  have e2 : insa_pin (H.comp r) ψ₀ ϕ = insa_pin (H.comp r) ψ₀ ϕ' := by
    funext v
    by_cases hvU : v ∈ H.comp r
    · rw [insa_pin_of_mem hvU, insa_pin_of_mem hvU, h2' v (insa_not_mem_comp hc hvU)]
    · rw [insa_pin_of_not_mem hvU, insa_pin_of_not_mem hvU]
  beta_reduce
  rw [e1, e2]

/-- **The section-wise transform keeps the coefficient spaces of the other components** (this
uses the linearity of `L`: a sum of functions of single fixed data of the component of `c` is
mapped to such a sum). -/
private theorem insa_sec_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    (L : ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ]
      (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X))
    (ψ₀ : Fin m → Pt n) (w : Fin m) {c : Fin m} (hc : c ∉ H.comp r)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    (fun ϕ => L (f ∘ insa_pin (H.comp r) ϕ) w (insa_pin (H.comp r) ψ₀ ϕ)) ∈
      compCoef H F c X := by
  have hdisj : ∀ v ∈ H.comp c, v ∉ H.comp r := fun v hv hv' => insa_not_mem_comp hc hv' hv
  by_cases hne : (F ∩ H.comp c).Nonempty
  · obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_nonempty hne).1 hf
    have hc₁ : (F ∩ H.comp c).min' hne ∈ H.comp c :=
      (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
    refine (mem_compCoef_of_nonempty hne).2 ⟨_, insa_sec_fixedFun L ψ₀ w hc hc₁ hg,
      fun ϕ => ?_⟩
    have hT : ∀ χ, treeComp H (insa_pin (H.comp r) ϕ χ) ((F ∩ H.comp c).min' hne) =
        treeComp H ϕ ((F ∩ H.comp c).min' hne) := fun χ =>
      treeComp_congr fun v hv => insa_pin_of_not_mem (hdisj v (comp_eq_of_mem hc₁ ▸ hv))
    have e : f ∘ insa_pin (H.comp r) ϕ =
        if F ∩ H.comp c ⊆ treeComp H ϕ ((F ∩ H.comp c).min' hne) then
          g ∘ insa_pin (H.comp r) ϕ else 0 := by
      funext χ
      rw [Function.comp_apply, hfg, hT]
      split_ifs <;> rfl
    beta_reduce
    rw [e]
    split_ifs <;> simp
  · obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hne).1 hf
    refine (mem_compCoef_of_not_nonempty hne).2 ⟨fun u => if u ∈ H.comp c then
      fun ϕ => L (g u ∘ insa_pin (H.comp r) ϕ) w (insa_pin (H.comp r) ψ₀ ϕ) else fun _ => 0,
      fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u ∈ H.comp c
      · simp only [hu, ite_true]
        exact insa_sec_fixedFun L ψ₀ w hc hu (hg u)
      · simp only [hu, ite_false]
        exact FixedFun.zero H c u
    · have e : f ∘ insa_pin (H.comp r) ϕ = ∑ u ∈ H.comp c, g u ∘ insa_pin (H.comp r) ϕ := by
        funext χ
        simp [hfg, Finset.sum_apply]
      beta_reduce
      rw [e, map_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u hu => by simp [hu]

/-- **The section-wise transform keeps `RootFixed` at another component** (its fixed-function and
boundary parts; the decomposition acts on the coordinates of `U` only). -/
private theorem insa_sec_rootFixed {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    (L : ((Fin m → Pt n) → EuclideanSpace ℂ X) →ₗ[ℂ]
      (Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X))
    (ψ₀ : Fin m → Pt n) {c : Fin m} (hc : c ∉ H.comp r)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : RootFixed H F c f) :
    FixedFun H c c (fun ϕ => L (f ∘ insa_pin (H.comp r) ϕ) r (insa_pin (H.comp r) ψ₀ ϕ)) ∧
      ∀ ϕ, L (f ∘ insa_pin (H.comp r) ϕ) r (insa_pin (H.comp r) ψ₀ ϕ) ≠ 0 →
        F ∩ H.comp c ⊆ treeComp H ϕ c := by
  have hdisj : ∀ v ∈ H.comp c, v ∉ H.comp r := fun v hv hv' => insa_not_mem_comp hc hv' hv
  refine ⟨insa_sec_fixedFun L ψ₀ r hc (mem_comp_self H c) hf.1, fun ϕ hϕ => ?_⟩
  have hne : f ∘ insa_pin (H.comp r) ϕ ≠ 0 := fun h => hϕ (by simp [h])
  obtain ⟨χ, hχ⟩ := Function.ne_iff.1 hne
  have := hf.2.1 _ hχ
  rwa [treeComp_congr fun v hv => insa_pin_of_not_mem (hdisj v hv)] at this

/-- **The root split when the component of `r` has no boundary vertex** [WT26, (65), Lemma 4.4]:
`f_r = f_r`-term and `g = ∑_{w ≠ r} f_w` of the section-wise linear decomposition. -/
private theorem insa_split_empty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m)) (r : Fin m)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hF : ¬ (F ∩ H.comp r).Nonempty) {ψ₀ : Fin m → Pt n}
    (hψ₀ : 0 < condDist ℓ H (bdPts n ℓ) F ψ₀) :
    ∃ fr g : (Fin m → Pt n) → EuclideanSpace ℂ X,
      RootFixed H F r fr ∧
      (∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fr ϕ + g ϕ) ∧
      ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fr ϕ‖ ^ 2 +
          ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2 ≤
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 ∧
      (∀ (Q : Pt n → (Fin m → Option (Pt n)) → ℝ) (S c₀ : ℝ), (∀ x o, 0 ≤ Q x o) →
        (∀ o, ∑ x, Q x o ≤ S) → (∀ x ∈ weldPts n, ∀ o, Q x o ≤ c₀) →
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) * ‖g ϕ‖ ^ 2 ≤
          (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2) ∧
      ∀ c ∉ H.comp r, RootFixed H F c f → RootFixed H F c fr := by
  obtain ⟨L, hL⟩ := insa_exists_linear_decomp (X := X) (ℓ := ℓ) H (bdPts n ℓ) F r hF
  have hfr : f ∈ compCoef H F r X := (Submodule.mem_iInf _).1 hf r
  set fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun w ϕ => L (f ∘ insa_pin (H.comp r) ϕ) w (insa_pin (H.comp r) ψ₀ ϕ) with hfvdef
  have hdec : IsWeldDecomp ℓ H (bdPts n ℓ) F r f fv := insa_sec_decomp hL hψ₀ hfr
  have hFU : F ∩ H.comp r = ∅ := Finset.not_nonempty_iff_eq_empty.1 hF
  have hR : RootFixed H F r (fv r) := ⟨hdec.2.1 r (mem_comp_self H r),
    fun ϕ _ => by rw [hFU]; exact Finset.empty_subset _,
    fun c hc => insa_sec_mem_compCoef L ψ₀ r hc ((Submodule.mem_iInf _).1 hf c)⟩
  have hTe : (H.comp r).erase r ⊆ H.comp r := Finset.erase_subset _ _
  have hnorm : ∀ T ⊆ H.comp r, ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖∑ w ∈ T, fv w ϕ‖ ^ 2 =
      ∑ w ∈ T, ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fv w ϕ‖ ^ 2 := by
    intro T hT
    have := insa_weighted_sum hdec hT (fun _ _ => 1)
    simpa only [mul_one] using this
  refine ⟨fv r, fun ϕ => ∑ w ∈ (H.comp r).erase r, fv w ϕ, hR, fun ϕ hϕ => ?_, ?_, ?_, ?_⟩
  · rw [hdec.1 ϕ hϕ]
    exact (Finset.add_sum_erase _ _ (mem_comp_self H r)).symm
  · have hf2 : ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 =
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖∑ w ∈ H.comp r, fv w ϕ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rcases (insa_condDist_nonneg H F ϕ).lt_or_eq with h | h
      · rw [hdec.1 ϕ h]
      · rw [← h, zero_mul, zero_mul]
    rw [hf2, hnorm _ subset_rfl, hnorm _ hTe, ← Finset.add_sum_erase _ _ (mem_comp_self H r)]
  · intro Q S c₀ hQ hS hc
    obtain ⟨q, hq⟩ : ∃ q : FixedData n m → (Fin m → Option (Pt n)) → ℝ,
        ∀ ϕ, Q (ϕ r) (outside H r ϕ) = q (fixedData H ϕ r) (outside H r ϕ) :=
      ⟨fun W o => (W.2 r).elim 0 fun x => Q x o, fun ϕ => by
        simp [fixedData, insa_root_mem_fixSet]⟩
    calc ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) *
          ‖∑ w ∈ (H.comp r).erase r, fv w ϕ‖ ^ 2
        = ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * q (fixedData H ϕ r) (outside H r ϕ) *
          ‖∑ w ∈ (H.comp r).erase r, fv w ϕ‖ ^ 2 := by simp only [hq]
      _ = ∑ w ∈ (H.comp r).erase r, ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ *
          q (fixedData H ϕ r) (outside H r ϕ) * ‖fv w ϕ‖ ^ 2 := insa_weighted_sum hdec hTe q
      _ = ∑ w ∈ (H.comp r).erase r, ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ *
          Q (ϕ r) (outside H r ϕ) * ‖fv w ϕ‖ ^ 2 := by simp only [hq]
      _ ≤ ∑ w ∈ (H.comp r).erase r, (8 / 2 ^ n * S + c₀) *
          ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fv w ϕ‖ ^ 2 := by
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hwr, hw'⟩ := Finset.mem_erase.1 hw
        refine insa_class_bound hn hℓ2 hℓn H hm F hw' (hdec.2.1 w hw') (fun ϕ₀ h0 => ⟨?_,
          insa_root_not_mem_treeComp hw' hwr (hdec.2.2.1 w hw' hwr ϕ₀ h0)⟩) Q S c₀ hQ hS hc
        rw [comp_eq_of_mem hw', hFU]
        exact Finset.empty_subset _
      _ = (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ *
          ‖∑ w ∈ (H.comp r).erase r, fv w ϕ‖ ^ 2 := by
        rw [hnorm _ hTe, Finset.mul_sum]
  · intro c hc hRc
    obtain ⟨h1, h2⟩ := insa_sec_rootFixed L ψ₀ hc hRc
    exact ⟨h1, h2, fun c' _ => (Submodule.mem_iInf _).1 (RootFixed.mem_coefS hR) c'⟩

end

/-! ### The target -/

/-- **The root split** [WT26, (65) and the proof of Lemma 4.4] of a coefficient function at the
vertex `r` (remaining gap; used at the query vertex `a`, and at a vertex `v` of another component
for the merged collisions). `f = f_r + g` on the support of `μ = condDist ℓ H V_bd F`, with
`f_r` fixed at `r` (`RootFixed`), `‖f_r‖²_μ + ‖g‖²_μ ≤ ‖f‖²_μ`, the location of `r` spread out on
the terms of `g` (the `Q`-bound), and the split preserves `RootFixed` at vertices of other
components.

Proof. If `μ = 0`, take `f_r = 0`, `g = f`. If `F ∩ U ≠ ∅` (`U = H.comp r`):
`insa_split_nonempty`. If `F ∩ U = ∅`: `insa_split_empty` (a linear, section-wise choice of the
Lemma 4.4 decomposition). -/
theorem rootFixed_split (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (H : AbsForest n m)
    (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m)) (r : Fin m)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    ∃ fr g : (Fin m → Pt n) → EuclideanSpace ℂ X,
      RootFixed H F r fr ∧
      (∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fr ϕ + g ϕ) ∧
      ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fr ϕ‖ ^ 2 +
          ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2 ≤
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 ∧
      (∀ (Q : Pt n → (Fin m → Option (Pt n)) → ℝ) (S c₀ : ℝ), (∀ x o, 0 ≤ Q x o) →
        (∀ o, ∑ x, Q x o ≤ S) → (∀ x ∈ weldPts n, ∀ o, Q x o ≤ c₀) →
        ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) (outside H r ϕ) * ‖g ϕ‖ ^ 2 ≤
          (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖g ϕ‖ ^ 2) ∧
      ∀ c ∉ H.comp r, RootFixed H F c f → RootFixed H F c fr := by
  by_cases hμ : ∃ ψ₀, 0 < condDist ℓ H (bdPts n ℓ) F ψ₀
  · obtain ⟨ψ₀, hψ₀⟩ := hμ
    by_cases hne : (F ∩ H.comp r).Nonempty
    · exact insa_split_nonempty hn hℓ2 hℓn H hm F r hf hne
    · exact insa_split_empty hn hℓ2 hℓn H hm F r hf hne hψ₀
  · have h0 : ∀ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ = 0 := fun ϕ =>
      le_antisymm (not_lt.1 fun h => hμ ⟨ϕ, h⟩) (insa_condDist_nonneg H F ϕ)
    have hR0 : ∀ c, RootFixed H F c fun _ => (0 : EuclideanSpace ℂ X) := fun c =>
      ⟨FixedFun.zero H c c, fun _ h => (h rfl).elim, fun _ _ => zero_mem _⟩
    exact ⟨fun _ => 0, f, hR0 r, fun ϕ _ => (zero_add _).symm, by simp [h0],
      fun Q S c₀ _ _ _ => by simp [h0], fun c _ _ => hR0 c⟩

/-! From worker INSB. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

variable {m : ℕ} {X : Type} [Fintype X]

/-! ### Reachability along maps -/

/-- Reachability is carried along a map that sends each edge to an edge or collapses it. -/
private theorem insb_reachable_map {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V → V') (h : ∀ x y, G.Adj x y → f x = f y ∨ G'.Adj (f x) (f y)) {x y : V}
    (hxy : G.Reachable x y) : G'.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .refl _
  | cons hadj _ ih =>
    rcases h _ _ hadj with he | he
    · rw [he]
      exact ih
    · exact he.reachable.trans ih

/-- An isolated vertex reaches only itself. -/
private theorem insb_reachable_isolated {V : Type*} {G : SimpleGraph V} {c : V}
    (hc : ∀ b, ¬ G.Adj c b) {b : V} (h : G.Reachable c b) : b = c := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => exact absurd h (hc _)

/-! ### The forest `H⁺ = H + leaf` -/

/-- The retraction `Fin (m + 1) → Fin m` collapsing the new leaf `last` onto `a`. -/
def insbRet (a : Fin m) : Fin (m + 1) → Fin m := Fin.lastCases a id

@[simp] theorem insbRet_castSucc (a i : Fin m) : insbRet a i.castSucc = i := by
  simp [insbRet]

@[simp] theorem insbRet_last (a : Fin m) : insbRet a (Fin.last m) = a := by
  simp [insbRet]

/-- The neighbor map of `H` plus a new leaf `last` joined to `a` by the colour `α`. -/
def insbNb (H : AbsForest n m) (a : Fin m) (α : Color) (u : Fin (m + 1)) (β : Color) :
    Option (Fin (m + 1)) :=
  Fin.lastCases (if β = α then some a.castSucc else none)
    (fun i => if i = a ∧ β = α then some (Fin.last m) else (H.nb i β).map Fin.castSucc) u

theorem insbNb_eq_some_iff {H : AbsForest n m} {a : Fin m} {α : Color} (ha : H.nb a α = none)
    {u v : Fin (m + 1)} {β : Color} :
    insbNb H a α u β = some v ↔ (∃ i j, u = i.castSucc ∧ v = j.castSucc ∧ H.nb i β = some j) ∨
      (u = a.castSucc ∧ v = Fin.last m ∧ β = α) ∨ (u = Fin.last m ∧ v = a.castSucc ∧ β = α) := by
  induction u using Fin.lastCases with
  | last =>
    simp only [insbNb, Fin.lastCases_last]
    have h1 : ∀ i : Fin m, Fin.last m ≠ i.castSucc := fun i h => Fin.castSucc_ne_last i h.symm
    split_ifs with hβ
    · simp [h1, hβ, eq_comm]
    · simp [h1, hβ]
  | cast i =>
    simp only [insbNb, Fin.lastCases_castSucc]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq, Fin.castSucc_inj, exists_and_left, exists_eq_left', ha,
        reduceCtorEq, and_false, exists_false, true_and, and_true, false_or,
        Fin.castSucc_ne_last, false_and, or_false]
      exact eq_comm
    · constructor
      · intro h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
        exact Or.inl ⟨i, j, rfl, rfl, hj⟩
      · rintro (⟨i', j, hi, rfl, hj⟩ | ⟨hi, rfl, rfl⟩ | ⟨hi, -, -⟩)
        · obtain rfl := Fin.castSucc_injective _ hi
          rw [hj, Option.map_some]
        · exact absurd ⟨Fin.castSucc_injective _ hi, rfl⟩ hc
        · exact absurd hi (Fin.castSucc_ne_last i)

/-- The relation of the graph of `H⁺`. -/
private theorem insb_rel_cases {H : AbsForest n m} {a : Fin m} {α : Color}
    (ha : H.nb a α = none) {x y : Fin (m + 1)} (h : ∃ β, insbNb H a α x β = some y) :
    (∃ i j, x = i.castSucc ∧ y = j.castSucc ∧ ∃ β, H.nb i β = some j) ∨
      s(x, y) = s(a.castSucc, Fin.last m) := by
  obtain ⟨β, h⟩ := h
  rcases (insbNb_eq_some_iff ha).1 h with ⟨i, j, rfl, rfl, hij⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · exact Or.inl ⟨i, j, rfl, rfl, β, hij⟩
  · exact Or.inr rfl
  · exact Or.inr Sym2.eq_swap

/-- The adjacency of the graph of `H⁺`: an edge of `H` or the new edge. -/
private theorem insb_adj_cases {H : AbsForest n m} {a : Fin m} {α : Color}
    (ha : H.nb a α = none) {x y : Fin (m + 1)}
    (h : (SimpleGraph.fromRel fun u v => ∃ β, insbNb H a α u β = some v).Adj x y) :
    (∃ i j, x = i.castSucc ∧ y = j.castSucc ∧ H.graph.Adj i j) ∨
      s(x, y) = s(a.castSucc, Fin.last m) := by
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h | h⟩ := h
  · rcases insb_rel_cases ha h with ⟨i, j, rfl, rfl, hij⟩ | he
    · refine Or.inl ⟨i, j, rfl, rfl, ?_⟩
      rw [AbsForest.graph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (h ▸ rfl), Or.inl hij⟩
    · exact Or.inr he
  · rcases insb_rel_cases ha h with ⟨i, j, rfl, rfl, hij⟩ | he
    · refine Or.inl ⟨j, i, rfl, rfl, ?_⟩
      rw [AbsForest.graph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (h ▸ rfl), Or.inr hij⟩
    · exact Or.inr (Sym2.eq_swap.trans he)

/-- The retraction maps the edges of `H⁺` to edges of `H` or collapses them (the new edge). -/
private theorem insb_adj_ret {H : AbsForest n m} {a : Fin m} {α : Color}
    (ha : H.nb a α = none) {x y : Fin (m + 1)}
    (h : (SimpleGraph.fromRel fun u v => ∃ β, insbNb H a α u β = some v).Adj x y) :
    insbRet a x = insbRet a y ∨ H.graph.Adj (insbRet a x) (insbRet a y) := by
  rcases insb_adj_cases ha h with ⟨i, j, rfl, rfl, hij⟩ | he
  · right
    simpa using hij
  · left
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- `H⁺` is acyclic: the new leaf has one edge, and the old edges are bridges of `H`. -/
private theorem insb_acyclic (H : AbsForest n m) {a : Fin m} {α : Color} (ha : H.nb a α = none) :
    (SimpleGraph.fromRel fun u v => ∃ β, insbNb H a α u β = some v).IsAcyclic := by
  set G := SimpleGraph.fromRel fun u v => ∃ β, insbNb H a α u β = some v with hG
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun x y hxy => ?_
  rw [SimpleGraph.isBridge_iff]
  intro hr
  rcases insb_adj_cases ha hxy with ⟨i, j, rfl, rfl, hij⟩ | he
  · have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 H.acyclic hij
    rw [SimpleGraph.isBridge_iff] at hb
    apply hb
    have := insb_reachable_map (G' := H.graph.deleteEdges {s(i, j)}) (insbRet a)
      (fun x' y' hxy' => ?_) hr
    · simp only [insbRet_castSucc] at this
      exact this
    · rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy'
      rcases insb_adj_cases ha hxy'.1 with ⟨i', j', rfl, rfl, hij'⟩ | he'
      · right
        simp only [insbRet_castSucc, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hij', fun h => hxy'.2 ?_⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · left
        rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hiso : ∀ b, ¬ (G.deleteEdges {s(a.castSucc, Fin.last m)}).Adj (Fin.last m) b := by
      intro b hb
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hb
      rcases insb_adj_cases ha hb.1 with ⟨i', j', hi', -, -⟩ | he'
      · exact Fin.castSucc_ne_last i' hi'.symm
      · exact hb.2 he'
    rw [he] at hr
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Fin.castSucc_ne_last a (insb_reachable_isolated hiso hr.symm)
    · exact Fin.castSucc_ne_last a (insb_reachable_isolated hiso hr)

/-- **`H⁺`: `H` plus a new unlabelled leaf `last = Fin.last m` joined to `a` by the colour `α`**
(`a` must have no `α`-edge). -/
def insbLeaf (H : AbsForest n m) (a : Fin m) (α : Color) (ha : H.nb a α = none) :
    AbsForest n (m + 1) where
  nb := insbNb H a α
  nb_symm u v β h := by
    rw [insbNb_eq_some_iff ha] at h ⊢
    rcases h with ⟨i, j, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨j, i, rfl, rfl, H.nb_symm _ _ _ h⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  nb_irrefl u β h := by
    rw [insbNb_eq_some_iff ha] at h
    rcases h with ⟨i, j, rfl, h1, h⟩ | ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩
    · obtain rfl := Fin.castSucc_injective _ h1
      exact H.nb_irrefl i β h
    · exact Fin.castSucc_ne_last a h2
    · exact Fin.castSucc_ne_last a h2.symm
  nb_simple u v β γ h1 h2 := by
    rw [insbNb_eq_some_iff ha] at h1 h2
    rcases h1 with ⟨i, j, rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases h2 with ⟨i', j', hi, hj, h2⟩ | ⟨-, h, -⟩ | ⟨h, -, -⟩
      · obtain rfl := Fin.castSucc_injective _ hi
        obtain rfl := Fin.castSucc_injective _ hj
        exact H.nb_simple _ _ _ _ h1 h2
      · exact absurd h (Fin.castSucc_ne_last j)
      · exact absurd h (Fin.castSucc_ne_last i)
    · rcases h2 with ⟨i', j', -, hj, -⟩ | ⟨-, -, h⟩ | ⟨h, -, -⟩
      · exact absurd hj.symm (Fin.castSucc_ne_last j')
      · exact h.symm
      · exact absurd h (Fin.castSucc_ne_last a)
    · rcases h2 with ⟨i', j', hi, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, h⟩
      · exact absurd hi.symm (Fin.castSucc_ne_last i')
      · exact absurd h.symm (Fin.castSucc_ne_last a)
      · exact h.symm
  acyclic := insb_acyclic H ha
  lab u := Fin.lastCases none H.lab u
  lab_inj u v y hu hv := by
    induction u using Fin.lastCases with
    | last => simp at hu
    | cast i =>
      induction v using Fin.lastCases with
      | last => simp at hv
      | cast j =>
        simp only [Fin.lastCases_castSucc] at hu hv
        rw [H.lab_inj i j y hu hv]
  recorded u := by
    induction u using Fin.lastCases with
    | last =>
      refine Or.inr ⟨α, ?_⟩
      simp [insbNb]
    | cast i =>
      rcases H.recorded i with h | ⟨β, h⟩
      · exact Or.inl (by simpa using h)
      · refine Or.inr ⟨β, ?_⟩
        simp only [insbNb, Fin.lastCases_castSucc]
        split_ifs
        · simp
        · simpa using h

section Basic

variable {H : AbsForest n m} {a : Fin m} {α : Color} {ha : H.nb a α = none}

theorem insbLeaf_nb : (insbLeaf H a α ha).nb = insbNb H a α := rfl

@[simp] theorem insbLeaf_lab_castSucc (i : Fin m) :
    (insbLeaf H a α ha).lab i.castSucc = H.lab i := by
  simp [insbLeaf]

@[simp] theorem insbLeaf_lab_last : (insbLeaf H a α ha).lab (Fin.last m) = none := by
  simp [insbLeaf]

theorem insbLeaf_nb_castSucc {i j : Fin m} {β : Color} :
    (insbLeaf H a α ha).nb i.castSucc β = some j.castSucc ↔ H.nb i β = some j := by
  rw [insbLeaf_nb, insbNb_eq_some_iff ha]
  constructor
  · rintro (⟨i', j', hi, hj, h⟩ | ⟨-, h, -⟩ | ⟨h, -, -⟩)
    · rw [Fin.castSucc_injective _ hi, Fin.castSucc_injective _ hj]
      exact h
    · exact absurd h (Fin.castSucc_ne_last j)
    · exact absurd h (Fin.castSucc_ne_last i)
  · intro h
    exact Or.inl ⟨i, j, rfl, rfl, h⟩

theorem insbLeaf_nb_new : (insbLeaf H a α ha).nb a.castSucc α = some (Fin.last m) := by
  rw [insbLeaf_nb, insbNb_eq_some_iff ha]
  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

theorem insbLeaf_graph_adj_ret {x y : Fin (m + 1)} (h : (insbLeaf H a α ha).graph.Adj x y) :
    insbRet a x = insbRet a y ∨ H.graph.Adj (insbRet a x) (insbRet a y) :=
  insb_adj_ret ha h

theorem insbLeaf_graph_adj_castSucc {i j : Fin m} :
    (insbLeaf H a α ha).graph.Adj i.castSucc j.castSucc ↔ H.graph.Adj i j := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, ne_eq, Fin.castSucc_inj,
    insbLeaf_nb_castSucc]

theorem insbLeaf_graph_adj_last {x : Fin (m + 1)} :
    (insbLeaf H a α ha).graph.Adj (Fin.last m) x ↔ x = a.castSucc := by
  constructor
  · intro h
    rcases insb_adj_cases ha h with ⟨i, j, hi, -, -⟩ | he
    · exact absurd hi.symm (Fin.castSucc_ne_last i)
    · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1.symm (Fin.castSucc_ne_last a)
      · exact h2
  · rintro rfl
    rw [AbsForest.graph, SimpleGraph.fromRel_adj]
    exact ⟨(Fin.castSucc_ne_last a).symm, Or.inr ⟨α, insbLeaf_nb_new⟩⟩

theorem insbLeaf_reachable_castSucc {i j : Fin m} :
    (insbLeaf H a α ha).graph.Reachable i.castSucc j.castSucc ↔ H.graph.Reachable i j := by
  constructor
  · intro h
    simpa using insb_reachable_map (insbRet a) (fun x y hxy => insbLeaf_graph_adj_ret hxy) h
  · intro h
    exact insb_reachable_map Fin.castSucc
      (fun x y hxy => Or.inr (insbLeaf_graph_adj_castSucc.2 hxy)) h

theorem insbLeaf_reachable_last (i : Fin m) :
    (insbLeaf H a α ha).graph.Reachable i.castSucc (Fin.last m) ↔ H.graph.Reachable i a := by
  have hl : (insbLeaf H a α ha).graph.Reachable a.castSucc (Fin.last m) :=
    (insbLeaf_graph_adj_last.2 rfl).symm.reachable
  constructor
  · intro h
    simpa using insb_reachable_map (insbRet a) (fun x y hxy => insbLeaf_graph_adj_ret hxy) h
  · intro h
    exact (insbLeaf_reachable_castSucc.2 h).trans hl

theorem insbLeaf_mem_comp_castSucc (c i : Fin m) :
    i.castSucc ∈ (insbLeaf H a α ha).comp c.castSucc ↔ i ∈ H.comp c := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact insbLeaf_reachable_castSucc

theorem insbLeaf_last_mem_comp (c : Fin m) :
    Fin.last m ∈ (insbLeaf H a α ha).comp c.castSucc ↔ a ∈ H.comp c := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact insbLeaf_reachable_last c

theorem insbLeaf_mem_comp_last (i : Fin m) :
    i.castSucc ∈ (insbLeaf H a α ha).comp (Fin.last m) ↔ i ∈ H.comp a := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [SimpleGraph.reachable_comm, insbLeaf_reachable_last, SimpleGraph.reachable_comm]

/-- The edges of `H⁺` with a vertex map. -/
def insbEdgeEmb : Fin m × Color × Fin m ↪ Fin (m + 1) × Color × Fin (m + 1) :=
  ⟨fun p => (p.1.castSucc, p.2.1, p.2.2.castSucc), fun p q h => by
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩

@[simp] theorem insbEdgeEmb_apply (p : Fin m × Color × Fin m) :
    insbEdgeEmb p = (p.1.castSucc, p.2.1, p.2.2.castSucc) := rfl

theorem insbLeaf_edges :
    (insbLeaf H a α ha).edges = insert (a.castSucc, α, Fin.last m) (H.edges.map insbEdgeEmb) ∧
      (a.castSucc, α, Fin.last m) ∉ H.edges.map insbEdgeEmb := by
  constructor
  · ext ⟨u, β, v⟩
    have hmem : ∀ q, q ∈ (insbLeaf H a α ha).edges ↔
        insbNb H a α q.1 q.2.1 = some q.2.2 ∧ q.1 < q.2.2 := fun q => by
      simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [Finset.mem_insert, hmem, Finset.mem_map]
    simp only [insbEdgeEmb_apply, Prod.mk.injEq, Prod.exists, AbsForest.edges,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [insbNb_eq_some_iff ha]
    constructor
    · rintro ⟨⟨i, j, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, hlt⟩
      · exact Or.inr ⟨i, β, j, ⟨h, Fin.castSucc_lt_castSucc_iff.1 hlt⟩, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact absurd hlt (not_lt.2 (Fin.castSucc_lt_last a).le)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨i, β', j, ⟨h, hlt⟩, rfl, rfl, rfl⟩)
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Fin.castSucc_lt_last a⟩
      · exact ⟨Or.inl ⟨i, j, rfl, rfl, h⟩, Fin.castSucc_lt_castSucc_iff.2 hlt⟩
  · simp only [Finset.mem_map, insbEdgeEmb_apply, Prod.mk.injEq, not_exists, not_and]
    intro p _ _ _ h
    exact Fin.castSucc_ne_last _ h

theorem insbLeaf_records : (insbLeaf H a α ha).records = H.records + 1 := by
  obtain ⟨h1, h2⟩ := insbLeaf_edges (ha := ha)
  unfold AbsForest.records AbsForest.numEdges AbsForest.numLabels
  rw [h1, Finset.card_insert_of_notMem h2, Finset.card_map, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [insbLeaf_lab_castSucc, insbLeaf_lab_last, ne_eq, not_true_eq_false, ↓reduceIte,
    add_zero]
  ring

/-- **The reference weight of `H⁺`** is that of `H` times the kernel of the new edge. -/
theorem insbLeaf_refWeight (ϕ : Fin (m + 1) → Pt n) :
    refWeight ℓ (insbLeaf H a α ha) ϕ =
      refWeight ℓ H (Fin.init ϕ) * kappa ℓ α (ϕ a.castSucc) (ϕ (Fin.last m)) := by
  obtain ⟨h1, h2⟩ := insbLeaf_edges (ha := ha)
  unfold refWeight
  rw [h1, Finset.prod_insert h2, Finset.prod_map, mul_comm]
  rfl

end Basic

section

variable {H : AbsForest n m} {a : Fin m} {α : Color} {ha : H.nb a α = none}

/-! ### Tree components and fixed data of `H⁺` on the old vertices -/

private theorem insb_treeGraph_ret (ϕ : Fin (m + 1) → Pt n) {x y : Fin (m + 1)}
    (h : (treeGraph (insbLeaf H a α ha) ϕ).Adj x y) :
    insbRet a x = insbRet a y ∨ (treeGraph H (Fin.init ϕ)).Adj (insbRet a x) (insbRet a y) := by
  rw [treeGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h⟩ := h
  have key : ∀ u v, (∃ β, (insbLeaf H a α ha).nb u β = some v ∧
      ¬ (ϕ u ∈ weldPts n ∧ ϕ v ∈ weldPts n)) → u ≠ v →
      insbRet a u = insbRet a v ∨ (treeGraph H (Fin.init ϕ)).Adj (insbRet a u) (insbRet a v) := by
    rintro u v ⟨β, huv, hw⟩ hne'
    rw [insbLeaf_nb, insbNb_eq_some_iff ha] at huv
    rcases huv with ⟨i, j, rfl, rfl, hij⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · right
      simp only [insbRet_castSucc, treeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne' (h ▸ rfl), Or.inl ⟨β, hij, hw⟩⟩
    · left
      simp
    · left
      simp
  rcases h with h | h
  · exact key x y h hne
  · rcases key y x h (Ne.symm hne) with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm

private theorem insb_treeGraph_castSucc (ϕ : Fin (m + 1) → Pt n) {i j : Fin m} :
    (treeGraph (insbLeaf H a α ha) ϕ).Adj i.castSucc j.castSucc ↔
      (treeGraph H (Fin.init ϕ)).Adj i j := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.castSucc_inj, insbLeaf_nb_castSucc,
    Fin.init]

theorem insb_mem_treeComp_castSucc (ϕ : Fin (m + 1) → Pt n) (u v : Fin m) :
    v.castSucc ∈ treeComp (insbLeaf H a α ha) ϕ u.castSucc ↔ v ∈ treeComp H (Fin.init ϕ) u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    simpa using insb_reachable_map (insbRet a) (fun x y hxy => insb_treeGraph_ret ϕ hxy) h
  · intro h
    exact insb_reachable_map Fin.castSucc
      (fun x y hxy => Or.inr ((insb_treeGraph_castSucc ϕ).2 hxy)) h

theorem insb_last_mem_treeComp (ϕ : Fin (m + 1) → Pt n) (u : Fin m)
    (h : Fin.last m ∈ treeComp (insbLeaf H a α ha) ϕ u.castSucc) :
    a ∈ treeComp H (Fin.init ϕ) u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  simpa using insb_reachable_map (insbRet a) (fun x y hxy => insb_treeGraph_ret ϕ hxy) h

/-- The new leaf is in the tree component of `a` unless the new edge is a weld. -/
theorem insb_last_mem_treeComp_self (ϕ : Fin (m + 1) → Pt n)
    (h : ¬ (ϕ a.castSucc ∈ weldPts n ∧ ϕ (Fin.last m) ∈ weldPts n)) :
    Fin.last m ∈ treeComp (insbLeaf H a α ha) ϕ a.castSucc := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  refine SimpleGraph.Adj.reachable ?_
  rw [treeGraph, SimpleGraph.fromRel_adj]
  exact ⟨Fin.castSucc_ne_last a, Or.inl ⟨α, insbLeaf_nb_new, h⟩⟩

theorem insb_mem_fixSet_castSucc (ϕ : Fin (m + 1) → Pt n) (u v : Fin m) :
    v.castSucc ∈ fixSet (insbLeaf H a α ha) ϕ u.castSucc ↔ v ∈ fixSet H (Fin.init ϕ) u := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, insb_mem_treeComp_castSucc]
  constructor
  · rintro (h | ⟨w, hw, hadj⟩)
    · exact Or.inl h
    · induction w using Fin.lastCases with
      | last =>
        obtain rfl := Fin.castSucc_injective _ (insbLeaf_graph_adj_last.1 hadj)
        exact Or.inl (insb_last_mem_treeComp ϕ u hw)
      | cast w =>
        rw [insb_mem_treeComp_castSucc] at hw
        exact Or.inr ⟨w, hw, insbLeaf_graph_adj_castSucc.1 hadj⟩
  · rintro (h | ⟨w, hw, hadj⟩)
    · exact Or.inl h
    · refine Or.inr ⟨w.castSucc, (insb_mem_treeComp_castSucc ϕ u w).2 hw, ?_⟩
      exact insbLeaf_graph_adj_castSucc.2 hadj

/-- Fixed data of `H⁺` restricted to the old vertices. -/
def insbRestrictFD (d : FixedData n (m + 1)) : FixedData n m :=
  (Finset.univ.filter fun v => v.castSucc ∈ d.1, fun v => d.2 v.castSucc)

/-- **The fixed data of `H` are functions of those of `H⁺`.** -/
theorem insb_fixedData_init (ϕ : Fin (m + 1) → Pt n) (u : Fin m) :
    fixedData H (Fin.init ϕ) u = insbRestrictFD (fixedData (insbLeaf H a α ha) ϕ u.castSucc) := by
  refine Prod.ext ?_ ?_
  · ext v
    simp only [fixedData, insbRestrictFD, Finset.mem_filter, Finset.mem_univ, true_and,
      insb_mem_treeComp_castSucc]
  · funext v
    simp only [fixedData, insbRestrictFD, insb_mem_fixSet_castSucc]
    rfl

theorem insb_outside_init {c : Fin m} {c' : Fin (m + 1)}
    (hcomp : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp c' ↔ v ∈ H.comp c)
    (ϕ : Fin (m + 1) → Pt n) :
    outside H c (Fin.init ϕ) = fun v => outside (insbLeaf H a α ha) c' ϕ v.castSucc := by
  funext v
  simp only [outside, hcomp]
  rfl

theorem insb_fixedFun_init {c u : Fin m} {c' : Fin (m + 1)}
    (hcomp : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp c' ↔ v ∈ H.comp c)
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H c u g) :
    FixedFun (insbLeaf H a α ha) c' u.castSucc (fun ϕ => g (Fin.init ϕ)) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨fun d o => h (insbRestrictFD d) (fun v => o v.castSucc), fun ϕ => ?_⟩
  beta_reduce
  rw [hh, insb_fixedData_init (ha := ha), insb_outside_init hcomp]

/-! ### Coefficient spaces of `H⁺` -/

private theorem insb_min'_image {s : Finset (Fin m)} (hs : s.Nonempty) {t : Finset (Fin (m + 1))}
    (ht : t.Nonempty) (h : t = s.image Fin.castSucc) : t.min' ht = (s.min' hs).castSucc := by
  subst h
  exact Finset.min'_image Fin.strictMono_castSucc.monotone s ht

private theorem insb_sum_comp {E : Type*} [AddCommMonoid E] {c : Fin m} {c' : Fin (m + 1)}
    (hcomp : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp c' ↔ v ∈ H.comp c)
    (G : Fin (m + 1) → E) (hG : G (Fin.last m) = 0) :
    ∑ u ∈ (insbLeaf H a α ha).comp c', G u = ∑ u ∈ H.comp c, G u.castSucc := by
  rw [← Finset.sum_filter_add_sum_filter_not ((insbLeaf H a α ha).comp c')
    (fun u => u = Fin.last m)]
  rw [Finset.sum_eq_zero (s := ((insbLeaf H a α ha).comp c').filter fun u => u = Fin.last m)
    (fun u hu => by rw [(Finset.mem_filter.1 hu).2, hG]), zero_add]
  refine Finset.sum_nbij' (insbRet a) Fin.castSucc ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu, hne⟩ := Finset.mem_filter.1 hu
    induction u using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast i => simpa [hcomp] using hu
  · intro u hu
    exact Finset.mem_filter.2 ⟨(hcomp u).2 hu, Fin.castSucc_ne_last u⟩
  · intro u hu
    obtain ⟨-, hne⟩ := Finset.mem_filter.1 hu
    induction u using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast i => simp
  · intro u _
    simp
  · intro u hu
    obtain ⟨-, hne⟩ := Finset.mem_filter.1 hu
    induction u using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast i => simp

/-- **Coefficient spaces of components pulled back to `H⁺`.** -/
theorem insb_compCoef_init {F : Finset (Fin m)} {F' : Finset (Fin (m + 1))} {c : Fin m}
    {c' : Fin (m + 1)} (hcomp : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp c' ↔ v ∈ H.comp c)
    (hF : F' ∩ (insbLeaf H a α ha).comp c' = (F ∩ H.comp c).image Fin.castSucc)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    (fun ϕ => f (Fin.init ϕ)) ∈ compCoef (insbLeaf H a α ha) F' c' X := by
  by_cases hne : (F ∩ H.comp c).Nonempty
  · have hne' : (F' ∩ (insbLeaf H a α ha).comp c').Nonempty := by
      rw [hF]
      exact hne.image _
    rw [mem_compCoef_of_nonempty hne] at hf
    rw [mem_compCoef_of_nonempty hne']
    obtain ⟨g, hg, hfg⟩ := hf
    have hmin := insb_min'_image hne hne' hF
    refine ⟨fun ϕ => g (Fin.init ϕ), ?_, fun ϕ => ?_⟩
    · rw [hmin]
      exact insb_fixedFun_init hcomp hg
    · rw [hfg (Fin.init ϕ), hmin, hF]
      have hiff : (F ∩ H.comp c).image Fin.castSucc ⊆
          treeComp (insbLeaf H a α ha) ϕ ((F ∩ H.comp c).min' hne).castSucc ↔
          F ∩ H.comp c ⊆ treeComp H (Fin.init ϕ) ((F ∩ H.comp c).min' hne) := by
        rw [Finset.image_subset_iff]
        exact ⟨fun h v hv => (insb_mem_treeComp_castSucc ϕ _ v).1 (h v hv),
          fun h v hv => (insb_mem_treeComp_castSucc ϕ _ v).2 (h hv)⟩
      by_cases hc : F ∩ H.comp c ⊆ treeComp H (Fin.init ϕ) ((F ∩ H.comp c).min' hne)
      · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.1 hc)]
  · have hne' : ¬ (F' ∩ (insbLeaf H a α ha).comp c').Nonempty := by
      rw [hF, Finset.image_nonempty]
      exact hne
    rw [mem_compCoef_of_not_nonempty hne] at hf
    rw [mem_compCoef_of_not_nonempty hne']
    obtain ⟨g, hg, hfg⟩ := hf
    refine ⟨fun u' ϕ => Fin.lastCases (motive := fun _ => EuclideanSpace ℂ X) 0
      (fun u => g u (Fin.init ϕ)) u', fun u' => ?_, fun ϕ => ?_⟩
    · induction u' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        exact FixedFun.zero _ _ _
      | cast u =>
        simp only [Fin.lastCases_castSucc]
        exact insb_fixedFun_init hcomp (hg u)
    · beta_reduce
      rw [hfg (Fin.init ϕ), insb_sum_comp hcomp (fun u' => Fin.lastCases
        (motive := fun _ => EuclideanSpace ℂ X) 0 (fun u => g u (Fin.init ϕ)) u')
        Fin.lastCases_last]
      simp only [Fin.lastCases_castSucc]

/-- The pattern of an old component in `H⁺`. -/
theorem insb_inter_eq_image {F : Finset (Fin m)} {F' : Finset (Fin (m + 1))} {c : Fin m}
    {c' : Fin (m + 1)} (hcomp : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp c' ↔ v ∈ H.comp c)
    (hF : ∀ v, v.castSucc ∈ F' ↔ v ∈ F) (hl : Fin.last m ∉ F' ∩ (insbLeaf H a α ha).comp c') :
    F' ∩ (insbLeaf H a α ha).comp c' = (F ∩ H.comp c).image Fin.castSucc := by
  ext w
  induction w using Fin.lastCases with
  | last =>
    simp only [hl, false_iff, Finset.mem_image, not_exists, not_and]
    exact fun v _ h => Fin.castSucc_ne_last v h
  | cast v =>
    simp only [Finset.mem_inter, hF, hcomp, Finset.mem_image, Fin.castSucc_inj, exists_eq_right]

/-- **Off the boundary, a coefficient function of `H` is one of `H⁺`.** -/
theorem insb_coefS_init {F : Finset (Fin m)} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ coefS H F X) :
    (fun ϕ => f (Fin.init ϕ)) ∈ coefS (insbLeaf H a α ha) (F.image Fin.castSucc) X := by
  have hF : ∀ v : Fin m, v.castSucc ∈ F.image Fin.castSucc ↔ v ∈ F := fun v => by
    simp [Finset.mem_image]
  have hl : ∀ c' : Fin (m + 1), Fin.last m ∉ F.image Fin.castSucc ∩ (insbLeaf H a α ha).comp c' :=
    fun c' h => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h).1
      exact Fin.castSucc_ne_last v hv
  refine (Submodule.mem_iInf _).2 fun c' => ?_
  induction c' using Fin.lastCases with
  | last =>
    exact insb_compCoef_init insbLeaf_mem_comp_last
      (insb_inter_eq_image insbLeaf_mem_comp_last hF (hl _)) ((Submodule.mem_iInf _).1 hf a)
  | cast c =>
    exact insb_compCoef_init (insbLeaf_mem_comp_castSucc c)
      (insb_inter_eq_image (insbLeaf_mem_comp_castSucc c) hF (hl _))
      ((Submodule.mem_iInf _).1 hf c)

/-! ### Databases of `H⁺` -/

theorem insb_labRecs (ϕ : Fin (m + 1) → Pt n) :
    labRecs (insbLeaf H a α ha) ϕ = labRecs H (Fin.init ϕ) := by
  ext p
  simp only [labRecs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Fin.exists_fin_succ']
  simp only [insbLeaf_lab_castSucc, insbLeaf_lab_last, reduceCtorEq, and_false, or_false]
  rfl

/-- Existentials over the edges of `H⁺`. -/
private theorem insb_exists_nb_iff {P : Fin (m + 1) → Fin (m + 1) → Color → Prop} :
    (∃ u v β, (insbLeaf H a α ha).nb u β = some v ∧ P u v β) ↔
      (∃ i j β, H.nb i β = some j ∧ P i.castSucc j.castSucc β) ∨
        P a.castSucc (Fin.last m) α ∨ P (Fin.last m) a.castSucc α := by
  constructor
  · rintro ⟨u, v, β, h, hP⟩
    rw [insbLeaf_nb, insbNb_eq_some_iff ha] at h
    rcases h with ⟨i, j, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨i, j, β, h, hP⟩
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr hP)
  · rintro (⟨i, j, β, h, hP⟩ | hP | hP)
    · exact ⟨_, _, β, insbLeaf_nb_castSucc.2 h, hP⟩
    · exact ⟨_, _, α, insbLeaf_nb_new, hP⟩
    · exact ⟨_, _, α, (insbLeaf H a α ha).nb_symm _ _ _ insbLeaf_nb_new, hP⟩

theorem insb_edgeRecs_ne {ϕ : Fin (m + 1) → Pt n} {b : EdgeClass ℓ} {inv : Bool}
    {e : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) (ϕ a.castSucc) α = some ⟨b, inv, e⟩)
    {b' : EdgeClass ℓ} (hb : b' ≠ b) :
    edgeRecs (insbLeaf H a α ha) ϕ b' = edgeRecs H (Fin.init ϕ) b' := by
  ext p
  simp only [edgeRecs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [insb_exists_nb_iff]
  constructor
  · rintro (h | ⟨h1, -⟩ | ⟨-, h2⟩)
    · exact h
    · rw [hs] at h1
      exact absurd (Sigma.mk.inj_iff.1 (Option.some.inj h1)).1.symm hb
    · rw [hs] at h2
      exact absurd (Sigma.mk.inj_iff.1 (Option.some.inj h2)).1.symm hb
  · exact Or.inl

theorem insb_edgeRecs_self {ϕ : Fin (m + 1) → Pt n} {b : EdgeClass ℓ} {inv : Bool}
    {e f : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) (ϕ a.castSucc) α = some ⟨b, inv, e⟩)
    (hx : slot (ℓ := ℓ) (ϕ (Fin.last m)) α = some ⟨b, !inv, f⟩) :
    edgeRecs (insbLeaf H a α ha) ϕ b =
      insert (if inv then (f, e) else (e, f)) (edgeRecs H (Fin.init ϕ) b) := by
  ext p
  simp only [edgeRecs, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [insb_exists_nb_iff]
  rw [hs, hx]
  cases inv
  · simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and,
      Bool.not_false, Bool.false_eq_true, false_and, and_false, or_false, ↓reduceIte]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · exact Or.inl (Prod.ext h1.symm h2.symm)
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h
  · simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and,
      Bool.not_true, Bool.false_eq_true, false_and, and_false, false_or, ↓reduceIte]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · exact Or.inl (Prod.ext h1.symm h2.symm)
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h

private theorem insb_setView_none (I : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) : setView I b inv e f none = I none := by
  simp [setView]

private theorem insb_setView_ne (I : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) {b' : EdgeClass ℓ} (hb : b' ≠ b) :
    setView I b inv e f (some b') = I (some b') := by
  simp [setView, Function.update_of_ne
    (show some b' ≠ some b from fun h => hb (Option.some.inj h))]

theorem insb_setView_edges (I : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) (hl : (regView I b inv).lookup e = none)
    (hf : f ∉ (regView I b inv).image) :
    (setView I b inv e f (some b)).edges =
      insert (if inv then (f, e) else (e, f)) (I (some b)).edges := by
  rw [Database.lookup_eq_none] at hl
  cases inv
  · simp only [regView, Bool.false_eq_true, ↓reduceIte] at hl hf
    simp only [setView, Function.update_self, Bool.false_eq_true, ↓reduceIte]
    exact Database.set_edges_of_fresh _ _ _ hl hf
  · simp only [regView, ↓reduceIte] at hl hf
    simp only [setView, Function.update_self, ↓reduceIte]
    ext ⟨x, y⟩
    rw [Database.mem_inverse, Database.set_edges_of_fresh _ _ _ hl hf, Finset.mem_insert,
      Finset.mem_insert, Database.mem_inverse]
    simp only [Prod.mk.injEq]
    tauto

/-- **The database of `H⁺`** at `ϕ` is the database of `H` at `init ϕ` with the new edge record
set. -/
theorem insb_isDbOf_setView {ϕ : Fin (m + 1) → Pt n} {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H (Fin.init ϕ) I) {b : EdgeClass ℓ} {inv : Bool}
    {e f : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) (ϕ a.castSucc) α = some ⟨b, inv, e⟩)
    (hx : slot (ℓ := ℓ) (ϕ (Fin.last m)) α = some ⟨b, !inv, f⟩)
    (hl : (regView I b inv).lookup e = none) (hf : f ∉ (regView I b inv).image) :
    IsDbOf (insbLeaf H a α ha) ϕ (setView I b inv e f) := by
  refine ⟨by rw [insb_setView_none, hI.1, insb_labRecs], fun b' => ?_⟩
  by_cases hb : b' = b
  · subst hb
    rw [insb_setView_edges I b' inv e f hl hf, hI.2, insb_edgeRecs_self hs hx]
  · rw [insb_setView_ne I b inv e f hb, hI.2, insb_edgeRecs_ne hs hb]

/-- **Valid assignments of `H⁺`**: a valid assignment of `H`, a positive kernel on the new edge,
and a new point. -/
theorem insb_valid_iff {ϕ : Fin (m + 1) → Pt n} :
    Valid ℓ (insbLeaf H a α ha) ϕ ↔ Valid ℓ H (Fin.init ϕ) ∧
      0 < kappa ℓ α (ϕ a.castSucc) (ϕ (Fin.last m)) ∧
        ∀ v : Fin m, ϕ v.castSucc ≠ ϕ (Fin.last m) := by
  have hw : 0 ≤ refWeight ℓ H (Fin.init ϕ) := Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
  have hk := kappa_nonneg (ℓ := ℓ) α (ϕ a.castSucc) (ϕ (Fin.last m))
  have hinj : Function.Injective ϕ ↔
      Function.Injective (Fin.init ϕ) ∧ ∀ v : Fin m, ϕ v.castSucc ≠ ϕ (Fin.last m) := by
    constructor
    · intro h
      exact ⟨h.comp (Fin.castSucc_injective m), fun v hv => Fin.castSucc_ne_last v (h hv)⟩
    · rintro ⟨h1, h2⟩ x y hxy
      induction x using Fin.lastCases with
      | last =>
        induction y using Fin.lastCases with
        | last => rfl
        | cast j => exact absurd hxy.symm (h2 j)
      | cast i =>
        induction y using Fin.lastCases with
        | last => exact absurd hxy (h2 i)
        | cast j => rw [h1 hxy]
  simp only [Valid, insbLeaf_refWeight, hinj]
  constructor
  · rintro ⟨hpos, h1, h2⟩
    refine ⟨⟨lt_of_le_of_ne hw ?_, h1⟩, lt_of_le_of_ne hk ?_, h2⟩
    · intro h
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    · intro h
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
  · rintro ⟨⟨hpos, h1⟩, hk', h2⟩
    exact ⟨mul_pos hpos hk', h1, h2⟩

/-- **Databases of `H⁺` are the insertions of the new edge into databases of `H`.** -/
theorem insb_isDbOf_iff {ϕ : Fin (m + 1) → Pt n} (hϕ : Valid ℓ (insbLeaf H a α ha) ϕ)
    (I' : DbReg (regSize n ℓ)) :
    IsDbOf (insbLeaf H a α ha) ϕ I' ↔
      ∃ I, IsDbOf H (Fin.init ϕ) I ∧ InsRec α (ϕ a.castSucc) (ϕ (Fin.last m)) I I' := by
  obtain ⟨hv, hk, hne⟩ := insb_valid_iff.1 hϕ
  have hadm : InsAdm H α (Fin.init ϕ) (ϕ (Fin.last m)) := fun v hv => absurd hv (hne v)
  have hfresh : ∀ {I : DbReg (regSize n ℓ)}, IsDbOf H (Fin.init ϕ) I →
      ∀ {b : EdgeClass ℓ} {inv : Bool} {e f : Fin (regSize n ℓ (some b))},
      slot (ℓ := ℓ) (ϕ a.castSucc) α = some ⟨b, inv, e⟩ →
      slot (ℓ := ℓ) (ϕ (Fin.last m)) α = some ⟨b, !inv, f⟩ →
      IsDbOf (insbLeaf H a α ha) ϕ (setView I b inv e f) :=
    fun hI _ _ _ _ hs hx => insb_isDbOf_setView hI hs hx
      (edge_lookup_eq_none_of_isDbOf hv hI hs ha)
      ((mem_image_regView_iff_not_insAdm hv hI hx).not.2 (not_not.2 hadm))
  constructor
  · intro hI'
    obtain ⟨b, inv, e, f, hs, hx⟩ := kappa_ne_zero_iff.1 hk.ne'
    obtain ⟨I₀, hI₀, -⟩ := existsUnique_isDbOf (ℓ := ℓ) hv
    exact ⟨I₀, hI₀, b, inv, e, f, hs, hx, isDbOf_unique hI' (hfresh hI₀ hs hx)⟩
  · rintro ⟨I, hI, b, inv, e, f, hs, hx, rfl⟩
    exact hfresh hI hs hx

end

/-! ### Normalizations -/

/-- The normalization `Z_{H,F} = ∑_ψ 1[bdSet ψ = F] refWeight ψ` of `condDist`. -/
def insbZ (ℓ : ℕ) {k : ℕ} (G : AbsForest n k) (B : Finset (Pt n)) (F : Finset (Fin k)) : ℝ :=
  ∑ ψ, if bdSet B ψ = F then refWeight ℓ G ψ else 0

theorem insbZ_nonneg {k : ℕ} (G : AbsForest n k) (B : Finset (Pt n)) (F : Finset (Fin k)) :
    0 ≤ insbZ ℓ G B F :=
  Finset.sum_nonneg fun ψ _ => by
    split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl

section

variable {H : AbsForest n m} {a : Fin m} {α : Color} {ha : H.nb a α = none}

theorem insb_bdSet_eq_iff (B : Finset (Pt n)) {F : Finset (Fin m)} {F' : Finset (Fin (m + 1))}
    (hF : ∀ v, v.castSucc ∈ F' ↔ v ∈ F) (ϕ : Fin (m + 1) → Pt n) :
    bdSet B ϕ = F' ↔ bdSet B (Fin.init ϕ) = F ∧ (ϕ (Fin.last m) ∈ B ↔ Fin.last m ∈ F') := by
  simp only [Finset.ext_iff, bdSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.forall_fin_succ', hF]
  rfl

/-- **Normalization of `H⁺`**: `κ(ϕ a, ϕ last) μ_{H,F}(init ϕ) = (Z⁺/Z) μ_{H⁺,F'}(ϕ)` on the
pattern `F'`. -/
theorem insb_kappa_mul_condDist (B : Finset (Pt n)) {F : Finset (Fin m)}
    {F' : Finset (Fin (m + 1))} (hF : ∀ v, v.castSucc ∈ F' ↔ v ∈ F) (ϕ : Fin (m + 1) → Pt n)
    (h : bdSet B ϕ = F') :
    kappa ℓ α (ϕ a.castSucc) (ϕ (Fin.last m)) * condDist ℓ H B F (Fin.init ϕ) =
      insbZ ℓ (insbLeaf H a α ha) B F' / insbZ ℓ H B F *
        condDist ℓ (insbLeaf H a α ha) B F' ϕ := by
  have h' := ((insb_bdSet_eq_iff B hF ϕ).1 h).1
  change kappa ℓ α (ϕ a.castSucc) (ϕ (Fin.last m)) *
      ((if bdSet B (Fin.init ϕ) = F then refWeight ℓ H (Fin.init ϕ) else 0) / insbZ ℓ H B F) =
    _ * ((if bdSet B ϕ = F' then refWeight ℓ (insbLeaf H a α ha) ϕ else 0) /
      insbZ ℓ (insbLeaf H a α ha) B F')
  rw [ite_eq_left h', ite_eq_left h, insbLeaf_refWeight]
  set Z := insbZ ℓ H B F
  set Z' := insbZ ℓ (insbLeaf H a α ha) B F' with hZ'def
  set w := refWeight ℓ H (Fin.init ϕ)
  set k := kappa ℓ α (ϕ a.castSucc) (ϕ (Fin.last m))
  by_cases hZ' : Z' = 0
  · have h0 : w * k = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ψ _ => ?_)).1 hZ' ϕ (Finset.mem_univ _)
      · rw [ite_eq_left h, insbLeaf_refWeight] at this
        exact this
      · split_ifs
        · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
        · exact le_rfl
    rw [hZ', zero_div, zero_mul, ← mul_div_assoc, mul_comm k w, h0, zero_div]
  · rcases eq_or_ne Z 0 with hZ | hZ
    · simp [hZ]
    · field_simp

/-- Sums over assignments of `H⁺`. -/
private theorem insb_sum_snoc {M : Type*} [AddCommMonoid M] (g : (Fin (m + 1) → Pt n) → M) :
    ∑ ϕ, g ϕ = ∑ ϕ : Fin m → Pt n, ∑ x : Pt n, g (Fin.snoc ϕ x) := by
  rw [← (Fin.snocEquiv fun _ => Pt n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem insb_insCoef_apply (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) (ϕ : Fin m → Pt n)
    (x' : Pt n) (x : X) :
    insCoef ℓ H a α X ζ ((ϕ, x'), x) =
      (if InsAdm H α ϕ x' then ((Real.sqrt (kappa ℓ α (ϕ a) x') : ℝ) : ℂ) else 0) * ζ (ϕ, x) :=
  rfl

private theorem insb_weightMap_apply {k : ℕ} (μ : (Fin k → Pt n) → ℝ)
    (f : (Fin k → Pt n) → EuclideanSpace ℂ X) (ϕ : Fin k → Pt n) (x : X) :
    weightMap μ X f (ϕ, x) = ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x :=
  rfl

/-- One term of `insMap` against one term of `dbMap` of `H⁺`. -/
private theorem insb_term (B : Finset (Pt n)) {F : Finset (Fin m)} {F' : Finset (Fin (m + 1))}
    (hF : ∀ v, v.castSucc ∈ F' ↔ v ∈ F) (f : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (f' : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X)
    (hf' : ∀ ϕ, bdSet B ϕ = F' → f' ϕ = f (Fin.init ϕ)) (ϕ : Fin m → Pt n) (x' : Pt n)
    (x : X) (I' : DbReg (regSize n ℓ)) :
    (if Valid ℓ H ϕ ∧ x = x ∧ InsAdm H α ϕ x' ∧ ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I'
      then (1 : ℂ) else 0) *
      diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        (∀ v, q.1.1 v ≠ q.1.2) ∧ (q.1.2 ∈ B ↔ Fin.last m ∈ F'))
        (insCoef ℓ H a α X (weightMap (condDist ℓ H B F) X f)) ((ϕ, x'), x) =
    ((Real.sqrt (insbZ ℓ (insbLeaf H a α ha) B F' / insbZ ℓ H B F) : ℝ) : ℂ) *
      (if Valid ℓ (insbLeaf H a α ha) (Fin.snoc ϕ x') ∧
          IsDbOf (insbLeaf H a α ha) (Fin.snoc ϕ x') I'
        then weightMap (condDist ℓ (insbLeaf H a α ha) B F') X f' (Fin.snoc ϕ x', x) else 0) := by
  set ϕ' : Fin (m + 1) → Pt n := Fin.snoc ϕ x' with hϕ'
  have hinit : Fin.init ϕ' = ϕ := Fin.init_snoc _ _
  have hlast : ϕ' (Fin.last m) = x' := Fin.snoc_last _ _
  have hcs : ∀ i, ϕ' i.castSucc = ϕ i := fun i => Fin.snoc_castSucc _ _ _
  rw [diagProj_apply, insb_insCoef_apply, insb_weightMap_apply, insb_weightMap_apply]
  dsimp only
  by_cases hV : Valid ℓ (insbLeaf H a α ha) ϕ'
  · have hV' := insb_valid_iff.1 hV
    simp only [hinit, hlast, hcs] at hV'
    obtain ⟨hv, hk, hne⟩ := hV'
    have hadm : InsAdm H α ϕ x' := fun v hv => absurd hv (hne v)
    have hdb := insb_isDbOf_iff hV I'
    simp only [hinit, hlast, hcs] at hdb
    rw [hdb]
    by_cases hD : ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I'
    · have e1 : Valid ℓ H ϕ ∧ x = x ∧ InsAdm H α ϕ x' ∧
          ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I' := ⟨hv, rfl, hadm, hD⟩
      have e2 : Valid ℓ (insbLeaf H a α ha) ϕ' ∧ ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I' :=
        ⟨hV, hD⟩
      rw [ite_eq_left e1, ite_eq_left e2, one_mul, ite_eq_left hadm]
      by_cases hB : bdSet B ϕ' = F'
      · obtain ⟨-, hB2⟩ := (insb_bdSet_eq_iff B hF ϕ').1 hB
        rw [hlast] at hB2
        have e3 : (∀ v, ϕ v ≠ x') ∧ (x' ∈ B ↔ Fin.last m ∈ F') := ⟨hne, hB2⟩
        rw [ite_eq_left e3, hf' ϕ' hB, hinit]
        have hn := insb_kappa_mul_condDist (ha := ha) (ℓ := ℓ) B hF ϕ' hB
        rw [hinit, hlast, hcs] at hn
        have hs : Real.sqrt (kappa ℓ α (ϕ a) x') * Real.sqrt (condDist ℓ H B F ϕ) =
            Real.sqrt (insbZ ℓ (insbLeaf H a α ha) B F' / insbZ ℓ H B F) *
              Real.sqrt (condDist ℓ (insbLeaf H a α ha) B F' ϕ') := by
          rw [← Real.sqrt_mul hk.le, hn,
            Real.sqrt_mul (div_nonneg (insbZ_nonneg _ _ _) (insbZ_nonneg _ _ _))]
        rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs]
      · have h0 : condDist ℓ (insbLeaf H a α ha) B F' ϕ' = 0 := by
          change (if bdSet B ϕ' = F' then _ else 0) / _ = 0
          rw [ite_eq_right hB, zero_div]
        rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero]
        split_ifs with hP
        · have hF0 : bdSet B ϕ ≠ F := fun h => hB ((insb_bdSet_eq_iff B hF ϕ').2
            ⟨by rw [hinit]; exact h, by rw [hlast]; exact hP.2⟩)
          have h0' : condDist ℓ H B F ϕ = 0 := by
            change (if bdSet B ϕ = F then _ else 0) / _ = 0
            rw [ite_eq_right hF0, zero_div]
          rw [h0', Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero]
        · rfl
    · have e1 : ¬ (Valid ℓ H ϕ ∧ x = x ∧ InsAdm H α ϕ x' ∧
          ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I') := fun h => hD h.2.2.2
      have e2 : ¬ (Valid ℓ (insbLeaf H a α ha) ϕ' ∧
          ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I') := fun h => hD h.2
      rw [ite_eq_right e1, ite_eq_right e2, zero_mul, mul_zero]
  · have e2 : ¬ (Valid ℓ (insbLeaf H a α ha) ϕ' ∧ IsDbOf (insbLeaf H a α ha) ϕ' I') :=
      fun h => hV h.1
    rw [ite_eq_right e2, mul_zero]
    by_cases h1 : Valid ℓ H ϕ ∧ x = x ∧ InsAdm H α ϕ x' ∧
        ∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) x' I I'
    · rw [ite_eq_left h1, one_mul]
      by_cases hP : (∀ v, ϕ v ≠ x') ∧ (x' ∈ B ↔ Fin.last m ∈ F')
      · rw [ite_eq_left hP, ite_eq_left h1.2.2.1]
        have hk0 : kappa ℓ α (ϕ a) x' = 0 := by
          by_contra hk
          apply hV
          rw [insb_valid_iff]
          simp only [hinit, hlast, hcs]
          exact ⟨h1.1, lt_of_le_of_ne (kappa_nonneg _ _ _) (Ne.symm hk), hP.1⟩
        rw [hk0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      · rw [ite_eq_right hP]
    · rw [ite_eq_right h1, zero_mul]

/-- **`insMap` of a pattern-restricted coefficient is `dbMap` of `H⁺`** (up to the normalization
constant `√(Z⁺/Z)`), for any pattern `F'` of `H⁺` extending `F` and any coefficient `f'` of `H⁺`
agreeing with `f ∘ init` on the pattern `F'`. -/
theorem insb_insMap_eq (B : Finset (Pt n)) {F : Finset (Fin m)} {F' : Finset (Fin (m + 1))}
    (hF : ∀ v, v.castSucc ∈ F' ↔ v ∈ F) (f : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (f' : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X)
    (hf' : ∀ ϕ, bdSet B ϕ = F' → f' ϕ = f (Fin.init ϕ)) :
    insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        (∀ v, q.1.1 v ≠ q.1.2) ∧ (q.1.2 ∈ B ↔ Fin.last m ∈ F'))
      (insCoef ℓ H a α X (weightMap (condDist ℓ H B F) X f))) =
      ((Real.sqrt (insbZ ℓ (insbLeaf H a α ha) B F' / insbZ ℓ H B F) : ℝ) : ℂ) •
        dbMap ℓ (insbLeaf H a α ha) X (weightMap (condDist ℓ (insbLeaf H a α ha) B F') X f') := by
  ext ⟨x, I'⟩
  rw [insMap_apply, PiLp.smul_apply, dbMap_apply_eq_sum, smul_eq_mul, Finset.mul_sum,
    insb_sum_snoc, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right fun h => hy h.2.1, zero_mul])
    (by simp)]
  exact insb_term B hF f f' hf' ϕ x' x I'

end

/-! ### The coefficient of a new boundary leaf -/

/-- A boundary point is not a weld point. -/
theorem insb_not_mem_weldPts_of_mem_bdPts (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {x : Pt n}
    (hx : x ∈ bdPts n ℓ) : x ∉ weldPts n := by
  simp only [bdPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx
  obtain ⟨v, hv, hc⟩ := hx
  intro hw
  simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hw
  obtain ⟨v', hv', hc'⟩ := hw
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  omega

/-- **The coefficient of `H⁺` for a new boundary leaf**: `f ∘ init` where the new edge is a tree
edge (the leaf lies in the tree component of `a`), `0` otherwise. -/
def insbBdCoef (H : AbsForest n m) (a : Fin m) (α : Color) (ha : H.nb a α = none)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) (ϕ : Fin (m + 1) → Pt n) : EuclideanSpace ℂ X :=
  if Fin.last m ∈ treeComp (insbLeaf H a α ha) ϕ a.castSucc then f (Fin.init ϕ) else 0

section

variable {H : AbsForest n m} {a : Fin m} {α : Color} {ha : H.nb a α = none}

/-- **A coefficient fixed at `a` gives a coefficient of `H⁺` fixed at `a`** for the pattern
`F ∪ {last}`. -/
theorem insb_rootFixed_bd {F : Finset (Fin m)} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : RootFixed H F a f) :
    RootFixed (insbLeaf H a α ha) (insert (Fin.last m) (F.image Fin.castSucc)) a.castSucc
      (insbBdCoef H a α ha f) := by
  obtain ⟨hfix, hbd, hother⟩ := hf
  have hcompa : ∀ v, v.castSucc ∈ (insbLeaf H a α ha).comp a.castSucc ↔ v ∈ H.comp a :=
    insbLeaf_mem_comp_castSucc a
  have hF : ∀ v : Fin m, v.castSucc ∈ insert (Fin.last m) (F.image Fin.castSucc) ↔ v ∈ F :=
    fun v => by simp [Fin.castSucc_ne_last]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := insb_fixedFun_init hcompa hfix
    refine ⟨fun d o => if Fin.last m ∈ d.1 then k d o else 0, fun ϕ => ?_⟩
    simp only [insbBdCoef]
    rw [← (hk ϕ : f (Fin.init ϕ) = _)]
    rfl
  · intro ϕ hϕ w hw
    simp only [insbBdCoef] at hϕ
    split_ifs at hϕ with hl
    · obtain ⟨hwF, hwc⟩ := Finset.mem_inter.1 hw
      induction w using Fin.lastCases with
      | last => exact hl
      | cast v =>
        exact (insb_mem_treeComp_castSucc ϕ a v).2
          (hbd _ hϕ (Finset.mem_inter.2 ⟨(hF v).1 hwF, (hcompa v).1 hwc⟩))
    · exact absurd rfl hϕ
  · intro c' hc'
    induction c' using Fin.lastCases with
    | last => exact absurd ((insbLeaf_last_mem_comp a).2 (mem_comp_self H a)) hc'
    | cast c =>
      have hc : c ∉ H.comp a := fun h => hc' ((hcompa c).2 h)
      have hca : a ∉ H.comp c := by
        simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact fun h => hc h.symm
      have hF' := insb_inter_eq_image (ha := ha) (insbLeaf_mem_comp_castSucc c) hF
        (fun h => hca ((insbLeaf_last_mem_comp (ha := ha) c).1 (Finset.mem_inter.1 h).2))
      have h1 := insb_compCoef_init (insbLeaf_mem_comp_castSucc c) hF' (hother c hc)
      have h2 := compCoef_smul_outside (fun o => if Fin.last m ∈ treeComp (insbLeaf H a α ha)
        (fun v => (o v).getD ⟨0, Nat.two_pow_pos _⟩) a.castSucc then (1 : ℂ) else 0) h1
      convert h2 using 1
      funext ϕ
      have htc : treeComp (insbLeaf H a α ha) (fun v =>
          (outside (insbLeaf H a α ha) c.castSucc ϕ v).getD ⟨0, Nat.two_pow_pos _⟩)
          a.castSucc = treeComp (insbLeaf H a α ha) ϕ a.castSucc := by
        refine treeComp_congr fun v hv => ?_
        have hv' : v ∉ (insbLeaf H a α ha).comp c.castSucc := by
          intro hvc
          apply hc'
          rw [← comp_eq_of_mem hv, comp_eq_of_mem hvc]
          exact mem_comp_self _ _
        simp [outside, hv']
      simp only [insbBdCoef, htc]
      split_ifs <;> simp

end

end

/-! ### Targets -/

/-- **Good part, new endpoint off the boundary** [WT26, proof of Lemma 4.6] (remaining gap):
attaching the new point `x' ∉ range ϕ ∪ V_bd` keeps the whole coefficient good.

Proof route. Let `H⁺` be `H` plus a new unlabelled leaf `last = Fin.last m` joined to `a` by the
colour `α` (`nb⁺ a α = last`; acyclic by `IsAcyclic.sup_edge_of_not_reachable` after mapping `H` by
`Fin.castSucc`; `records H⁺ = records H + 1 ≤ t + 1`). For `ϕ⁺ = (ϕ, x')`:
`refWeight H⁺ ϕ⁺ = refWeight H ϕ · κ_α(ϕ a, x')`, `Valid H⁺ ϕ⁺ ↔ Valid H ϕ ∧ κ > 0 ∧ x' ∉ range ϕ`,
and `IsDbOf H⁺ ϕ⁺ I'` iff `InsRec α (ϕ a) x' I_ϕ I'` (the new edge record is fresh: `nb a α = none`,
`x' ∉ range ϕ`; `Database.set_edges_of_fresh`). So the vector equals
`√(Z⁺/Z) • dbMap H⁺ (weightMap (condDist ℓ H⁺ V_bd F⁺) (f ∘ restrict))` with `F⁺ = F.map castSucc`,
`Z = ∑_ψ 1[bdSet ψ = F] refWeight H ψ`, `Z⁺` the same for `(H⁺, F⁺)` (if `Z = 0` the vector is `0`).
`f ∘ restrict ∈ coefS H⁺ F⁺`: `treeComp H⁺ ϕ⁺ u ∩ old = treeComp H ϕ u` and the same for `fixSet`
(the new vertex is a leaf), so `W^fix_u(H)` is a function of `W^fix_u(H⁺)`; the pattern of the
component of `a` is unchanged (`last ∉ F⁺`). Conclude with `dbMap_mem_goodSpaceW`. -/
theorem insMap_new_mem_goodSpaceW (_hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (_hℓn : ℓ ≤ n - 4) {t : ℕ}
    (H : AbsForest n m) (hH : H.records ≤ t) {a : Fin m} {α : Color} (ha : H.nb a α = none)
    (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ bdPts n ℓ)
      (insCoef ℓ H a α X (weightMap (condDist ℓ H (bdPts n ℓ) F) X f))) ∈
      goodSpaceW X ℓ (bdPts n ℓ) (t + 1) := by
  have hF : ∀ v : Fin m, v.castSucc ∈ F.image Fin.castSucc ↔ v ∈ F := fun v => by simp
  have hl : Fin.last m ∉ F.image Fin.castSucc := by simp
  have hP : (fun q : ((Fin m → Pt n) × Pt n) × X => (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ bdPts n ℓ) =
      fun q => (∀ v, q.1.1 v ≠ q.1.2) ∧
        (q.1.2 ∈ bdPts n ℓ ↔ Fin.last m ∈ F.image Fin.castSucc) := by
    funext q
    simp only [hl, iff_false]
  rw [hP, insb_insMap_eq (ha := ha) (bdPts n ℓ) hF f (fun ϕ => f (Fin.init ϕ)) fun _ _ => rfl]
  refine Submodule.smul_mem _ _ (dbMap_mem_goodSpaceW _ _ ?_ _
    (Submodule.mem_map_of_mem (insb_coefS_init hf)))
  rw [insbLeaf_records]
  omega

/-- **Good part, new endpoint on the boundary** [WT26, proof of Lemma 4.6] (remaining gap): for a
coefficient fixed at `a`, attaching the new point `x' ∈ V_bd ∖ range ϕ` keeps goodness.

Proof route. As for `insMap_new_mem_goodSpaceW` with `H⁺`, now with the pattern
`F⁺ = F.map castSucc ∪ {last}` (`last` is the largest index). On the support of `condDist H⁺ F⁺`
the new edge is not a weld (`V_bd ∩ V_weld = ∅`), so `C^tree_last(H⁺) = C^tree_a(H) ∪ {last}`.
If `F ∩ U_a = ∅`, then `c⁺ = last` and `W^fix_a(H)` is a function of `W^fix_last(H⁺)`. If
`F ∩ U_a ≠ ∅` (`c = min'`), then `c⁺ = c`, and on `f ≠ 0` (`RootFixed`: `F ∩ U_a ⊆ C^tree_a`) the
indicator `F⁺ ∩ U⁺ ⊆ C^tree_c(H⁺)` equals `1[F ∩ U_a ⊆ C^tree_c(H)] 1[a ∈ C^tree_c(H)]`, and
`W^fix_c(H) = W^fix_a(H)`. Other components: `compCoef` memberships transfer (their outside
gains `last`). Normalization as before. -/
theorem insMap_newBd_mem_goodSpaceW (_hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (H : AbsForest n m) (hH : H.records ≤ t) {a : Fin m} {α : Color} (ha : H.nb a α = none)
    (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : RootFixed H F a f) :
    insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∈ bdPts n ℓ)
      (insCoef ℓ H a α X (weightMap (condDist ℓ H (bdPts n ℓ) F) X f))) ∈
      goodSpaceW X ℓ (bdPts n ℓ) (t + 1) := by
  have hF : ∀ v : Fin m, v.castSucc ∈ insert (Fin.last m) (F.image Fin.castSucc) ↔ v ∈ F :=
    fun v => by simp [Fin.castSucc_ne_last]
  have hl : Fin.last m ∈ insert (Fin.last m) (F.image Fin.castSucc) := Finset.mem_insert_self _ _
  have hP : (fun q : ((Fin m → Pt n) × Pt n) × X => (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∈ bdPts n ℓ) =
      fun q => (∀ v, q.1.1 v ≠ q.1.2) ∧
        (q.1.2 ∈ bdPts n ℓ ↔ Fin.last m ∈ insert (Fin.last m) (F.image Fin.castSucc)) := by
    funext q
    simp only [hl, iff_true]
  have hf' : ∀ ϕ, bdSet (bdPts n ℓ) ϕ = insert (Fin.last m) (F.image Fin.castSucc) →
      insbBdCoef H a α ha f ϕ = f (Fin.init ϕ) := by
    intro ϕ hϕ
    have hlB : ϕ (Fin.last m) ∈ bdPts n ℓ := by
      have h := hϕ ▸ hl
      simpa [bdSet] using h
    unfold insbBdCoef
    rw [ite_eq_left (insb_last_mem_treeComp_self ϕ fun h =>
      insb_not_mem_weldPts_of_mem_bdPts hℓ2 hℓn hlB h.2)]
  rw [hP, insb_insMap_eq (ha := ha) (bdPts n ℓ) hF f (insbBdCoef H a α ha f) hf']
  refine Submodule.smul_mem _ _ (dbMap_mem_goodSpaceW _ _ ?_ _
    (Submodule.mem_map_of_mem (insb_rootFixed_bd hf).mem_coefS))
  rw [insbLeaf_records]
  omega

/-! From worker INSC. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

variable {m : ℕ} {X : Type} [Fintype X]

/-- The neighbours of `H` plus the edge `a —α— v`. -/
private def inscJoinNb (H : AbsForest n m) (a v : Fin m) (α : Color) (u : Fin m) (β : Color) :
    Option (Fin m) :=
  if u = a ∧ β = α then some v else if u = v ∧ β = α then some a else H.nb u β

private theorem insc_ne_of_not_mem_comp {H : AbsForest n m} {a v : Fin m} (hav : v ∉ H.comp a) :
    a ≠ v := fun h => hav (h ▸ mem_comp_self H a)

private theorem insc_nb_eq_some {H : AbsForest n m} {a v : Fin m} {α : Color}
    (ha : H.nb a α = none) (hv : H.nb v α = none) (hav : a ≠ v) {u w : Fin m} {β : Color} :
    inscJoinNb H a v α u β = some w ↔
      (u = a ∧ β = α ∧ w = v) ∨ (u = v ∧ β = α ∧ w = a) ∨ H.nb u β = some w := by
  unfold inscJoinNb
  by_cases h1 : u = a ∧ β = α
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩, ha]
    constructor
    · intro h
      exact Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
    · rintro (⟨-, -, rfl⟩ | ⟨h, -, -⟩ | h)
      · rfl
      · exact absurd h hav
      · cases h
  · rw [ite_eq_right h1]
    by_cases h2 : u = v ∧ β = α
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_left ⟨rfl, rfl⟩, hv]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
      · rintro (⟨h, -, -⟩ | ⟨-, -, rfl⟩ | h)
        · exact absurd h.symm hav
        · rfl
        · cases h
    · rw [ite_eq_right h2]
      constructor
      · intro h
        exact Or.inr (Or.inr h)
      · rintro (⟨h, h', -⟩ | ⟨h, h', -⟩ | h)
        · exact absurd ⟨h, h'⟩ h1
        · exact absurd ⟨h, h'⟩ h2
        · exact h

private theorem insc_mem_comp_of_nb {H : AbsForest n m} {u w : Fin m} {β : Color}
    (h : H.nb u β = some w) : w ∈ H.comp u :=
  mem_comp_of_adj (mem_comp_self H u)
    ⟨fun huw => H.nb_irrefl u β (huw ▸ h), Or.inl ⟨β, h⟩⟩

private theorem insc_mem_comp_of_nb' {H : AbsForest n m} {u w : Fin m} {β : Color}
    (h : H.nb w β = some u) : w ∈ H.comp u :=
  mem_comp_of_adj (mem_comp_self H u)
    ⟨fun huw => H.nb_irrefl w β (huw ▸ h), Or.inr ⟨β, h⟩⟩

/-- The graph of `H` plus the edge `a —α— v`. -/
private theorem insc_graph_eq {H : AbsForest n m} {a v : Fin m} {α : Color}
    (ha : H.nb a α = none) (hv : H.nb v α = none) (hav : a ≠ v) :
    (SimpleGraph.fromRel fun u w => ∃ β, inscJoinNb H a v α u β = some w) =
      H.graph ⊔ SimpleGraph.edge a v := by
  ext x y
  simp only [SimpleGraph.fromRel_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj, AbsForest.graph,
    insc_nb_eq_some ha hv hav]
  constructor
  · rintro ⟨hxy, ⟨β, h | h | h⟩ | ⟨β, h | h | h⟩⟩
    · exact Or.inr ⟨Or.inl ⟨h.1, h.2.2⟩, hxy⟩
    · exact Or.inr ⟨Or.inr ⟨h.1, h.2.2⟩, hxy⟩
    · exact Or.inl ⟨hxy, Or.inl ⟨β, h⟩⟩
    · exact Or.inr ⟨Or.inr ⟨h.2.2, h.1⟩, hxy⟩
    · exact Or.inr ⟨Or.inl ⟨h.2.2, h.1⟩, hxy⟩
    · exact Or.inl ⟨hxy, Or.inr ⟨β, h⟩⟩
  · rintro (⟨hxy, ⟨β, h⟩ | ⟨β, h⟩⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hxy⟩)
    · exact ⟨hxy, Or.inl ⟨β, Or.inr (Or.inr h)⟩⟩
    · exact ⟨hxy, Or.inr ⟨β, Or.inr (Or.inr h)⟩⟩
    · exact ⟨hxy, Or.inl ⟨α, Or.inl ⟨h1, rfl, h2⟩⟩⟩
    · exact ⟨hxy, Or.inl ⟨α, Or.inr (Or.inl ⟨h1, rfl, h2⟩)⟩⟩

/-- **`H` plus the edge `a —α— v`** between two components (both endpoints without `α`-edge). -/
private def inscJoin (H : AbsForest n m) {a v : Fin m} {α : Color} (ha : H.nb a α = none)
    (hv : H.nb v α = none) (hav : v ∉ H.comp a) : AbsForest n m where
  nb := inscJoinNb H a v α
  nb_symm u w β h := by
    have hne := insc_ne_of_not_mem_comp hav
    rw [insc_nb_eq_some ha hv hne] at h ⊢
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inr (H.nb_symm _ _ _ h))
  nb_irrefl u β h := by
    have hne := insc_ne_of_not_mem_comp hav
    rw [insc_nb_eq_some ha hv hne] at h
    rcases h with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩ | h
    · exact hne h
    · exact hne h.symm
    · exact H.nb_irrefl u β h
  nb_simple u w β γ h₁ h₂ := by
    have hne := insc_ne_of_not_mem_comp hav
    rw [insc_nb_eq_some ha hv hne] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h₁ <;>
      rcases h₂ with ⟨h₂, rfl, h₂'⟩ | ⟨h₂, rfl, h₂'⟩ | h₂
    · rfl
    · exact absurd h₂ hne
    · exact absurd (insc_mem_comp_of_nb h₂) hav
    · exact absurd h₂.symm hne
    · rfl
    · exact absurd (insc_mem_comp_of_nb' h₂) hav
    · subst h₂; subst h₂'
      exact absurd (insc_mem_comp_of_nb h₁) hav
    · subst h₂; subst h₂'
      exact absurd (insc_mem_comp_of_nb' h₁) hav
    · exact H.nb_simple _ _ _ _ h₁ h₂
  acyclic := by
    rw [insc_graph_eq ha hv (insc_ne_of_not_mem_comp hav)]
    refine H.acyclic.sup_edge_of_not_reachable ?_
    intro h
    exact hav (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  lab := H.lab
  lab_inj := H.lab_inj
  recorded u := by
    rcases H.recorded u with h | ⟨β, h⟩
    · exact Or.inl h
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
      refine Or.inr ⟨β, ?_⟩
      rw [show inscJoinNb H a v α u β = some w from
        (insc_nb_eq_some ha hv (insc_ne_of_not_mem_comp hav)).2 (Or.inr (Or.inr hw))]
      simp

/-- Transfer of reachability along a set closed under adjacency. -/
private theorem insc_reachable_transfer {V : Type*} {G G' : SimpleGraph V} {S : Set V}
    (hS : ∀ x y, x ∈ S → G.Adj x y → y ∈ S ∧ G'.Adj x y) {u w : V} (hu : u ∈ S)
    (huw : G.Reachable u w) : w ∈ S ∧ G'.Reachable u w := by
  obtain ⟨p⟩ := huw
  induction p with
  | nil => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | cons h _ ih =>
    obtain ⟨hb, h'⟩ := hS _ _ hu h
    obtain ⟨hw, hr⟩ := ih hb
    exact ⟨hw, h'.reachable.trans hr⟩

private theorem insc_treeGraph_le_graph (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ H.graph := by
  intro u v ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rcases h with ⟨α, hα, _⟩ | ⟨α, hα, _⟩
  · exact Or.inl ⟨α, hα⟩
  · exact Or.inr ⟨α, hα⟩

private theorem insc_mem_comp_iff {H : AbsForest n m} {u w : Fin m} :
    w ∈ H.comp u ↔ H.graph.Reachable u w := by
  simp [AbsForest.comp]

private theorem insc_mem_comp_comm {H : AbsForest n m} {u w : Fin m} (h : w ∈ H.comp u) :
    u ∈ H.comp w := by
  rw [insc_mem_comp_iff] at h ⊢
  exact h.symm

section

variable {H : AbsForest n m} {a v : Fin m} {α : Color} (ha : H.nb a α = none)
  (hv : H.nb v α = none) (hav : v ∉ H.comp a)

include ha hv hav

private theorem insc_join_nb (u : Fin m) (β : Color) :
    (inscJoin H ha hv hav).nb u β = inscJoinNb H a v α u β := rfl

private theorem insc_join_graph :
    (inscJoin H ha hv hav).graph = H.graph ⊔ SimpleGraph.edge a v :=
  insc_graph_eq ha hv (insc_ne_of_not_mem_comp hav)

private theorem insc_join_nb_of_nb {u w : Fin m} {β : Color} (h : H.nb u β = some w) :
    (inscJoin H ha hv hav).nb u β = some w :=
  (insc_nb_eq_some ha hv (insc_ne_of_not_mem_comp hav)).2 (Or.inr (Or.inr h))

private theorem insc_join_nb_a : (inscJoin H ha hv hav).nb a α = some v :=
  (insc_nb_eq_some ha hv (insc_ne_of_not_mem_comp hav)).2 (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem insc_join_nb_of_ne {u : Fin m} (hua : u ≠ a) (huv : u ≠ v) (β : Color) :
    (inscJoin H ha hv hav).nb u β = H.nb u β := by
  change inscJoinNb H a v α u β = H.nb u β
  unfold inscJoinNb
  rw [ite_eq_right fun h => hua h.1, ite_eq_right fun h => huv h.1]

private theorem insc_graph_le : H.graph ≤ (inscJoin H ha hv hav).graph := by
  rw [insc_join_graph ha hv hav]
  exact le_sup_left

private theorem insc_join_adj_av : (inscJoin H ha hv hav).graph.Adj a v := by
  rw [insc_join_graph ha hv hav, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, insc_ne_of_not_mem_comp hav⟩

private theorem insc_join_adj_of_ne {x y : Fin m} (hxa : x ≠ a) (hxv : x ≠ v) :
    (inscJoin H ha hv hav).graph.Adj x y ↔ H.graph.Adj x y := by
  rw [insc_join_graph ha hv hav, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩)
    · exact h
    · exact absurd h hxa
    · exact absurd h hxv
  · exact Or.inl

private theorem insc_comp_subset (u : Fin m) : H.comp u ⊆ (inscJoin H ha hv hav).comp u := by
  intro w hw
  rw [insc_mem_comp_iff] at hw ⊢
  exact hw.mono (insc_graph_le ha hv hav)

private theorem insc_comp_v_subset : H.comp v ⊆ (inscJoin H ha hv hav).comp a := by
  intro w hw
  have h1 := insc_comp_subset ha hv hav v hw
  rw [insc_mem_comp_iff] at h1 ⊢
  exact (insc_join_adj_av ha hv hav).reachable.trans h1

private theorem insc_join_comp_subset :
    (inscJoin H ha hv hav).comp a ⊆ H.comp a ∪ H.comp v := by
  intro w hw
  rw [insc_mem_comp_iff] at hw
  refine Finset.mem_coe.1 (insc_reachable_transfer (G' := (inscJoin H ha hv hav).graph)
    (S := ↑(H.comp a ∪ H.comp v)) ?_ (by simp [mem_comp_self]) hw).1
  intro x y hx hxy
  refine ⟨?_, hxy⟩
  rw [insc_join_graph ha hv hav, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hxy
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx ⊢
  rcases hxy with h | ⟨⟨-, rfl⟩ | ⟨-, rfl⟩, -⟩
  · rcases hx with hx | hx
    · exact Or.inl (mem_comp_of_adj hx h)
    · exact Or.inr (mem_comp_of_adj hx h)
  · exact Or.inr (mem_comp_self H _)
  · exact Or.inl (mem_comp_self H _)

/-- Vertices outside the merged component avoid both endpoints. -/
private theorem insc_ne_of_not_mem_join {c x : Fin m} (hc : c ∉ (inscJoin H ha hv hav).comp a)
    (hx : x ∈ (inscJoin H ha hv hav).comp c) : x ≠ a ∧ x ≠ v := by
  constructor
  · rintro rfl
    exact hc (insc_mem_comp_comm hx)
  · rintro rfl
    have hva : x ∈ (inscJoin H ha hv hav).comp a := insc_comp_v_subset ha hv hav (mem_comp_self H x)
    rw [← comp_eq_of_mem hva] at hc
    exact hc (insc_mem_comp_comm hx)

private theorem insc_join_comp_eq {c : Fin m} (hc : c ∉ (inscJoin H ha hv hav).comp a) :
    (inscJoin H ha hv hav).comp c = H.comp c := by
  ext w
  constructor
  · intro hw
    rw [insc_mem_comp_iff] at hw
    rw [insc_mem_comp_iff]
    refine (insc_reachable_transfer (G' := H.graph)
      (S := ↑((inscJoin H ha hv hav).comp c)) ?_ (mem_comp_self _ c) hw).2
    intro x y hx hxy
    have hx' := insc_ne_of_not_mem_join ha hv hav hc hx
    exact ⟨mem_comp_of_adj hx hxy, (insc_join_adj_of_ne ha hv hav hx'.1 hx'.2).1 hxy⟩
  · exact fun hw => insc_comp_subset ha hv hav c hw

private theorem insc_treeGraph_le (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ treeGraph (inscJoin H ha hv hav) ϕ := by
  intro x y ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rcases h with ⟨β, hβ, hw⟩ | ⟨β, hβ, hw⟩
  · exact Or.inl ⟨β, insc_join_nb_of_nb ha hv hav hβ, hw⟩
  · exact Or.inr ⟨β, insc_join_nb_of_nb ha hv hav hβ, hw⟩

private theorem insc_treeComp_subset (ϕ : Fin m → Pt n) (u : Fin m) :
    treeComp H ϕ u ⊆ treeComp (inscJoin H ha hv hav) ϕ u := by
  intro w hw
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hw.mono (insc_treeGraph_le ha hv hav ϕ)

private theorem insc_fixSet_subset (ϕ : Fin m → Pt n) (u : Fin m) :
    fixSet H ϕ u ⊆ fixSet (inscJoin H ha hv hav) ϕ u := by
  intro w hw
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with hw | ⟨z, hz, hzw⟩
  · exact Or.inl (insc_treeComp_subset ha hv hav ϕ u hw)
  · exact Or.inr ⟨z, insc_treeComp_subset ha hv hav ϕ u hz, insc_graph_le ha hv hav hzw⟩

/-- If the new edge is not a weld, `v` joins the tree component of `a`. -/
private theorem insc_treeComp_v {ϕ : Fin m → Pt n} (hw : ¬ (ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n)) :
    treeComp (inscJoin H ha hv hav) ϕ v = treeComp (inscJoin H ha hv hav) ϕ a := by
  refine treeComp_eq_of_mem ?_
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  refine SimpleGraph.Adj.reachable ⟨insc_ne_of_not_mem_comp hav, Or.inl ⟨α, ?_, hw⟩⟩
  exact insc_join_nb_a ha hv hav

private theorem insc_fixSet_v {ϕ : Fin m → Pt n} (hw : ¬ (ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n)) :
    fixSet (inscJoin H ha hv hav) ϕ v = fixSet (inscJoin H ha hv hav) ϕ a := by
  simp only [fixSet, insc_treeComp_v ha hv hav hw]

private theorem insc_a_mem_fixSet (ϕ : Fin m → Pt n) : a ∈ fixSet (inscJoin H ha hv hav) ϕ a :=
  treeComp_subset_fixSet _ ϕ a (mem_treeComp_self _ ϕ a)

private theorem insc_v_mem_fixSet (ϕ : Fin m → Pt n) : v ∈ fixSet (inscJoin H ha hv hav) ϕ a := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨a, mem_treeComp_self _ ϕ a, insc_join_adj_av ha hv hav⟩

/-- Away from the merged component, the tree components and fixed sets are unchanged. -/
private theorem insc_treeComp_eq_of_not_mem {u : Fin m} (hu : u ∉ (inscJoin H ha hv hav).comp a)
    (ϕ : Fin m → Pt n) : treeComp (inscJoin H ha hv hav) ϕ u = treeComp H ϕ u := by
  refine Finset.Subset.antisymm ?_ (insc_treeComp_subset ha hv hav ϕ u)
  intro w hw
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  refine (insc_reachable_transfer (G' := treeGraph H ϕ)
    (S := ↑((inscJoin H ha hv hav).comp u)) ?_ (mem_comp_self _ u) hw).2
  intro x y hx hxy
  have hy : y ∈ (inscJoin H ha hv hav).comp u :=
    mem_comp_of_adj hx (insc_treeGraph_le_graph _ ϕ hxy)
  refine ⟨hy, ?_⟩
  have hx' := insc_ne_of_not_mem_join ha hv hav hu hx
  have hy' := insc_ne_of_not_mem_join ha hv hav hu hy
  obtain ⟨hne, h⟩ := hxy
  refine ⟨hne, ?_⟩
  simp only [insc_join_nb_of_ne ha hv hav hx'.1 hx'.2,
    insc_join_nb_of_ne ha hv hav hy'.1 hy'.2] at h
  exact h

private theorem insc_fixSet_eq_of_not_mem {u : Fin m} (hu : u ∉ (inscJoin H ha hv hav).comp a)
    (ϕ : Fin m → Pt n) : fixSet (inscJoin H ha hv hav) ϕ u = fixSet H ϕ u := by
  ext w
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    insc_treeComp_eq_of_not_mem ha hv hav hu ϕ]
  refine or_congr_right ⟨fun ⟨z, hz, hzw⟩ => ⟨z, hz, ?_⟩, fun ⟨z, hz, hzw⟩ =>
    ⟨z, hz, insc_graph_le ha hv hav hzw⟩⟩
  have hz' : z ∈ (inscJoin H ha hv hav).comp u :=
    insc_comp_subset ha hv hav u (fixSet_subset_comp H ϕ u (treeComp_subset_fixSet H ϕ u hz))
  have hz'' := insc_ne_of_not_mem_join ha hv hav hu hz'
  exact (insc_join_adj_of_ne ha hv hav hz''.1 hz''.2).1 hzw

private theorem insc_fixedData_eq_of_not_mem {u : Fin m} (hu : u ∉ (inscJoin H ha hv hav).comp a)
    (ϕ : Fin m → Pt n) : fixedData (inscJoin H ha hv hav) ϕ u = fixedData H ϕ u := by
  simp only [fixedData, insc_treeComp_eq_of_not_mem ha hv hav hu ϕ,
    insc_fixSet_eq_of_not_mem ha hv hav hu ϕ]

end

section

variable {H : AbsForest n m} {a v : Fin m} {α : Color} (ha : H.nb a α = none)
  (hv : H.nb v α = none) (hav : v ∉ H.comp a)

include ha hv hav

/-- The edges of `H'`: one new edge. -/
private theorem insc_join_edges :
    (inscJoin H ha hv hav).edges =
      insert (if a < v then (a, α, v) else (v, α, a)) H.edges := by
  have hne := insc_ne_of_not_mem_comp hav
  ext ⟨x, β, y⟩
  simp only [AbsForest.edges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    insc_join_nb, insc_nb_eq_some ha hv hne]
  constructor
  · rintro ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h, hlt⟩
    · exact Or.inl (by rw [ite_eq_left hlt])
    · exact Or.inl (by rw [ite_eq_right (lt_asymm hlt)])
    · exact Or.inr ⟨h, hlt⟩
  · rintro (h | h)
    · split_ifs at h with hlt
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, hlt⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩
    · exact ⟨Or.inr (Or.inr h.1), h.2⟩

omit hav in
private theorem insc_new_not_mem_edges :
    (if a < v then (a, α, v) else (v, α, a)) ∉ H.edges := by
  intro h
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at h
  split_ifs at h
  · rw [ha] at h
    cases h.1
  · rw [hv] at h
    cases h.1

/-- `records H' = records H + 1`. -/
private theorem insc_join_records : (inscJoin H ha hv hav).records = H.records + 1 := by
  have h1 : (inscJoin H ha hv hav).numEdges = H.numEdges + 1 := by
    simp only [AbsForest.numEdges, insc_join_edges ha hv hav,
      Finset.card_insert_of_notMem (insc_new_not_mem_edges ha hv)]
  have h2 : (inscJoin H ha hv hav).numLabels = H.numLabels := rfl
  simp only [AbsForest.records, h1, h2]
  omega

/-- `refWeight H' = refWeight H · κ_α(ϕ a, ϕ v)`. -/
private theorem insc_join_refWeight (ϕ : Fin m → Pt n) :
    refWeight ℓ (inscJoin H ha hv hav) ϕ = refWeight ℓ H ϕ * kappa ℓ α (ϕ a) (ϕ v) := by
  unfold refWeight
  rw [insc_join_edges ha hv hav, Finset.prod_insert (insc_new_not_mem_edges ha hv), mul_comm]
  congr 1
  split_ifs
  · rfl
  · exact kappa_symm _ _ _

/-- The edge records of `H'`. -/
private theorem insc_join_mem_edgeRecs (ϕ : Fin m → Pt n) (b : EdgeClass ℓ)
    (x y : Fin (regSize n ℓ (some b))) :
    (x, y) ∈ edgeRecs (inscJoin H ha hv hav) ϕ b ↔ (x, y) ∈ edgeRecs H ϕ b ∨
      (slot (ℓ := ℓ) (ϕ a) α = some ⟨b, false, x⟩ ∧ slot (ℓ := ℓ) (ϕ v) α = some ⟨b, true, y⟩) ∨
      (slot (ℓ := ℓ) (ϕ v) α = some ⟨b, false, x⟩ ∧ slot (ℓ := ℓ) (ϕ a) α = some ⟨b, true, y⟩) := by
  have hne := insc_ne_of_not_mem_comp hav
  rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
  simp only [insc_join_nb, insc_nb_eq_some ha hv hne]
  constructor
  · rintro ⟨u, w, β, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | h, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inl ⟨u, w, β, h, h1, h2⟩
  · rintro (⟨u, w, β, h, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨u, w, β, Or.inr (Or.inr h), h1, h2⟩
    · exact ⟨a, v, α, Or.inl ⟨rfl, rfl, rfl⟩, h1, h2⟩
    · exact ⟨v, a, α, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h1, h2⟩

/-- `I_ϕ(H')` is `I_ϕ(H)` with the new edge recorded. -/
private theorem insc_join_isDbOf_setView {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {b : EdgeClass ℓ} {s : Bool}
    {e f : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) (ϕ a) α = some ⟨b, s, e⟩)
    (hs' : slot (ℓ := ℓ) (ϕ v) α = some ⟨b, !s, f⟩) :
    IsDbOf (inscJoin H ha hv hav) ϕ (setView I b s e f) := by
  have hl := edge_lookup_eq_none_of_isDbOf hϕ hI hs ha
  have hadm : InsAdm H α ϕ (ϕ v) := fun w hw => hϕ.2 hw ▸ hv
  have hf : f ∉ (regView I b s).image :=
    (mem_image_regView_iff_not_insAdm hϕ hI hs').not.2 (not_not.2 hadm)
  have he : e ∉ (regView I b s).domain := (Database.lookup_eq_none _ _).1 hl
  refine ⟨?_, fun b' => ?_⟩
  · rw [setView, Function.update_of_ne (Option.some_ne_none b).symm]
    exact hI.1
  · by_cases hb : b' = b
    · subst hb
      ext ⟨x, y⟩
      rw [insc_join_mem_edgeRecs ha hv hav, ← hI.2 b', setView, Function.update_self, hs, hs']
      cases s
      · simp only [regView, Bool.false_eq_true, ↓reduceIte] at he hf
        simp only [Bool.false_eq_true, ↓reduceIte, Database.set_edges_of_fresh _ _ _ he hf,
          Finset.mem_insert, Prod.mk.injEq, Bool.not_false, Option.some.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and, Bool.true_eq_false, and_false, false_and, or_false]
        tauto
      · simp only [regView, ↓reduceIte] at he hf
        simp only [↓reduceIte, Database.mem_inverse, Database.set_edges_of_fresh _ _ _ he hf,
          Finset.mem_insert, Prod.mk.injEq, Bool.not_true, Option.some.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
          false_or]
        tauto
    · have hb' : (some b' : Reg ℓ) ≠ some b := fun h => hb (Option.some.inj h)
      rw [setView, Function.update_of_ne hb', hI.2 b']
      ext ⟨x, y⟩
      rw [insc_join_mem_edgeRecs ha hv hav, hs, hs']
      simp only [Option.some.injEq, Sigma.mk.inj_iff, Ne.symm hb, false_and, and_false, or_false]

/-- **The databases of `H'`**: for a valid assignment of `H` with `κ_α(ϕ a, ϕ v) ≠ 0`, the
database of `H'` is the database of `H` with the new record. -/
private theorem insc_join_isDbOf_iff {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) (hk : kappa ℓ α (ϕ a) (ϕ v) ≠ 0) (I' : DbReg (regSize n ℓ)) :
    InsRec α (ϕ a) (ϕ v) I I' ↔ IsDbOf (inscJoin H ha hv hav) ϕ I' := by
  obtain ⟨b, s, e, f, hs, hs'⟩ := kappa_ne_zero_iff.1 hk
  have hdb := insc_join_isDbOf_setView ha hv hav hϕ hI hs hs'
  rw [insRec_iff_of_slot hs]
  constructor
  · rintro ⟨f', hf', rfl⟩
    rw [hs'] at hf'
    simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at hf'
    rw [← hf']
    exact hdb
  · intro h
    exact ⟨f, hs', isDbOf_unique h hdb⟩

end

/-- `FixedFun` from a congruence: `f` takes equal values on assignments with equal fixed data
and equal outside. -/
private theorem insc_fixedFun_of_congr {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ ϕ ψ, fixedData H ϕ u = fixedData H ψ u → outside H c ϕ = outside H c ψ → f ϕ = f ψ) :
    FixedFun H c u f := by
  refine ⟨fun w o => if hw : ∃ ϕ, fixedData H ϕ u = w ∧ outside H c ϕ = o then f hw.choose
    else 0, fun ϕ => ?_⟩
  have hex : ∃ ψ, fixedData H ψ u = fixedData H ϕ u ∧ outside H c ψ = outside H c ϕ :=
    ⟨ϕ, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  exact h _ _ hex.choose_spec.1.symm hex.choose_spec.2.symm

private theorem insc_congr_of_fixedFun {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f) {ϕ ψ : Fin m → Pt n}
    (h1 : fixedData H ϕ u = fixedData H ψ u) (h2 : outside H c ϕ = outside H c ψ) :
    f ϕ = f ψ := by
  obtain ⟨g, hg⟩ := hf
  rw [hg ϕ, hg ψ, h1, h2]

/-- Equal fixed data: the assignments agree on the fixed set. -/
private theorem insc_eq_of_fixedData_eq {H : AbsForest n m} {ϕ ψ : Fin m → Pt n} {u : Fin m}
    (h : fixedData H ϕ u = fixedData H ψ u) {w : Fin m} (hw : w ∈ fixSet H ϕ u) :
    ψ w = ϕ w := by
  have := congrFun (congrArg Prod.snd h) w
  simp only [fixedData, hw, ↓reduceIte] at this
  split_ifs at this with hw'
  exact (Option.some.inj this).symm

/-- **Fixed at two roots** in different components: `f` depends on `U_a ∪ U_v` only through
`W^fix_a` and `W^fix_v`. -/
private theorem insc_two_root_congr {H : AbsForest n m} {a v : Fin m} (hav : v ∉ H.comp a)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hfa : FixedFun H a a f) (hfv : FixedFun H v v f)
    {ϕ ψ : Fin m → Pt n} (h1 : fixedData H ϕ a = fixedData H ψ a)
    (h2 : fixedData H ϕ v = fixedData H ψ v)
    (h3 : ∀ w, w ∉ H.comp a → w ∉ H.comp v → ϕ w = ψ w) : f ϕ = f ψ := by
  set χ : Fin m → Pt n := fun w => if w ∈ H.comp a then ϕ w else ψ w with hχ
  have hdisj : ∀ w ∈ H.comp v, w ∉ H.comp a := by
    intro w hwv hwa
    apply hav
    rw [← comp_eq_of_mem hwa, comp_eq_of_mem hwv]
    exact mem_comp_self H v
  have hχψ : f χ = f ψ := by
    refine insc_congr_of_fixedFun hfa ?_ ?_
    · rw [← h1]
      exact fixedData_congr fun w hw => by simp [hχ, hw]
    · funext w
      simp only [outside]
      split_ifs with hw
      · rfl
      · simp [hχ, hw]
  have hχϕ : f χ = f ϕ := by
    refine insc_congr_of_fixedFun hfv ?_ ?_
    · rw [h2]
      exact fixedData_congr fun w hw => by simp [hχ, hdisj w hw]
    · funext w
      simp only [outside]
      split_ifs with hw
      · rfl
      · by_cases hwa : w ∈ H.comp a
        · simp [hχ, hwa]
        · simp [hχ, hwa, h3 w hwa hw]
  rw [← hχϕ, hχψ]

/-- The coefficient on the merged forest: `f`, cut off where the new edge is a weld. -/
private def inscJoinCoef (a v : Fin m) (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    (Fin m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => if ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n then 0 else f ϕ

section

variable {H : AbsForest n m} {a v : Fin m} {α : Color} (ha : H.nb a α = none)
  (hv : H.nb v α = none) (hav : v ∉ H.comp a)

include ha hv hav

/-- Coefficient spaces of components away from the new edge are unchanged. -/
private theorem insc_compCoef_join {F : Finset (Fin m)} {c : Fin m}
    (hc : c ∉ (inscJoin H ha hv hav).comp a) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F c X) : f ∈ compCoef (inscJoin H ha hv hav) F c X := by
  have hcomp := insc_join_comp_eq ha hv hav hc
  have hout : ∀ ϕ, outside (inscJoin H ha hv hav) c ϕ = outside H c ϕ := by
    intro ϕ
    funext w
    simp only [outside, hcomp]
  have hfd : ∀ u ∈ H.comp c, ∀ ϕ, fixedData (inscJoin H ha hv hav) ϕ u = fixedData H ϕ u := by
    intro u hu ϕ
    refine insc_fixedData_eq_of_not_mem ha hv hav (fun h => hc ?_) ϕ
    have hu' : u ∈ (inscJoin H ha hv hav).comp c := insc_comp_subset ha hv hav c hu
    rw [← comp_eq_of_mem h, comp_eq_of_mem hu']
    exact mem_comp_self _ c
  by_cases hne : (F ∩ H.comp c).Nonempty
  · have hs : F ∩ (inscJoin H ha hv hav).comp c = F ∩ H.comp c := by rw [hcomp]
    have hne' : (F ∩ (inscJoin H ha hv hav).comp c).Nonempty := by rw [hs]; exact hne
    have hmin : (F ∩ (inscJoin H ha hv hav).comp c).min' hne' = (F ∩ H.comp c).min' hne := by
      refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
      · rw [hs]
        exact Finset.min'_mem _ hne
      · rw [← hs]
        exact Finset.min'_mem _ hne'
    rw [mem_compCoef_of_nonempty hne] at hf
    obtain ⟨g, ⟨k, hk⟩, hfg⟩ := hf
    have hmem : (F ∩ H.comp c).min' hne ∈ H.comp c :=
      (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
    rw [mem_compCoef_of_nonempty hne', hmin]
    refine ⟨g, ⟨k, fun ϕ => by rw [hk ϕ, hfd _ hmem ϕ, hout]⟩, fun ϕ => ?_⟩
    rw [hfg ϕ, hcomp, show treeComp (inscJoin H ha hv hav) ϕ ((F ∩ H.comp c).min' hne) =
      treeComp H ϕ ((F ∩ H.comp c).min' hne) from congrArg Prod.fst (hfd _ hmem ϕ)]
  · have hne' : ¬ (F ∩ (inscJoin H ha hv hav).comp c).Nonempty := by rw [hcomp]; exact hne
    rw [mem_compCoef_of_not_nonempty hne] at hf
    obtain ⟨g, hg, hfg⟩ := hf
    rw [mem_compCoef_of_not_nonempty hne']
    refine ⟨fun u => if u ∈ H.comp c then g u else fun _ => 0, fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u ∈ H.comp c
      · obtain ⟨k, hk⟩ := hg u
        simp only [hu, ↓reduceIte]
        exact ⟨k, fun ϕ => by rw [hk ϕ, hfd u hu ϕ, hout]⟩
      · simp only [hu, ↓reduceIte]
        exact FixedFun.zero _ c u
    · rw [hfg ϕ, hcomp]
      exact Finset.sum_congr rfl fun u hu => by simp [hu]

/-- **The merged coefficient is fixed at `a` in `H'`**: `W^fix_a(H')` contains `W^fix_a(H)` and
`W^fix_v(H)` when the new edge is not a weld. -/
private theorem insc_rootFixed_join {F : Finset (Fin m)} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hfa : RootFixed H F a f) (hfv : RootFixed H F v f) :
    RootFixed (inscJoin H ha hv hav) F a (inscJoinCoef a v f) := by
  refine ⟨?_, ?_, ?_⟩
  · refine insc_fixedFun_of_congr fun ϕ ψ h1 h2 => ?_
    have hpa : ψ a = ϕ a := insc_eq_of_fixedData_eq h1 (insc_a_mem_fixSet ha hv hav ϕ)
    have hpv : ψ v = ϕ v := insc_eq_of_fixedData_eq h1 (insc_v_mem_fixSet ha hv hav ϕ)
    simp only [inscJoinCoef, hpa, hpv]
    split_ifs with hw
    · rfl
    · refine insc_two_root_congr hav hfa.1 hfv.1 ?_ ?_ ?_
      · exact (fixedData_eq_of_eqOn_fixSet fun w hw' =>
          insc_eq_of_fixedData_eq h1 (insc_fixSet_subset ha hv hav ϕ a hw')).symm
      · refine (fixedData_eq_of_eqOn_fixSet fun w hw' => insc_eq_of_fixedData_eq h1 ?_).symm
        rw [← insc_fixSet_v ha hv hav hw]
        exact insc_fixSet_subset ha hv hav ϕ v hw'
      · intro w hwa hwv
        have hw' : w ∉ (inscJoin H ha hv hav).comp a := fun h =>
          (Finset.mem_union.1 (insc_join_comp_subset ha hv hav h)).elim hwa hwv
        have := congrFun h2 w
        simp only [outside, hw', ↓reduceIte, Option.some.injEq] at this
        exact this
  · intro ϕ hϕ
    simp only [inscJoinCoef] at hϕ
    split_ifs at hϕ with hw
    · exact absurd rfl hϕ
    intro w hw'
    obtain ⟨hwF, hwc⟩ := Finset.mem_inter.1 hw'
    rcases Finset.mem_union.1 (insc_join_comp_subset ha hv hav hwc) with h | h
    · exact insc_treeComp_subset ha hv hav ϕ a (hfa.2.1 ϕ hϕ (Finset.mem_inter.2 ⟨hwF, h⟩))
    · rw [← insc_treeComp_v ha hv hav hw]
      exact insc_treeComp_subset ha hv hav ϕ v (hfv.2.1 ϕ hϕ (Finset.mem_inter.2 ⟨hwF, h⟩))
  · intro c hc
    have hca : c ∉ H.comp a := fun h => hc (insc_comp_subset ha hv hav a h)
    have hac : a ∉ H.comp c := fun h => hca (insc_mem_comp_comm h)
    have hvc : v ∉ H.comp c := fun h => hc (insc_comp_v_subset ha hv hav (insc_mem_comp_comm h))
    set θ : (Fin m → Option (Pt n)) → ℂ := fun o =>
      if (∃ x ∈ weldPts n, o a = some x) ∧ (∃ y ∈ weldPts n, o v = some y) then 0 else 1 with hθ
    have heq : inscJoinCoef a v f = fun ϕ => θ (outside H c ϕ) • f ϕ := by
      funext ϕ
      simp only [inscJoinCoef, hθ, outside, hac, hvc, ↓reduceIte, Option.some.injEq,
        exists_eq_right']
      split_ifs <;> simp
    rw [heq]
    exact insc_compCoef_join ha hv hav hc (compCoef_smul_outside θ (hfa.2.2 c hca))

/-- The merged coefficient lies in the coefficient space of `H'`. -/
private theorem insc_coef_mem_coefS {F : Finset (Fin m)} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hfa : RootFixed H F a f) (hfv : RootFixed H F v f) :
    inscJoinCoef a v f ∈ coefS (inscJoin H ha hv hav) F X :=
  (insc_rootFixed_join ha hv hav hfa hfv).mem_coefS

end

private theorem insc_refWeight_nonneg (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

private theorem insc_real_aux {w κ Z Z' : ℝ} (h : Z' = 0 → w * κ = 0) :
    κ * (w / Z) = Z' / Z * (w * κ / Z') := by
  by_cases hZ' : Z' = 0
  · rw [hZ', zero_div, zero_mul, ← mul_div_assoc, mul_comm, h hZ', zero_div]
  · by_cases hZ : Z = 0
    · simp [hZ]
    · field_simp

private theorem insc_insCoef_weightMap_apply (H : AbsForest n m) (a : Fin m) (α : Color)
    (μ : (Fin m → Pt n) → ℝ) (h : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (q : ((Fin m → Pt n) × Pt n) × X) :
    insCoef ℓ H a α X (weightMap μ X h) q =
      ((if InsAdm H α q.1.1 q.1.2 then ((Real.sqrt (kappa ℓ α (q.1.1 a) q.1.2) : ℝ) : ℂ) else 0) *
        ((Real.sqrt (μ q.1.1) : ℝ) : ℂ)) * h q.1.1 q.2 := by
  simp [insCoef, weightMap, mul_assoc]

private theorem insc_weightMap_apply (μ : (Fin m → Pt n) → ℝ)
    (h : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (p : (Fin m → Pt n) × X) :
    weightMap μ X h p = ((Real.sqrt (μ p.1) : ℝ) : ℂ) * h p.1 p.2 := by
  simp [weightMap]

section

variable {H : AbsForest n m} {a v : Fin m} {α : Color} (ha : H.nb a α = none)
  (hv : H.nb v α = none) (hav : v ∉ H.comp a)

include ha hv hav

/-- **Normalization**: `κ_α(ϕ a, ϕ v) μ_{H,F}(ϕ) = (Z'/Z) μ_{H',F}(ϕ)`. -/
private theorem insc_condDist_join (B : Finset (Pt n)) (F : Finset (Fin m)) (ϕ : Fin m → Pt n) :
    kappa ℓ α (ϕ a) (ϕ v) * condDist ℓ H B F ϕ =
      ((∑ ψ, if bdSet B ψ = F then refWeight ℓ (inscJoin H ha hv hav) ψ else 0) /
        ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0) *
        condDist ℓ (inscJoin H ha hv hav) B F ϕ := by
  have hw : ∀ ψ : Fin m → Pt n, (if bdSet B ψ = F then refWeight ℓ (inscJoin H ha hv hav) ψ else 0)
      = (if bdSet B ψ = F then refWeight ℓ H ψ else 0) * kappa ℓ α (ψ a) (ψ v) := by
    intro ψ
    split_ifs
    · exact insc_join_refWeight ha hv hav ψ
    · rw [zero_mul]
  unfold condDist
  rw [hw ϕ]
  refine insc_real_aux fun hZ' => ?_
  rw [← hw ϕ]
  refine (Finset.sum_eq_zero_iff_of_nonneg (fun ψ _ => ?_)).1 hZ' ϕ (Finset.mem_univ _)
  split_ifs
  · exact insc_refWeight_nonneg _ ψ
  · exact le_refl 0

/-- The square-root form of the normalization. -/
private theorem insc_sqrt_condDist_join (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) :
    Real.sqrt (kappa ℓ α (ϕ a) (ϕ v)) * Real.sqrt (condDist ℓ H B F ϕ) =
      Real.sqrt (condDist ℓ (inscJoin H ha hv hav) B F ϕ) *
        Real.sqrt ((∑ ψ, if bdSet B ψ = F then refWeight ℓ (inscJoin H ha hv hav) ψ else 0) /
          ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0) := by
  have hnn : ∀ (K : AbsForest n m),
      0 ≤ ∑ ψ, if bdSet B ψ = F then refWeight ℓ K ψ else (0 : ℝ) := fun K =>
    Finset.sum_nonneg fun ψ _ => by
      split_ifs
      · exact insc_refWeight_nonneg _ ψ
      · exact le_refl 0
  rw [← Real.sqrt_mul (kappa_nonneg _ _ _), insc_condDist_join ha hv hav B F ϕ,
    Real.sqrt_mul (div_nonneg (hnn _) (hnn _)), mul_comm]

/-- **The merged vector is a `dbMap` of `H'`.** -/
private theorem insc_insMap_eq_dbMap (B : Finset (Pt n)) (F : Finset (Fin m))
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        q.1.1 v = q.1.2 ∧ ¬ (q.1.1 a ∈ weldPts n ∧ q.1.2 ∈ weldPts n))
      (insCoef ℓ H a α X (weightMap (condDist ℓ H B F) X f))) =
    dbMap ℓ (inscJoin H ha hv hav) X (weightMap (condDist ℓ (inscJoin H ha hv hav) B F) X
      ((((Real.sqrt ((∑ ψ, if bdSet B ψ = F then refWeight ℓ (inscJoin H ha hv hav) ψ else 0) /
        ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0) : ℝ) : ℂ) • inscJoinCoef a v f))) := by
  ext ⟨x, I'⟩
  rw [insMap_apply, dbMap_apply_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.sum_eq_single (ϕ v) ?_ (by simp)]
  swap
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [diagProj_apply, Ne.symm hx']
  rw [Finset.sum_eq_single x ?_ (by simp)]
  swap
  · intro y _ hy
    simp [hy]
  have hadm : Valid ℓ H ϕ → InsAdm H α ϕ (ϕ v) := fun hϕ w hw => hϕ.2 hw ▸ hv
  by_cases hk : kappa ℓ α (ϕ a) (ϕ v) = 0
  · have hV' : ¬ Valid ℓ (inscJoin H ha hv hav) ϕ := fun h => by
      have := h.1
      rw [insc_join_refWeight ha hv hav, hk, mul_zero] at this
      exact lt_irrefl _ this
    simp [diagProj_apply, insc_insCoef_weightMap_apply, hk, hV']
  by_cases hϕ : Valid ℓ H ϕ
  · have hV' : Valid ℓ (inscJoin H ha hv hav) ϕ :=
      ⟨by
        rw [insc_join_refWeight ha hv hav]
        exact mul_pos hϕ.1 (lt_of_le_of_ne (kappa_nonneg _ _ _) (Ne.symm hk)), hϕ.2⟩
    obtain ⟨I₀, hI₀⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := H) hϕ.2
    have hiff : (∃ I, IsDbOf H ϕ I ∧ InsRec α (ϕ a) (ϕ v) I I') ↔
        IsDbOf (inscJoin H ha hv hav) ϕ I' :=
      ⟨fun ⟨I, hI, hR⟩ => (insc_join_isDbOf_iff ha hv hav hϕ hI hk I').1 hR,
        fun h => ⟨I₀, hI₀, (insc_join_isDbOf_iff ha hv hav hϕ hI₀ hk I').2 h⟩⟩
    by_cases hdb : IsDbOf (inscJoin H ha hv hav) ϕ I'
    · rw [ite_eq_left ⟨hϕ, rfl, hadm hϕ, hiff.2 hdb⟩, ite_eq_left ⟨hV', hdb⟩, one_mul,
        diagProj_apply, insc_insCoef_weightMap_apply, insc_weightMap_apply]
      rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [hadm hϕ, ↓reduceIte, true_and, inscJoinCoef]
      by_cases hw : ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n
      · simp [hw]
      · simp only [hw, not_false_eq_true, ↓reduceIte]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          insc_sqrt_condDist_join ha hv hav B F ϕ]
    · rw [ite_eq_right fun h => hdb (hiff.1 h.2.2.2), ite_eq_right fun h => hdb h.2, zero_mul]
  · have hV' : ¬ Valid ℓ (inscJoin H ha hv hav) ϕ := by
      intro h
      refine hϕ ⟨?_, h.2⟩
      have h1 := h.1
      rw [insc_join_refWeight ha hv hav] at h1
      by_contra h2
      rw [le_antisymm (not_lt.1 h2) (insc_refWeight_nonneg H ϕ), zero_mul] at h1
      exact lt_irrefl _ h1
    rw [ite_eq_right fun h => hϕ h.1, zero_mul, ite_eq_right fun h => hV' h.1]

end

end

/-- **Good part, merging two components** [WT26, proof of Lemma 4.6]: a coefficient fixed at `a`
and at `v` (another component, `v` without `α`-edge) stays good when the new tree edge `a —α— v`
joins the two components: the vector is `dbMap H' (√μ_{H',F} · √(Z'/Z) h')` for the forest
`H' = H + (a —α— v)` and the coefficient `h' = 1[¬ weld] f ∈ coefS H' F`
(`insc_insMap_eq_dbMap`, `insc_coef_mem_coefS`). -/
theorem insMap_join_mem_goodSpaceW (_hn : 16 ≤ n) (_hℓ2 : 2 ≤ ℓ) (_hℓn : ℓ ≤ n - 4) {t : ℕ}
    (H : AbsForest n m) (hH : H.records ≤ t) {a v : Fin m} {α : Color} (ha : H.nb a α = none)
    (hv : H.nb v α = none) (hav : v ∉ H.comp a) (F : Finset (Fin m))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hfa : RootFixed H F a f) (hfv : RootFixed H F v f) :
    insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        q.1.1 v = q.1.2 ∧ ¬ (q.1.1 a ∈ weldPts n ∧ q.1.2 ∈ weldPts n))
      (insCoef ℓ H a α X (weightMap (condDist ℓ H (bdPts n ℓ) F) X f))) ∈
      goodSpaceW X ℓ (bdPts n ℓ) (t + 1) := by
  rw [insc_insMap_eq_dbMap ha hv hav (bdPts n ℓ) F f]
  refine dbMap_mem_goodSpaceW (bdPts n ℓ) (inscJoin H ha hv hav)
    (by rw [insc_join_records ha hv hav]; omega) F ?_
  exact Submodule.mem_map_of_mem
    (Submodule.smul_mem _ _ (insc_coef_mem_coefS ha hv hav hfa hfv))

/-! From worker INSD. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- A slot of a tree class `(k, α')`: the tail `t` (not a root, column `n − ℓ + k`, parent colour
the slot colour) or its parent. -/
private theorem insd_slot_tree {x : Pt n} {β : Color} {k : Fin (2 * ℓ + 1)} {α' : Color}
    {h : Bool} {e : Fin (regSize n ℓ (some (.inl (k, α'))))}
    (hx : slot (ℓ := ℓ) x β = some ⟨.inl (k, α'), h, e⟩) :
    ∃ v t : SVert n, ptVert x = some v ∧ ¬ t.IsRoot ∧ t.col = n - ℓ + k ∧ β = t.parentColor ∧
      (h = false → v = t) ∧ (h = true → t.parent? = some v) := by
  obtain ⟨v, t, hv, he, hb, ht, -⟩ := slot_eq_some_iff_edgeAt.1 hx
  have hmem : ¬ t.IsRoot ∧ t.col = n - ℓ + k ∧ t.parentColor = α' := by
    simpa [edgeSet] using ht
  have hβ : β = t.parentColor := by
    unfold edgeClassAt at hb
    split_ifs at hb with hβ
    · exact hβ
    · simp at hb
  refine ⟨v, t, hv, hmem.1, hmem.2.1, hβ, fun hh => ?_, fun hh => ?_⟩
  · rcases edgeAt_spec he with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2.symm
    · rw [hh] at h1
      exact absurd h1 (by decide)
  · rcases edgeAt_spec he with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [hh] at h1
      exact absurd h1 (by decide)
    · obtain ⟨p, hp⟩ := SVert.exists_parent hmem.1
      unfold edgeHead at h2
      rw [ite_eq_left hβ, hp, Option.getD_some] at h2
      rw [hp, h2]

/-- A slot of a weld class is at a leaf, in `T₁` exactly on the tail side. -/
private theorem insd_slot_weld {x : Pt n} {β α' : Color} {h : Bool}
    {e : Fin (regSize n ℓ (some (.inr α')))}
    (hx : slot (ℓ := ℓ) x β = some ⟨.inr α', h, e⟩) :
    ∃ v : SVert n, ptVert x = some v ∧ v.IsLeaf ∧ (v.InT1 ↔ h = false) := by
  obtain ⟨v, t, hv, he, hb, ht, -⟩ := slot_eq_some_iff_edgeAt.1 hx
  have hmem : t.InT1 ∧ t.IsLeaf ∧ t.parentColor ≠ α' := by
    simpa [edgeSet] using ht
  have hβ : β ≠ t.parentColor := by
    unfold edgeClassAt at hb
    split_ifs at hb with hβ
    · unfold tailClass at hb
      split_ifs at hb
      simp at hb
    · exact hβ
  refine ⟨v, hv, ?_⟩
  rcases edgeAt_spec he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2
    exact ⟨hmem.2.1, by simp [hmem.1, h1]⟩
  · unfold edgeHead at h2
    rw [ite_eq_right hβ] at h2
    subst h2
    refine ⟨(SVert.swapSide_IsLeaf t).2 hmem.2.1, ?_⟩
    rw [SVert.swapSide_InT1, h1]
    simp [hmem.1]

/-- Two vertices in the same column are in the same tree, at the same depth. -/
private theorem insd_depth_eq_of_col_eq {s t : SVert n} (h : s.col = t.col) :
    (s.InT1 ↔ t.InT1) ∧ s.depth = t.depth := by
  have hs := SVert.depth_le s
  have ht := SVert.depth_le t
  have h1 : s.InT1 ↔ t.InT1 := by rw [SVert.InT1_iff_col, SVert.InT1_iff_col, h]
  refine ⟨h1, ?_⟩
  by_cases hT : s.InT1
  · have hT' := h1.1 hT
    simp only [SVert.col, hT, hT', ↓reduceIte] at h
    exact h
  · have hT' : ¬ t.InT1 := fun h' => hT (h1.2 h')
    simp only [SVert.col, hT, hT', ↓reduceIte] at h
    omega

/-- **A kernel step** `κ_β(x, y) ≠ 0`: either a tree-class step (same tree, the depth changes by
one, and `β` is the parent colour of the deeper end) or a weld-class step (two leaves in different
trees). -/
private theorem insd_kappa_step {β : Color} {x y : Pt n} (hk : kappa ℓ β x y ≠ 0) :
    ∃ s t : SVert n, ptVert x = some s ∧ ptVert y = some t ∧
      (((s.InT1 ↔ t.InT1) ∧ ((s.depth = t.depth + 1 ∧ β = s.parentColor) ∨
        (t.depth = s.depth + 1 ∧ β = t.parentColor))) ∨
      (s.IsLeaf ∧ t.IsLeaf ∧ (s.InT1 ↔ ¬ t.InT1))) := by
  obtain ⟨b, h, e, e', hx, hy⟩ := kappa_ne_zero_iff.1 hk
  rcases b with ⟨k, α'⟩ | α'
  · obtain ⟨v, t₀, hv, -, hc₀, hβ₀, hf₀, ht₀⟩ := insd_slot_tree hx
    obtain ⟨w, t₁, hw, -, hc₁, hβ₁, hf₁, ht₁⟩ := insd_slot_tree hy
    obtain ⟨hT, hd⟩ := insd_depth_eq_of_col_eq (hc₀.trans hc₁.symm)
    refine ⟨v, w, hv, hw, Or.inl ?_⟩
    cases h
    · obtain rfl := hf₀ rfl
      have hp := ht₁ rfl
      have hdp := SVert.depth_parent hp
      have hcp := (SVert.col_parent hp).1
      exact ⟨hT.trans hcp.symm, Or.inl ⟨by omega, hβ₀⟩⟩
    · have hp := ht₀ rfl
      obtain rfl := hf₁ rfl
      have hdp := SVert.depth_parent hp
      have hcp := (SVert.col_parent hp).1
      exact ⟨hcp.trans hT, Or.inr ⟨by omega, hβ₁⟩⟩
  · obtain ⟨v, hv, hl, hTv⟩ := insd_slot_weld hx
    obtain ⟨w, hw, hl', hTw⟩ := insd_slot_weld hy
    refine ⟨v, w, hv, hw, Or.inr ⟨hl, hl', ?_⟩⟩
    rw [hTv, hTw]
    cases h <;> simp

/-- A leaf is at the weld. -/
private theorem insd_mem_weldPts {x : Pt n} {s : SVert n} (hx : ptVert x = some s)
    (hl : s.IsLeaf) : x ∈ weldPts n := by
  simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨s, hx, ?_⟩
  by_cases hT : s.InT1
  · exact Or.inl ((SVert.col_leaf hl).1 hT)
  · exact Or.inr ((SVert.col_leaf hl).2 hT)

/-- The columns of the weld. -/
private theorem insd_col_of_mem_weldPts {x : Pt n} {s : SVert n} (hx : ptVert x = some s)
    (hw : x ∈ weldPts n) : s.col = n ∨ s.col = n + 1 := by
  simp only [weldPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hw
  obtain ⟨v, hv, hc⟩ := hw
  rw [hx] at hv
  obtain rfl := Option.some.inj hv
  exact hc

variable {m : ℕ} {X : Type} [Fintype X]

/-- The edges of the forest carry nonzero kernel factors when `refWeight ≠ 0`. -/
private theorem insd_kappa_ne_zero_of_nb {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hw : refWeight ℓ H ϕ ≠ 0) {u w : Fin m} {β : Color} (h : H.nb u β = some w) :
    kappa ℓ β (ϕ u) (ϕ w) ≠ 0 := by
  unfold refWeight at hw
  have hall := Finset.prod_ne_zero_iff.1 hw
  have huw : u ≠ w := fun huw => by
    subst huw
    exact H.nb_irrefl _ β h
  rcases lt_or_gt_of_ne huw with hlt | hlt
  · exact hall (u, β, w) (by simp [AbsForest.edges, h, hlt])
  · rw [kappa_symm]
    exact hall (w, β, u) (by simp [AbsForest.edges, H.nb_symm _ _ _ h, hlt])

/-- An edge of the forest graph is an edge of some colour. -/
private theorem insd_nb_of_graph_adj {H : AbsForest n m} {u w : Fin m} (h : H.graph.Adj u w) :
    ∃ β, H.nb u β = some w := by
  rw [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
  · exact ⟨β, hβ⟩
  · exact ⟨β, H.nb_symm _ _ _ hβ⟩

/-- An edge of the tree graph is an edge of the forest that is not a weld. -/
private theorem insd_nb_of_treeGraph_adj {H : AbsForest n m} {ϕ : Fin m → Pt n} {u w : Fin m}
    (h : (treeGraph H ϕ).Adj u w) :
    ∃ β, H.nb u β = some w ∧ ¬ (ϕ u ∈ weldPts n ∧ ϕ w ∈ weldPts n) := by
  rw [treeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨β, hβ, hw⟩ | ⟨β, hβ, hw⟩
  · exact ⟨β, hβ, hw⟩
  · exact ⟨β, H.nb_symm _ _ _ hβ, fun h' => hw ⟨h'.2, h'.1⟩⟩

/-- **A tree edge is a depth step inside one tree** (when `refWeight ≠ 0`): the depth changes by
one, and the colour is the parent colour of the deeper end. -/
private theorem insd_tree_step {H : AbsForest n m} {ϕ : Fin m → Pt n} (hw : refWeight ℓ H ϕ ≠ 0)
    {u w : Fin m} {β : Color} (h : H.nb u β = some w)
    (hnw : ¬ (ϕ u ∈ weldPts n ∧ ϕ w ∈ weldPts n)) :
    ∃ s t : SVert n, ptVert (ϕ u) = some s ∧ ptVert (ϕ w) = some t ∧ (s.InT1 ↔ t.InT1) ∧
      ((s.depth = t.depth + 1 ∧ β = s.parentColor) ∨
        (t.depth = s.depth + 1 ∧ β = t.parentColor)) := by
  obtain ⟨s, t, hs, ht, hst | ⟨hl, hl', -⟩⟩ := insd_kappa_step (insd_kappa_ne_zero_of_nb hw h)
  · exact ⟨s, t, hs, ht, hst⟩
  · exact absurd ⟨insd_mem_weldPts hs hl, insd_mem_weldPts ht hl'⟩ hnw

/-- **Depth along a path of the tree graph** (when `refWeight ≠ 0`): if the path leaves its start
`u` by an edge whose colour is not the parent colour of `ϕ u`, every step goes one level deeper
(at each vertex the next edge has a colour other than the one it arrived by, which is the parent
colour of the vertex), so the depth at the end is the start depth plus the length. -/
private theorem insd_walk_depth {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hw : refWeight ℓ H ϕ ≠ 0) {u w : Fin m} (p : (treeGraph H ϕ).Walk u w) (hp : p.IsPath)
    (s : SVert n) (hs : ptVert (ϕ u) = some s)
    (hz : ∀ z ∈ p.support, H.nb u s.parentColor ≠ some z) :
    ∃ t : SVert n, ptVert (ϕ w) = some t ∧ s.depth + p.length = t.depth := by
  induction p generalizing s with
  | nil => exact ⟨s, hs, rfl⟩
  | @cons u u' w hadj p' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨β, hβ, hnw⟩ := insd_nb_of_treeGraph_adj hadj
    obtain ⟨s', t', hs', ht', -, hcase⟩ := insd_tree_step hw hβ hnw
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
    rcases hcase with ⟨-, hβs⟩ | ⟨hd, hβt⟩
    · rw [hβs] at hβ
      exact absurd hβ (hz u' (List.mem_cons_of_mem _ p'.start_mem_support))
    · have hz' : ∀ z ∈ p'.support, H.nb u' t'.parentColor ≠ some z := by
        intro z hzm hnz
        rw [← hβt, H.nb_symm _ _ _ hβ] at hnz
        obtain rfl := Option.some.inj hnz
        exact hp.2 hzm
      obtain ⟨t, ht, hlen⟩ := ih hp.1 t' ht' hz'
      refine ⟨t, ht, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- Along a walk of the tree graph (when `refWeight ≠ 0`) the points stay in one tree. -/
private theorem insd_walk_inT1 {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hw : refWeight ℓ H ϕ ≠ 0) {u w : Fin m} (p : (treeGraph H ϕ).Walk u w) (s : SVert n)
    (hs : ptVert (ϕ u) = some s) : ∃ t : SVert n, ptVert (ϕ w) = some t ∧ (s.InT1 ↔ t.InT1) := by
  induction p generalizing s with
  | nil => exact ⟨s, hs, Iff.rfl⟩
  | cons hadj p' ih =>
    obtain ⟨β, hβ, hnw⟩ := insd_nb_of_treeGraph_adj hadj
    obtain ⟨s', t', hs', ht', hT, -⟩ := insd_tree_step hw hβ hnw
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
    obtain ⟨t, ht, hT'⟩ := ih t' ht'
    exact ⟨t, ht, hT.trans hT'⟩

/-- **The new edge to a fixed vertex** [WT26, proof of Lemma 4.6]: when `refWeight ≠ 0`, for `v`
in the fixed set of `a` (both without `α`-edge), `κ_α(ϕ a, ϕ v) ≤ 4/N`. If `ϕ a` is at the weld,
every class there is large (`card_edgeSet_of_weldPts`). Otherwise a nonzero `κ` is a tree-class
step: for `v ∈ C^tree_a` the tree path `a ⇝ v` closes a cycle whose deepest vertex would carry
two edges of its parent colour (`insd_walk_depth`, from the end of the new edge that is deeper);
for `v` across a weld of `C^tree_a` the weld changes the tree while the tree path and the new
edge do not. -/
private theorem insd_kappa_le_of_mem_fixSet (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {H : AbsForest n m} {ϕ : Fin m → Pt n} (hw : refWeight ℓ H ϕ ≠ 0) {a v : Fin m} {α : Color}
    (ha : H.nb a α = none) (hv : H.nb v α = none) (hvf : v ∈ fixSet H ϕ a) :
    kappa ℓ α (ϕ a) (ϕ v) ≤ 4 / 2 ^ n := by
  by_cases hk : kappa ℓ α (ϕ a) (ϕ v) = 0
  · rw [hk]
    positivity
  by_cases haw : ϕ a ∈ weldPts n
  · obtain ⟨b, h, e, -, hs, -⟩ := kappa_ne_zero_iff.1 hk
    have hcard : (2 : ℝ) ^ n ≤ 4 * (edgeSet n ℓ b).card := by
      exact_mod_cast card_edgeSet_of_weldPts hn hℓ2 hℓn haw hs
    have hpos : (0 : ℝ) < (edgeSet n ℓ b).card := by
      have : (0 : ℝ) < 2 ^ n := by positivity
      linarith
    calc kappa ℓ α (ϕ a) (ϕ v) ≤ ((edgeSet n ℓ b).card : ℝ)⁻¹ := kappa_le_inv hs _
      _ ≤ 4 / 2 ^ n := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
        linarith
  exfalso
  obtain ⟨s, t, hs, ht, ⟨hT, hcase⟩ | ⟨hl, -, -⟩⟩ := insd_kappa_step hk
  swap
  · exact haw (insd_mem_weldPts hs hl)
  by_cases hvt : v ∈ treeComp H ϕ a
  · -- `v ∈ C^tree_a`: a path `a ⇝ v` of the tree graph
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hvt
    obtain ⟨p, hp⟩ := hvt.exists_isPath
    rcases hcase with ⟨hd, hα⟩ | ⟨hd, hα⟩
    · obtain ⟨t', ht', hlen⟩ := insd_walk_depth hw p hp s hs (fun z _ => by
        rw [← hα, ha]
        exact (Option.some_ne_none z).symm)
      obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
      omega
    · obtain ⟨s', hs', hlen⟩ := insd_walk_depth hw p.reverse hp.reverse t ht (fun z _ => by
        rw [← hα, hv]
        exact (Option.some_ne_none z).symm)
      obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
      omega
  · -- `v` across a weld of `C^tree_a`
    have hvf' : ∃ w ∈ treeComp H ϕ a, H.graph.Adj w v := by
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvf
      exact hvf.resolve_left hvt
    obtain ⟨w, hwt, hwv⟩ := hvf'
    obtain ⟨β, hβ⟩ := insd_nb_of_graph_adj hwv
    have hweld : ϕ w ∈ weldPts n ∧ ϕ v ∈ weldPts n := by
      by_contra hnw
      apply hvt
      have hadj : (treeGraph H ϕ).Adj w v := by
        rw [treeGraph, SimpleGraph.fromRel_adj]
        exact ⟨hwv.ne, Or.inl ⟨β, hβ, hnw⟩⟩
      simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hwt ⊢
      exact hwt.trans hadj.reachable
    obtain ⟨sw, tv, hsw, htv, hcase'⟩ := insd_kappa_step (insd_kappa_ne_zero_of_nb hw hβ)
    obtain rfl : t = tv := Option.some.inj (ht.symm.trans htv)
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hwt
    obtain ⟨p⟩ := hwt
    obtain ⟨sw', hsw', hTw⟩ := insd_walk_inT1 hw p s hs
    obtain rfl : sw = sw' := Option.some.inj (hsw.symm.trans hsw')
    rcases hcase' with ⟨hT', hd'⟩ | ⟨-, -, hT'⟩
    · -- a tree-class step between two weld points of one tree: same column, same depth
      have hc1 := insd_col_of_mem_weldPts hsw hweld.1
      have hc2 := insd_col_of_mem_weldPts htv hweld.2
      have hcol : sw.col = t.col := by
        rw [SVert.InT1_iff_col, SVert.InT1_iff_col] at hT'
        rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
        · omega
        · have := hT'.1 (by omega)
          omega
        · have := hT'.2 (by omega)
          omega
        · omega
      have hdd := (insd_depth_eq_of_col_eq hcol).2
      rcases hd' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    · -- the weld changes the tree; the tree path and the new edge do not
      exact iff_not_self (hT.symm.trans (hTw.trans hT'))

/-- `V_bd` is an admissible boundary set. -/
private theorem insd_isBdSet_bdPts (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) :
    IsBdSet n ℓ (bdPts n ℓ) := by
  refine ⟨subset_rfl, fun x hx => ?_⟩
  simp only [bdPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx
  obtain ⟨v, hv, hc⟩ := hx
  refine Finset.mem_sdiff.2 ⟨?_, fun hw => ?_⟩
  · simp only [regionPts, colPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨v, hv, by omega⟩
  · rcases insd_col_of_mem_weldPts hv hw with h | h <;> omega

private theorem insd_condDist_nonneg (H : AbsForest n m) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H (bdPts n ℓ) F ϕ := by
  have hw : ∀ ψ : Fin m → Pt n, 0 ≤ refWeight ℓ H ψ := fun ψ =>
    Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
  unfold condDist
  refine div_nonneg ?_ (Finset.sum_nonneg fun ψ _ => ?_)
  · split_ifs
    · exact hw ϕ
    · exact le_rfl
  · split_ifs
    · exact hw ψ
    · exact le_rfl

private theorem insd_refWeight_ne_zero {H : AbsForest n m} {F : Finset (Fin m)}
    {ϕ : Fin m → Pt n} (h : condDist ℓ H (bdPts n ℓ) F ϕ ≠ 0) : refWeight ℓ H ϕ ≠ 0 := by
  intro h0
  apply h
  unfold condDist
  rw [h0, ite_self, zero_div]

/-- **The collision bound on one class of `FixedEv H ϕ₀ a`** (with the boundary vertices of the
component in `C^tree_a`): `E[κ_α(X_a, X_v) | class] ≤ 8/N`. For `v ∈ S^fix_a` termwise by
`insd_kappa_le_of_mem_fixSet`; for `v` free by Lemma 4.3 (`X_a = ϕ₀ a` is fixed on the class) and
`∑_y κ ≤ 1`. -/
private theorem insd_class_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m))
    {a v : Fin m} {α : Color} (ha : H.nb a α = none) (hv : H.nb v α = none) (hav : v ∈ H.comp a)
    (ϕ₀ : Fin m → Pt n) (hF : F ∩ H.comp a ⊆ treeComp H ϕ₀ a) :
    ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then
        condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) else 0) ≤
      8 / 2 ^ n * ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hvf : v ∈ fixSet H ϕ₀ a
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ϕ _ => ?_
    split_ifs with hE
    · have hμ0 := insd_condDist_nonneg (ℓ := ℓ) H F ϕ
      by_cases hμ : condDist ℓ H (bdPts n ℓ) F ϕ = 0
      · rw [hμ]
        simp
      · have hfix : fixSet H ϕ a = fixSet H ϕ₀ a :=
          fixSet_eq_of_eqOn_fixSet (fixedEv_iff.1 hE).1
        have hk := insd_kappa_le_of_mem_fixSet hn hℓ2 hℓn (insd_refWeight_ne_zero hμ) ha hv
          (hfix ▸ hvf)
        have h48 : (4 : ℝ) / 2 ^ n ≤ 8 / 2 ^ n := div_le_div_of_nonneg_right (by norm_num) hN.le
        calc condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v)
            ≤ condDist ℓ H (bdPts n ℓ) F ϕ * (8 / 2 ^ n) :=
              mul_le_mul_of_nonneg_left (hk.trans h48) hμ0
          _ = 8 / 2 ^ n * condDist ℓ H (bdPts n ℓ) F ϕ := mul_comm _ _
    · simp
  · have ha0 : ∀ ϕ, FixedEv H ϕ₀ a ϕ → ϕ a = ϕ₀ a := fun ϕ hE =>
      (fixedEv_iff.1 hE).1 a (treeComp_subset_fixSet H ϕ₀ a (mem_treeComp_self H ϕ₀ a))
    have key : ∀ ϕ, (if FixedEv H ϕ₀ a ϕ then
        condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) else 0) =
        ∑ y, kappa ℓ α (ϕ₀ a) y *
          (if FixedEv H ϕ₀ a ϕ ∧ ϕ v = y then condDist ℓ H (bdPts n ℓ) F ϕ else 0) := by
      intro ϕ
      by_cases hE : FixedEv H ϕ₀ a ϕ
      · simp only [hE, true_and, ↓reduceIte, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ha0 ϕ hE, mul_comm]
      · simp [hE]
    set S₀ := ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0) with hS₀
    have hS₀0 : 0 ≤ S₀ := Finset.sum_nonneg fun ϕ _ => by
      split_ifs
      · exact insd_condDist_nonneg H F ϕ
      · exact le_rfl
    calc ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then
            condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) else 0)
        = ∑ y, kappa ℓ α (ϕ₀ a) y * ∑ ϕ,
            (if FixedEv H ϕ₀ a ϕ ∧ ϕ v = y then condDist ℓ H (bdPts n ℓ) F ϕ else 0) := by
          simp_rw [key, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ y, kappa ℓ α (ϕ₀ a) y * (8 / 2 ^ n * S₀) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (lemma_4_3_point hn hℓ2 hℓn (insd_isBdSet_bdPts hℓ2 hℓn) H hm F ϕ₀ a hF hav hvf y)
            (kappa_nonneg _ _ _)
      _ = (∑ y, kappa ℓ α (ϕ₀ a) y) * (8 / 2 ^ n * S₀) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (8 / 2 ^ n * S₀) :=
          mul_le_mul_of_nonneg_right (sum_kappa_le_one _ _) (by positivity)
      _ = 8 / 2 ^ n * S₀ := one_mul _

/-- Summing class-wise inequalities: if the sums over every class `{i | K i = K i₀}` compare,
so do the full sums. -/
private theorem insd_sum_le_of_classes {ι κ : Type*} [Fintype ι] (K : ι → κ) (R : ι → ι → Prop)
    (hR : ∀ i₀ i, R i₀ i ↔ K i = K i₀) (A B : ι → ℝ)
    (h : ∀ i₀, ∑ i, (if R i₀ i then A i else 0) ≤ ∑ i, (if R i₀ i then B i else 0)) :
    ∑ i, A i ≤ ∑ i, B i := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset ι), K i ∈ Finset.univ.image K :=
    fun i _ => Finset.mem_image_of_mem K (Finset.mem_univ i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps A, ← Finset.sum_fiberwise_of_maps_to hmaps B]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hk
  rw [Finset.sum_filter, Finset.sum_filter]
  have h' := h i₀
  simp only [hR] at h'
  exact h'

end

/-- **Collision of the new edge inside the component of `a`** [WT26, proof of Lemma 4.6] (remaining
gap): for `f` fixed at `a` and `v` in the component of `a` without `α`-edge,
`E_μ[κ_α(X_a, X_v) ‖f‖²] ≤ (8/N) ‖f‖²_μ`.

Proof route. Sum over the classes of `FixedEv H ϕ₀ a` (`f` is constant on each; on classes with
`f ≠ 0`, `F ∩ U_a ⊆ C^tree_a`). `v = a`: `κ(x, x) = 0`. If the `α`-slot of `ϕ a` is a weld class,
then `κ ≤ 1/|E_b| ≤ 4/N` (`card_edgeSet_of_weldPts`). Tree class: if `v ∈ C^tree_a`, then
`κ_α(ϕ a, ϕ v) = 0` on `refWeight > 0`: the path from `a` to `v` in `C^tree_a` and the new edge
form a cycle of tree-class edges; along such an edge the depth changes by one and the deeper end
has parent colour equal to the edge colour, so the deepest vertex of the cycle has two distinct
incident edges of the same colour (two `H`-edges, or an `H`-edge and the new `α`-edge at `a` or
`v`, contradicting `nb a α = none`, `nb v α = none`). If `v ∈ S^fix_a ∖ C^tree_a`, `ϕ v` is in the
other tree (weld), while a tree-class step stays in one tree (`inT1_iff_of_kappa_ne_zero`), so
`κ = 0`. If `v ∉ S^fix_a`, `lemma_4_3_point` gives `∑_y κ(ϕ a, y) Pr[X_v = y] ≤ 8/N`. -/
theorem ins_collision_same_comp (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m))
    {a v : Fin m} {α : Color} (ha : H.nb a α = none) (hv : H.nb v α = none) (hav : v ∈ H.comp a)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : RootFixed H F a f) :
    ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖f ϕ‖ ^ 2 ≤
      8 / 2 ^ n * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 := by
  obtain ⟨⟨g, hg⟩, hbd, -⟩ := hf
  have hout : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ a ϕ → outside H a ϕ = outside H a ϕ₀ := by
    intro ϕ₀ ϕ hE
    funext w
    simp only [outside]
    split_ifs with hw
    · rfl
    · rw [hE.2 w hw]
  have hR : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ a ϕ ↔
      (fixedData H ϕ a, outside H a ϕ) = (fixedData H ϕ₀ a, outside H a ϕ₀) := by
    intro ϕ₀ ϕ
    refine ⟨fun hE => Prod.ext hE.1 (hout ϕ₀ ϕ hE), fun h => ⟨congrArg Prod.fst h, fun w hw => ?_⟩⟩
    have := congrFun (congrArg Prod.snd h) w
    simpa [outside, hw] using this
  rw [Finset.mul_sum]
  refine insd_sum_le_of_classes (fun ϕ => (fixedData H ϕ a, outside H a ϕ)) (FixedEv H · a ·)
    hR _ _ fun ϕ₀ => ?_
  have hfc : ∀ ϕ, FixedEv H ϕ₀ a ϕ → f ϕ = f ϕ₀ := by
    intro ϕ hE
    rw [hg ϕ, hg ϕ₀, hE.1, hout ϕ₀ ϕ hE]
  have hlhs : ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then
      condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖f ϕ‖ ^ 2 else 0) =
      (∑ ϕ, if FixedEv H ϕ₀ a ϕ then
        condDist ℓ H (bdPts n ℓ) F ϕ * kappa ℓ α (ϕ a) (ϕ v) else 0) * ‖f ϕ₀‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with hE
    · rw [hfc ϕ hE]
    · rw [zero_mul]
  have hrhs : ∑ ϕ, (if FixedEv H ϕ₀ a ϕ then
      8 / 2 ^ n * (condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2) else 0) =
      8 / 2 ^ n * (∑ ϕ, if FixedEv H ϕ₀ a ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0) *
        ‖f ϕ₀‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with hE
    · rw [hfc ϕ hE]
      ring
    · simp
  rw [hlhs, hrhs]
  by_cases hf0 : f ϕ₀ = 0
  · simp [hf0]
  · exact mul_le_mul_of_nonneg_right
      (insd_class_bound hn hℓ2 hℓn H hm F ha hv hav ϕ₀ (hbd ϕ₀ hf0)) (sq_nonneg _)

/-- `κ_α(x, y) ≤ max_y κ_α(x, ·)`. -/
theorem kappa_le_insKappaMax (α : Color) (x y : Pt n) : kappa ℓ α x y ≤ insKappaMax ℓ α x := by
  rcases hs : slot (ℓ := ℓ) x α with _ | ⟨b, h, e⟩
  · rw [kappa_eq_zero_of_slot_eq_none hs]
    simp [insKappaMax, hs]
  · simpa [insKappaMax, hs] using kappa_le_inv hs y

/-- `insKappaMax` is nonnegative. -/
theorem insKappaMax_nonneg (α : Color) (x : Pt n) : 0 ≤ insKappaMax ℓ α x := by
  rcases hs : slot (ℓ := ℓ) x α with _ | ⟨b, h, e⟩ <;> simp [insKappaMax, hs]

private theorem ins_insKappaMax_eq_sum (α : Color) (x : Pt n) :
    insKappaMax ℓ α x = ∑ b : EdgeClass ℓ,
      if ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))), slot (ℓ := ℓ) x α = some ⟨b, h, e⟩
      then ((edgeSet n ℓ b).card : ℝ)⁻¹ else 0 := by
  rcases hs : slot (ℓ := ℓ) x α with _ | ⟨b₀, h₀, e₀⟩
  · simp [insKappaMax, hs]
  · rw [Finset.sum_eq_single b₀]
    · simp [insKappaMax, hs]
    · intro b _ hb
      refine ite_eq_right fun ⟨h, e, he⟩ => hb ?_
      cases he
      rfl
    · simp

/-- `∑_x max_y κ_α(x, y) ≤ 2 · #classes of colour α = 4ℓ + 4`. -/
theorem sum_insKappaMax_le (α : Color) : ∑ x : Pt n, insKappaMax ℓ α x ≤ 4 * ℓ + 4 := by
  simp only [ins_insKappaMax_eq_sum]
  rw [Finset.sum_comm]
  have hb : ∀ b : EdgeClass ℓ, (∑ x : Pt n, if ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩ then ((edgeSet n ℓ b).card : ℝ)⁻¹ else 0) ≤
      if classColor b = α then 2 else 0 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hcol
    · have h1 := card_slot_le (n := n) α b
      rcases Nat.eq_zero_or_pos (edgeSet n ℓ b).card with h0 | hpos
      · simp [h0]
      · have hpos' : (0 : ℝ) < (edgeSet n ℓ b).card := by exact_mod_cast hpos
        rw [← div_eq_mul_inv, div_le_iff₀ hpos']
        exact_mod_cast h1
    · have h0 : (Finset.univ.filter fun x : Pt n => ∃ (h : Bool)
          (e : Fin (regSize n ℓ (some b))), slot (ℓ := ℓ) x α = some ⟨b, h, e⟩) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun x _ ⟨h, e, he⟩ => hcol ?_
        exact classColor_of_slot he
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (2 * ℓ + 1), (∑ c : Color,
      if classColor (Sum.inl (k, c) : EdgeClass ℓ) = α then (2 : ℝ) else 0) = 2 := by
    intro k
    rw [Finset.sum_eq_single α]
    · exact ite_eq_left rfl
    · exact fun c _ hc => ite_eq_right fun h => hc h
    · simp
  have h2 : (∑ c : Color, if classColor (Sum.inr c : EdgeClass ℓ) = α then (2 : ℝ) else 0) = 2 := by
    rw [Finset.sum_eq_single α]
    · exact ite_eq_left rfl
    · exact fun c _ hc => ite_eq_right fun h => hc h
    · simp
  rw [Finset.sum_congr rfl fun k _ => h1 k, h2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- At a weld point the classes have at least `N/4` edges. -/
theorem insKappaMax_le_of_weld (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (α : Color)
    {x : Pt n} (hx : x ∈ weldPts n) : insKappaMax ℓ α x ≤ 4 / 2 ^ n := by
  rcases hs : slot (ℓ := ℓ) x α with _ | ⟨b, h, e⟩
  · simp only [insKappaMax, hs]
    positivity
  · simp only [insKappaMax, hs]
    have hc : (2 : ℝ) ^ n ≤ 4 * (edgeSet n ℓ b).card := by
      exact_mod_cast card_edgeSet_of_weldPts hn hℓ2 hℓn hx hs
    have hpos : (0 : ℝ) < (edgeSet n ℓ b).card := by
      have : (0 : ℝ) < 2 ^ n := by positivity
      linarith
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
    linarith

/-- The number of points in one column (copied from Codex's review probe). -/
private theorem ins_column_card (hn : 2 ≤ n) {c : ℕ} (hc : 0 < c) (hcn : c ≤ 2 * n + 1) :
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

/-- The points of a disjoint union of columns (copied from Codex's review probe). -/
private theorem ins_col_insert_card (c : ℕ) (S : Finset ℕ) (hc : c ∉ S) :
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

/-- **`|V_bd| = 9 · 2^{n − ℓ − 1}`** (Codex's `boundary_card`). -/
private theorem ins_card_bdPts (hn : 16 ≤ n) (hl : 2 ≤ ℓ) (hu : ℓ ≤ n - 4) :
    (bdPts n ℓ).card = 9 * 2 ^ (n - ℓ - 1) := by
  unfold bdPts
  rw [ins_col_insert_card _ _ (by simp; omega), ins_col_insert_card _ _ (by simp; omega),
    ins_col_insert_card _ _ (by simp)]
  rw [ins_column_card (by omega) (by omega) (by omega),
    ins_column_card (by omega) (by omega) (by omega),
    ins_column_card (by omega) (by omega) (by omega),
    ins_column_card (by omega) (by omega) (by omega)]
  rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
    min_eq_right (by omega)]
  have h1 : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  have h2 : 2 ^ (2 * n + 1 - (n + ℓ)) = 2 ^ (n - ℓ) * 2 := by
    rw [show 2 * n + 1 - (n + ℓ) = (n - ℓ) + 1 by omega, pow_succ]
  rw [show 2 * n + 1 - (n + ℓ + 1) = n - ℓ by omega, h2, h1]
  omega

/-! #### Plumbing for the core estimate -/

/-- Pythagoras for vectors with pairwise disjoint supports. -/
private theorem ins_norm_sq_sum_disjoint {Y ι : Type*} [Fintype Y] (s : Finset ι)
    (v : ι → EuclideanSpace ℂ Y) (P : ι → Y → Prop) (hv : ∀ i ∈ s, SupportedOn (P i) (v i))
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y, P i y → ¬ P j y) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases h : ∃ i ∈ s, P i y
  · obtain ⟨i, hi, hiy⟩ := h
    have hz : ∀ j ∈ s, j ≠ i → (v j).ofLp y = 0 := fun j hj hji =>
      hv j hj y (hP i hi j hj (Ne.symm hji) y hiy)
    rw [Finset.sum_eq_single_of_mem i hi hz, Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      rw [hz j hj hji, norm_zero, zero_pow two_ne_zero]]
  · push Not at h
    have hz : ∀ j ∈ s, (v j).ofLp y = 0 := fun j hj => hv j hj y (h j hj)
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero fun j hj => by
      rw [hz j hj, norm_zero, zero_pow two_ne_zero], norm_zero, zero_pow two_ne_zero]

private theorem ins_condDist_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  have hw : ∀ ψ, 0 ≤ refWeight ℓ H ψ := fun ψ =>
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  have h : ∀ ψ : Fin m → Pt n, 0 ≤ if bdSet B ψ = F then refWeight ℓ H ψ else 0 := fun ψ => by
    split_ifs
    · exact hw ψ
    · exact le_rfl
  exact div_nonneg (h ϕ) (Finset.sum_nonneg fun ψ _ => h ψ)

private theorem ins_insCoef_weightMap_apply (H : AbsForest n m) (a : Fin m) (α : Color)
    (μ : (Fin m → Pt n) → ℝ) (h : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (q : ((Fin m → Pt n) × Pt n) × X) :
    insCoef ℓ H a α X (weightMap μ X h) q =
      ((if InsAdm H α q.1.1 q.1.2 then ((Real.sqrt (kappa ℓ α (q.1.1 a) q.1.2) : ℝ) : ℂ) else 0) *
        ((Real.sqrt (μ q.1.1) : ℝ) : ℂ)) * h q.1.1 q.2 := by
  simp [insCoef, weightMap, mul_assoc]

private theorem ins_norm_sq_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (h : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X h‖ ^ 2 = ∑ ϕ, μ ϕ * ‖h ϕ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [weightMap, mul_pow, Real.sq_sqrt (hμ ϕ)]

private theorem ins_norm_sq_diagProj_insCoef (H : AbsForest n m) (a : Fin m) (α : Color)
    (P : (Fin m → Pt n) → Pt n → Prop) {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (h : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => P q.1.1 q.1.2)
        (insCoef ℓ H a α X (weightMap μ X h))‖ ^ 2 =
      ∑ ϕ, ∑ x', if P ϕ x' ∧ InsAdm H α ϕ x' then
        kappa ℓ α (ϕ a) x' * (μ ϕ * ‖h ϕ‖ ^ 2) else 0 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => Finset.sum_congr rfl fun x' _ => ?_
  simp only [diagProj_apply, ins_insCoef_weightMap_apply]
  by_cases hc : P ϕ x' ∧ InsAdm H α ϕ x'
  · rw [ite_eq_left hc, EuclideanSpace.norm_sq_eq (h ϕ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hc.1, hc.2, ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (kappa_nonneg _ _ _), Real.sq_sqrt (hμ ϕ)]
    ring
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hP : P ϕ x'
    · have hadm : ¬ InsAdm H α ϕ x' := fun h' => hc ⟨hP, h'⟩
      simp [hP, hadm]
    · simp [hP]

private theorem ins_bound_residual_pt {B : Finset (Pt n)} {ϕ : Fin m → Pt n} {α : Color}
    {y x' : Pt n} {c : ℝ} (hc : 0 ≤ c) (P : Prop) {_ : Decidable P}
    (hP : P → x' ∈ B ∨ ∃ v, ϕ v = x') :
    (if P then kappa ℓ α y x' * c else 0) ≤
      ((if x' ∈ B then kappa ℓ α y x' else 0) +
        ∑ v, if ϕ v = x' then insKappaMax ℓ α y else 0) * c := by
  have hs : 0 ≤ ∑ v, if ϕ v = x' then insKappaMax ℓ α y else 0 :=
    Finset.sum_nonneg fun v _ => by split_ifs <;> simp [insKappaMax_nonneg]
  have hk : 0 ≤ if x' ∈ B then kappa ℓ α y x' else 0 := by
    split_ifs <;> simp [kappa_nonneg]
  by_cases hPc : P
  · rw [ite_eq_left hPc]
    refine mul_le_mul_of_nonneg_right ?_ hc
    rcases hP hPc with hxB | ⟨v₀, hv₀⟩
    · rw [ite_eq_left hxB]
      exact le_add_of_nonneg_right hs
    · refine (kappa_le_insKappaMax α y x').trans (le_add_of_nonneg_of_le hk ?_)
      exact le_of_eq_of_le (ite_eq_left hv₀).symm
        (Finset.single_le_sum (f := fun v => if ϕ v = x' then insKappaMax ℓ α y else 0)
          (fun v _ => by split_ifs <;> simp [insKappaMax_nonneg]) (Finset.mem_univ v₀))
  · rw [ite_eq_right hPc]
    exact mul_nonneg (add_nonneg hk hs) hc

private theorem ins_bound_residual (H : AbsForest n m) (a : Fin m) (α : Color)
    (B : Finset (Pt n)) {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧
      ¬ ((∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ B)) (insCoef ℓ H a α X (weightMap μ X g))‖ ^ 2 ≤
      ∑ ϕ, μ ϕ * (∑ y ∈ B, kappa ℓ α (ϕ a) y + m * insKappaMax ℓ α (ϕ a)) * ‖g ϕ‖ ^ 2 := by
  rw [ins_norm_sq_diagProj_insCoef H a α
    (fun ϕ x' => Function.Injective ϕ ∧ ¬((∀ v, ϕ v ≠ x') ∧ x' ∉ B)) hμ g]
  refine Finset.sum_le_sum fun ϕ _ => ?_
  have hw0 : 0 ≤ μ ϕ * ‖g ϕ‖ ^ 2 := mul_nonneg (hμ ϕ) (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum (g := fun x' => ((if x' ∈ B then kappa ℓ α (ϕ a) x' else 0) +
      ∑ v, if ϕ v = x' then insKappaMax ℓ α (ϕ a) else 0) * (μ ϕ * ‖g ϕ‖ ^ 2)) ?_) (le_of_eq ?_)
  · intro x' _
    refine ins_bound_residual_pt hw0 _ fun h => ?_
    by_contra hne
    push Not at hne
    exact h.1.2 ⟨hne.2, hne.1⟩
  · rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ), Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem ins_bound_Q (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (α : Color)
    (B : Finset (Pt n)) (m : ℕ) :
    (∀ x : Pt n, 0 ≤ ∑ y ∈ B, kappa ℓ α x y + m * insKappaMax ℓ α x) ∧
    (∑ x : Pt n, (∑ y ∈ B, kappa ℓ α x y + m * insKappaMax ℓ α x) ≤
      (B.card : ℝ) + m * (4 * ℓ + 4)) ∧
    ∀ x ∈ weldPts n, ∑ y ∈ B, kappa ℓ α x y + m * insKappaMax ℓ α x ≤
      ((B.card : ℝ) + m) * (4 / 2 ^ n) := by
  refine ⟨fun x => add_nonneg (Finset.sum_nonneg fun y _ => kappa_nonneg _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (insKappaMax_nonneg _ _)), ?_, fun x hx => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    gcongr
    · calc ∑ y ∈ B, ∑ x, kappa ℓ α x y = ∑ y ∈ B, ∑ x, kappa ℓ α y x := by
            simp only [kappa_symm α _ _]
        _ ≤ ∑ _y ∈ B, (1 : ℝ) := Finset.sum_le_sum fun y _ => sum_kappa_le_one α y
        _ = B.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    · exact sum_insKappaMax_le α
  · have hk := insKappaMax_le_of_weld hn hℓ2 hℓn α hx
    calc ∑ y ∈ B, kappa ℓ α x y + m * insKappaMax ℓ α x
        ≤ ∑ _y ∈ B, insKappaMax ℓ α x + m * insKappaMax ℓ α x :=
          add_le_add_left (Finset.sum_le_sum fun y _ => kappa_le_insKappaMax α x y) _
      _ = (B.card + m) * insKappaMax ℓ α x := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (B.card + m) * (4 / 2 ^ n) := by gcongr

private theorem ins_bound_collision (H : AbsForest n m) (a v : Fin m) (α : Color)
    {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ) (r : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧ q.1.1 v = q.1.2)
        (insCoef ℓ H a α X (weightMap μ X r))‖ ^ 2 ≤
      if H.nb v α = none then ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖r ϕ‖ ^ 2 else 0 := by
  rw [ins_norm_sq_diagProj_insCoef H a α (fun ϕ x' => Function.Injective ϕ ∧ ϕ v = x') hμ r]
  by_cases hvα : H.nb v α = none
  · rw [ite_eq_left hvα]
    refine Finset.sum_le_sum fun ϕ _ => ?_
    rw [Finset.sum_eq_single (ϕ v)]
    · by_cases hc : (Function.Injective ϕ ∧ ϕ v = ϕ v) ∧ InsAdm H α ϕ (ϕ v)
      · rw [ite_eq_left hc]
        exact le_of_eq (by ring)
      · rw [ite_eq_right hc]
        exact mul_nonneg (mul_nonneg (hμ ϕ) (kappa_nonneg _ _ _)) (sq_nonneg _)
    · intro x' _ hx'
      split_ifs with h
      · exact absurd h.1.2 (Ne.symm hx')
      · rfl
    · simp
  · rw [ite_eq_right hvα]
    refine le_of_eq (Finset.sum_eq_zero fun ϕ _ => Finset.sum_eq_zero fun x' _ => ?_)
    split_ifs with h
    · exact absurd (h.2 v h.1.2) hvα
    · rfl

private theorem ins_bound_merge (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ) {a v : Fin m} {α : Color}
    {fa hv gv : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hfa : ∀ ϕ, 0 < μ ϕ → fa ϕ = hv ϕ + gv ϕ)
    (hnorm : ∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 + ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 ≤ ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2)
    (hQ : ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2 ≤
      12 / 2 ^ n * ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2) :
    ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) *
        ‖fa ϕ - (if ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n then 0 else hv ϕ)‖ ^ 2 ≤
      24 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 := by
  have hpt : ∀ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) *
      ‖fa ϕ - (if ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n then 0 else hv ϕ)‖ ^ 2 ≤
      2 * (μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2) + 8 / 2 ^ n * (μ ϕ * ‖hv ϕ‖ ^ 2) := by
    intro ϕ
    have hk0 := kappa_nonneg (ℓ := ℓ) α (ϕ a) (ϕ v)
    have h1 : 0 ≤ μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hμ ϕ) hk0) (sq_nonneg _)
    have h2 : 0 ≤ 8 / 2 ^ n * (μ ϕ * ‖hv ϕ‖ ^ 2) := by
      have := hμ ϕ
      positivity
    rcases (hμ ϕ).lt_or_eq with hpos | hz
    · rw [hfa ϕ hpos]
      by_cases hweld : ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n
      · have hk : kappa ℓ α (ϕ a) (ϕ v) ≤ 4 / 2 ^ n :=
          (kappa_le_insKappaMax α _ _).trans (insKappaMax_le_of_weld hn hℓ2 hℓn α hweld.1)
        rw [ite_eq_left hweld, sub_zero]
        have hsq : ‖hv ϕ + gv ϕ‖ ^ 2 ≤ 2 * ‖gv ϕ‖ ^ 2 + 2 * ‖hv ϕ‖ ^ 2 := by
          have := norm_add_le (hv ϕ) (gv ϕ)
          nlinarith [norm_nonneg (gv ϕ), norm_nonneg (hv ϕ), norm_nonneg (hv ϕ + gv ϕ),
            sq_nonneg (‖gv ϕ‖ - ‖hv ϕ‖)]
        calc μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖hv ϕ + gv ϕ‖ ^ 2
            ≤ μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * (2 * ‖gv ϕ‖ ^ 2 + 2 * ‖hv ϕ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg (hμ ϕ) hk0)
          _ = 2 * (μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2) +
                2 * kappa ℓ α (ϕ a) (ϕ v) * (μ ϕ * ‖hv ϕ‖ ^ 2) := by ring
          _ ≤ 2 * (μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2) +
                2 * (4 / 2 ^ n) * (μ ϕ * ‖hv ϕ‖ ^ 2) := by
              gcongr
          _ = _ := by ring
      · rw [ite_eq_right hweld, add_sub_cancel_left]
        linarith
    · rw [← hz]
      simp only [zero_mul]
      linarith
  have hhv0 : 0 ≤ ∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 :=
    Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
  have hgv0 : 0 ≤ ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 :=
    Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  calc _ ≤ ∑ ϕ, (2 * (μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2) +
        8 / 2 ^ n * (μ ϕ * ‖hv ϕ‖ ^ 2)) := Finset.sum_le_sum fun ϕ _ => hpt ϕ
    _ = 2 * ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2 +
        8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (12 / 2 ^ n * ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2) + 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 := by
      gcongr
    _ ≤ 24 / 2 ^ n * (∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 + ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      have hi : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
      nlinarith
    _ ≤ 24 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 := by gcongr

private theorem ins_core_arith (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t m : ℕ}
    (hm2 : m ≤ 2 * t) :
    2 * (8 / 2 ^ n * (((bdPts n ℓ).card : ℝ) + m * (4 * ℓ + 4)) +
        (((bdPts n ℓ).card : ℝ) + m) * (4 / 2 ^ n)) ≤
      1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) ∧
    2 * (m * (24 / 2 ^ n)) ≤ 1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) := by
  have hp : (2 : ℝ) ^ n = 2 ^ (n - ℓ - 1) * 2 ^ ℓ * 2 := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hB : ((bdPts n ℓ).card : ℝ) = 9 * 2 ^ (n - ℓ - 1) := by
    rw [ins_card_bdPts hn hℓ2 hℓn]
    push_cast
    ring
  have hm : (m : ℝ) ≤ 2 * t := by exact_mod_cast hm2
  have hℓ' : (ℓ : ℝ) + 4 ≤ n := by exact_mod_cast (show ℓ + 4 ≤ n by omega)
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : (0 : ℝ) < 2 ^ (n - ℓ - 1) := by positivity
  have hL : (0 : ℝ) < 2 ^ ℓ := by positivity
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hD : (0 : ℝ) < 2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ := by positivity
  have hR : 1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) =
      1000 * (2 * 2 ^ (n - ℓ - 1) + n * (t + 1)) / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
    rw [hp]
    field_simp
  rw [hR]
  have hmℓ : (m : ℝ) * (64 * ℓ + 72) ≤ 128 * n * t := by
    calc (m : ℝ) * (64 * ℓ + 72) ≤ (2 * t) * (64 * n) := by
          apply mul_le_mul hm (by linarith) (by positivity) (by positivity)
      _ = 128 * n * t := by ring
  constructor
  · have hL1 : 2 * (8 / 2 ^ n * (((bdPts n ℓ).card : ℝ) + m * (4 * ℓ + 4)) +
        (((bdPts n ℓ).card : ℝ) + m) * (4 / 2 ^ n)) =
        (216 * 2 ^ (n - ℓ - 1) + m * (64 * ℓ + 72)) / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
      rw [hp, hB]
      field_simp
      ring
    rw [hL1]
    refine div_le_div_of_nonneg_right ?_ hD.le
    nlinarith
  · have hL2 : 2 * (m * (24 / (2 : ℝ) ^ n)) = 48 * m / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
      rw [hp]
      field_simp
      ring
    rw [hL2]
    refine div_le_div_of_nonneg_right ?_ hD.le
    nlinarith

/-- **The core estimate for one forest and one boundary pattern** [WT26, proof of Lemma 4.6,
insertion part]: the coefficients `√κ ζ` of `J` on `ζ = √μ f` split into a good part `cg`
(`insMap cg ∈ G(t + 1)`, supported on the pattern `F`) and an error of squared norm at most
`1000 η_t² ‖ζ‖²`. Proved from `rootFixed_split`, `insMap_new_mem_goodSpaceW`,
`insMap_newBd_mem_goodSpaceW`, `insMap_join_mem_goodSpaceW`, `ins_collision_same_comp`. -/
theorem ins_core (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (H : AbsForest n m) (hH : H.records ≤ t) {a : Fin m} {α : Color} (ha : H.nb a α = none)
    (F : Finset (Fin m)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    ∃ cg : EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X),
      insMap ℓ H a α X cg ∈ goodSpaceW X ℓ (bdPts n ℓ) (t + 1) ∧
      (∀ q : ((Fin m → Pt n) × Pt n) × X, bdSet (bdPts n ℓ) q.1.1 ≠ F → cg q = 0) ∧
      ‖insCoef ℓ H a α X (weightMap (condDist ℓ H (bdPts n ℓ) F) X f) - cg‖ ^ 2 ≤
        1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
          ‖weightMap (condDist ℓ H (bdPts n ℓ) F) X f‖ ^ 2 := by
  set B := bdPts n ℓ with hB
  set μ := condDist ℓ H B F with hμ_def
  set e : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n with he_def
  have hμ : ∀ ϕ, 0 ≤ μ ϕ := ins_condDist_nonneg H B F
  have hm2 : m ≤ 2 * t := H.card_le_two_mul_records.trans (by omega)
  have hm : 8 * m * B.card ≤ 2 ^ n := (Nat.mul_le_mul_right _ (by omega)).trans h16
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨fa, g, hfaR, hfg, hnorm, hQ, -⟩ := rootFixed_split hn hℓ2 hℓn H hm F a hf
  have hfaS : fa ∈ coefS H F X := hfaR.mem_coefS
  have hcomp : ∀ v, v ∉ H.comp a → a ∉ H.comp v := fun v hv ha' =>
    hv (by rw [comp_eq_of_mem ha']; exact mem_comp_self H v)
  have hsplitv : ∀ v, ∃ hv gv : (Fin m → Pt n) → EuclideanSpace ℂ X, v ∉ H.comp a →
      RootFixed H F v hv ∧ RootFixed H F a hv ∧ (∀ ϕ, 0 < μ ϕ → fa ϕ = hv ϕ + gv ϕ) ∧
      (∑ ϕ, μ ϕ * ‖hv ϕ‖ ^ 2 + ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 ≤ ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2) ∧
      ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2 ≤
        12 / 2 ^ n * ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 := by
    intro v
    by_cases hva : v ∈ H.comp a
    · exact ⟨0, 0, fun h => absurd hva h⟩
    obtain ⟨hv, gv, h1, h2, h3, h4, h5⟩ := rootFixed_split hn hℓ2 hℓn H hm F v hfaS
    refine ⟨hv, gv, fun _ => ⟨h1, h5 a (hcomp v hva) hfaR, h2, h3, ?_⟩⟩
    have hQv := h4 (fun x o => (o a).elim 0 fun y => kappa ℓ α y x) 1 (4 / 2 ^ n)
      (fun x o => by cases o a <;> simp [kappa_nonneg]) (fun o => by
        cases o a
        · simp
        · exact sum_kappa_le_one α _)
      (fun x hx o => by
        cases o a with
        | none => simp only [Option.elim_none]; positivity
        | some y =>
          rw [Option.elim_some, kappa_symm]
          exact (kappa_le_insKappaMax α x y).trans (insKappaMax_le_of_weld hn hℓ2 hℓn α hx))
    have hout : ∀ ϕ, outside H v ϕ a = some (ϕ a) := fun ϕ => by
      simp [outside, hcomp v hva]
    simp only [hout, Option.elim_some] at hQv
    calc ∑ ϕ, μ ϕ * kappa ℓ α (ϕ a) (ϕ v) * ‖gv ϕ‖ ^ 2
        ≤ (8 / 2 ^ n * 1 + 4 / 2 ^ n) * ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 := hQv
      _ = 12 / 2 ^ n * ∑ ϕ, μ ϕ * ‖gv ϕ‖ ^ 2 := by ring
  choose hv gv hvP using hsplitv
  set S : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ H.comp a ∧ H.nb v α = none)
    with hS_def
  set ζ := weightMap μ X f with hζ_def
  set c1 := diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧
      ((∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ B)) (insCoef ℓ H a α X ζ) with hc1
  set c2 := diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧
      ((∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∈ B)) (insCoef ℓ H a α X (weightMap μ X fa)) with hc2
  set c3 := ∑ v ∈ S, diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
      Function.Injective q.1.1 ∧ (q.1.1 v = q.1.2 ∧ ¬ (q.1.1 a ∈ weldPts n ∧ q.1.2 ∈ weldPts n)))
      (insCoef ℓ H a α X (weightMap μ X (hv v))) with hc3
  set c0 := diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => ¬ Function.Injective q.1.1)
      (insCoef ℓ H a α X ζ) with hc0
  refine ⟨c1 + c2 + c3 + c0, ?_, ?_, ?_⟩
  · have e1 : insMap ℓ H a α X c1 = insMap ℓ H a α X (diagProj
        (fun q : ((Fin m → Pt n) × Pt n) × X => (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ B)
        (insCoef ℓ H a α X ζ)) :=
      insMap_eq_of_injective H a α fun ϕ x' x hϕ => by simp [hc1, diagProj_apply, hϕ]
    have e2 : insMap ℓ H a α X c2 = insMap ℓ H a α X (diagProj
        (fun q : ((Fin m → Pt n) × Pt n) × X => (∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∈ B)
        (insCoef ℓ H a α X (weightMap μ X fa))) :=
      insMap_eq_of_injective H a α fun ϕ x' x hϕ => by simp [hc2, diagProj_apply, hϕ]
    have e3 : ∀ v, insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
        Function.Injective q.1.1 ∧ (q.1.1 v = q.1.2 ∧
          ¬ (q.1.1 a ∈ weldPts n ∧ q.1.2 ∈ weldPts n)))
        (insCoef ℓ H a α X (weightMap μ X (hv v)))) =
        insMap ℓ H a α X (diagProj (fun q : ((Fin m → Pt n) × Pt n) × X =>
          q.1.1 v = q.1.2 ∧ ¬ (q.1.1 a ∈ weldPts n ∧ q.1.2 ∈ weldPts n))
          (insCoef ℓ H a α X (weightMap μ X (hv v)))) := fun v =>
      insMap_eq_of_injective H a α fun ϕ x' x hϕ => by simp [diagProj_apply, hϕ]
    have e0 : insMap ℓ H a α X c0 = insMap ℓ H a α X 0 :=
      insMap_eq_of_injective H a α fun ϕ x' x hϕ => by simp [hc0, diagProj_apply, hϕ]
    rw [map_add, map_add, map_add, e1, e2, e0, map_zero, add_zero, hc3, map_sum]
    refine add_mem (add_mem (insMap_new_mem_goodSpaceW hn hℓ2 hℓn H hH ha F hf)
      (insMap_newBd_mem_goodSpaceW hn hℓ2 hℓn H hH ha F hfaR)) (Submodule.sum_mem _ fun v hvS => ?_)
    obtain ⟨hva, hvα⟩ := (Finset.mem_filter.1 hvS).2
    obtain ⟨h1, h2, -⟩ := hvP v hva
    rw [e3 v]
    exact insMap_join_mem_goodSpaceW hn hℓ2 hℓn H hH ha hvα hva F h2 h1
  · intro q hq
    have h0 : μ q.1.1 = 0 := by simp [hμ_def, condDist, hq]
    simp [hc1, hc2, hc3, hc0, hζ_def, diagProj_apply, ins_insCoef_weightMap_apply, h0]
  set hw : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X := fun v ϕ =>
    if ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n then 0 else hv v ϕ with hhw
  set r : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X := fun v ϕ =>
    fa ϕ - if v ∈ S then hw v ϕ else 0 with hr
  set ug := diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧
      ¬ ((∀ v, q.1.1 v ≠ q.1.2) ∧ q.1.2 ∉ B)) (insCoef ℓ H a α X (weightMap μ X g)) with hug_def
  set uv : Fin m → EuclideanSpace ℂ (((Fin m → Pt n) × Pt n) × X) := fun v =>
    diagProj (fun q : ((Fin m → Pt n) × Pt n) × X => Function.Injective q.1.1 ∧ q.1.1 v = q.1.2)
      (insCoef ℓ H a α X (weightMap μ X (r v))) with huv_def
  have hdecomp : insCoef ℓ H a α X ζ - (c1 + c2 + c3 + c0) = ug + ∑ v, uv v := by
    ext ⟨⟨ϕ, x'⟩, x⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, hc1, hc2, hc3,
      hc0, hug_def, huv_def, hζ_def, diagProj_apply, ins_insCoef_weightMap_apply]
    set K := (if InsAdm H α ϕ x' then ((Real.sqrt (kappa ℓ α (ϕ a) x') : ℝ) : ℂ) else 0) *
      ((Real.sqrt (μ ϕ) : ℝ) : ℂ) with hK
    have hKf : K * f ϕ x = K * fa ϕ x + K * g ϕ x := by
      rcases (hμ ϕ).lt_or_eq with hpos | hz
      · rw [hfg ϕ hpos, PiLp.add_apply, mul_add]
      · rw [hK, ← hz, Real.sqrt_zero]
        simp
    by_cases hinj : Function.Injective ϕ
    swap
    · simp [hinj]
    by_cases hrng : ∃ v₀, ϕ v₀ = x'
    · obtain ⟨v₀, rfl⟩ := hrng
      have hP1 : ¬ ((∀ v, ϕ v ≠ ϕ v₀) ∧ ϕ v₀ ∉ B) := fun h => h.1 v₀ rfl
      have hP2 : ¬ ((∀ v, ϕ v ≠ ϕ v₀) ∧ ϕ v₀ ∈ B) := fun h => h.1 v₀ rfl
      have hsum2 : (∑ c, if Function.Injective ϕ ∧ ϕ c = ϕ v₀ then K * r c ϕ x else 0) =
          K * r v₀ ϕ x := by
        rw [Finset.sum_eq_single v₀ (fun c _ hc => ite_eq_right fun h => hc (hinj h.2))
          (by simp)]
        exact ite_eq_left ⟨hinj, rfl⟩
      have hsum1 : (∑ c ∈ S, if Function.Injective ϕ ∧ ϕ c = ϕ v₀ ∧
          ¬(ϕ a ∈ weldPts n ∧ ϕ v₀ ∈ weldPts n) then K * hv c ϕ x else 0) =
          if v₀ ∈ S then K * hw v₀ ϕ x else 0 := by
        by_cases hv₀ : v₀ ∈ S
        · rw [Finset.sum_eq_single_of_mem v₀ hv₀
            (fun c _ hc => ite_eq_right fun h => hc (hinj h.2.1)), ite_eq_left hv₀]
          by_cases hw' : ϕ a ∈ weldPts n ∧ ϕ v₀ ∈ weldPts n
          · simp [hhw, hw']
          · simp [hhw, hw', hinj]
        · rw [ite_eq_right hv₀]
          exact Finset.sum_eq_zero fun c hc => ite_eq_right_iff.2 fun h =>
            absurd (hinj h.2.1 ▸ hc) hv₀
      rw [hsum1, hsum2]
      simp only [hinj, hP1, hP2, true_and, and_false, ite_false, not_true_eq_false,
        not_false_eq_true, ite_true, add_zero, zero_add]
      by_cases hv₀ : v₀ ∈ S
      · simp only [hr, hv₀, ite_true, PiLp.sub_apply]
        rw [hKf]
        ring
      · simp only [hr, hv₀, ite_false, PiLp.sub_apply, PiLp.zero_apply]
        rw [hKf]
        ring
    · push Not at hrng
      have hsum1 : (∑ c ∈ S, if Function.Injective ϕ ∧ ϕ c = x' ∧
          ¬(ϕ a ∈ weldPts n ∧ x' ∈ weldPts n) then K * hv c ϕ x else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hrng c h.2.1
      have hsum2 : (∑ c, if Function.Injective ϕ ∧ ϕ c = x' then K * r c ϕ x else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hrng c h.2
      rw [hsum1, hsum2]
      by_cases hxB : x' ∈ B
      · simp only [hinj, eq_true hrng, hxB, not_true_eq_false, and_false, ite_false,
          not_false_eq_true, ite_true, and_true, add_zero, zero_add]
        rw [hKf]
        ring
      · simp only [hinj, eq_true hrng, hxB, not_true_eq_false, and_false, ite_false,
          not_false_eq_true, ite_true, and_true, add_zero]
        ring
  rw [hdecomp]
  set G := ∑ ϕ, μ ϕ * ‖g ϕ‖ ^ 2 with hG
  set A := ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 with hA
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ ϕ) (sq_nonneg _)
  have hζn : ‖ζ‖ ^ 2 = ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := ins_norm_sq_weightMap hμ f
  obtain ⟨hQ0, hQsum, hQweld⟩ := ins_bound_Q hn hℓ2 hℓn α B m
  have hQb := hQ (fun x _ => ∑ y ∈ B, kappa ℓ α x y + m * insKappaMax ℓ α x) _ _
    (fun x _ => hQ0 x) (fun _ => hQsum) (fun x hx _ => hQweld x hx)
  have hug : ‖ug‖ ^ 2 ≤ (8 / 2 ^ n * ((B.card : ℝ) + m * (4 * ℓ + 4)) +
      ((B.card : ℝ) + m) * (4 / 2 ^ n)) * G :=
    (ins_bound_residual H a α B hμ g).trans hQb
  have huv : ∀ v, ‖uv v‖ ^ 2 ≤ 24 / 2 ^ n * A := by
    intro v
    refine (ins_bound_collision H a v α hμ (r v)).trans ?_
    split_ifs with hvα
    · by_cases hva : v ∈ H.comp a
      · have hrv : ∀ ϕ, r v ϕ = fa ϕ := fun ϕ => by simp [hr, hS_def, hva]
        simp only [hrv]
        refine (ins_collision_same_comp hn hℓ2 hℓn H hm F ha hvα hva hfaR).trans ?_
        gcongr
        norm_num
      · obtain ⟨-, -, hfav, hnv, hQv⟩ := hvP v hva
        have hvS : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hva, hvα⟩
        have hrv : ∀ ϕ, r v ϕ =
            fa ϕ - (if ϕ a ∈ weldPts n ∧ ϕ v ∈ weldPts n then 0 else hv v ϕ) := fun ϕ => by
          simp [hr, hvS, hhw]
        simp only [hrv]
        exact ins_bound_merge hn hℓ2 hℓn hμ hfav hnv hQv
    · positivity
  have hsum : ‖∑ v, uv v‖ ^ 2 = ∑ v, ‖uv v‖ ^ 2 := by
    refine ins_norm_sq_sum_disjoint _ _
      (fun v (q : ((Fin m → Pt n) × Pt n) × X) => Function.Injective q.1.1 ∧ q.1.1 v = q.1.2)
      (fun v _ q hq => ?_) (fun v _ w _ hvw q h1 h2 => hvw (h1.1 (h1.2.trans h2.2.symm)))
    simp only [huv_def, diagProj_apply]
    exact ite_eq_right hq
  have hsumv : ∑ v, ‖uv v‖ ^ 2 ≤ m * (24 / 2 ^ n * A) := by
    calc ∑ v, ‖uv v‖ ^ 2 ≤ ∑ _v : Fin m, 24 / 2 ^ n * A := Finset.sum_le_sum fun v _ => huv v
      _ = m * (24 / 2 ^ n * A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨har1, har2⟩ := ins_core_arith hn hℓ2 hℓn (t := t) hm2
  have hadd : ‖ug + ∑ v, uv v‖ ^ 2 ≤ 2 * ‖ug‖ ^ 2 + 2 * ‖∑ v, uv v‖ ^ 2 := by
    have := norm_add_le ug (∑ v, uv v)
    nlinarith [norm_nonneg ug, norm_nonneg (∑ v, uv v), norm_nonneg (ug + ∑ v, uv v),
      sq_nonneg (‖ug‖ - ‖∑ v, uv v‖)]
  calc ‖ug + ∑ v, uv v‖ ^ 2 ≤ 2 * ‖ug‖ ^ 2 + 2 * ‖∑ v, uv v‖ ^ 2 := hadd
    _ ≤ 2 * ((8 / 2 ^ n * ((B.card : ℝ) + m * (4 * ℓ + 4)) +
          ((B.card : ℝ) + m) * (4 / 2 ^ n)) * G) + 2 * (m * (24 / 2 ^ n * A)) := by
        rw [hsum]
        gcongr
    _ = (2 * (8 / 2 ^ n * ((B.card : ℝ) + m * (4 * ℓ + 4)) +
          ((B.card : ℝ) + m) * (4 / 2 ^ n))) * G + (2 * (m * (24 / 2 ^ n))) * A := by ring
    _ ≤ (1000 * e) * G + (1000 * e) * A := by gcongr
    _ = 1000 * e * (A + G) := by ring
    _ ≤ 1000 * e * ‖ζ‖ ^ 2 := by
        rw [hζn]
        gcongr

/-! ### Assembly -/

/-- **Per-shape estimate**: the part of a good vector on the databases of one forest, at one
algorithm state, is moved by `J` into `G(t + 1)` up to `√2000 η_t`, with the approximant on the
extensions of the databases of that forest. -/
theorem ins_estimate_shape (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) {x₀ : QB n W} {l : Label n} {α : Color}
    (hq : queryOf x₀ = some (l, α)) (H : AbsForest n m) (hH : H.records ≤ t)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t)
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgeAbsent l α p.2 ∧ ShapeOf ℓ H p.2) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1),
      SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
        ∃ I, ShapeOf ℓ H I ∧ InsExt l α I p.2) φ ∧
      ‖edgeJ n ℓ W ψ - φ‖ ^ 2 ≤ 2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ ^ 2 := by
  set e : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n with he_def
  have he : 0 ≤ e := by positivity
  by_cases hψ0 : ψ = 0
  · refine ⟨0, Submodule.zero_mem _, fun p _ => rfl, ?_⟩
    simp [hψ0]
  obtain ⟨p₀, hp₀⟩ : ∃ p, ψ p ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ0 (by ext p; exact h p)
  have hsp : p₀.1 = x₀ ∧ EdgeAbsent l α p₀.2 ∧ ShapeOf ℓ H p₀.2 := by
    by_contra h
    exact hp₀ (hsupp p₀ h)
  obtain ⟨-, hEA, ϕ₀, hv₀, hI₀⟩ := hsp
  obtain ⟨a, pt, rfl, hlab, ha⟩ := ins_exists_vertex_of_edgeAbsent (by omega) hv₀ hI₀ hEA
  have hm2 : m ≤ 2 * t := H.card_le_two_mul_records.trans (by omega)
  have hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n := by
    calc 8 * m * (bdPts n ℓ).card ≤ 16 * (t + 2) * (bdPts n ℓ).card :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ n := h16
  have hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n := by
    calc 64 * (n + 1) * m ^ 3 ≤ 64 * (n + 1) * (2 * (t + 2)) ^ 3 := by gcongr; omega
      _ = 512 * (n + 1) * (t + 2) ^ 3 := by ring
      _ ≤ 2 ^ n := h512
  have hx₀ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ :=
    fun p hp => hsupp p fun h => hp h.1
  obtain ⟨f, hfS, hfx, hrep, hnorm⟩ := ins_exists_coef_repr_single hn hℓ2 hℓn x₀ hψ hx₀ H hm hm'
  have hψH : diagProj (fun p : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H p.2) ψ = ψ :=
    diagProj_eq_self_of_supportedOn hsupp fun p hp => hp.2.2
  rw [hψH] at hrep hnorm
  set ζ : Finset (Fin m) → EuclideanSpace ℂ ((Fin m → Pt n) × QB n W) := fun F =>
    weightMap (condDist ℓ H (bdPts n ℓ) F) (QB n W) (f F) with hζ_def
  choose cg hcgG hcgS hcgN using fun F => ins_core hn hℓ2 hℓn h16 H hH ha F (hfS F)
  refine ⟨insMap ℓ H a α (QB n W) (∑ F, cg F), ?_, supportedOn_insMap_insExt H hlab ha _, ?_⟩
  · rw [map_sum]
    exact Submodule.sum_mem _ fun F _ => hcgG F
  have hJ : edgeJ n ℓ W ψ = insMap ℓ H a α (QB n W) (∑ F, insCoef ℓ H a α (QB n W) (ζ F)) := by
    conv_lhs => rw [hrep]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [edgeJ_dbMap_eq_insMap (by omega) H hlab ha hq ?_]
    · refine insMap_eq_of_injective H a α fun ϕ x' x hϕ => ?_
      simp [insCoef, injProj, diagProj_apply, hϕ, hζ_def]
    · intro ϕ x hx
      simp [injProj, diagProj_apply, weightMap, hfx F ϕ x hx]
  have hsuppF : ∀ F ∈ (Finset.univ : Finset (Finset (Fin m))), SupportedOn
      (fun q : ((Fin m → Pt n) × Pt n) × QB n W => bdSet (bdPts n ℓ) q.1.1 = F)
      (insCoef ℓ H a α (QB n W) (ζ F) - cg F) := by
    intro F _ q hq'
    have h0 : condDist ℓ H (bdPts n ℓ) F q.1.1 = 0 := by
      simp [condDist, hq']
    simp [insCoef, hζ_def, weightMap, h0, hcgS F q hq']
  have hdisjF : ∀ F ∈ (Finset.univ : Finset (Finset (Fin m))),
      ∀ F' ∈ (Finset.univ : Finset (Finset (Fin m))), F ≠ F' →
      ∀ q : ((Fin m → Pt n) × Pt n) × QB n W, bdSet (bdPts n ℓ) q.1.1 = F →
        ¬ bdSet (bdPts n ℓ) q.1.1 = F' := fun F _ F' _ hFF' q h1 h2 => hFF' (h1.symm.trans h2)
  rw [hJ, ← map_sub, ← Finset.sum_sub_distrib]
  calc ‖insMap ℓ H a α (QB n W) (∑ F, (insCoef ℓ H a α (QB n W) (ζ F) - cg F))‖ ^ 2
      ≤ (aut H).card * ‖∑ F, (insCoef ℓ H a α (QB n W) (ζ F) - cg F)‖ ^ 2 :=
        norm_insMap_sq_le H hlab ha _
    _ = (aut H).card * ∑ F, ‖insCoef ℓ H a α (QB n W) (ζ F) - cg F‖ ^ 2 := by
        rw [ins_norm_sq_sum_disjoint _ _ _ hsuppF hdisjF]
    _ ≤ (aut H).card * ∑ F, 1000 * e * ‖ζ F‖ ^ 2 := by
        gcongr with F
        exact hcgN F
    _ = 1000 * e * (((aut H).card : ℝ) * ∑ F, ‖ζ F‖ ^ 2) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ 1000 * e * (2 * ‖ψ‖ ^ 2) := by
        gcongr
    _ = 2000 * e * ‖ψ‖ ^ 2 := by ring

/-- **Estimate at one algorithm state** (orthogonal sum over the shapes). -/
theorem ins_estimate_single (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t)
    (hsupp : SupportedOn (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) ψ)
    (hx₀ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1),
      ‖edgeJ n ℓ W ψ - φ‖ ^ 2 ≤ 2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ ^ 2 := by
  set c : ℝ := 2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) with hc_def
  rcases hq : queryOf x₀ with _ | ⟨l, α⟩
  · have h0 : ψ = 0 := by
      ext p
      by_cases hp : p.1 = x₀
      · refine hsupp p ?_
        rintro ⟨l, α, hl, -⟩
        rw [hp, hq] at hl
        cases hl
      · exact hx₀ p hp
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    simp [h0]
  obtain ⟨ι, _, ms, Hs, hrec, hdisj, hsum⟩ := exists_shape_decomp (bdPts n ℓ) hψ
  set ψi : ι → EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) := fun i =>
    diagProj (fun p : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) p.2) ψ with hψi_def
  have hψiG : ∀ i, ψi i ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t := fun i =>
    diagProj_shape_mem_goodSpaceW (bdPts n ℓ) t (Hs i) hψ
  have hψiS : ∀ i, SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgeAbsent l α p.2 ∧ ShapeOf ℓ (Hs i) p.2) (ψi i) := by
    intro i p hp
    simp only [hψi_def, diagProj_apply]
    split_ifs with hsh
    · by_cases hp1 : p.1 = x₀
      · refine hsupp p ?_
        rintro ⟨l', α', hl', hEA⟩
        rw [hp1, hq] at hl'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl').symm
        exact hp ⟨hp1, hEA, hsh⟩
      · exact hx₀ p hp1
    · rfl
  choose φ hφG hφS hφN using fun i =>
    ins_estimate_shape hn hℓ2 hℓn h16 h512 hq (Hs i) (hrec i) (hψiG i) (hψiS i)
  refine ⟨∑ i, φ i, Submodule.sum_mem _ fun i _ => hφG i, ?_⟩
  have hJ : edgeJ n ℓ W ψ - ∑ i, φ i = ∑ i, (edgeJ n ℓ W (ψi i) - φ i) := by
    conv_lhs => rw [hsum]
    rw [map_sum, ← Finset.sum_sub_distrib]
  have hEsupp : ∀ i, SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      ∃ I, ShapeOf ℓ (Hs i) I ∧ InsExt l α I p.2) (edgeJ n ℓ W (ψi i) - φ i) := by
    intro i p hp
    have h1 := supportedOn_edgeJ_insExt (W := W) hq (P := ShapeOf ℓ (Hs i))
      (fun p hp' => hψiS i p fun h => hp' ⟨h.1, h.2.2⟩) p hp
    rw [PiLp.sub_apply, h1, hφS i p hp, sub_zero]
  have hEdisj : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
      ∀ p : QB n W × DbReg (regSize n ℓ), (∃ I, ShapeOf ℓ (Hs i) I ∧ InsExt l α I p.2) →
        ¬ ∃ I, ShapeOf ℓ (Hs j) I ∧ InsExt l α I p.2 := by
    rintro i - j - hij p ⟨I, hI, hIe⟩ ⟨J, hJ', hJe⟩
    rw [insExt_unique hIe hJe] at hI
    exact hdisj i j hij J hI hJ'
  have hψdisj : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι), i ≠ j →
      ∀ p : QB n W × DbReg (regSize n ℓ), ShapeOf ℓ (Hs i) p.2 → ¬ ShapeOf ℓ (Hs j) p.2 :=
    fun i _ j _ hij p => hdisj i j hij p.2
  have hψsupp : ∀ i ∈ (Finset.univ : Finset ι), SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      ShapeOf ℓ (Hs i) p.2) (ψi i) := fun i _ p hp => hψiS i p fun h => hp h.2.2
  rw [hJ, ins_norm_sq_sum_disjoint _ _ _ (fun i _ => hEsupp i) hEdisj]
  have hψn : ‖ψ‖ ^ 2 = ∑ i, ‖ψi i‖ ^ 2 := by
    conv_lhs => rw [hsum]
    exact ins_norm_sq_sum_disjoint _ _ _ hψsupp hψdisj
  rw [hψn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hφN i

end

/-! From worker INS. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Insertion estimate** [WT26, (63), first part]: `J` moves `G(t) ∩ H₀` into `G(t + 1)` up to
`500 η^{step}_t`. -/
theorem edge_insert_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (_h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t)
    (hsupp : SupportedOn (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1),
      ‖edgeJ n ℓ W ψ - φ‖ ≤
        500 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ := by
  set e : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n with he_def
  have he : 0 ≤ e := by positivity
  set K : Submodule ℂ (EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :=
    LinearMap.ker (diagProj fun p : QB n W × DbReg (regSize n ℓ) =>
      ¬ EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W) p).toLinearMap with hK_def
  have hK : ∀ φ, φ ∈ K ↔ SupportedOn (EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W)) φ := by
    intro φ
    simp only [hK_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro h p hp
      have := congrArg (fun v : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) => v p) h
      simpa [diagProj_apply, hp] using this
    · intro h
      ext p
      rw [diagProj_apply, PiLp.zero_apply]
      by_cases hp : EdgeAbsentQ (n := n) (ℓ := ℓ) (W := W) p
      · rw [ite_eq_right (not_not.2 hp)]
      · rw [ite_eq_left hp, h p hp]
  have key := approx_of_sectors (Prod.fst : QB n W × DbReg (regSize n ℓ) → QB n W)
    (goodSpaceW (QB n W) ℓ (bdPts n ℓ) t ⊓ K) (goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (edgeJ n ℓ W) ?_ ?_ ?_ (c := 500 * Real.sqrt e) (by positivity) ?_
  · exact key ψ (Submodule.mem_inf.2 ⟨hψ, (hK ψ).2 hsupp⟩)
  · intro k φ hφ
    obtain ⟨hφG, hφK⟩ := Submodule.mem_inf.1 hφ
    refine Submodule.mem_inf.2 ⟨diagProj_fst_mem_goodSpaceW (bdPts n ℓ) t (fun x => x = k) hφG,
      (hK _).2 fun p hp => ?_⟩
    rw [diagProj_apply, (hK φ).1 hφK p hp, ite_self]
  · intro k φ hφ
    exact diagProj_fst_mem_goodSpaceW (bdPts n ℓ) (t + 1) (fun x => x = k) hφ
  · intro k φ hφ
    exact ins_supportedOn_edgeJ_fst k hφ
  · intro k φ hφ hφk
    obtain ⟨hφG, hφK⟩ := Submodule.mem_inf.1 hφ
    obtain ⟨χ, hχ, hbd⟩ := ins_estimate_single hn hℓ2 hℓn h16 h512 k hφG ((hK φ).1 hφK) hφk
    refine ⟨χ, hχ, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
    calc ‖edgeJ n ℓ W φ - χ‖ ^ 2 ≤ 2000 * e * ‖φ‖ ^ 2 := hbd
      _ ≤ 250000 * e * ‖φ‖ ^ 2 := by gcongr; norm_num
      _ = (500 * Real.sqrt e * ‖φ‖) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt he]; ring

end

end QuantumQueryProblems.WeldedTrees.Good
