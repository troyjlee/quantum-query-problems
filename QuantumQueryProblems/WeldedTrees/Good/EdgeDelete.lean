import QuantumQueryProblems.WeldedTrees.Good.EdgeInsert

/-!
# EdgeDelete (WT5)

WT5, Lemma 4.6: the deletion estimate [WT26, (63), second part].
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! From worker DEL. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- The coordinates of `J ψ`. -/
theorem del_edgeJ_apply (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))
    (q : QB n W × DbReg (regSize n ℓ)) :
    edgeJ n ℓ W ψ q = ∑ p, edgeJEntry (n := n) (ℓ := ℓ) q.1 q.2 p.1 p.2 * ψ p := rfl

omit [Fintype W] in
/-- The entries of `J` are real. -/
theorem del_conj_edgeJEntry (x' : QB n W) (D' : DbReg (regSize n ℓ)) (x : QB n W)
    (D : DbReg (regSize n ℓ)) :
    starRingEnd ℂ (edgeJEntry (n := n) (ℓ := ℓ) x' D' x D) = edgeJEntry x' D' x D := by
  unfold edgeJEntry
  split
  · simp
  · split
    · split_ifs <;> simp
    · simp

omit [Fintype W] in
/-- `J` vanishes between different algorithm basis states. -/
theorem del_edgeJEntry_eq_zero_of_ne {x' : QB n W} {D' : DbReg (regSize n ℓ)} {x : QB n W}
    {D : DbReg (regSize n ℓ)} (h : x' ≠ x) : edgeJEntry (n := n) (ℓ := ℓ) x' D' x D = 0 := by
  unfold edgeJEntry
  split
  · rfl
  · split
    · rw [ite_eq_right_iff.2 (fun hc => absurd hc.1 h)]
    · rfl

/-- **The coordinates of `J† ψ`**: `(J† ψ)(q) = ∑_p ⟨p|J|q⟩ ψ(p)`. -/
theorem del_edgeJ_adjoint_apply (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))
    (q : QB n W × DbReg (regSize n ℓ)) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ q =
      ∑ p, edgeJEntry (n := n) (ℓ := ℓ) p.1 p.2 q.1 q.2 * ψ p := by
  have h := EuclideanSpace.inner_single_left q (1 : ℂ)
    (ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ)
  rw [ContinuousLinearMap.adjoint_inner_right] at h
  rw [map_one, one_mul] at h
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [del_edgeJ_apply]
  rw [Finset.sum_eq_single q (fun p' _ hp' => by simp [hp'])
    (fun h => absurd (Finset.mem_univ q) h)]
  simp [del_conj_edgeJEntry, mul_comm]

/-- `J†` on a basis vector: `(J† |p⟩)(q) = ⟨p|J|q⟩`. -/
theorem del_edgeJ_adjoint_single_apply (p q : QB n W × DbReg (regSize n ℓ)) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single p 1) q =
      edgeJEntry (n := n) (ℓ := ℓ) p.1 p.2 q.1 q.2 := by
  rw [del_edgeJ_adjoint_apply, Finset.sum_eq_single p (fun p' _ hp' => by simp [hp'])
    (fun h => absurd (Finset.mem_univ p) h)]
  simp

/-- **`J†` keeps the algorithm register.** -/
theorem del_supportedOn_edgeJ_adjoint_fst (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀)
      (ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ) := by
  intro q hq
  rw [del_edgeJ_adjoint_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 = x₀
  · rw [del_edgeJEntry_eq_zero_of_ne (fun h => hq (h.symm.trans hp)), zero_mul]
  · rw [hψ p hp, mul_zero]

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem del_eq_sum_single {Y : Type*} [Fintype Y] [DecidableEq Y] (ψ : EuclideanSpace ℂ Y) :
    ψ = ∑ p, ψ p • EuclideanSpace.single p (1 : ℂ) := by
  ext q
  simp [Pi.single_apply]

/-- **Cauchy–Schwarz with a row count**: if every output coordinate `q` receives contributions
from at most `K` basis vectors of the support of `ψ`, then
`‖A ψ‖² ≤ K ∑_p ‖A |p⟩‖² |ψ(p)|²`. -/
theorem del_norm_sq_le_count {Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) (ψ : EuclideanSpace ℂ Y) (K : ℕ)
    (hK : ∀ q, (Finset.univ.filter fun p => ψ p ≠ 0 ∧
      A (EuclideanSpace.single p 1) q ≠ 0).card ≤ K) :
    ‖A ψ‖ ^ 2 ≤ K * ∑ p, ‖A (EuclideanSpace.single p 1)‖ ^ 2 * ‖ψ p‖ ^ 2 := by
  have hA : ∀ q, A ψ q = ∑ p, ψ p * A (EuclideanSpace.single p 1) q := by
    intro q
    conv_lhs => rw [del_eq_sum_single ψ]
    simp [map_sum, map_smul]
  have hq : ∀ q, ‖A ψ q‖ ^ 2 ≤ K * ∑ p, ‖ψ p‖ ^ 2 * ‖A (EuclideanSpace.single p 1) q‖ ^ 2 := by
    intro q
    set S := Finset.univ.filter fun p => ψ p ≠ 0 ∧ A (EuclideanSpace.single p 1) q ≠ 0
    have h1 : A ψ q = ∑ p ∈ S, ψ p * A (EuclideanSpace.single p 1) q := by
      rw [hA, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · rfl
      · rcases not_and_or.1 h with h | h
        · rw [not_not.1 h, zero_mul]
        · rw [not_not.1 h, mul_zero]
    calc ‖A ψ q‖ ^ 2 ≤ (∑ p ∈ S, ‖ψ p * A (EuclideanSpace.single p 1) q‖) ^ 2 := by
          rw [h1]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ S.card * ∑ p ∈ S, ‖ψ p * A (EuclideanSpace.single p 1) q‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ p, ‖ψ p‖ ^ 2 * ‖A (EuclideanSpace.single p 1) q‖ ^ 2 := by
          refine mul_le_mul (Nat.cast_le.2 (hK q)) ?_ (Finset.sum_nonneg fun _ _ => by
            positivity) (Nat.cast_nonneg _)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ => by positivity).trans_eq ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, mul_pow]
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ q, ‖A ψ q‖ ^ 2 ≤ ∑ q, K * ∑ p, ‖ψ p‖ ^ 2 * ‖A (EuclideanSpace.single p 1) q‖ ^ 2 :=
        Finset.sum_le_sum fun q _ => hq q
    _ = K * ∑ p, ‖A (EuclideanSpace.single p 1)‖ ^ 2 * ‖ψ p‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, mul_comm]

/-- Pythagoras for complex numbers with pairwise disjoint supports. -/
theorem del_norm_sq_sum_of_disjoint {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = 0 ∨ c j = 0) :
    ‖∑ i ∈ s, c i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  by_cases hc : ∃ i ∈ s, c i ≠ 0
  · obtain ⟨i, hi, hci⟩ := hc
    have hz : ∀ j ∈ s, j ≠ i → c j = 0 := fun j hj hji =>
      (h i hi j hj (Ne.symm hji)).resolve_left hci
    rw [Finset.sum_eq_single_of_mem i hi hz, Finset.sum_eq_single_of_mem i hi
      fun j hj hji => by rw [hz j hj hji, norm_zero, sq, zero_mul]]
  · have hc' : ∀ i ∈ s, c i = 0 := fun i hi => by_contra fun h' => hc ⟨i, hi, h'⟩
    rw [Finset.sum_eq_zero hc', Finset.sum_eq_zero fun i hi => by rw [hc' i hi, norm_zero, sq,
      zero_mul], norm_zero, sq, zero_mul]

/-- Weighted Pythagoras for vectors with pairwise disjoint supports. -/
theorem del_sum_weight_sum_of_disjoint {ι Y : Type*} [Fintype Y] (s : Finset ι)
    (v : ι → EuclideanSpace ℂ Y) (w : Y → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y, v i y = 0 ∨ v j y = 0) :
    ∑ y, w y * ‖(∑ i ∈ s, v i) y‖ ^ 2 = ∑ i ∈ s, ∑ y, w y * ‖v i y‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply,
    del_norm_sq_sum_of_disjoint s _ fun i hi j hj hij => h i hi j hj hij y]

/-- Pythagoras for vectors with pairwise disjoint supports. -/
theorem del_norm_sq_sum_vec_of_disjoint {ι Y : Type*} [Fintype Y] (s : Finset ι)
    (v : ι → EuclideanSpace ℂ Y)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y, v i y = 0 ∨ v j y = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 := del_sum_weight_sum_of_disjoint s v (fun _ => 1) h
  simp only [one_mul] at h1
  rw [EuclideanSpace.norm_sq_eq, h1]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq _).symm

/-! ### Views of an edge register -/

/-- The database `D` with the record at the point `e` of the view `inv` of edge register `b`
erased. -/
def delEraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) : DbReg (regSize n ℓ) :=
  Function.update D (some b)
    (if inv then (((D (some b)).inverse).erase e).inverse else (D (some b)).erase e)

theorem del_setView_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) : setView D b inv e f none = D none := by
  simp [setView]

theorem del_eraseView_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) : delEraseView D b inv e none = D none := by
  simp [delEraseView]

theorem del_regView_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e f : Fin (regSize n ℓ (some b))) :
    regView (setView D b inv e f) b inv = (regView D b inv).set e f := by
  cases inv <;> simp [regView, setView]

theorem del_regView_eraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    (e : Fin (regSize n ℓ (some b))) :
    regView (delEraseView D b inv e) b inv = (regView D b inv).erase e := by
  cases inv <;> simp [regView, delEraseView]

theorem del_regView_eraseView_of_ne (D : DbReg (regSize n ℓ)) {b b' : EdgeClass ℓ} (hb : b' ≠ b)
    (inv s : Bool) (e : Fin (regSize n ℓ (some b))) :
    regView (delEraseView D b inv e) b' s = regView D b' s := by
  have h : (some b' : Option (EdgeClass ℓ)) ≠ some b := fun h => hb (Option.some.inj h)
  cases s <;> simp [regView, delEraseView, Function.update_of_ne h]

/-- After erasing the record `e ↦ f`, the opposite view is undefined at `f`. -/
theorem del_regView_eraseView_not_lookup (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    {e f : Fin (regSize n ℓ (some b))} (h : (regView D b inv).lookup e = some f) :
    (regView (delEraseView D b inv e) b (!inv)).lookup f = none := by
  rw [Database.lookup_eq_none]
  intro hf
  obtain ⟨e', he'⟩ := (Database.mem_domain _ f).1 hf
  rw [Database.lookup_eq_some] at h
  cases inv
  · simp only [regView, delEraseView, Bool.not_false, ↓reduceIte, Function.update_self,
      Database.mem_inverse, Database.mem_erase, Bool.false_eq_true] at he' h
    exact he'.2 ((D (some b)).injective he'.1 h rfl)
  · simp only [regView, delEraseView, Bool.not_true, ↓reduceIte, Function.update_self,
      Database.mem_inverse, Database.mem_erase, Bool.false_eq_true] at he' h
    exact he'.2 ((D (some b)).functional he'.1 h rfl)

/-- Erasing a freshly set record gives back the database. -/
theorem del_eraseView_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    {e f : Fin (regSize n ℓ (some b))} (he : (regView D b inv).lookup e = none)
    (hf : f ∉ (regView D b inv).image) : delEraseView (setView D b inv e f) b inv e = D := by
  rw [Database.lookup_eq_none] at he
  funext j
  by_cases hj : j = some b
  · subst hj
    cases inv
    · simp only [regView, Bool.false_eq_true, ↓reduceIte] at he hf
      simp [delEraseView, setView, Database.erase_set_of_fresh _ _ _ he hf]
    · simp only [regView, ↓reduceIte] at he hf
      simp [delEraseView, setView, Database.erase_set_of_fresh _ _ _ he hf]
  · simp [delEraseView, setView, Function.update_of_ne hj]

/-- The total size grows by one when a fresh record is set. -/
theorem del_totalSize_setView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    {e f : Fin (regSize n ℓ (some b))} (he : (regView D b inv).lookup e = none)
    (hf : f ∉ (regView D b inv).image) : totalSize (setView D b inv e f) = totalSize D + 1 := by
  rw [Database.lookup_eq_none] at he
  have hsz : (setView D b inv e f (some b)).size = (D (some b)).size + 1 := by
    cases inv
    · simp only [regView, Bool.false_eq_true, ↓reduceIte] at he hf
      simp [setView, Database.set_size_of_fresh _ _ _ he hf]
    · simp only [regView, ↓reduceIte] at he hf
      simp [setView, Database.set_size_of_fresh _ _ _ he hf]
  unfold totalSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some b)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (some b)), hsz]
  have : ∑ x ∈ Finset.univ.erase (some b), (setView D b inv e f x).size =
      ∑ x ∈ Finset.univ.erase (some b), (D x).size :=
    Finset.sum_congr rfl fun j hj => by
      simp [setView, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  ring

/-- The edge query reads only the label register. -/
theorem del_edgeQ_congr {D D' : DbReg (regSize n ℓ)} (h : D none = D' none) (l : Label n)
    (α : Color) : edgeQ (ℓ := ℓ) D l α = edgeQ D' l α := by
  unfold edgeQ
  rw [labelInv_congr h]

/-! ### Recorded points -/

/-- **A recorded point** of `D`: it carries a label record, or an edge record at one of its
slots. -/
def DelRecPt (D : DbReg (regSize n ℓ)) (x : Pt n) : Prop :=
  (D none).lookup x ≠ none ∨ ∃ (β : Color) (b : EdgeClass ℓ) (s : Bool)
    (e : Fin (regSize n ℓ (some b))),
    slot (ℓ := ℓ) x β = some ⟨b, s, e⟩ ∧ (regView D b s).lookup e ≠ none

/-- The number of nonzero entries of a view is the size of its register. -/
private theorem del_card_lookup_ne_none (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ)
    (s : Bool) :
    (Finset.univ.filter fun e : Fin (regSize n ℓ (some b)) =>
      (regView D b s).lookup e ≠ none).card = (D (some b)).size := by
  have : (Finset.univ.filter fun e : Fin (regSize n ℓ (some b)) =>
      (regView D b s).lookup e ≠ none) = (regView D b s).domain := by
    ext e
    simp
  rw [this]
  cases s
  · rfl
  · exact Database.inverse_size _

/-- **A database has at most `2 |D|` recorded points.** -/
theorem card_delRecPt_le (D : DbReg (regSize n ℓ)) :
    (Finset.univ.filter (DelRecPt (ℓ := ℓ) D)).card ≤ 2 * totalSize D := by
  set S : (b : EdgeClass ℓ) → Finset (Bool × Fin (regSize n ℓ (some b))) := fun b =>
    Finset.univ.filter fun p => (regView D b p.1).lookup p.2 ≠ none
  set T := Finset.univ.sigma S
  set L := Finset.univ.filter fun x : Pt n => (D none).lookup x ≠ none
  set E := T.biUnion fun τ => Finset.univ.filter fun x : Pt n => ∃ β, slot (ℓ := ℓ) x β = some τ
  have h1 : Finset.univ.filter (DelRecPt (ℓ := ℓ) D) ⊆ L ∪ E := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DelRecPt] at hx
    rcases hx with hx | ⟨β, b, s, e, hs, he⟩
    · exact Finset.mem_union_left _ (by simpa [L] using hx)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨b, s, e⟩, ?_, ?_⟩)
      · simpa [T, S] using he
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨β, hs⟩
  have hL : L.card = (D none).size := by
    have : L = (D none).domain := by ext x; simp [L]
    rw [this]
    rfl
  have hE : E.card ≤ T.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ τ ∈ T, (Finset.univ.filter fun x : Pt n => ∃ β, slot (ℓ := ℓ) x β = some τ).card
        ≤ ∑ _τ ∈ T, 1 := Finset.sum_le_sum fun τ _ => by
          refine Finset.card_le_one.2 fun x hx y hy => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          obtain ⟨β, hx⟩ := hx
          obtain ⟨β', hy⟩ := hy
          obtain ⟨b, s, e⟩ := τ
          exact (slot_inj hx hy).1
      _ = T.card := by simp
  have hT : T.card = 2 * ∑ b, (D (some b)).size := by
    rw [Finset.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : S b = (({false} : Finset Bool) ×ˢ (Finset.univ.filter fun e =>
        (regView D b false).lookup e ≠ none)) ∪ (({true} : Finset Bool) ×ˢ
        (Finset.univ.filter fun e => (regView D b true).lookup e ≠ none)) := by
      ext ⟨s, e⟩
      cases s <;> simp [S]
    rw [this, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
      del_card_lookup_ne_none, del_card_lookup_ne_none]
    · simp only [Finset.card_singleton, one_mul]
      ring
    · rw [Finset.disjoint_left]
      rintro ⟨s, e⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by simp)
  have htot : totalSize D = (D none).size + ∑ b, (D (some b)).size := by
    unfold totalSize
    rw [Fintype.sum_option]
  calc (Finset.univ.filter (DelRecPt (ℓ := ℓ) D)).card ≤ (L ∪ E).card := Finset.card_le_card h1
    _ ≤ L.card + E.card := Finset.card_union_le _ _
    _ ≤ (D none).size + 2 * ∑ b, (D (some b)).size := by rw [hL, ← hT]; omega
    _ ≤ 2 * totalSize D := by rw [htot]; omega

/-! ### The two deletion cases -/

/-- The queried record of `(l, α)` is present in `D` and its far endpoint `y` stays recorded after
the deletion of that record (Case 1 of the deletion estimate). -/
def DelKeepAt (l : Label n) (α : Color) (D : DbReg (regSize n ℓ)) (y : Pt n) : Prop :=
  ∃ (b : EdgeClass ℓ) (inv : Bool) (e f : Fin (regSize n ℓ (some b))),
    edgeQ D l α = some ⟨some b, inv, e⟩ ∧ (regView D b inv).lookup e = some f ∧
      slot (ℓ := ℓ) y α = some ⟨b, !inv, f⟩ ∧ DelRecPt (delEraseView D b inv e) y

/-- **Case 1 of the deletion estimate**: the queried record is present and its far endpoint stays
recorded after its deletion. Its negation (with the record present) is Case 2: the far endpoint
is an unlabelled leaf, removed by `J†`. -/
def DelKeep (l : Label n) (α : Color) (D : DbReg (regSize n ℓ)) : Prop :=
  ∃ y, DelKeepAt (ℓ := ℓ) l α D y

/-- Injectivity of the instruction data. -/
theorem del_instr_inj {b b' : EdgeClass ℓ} {inv inv' : Bool} {e : Fin (regSize n ℓ (some b))}
    {e' : Fin (regSize n ℓ (some b'))}
    (h : (some ⟨some b', inv', e'⟩ : Instr (regSize n ℓ)) = some ⟨some b, inv, e⟩) :
    ∃ hb : b' = b, inv' = inv ∧ hb ▸ e' = e := by
  simp only [Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  exact ⟨rfl, h2⟩

/-- The extension of a deletion basis state with the far endpoint `y` kept: `y` is the endpoint
of the new record and is recorded in the base. -/
theorem del_delKeepAt_setView {D : DbReg (regSize n ℓ)} {l : Label n} {α : Color}
    {b : EdgeClass ℓ} {inv : Bool} {e f : Fin (regSize n ℓ (some b))}
    (hE : edgeQ D l α = some ⟨some b, inv, e⟩) (he : (regView D b inv).lookup e = none)
    (hf : f ∉ (regView D b inv).image) {y : Pt n}
    (h : DelKeepAt (ℓ := ℓ) l α (setView D b inv e f) y) :
    slot (ℓ := ℓ) y α = some ⟨b, !inv, f⟩ ∧ DelRecPt D y := by
  obtain ⟨b', inv', e', f', hE', hl', hs', hr'⟩ := h
  rw [del_edgeQ_congr (del_setView_none D b inv e f), hE] at hE'
  obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE'
  rw [del_regView_setView, Database.lookup_eq_some, Database.mem_set] at hl'
  have hff : f' = f := by
    rcases hl' with ⟨-, h⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd rfl h
  subst hff
  rw [del_eraseView_setView D b inv he hf] at hr'
  exact ⟨hs', hr'⟩

omit [Fintype W] in
/-- **The nonzero entries of `J`**: `⟨x', D'|J|x, D⟩ ≠ 0` only for `x' = x` and `D'` an extension of
`D` by the queried record with a free value. -/
theorem del_edgeJEntry_ne_zero {x' : QB n W} {D' : DbReg (regSize n ℓ)} {x : QB n W}
    {D : DbReg (regSize n ℓ)} {l : Label n} {α : Color} (hq : queryOf x = some (l, α))
    (h : edgeJEntry (n := n) (ℓ := ℓ) x' D' x D ≠ 0) :
    ∃ (b : EdgeClass ℓ) (inv : Bool) (e f : Fin (regSize n ℓ (some b))),
      edgeQ D l α = some ⟨some b, inv, e⟩ ∧ x' = x ∧ (regView D b inv).lookup e = none ∧
        f ∉ (regView D b inv).image ∧ D' = setView D b inv e f := by
  unfold edgeJEntry at h
  rw [hq] at h
  dsimp only at h
  rcases hE : edgeQ D l α with _ | ⟨_ | b, inv, e⟩
  · rw [hE] at h
    exact absurd rfl h
  · rw [hE] at h
    exact absurd rfl h
  · rw [hE] at h
    dsimp only at h
    split_ifs at h with hc
    · obtain ⟨hx, he, f, hf, hD⟩ := hc
      exact ⟨b, inv, e, f, rfl, hx, he, hf, hD⟩
    · exact absurd rfl h

/-- **The row count of `J†` in Case 1**: a basis state `q` receives contributions from at most
`2t` Case-1 databases with at most `t + 1` records (the far endpoint is one of the at most `2t`
recorded points of the base). -/
theorem del_card_row_le {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {t : ℕ} {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ DelKeep (ℓ := ℓ) l α p.2 ∧ totalSize p.2 ≤ t + 1) ψ)
    (q : QB n W × DbReg (regSize n ℓ)) :
    (Finset.univ.filter fun p => ψ p ≠ 0 ∧
      ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single p 1) q ≠ 0).card ≤
        2 * t := by
  set S := Finset.univ.filter fun p => ψ p ≠ 0 ∧
      ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single p 1) q ≠ 0
  have hS : ∀ p ∈ S, p.1 = x₀ ∧ DelKeep (ℓ := ℓ) l α p.2 ∧ totalSize p.2 ≤ t + 1 ∧
      ∃ (b : EdgeClass ℓ) (inv : Bool) (e f : Fin (regSize n ℓ (some b))),
        edgeQ q.2 l α = some ⟨some b, inv, e⟩ ∧ (regView q.2 b inv).lookup e = none ∧
          f ∉ (regView q.2 b inv).image ∧ p = (q.1, setView q.2 b inv e f) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hsp := not_not.1 (mt (hψ p) hp1)
    rw [del_edgeJ_adjoint_single_apply] at hp2
    have hpq : p.1 = q.1 := by
      by_contra hne
      exact hp2 (del_edgeJEntry_eq_zero_of_ne hne)
    obtain ⟨b, inv, e, f, hE, -, he, hf, hD⟩ :=
      del_edgeJEntry_ne_zero (hpq ▸ hsp.1 ▸ hq) hp2
    exact ⟨hsp.1, hsp.2.1, hsp.2.2, b, inv, e, f, hE, he, hf, Prod.ext hpq hD⟩
  rcases Finset.eq_empty_or_nonempty S with hSe | ⟨p₀, hp₀⟩
  · rw [hSe, Finset.card_empty]
    exact Nat.zero_le _
  set T := Finset.univ.filter (DelRecPt (ℓ := ℓ) q.2)
  have hsub : S ⊆ T.biUnion fun y => S.filter fun p => DelKeepAt (ℓ := ℓ) l α p.2 y := by
    intro p hp
    obtain ⟨-, ⟨y, hy⟩, -, b, inv, e, f, hE, he, hf, rfl⟩ := hS p hp
    refine Finset.mem_biUnion.2 ⟨y, ?_, Finset.mem_filter.2 ⟨hp, hy⟩⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (del_delKeepAt_setView hE he hf hy).2
  have hcard : S.card ≤ T.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ y ∈ T, (S.filter fun p => DelKeepAt (ℓ := ℓ) l α p.2 y).card ≤ ∑ _y ∈ T, 1 :=
          Finset.sum_le_sum fun y _ => by
            refine Finset.card_le_one.2 fun p hp p' hp' => ?_
            rw [Finset.mem_filter] at hp hp'
            obtain ⟨hpx, -, -, b, inv, e, f, hE, he, hf, rfl⟩ := hS p hp.1
            obtain ⟨hpx', -, -, b', inv', e', f', hE', he', hf', rfl⟩ := hS p' hp'.1
            rw [hE] at hE'
            obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE'.symm
            have h1 := (del_delKeepAt_setView hE he hf hp.2).1
            have h2 := (del_delKeepAt_setView hE he' hf' hp'.2).1
            have h3 := h1.symm.trans h2
            simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq,
              true_and] at h3
            rw [h3]
        _ = T.card := by simp
  obtain ⟨-, -, hsz, b, inv, e, f, -, he, hf, hp⟩ := hS p₀ hp₀
  have htot : totalSize q.2 + 1 ≤ t + 1 := by
    rw [← del_totalSize_setView q.2 b inv he hf, ← show p₀.2 = setView q.2 b inv e f by rw [hp]]
    exact hsz
  calc S.card ≤ T.card := hcard
    _ ≤ 2 * totalSize q.2 := card_delRecPt_le q.2
    _ ≤ 2 * t := by omega

/-! ### The queried edge at a database of a forest -/

section Structure

variable {m : ℕ}

/-- The edge query at a database of `H` for the label of the vertex `a`: the slot of `ϕ(a)`. -/
theorem del_edgeQ_of_isDbOf {H : AbsForest n m} {ϕ : Fin m → Pt n} {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) {a : Fin m} {p : Pt n} (ha : H.lab a = some p) (α : Color) :
    edgeQ I (labelOfPt p) α = (slot (ℓ := ℓ) (ϕ a) α).map fun s => ⟨some s.1, s.2.1, s.2.2⟩ := by
  unfold edgeQ labelInv
  rw [ptOfLabel?_labelOfPt]
  dsimp only
  rw [label_inverse_lookup_of_isDbOf hI ha]
  dsimp only [Option.map_some]
  exact edgeInstr_labelOfPt (ϕ a) α

/-- **The queried edge at a database of `H`**: if `H.lab a = some p` and `a` has the edge
`a —α— y`, then the query `(labelOfPt p, α)` finds that edge recorded, and Case 1 (`DelKeep`) holds
exactly when `y` has a label or another edge. -/
theorem del_shape_present {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {a y : Fin m} {p : Pt n} {α : Color}
    (ha : H.lab a = some p) (hay : H.nb a α = some y) :
    EdgePresent (labelOfPt p) α I ∧
      (DelKeep (ℓ := ℓ) (labelOfPt p) α I ↔ (H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none)) := by
  obtain ⟨b, s, e, e', hs, hs'⟩ := exists_slot_of_valid hϕ hay
  obtain ⟨f, hfs, hf⟩ := edge_lookup_of_isDbOf hϕ hI hs hay
  have hE : edgeQ I (labelOfPt p) α = some ⟨some b, s, e⟩ := by
    rw [del_edgeQ_of_isDbOf hI ha, hs]
    rfl
  refine ⟨⟨b, s, e, f, hE, hf⟩, ?_⟩
  -- the recorded points after the deletion
  have hrec : DelRecPt (delEraseView I b s e) (ϕ y) ↔
      (H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none) := by
    unfold DelRecPt
    rw [del_eraseView_none, label_lookup_of_isDbOf hϕ.2 hI y]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨β, b', s', e'', hs'', hl⟩
      have hβ : β ≠ α := by
        rintro rfl
        rw [hfs] at hs''
        simp only [Option.some.injEq, Sigma.mk.injEq] at hs''
        obtain ⟨rfl, h2⟩ := hs''
        simp only [heq_eq_eq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact hl (del_regView_eraseView_not_lookup I b s hf)
      have hbb : b' ≠ b := by
        rintro rfl
        exact hβ ((classColor_of_slot hs'').symm.trans (classColor_of_slot hs))
      rw [del_regView_eraseView_of_ne I hbb] at hl
      refine ⟨β, hβ, fun hn => hl ?_⟩
      exact edge_lookup_eq_none_of_isDbOf hϕ hI hs'' hn
    · rintro ⟨β, hβ, hn⟩
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨b', s', e'', e''', hs'', -⟩ := exists_slot_of_valid hϕ hw
      obtain ⟨f', -, hf'⟩ := edge_lookup_of_isDbOf hϕ hI hs'' hw
      have hbb : b' ≠ b := by
        rintro rfl
        exact hβ ((classColor_of_slot hs'').symm.trans (classColor_of_slot hs))
      refine ⟨β, b', s', e'', hs'', ?_⟩
      rw [del_regView_eraseView_of_ne I hbb, hf']
      exact Option.some_ne_none _
  constructor
  · rintro ⟨y', b', s', e₁, f₁, hE', hl', hs₁, hr⟩
    rw [hE] at hE'
    obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE'.symm
    rw [hf] at hl'
    obtain rfl := Option.some.inj hl'
    obtain ⟨rfl, -⟩ := slot_inj hs₁ hfs
    exact hrec.1 hr
  · intro h
    exact ⟨ϕ y, b, s, e, f, hE, hf, hfs, hrec.2 h⟩

/-- **The structure behind a present queried edge**: at a database of `H`, a present queried edge
`(l, α)` is an edge `a —α— y` of `H` at the vertex `a` labelled `l`. -/
theorem del_structure (hℓ : ℓ + 2 ≤ n) {H : AbsForest n m} {ϕ : Fin m → Pt n}
    (hϕ : Valid ℓ H ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {l : Label n} {α : Color}
    (hP : EdgePresent l α I) :
    ∃ a y p, l = labelOfPt p ∧ H.lab a = some p ∧ H.nb a α = some y := by
  obtain ⟨b, s, e, f, hE, hf⟩ := hP
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨p, rfl⟩
  · unfold edgeQ labelInv at hE
    rw [ptOfLabel?_zero] at hE
    dsimp only at hE
    rw [edgeInstr_zero hℓ] at hE
    exact absurd hE (by simp)
  · have hp : ∃ a, H.lab a = some p := by
      by_contra hne
      simp only [not_exists] at hne
      unfold edgeQ labelInv at hE
      rw [ptOfLabel?_succ] at hE
      dsimp only at hE
      rw [label_inverse_lookup_eq_none_of_isDbOf hI hne] at hE
      exact absurd hE (by simp)
    obtain ⟨a, ha⟩ := hp
    have hE' := hE
    rw [show p.succ = labelOfPt p from rfl, del_edgeQ_of_isDbOf hI ha] at hE'
    obtain ⟨σ, hσ, hσ'⟩ := Option.map_eq_some_iff.1 hE'
    obtain ⟨b', s', e'⟩ := σ
    simp only [Sigma.mk.injEq, Option.some.injEq] at hσ'
    obtain ⟨rfl, h2⟩ := hσ'
    simp only [heq_eq_eq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    cases hy : H.nb a α with
    | none =>
      rw [edge_lookup_eq_none_of_isDbOf hϕ hI hσ hy] at hf
      exact absurd hf (by simp)
    | some y => exact ⟨a, y, p, rfl, ha, hy⟩

end Structure

/-- Case 1 is the same for all valid assignments of a forest. -/
theorem del_delKeep_of_valid (hℓ : ℓ + 2 ≤ n) {m : ℕ} {H : AbsForest n m}
    {ϕ ψ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) (hψ : Valid ℓ H ψ) {I J : DbReg (regSize n ℓ)}
    (hI : IsDbOf H ϕ I) (hJ : IsDbOf H ψ J) {l : Label n} {α : Color}
    (h : DelKeep (ℓ := ℓ) l α I) : DelKeep (ℓ := ℓ) l α J := by
  obtain ⟨y', b, inv, e, f, hE, hf, hs, hr⟩ := h
  obtain ⟨a, y, p, rfl, ha, hay⟩ := del_structure hℓ hϕ hI ⟨b, inv, e, f, hE, hf⟩
  exact (del_shape_present hψ hJ ha hay).2.2 ((del_shape_present hϕ hI ha hay).2.1
    ⟨y', b, inv, e, f, hE, hf, hs, hr⟩)

/-- **Case 1 is constant on the support of a canonical good vector.** -/
theorem delKeep_const (hℓ : ℓ + 2 ≤ n) {B : Finset (Pt n)} {D : Desc n}
    {ϕ ψ : Fin D.m → Pt n} (hϕ : GoodAsg ℓ B D ϕ) (hψ : GoodAsg ℓ B D ψ)
    {I J : DbReg (regSize n ℓ)} (hI : IsDbOf D.H ϕ I) (hJ : IsDbOf D.H ψ J) (l : Label n)
    (α : Color) : DelKeep (ℓ := ℓ) l α I ↔ DelKeep (ℓ := ℓ) l α J :=
  ⟨del_delKeep_of_valid hℓ (valid_of_goodAsg hϕ) (valid_of_goodAsg hψ) hI hJ,
    del_delKeep_of_valid hℓ (valid_of_goodAsg hψ) (valid_of_goodAsg hϕ) hJ hI⟩

/-! ### Deleting a leaf -/

section DropLeaf

variable {m : ℕ}

/-- The neighbor map of `H` with the vertex `y` deleted, renumbered along `y.succAbove`. -/
def dropLeafNb (H : AbsForest n (m + 1)) (y : Fin (m + 1)) (u : Fin m) (β : Color) :
    Option (Fin m) :=
  (H.nb (y.succAbove u) β).bind fun v => finSuccEquiv' y v

theorem dropLeafNb_eq_some {H : AbsForest n (m + 1)} {y : Fin (m + 1)} {u v : Fin m}
    {β : Color} : dropLeafNb H y u β = some v ↔ H.nb (y.succAbove u) β = some (y.succAbove v) := by
  unfold dropLeafNb
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Option.bind_eq_some_iff.1 h
    have : w = y.succAbove v := by
      rw [← finSuccEquiv'_symm_some, ← hwv, Equiv.symm_apply_apply]
    rw [hw, this]
  · intro h
    rw [h, Option.bind_some, finSuccEquiv'_succAbove]

/-- **Deleting a vertex `y` whose neighbors are all labelled** (for example an unlabelled leaf
hanging from a labelled vertex) from a forest on `m + 1` vertices: the remaining vertices are
renumbered along `y.succAbove`, and the edges at `y` disappear. -/
def AbsForest.dropLeaf (H : AbsForest n (m + 1)) (y : Fin (m + 1))
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) : AbsForest n m where
  nb := dropLeafNb H y
  nb_symm u v β h := by
    rw [dropLeafNb_eq_some] at h ⊢
    exact H.nb_symm _ _ _ h
  nb_irrefl u β h := by
    rw [dropLeafNb_eq_some] at h
    exact H.nb_irrefl _ _ h
  nb_simple u v α β h1 h2 := by
    rw [dropLeafNb_eq_some] at h1 h2
    exact H.nb_simple _ _ _ _ h1 h2
  acyclic := by
    refine SimpleGraph.IsAcyclic.comap
      (G' := SimpleGraph.fromRel fun u v => ∃ α, H.nb u α = some v)
      ⟨y.succAbove, fun {u v} huv => ?_⟩ (Fin.succAbove_right_injective) H.acyclic
    simp only [SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨fun h => huv.1 (Fin.succAbove_right_injective h), ?_⟩
    rcases huv.2 with ⟨α, h⟩ | ⟨α, h⟩
    · exact Or.inl ⟨α, dropLeafNb_eq_some.1 h⟩
    · exact Or.inr ⟨α, dropLeafNb_eq_some.1 h⟩
  lab u := H.lab (y.succAbove u)
  lab_inj u v z h1 h2 := Fin.succAbove_right_injective (H.lab_inj _ _ z h1 h2)
  recorded u := by
    rcases H.recorded (y.succAbove u) with h | ⟨β, h⟩
    · exact Or.inl h
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
      by_cases hwy : w = y
      · subst hwy
        exact Or.inl (hy _ _ hw)
      · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hwy
        have hv : dropLeafNb H y u β = some v := dropLeafNb_eq_some.2 hw
        exact Or.inr ⟨β, by rw [hv]; exact Option.some_ne_none _⟩

theorem dropLeaf_nb_eq_some {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
    {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} {u v : Fin m} {β : Color} :
    (AbsForest.dropLeaf H y hy).nb u β = some v ↔ H.nb (y.succAbove u) β = some (y.succAbove v) :=
  dropLeafNb_eq_some

theorem dropLeaf_lab {H : AbsForest n (m + 1)} {y : Fin (m + 1)}
    {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (u : Fin m) :
    (AbsForest.dropLeaf H y hy).lab u = H.lab (y.succAbove u) := rfl

end DropLeaf

/-! ### Small facts -/

/-- `diagProj` does not increase norms. -/
theorem del_norm_diagProj_le {Y : Type*} [Fintype Y] (P : Y → Prop) (ψ : EuclideanSpace ℂ Y) :
    ‖diagProj P ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [diagProj_apply]
  split_ifs
  · exact le_rfl
  · simp

/-- `J†` commutes with the projection onto an algorithm basis state. -/
theorem del_edgeJ_adjoint_diagProj_fst (x₀ : QB n W)
    (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W)
        (diagProj (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) =
      diagProj (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀)
        (ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ) := by
  ext q
  rw [diagProj_apply, del_edgeJ_adjoint_apply, del_edgeJ_adjoint_apply]
  split_ifs with hq
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [diagProj_apply]
    split_ifs with hp
    · rfl
    · rw [del_edgeJEntry_eq_zero_of_ne (fun h => hp (h.trans hq)), zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [diagProj_apply]
    split_ifs with hp
    · rw [del_edgeJEntry_eq_zero_of_ne (fun h => hq (h.symm.trans hp)), zero_mul]
    · rw [mul_zero]

/-- A projection keeps the support and adds its predicate. -/
theorem del_supportedOn_diagProj {Y : Type*} [Fintype Y] {Q : Y → Prop} (P : Y → Prop)
    {ψ : EuclideanSpace ℂ Y} (hψ : SupportedOn Q ψ) :
    SupportedOn (fun p => Q p ∧ P p) (diagProj P ψ) := by
  intro p hp
  rw [diagProj_apply]
  by_cases h : P p
  · simp only [h, ite_true]
    exact hψ p fun hQ => hp ⟨hQ, h⟩
  · simp only [h, ite_false]

/-- The projection onto the complement of the support vanishes. -/
theorem del_diagProj_not_eq_zero {Y : Type*} [Fintype Y] {Q : Y → Prop}
    {ψ : EuclideanSpace ℂ Y} (hψ : SupportedOn Q ψ) : diagProj (fun p => ¬ Q p) ψ = 0 := by
  ext p
  rw [diagProj_apply, PiLp.zero_apply]
  by_cases h : Q p
  · simp [h]
  · simp [h, hψ p h]

/-- From a bound on squares to a bound on the numbers. -/
theorem del_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-! ### Deleting an edge; `dbMap` facts -/

section DropEdge

variable {m : ℕ}

/-- The neighbor map of `H` with the edge of color `α` at `a` removed. -/
def dropEdgeNb (H : AbsForest n m) (a : Fin m) (α : Color) (u : Fin m) (β : Color) :
    Option (Fin m) :=
  if β = α ∧ (u = a ∨ H.nb a α = some u) then none else H.nb u β

theorem dropEdgeNb_eq_some {H : AbsForest n m} {a : Fin m} {α : Color} {u v : Fin m}
    {β : Color} : dropEdgeNb H a α u β = some v ↔
      H.nb u β = some v ∧ ¬ (β = α ∧ (u = a ∨ H.nb a α = some u)) := by
  unfold dropEdgeNb
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Deleting the edge of color `α` at `a`** from a forest (the vertices are kept; both endpoints
must stay recorded). -/
def AbsForest.dropEdge (H : AbsForest n m) (a : Fin m) (α : Color)
    (ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none)
    (hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none) :
    AbsForest n m where
  nb := dropEdgeNb H a α
  nb_symm u v β h := by
    rw [dropEdgeNb_eq_some] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨H.nb_symm _ _ _ h1, fun ⟨hβ, hv⟩ => h2 ⟨hβ, ?_⟩⟩
    subst hβ
    rcases hv with rfl | hv
    · exact Or.inr (H.nb_symm _ _ _ h1)
    · have h3 := H.nb_symm _ _ _ h1
      have h4 := H.nb_symm _ _ _ hv
      rw [h3] at h4
      exact Or.inl (Option.some.inj h4)
  nb_irrefl u β h := by
    rw [dropEdgeNb_eq_some] at h
    exact H.nb_irrefl _ _ h.1
  nb_simple u v α' β h1 h2 := by
    rw [dropEdgeNb_eq_some] at h1 h2
    exact H.nb_simple _ _ _ _ h1.1 h2.1
  acyclic := by
    refine SimpleGraph.IsAcyclic.anti (fun u v huv => ?_) H.acyclic
    simp only [SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with ⟨β, h⟩ | ⟨β, h⟩
    · exact Or.inl ⟨β, (dropEdgeNb_eq_some.1 h).1⟩
    · exact Or.inr ⟨β, (dropEdgeNb_eq_some.1 h).1⟩
  lab := H.lab
  lab_inj := H.lab_inj
  recorded u := by
    rcases H.recorded u with h | ⟨β, h⟩
    · exact Or.inl h
    · by_cases hr : β = α ∧ (u = a ∨ H.nb a α = some u)
      · obtain ⟨rfl, hu⟩ := hr
        have hu' : H.lab u ≠ none ∨ ∃ β', β' ≠ β ∧ H.nb u β' ≠ none := by
          rcases hu with rfl | hu
          · exact ha
          · exact hy u hu
        rcases hu' with hu' | ⟨β', hβ', hne⟩
        · exact Or.inl hu'
        · refine Or.inr ⟨β', ?_⟩
          unfold dropEdgeNb
          split_ifs with h'
          · exact absurd h'.1 hβ'
          · exact hne
      · refine Or.inr ⟨β, ?_⟩
        unfold dropEdgeNb
        split_ifs
        exact h

theorem dropEdge_nb {H : AbsForest n m} {a : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none} :
    (AbsForest.dropEdge H a α ha hy).nb = dropEdgeNb H a α := rfl

theorem dropEdge_lab {H : AbsForest n m} {a : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none} :
    (AbsForest.dropEdge H a α ha hy).lab = H.lab := rfl

/-- The edges of `H` are those of `H` minus the edge `a —α— y`, and that edge. -/
theorem dropEdge_edges {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) :
    H.edges = insert (if a < y then (a, α, y) else (y, α, a))
        (AbsForest.dropEdge H a α ha hy).edges ∧
      (if a < y then (a, α, y) else (y, α, a)) ∉ (AbsForest.dropEdge H a α ha hy).edges := by
  have hya := H.nb_symm _ _ _ hay
  have hne : a ≠ y := fun h => H.nb_irrefl a α (h ▸ hay)
  simp only [AbsForest.edges, dropEdge_nb, dropEdgeNb_eq_some]
  constructor
  · ext ⟨u, β, v⟩
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huv, hlt⟩
      by_cases hr : β = α ∧ (u = a ∨ H.nb a α = some u)
      · left
        obtain ⟨rfl, hu⟩ := hr
        rcases hu with rfl | hu
        · rw [hay] at huv
          obtain rfl := Option.some.inj huv
          simp [hlt]
        · rw [hay] at hu
          obtain rfl := Option.some.inj hu
          rw [hya] at huv
          obtain rfl := Option.some.inj huv
          simp [not_lt.2 hlt.le]
      · exact Or.inr ⟨⟨huv, hr⟩, hlt⟩
    · rintro (h | ⟨⟨huv, -⟩, hlt⟩)
      · split_ifs at h with hlt
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hay, hlt⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hya, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩
      · exact ⟨huv, hlt⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hlt
    · rintro ⟨⟨-, h⟩, -⟩
      exact h ⟨rfl, Or.inl rfl⟩
    · rintro ⟨⟨-, h⟩, -⟩
      exact h ⟨rfl, Or.inr hay⟩

/-- Deleting an edge removes one record. -/
theorem records_dropEdge {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) :
    (AbsForest.dropEdge H a α ha hy).records + 1 = H.records := by
  obtain ⟨h1, h2⟩ := dropEdge_edges (ha := ha) (hy := hy) hay
  unfold AbsForest.records AbsForest.numEdges AbsForest.numLabels
  rw [h1, Finset.card_insert_of_notMem h2, dropEdge_lab]
  ring

/-- **The reference weight of `H` is that of `H` minus the edge `a —α— y`, times the kernel of
that edge.** -/
theorem refWeight_dropEdge {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) (ϕ : Fin m → Pt n) :
    refWeight ℓ H ϕ =
      refWeight ℓ (AbsForest.dropEdge H a α ha hy) ϕ * kappa ℓ α (ϕ a) (ϕ y) := by
  obtain ⟨h1, h2⟩ := dropEdge_edges (ha := ha) (hy := hy) hay
  unfold refWeight
  rw [h1, Finset.prod_insert h2, mul_comm]
  congr 1
  split_ifs
  · rfl
  · exact kappa_symm _ _ _

end DropEdge

/-- `V_bd` is an admissible boundary set. -/
theorem del_isBdSet_bdPts (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) : IsBdSet n ℓ (bdPts n ℓ) := by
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

section DbMap

variable {m : ℕ} {X : Type} [Fintype X]

/-- `dbMap` reads only valid, hence injective, assignments. -/
theorem del_dbMap_injProj (H : AbsForest n m) (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    dbMap ℓ H X (injProj n m X ζ) = dbMap ℓ H X ζ := by
  ext ⟨x, I⟩
  rw [dbMap_apply_eq_sum, dbMap_apply_eq_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs with h
  · rw [injProj, diagProj_apply]
    exact ite_eq_left h.1.2
  · rfl

/-- `dbMap` is supported on the databases of the forest. -/
theorem del_dbMap_supportedOn (H : AbsForest n m) (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    SupportedOn (fun q : X × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) (dbMap ℓ H X ζ) := by
  rintro ⟨x, I⟩ hI
  rw [dbMap_apply_eq_sum]
  refine Finset.sum_eq_zero fun ϕ _ => ?_
  rw [ite_eq_right fun h => hI ⟨ϕ, h.1, h.2⟩]

/-- Restricting the algorithm register before or after `dbMap`. -/
theorem del_dbMap_restrict (H : AbsForest n m) (x₀ : X)
    (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) :
    diagProj (fun q : X × DbReg (regSize n ℓ) => q.1 = x₀) (dbMap ℓ H X ζ) =
      dbMap ℓ H X (diagProj (fun q : (Fin m → Pt n) × X => q.2 = x₀) ζ) := by
  ext ⟨x, I⟩
  rw [diagProj_apply, dbMap_apply_eq_sum, dbMap_apply_eq_sum]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun ϕ _ => ?_
    rw [diagProj_apply, ite_eq_left hx]
  · refine (Finset.sum_eq_zero fun ϕ _ => ?_).symm
    rw [diagProj_apply, ite_eq_right hx, ite_self]

/-- The conditional distribution vanishes off its boundary pattern. -/
theorem del_condDist_eq_zero {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {ϕ : Fin m → Pt n} (h : bdSet B ϕ ≠ F) : condDist ℓ H B F ϕ = 0 := by
  unfold condDist
  rw [ite_eq_right h, zero_div]

theorem del_condDist_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  have hw : ∀ ψ, 0 ≤ refWeight ℓ H ψ := fun ψ =>
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  unfold condDist
  refine div_nonneg (by split_ifs <;> simp [hw]) (Finset.sum_nonneg fun ψ _ => ?_)
  split_ifs <;> simp [hw]

end DbMap

/-- Setting back an erased record. -/
theorem del_setView_eraseView (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (inv : Bool)
    {e f : Fin (regSize n ℓ (some b))} (h : (regView D b inv).lookup e = some f) :
    setView (delEraseView D b inv e) b inv e f = D := by
  rw [Database.lookup_eq_some] at h
  funext j
  by_cases hj : j = some b
  · subst hj
    cases inv
    · simp only [regView, Bool.false_eq_true, ↓reduceIte] at h
      simp [delEraseView, setView, Database.set_erase_of_mem _ _ _ h]
    · simp only [regView, ↓reduceIte] at h
      simp [delEraseView, setView, Database.set_erase_of_mem _ _ _ h]
  · simp [delEraseView, setView, Function.update_of_ne hj]

/-- **`J†` on a basis state with the queried record present** deletes the record, with the
amplitude `|E_b|^{-1/2}`. -/
theorem del_edgeJ_adjoint_single_of_present {x : QB n W} {l : Label n} {α : Color}
    (hq : queryOf x = some (l, α)) {D' : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {inv : Bool}
    {e f : Fin (regSize n ℓ (some b))} (hE : edgeQ D' l α = some ⟨some b, inv, e⟩)
    (hf : (regView D' b inv).lookup e = some f) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single (x, D') 1) =
      EuclideanSpace.single (x, delEraseView D' b inv e)
        ((((Real.sqrt ((edgeSet n ℓ b).card : ℝ))⁻¹ : ℝ) : ℂ)) := by
  have hE' : edgeQ (delEraseView D' b inv e) l α = some ⟨some b, inv, e⟩ := by
    rw [del_edgeQ_congr (del_eraseView_none D' b inv e), hE]
  have he : (regView (delEraseView D' b inv e) b inv).lookup e = none := by
    rw [del_regView_eraseView, Database.lookup_eq_none]
    exact Database.erase_undefined _ _
  have hfr : f ∉ (regView (delEraseView D' b inv e) b inv).image := by
    rw [del_regView_eraseView]
    exact Database.erased_value_fresh _ _ _ ((Database.lookup_eq_some _ _ _).1 hf)
  ext q
  rw [del_edgeJ_adjoint_single_apply, PiLp.single_apply]
  split_ifs with hq'
  · subst hq'
    unfold edgeJEntry
    rw [hq]
    dsimp only
    rw [hE']
    dsimp only
    exact ite_eq_left ⟨rfl, he, f, hfr, (del_setView_eraseView D' b inv hf).symm⟩
  · by_contra hne
    have hx : x = q.1 := by
      by_contra h'
      exact hne (del_edgeJEntry_eq_zero_of_ne h')
    obtain ⟨b', inv', e', f', hE'', -, he', hf', hD⟩ :=
      del_edgeJEntry_ne_zero (hx ▸ hq) hne
    change D' = setView q.2 b' inv' e' f' at hD
    rw [hD, del_edgeQ_congr (del_setView_none _ _ _ _ _)] at hE
    rw [hE''] at hE
    obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE
    exact hq' (Prod.ext hx.symm (by rw [hD, del_eraseView_setView _ _ _ he' hf']))

/-- `‖J† |x, D'⟩‖² = 1/|E_b|` when the queried record of class `b` is present. -/
theorem del_norm_edgeJ_adjoint_single_sq {x : QB n W} {l : Label n} {α : Color}
    (hq : queryOf x = some (l, α)) {D' : DbReg (regSize n ℓ)} {b : EdgeClass ℓ} {inv : Bool}
    {e f : Fin (regSize n ℓ (some b))} (hE : edgeQ D' l α = some ⟨some b, inv, e⟩)
    (hf : (regView D' b inv).lookup e = some f) :
    ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single (x, D') 1)‖ ^ 2 =
      ((edgeSet n ℓ b).card : ℝ)⁻¹ := by
  rw [del_edgeJ_adjoint_single_of_present hq hE hf, PiLp.norm_single, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-! From worker DELA. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- The edges of `H` are those of `H` minus the edge `a —α— y`, and that edge. -/
private theorem dela_nb_iff {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) (u v : Fin m) (β : Color) :
    H.nb u β = some v ↔ (AbsForest.dropEdge H a α ha hy).nb u β = some v ∨
      (β = α ∧ ((u = a ∧ v = y) ∨ (u = y ∧ v = a))) := by
  rw [dropEdge_nb, dropEdgeNb_eq_some]
  constructor
  · intro h
    by_cases hr : β = α ∧ (u = a ∨ H.nb a α = some u)
    · obtain ⟨rfl, hu⟩ := hr
      refine Or.inr ⟨rfl, ?_⟩
      rcases hu with rfl | hu
      · rw [hay] at h
        exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · rw [hay] at hu
        obtain rfl := Option.some.inj hu
        rw [H.nb_symm _ _ _ hay] at h
        exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · exact Or.inl ⟨h, hr⟩
  · rintro (h | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact h.1
    · exact hay
    · exact H.nb_symm _ _ _ hay

/-- Equal slots of one class have equal sides and points. -/
private theorem dela_slot_eq {b : EdgeClass ℓ} {s s' : Bool} {e e' : Fin (regSize n ℓ (some b))}
    (h : (some ⟨b, s, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) =
      some ⟨b, s', e'⟩) : s = s' ∧ e = e' := by
  simpa using h

/-- Equal slots have equal classes. -/
private theorem dela_slot_class_eq {b b' : EdgeClass ℓ} {s s' : Bool}
    {e : Fin (regSize n ℓ (some b))} {e' : Fin (regSize n ℓ (some b'))}
    (h : (some ⟨b, s, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) =
      some ⟨b', s', e'⟩) : b = b' := by
  injection h with h
  exact (Sigma.mk.inj_iff.mp h).1

/-- The edge records of `H` are those of `H` minus the edge `a —α— y`, and the record of that
edge. -/
private theorem dela_mem_edgeRecs_iff {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) (ϕ : Fin m → Pt n) (c : EdgeClass ℓ)
    (f₁ f₂ : Fin (regSize n ℓ (some c))) :
    (f₁, f₂) ∈ edgeRecs H ϕ c ↔ (f₁, f₂) ∈ edgeRecs (AbsForest.dropEdge H a α ha hy) ϕ c ∨
      ∃ u v, ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) ∧
        slot (ℓ := ℓ) (ϕ u) α = some ⟨c, false, f₁⟩ ∧
          slot (ℓ := ℓ) (ϕ v) α = some ⟨c, true, f₂⟩ := by
  rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
  constructor
  · rintro ⟨u, v, β, huv, hu, hv⟩
    rcases (dela_nb_iff (ha := ha) (hy := hy) hay u v β).1 huv with h | ⟨rfl, huv'⟩
    · exact Or.inl ⟨u, v, β, h, hu, hv⟩
    · exact Or.inr ⟨u, v, huv', hu, hv⟩
  · rintro (⟨u, v, β, h, hu, hv⟩ | ⟨u, v, huv, hu, hv⟩)
    · exact ⟨u, v, β, (dela_nb_iff (ha := ha) (hy := hy) hay u v β).2 (Or.inl h), hu, hv⟩
    · exact ⟨u, v, α, (dela_nb_iff (ha := ha) (hy := hy) hay u v α).2 (Or.inr ⟨rfl, huv⟩),
        hu, hv⟩

/-- Setting a fresh record `e ↦ f` in the view `s` adds `(e, f)` (tail view) or `(f, e)` (head
view) to the edge register. -/
private theorem dela_mem_setView_edges (D : DbReg (regSize n ℓ)) (b : EdgeClass ℓ) (s : Bool)
    {e f : Fin (regSize n ℓ (some b))} (he : (regView D b s).lookup e = none)
    (hf : f ∉ (regView D b s).image) (f₁ f₂ : Fin (regSize n ℓ (some b))) :
    (f₁, f₂) ∈ (setView D b s e f (some b)).edges ↔
      (if s then f₂ = e ∧ f₁ = f else f₁ = e ∧ f₂ = f) ∨ (f₁, f₂) ∈ (D (some b)).edges := by
  rw [Database.lookup_eq_none] at he
  cases s
  · simp only [regView, Bool.false_eq_true, ↓reduceIte] at he hf
    simp [setView, Database.set_edges_of_fresh _ _ _ he hf]
  · simp only [regView, ↓reduceIte] at he hf
    simp [setView, Database.set_edges_of_fresh _ _ _ he hf]

/-- **The database of `H` is that of `H⁻ = H − ay` with the record of `ay` set.** -/
private theorem dela_isDbOf_setView {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) {ϕ : Fin m → Pt n} {b : EdgeClass ℓ} {s : Bool}
    {e e' : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) (ϕ a) α = some ⟨b, s, e⟩)
    (hs' : slot (ℓ := ℓ) (ϕ y) α = some ⟨b, !s, e'⟩) {I : DbReg (regSize n ℓ)}
    (hI : IsDbOf (AbsForest.dropEdge H a α ha hy) ϕ I) (he : (regView I b s).lookup e = none)
    (hf : e' ∉ (regView I b s).image) : IsDbOf H ϕ (setView I b s e e') := by
  refine ⟨?_, fun c => ?_⟩
  · rw [del_setView_none]
    exact hI.1
  · by_cases hc : c = b
    · subst hc
      ext ⟨f₁, f₂⟩
      rw [dela_mem_setView_edges I c s he hf, hI.2 c,
        dela_mem_edgeRecs_iff (ha := ha) (hy := hy) hay]
      have hX : (∃ u v, ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) ∧
          slot (ℓ := ℓ) (ϕ u) α = some ⟨c, false, f₁⟩ ∧
            slot (ℓ := ℓ) (ϕ v) α = some ⟨c, true, f₂⟩) ↔
          (if s then f₂ = e ∧ f₁ = e' else f₁ = e ∧ f₂ = e') := by
        cases s
        · simp only [Bool.not_false] at hs'
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hu, hv⟩
            · rw [hs] at hu
              rw [hs'] at hv
              exact ⟨(dela_slot_eq hu).2.symm, (dela_slot_eq hv).2.symm⟩
            · rw [hs'] at hu
              exact absurd (dela_slot_eq hu).1 (by decide)
          · rintro ⟨rfl, rfl⟩
            exact ⟨a, y, Or.inl ⟨rfl, rfl⟩, hs, hs'⟩
        · simp only [Bool.not_true] at hs'
          simp only [↓reduceIte]
          constructor
          · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hu, hv⟩
            · rw [hs] at hu
              exact absurd (dela_slot_eq hu).1 (by decide)
            · rw [hs'] at hu
              rw [hs] at hv
              exact ⟨(dela_slot_eq hv).2.symm, (dela_slot_eq hu).2.symm⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨y, a, Or.inr ⟨rfl, rfl⟩, hs', hs⟩
      rw [hX, or_comm]
    · have hc' : (some c : Option (EdgeClass ℓ)) ≠ some b := fun h => hc (Option.some.inj h)
      ext ⟨f₁, f₂⟩
      rw [show setView I b s e e' (some c) = I (some c) from Function.update_of_ne hc' _ _,
        hI.2 c, dela_mem_edgeRecs_iff (ha := ha) (hy := hy) hay]
      refine (or_iff_left ?_).symm
      rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hu, hv⟩
      · rw [hs] at hu
        exact hc (dela_slot_class_eq hu).symm
      · rw [hs] at hv
        exact hc (dela_slot_class_eq hv).symm

/-- `ϕ` is valid for `H` iff it is valid for `H⁻ = H − ay` and `κ(ϕ a, ϕ y) ≠ 0`. -/
private theorem dela_valid_iff {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy : ∀ y, H.nb a α = some y → H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none}
    (hay : H.nb a α = some y) (ϕ : Fin m → Pt n) :
    Valid ℓ H ϕ ↔
      Valid ℓ (AbsForest.dropEdge H a α ha hy) ϕ ∧ kappa ℓ α (ϕ a) (ϕ y) ≠ 0 := by
  unfold Valid
  rw [refWeight_dropEdge (ha := ha) (hy := hy) hay ϕ]
  have h1 : 0 ≤ refWeight ℓ (AbsForest.dropEdge H a α ha hy) ϕ :=
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  have h2 := kappa_nonneg (ℓ := ℓ) α (ϕ a) (ϕ y)
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨⟨lt_of_le_of_ne h1 fun h0 => ?_, hi⟩, fun h0 => ?_⟩
    · rw [← h0, zero_mul] at h
      exact lt_irrefl _ h
    · rw [h0, mul_zero] at h
      exact lt_irrefl _ h
  · rintro ⟨⟨h, hi⟩, hk⟩
    exact ⟨mul_pos h (lt_of_le_of_ne h2 (Ne.symm hk)), hi⟩

omit [Fintype W] in
/-- **The entry of `J` in Case 1**: `⟨x₀, I^H_ϕ | J | x₀, I⟩ = [I = I^{H⁻}_ϕ] √κ(ϕ a, ϕ y)`. -/
private theorem dela_edgeJEntry_keep {x₀ : QB n W} {α : Color} {m : ℕ} {H : AbsForest n m}
    {a y : Fin m} {p : Pt n} (hq : queryOf x₀ = some (labelOfPt p, α)) (ha : H.lab a = some p)
    (hay : H.nb a α = some y) {ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none}
    {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ) {D' : DbReg (regSize n ℓ)} (hD' : IsDbOf H ϕ D')
    (I : DbReg (regSize n ℓ)) :
    edgeJEntry (n := n) (ℓ := ℓ) x₀ D' x₀ I =
      if IsDbOf (AbsForest.dropEdge H a α ha' hy') ϕ I then
        ((Real.sqrt (kappa ℓ α (ϕ a) (ϕ y)) : ℝ) : ℂ) else 0 := by
  set H' := AbsForest.dropEdge H a α ha' hy' with hH'
  have hv' : Valid ℓ H' ϕ := ((dela_valid_iff hay ϕ).1 hϕ).1
  obtain ⟨b, s, e, e', hs, hs'⟩ := exists_slot_of_valid hϕ hay
  obtain ⟨I', hI'⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := H') hϕ.2
  have hna : H'.nb a α = none := by
    rw [hH', dropEdge_nb]
    unfold dropEdgeNb
    exact ite_eq_left ⟨rfl, Or.inl rfl⟩
  have hny : H'.nb y α = none := by
    rw [hH', dropEdge_nb]
    unfold dropEdgeNb
    exact ite_eq_left ⟨rfl, Or.inr hay⟩
  have he : (regView I' b s).lookup e = none := edge_lookup_eq_none_of_isDbOf hv' hI' hs hna
  have hf : e' ∉ (regView I' b s).image := by
    have h := edge_lookup_eq_none_of_isDbOf hv' hI' hs' hny
    rw [Database.lookup_eq_none] at h
    cases s
    · simpa [regView] using h
    · simpa [regView] using h
  have hD : D' = setView I' b s e e' :=
    isDbOf_unique hD' (dela_isDbOf_setView hay hs hs' hI' he hf)
  have hE : ∀ J : DbReg (regSize n ℓ), J none = I' none →
      edgeQ J (labelOfPt p) α = some ⟨some b, s, e⟩ := by
    intro J hJ
    rw [del_edgeQ_congr hJ, del_edgeQ_of_isDbOf hI' (show H'.lab a = some p from ha), hs]
    rfl
  have hk : ((Real.sqrt (kappa ℓ α (ϕ a) (ϕ y)) : ℝ) : ℂ) =
      (((Real.sqrt ((edgeSet n ℓ b).card : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [kappa_eq_ite_of_slot hs, ite_eq_left ⟨e', hs'⟩, Real.sqrt_inv]
  by_cases hI : IsDbOf H' ϕ I
  · obtain rfl := isDbOf_unique hI hI'
    rw [ite_eq_left hI, hk]
    unfold edgeJEntry
    rw [hq]
    dsimp only
    rw [hE I rfl]
    dsimp only
    exact ite_eq_left ⟨rfl, he, e', hf, hD⟩
  · rw [ite_eq_right hI]
    by_contra hne
    obtain ⟨b₁, inv, e₁, f₁, hE₁, -, he₁, hf₁, hD₁⟩ := del_edgeJEntry_ne_zero hq hne
    have hEI : edgeQ I (labelOfPt p) α = some ⟨some b, s, e⟩ :=
      hE I (by rw [← del_setView_none I b₁ inv e₁ f₁, ← hD₁, hD, del_setView_none])
    rw [hEI] at hE₁
    obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE₁
    apply hI
    rw [← del_eraseView_setView I b s he₁ hf₁, ← hD₁, hD, del_eraseView_setView I' b s he hf]
    exact hI'

end

/-- **`J†` on `dbMap` in Case 1** (proof-route helper of `del_keep_shape`): for a forest `H` with
the queried vertex `a` (labelled `p`) and its edge `a —α— y`, where `y` stays recorded, and a
coefficient vector `ζ` living on the algorithm basis state `x₀` of the query `(labelOfPt p, α)`,
`J† dbMap_H(ζ) = dbMap_{H⁻}(√κ_α(ϕ a, ϕ y) ζ)` with `H⁻ = AbsForest.dropEdge H a α`.

Proof route: compare coordinates at `(x, I)`. For `x ≠ x₀` both sides vanish. For `x = x₀`:
`(J† v)(x₀, I) = |E_b|^{-1/2} ∑_{f free} v(x₀, setView I b inv e f)` if the queried record is absent
from `I` (`del_edgeJ_adjoint_apply`, `del_edgeJEntry_ne_zero`), and `0` otherwise. For an assignment
`ϕ`: `Valid H ϕ ↔ Valid H⁻ ϕ ∧ κ(ϕ a, ϕ y) ≠ 0` (`refWeight_dropEdge`), and for `ϕ` valid for `H`,
`IsDbOf H ϕ I'` with `I'` an extension of `I` by the queried record iff `IsDbOf H⁻ ϕ I` and the new
record is the one of the edge `ay` (`labRecs` agree, `edgeRecs H ϕ b = insert r (edgeRecs H⁻ ϕ b)`,
and `(setView I b inv e f) (some b)` adds the record `(e, f)` (tail view) or `(f, e)` (head view);
use `slot_inj`, `del_edgeQ_of_isDbOf`, `edge_lookup_eq_none_of_isDbOf` for `H⁻` at `a`). Each such
`ϕ` gives exactly one free value `f` (the slot point of `ϕ y`), and `|E_b|^{-1/2} = √κ(ϕ a, ϕ y)`
(`kappa_eq_ite_of_slot`). -/
theorem del_edgeJ_adjoint_dbMap_keep {x₀ : QB n W} {α : Color} {m : ℕ} {H : AbsForest n m}
    {a y : Fin m} {p : Pt n} (hq : queryOf x₀ = some (labelOfPt p, α)) (ha : H.lab a = some p)
    (hay : H.nb a α = some y) (ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none)
    (hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none)
    (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W)) (hζ : ∀ ϕ x, x ≠ x₀ → ζ (ϕ, x) = 0) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W) (dbMap ℓ H (QB n W) ζ) =
      dbMap ℓ (AbsForest.dropEdge H a α ha' hy') (QB n W)
        (WithLp.toLp 2 fun q => ((Real.sqrt (kappa ℓ α (q.1 a) (q.1 y)) : ℝ) : ℂ) * ζ q) := by
  set H' := AbsForest.dropEdge H a α ha' hy'
  ext ⟨x, I⟩
  rw [dbMap_apply_eq_sum, del_edgeJ_adjoint_apply]
  dsimp only
  have hL : ∀ q : QB n W × DbReg (regSize n ℓ),
      edgeJEntry (n := n) (ℓ := ℓ) q.1 q.2 x I * dbMap ℓ H (QB n W) ζ q =
        ∑ ϕ, edgeJEntry (n := n) (ℓ := ℓ) q.1 q.2 x I *
          (if Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2 then ζ (ϕ, q.1) else 0) := fun q => by
    rw [show dbMap ℓ H (QB n W) ζ q = dbMap ℓ H (QB n W) ζ (q.1, q.2) from rfl,
      dbMap_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q _ => hL q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  change _ = if _ then ((Real.sqrt (kappa ℓ α (ϕ a) (ϕ y)) : ℝ) : ℂ) * ζ (ϕ, x) else 0
  by_cases hv : Valid ℓ H ϕ
  · obtain ⟨D', hD'⟩ := exists_isDbOf_of_injective (ℓ := ℓ) (H := H) hv.2
    rw [Finset.sum_eq_single (x, D')]
    · dsimp only
      rw [ite_eq_left ⟨hv, hD'⟩]
      by_cases hx : x = x₀
      · subst hx
        rw [dela_edgeJEntry_keep (ha' := ha') (hy' := hy') hq ha hay hv hD' I]
        have hv' : Valid ℓ H' ϕ := ((dela_valid_iff hay ϕ).1 hv).1
        by_cases hI : IsDbOf H' ϕ I
        · rw [ite_eq_left hI, ite_eq_left ⟨hv', hI⟩]
        · rw [ite_eq_right hI, ite_eq_right fun h => hI h.2, zero_mul]
      · rw [hζ ϕ x hx, mul_zero, mul_zero, ite_self]
    · intro q _ hq'
      by_cases hc : Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2
      · have hq1 : q.1 ≠ x := fun h => hq' (Prod.ext h (isDbOf_unique hc.2 hD'))
        rw [del_edgeJEntry_eq_zero_of_ne hq1, zero_mul]
      · rw [ite_eq_right hc, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun q _ => by rw [ite_eq_right fun h => hv h.1, mul_zero]]
    by_cases h : Valid ℓ H' ϕ ∧ IsDbOf H' ϕ I
    · have hk : kappa ℓ α (ϕ a) (ϕ y) = 0 := by
        by_contra hk
        exact hv ((dela_valid_iff hay ϕ).2 ⟨h.1, hk⟩)
      rw [ite_eq_left h, hk, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right h]

/-- The kernel of the queried edge at every valid assignment of a database `I` of `H` is
`1/|E_b|` for the queried class `b` of `I`. -/
theorem del_kappa_of_isDbOf {m : ℕ} {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : Valid ℓ H ϕ)
    {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {a y : Fin m} {p : Pt n} {α : Color}
    (ha : H.lab a = some p) (hay : H.nb a α = some y) {b : EdgeClass ℓ} {inv : Bool}
    {e : Fin (regSize n ℓ (some b))} (hE : edgeQ I (labelOfPt p) α = some ⟨some b, inv, e⟩) :
    kappa ℓ α (ϕ a) (ϕ y) = ((edgeSet n ℓ b).card : ℝ)⁻¹ := by
  obtain ⟨b', s, e₁, e₂, hs, hs'⟩ := exists_slot_of_valid hϕ hay
  rw [del_edgeQ_of_isDbOf hI ha, hs] at hE
  obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE
  rw [kappa_eq_ite_of_slot hs, ite_eq_left ⟨e₂, hs'⟩]

/-- **The Case-1 weight of `dbMap`**: `∑_q ‖J† |q⟩‖² |dbMap_H(ζ)(q)|² ≤ |Aut H| ∑ κ(ϕ a, ϕ y) |ζ|²`
for `ζ` on the algorithm basis state `x₀` of the query. -/
theorem del_weight_dbMap_keep {x₀ : QB n W} {α : Color} {m : ℕ} {H : AbsForest n m}
    {a y : Fin m} {p : Pt n} (hq : queryOf x₀ = some (labelOfPt p, α)) (ha : H.lab a = some p)
    (hay : H.nb a α = some y) (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W))
    (hζ : ∀ ϕ x, x ≠ x₀ → ζ (ϕ, x) = 0) :
    ∑ q, ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single q 1)‖ ^ 2 *
        ‖dbMap ℓ H (QB n W) ζ q‖ ^ 2 ≤
      (aut H).card * ∑ q, kappa ℓ α (q.1 a) (q.1 y) * ‖ζ q‖ ^ 2 := by
  set ζ' : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W) :=
    WithLp.toLp 2 fun q => ((Real.sqrt (kappa ℓ α (q.1 a) (q.1 y)) : ℝ) : ℂ) * ζ q
  have hpt : ∀ q, ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single q 1)‖ ^ 2 *
      ‖dbMap ℓ H (QB n W) ζ q‖ ^ 2 = ‖dbMap ℓ H (QB n W) ζ' q‖ ^ 2 := by
    rintro ⟨x, I⟩
    by_cases hs : ∃ ϕ, Valid ℓ H ϕ ∧ IsDbOf H ϕ I
    · obtain ⟨ϕ₀, hϕ₀, hI₀⟩ := hs
      obtain ⟨⟨b, inv, e, f, hE, hf⟩, -⟩ := del_shape_present hϕ₀ hI₀ ha hay
      by_cases hx : x = x₀
      · subst hx
        rw [del_norm_edgeJ_adjoint_single_sq hq hE hf]
        have h1 : dbMap ℓ H (QB n W) ζ' (x, I) =
            (((Real.sqrt ((edgeSet n ℓ b).card : ℝ)⁻¹ : ℝ)) : ℂ) * dbMap ℓ H (QB n W) ζ (x, I) := by
          rw [dbMap_apply_eq_sum, dbMap_apply_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          split_ifs with h
          · change ((Real.sqrt (kappa ℓ α (ϕ a) (ϕ y)) : ℝ) : ℂ) * ζ (ϕ, x) = _
            rw [del_kappa_of_isDbOf h.1 h.2 ha hay hE]
          · rw [mul_zero]
        rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]
      · have h0 : ∀ ξ : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W),
            (∀ ϕ, ξ (ϕ, x) = 0) → dbMap ℓ H (QB n W) ξ (x, I) = 0 := fun ξ hξ => by
          rw [dbMap_apply_eq_sum]
          exact Finset.sum_eq_zero fun ϕ _ => by split_ifs <;> simp [hξ]
        rw [h0 ζ fun ϕ => hζ ϕ x hx, h0 ζ' fun ϕ => by
          change _ * ζ (ϕ, x) = 0
          rw [hζ ϕ x hx, mul_zero]]
        simp
    · have h0 := del_dbMap_supportedOn (ℓ := ℓ) H ζ (x, I) hs
      have h0' := del_dbMap_supportedOn (ℓ := ℓ) H ζ' (x, I) hs
      rw [h0, h0']
      simp
  rw [Finset.sum_congr rfl fun q _ => hpt q, ← EuclideanSpace.norm_sq_eq]
  refine (norm_dbMap_sq_le H ζ').trans_eq ?_
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  change ‖((Real.sqrt (kappa ℓ α (q.1 a) (q.1 y)) : ℝ) : ℂ) * ζ q‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (kappa_nonneg _ _ _)]

/-- **Normalization of the edge-deleted forest**: `√κ √μ^H_F = c_F κ √μ^{H⁻}_F` for a constant
`c_F` (`μ = condDist`, `H⁻ = AbsForest.dropEdge H a α`). -/
theorem del_condDist_dropEdge {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    {ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
    {hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none}
    (hay : H.nb a α = some y) (B : Finset (Pt n)) (F : Finset (Fin m)) :
    ∃ c : ℝ, ∀ ϕ, Real.sqrt (kappa ℓ α (ϕ a) (ϕ y)) * Real.sqrt (condDist ℓ H B F ϕ) =
      c * kappa ℓ α (ϕ a) (ϕ y) *
        Real.sqrt (condDist ℓ (AbsForest.dropEdge H a α ha' hy') B F ϕ) := by
  set H' := AbsForest.dropEdge H a α ha' hy'
  set Z := ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0
  set Z' := ∑ ψ, if bdSet B ψ = F then refWeight ℓ H' ψ else 0
  have hw : ∀ ψ, 0 ≤ refWeight ℓ H' ψ := fun ψ =>
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  have hZ' : 0 ≤ Z' := Finset.sum_nonneg fun ψ _ => by split_ifs <;> simp [hw]
  refine ⟨Real.sqrt (Z' / Z), fun ϕ => ?_⟩
  have hk := kappa_nonneg (ℓ := ℓ) α (ϕ a) (ϕ y)
  have hd : condDist ℓ H B F ϕ = kappa ℓ α (ϕ a) (ϕ y) * (condDist ℓ H' B F ϕ * (Z' / Z)) := by
    unfold condDist
    rw [refWeight_dropEdge (ha := ha') (hy := hy') hay]
    by_cases hZ'0 : Z' = 0
    · have h0 : ∀ ψ, bdSet B ψ = F → refWeight ℓ H' ψ = 0 := by
        intro ψ hψ
        have := (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ => by
          split_ifs <;> simp [hw]).1 hZ'0 ψ (Finset.mem_univ ψ)
        rwa [ite_eq_left hψ] at this
      change _ = _ * (_ / Z' * (Z' / Z))
      rw [hZ'0, zero_div, mul_zero, mul_zero]
      split_ifs with h
      · rw [h0 ϕ h, zero_mul, zero_div]
      · rw [zero_div]
    · change _ = _ * (_ / Z' * (Z' / Z))
      split_ifs with h
      · field_simp
        rw [mul_comm]
      · simp
  rw [hd, Real.sqrt_mul hk, Real.sqrt_mul (del_condDist_nonneg _ _ _ _), ← mul_assoc,
    Real.mul_self_sqrt hk]
  ring

/-- The coordinates of `weightMap`. -/
theorem del_weightMap_apply {m : ℕ} {X : Type} [Fintype X] (μ : (Fin m → Pt n) → ℝ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) (ϕ : Fin m → Pt n) (x : X) :
    weightMap μ X f (ϕ, x) = ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x := rfl

/-! From worker DELC. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

section Tools

variable {m : ℕ} {X : Type} [Fintype X]

/-! ### Generic tools -/

/-- A function determined by the fixed data of `u` and the outside of the component of `c` is a
`FixedFun`. -/
private theorem delc_fixedFun_of_det {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ ϕ ψ, fixedData H ϕ u = fixedData H ψ u → outside H c ϕ = outside H c ψ →
      f ϕ = f ψ) :
    FixedFun H c u f := by
  refine ⟨fun w o => if hh : ∃ ψ, fixedData H ψ u = w ∧ outside H c ψ = o then f hh.choose
    else 0, fun ϕ => ?_⟩
  have hh : ∃ ψ, fixedData H ψ u = fixedData H ϕ u ∧ outside H c ψ = outside H c ϕ :=
    ⟨ϕ, rfl, rfl⟩
  change f ϕ = dite _ _ _
  rw [dite_eq_left hh]
  exact (h _ _ hh.choose_spec.1 hh.choose_spec.2).symm

private theorem delc_det_of_fixedFun {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f) {ϕ ψ : Fin m → Pt n}
    (h1 : fixedData H ϕ u = fixedData H ψ u) (h2 : outside H c ϕ = outside H c ψ) :
    f ϕ = f ψ := by
  obtain ⟨k, hk⟩ := hf
  rw [hk, hk, h1, h2]

private theorem delc_outside_eq_iff {H : AbsForest n m} {c : Fin m} {ϕ ψ : Fin m → Pt n} :
    outside H c ϕ = outside H c ψ ↔ ∀ v ∉ H.comp c, ϕ v = ψ v := by
  constructor
  · intro h v hv
    have h1 := congrFun h v
    simp only [outside, hv, ite_false, Option.some.injEq] at h1
    exact h1
  · intro h
    funext v
    simp only [outside]
    split_ifs with hv
    · rfl
    · rw [h v hv]

/-- Equal fixed data: the assignments agree on the fixed set. -/
private theorem delc_eqOn_fixSet {H : AbsForest n m} {ϕ ψ : Fin m → Pt n} {u : Fin m}
    (h : fixedData H ϕ u = fixedData H ψ u) : ∀ v ∈ fixSet H ψ u, ϕ v = ψ v := by
  intro v hv
  have h1 := congrFun (congrArg Prod.snd h) v
  by_cases hv' : v ∈ fixSet H ϕ u
  · simpa [fixedData, hv, hv'] using h1
  · simp [fixedData, hv, hv'] at h1

/-- **Summing over the classes of `FixedEv`**: a class-wise bound gives the global bound. -/
private theorem delc_sum_le_of_fixedEv (H : AbsForest n m) (u : Fin m)
    (A B : (Fin m → Pt n) → ℝ) (C : ℝ)
    (h : ∀ ϕ₀, ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then A ϕ else 0) ≤
      C * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then B ϕ else 0) :
    ∑ ϕ, A ϕ ≤ C * ∑ ϕ, B ϕ := by
  set key : (Fin m → Pt n) → FixedData n m × (Fin m → Option (Pt n)) :=
    fun ϕ => (fixedData H ϕ u, outside H u ϕ) with hkey_def
  have hkey : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ ↔ key ϕ = key ϕ₀ := by
    intro ϕ₀ ϕ
    simp only [hkey_def, FixedEv, Prod.mk.injEq, delc_outside_eq_iff]
  rw [← Finset.sum_fiberwise Finset.univ key A, ← Finset.sum_fiberwise Finset.univ key B,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : ∃ ϕ₀, key ϕ₀ = k
  · obtain ⟨ϕ₀, rfl⟩ := hk
    have h1 := h ϕ₀
    simp only [Finset.sum_filter]
    simp only [hkey ϕ₀] at h1
    exact h1
  · have hem : ∀ ϕ, key ϕ ≠ k := fun ϕ h' => hk ⟨ϕ, h'⟩
    simp only [Finset.sum_filter, hem, ite_false, Finset.sum_const_zero, mul_zero, le_refl]

/-- `‖√μ f‖² = ∑ μ ‖f‖²`. -/
private theorem delc_norm_sq_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X f‖ ^ 2 = ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [del_weightMap_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hμ ϕ)]

private theorem delc_mem_comp_iff {H : AbsForest n m} {a v : Fin m} :
    v ∈ H.comp a ↔ H.graph.Reachable a v := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem delc_mem_desc_iff {H : AbsForest n m} {a v w : Fin m} :
    w ∈ desc H a v ↔
      H.graph.Reachable a w ∧ H.graph.dist a w = H.graph.dist a v + H.graph.dist v w := by
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]

/-- In a forest, a path has the length of the distance. -/
private theorem delc_path_length {H : AbsForest n m} {u v : Fin m} {p : H.graph.Walk u v}
    (hp : p.IsPath) : p.length = H.graph.dist u v := by
  have hG : H.graph.IsAcyclic := H.acyclic
  obtain ⟨q, hq, hql⟩ := p.reachable.exists_path_of_dist
  have := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [show p = q from congrArg Subtype.val this, hql]

/-- In a forest, the distances from a root of adjacent vertices differ by one. -/
private theorem delc_dist_adj {H : AbsForest n m} {a z z' : Fin m} (hz : H.graph.Reachable a z)
    (h : H.graph.Adj z z') :
    H.graph.dist a z' = H.graph.dist a z + 1 ∨ H.graph.dist a z = H.graph.dist a z' + 1 := by
  obtain ⟨P, hP, hPl⟩ := hz.exists_path_of_dist
  by_cases hz' : z' ∈ P.support
  · right
    have h1 := delc_path_length (hP.takeUntil hz')
    have h2 := delc_path_length (hP.dropUntil hz')
    have h3 : H.graph.dist z' z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    have h4 := congrArg SimpleGraph.Walk.length (P.take_spec hz')
    rw [SimpleGraph.Walk.length_append] at h4
    omega
  · left
    have := delc_path_length (hP.concat hz' h)
    rw [SimpleGraph.Walk.length_concat] at this
    omega

/-- **The parent is unique** (the component is a tree). -/
private theorem delc_isParent_unique {H : AbsForest n m} {a p p' v : Fin m} (hp : IsParent H a p v)
    (hp' : IsParent H a p' v) : p = p' := by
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

private theorem delc_mem_desc_self {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a) :
    v ∈ desc H a v :=
  delc_mem_desc_iff.2 ⟨delc_mem_comp_iff.1 hv, by simp⟩

private theorem delc_root_not_mem_desc {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a)
    (hva : v ≠ a) :
    a ∉ desc H a v := by
  intro h
  rw [delc_mem_desc_iff, SimpleGraph.dist_self] at h
  exact hva ((delc_mem_comp_iff.1 hv).dist_eq_zero_iff.1 (by omega)).symm

/-- **The only edge leaving the descendants of `v` is the edge to the parent of `v`.** -/
private theorem delc_eq_of_adj_desc {H : AbsForest n m} {a v z z' : Fin m} (hv : v ∈ H.comp a)
    (hz' : z' ∈ desc H a v) (hz : z ∉ desc H a v) (h : H.graph.Adj z z') :
    z' = v ∧ IsParent H a z v := by
  have hrv : H.graph.Reachable a v := delc_mem_comp_iff.1 hv
  have hz'' := delc_mem_desc_iff.1 hz'
  have hrz : H.graph.Reachable a z := hz''.1.trans h.symm.reachable
  have hvz' : H.graph.Reachable v z' := hrv.symm.trans hz''.1
  rcases delc_dist_adj hz''.1 h.symm with h1 | h1
  · exfalso
    refine hz (delc_mem_desc_iff.2 ⟨hrz, le_antisymm (hrv.dist_triangle_left z) ?_⟩)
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
      have := delc_isParent_unique hpar hq'
      subst this
      exact hz (delc_mem_desc_iff.2 ⟨hrq, by omega⟩)

private theorem delc_treeGraph_adj {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : (treeGraph H ψ).Adj z z') :
    H.graph.Adj z z' ∧ ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n) := by
  simp only [treeGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, ⟨α, h1, h2⟩ | ⟨α, h1, h2⟩⟩ := h
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨α, h1⟩⟩,
      h2⟩
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inr ⟨α, h1⟩⟩,
      fun hw => h2 ⟨hw.2, hw.1⟩⟩

private theorem delc_treeGraph_adj_of {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : H.graph.Adj z z') (hw : ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n)) :
    (treeGraph H ψ).Adj z z' := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  simp only [treeGraph, SimpleGraph.fromRel_adj]
  obtain ⟨hne, ⟨α, h1⟩ | ⟨α, h1⟩⟩ := h
  · exact ⟨hne, Or.inl ⟨α, h1, hw⟩⟩
  · exact ⟨hne, Or.inr ⟨α, h1, fun hw' => hw ⟨hw'.2, hw'.1⟩⟩⟩

private theorem delc_reach_closed {G : SimpleGraph (Fin m)} {P : Fin m → Prop}
    (hP : ∀ z z', P z → G.Adj z z' → P z') {u w : Fin m} (hu : P u) (h : G.Reachable u w) :
    P w := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact hu
  | cons h W ih => exact ih (hP _ _ hu h)

/-- Across a weld at the parent edge of `v`, a tree edge never leaves or enters the descendants
of `v`. -/
private theorem delc_treeGraph_adj_desc_iff {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v z z' : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (h : (treeGraph H ψ).Adj z z') :
    z ∈ desc H a v ↔ z' ∈ desc H a v := by
  obtain ⟨hadj, hnw⟩ := delc_treeGraph_adj h
  constructor
  · intro hz
    by_contra hz'
    obtain ⟨h1, hpar⟩ := delc_eq_of_adj_desc hv hz hz' hadj.symm
    have h2 := delc_isParent_unique hp hpar
    subst h1 h2
    exact hnw ⟨hw.2, hw.1⟩
  · intro hz'
    by_contra hz
    obtain ⟨h1, hpar⟩ := delc_eq_of_adj_desc hv hz' hz hadj
    have h2 := delc_isParent_unique hp hpar
    subst h1 h2
    exact hnw hw

/-- Across a weld at the parent edge of `v`, a tree component lies inside or outside the
descendants of `v`. -/
private theorem delc_mem_desc_iff_of_mem_treeComp {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v y z : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hz : z ∈ treeComp H ψ y) :
    z ∈ desc H a v ↔ y ∈ desc H a v := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact delc_reach_closed (P := fun z => z ∈ desc H a v ↔ y ∈ desc H a v)
    (fun z z' hz h => (delc_treeGraph_adj_desc_iff hv hp hw h).symm.trans hz) Iff.rfl hz

/-- A vertex of the fixed set outside the tree component sits across a weld. -/
private theorem delc_weld_of_mem_fixSet {H : AbsForest n m} {ϕ : Fin m → Pt n} {u v : Fin m}
    (hv : v ∈ fixSet H ϕ u) (hv' : v ∉ treeComp H ϕ u) : ϕ v ∈ weldPts n := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with hv | ⟨w, hw, hwv⟩
  · exact absurd hv hv'
  · by_contra hnot
    apply hv'
    have h1 : (treeGraph H ϕ).Adj w v := delc_treeGraph_adj_of hwv fun h => hnot h.2
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans h1.reachable

/-- If the parent edge of `v ≠ a` (rooted at `a`) is a weld, the root is not in the tree component
of `v`. -/
private theorem delc_root_not_mem_treeComp {H : AbsForest n m} {ϕ : Fin m → Pt n} {a v : Fin m}
    (hv : v ∈ H.comp a) (hva : v ≠ a) (hc : CrossesWeld H ϕ a v) : a ∉ treeComp H ϕ v := by
  obtain ⟨p, hp, hw⟩ := hc
  intro ha
  exact delc_root_not_mem_desc hv hva
    ((delc_mem_desc_iff_of_mem_treeComp hv hp hw ha).2 (delc_mem_desc_self hv))

end Tools

section DropEdgeGraph

/-! ### The forest with the edge `a —α— y` deleted -/

variable {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
  {ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
  {hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none}

private theorem delc_nb_dropEdge_iff (hay : H.nb a α = some y) {u v : Fin m} {β : Color}
    (huv : H.nb u β = some v) :
    (β = α ∧ (u = a ∨ H.nb a α = some u)) ↔ ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) := by
  constructor
  · rintro ⟨hβ, hu | hu⟩
    · subst hu hβ
      rw [hay] at huv
      exact Or.inl ⟨rfl, (Option.some.inj huv).symm⟩
    · subst hβ
      rw [hay] at hu
      obtain rfl := Option.some.inj hu
      rw [H.nb_symm _ _ _ hay] at huv
      exact Or.inr ⟨rfl, (Option.some.inj huv).symm⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · subst hu hv
      exact ⟨H.nb_simple _ _ _ _ huv hay, Or.inl rfl⟩
    · subst hu hv
      exact ⟨H.nb_simple _ _ _ _ huv (H.nb_symm _ _ _ hay), Or.inr hay⟩

/-- **Adjacency after deleting the edge `ay`.** -/
private theorem delc_adj_dropEdge (hay : H.nb a α = some y) {u v : Fin m} :
    (AbsForest.dropEdge H a α ha' hy').graph.Adj u v ↔
      H.graph.Adj u v ∧ ¬ ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, dropEdge_nb, dropEdgeNb_eq_some]
  constructor
  · rintro ⟨hne, ⟨β, h1, h2⟩ | ⟨β, h1, h2⟩⟩
    · exact ⟨⟨hne, Or.inl ⟨β, h1⟩⟩, fun h => h2 ((delc_nb_dropEdge_iff hay h1).2 h)⟩
    · refine ⟨⟨hne, Or.inr ⟨β, h1⟩⟩, fun h => h2 ((delc_nb_dropEdge_iff hay h1).2 ?_)⟩
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · exact Or.inl ⟨hv, hu⟩
  · rintro ⟨⟨hne, ⟨β, h1⟩ | ⟨β, h1⟩⟩, h2⟩
    · exact ⟨hne, Or.inl ⟨β, h1, fun h => h2 ((delc_nb_dropEdge_iff hay h1).1 h)⟩⟩
    · refine ⟨hne, Or.inr ⟨β, h1, fun h => h2 ?_⟩⟩
      rcases (delc_nb_dropEdge_iff hay h1).1 h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · exact Or.inl ⟨hv, hu⟩

private theorem delc_adj_ay (hay : H.nb a α = some y) : H.graph.Adj a y :=
  ⟨fun h => H.nb_irrefl a α (h ▸ hay), Or.inl ⟨α, hay⟩⟩

private theorem delc_dropEdge_le (hay : H.nb a α = some y) :
    (AbsForest.dropEdge H a α ha' hy').graph ≤ H.graph :=
  fun _ _ h => ((delc_adj_dropEdge hay).1 h).1

/-- Tree adjacency after deleting the edge `ay`. -/
private theorem delc_treeAdj_dropEdge (hay : H.nb a α = some y) {ϕ : Fin m → Pt n}
    {u v : Fin m} :
    (treeGraph (AbsForest.dropEdge H a α ha' hy') ϕ).Adj u v ↔
      (treeGraph H ϕ).Adj u v ∧ ¬ ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := delc_treeGraph_adj h
    rw [delc_adj_dropEdge hay] at h1
    exact ⟨delc_treeGraph_adj_of h1.1 h2, h1.2⟩
  · rintro ⟨h, h'⟩
    obtain ⟨h1, h2⟩ := delc_treeGraph_adj h
    exact delc_treeGraph_adj_of ((delc_adj_dropEdge hay).2 ⟨h1, h'⟩) h2

private theorem delc_treeGraph_dropEdge_le (hay : H.nb a α = some y) (ϕ : Fin m → Pt n) :
    treeGraph (AbsForest.dropEdge H a α ha' hy') ϕ ≤ treeGraph H ϕ :=
  fun _ _ h => ((delc_treeAdj_dropEdge hay).1 h).1

/-- **Deleting the edge `ay` disconnects `a` from `y`** (the forest is acyclic). -/
private theorem delc_not_reachable_dropEdge (hay : H.nb a α = some y) :
    ¬ (AbsForest.dropEdge H a α ha' hy').graph.Reachable a y := by
  have hG : H.graph.IsAcyclic := H.acyclic
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG (delc_adj_ay hay)
  rw [SimpleGraph.isBridge_iff] at hb
  intro hr
  refine hb (hr.mono fun u v huv => ?_)
  rw [delc_adj_dropEdge hay] at huv
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨huv.1, fun h => huv.2 ?_⟩
  simpa [Sym2.eq_iff] using h

private theorem delc_comp_disjoint (hay : H.nb a α = some y) {v : Fin m}
    (hva : v ∈ (AbsForest.dropEdge H a α ha' hy').comp a)
    (hvy : v ∈ (AbsForest.dropEdge H a α ha' hy').comp y) : False := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvy
  exact delc_not_reachable_dropEdge hay (hva.trans hvy.symm)

/-- The component of `a` in `H` is the union of the components of `a` and `y` after deleting
`ay`. -/
private theorem delc_mem_comp_dropEdge (hay : H.nb a α = some y) {v : Fin m}
    (hv : v ∈ H.comp a) :
    v ∈ (AbsForest.dropEdge H a α ha' hy').comp a ∨
      v ∈ (AbsForest.dropEdge H a α ha' hy').comp y := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine delc_reach_closed (P := fun z => (AbsForest.dropEdge H a α ha' hy').graph.Reachable a z ∨
    (AbsForest.dropEdge H a α ha' hy').graph.Reachable y z) ?_
    (Or.inl (SimpleGraph.Reachable.refl a)) hv
  intro z z' hz h
  by_cases he : (z = a ∧ z' = y) ∨ (z = y ∧ z' = a)
  · rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (SimpleGraph.Reachable.refl _)
    · exact Or.inl (SimpleGraph.Reachable.refl _)
  · have hG := ((delc_adj_dropEdge (ha' := ha') (hy' := hy') hay).2 ⟨h, he⟩).reachable
    rcases hz with hz | hz
    · exact Or.inl (hz.trans hG)
    · exact Or.inr (hz.trans hG)

private theorem delc_comp_dropEdge_subset (hay : H.nb a α = some y) {r : Fin m}
    (hr : r = a ∨ r = y) : (AbsForest.dropEdge H a α ha' hy').comp r ⊆ H.comp a := by
  intro v hv
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  have har : H.graph.Reachable a r := by
    rcases hr with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (delc_adj_ay hay).reachable
  exact har.trans (hv.mono (delc_dropEdge_le hay))

private theorem delc_treeGraph_le_graph (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ H.graph :=
  fun _ _ h => (delc_treeGraph_adj h).1

private theorem delc_not_mem_comp_of_not_mem {H : AbsForest n m} {a c z : Fin m}
    (hc : c ∉ H.comp a) (hz : z ∈ H.comp c) : z ∉ H.comp a := by
  intro hza
  apply hc
  have h1 := comp_eq_of_mem hz
  have h2 := comp_eq_of_mem hza
  rw [← h2, h1]
  exact mem_comp_self H c

/-- The other components are unchanged. -/
private theorem delc_comp_dropEdge_of_not_mem (hay : H.nb a α = some y) {c : Fin m}
    (hc : c ∉ H.comp a) : (AbsForest.dropEdge H a α ha' hy').comp c = H.comp c := by
  ext v
  constructor
  · intro h
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact h.mono (delc_dropEdge_le hay)
  · intro h
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    refine delc_reach_closed
      (P := fun z => (AbsForest.dropEdge H a α ha' hy').graph.Reachable c z) ?_
      (SimpleGraph.Reachable.refl c) h
    intro z z' hz hzz'
    by_cases he : (z = a ∧ z' = y) ∨ (z = y ∧ z' = a)
    · exfalso
      have hcz : z ∈ H.comp c := by
        simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz.mono (delc_dropEdge_le hay)
      refine delc_not_mem_comp_of_not_mem hc hcz ?_
      simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact SimpleGraph.Reachable.refl _
      · exact (delc_adj_ay hay).reachable
    · exact hz.trans ((delc_adj_dropEdge hay).2 ⟨hzz', he⟩).reachable

/-- Tree components in the other components are unchanged. -/
private theorem delc_treeComp_dropEdge_of_not_mem (hay : H.nb a α = some y) {u : Fin m}
    (hu : u ∉ H.comp a) (ϕ : Fin m → Pt n) :
    treeComp (AbsForest.dropEdge H a α ha' hy') ϕ u = treeComp H ϕ u := by
  ext v
  constructor
  · intro h
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact h.mono (delc_treeGraph_dropEdge_le hay ϕ)
  · intro h
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    refine delc_reach_closed
      (P := fun z => (treeGraph (AbsForest.dropEdge H a α ha' hy') ϕ).Reachable u z) ?_
      (SimpleGraph.Reachable.refl u) h
    intro z z' hz hzz'
    by_cases he : (z = a ∧ z' = y) ∨ (z = y ∧ z' = a)
    · exfalso
      have huz : z ∈ H.comp u := by
        simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hz.mono (delc_treeGraph_dropEdge_le hay ϕ)).mono (delc_treeGraph_le_graph H ϕ)
      refine delc_not_mem_comp_of_not_mem hu huz ?_
      simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact SimpleGraph.Reachable.refl _
      · exact (delc_adj_ay hay).reachable
    · exact hz.trans ((delc_treeAdj_dropEdge hay).2 ⟨hzz', he⟩).reachable

/-- Fixed sets in the other components are unchanged. -/
private theorem delc_fixSet_dropEdge_of_not_mem (hay : H.nb a α = some y) {u : Fin m}
    (hu : u ∉ H.comp a) (ϕ : Fin m → Pt n) :
    fixSet (AbsForest.dropEdge H a α ha' hy') ϕ u = fixSet H ϕ u := by
  ext v
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
    delc_treeComp_dropEdge_of_not_mem hay hu ϕ]
  refine or_congr Iff.rfl ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, delc_dropEdge_le hay h⟩,
    fun ⟨w, hw, h⟩ => ⟨w, hw, ?_⟩⟩
  refine (delc_adj_dropEdge hay).2 ⟨h, fun he => ?_⟩
  have hwu : w ∈ H.comp u := fixSet_subset_comp H ϕ u (treeComp_subset_fixSet H ϕ u hw)
  refine delc_not_mem_comp_of_not_mem hu hwu ?_
  rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact mem_comp_self H _
  · exact mem_comp_of_adj (mem_comp_self H a) (delc_adj_ay hay)

/-- Fixed data in the other components are unchanged. -/
private theorem delc_fixedData_dropEdge_of_not_mem (hay : H.nb a α = some y) {u : Fin m}
    (hu : u ∉ H.comp a) (ϕ : Fin m → Pt n) :
    fixedData (AbsForest.dropEdge H a α ha' hy') ϕ u = fixedData H ϕ u := by
  simp only [fixedData, delc_treeComp_dropEdge_of_not_mem hay hu ϕ,
    delc_fixSet_dropEdge_of_not_mem hay hu ϕ]

private theorem delc_outside_dropEdge_of_not_mem (hay : H.nb a α = some y) {c : Fin m}
    (hc : c ∉ H.comp a) : outside (AbsForest.dropEdge H a α ha' hy') c = outside H c := by
  funext ϕ v
  simp only [outside, delc_comp_dropEdge_of_not_mem hay hc]

/-- The tree component of `a` in `H` lies in the tree components of `a` and `y` after deleting
`ay`. -/
private theorem delc_mem_treeComp_dropEdge (hay : H.nb a α = some y) (ϕ : Fin m → Pt n)
    {v : Fin m} (hv : v ∈ treeComp H ϕ a) :
    v ∈ treeComp (AbsForest.dropEdge H a α ha' hy') ϕ a ∨
      v ∈ treeComp (AbsForest.dropEdge H a α ha' hy') ϕ y := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine delc_reach_closed
    (P := fun z => (treeGraph (AbsForest.dropEdge H a α ha' hy') ϕ).Reachable a z ∨
      (treeGraph (AbsForest.dropEdge H a α ha' hy') ϕ).Reachable y z) ?_
    (Or.inl (SimpleGraph.Reachable.refl a)) hv
  intro z z' hz h
  by_cases he : (z = a ∧ z' = y) ∨ (z = y ∧ z' = a)
  · rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (SimpleGraph.Reachable.refl _)
    · exact Or.inl (SimpleGraph.Reachable.refl _)
  · have hG := ((delc_treeAdj_dropEdge (ha' := ha') (hy' := hy') hay).2 ⟨h, he⟩).reachable
    rcases hz with hz | hz
    · exact Or.inl (hz.trans hG)
    · exact Or.inr (hz.trans hG)

/-- The fixed set of `a` in `H` lies in the fixed sets of `a` and `y` after deleting `ay`. -/
private theorem delc_mem_fixSet_dropEdge (hay : H.nb a α = some y) (ϕ : Fin m → Pt n)
    {v : Fin m} (hv : v ∈ fixSet H ϕ a) :
    v ∈ fixSet (AbsForest.dropEdge H a α ha' hy') ϕ a ∨
      v ∈ fixSet (AbsForest.dropEdge H a α ha' hy') ϕ y := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hv | ⟨w, hw, hwv⟩
  · rcases delc_mem_treeComp_dropEdge hay ϕ hv with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · by_cases he : (w = a ∧ v = y) ∨ (w = y ∧ v = a)
    · rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr (Or.inl (mem_treeComp_self _ _ _))
      · exact Or.inl (Or.inl (mem_treeComp_self _ _ _))
    · have hG := (delc_adj_dropEdge (ha' := ha') (hy' := hy') hay).2 ⟨hwv, he⟩
      rcases delc_mem_treeComp_dropEdge hay ϕ hw with h | h
      · exact Or.inl (Or.inr ⟨w, h, hG⟩)
      · exact Or.inr (Or.inr ⟨w, h, hG⟩)

end DropEdgeGraph

section GoodPart

/-! ### The good part: coefficient spaces after deleting `ay` -/

variable {m : ℕ} {X : Type} [Fintype X]

/-- A function fixed at `r` and vanishing unless the boundary vertices of the component of `r` lie
in `C^tree_r` belongs to the coefficient spaces of the component of `r` (the first part of the
proof of `RootFixed.mem_coefS`). -/
private theorem delc_mem_compCoef_of_root {G : AbsForest n m} {F : Finset (Fin m)} {r c : Fin m}
    (hc : c ∈ G.comp r) {h : (Fin m → Pt n) → EuclideanSpace ℂ X} (hh : FixedFun G r r h)
    (hbd : ∀ ϕ, h ϕ ≠ 0 → F ∩ G.comp r ⊆ treeComp G ϕ r) : h ∈ compCoef G F c X := by
  obtain ⟨g, hg⟩ := hh
  have hcc : G.comp c = G.comp r := comp_eq_of_mem hc
  have hout : outside G c = outside G r := by
    funext ϕ v
    simp only [outside, hcc]
  by_cases hne : (F ∩ G.comp c).Nonempty
  · rw [mem_compCoef_of_nonempty hne]
    set c' := (F ∩ G.comp c).min' hne with hc'
    refine ⟨fun ϕ => if r ∈ treeComp G ϕ c' then h ϕ else 0,
      ⟨fun w o => if r ∈ w.1 then g w o else 0, fun ϕ => ?_⟩, fun ϕ => ?_⟩
    · change (if r ∈ treeComp G ϕ c' then h ϕ else 0) =
        if r ∈ (fixedData G ϕ c').1 then g (fixedData G ϕ c') (outside G c ϕ) else 0
      change _ = if r ∈ treeComp G ϕ c' then _ else _
      split_ifs with hr
      · rw [hg ϕ, fixedData_eq_of_mem hr, hout]
      · rfl
    · by_cases hf : h ϕ = 0
      · simp [hf]
      · have hsub := hbd ϕ hf
        have hc'm : c' ∈ treeComp G ϕ r := by
          have hmem : c' ∈ F ∩ G.comp c := Finset.min'_mem _ hne
          rw [hcc] at hmem
          exact hsub hmem
        have heq := treeComp_eq_of_mem hc'm
        have hr : r ∈ treeComp G ϕ c' := by rw [heq]; exact mem_treeComp_self G ϕ r
        have hsub' : F ∩ G.comp c ⊆ treeComp G ϕ c' := by rw [heq, hcc]; exact hsub
        rw [ite_eq_left hsub']
        exact (ite_eq_left hr).symm
  · rw [mem_compCoef_of_not_nonempty hne]
    refine ⟨fun u => if u = r then h else 0, fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u = r
      · subst hu
        refine ⟨g, fun ϕ => ?_⟩
        simp only [ite_true]
        rw [hg ϕ, hout]
      · simp only [hu, ite_false]
        exact FixedFun.zero G c u
    · rw [Finset.sum_eq_single r (fun u _ hu => by simp [hu])
        (fun hr => absurd (hcc ▸ mem_comp_self G r) hr)]
      simp

private theorem delc_min'_congr {s t : Finset (Fin m)} (h : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) : s.min' hs = t.min' ht := by
  subst h
  rfl

variable {H : AbsForest n m} {a y : Fin m} {α : Color}
  {ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none}
  {hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none}

/-- **Fixed data after deleting `ay`**: a function of `W^fix_a(H)` and the outside of the
component of `a` in `H`, times `κ_α(ϕ a, ϕ y)`, is a function of `W^fix_r` and the outside of the
component of `r` in `H⁻`, for `r = a` and for `r = y`. -/
private theorem delc_fixedFun_dropEdge (hay : H.nb a α = some y) {r r' : Fin m}
    (hrr : (r = a ∧ r' = y) ∨ (r = y ∧ r' = a))
    {fa : (Fin m → Pt n) → EuclideanSpace ℂ X} (hfa : FixedFun H a a fa) :
    FixedFun (AbsForest.dropEdge H a α ha' hy') r r
      (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) := by
  have hdisj : ∀ v, v ∈ (AbsForest.dropEdge H a α ha' hy').comp r →
      v ∈ (AbsForest.dropEdge H a α ha' hy').comp r' → False := by
    intro v h1 h2
    rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact delc_comp_disjoint hay h1 h2
    · exact delc_comp_disjoint hay h2 h1
  have hr'r : r' ∉ (AbsForest.dropEdge H a α ha' hy').comp r := fun h =>
    hdisj r' h (mem_comp_self _ r')
  have hsub : (AbsForest.dropEdge H a α ha' hy').comp r ⊆ H.comp a :=
    delc_comp_dropEdge_subset hay (hrr.imp (fun h => h.1) (fun h => h.1))
  refine delc_fixedFun_of_det fun ϕ ψ h1 h2 => ?_
  have E1 := delc_eqOn_fixSet h1
  have E2 := delc_outside_eq_iff.1 h2
  have hrfix : r ∈ fixSet (AbsForest.dropEdge H a α ha' hy') ψ r :=
    treeComp_subset_fixSet _ ψ r (mem_treeComp_self _ ψ r)
  have hay' : ϕ a = ψ a ∧ ϕ y = ψ y := by
    rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨E1 _ hrfix, E2 _ hr'r⟩
    · exact ⟨E2 _ hr'r, E1 _ hrfix⟩
  have hout : outside H a ϕ = outside H a ψ :=
    delc_outside_eq_iff.2 fun v hv => E2 v fun h => hv (hsub h)
  have hfd : fixedData H ϕ a = fixedData H ψ a := by
    refine fixedData_eq_of_eqOn_fixSet fun v hv => ?_
    rcases delc_mem_fixSet_dropEdge (ha' := ha') (hy' := hy') hay ψ hv with h | h
    · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact E1 v h
      · exact E2 v fun h' => hdisj v h' (fixSet_subset_comp _ ψ _ h)
    · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact E2 v fun h' => hdisj v h' (fixSet_subset_comp _ ψ _ h)
      · exact E1 v h
  simp only [hay'.1, hay'.2, delc_det_of_fixedFun hfa hfd hout]

/-- The boundary condition after deleting `ay`. -/
private theorem delc_bd_dropEdge (hay : H.nb a α = some y) {r r' : Fin m}
    (hrr : (r = a ∧ r' = y) ∨ (r = y ∧ r' = a)) {F : Finset (Fin m)} {ϕ : Fin m → Pt n}
    (hsub : F ∩ H.comp a ⊆ treeComp H ϕ a) :
    F ∩ (AbsForest.dropEdge H a α ha' hy').comp r ⊆
      treeComp (AbsForest.dropEdge H a α ha' hy') ϕ r := by
  intro v hv
  rw [Finset.mem_inter] at hv
  have hvr := hv.2
  have hvH : v ∈ H.comp a :=
    delc_comp_dropEdge_subset hay (hrr.imp (fun h => h.1) (fun h => h.1)) hvr
  have hvt := hsub (Finset.mem_inter.2 ⟨hv.1, hvH⟩)
  have hT : ∀ u, treeComp (AbsForest.dropEdge H a α ha' hy') ϕ u ⊆
      (AbsForest.dropEdge H a α ha' hy').comp u := fun u =>
    (treeComp_subset_fixSet _ ϕ u).trans (fixSet_subset_comp _ ϕ u)
  rcases delc_mem_treeComp_dropEdge (ha' := ha') (hy' := hy') hay ϕ hvt with h | h
  · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (delc_comp_disjoint hay (hT _ h) hvr).elim
  · rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (delc_comp_disjoint hay hvr (hT _ h)).elim
    · exact h

/-- The coefficient spaces of the other components are unchanged by deleting `ay`. -/
private theorem delc_compCoef_dropEdge_of_not_mem (hay : H.nb a α = some y)
    {F : Finset (Fin m)} {c : Fin m} (hc : c ∉ H.comp a)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    f ∈ compCoef (AbsForest.dropEdge H a α ha' hy') F c X := by
  have hcomp := delc_comp_dropEdge_of_not_mem (ha' := ha') (hy' := hy') hay hc
  have hout := delc_outside_dropEdge_of_not_mem (ha' := ha') (hy' := hy') hay hc
  have hfix : ∀ u ∈ H.comp c, ∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H c u k →
      FixedFun (AbsForest.dropEdge H a α ha' hy') c u k := by
    intro u hu k ⟨k', hk'⟩
    have hua : u ∉ H.comp a := delc_not_mem_comp_of_not_mem hc hu
    exact ⟨k', fun ϕ => by rw [hk', delc_fixedData_dropEdge_of_not_mem hay hua, hout]⟩
  by_cases hne : (F ∩ H.comp c).Nonempty
  · have hne' : (F ∩ (AbsForest.dropEdge H a α ha' hy').comp c).Nonempty := by rwa [hcomp]
    obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_nonempty hne).1 hf
    have hmin : (F ∩ (AbsForest.dropEdge H a α ha' hy').comp c).min' hne' =
        (F ∩ H.comp c).min' hne := delc_min'_congr (by rw [hcomp]) _ _
    have hmc : (F ∩ H.comp c).min' hne ∈ H.comp c := (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
    refine (mem_compCoef_of_nonempty hne').2 ⟨g, ?_, fun ϕ => ?_⟩
    · rw [hmin]
      exact hfix _ hmc g hg
    · rw [hfg ϕ, hmin, hcomp,
        delc_treeComp_dropEdge_of_not_mem hay (delc_not_mem_comp_of_not_mem hc hmc) ϕ]
  · have hne' : ¬ (F ∩ (AbsForest.dropEdge H a α ha' hy').comp c).Nonempty := by rwa [hcomp]
    obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hne).1 hf
    refine (mem_compCoef_of_not_nonempty hne').2
      ⟨fun u => if u ∈ H.comp c then g u else fun _ => 0, fun u => ?_, fun ϕ => ?_⟩
    · by_cases hu : u ∈ H.comp c
      · simp only [hu, ite_true]
        exact hfix u hu _ (hg u)
      · simp only [hu]
        exact FixedFun.zero _ c u
    · rw [hfg ϕ, hcomp]
      exact Finset.sum_congr rfl fun u hu => by simp [hu]

/-- Multiplying by the kernel of `ay` keeps the coefficient spaces of the other components. -/
private theorem delc_kappa_smul_compCoef (hay : H.nb a α = some y) {F : Finset (Fin m)}
    {c : Fin m} (hc : c ∉ H.comp a) {fa : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hfa : fa ∈ compCoef H F c X) :
    (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) ∈ compCoef H F c X := by
  have ha : a ∉ H.comp c := fun h =>
    delc_not_mem_comp_of_not_mem hc h (mem_comp_self H a)
  have hy : y ∉ H.comp c := fun h =>
    delc_not_mem_comp_of_not_mem hc h (mem_comp_of_adj (mem_comp_self H a) (delc_adj_ay hay))
  have h1 := compCoef_smul_outside (fun o => (o a).elim 0 fun x => (o y).elim 0 fun z =>
    ((kappa ℓ α x z : ℝ) : ℂ)) hfa
  convert h1 using 2 with ϕ
  simp [outside, ha, hy]

/-- **The good part of Case 1**: a coefficient fixed at `a` for the pattern `F`, multiplied by
the kernel of the deleted edge `ay`, lies in the coefficient space of `H` minus `ay`. -/
private theorem delc_mem_coefS_dropEdge (hay : H.nb a α = some y) {F : Finset (Fin m)}
    {fa : (Fin m → Pt n) → EuclideanSpace ℂ X} (hfa : FixedFun H a a fa)
    (hbd : ∀ ϕ, fa ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a)
    (hother : ∀ c ∉ H.comp a, fa ∈ compCoef H F c X) :
    (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) ∈
      coefS (AbsForest.dropEdge H a α ha' hy') F X := by
  refine Submodule.mem_iInf _ |>.2 fun c => ?_
  have hbd' : ∀ {r r' : Fin m}, ((r = a ∧ r' = y) ∨ (r = y ∧ r' = a)) → ∀ ϕ,
      ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ ≠ 0 →
      F ∩ (AbsForest.dropEdge H a α ha' hy').comp r ⊆
        treeComp (AbsForest.dropEdge H a α ha' hy') ϕ r :=
    fun hrr ϕ hne => delc_bd_dropEdge hay hrr (hbd ϕ (right_ne_zero_of_smul hne))
  by_cases hc : c ∈ H.comp a
  · rcases delc_mem_comp_dropEdge (ha' := ha') (hy' := hy') hay hc with hca | hcy
    · exact delc_mem_compCoef_of_root hca
        (delc_fixedFun_dropEdge hay (Or.inl ⟨rfl, rfl⟩) hfa) (hbd' (Or.inl ⟨rfl, rfl⟩))
    · exact delc_mem_compCoef_of_root hcy
        (delc_fixedFun_dropEdge hay (Or.inr ⟨rfl, rfl⟩) hfa) (hbd' (Or.inr ⟨rfl, rfl⟩))
  · exact delc_compCoef_dropEdge_of_not_mem hay hc (delc_kappa_smul_compCoef hay hc (hother c hc))

end GoodPart

section Bounds

/-! ### The split and the bound (67) -/

variable {m : ℕ} {X : Type} [Fintype X]

/-- **Orthogonal expansion** of a Lemma 4.4 decomposition, weighted by a function of the fixed
data of the root and the outside of its component. -/
private theorem delc_orth_expand {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (hdec : IsWeldDecomp ℓ H B F a f fv)
    (ψ : FixedData n m → (Fin m → Option (Pt n)) → ℝ) {S : Finset (Fin m)}
    (hS : S ⊆ H.comp a) :
    ∑ ϕ, condDist ℓ H B F ϕ * ψ (fixedData H ϕ a) (outside H a ϕ) * ‖∑ v ∈ S, fv v ϕ‖ ^ 2 =
      ∑ v ∈ S, ∑ ϕ, condDist ℓ H B F ϕ * ψ (fixedData H ϕ a) (outside H a ϕ) * ‖fv v ϕ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hn2 : ∀ x : EuclideanSpace ℂ X, ((‖x‖ : ℝ) : ℂ) ^ 2 = ⟪x, x⟫_ℂ := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have hterm : ∀ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) *
      ((ψ (fixedData H ϕ a) (outside H a ϕ) : ℝ) : ℂ) * ((‖∑ v ∈ S, fv v ϕ‖ : ℝ) : ℂ) ^ 2 =
        ∑ v ∈ S, ∑ w ∈ S, ((condDist ℓ H B F ϕ : ℝ) : ℂ) *
          ((ψ (fixedData H ϕ a) (outside H a ϕ) : ℝ) : ℂ) * ⟪fv v ϕ, fv w ϕ⟫_ℂ := by
    intro ϕ
    rw [hn2, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inner_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ϕ _ => hterm ϕ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun ϕ _ => ?_
    rw [hn2]
  · intro w hw hwv
    exact weldDecomp_orthogonal hdec (hS hv) (hS hw) (Ne.symm hwv)
      (fun W o => ((ψ W o : ℝ) : ℂ))
  · intro hv'
    exact absurd hv hv'

/-- A weighted bound that holds on each class of `FixedEv` for a function constant on the
classes holds globally. -/
private theorem delc_weighted_le_of_class (H : AbsForest n m) (u : Fin m)
    (μ w : (Fin m → Pt n) → ℝ) (C : ℝ) (k : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (hk : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ → k ϕ = k ϕ₀)
    (hcl : ∀ ϕ₀, k ϕ₀ ≠ 0 → ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * w ϕ else 0) ≤
      C * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) :
    ∑ ϕ, μ ϕ * w ϕ * ‖k ϕ‖ ^ 2 ≤ C * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := by
  refine delc_sum_le_of_fixedEv H u _ _ C fun ϕ₀ => ?_
  have h1 : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * w ϕ * ‖k ϕ‖ ^ 2 else 0) =
      ‖k ϕ₀‖ ^ 2 * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * w ϕ else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with h
    · rw [hk ϕ₀ ϕ h]
      ring
    · rw [mul_zero]
  have h2 : ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * ‖k ϕ‖ ^ 2 else 0) =
      ‖k ϕ₀‖ ^ 2 * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs with h
    · rw [hk ϕ₀ ϕ h]
      ring
    · rw [mul_zero]
  rw [h1, h2]
  by_cases h0 : k ϕ₀ = 0
  · simp [h0]
  · calc ‖k ϕ₀‖ ^ 2 * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * w ϕ else 0)
        ≤ ‖k ϕ₀‖ ^ 2 * (C * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) :=
          mul_le_mul_of_nonneg_left (hcl ϕ₀ h0) (sq_nonneg _)
      _ = C * (‖k ϕ₀‖ ^ 2 * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) := by ring

/-- **(67) on one class of `FixedEv`**: if `a` is not in the tree component of `u`, the expected
largest kernel at `ϕ a` is at most `32 (ℓ + 1)/N` (Lemma 4.3 when `a` is free, `≤ 4/N` when `a` sits
across a weld). -/
private theorem delc_class_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    (F : Finset (Fin m)) (α : Color) (ϕ₀ : Fin m → Pt n) (u : Fin m)
    (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a : Fin m} (ha : a ∈ H.comp u)
    (ha' : a ∉ treeComp H ϕ₀ u) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ * insKappaMax ℓ α (ϕ a) else 0) ≤
      32 * ((ℓ : ℝ) + 1) / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hC4 : (4 : ℝ) / 2 ^ n ≤ 32 * ((ℓ : ℝ) + 1) / 2 ^ n := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  by_cases hfix : a ∈ fixSet H ϕ₀ u
  · have hw : ϕ₀ a ∈ weldPts n := delc_weld_of_mem_fixSet hfix ha'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ϕ _ => ?_
    split_ifs with h
    · have hϕa : ϕ a = ϕ₀ a := (fixedEv_iff.1 h).1 a hfix
      rw [hϕa, mul_comm]
      exact mul_le_mul_of_nonneg_right ((insKappaMax_le_of_weld hn hℓ2 hℓn α hw).trans hC4)
        (del_condDist_nonneg _ _ _ _)
    · rw [mul_zero]
  · have hpt := fun x => lemma_4_3_point hn hℓ2 hℓn hB H hm F ϕ₀ u hF ha hfix x
    set mass := ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 with hmass_def
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun ϕ _ => by
      split_ifs
      · exact del_condDist_nonneg _ _ _ _
      · exact le_rfl
    calc ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ * insKappaMax ℓ α (ϕ a) else 0)
        = ∑ x, insKappaMax ℓ α x *
            ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          rw [Finset.sum_eq_single (ϕ a)]
          · by_cases h : FixedEv H ϕ₀ u ϕ
            · simp [h, mul_comm]
            · simp [h]
          · intro x _ hx
            rw [ite_eq_right fun h => hx h.2.symm, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ x, insKappaMax ℓ α x * (8 / 2 ^ n * mass) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x) (insKappaMax_nonneg α x)
      _ = (∑ x, insKappaMax ℓ α x) * (8 / 2 ^ n) * mass := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (4 * ℓ + 4) * (8 / 2 ^ n) * mass := by
          gcongr
          exact sum_insKappaMax_le α
      _ = 32 * ((ℓ : ℝ) + 1) / 2 ^ n * mass := by ring

end Bounds

/-- `del_keep_coef` when the component of `a` has no boundary vertex: the root term of
Lemma 4.4 at `a`. -/
private theorem delc_keep_coef_empty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) {m : ℕ} (H : AbsForest n m)
    (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m)) {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none)
    (hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none)
    {X : Type} [Fintype X] {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hne : ¬ (F ∩ H.comp a).Nonempty) :
    ∃ fa g : (Fin m → Pt n) → EuclideanSpace ℂ X, (∀ ϕ, f ϕ = fa ϕ + g ϕ) ∧
      ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 ≤ ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 ∧
      (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) ∈
        coefS (AbsForest.dropEdge H a α ha' hy') F X ∧
      ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g ϕ‖ ^ 2 ≤
        32 * ((ℓ : ℝ) + 1) / 2 ^ n * ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  have hFe : F ∩ H.comp a = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
  have hdisj : Disjoint F (H.comp a) := Finset.disjoint_iff_inter_eq_empty.2 hFe
  obtain ⟨fv, hdec, hfv⟩ :=
    lemma_4_4 (ℓ := ℓ) H B F a hdisj ((Submodule.mem_iInf _).1 hf a)
  have hμ : ∀ ϕ, 0 ≤ condDist ℓ H B F ϕ := del_condDist_nonneg H B F
  have haU : a ∈ H.comp a := mem_comp_self H a
  -- on the support of `μ`, `g = ∑_{v ≠ a} f_v`
  have hgsupp : ∀ ϕ (c : ℝ), condDist ℓ H B F ϕ * c * ‖f ϕ - fv a ϕ‖ ^ 2 =
      condDist ℓ H B F ϕ * c * ‖∑ v ∈ (H.comp a).erase a, fv v ϕ‖ ^ 2 := by
    intro ϕ c
    rcases (hμ ϕ).lt_or_eq with hpos | h0
    · rw [hdec.1 ϕ hpos, ← Finset.add_sum_erase _ _ haU, add_sub_cancel_left]
    · rw [← h0, zero_mul, zero_mul, zero_mul]
  have hfsupp : ∀ ϕ, condDist ℓ H B F ϕ * 1 * ‖f ϕ‖ ^ 2 =
      condDist ℓ H B F ϕ * 1 * ‖∑ v ∈ H.comp a, fv v ϕ‖ ^ 2 := by
    intro ϕ
    rcases (hμ ϕ).lt_or_eq with hpos | h0
    · rw [hdec.1 ϕ hpos]
    · rw [← h0, zero_mul, zero_mul, zero_mul]
  have e1 := delc_orth_expand hdec (fun _ _ => 1) (Finset.erase_subset a (H.comp a))
  have e2 := delc_orth_expand hdec (fun _ _ => 1) (subset_refl (H.comp a))
  have hgnorm : ‖weightMap (condDist ℓ H B F) X (fun ϕ => f ϕ - fv a ϕ)‖ ^ 2 =
      ∑ v ∈ (H.comp a).erase a, ∑ ϕ, condDist ℓ H B F ϕ * 1 * ‖fv v ϕ‖ ^ 2 := by
    rw [delc_norm_sq_weightMap hμ, ← e1]
    exact Finset.sum_congr rfl fun ϕ _ => by simpa only [mul_one] using hgsupp ϕ 1
  refine ⟨fv a, fun ϕ => f ϕ - fv a ϕ, fun ϕ => (add_sub_cancel _ _).symm, ?_, ?_, ?_⟩
  · -- the norm of `g`
    rw [hgnorm, delc_norm_sq_weightMap hμ]
    have hf2 : ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 =
        ∑ v ∈ H.comp a, ∑ ϕ, condDist ℓ H B F ϕ * 1 * ‖fv v ϕ‖ ^ 2 := by
      rw [← e2]
      exact Finset.sum_congr rfl fun ϕ _ => by simpa only [mul_one] using hfsupp ϕ
    rw [hf2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a _) fun v _ _ =>
      Finset.sum_nonneg fun ϕ _ => mul_nonneg (mul_nonneg (hμ ϕ) zero_le_one) (sq_nonneg _)
  · -- the good part
    refine delc_mem_coefS_dropEdge hay (hdec.2.1 a haU) (fun ϕ _ => ?_)
      (fun c _ => hfv c ((Submodule.mem_iInf _).1 hf c) a haU)
    rw [hFe]
    exact Finset.empty_subset _
  · -- the bound (67)
    set ψw : FixedData n m → (Fin m → Option (Pt n)) → ℝ :=
      fun w _ => (w.2 a).elim 0 (insKappaMax ℓ α) with hψw
    have hwψ : ∀ ϕ, insKappaMax ℓ α (ϕ a) = ψw (fixedData H ϕ a) (outside H a ϕ) := by
      intro ϕ
      have ha : a ∈ fixSet H ϕ a := treeComp_subset_fixSet H ϕ a (mem_treeComp_self H ϕ a)
      simp [hψw, fixedData, ha]
    have e3 := delc_orth_expand hdec ψw (Finset.erase_subset a (H.comp a))
    rw [hgnorm, Finset.mul_sum]
    calc ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖f ϕ - fv a ϕ‖ ^ 2
        ≤ ∑ ϕ, condDist ℓ H B F ϕ * ψw (fixedData H ϕ a) (outside H a ϕ) *
            ‖f ϕ - fv a ϕ‖ ^ 2 := by
          refine Finset.sum_le_sum fun ϕ _ => ?_
          rw [← hwψ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (kappa_le_insKappaMax _ _ _) (hμ ϕ)) (sq_nonneg _)
      _ = ∑ v ∈ (H.comp a).erase a, ∑ ϕ, condDist ℓ H B F ϕ *
            ψw (fixedData H ϕ a) (outside H a ϕ) * ‖fv v ϕ‖ ^ 2 := by
          rw [← e3]
          exact Finset.sum_congr rfl fun ϕ _ => hgsupp ϕ _
      _ ≤ ∑ v ∈ (H.comp a).erase a, 32 * ((ℓ : ℝ) + 1) / 2 ^ n *
            ∑ ϕ, condDist ℓ H B F ϕ * 1 * ‖fv v ϕ‖ ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hva, hvU⟩ := Finset.mem_erase.1 hv
          have hcv : H.comp v = H.comp a := comp_eq_of_mem hvU
          simp only [mul_one, ← hwψ]
          refine delc_weighted_le_of_class H v (condDist ℓ H B F)
            (fun ϕ => insKappaMax ℓ α (ϕ a)) _ (fv v) (fun ϕ₀ ϕ h => ?_) (fun ϕ₀ h0 => ?_)
          · refine delc_det_of_fixedFun (hdec.2.1 v hvU) h.1 (delc_outside_eq_iff.2 fun z hz => ?_)
            exact h.2 z (by rw [hcv]; exact hz)
          · have hcw := hdec.2.2.1 v hvU hva ϕ₀ h0
            refine delc_class_bound hn hℓ2 hℓn hB H hm F α ϕ₀ v ?_ (by rw [hcv]; exact haU)
              (delc_root_not_mem_treeComp hvU hva hcw)
            rw [hcv, hFe]
            exact Finset.empty_subset _

/-- `del_keep_coef` when the component of `a` has a boundary vertex (`c₀` the least one): the part
where `a` is in the tree component of `c₀`. -/
private theorem delc_keep_coef_nonempty (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) {m : ℕ} (H : AbsForest n m)
    (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m)) {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none)
    (hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none)
    {X : Type} [Fintype X] {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hne : (F ∩ H.comp a).Nonempty) :
    ∃ fa g : (Fin m → Pt n) → EuclideanSpace ℂ X, (∀ ϕ, f ϕ = fa ϕ + g ϕ) ∧
      ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 ≤ ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 ∧
      (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) ∈
        coefS (AbsForest.dropEdge H a α ha' hy') F X ∧
      ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g ϕ‖ ^ 2 ≤
        32 * ((ℓ : ℝ) + 1) / 2 ^ n * ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  set c₀ := (F ∩ H.comp a).min' hne with hc₀
  have hc₀U : c₀ ∈ H.comp a := (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
  have hcomp₀ : H.comp c₀ = H.comp a := comp_eq_of_mem hc₀U
  obtain ⟨g₀, hg₀, hfg₀⟩ := (mem_compCoef_of_nonempty hne).1 ((Submodule.mem_iInf _).1 hf a)
  have hμ : ∀ ϕ, 0 ≤ condDist ℓ H B F ϕ := del_condDist_nonneg H B F
  have hsymm : ∀ ϕ, a ∈ treeComp H ϕ c₀ ↔ c₀ ∈ treeComp H ϕ a := by
    intro ϕ
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hfconst : ∀ ϕ ψ, fixedData H ϕ c₀ = fixedData H ψ c₀ → outside H a ϕ = outside H a ψ →
      f ϕ = f ψ := by
    intro ϕ ψ h1 h2
    have ht : treeComp H ϕ c₀ = treeComp H ψ c₀ := congrArg Prod.fst h1
    rw [hfg₀ ϕ, hfg₀ ψ, ht, delc_det_of_fixedFun hg₀ h1 h2]
  refine ⟨fun ϕ => if a ∈ treeComp H ϕ c₀ then f ϕ else 0,
    fun ϕ => if a ∈ treeComp H ϕ c₀ then 0 else f ϕ, fun ϕ => ?_, ?_, ?_, ?_⟩
  · beta_reduce
    split_ifs <;> simp
  · -- the norm of `g`
    rw [delc_norm_sq_weightMap hμ, delc_norm_sq_weightMap hμ]
    refine Finset.sum_le_sum fun ϕ _ => ?_
    split_ifs
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (hμ ϕ) (sq_nonneg _)
    · exact le_rfl
  · -- the good part
    refine delc_mem_coefS_dropEdge hay ?_ ?_ ?_
    · refine delc_fixedFun_of_det fun ϕ ψ h1 h2 => ?_
      have ht : treeComp H ϕ a = treeComp H ψ a := congrArg Prod.fst h1
      by_cases hin : a ∈ treeComp H ϕ c₀
      · have hc₀a : c₀ ∈ treeComp H ϕ a := (hsymm ϕ).1 hin
        have hc₀a' : c₀ ∈ treeComp H ψ a := by rw [← ht]; exact hc₀a
        have hin' : a ∈ treeComp H ψ c₀ := (hsymm ψ).2 hc₀a'
        simp only [hin, hin', ite_true]
        exact hfconst ϕ ψ (by rw [fixedData_eq_of_mem hc₀a, fixedData_eq_of_mem hc₀a', h1]) h2
      · have hin' : a ∉ treeComp H ψ c₀ := by
          rw [hsymm, ← ht, ← hsymm]
          exact hin
        simp only [hin, hin', ite_false]
    · intro ϕ hne'
      have hin : a ∈ treeComp H ϕ c₀ := by
        by_contra h
        exact hne' (by simp [h])
      have hfne : f ϕ ≠ 0 := by
        intro h
        exact hne' (by simp [h])
      have hsub : F ∩ H.comp a ⊆ treeComp H ϕ c₀ := by
        by_contra h
        exact hfne (by rw [hfg₀ ϕ, ite_eq_right h])
      rwa [← treeComp_eq_of_mem hin] at hsub
    · intro c hc
      have h1 := compCoef_smul_outside (fun o => if ∃ ψ, outside H c ψ = o ∧
        a ∈ treeComp H ψ c₀ then (1 : ℂ) else 0) ((Submodule.mem_iInf _).1 hf c)
      convert h1 using 2 with ϕ
      have hiff : (∃ ψ, outside H c ψ = outside H c ϕ ∧ a ∈ treeComp H ψ c₀) ↔
          a ∈ treeComp H ϕ c₀ := by
        constructor
        · rintro ⟨ψ, hψ, ha⟩
          have heq : treeComp H ψ c₀ = treeComp H ϕ c₀ := treeComp_congr fun v hv =>
            delc_outside_eq_iff.1 hψ v fun h =>
              delc_not_mem_comp_of_not_mem hc h (by rw [← hcomp₀]; exact hv)
          rwa [heq] at ha
        · exact fun h => ⟨ϕ, rfl, h⟩
      by_cases h : a ∈ treeComp H ϕ c₀ <;> simp [h, hiff]
  · -- the bound (67)
    rw [delc_norm_sq_weightMap hμ]
    refine (Finset.sum_le_sum fun ϕ _ => ?_).trans (delc_weighted_le_of_class H c₀
      (condDist ℓ H B F) (fun ϕ => insKappaMax ℓ α (ϕ a)) _ _ (fun ϕ₀ ϕ h => ?_)
      (fun ϕ₀ h0 => ?_))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (kappa_le_insKappaMax _ _ _) (hμ ϕ)) (sq_nonneg _)
    · have ht : treeComp H ϕ c₀ = treeComp H ϕ₀ c₀ := congrArg Prod.fst h.1
      have ho : outside H a ϕ = outside H a ϕ₀ :=
        delc_outside_eq_iff.2 fun z hz => h.2 z (by rw [hcomp₀]; exact hz)
      simp only [ht, hfconst ϕ ϕ₀ h.1 ho]
    · have hin : a ∉ treeComp H ϕ₀ c₀ := by
        intro h
        exact h0 (by simp [h])
      have hfne : f ϕ₀ ≠ 0 := by
        intro h
        exact h0 (by simp [h])
      have hsub : F ∩ H.comp a ⊆ treeComp H ϕ₀ c₀ := by
        by_contra h
        exact hfne (by rw [hfg₀ ϕ₀, ite_eq_right h])
      exact delc_class_bound hn hℓ2 hℓn hB H hm F α ϕ₀ c₀ (by rw [hcomp₀]; exact hsub)
        (by rw [hcomp₀]; exact mem_comp_self H a) hin

end

/-- **Case 1, coefficient level** (proof-route helper of `del_keep_shape`): the split [WT26, (65)]
of a coefficient function `f ∈ S(H, F)` at the queried vertex `a`, `f = f_a + g`, with
`‖√μ g‖ ≤ ‖√μ f‖`, the good part `κ(ϕ a, ϕ y) f_a` in the coefficient space of
`H⁻ = AbsForest.dropEdge H a α` (same pattern `F`), and the (67)-type bound
`∑_ϕ μ(ϕ) κ_α(ϕ a, ϕ y) ‖g(ϕ)‖² ≤ 32 (ℓ + 1)/N ‖√μ g‖²`.

Proof route: `f_a` = the root term of Lemma 4.4 at `a` (`lemma_4_4`, `F ∩ U_i = ∅`), resp.
`1[a ∈ C^tree_c] f` (`F ∩ U_i ≠ ∅`, `c` = least element of `F ∩ U_i`); `g = f − f_a`;
Pythagoras by `weldDecomp_orthogonal` resp. disjoint supports. Good part: in `H⁻` the components of
`a` and `y` (`U_a⁻ ∪ U_y⁻ = U_i`); the fixed data `W^fix_a(H)` is a function of `W^fix_a(H⁻)` and
`ϕ|_{U_y⁻}` (resp. of `W^fix_y(H⁻)` and `ϕ|_{U_a⁻}`): `C^tree_a(H) = C^tree_a(H⁻) ∪ C^tree_y(H⁻)`
for a
tree edge, `= C^tree_a(H⁻)` with `y` just across for a weld; on the support of `f_a`,
`F ∩ U_a⁻ ⊆ C^tree_a(H⁻)` and `F ∩ U_y⁻ ⊆ C^tree_y(H⁻)` (empty for a weld edge); the other
components,
their fixed data and outsides are unchanged (`compCoef_smul_outside`, `FixedFun.smul_fixed`).
(67): on each term of `g`, `a` is free given the term's fixed data and the outside
(`lemma_4_3_point`: `∑_ϕ μ 1[FixedEv] w(ϕ a) ≤ 8/N ∑_x w(x) · mass`, with
`w = max_z κ_α(·, z) = 1/s` and `∑_x 1/s(x) ≤ 4ℓ + 4` by `card_slot_le`), or sits across a weld
(`card_edgeSet_of_weldPts`: `1/s ≤ 4/N`); the terms stay orthogonal after multiplication by a
function of `ϕ a` (`weldDecomp_orthogonal`). -/
theorem del_keep_coef (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) {m : ℕ} (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    (F : Finset (Fin m)) {a y : Fin m} {α : Color} (hay : H.nb a α = some y)
    (ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none)
    (hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none)
    {X : Type} [Fintype X] {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    ∃ fa g : (Fin m → Pt n) → EuclideanSpace ℂ X, (∀ ϕ, f ϕ = fa ϕ + g ϕ) ∧
      ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 ≤ ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 ∧
      (fun ϕ => ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa ϕ) ∈
        coefS (AbsForest.dropEdge H a α ha' hy') F X ∧
      ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g ϕ‖ ^ 2 ≤
        32 * ((ℓ : ℝ) + 1) / 2 ^ n * ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  by_cases hne : (F ∩ H.comp a).Nonempty
  · exact delc_keep_coef_nonempty hn hℓ2 hℓn hB H hm F hay ha' hy' hf hne
  · exact delc_keep_coef_empty hn hℓ2 hℓn hB H hm F hay ha' hy' hf hne

/-- **Case 1 of the deletion estimate, one shape** [WT26, proof of Lemma 4.6, "Suppose that after
deleting the edge `ay`, the endpoint `y` remains", (68)]. Let `H` be a forest with at most `t + 1`
records in which the queried vertex `a` (labelled `p`, `l = labelOfPt p`) has the edge `a —α— y`
and `y` keeps a label or another edge. The part `ψ_H` of `ψ` on the databases of `H` splits as
`ψ_H = z_a + z_g` (both supported on the databases of `H`) with `J† z_a ∈ G(t)` exactly and
`∑_p ‖J†|p⟩‖² |z_g(p)|² ≤ 1000 η_t² /(t + 1) ‖ψ_H‖²` (`‖J†|p⟩‖² = 1/s(x_p)`).

Proof route (see the plan at the top of the file): coefficient representation
`ψ_H = ∑_F dbMap_H(Π^{inj} √μ_F f_F)` (`exists_coef_repr`); split each `f_F = f_a + g` as in
[WT26, (65)] (Lemma 4.4 at the root `a` if `F ∩ U_i = ∅`, the indicator of `a ∈ C^tree_c`
otherwise); `z_a, z_g` the corresponding parts. With `H⁻ = H` minus the edge `ay` (same vertices),
`J† dbMap_H(ζ) = dbMap_{H⁻}(√κ_α(ϕ a, ϕ y) ζ)` for `ζ` supported on `x₀`, and
`√κ √μ^H_F = c_F κ √μ^{H⁻}_F` (`refWeight_H = refWeight_{H⁻} · κ`), so
`J† z_a = ∑_F dbMap_{H⁻}(Π^{inj} √μ^{H⁻}_F (c_F κ f_a))` with `κ f_a ∈ coefS H⁻ F` (the fixed data
of
`a` and `y` in `H⁻` determine those of `a` in `H` and `κ(ϕ a, ϕ y)`), hence in `G(t)`
(`dbMap_mem_goodSpaceW`). The weight: `∑_p ‖J†|p⟩‖² |z_g(p)|² = ‖dbMap_H(√κ ζ_g)‖² ≤
|Aut H| ∑_F ‖√κ √μ_F g_F‖²` (`norm_dbMap_sq_le`, disjoint `F`-supports), and (67) for the weight
`κ(ϕ a, ϕ y) ≤ 1/s(ϕ a)`: on each term of `g` the vertex `a` is free given the term's fixed data
(Lemma 4.3: `E[1/s(X_a)] ≤ 8/N · ∑_x 1/s(x) ≤ 8(4ℓ + 4)/N`) or sits across a weld (`s ≥ N/4`), and
the terms stay orthogonal after multiplication by functions of `X_a` (`weldDecomp_orthogonal`).
So the weight is `≤ 32 (ℓ + 1)/N · |Aut H| ∑_F ‖ξ_F‖² ≤ 64 (ℓ + 1)/N ‖ψ_H‖²`, and
`(ℓ + 1)(t + 1) ≤ n (t + 1) ≤ N η_t²`. -/
theorem del_keep_shape (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (_h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ DelKeep (ℓ := ℓ) l α p.2) ψ)
    {m : ℕ} (H : AbsForest n m) (hH : H.records ≤ t + 1) {a y : Fin m} {p : Pt n}
    (hl : l = labelOfPt p) (ha : H.lab a = some p) (hay : H.nb a α = some y)
    (hkeep : H.lab y ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y β ≠ none) :
    ∃ za zg : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)),
      diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ = za + zg ∧
      SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) za ∧
      SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) zg ∧
      ContinuousLinearMap.adjoint (edgeJ n ℓ W) za ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t ∧
      ∑ q, ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single q 1)‖ ^ 2 *
          ‖zg q‖ ^ 2 ≤
        1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) / (t + 1) *
          ‖diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ‖ ^ 2 := by
  have hℓ : ℓ + 2 ≤ n := by omega
  subst hl
  set B := bdPts n ℓ with hBdef
  have hB : IsBdSet n ℓ B := del_isBdSet_bdPts hℓ2 hℓn
  have hmrec : m ≤ 2 * (t + 1) := H.card_le_two_mul_records.trans (by omega)
  have hm : 8 * m * B.card ≤ 2 ^ n :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 8 * m ≤ 16 * (t + 2))) h16
  have hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n := by
    refine le_trans ?_ h512
    have h1 : m ^ 3 ≤ (2 * (t + 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 64 * (n + 1) * m ^ 3 ≤ 64 * (n + 1) * (2 * (t + 2)) ^ 3 := Nat.mul_le_mul_left _ h1
      _ = 512 * (n + 1) * (t + 2) ^ 3 := by ring
  obtain ⟨f, hfS, -, hrepr, hnorm⟩ := exists_coef_repr hn hℓ2 hℓn hψ H hm hm'
  have ha' : H.lab a ≠ none ∨ ∃ β, β ≠ α ∧ H.nb a β ≠ none :=
    Or.inl (by rw [ha]; exact Option.some_ne_none _)
  have hy' : ∀ y', H.nb a α = some y' → H.lab y' ≠ none ∨ ∃ β, β ≠ α ∧ H.nb y' β ≠ none := by
    intro y' h
    rw [hay] at h
    obtain rfl := Option.some.inj h
    exact hkeep
  choose fa g hfg hgn hgood hw67 using
    fun F => del_keep_coef hn hℓ2 hℓn hB H hm F hay ha' hy' (hfS F)
  choose c hc using fun F => del_condDist_dropEdge (ℓ := ℓ) (ha' := ha') (hy' := hy') hay B F
  set R := diagProj (fun q : (Fin m → Pt n) × QB n W => q.2 = x₀)
  set ψH := diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ
  have hRx : ∀ (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × QB n W)) ϕ x, x ≠ x₀ →
      R ζ (ϕ, x) = 0 := fun ζ ϕ x hx => by
    rw [diagProj_apply]
    exact ite_eq_right hx
  have hx : diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) ψH = ψH := by
    refine (supportedOn_iff_diagProj _ _).1 fun q hq => ?_
    rw [diagProj_apply]
    split_ifs with h
    · exact hsupp q fun h' => hq h'.1
    · rfl
  have hwm : ∀ F, weightMap (condDist ℓ H B F) (QB n W) (f F) =
      weightMap (condDist ℓ H B F) (QB n W) (fa F) +
        weightMap (condDist ℓ H B F) (QB n W) (g F) := fun F => by
    rw [← map_add]
    congr 1
    funext ϕ
    exact hfg F ϕ
  refine ⟨∑ F, dbMap ℓ H (QB n W)
      (R (injProj n m _ (weightMap (condDist ℓ H B F) (QB n W) (fa F)))),
    ∑ F, dbMap ℓ H (QB n W) (R (injProj n m _ (weightMap (condDist ℓ H B F) (QB n W) (g F)))),
    ?_, supportedOn_sum _ _ fun F _ => del_dbMap_supportedOn H _,
    supportedOn_sum _ _ fun F _ => del_dbMap_supportedOn H _, ?_, ?_⟩
  · rw [← hx, hrepr, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [del_dbMap_restrict, hwm F, map_add, map_add, map_add]
  · rw [map_sum]
    refine Submodule.sum_mem _ fun F _ => ?_
    rw [del_edgeJ_adjoint_dbMap_keep hq ha hay ha' hy' _ (hRx _)]
    have heq : (WithLp.toLp 2 fun q : (Fin m → Pt n) × QB n W =>
          ((Real.sqrt (kappa ℓ α (q.1 a) (q.1 y)) : ℝ) : ℂ) *
            R (injProj n m _ (weightMap (condDist ℓ H B F) (QB n W) (fa F))) q) =
        R (injProj n m _ (weightMap (condDist ℓ (AbsForest.dropEdge H a α ha' hy') B F) (QB n W)
          (fun ϕ => ((c F : ℝ) : ℂ) • ((kappa ℓ α (ϕ a) (ϕ y) : ℝ) : ℂ) • fa F ϕ))) := by
      ext ⟨ϕ, x⟩
      simp only [R, injProj, diagProj_apply]
      by_cases h1 : x = x₀
      · by_cases h2 : Function.Injective ϕ
        · simp only [h1, h2, ite_true, del_weightMap_apply, PiLp.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, hc F ϕ]
          push_cast
          ring
        · simp [h2]
      · simp [h1]
    rw [heq, ← del_dbMap_restrict, del_dbMap_injProj]
    refine diagProj_fst_mem_goodSpaceW _ _ (fun x => x = x₀) ?_
    have hrec : (AbsForest.dropEdge H a α ha' hy').records ≤ t := by
      have := records_dropEdge (ha := ha') (hy := hy') hay
      omega
    exact dbMap_mem_goodSpaceW B _ hrec F
      ⟨_, Submodule.smul_mem _ _ (hgood F), rfl⟩
  · rw [← map_sum]
    refine (del_weight_dbMap_keep hq ha hay _ fun ϕ x hx => ?_).trans ?_
    · rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun F _ => hRx _ ϕ x hx
    set ζ := fun F => R (injProj n m _ (weightMap (condDist ℓ H B F) (QB n W) (g F)))
    have hterm : ∀ F (q : (Fin m → Pt n) × QB n W),
        ‖ζ F q‖ ^ 2 ≤ condDist ℓ H B F q.1 * ‖g F q.1 q.2‖ ^ 2 := by
      rintro F ⟨ϕ, x⟩
      simp only [ζ, R, injProj, diagProj_apply]
      split_ifs
      · change ‖((Real.sqrt (condDist ℓ H B F ϕ) : ℝ) : ℂ) * g F ϕ x‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (del_condDist_nonneg _ _ _ _)]
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (del_condDist_nonneg _ _ _ _) (sq_nonneg _)
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (del_condDist_nonneg _ _ _ _) (sq_nonneg _)
    have hdisjF : ∀ q, ∀ F₁ ∈ Finset.univ, ∀ F₂ ∈ Finset.univ, F₁ ≠ F₂ →
        ζ F₁ q = 0 ∨ ζ F₂ q = 0 := by
      intro q F₁ _ F₂ _ hF
      by_contra h
      simp only [not_or] at h
      have h1 : bdSet B q.1 = F₁ := by
        by_contra h'
        apply h.1
        have := hterm F₁ q
        rw [del_condDist_eq_zero h', zero_mul] at this
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
      have h2 : bdSet B q.1 = F₂ := by
        by_contra h'
        apply h.2
        have := hterm F₂ q
        rw [del_condDist_eq_zero h', zero_mul] at this
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
      exact hF (h1.symm.trans h2)
    have hsum : ∑ q, kappa ℓ α (q.1 a) (q.1 y) * ‖(∑ F, ζ F) q‖ ^ 2 ≤
        ∑ F, ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g F ϕ‖ ^ 2 := by
      calc ∑ q, kappa ℓ α (q.1 a) (q.1 y) * ‖(∑ F, ζ F) q‖ ^ 2
          ≤ ∑ q : (Fin m → Pt n) × QB n W, ∑ F, kappa ℓ α (q.1 a) (q.1 y) *
              (condDist ℓ H B F q.1 * ‖g F q.1 q.2‖ ^ 2) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (kappa_nonneg _ _ _)
            rw [WithLp.ofLp_sum, Finset.sum_apply,
              del_norm_sq_sum_of_disjoint _ _ (hdisjF q)]
            exact Finset.sum_le_sum fun F _ => hterm F q
        _ = ∑ F, ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g F ϕ‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ϕ _ => ?_
            rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
    have hF67 : ∑ F, ∑ ϕ, condDist ℓ H B F ϕ * kappa ℓ α (ϕ a) (ϕ y) * ‖g F ϕ‖ ^ 2 ≤
        32 * ((ℓ : ℝ) + 1) / 2 ^ n *
          ∑ F, ‖weightMap (condDist ℓ H B F) (QB n W) (f F)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun F _ => (hw67 F).trans
        (mul_le_mul_of_nonneg_left (hgn F) (by positivity))
    have hℓn' : (ℓ : ℝ) + 1 ≤ n := by
      have : ℓ + 1 ≤ n := by omega
      exact_mod_cast this
    have hfin : 32 * ((ℓ : ℝ) + 1) / 2 ^ n * 2 ≤
        1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) / (t + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have h3 : (0 : ℝ) ≤ 1 / 2 ^ ℓ := by positivity
      have h4 : 32 * ((ℓ : ℝ) + 1) / 2 ^ n * 2 * (t + 1) ≤ 1000 * ((n : ℝ) * (t + 1) / 2 ^ n) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right h2]
        have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith
      nlinarith
    calc ((aut H).card : ℝ) * ∑ q, kappa ℓ α (q.1 a) (q.1 y) * ‖(∑ F, ζ F) q‖ ^ 2
        ≤ (aut H).card * (32 * ((ℓ : ℝ) + 1) / 2 ^ n *
            ∑ F, ‖weightMap (condDist ℓ H B F) (QB n W) (f F)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum.trans hF67) (Nat.cast_nonneg _)
      _ = 32 * ((ℓ : ℝ) + 1) / 2 ^ n *
            ((aut H).card * ∑ F, ‖weightMap (condDist ℓ H B F) (QB n W) (f F)‖ ^ 2) := by ring
      _ ≤ 32 * ((ℓ : ℝ) + 1) / 2 ^ n * (2 * ‖ψH‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 32 * ((ℓ : ℝ) + 1) / 2 ^ n * 2 * ‖ψH‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin (sq_nonneg _)

/-- Case 1, one shape, with the error part supported on Case-1 databases of `x₀` with at most
`t + 1` records. -/
theorem del_keep_shape_proj (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ DelKeep (ℓ := ℓ) l α p.2) ψ)
    {m : ℕ} (H : AbsForest n m) (hH : H.records ≤ t + 1) :
    ∃ za zg : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)),
      diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ = za + zg ∧
      SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀ ∧ ShapeOf ℓ H q.2 ∧
        DelKeep (ℓ := ℓ) l α q.2 ∧ totalSize q.2 ≤ t + 1) zg ∧
      ContinuousLinearMap.adjoint (edgeJ n ℓ W) za ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t ∧
      ∑ q, ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) (EuclideanSpace.single q 1)‖ ^ 2 *
          ‖zg q‖ ^ 2 ≤
        1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) / (t + 1) *
          ‖diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ‖ ^ 2 := by
  have hℓ : ℓ + 2 ≤ n := by omega
  set ψH := diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ
  have hc : (0 : ℝ) ≤ 1000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) / (t + 1) := by positivity
  by_cases hz : ψH = 0
  · refine ⟨0, 0, by rw [hz, add_zero], fun q _ => rfl, ?_, ?_⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · simp only [PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero]
      positivity
  obtain ⟨q₀, hq₀⟩ : ∃ q, ψH q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hz (by ext q; rw [h q]; rfl)
  rw [diagProj_apply] at hq₀
  split_ifs at hq₀ with hsh
  · have hs := not_not.1 (mt (hsupp q₀) hq₀)
    obtain ⟨ϕ₀, hϕ₀, hI₀⟩ := hsh
    obtain ⟨a, y, p, rfl, ha, hay⟩ := del_structure hℓ hϕ₀ hI₀ hs.2.1
    have hkeep := (del_shape_present hϕ₀ hI₀ ha hay).2.1 hs.2.2
    obtain ⟨za, zg, hsum, hza, hzg, hJa, hw⟩ :=
      del_keep_shape hn hℓ2 hℓn h8 h16 h512 hq hψ hsupp H hH rfl ha hay hkeep
    have hx : diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) ψH = ψH := by
      refine (supportedOn_iff_diagProj _ _).1 fun q hq => ?_
      rw [diagProj_apply]
      split_ifs with h
      · exact hsupp q fun h' => hq h'.1
      · rfl
    refine ⟨diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) za,
      diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) zg, ?_, ?_, ?_, ?_⟩
    · rw [← map_add, ← hsum, hx]
    · intro q hq
      rw [diagProj_apply]
      split_ifs with h1
      · by_cases h2 : ShapeOf ℓ H q.2
        · obtain ⟨ϕ, hϕ, hI⟩ := h2
          refine absurd ⟨h1, ⟨ϕ, hϕ, hI⟩, (del_shape_present hϕ hI ha hay).2.2 hkeep, ?_⟩ hq
          rw [totalSize_of_isDbOf hϕ hI]
          exact hH
        · exact hzg q h2
      · rfl
    · rw [del_edgeJ_adjoint_diagProj_fst]
      exact diagProj_fst_mem_goodSpaceW _ _ (fun x => x = x₀) hJa
    · refine le_trans (Finset.sum_le_sum fun q _ => ?_) hw
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [diagProj_apply]
      split_ifs
      · exact le_rfl
      · simp
  · exact absurd rfl hq₀

/-- **Case 1 of the deletion estimate** [WT26, (68)]: `J†` moves the Case-1 part of
`G(t + 1) ∩ H₁` (one algorithm basis state `x₀`) into `G(t)` up to `45 η_t`. The good parts
`J† z_a` of the shapes are exact; the error `J† (∑_H z_g)` is bounded by the row count `2t` of `J†`
on Case-1 databases (`del_card_row_le`; errors of different shapes are not orthogonal) and the
weights of `del_keep_shape`. -/
theorem del_keep_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ DelKeep (ℓ := ℓ) l α p.2) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - φ‖ ≤
        45 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ := by
  obtain ⟨ι, _, ms, Hs, hrec, hdisj, hdec⟩ := exists_shape_decomp (bdPts n ℓ) hψ
  set ψi : ι → EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) := fun i =>
    diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) q.2) ψ
  have hstep := fun i => del_keep_shape_proj hn hℓ2 hℓn h8 h16 h512 hq hψ hsupp (Hs i) (hrec i)
  choose za zg hsum hzg hJa hw using hstep
  set E : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n
  have hE : 0 ≤ E := by positivity
  set J := ContinuousLinearMap.adjoint (edgeJ n ℓ W)
  refine ⟨∑ i, J (za i), Submodule.sum_mem _ fun i _ => hJa i, ?_⟩
  have herr : J ψ - ∑ i, J (za i) = J (∑ i, zg i) := by
    conv_lhs => rw [hdec]
    simp only [map_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ψi i = za i + zg i from hsum i, map_add, add_sub_cancel_left]
  have hshape : ∀ i j, i ≠ j → ∀ q, zg i q = 0 ∨ zg j q = 0 := by
    intro i j hij q
    by_contra h
    simp only [not_or] at h
    exact hdisj i j hij q.2 (not_not.1 (mt (hzg i q) h.1)).2.1
      (not_not.1 (mt (hzg j q) h.2)).2.1
  have hψi : ∀ i j, i ≠ j → ∀ q, ψi i q = 0 ∨ ψi j q = 0 := by
    intro i j hij q
    simp only [ψi, diagProj_apply]
    by_cases h : ShapeOf ℓ (Hs i) q.2
    · exact Or.inr (by rw [ite_eq_right_iff.2 fun h' => absurd h' (hdisj i j hij q.2 h)])
    · exact Or.inl (by rw [ite_eq_right_iff.2 fun h' => absurd h' h])
  have hsuppg : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ DelKeep (ℓ := ℓ) l α p.2 ∧ totalSize p.2 ≤ t + 1) (∑ i, zg i) :=
    supportedOn_sum _ _ fun i _ => supportedOn_mono
      (fun q hq => ⟨hq.1, hq.2.2.1, hq.2.2.2⟩) (hzg i)
  have h1 := del_norm_sq_le_count J (∑ i, zg i) (2 * t) (del_card_row_le hq hsuppg)
  rw [del_sum_weight_sum_of_disjoint Finset.univ zg _
    fun i _ j _ hij q => hshape i j hij q] at h1
  have hnorm : ‖ψ‖ ^ 2 = ∑ i, ‖ψi i‖ ^ 2 := by
    conv_lhs => rw [hdec]
    exact del_norm_sq_sum_vec_of_disjoint Finset.univ ψi fun i _ j _ hij q => hψi i j hij q
  have h2 : ‖J (∑ i, zg i)‖ ^ 2 ≤ 2000 * E * ‖ψ‖ ^ 2 := by
    refine h1.trans ?_
    have h3 : ∑ i, ∑ q, ‖J (EuclideanSpace.single q 1)‖ ^ 2 * ‖zg i q‖ ^ 2 ≤
        1000 * E / (t + 1) * ‖ψ‖ ^ 2 := by
      rw [hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hw i
    have ht : (2 * t : ℝ) / (t + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (((2 * t : ℕ) : ℝ)) * ∑ i, ∑ q, ‖J (EuclideanSpace.single q 1)‖ ^ 2 * ‖zg i q‖ ^ 2
        ≤ (2 * t : ℝ) * (1000 * E / (t + 1) * ‖ψ‖ ^ 2) := by
          push_cast
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * t : ℝ) / (t + 1) * (1000 * E * ‖ψ‖ ^ 2) := by ring
      _ ≤ 2 * (1000 * E * ‖ψ‖ ^ 2) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 2000 * E * ‖ψ‖ ^ 2 := by ring
  rw [herr]
  refine del_le_of_sq_le (by positivity) (h2.trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hE]
  nlinarith [sq_nonneg ‖ψ‖]

/-! ### Case 2: the far endpoint is a deleted leaf -/

/-- The neighbors of a leaf `y` hanging from `a` by the color `α`. -/
private theorem del_leaf_nb {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none) {u : Fin m} {β : Color}
    (h : H.nb u β = some y) : u = a ∧ β = α := by
  have h1 := H.nb_symm _ _ _ h
  have hβ : β = α := by
    by_contra hβ
    rw [hyβ β hβ] at h1
    exact absurd h1 (by simp)
  subst hβ
  have h2 := H.nb_symm _ _ _ hay
  rw [h1] at h2
  exact ⟨Option.some.inj h2, rfl⟩

/-- **Extending an isomorphism of leaf deletions** by `y₁ ↦ y₂` gives an isomorphism of the
forests (each `yᵢ` an unlabelled leaf at the vertex labelled `p`, by the color `α`). -/
theorem del_dropLeaf_isIso_extend {m₁ m₂ : ℕ} {H₁ : AbsForest n (m₁ + 1)}
    {H₂ : AbsForest n (m₂ + 1)} {a₁ y₁ : Fin (m₁ + 1)} {a₂ y₂ : Fin (m₂ + 1)} {p : Pt n}
    {α : Color} (ha₁ : H₁.lab a₁ = some p) (hay₁ : H₁.nb a₁ α = some y₁)
    (hylab₁ : H₁.lab y₁ = none) (hyβ₁ : ∀ β, β ≠ α → H₁.nb y₁ β = none)
    (ha₂ : H₂.lab a₂ = some p) (hay₂ : H₂.nb a₂ α = some y₂)
    (hylab₂ : H₂.lab y₂ = none) (hyβ₂ : ∀ β, β ≠ α → H₂.nb y₂ β = none)
    (hy₁ : ∀ u β, H₁.nb u β = some y₁ → H₁.lab u ≠ none)
    (hy₂ : ∀ u β, H₂.nb u β = some y₂ → H₂.lab u ≠ none)
    {γ' : Fin m₁ ≃ Fin m₂}
    (hγ' : IsIso (AbsForest.dropLeaf H₁ y₁ hy₁) (AbsForest.dropLeaf H₂ y₂ hy₂) γ') :
    IsIso H₁ H₂
      ((finSuccEquiv' y₁).trans ((Equiv.optionCongr γ').trans (finSuccEquiv' y₂).symm)) := by
  set G₁ := AbsForest.dropLeaf H₁ y₁ hy₁
  set G₂ := AbsForest.dropLeaf H₂ y₂ hy₂
  set γ : Fin (m₁ + 1) ≃ Fin (m₂ + 1) :=
    (finSuccEquiv' y₁).trans ((Equiv.optionCongr γ').trans (finSuccEquiv' y₂).symm)
  have hγy : γ y₁ = y₂ := by simp [γ, finSuccEquiv'_at, finSuccEquiv'_symm_none]
  have hγs : ∀ v, γ (y₁.succAbove v) = y₂.succAbove (γ' v) := by
    intro v
    simp [γ, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
  have hay₁' : a₁ ≠ y₁ := fun h => H₁.nb_irrefl a₁ α (h ▸ hay₁)
  obtain ⟨a₁', rfl⟩ := Fin.exists_succAbove_eq hay₁'
  have hγa : γ (y₁.succAbove a₁') = a₂ := by
    rw [hγs]
    refine H₂.lab_inj _ _ p ?_ ha₂
    have := hγ'.2 a₁'
    rw [dropLeaf_lab, dropLeaf_lab] at this
    rw [this, ha₁]
  -- the neighbors of the leaves
  have hnb₁ : ∀ β, H₁.nb y₁ β = if β = α then some (y₁.succAbove a₁') else none := by
    intro β
    split_ifs with hβ
    · subst hβ
      exact H₁.nb_symm _ _ _ hay₁
    · exact hyβ₁ β hβ
  have hnb₂ : ∀ β, H₂.nb y₂ β = if β = α then some a₂ else none := by
    intro β
    split_ifs with hβ
    · subst hβ
      exact H₂.nb_symm _ _ _ hay₂
    · exact hyβ₂ β hβ
  have hiso : IsIso H₁ H₂ γ := by
    refine ⟨fun u β => ?_, fun u => ?_⟩
    · by_cases hu : u = y₁
      · subst hu
        rw [hγy, hnb₁, hnb₂]
        split_ifs
        · rw [Option.map_some, hγa]
        · rfl
      · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hu
        rw [hγs]
        cases hv : H₁.nb (y₁.succAbove v) β with
        | none =>
          rw [Option.map_none]
          by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
          by_cases hwy : w = y₂
          · subst hwy
            obtain ⟨h1, rfl⟩ := del_leaf_nb hay₂ hyβ₂ hw
            rw [← hγa, hγs] at h1
            obtain rfl := γ'.injective (Fin.succAbove_right_injective h1)
            rw [hay₁] at hv
            exact absurd hv (by simp)
          · obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hwy
            have h1 : G₂.nb (γ' v) β = some w' := dropLeaf_nb_eq_some.2 hw
            have h2 := hγ'.symm.nb_apply h1
            rw [Equiv.symm_apply_apply] at h2
            rw [dropLeaf_nb_eq_some.1 h2] at hv
            exact absurd hv (by simp)
        | some w =>
          rw [Option.map_some]
          by_cases hwy : w = y₁
          · subst hwy
            obtain ⟨h1, rfl⟩ := del_leaf_nb hay₁ hyβ₁ hv
            obtain rfl := Fin.succAbove_right_injective h1
            rw [← hγs, hγa, hγy]
            exact hay₂
          · obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hwy
            have h1 : G₁.nb v β = some w' := dropLeaf_nb_eq_some.2 hv
            rw [hγs, dropLeaf_nb_eq_some.1 (hγ'.nb_apply h1)]
    · by_cases hu : u = y₁
      · subst hu
        rw [hγy, hylab₁, hylab₂]
      · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hu
        rw [hγs]
        have := hγ'.2 v
        rwa [dropLeaf_lab, dropLeaf_lab] at this
  exact hiso

/-- **Leaf deletions of different Case-2 shapes have different shapes**: if `H₁ − y₁` and `H₂ − y₂`
(each `yᵢ` an unlabelled leaf at the vertex labelled `p`, by the color `α`) represent a common
database, then `H₁ ≅ H₂` (`isDbOf_iff_isIso`, `del_dropLeaf_isIso_extend`), so every database of
`H₁` is a database of `H₂`. -/
theorem del_dropLeaf_shapeOf {m₁ m₂ : ℕ} {H₁ : AbsForest n (m₁ + 1)}
    {H₂ : AbsForest n (m₂ + 1)} {a₁ y₁ : Fin (m₁ + 1)} {a₂ y₂ : Fin (m₂ + 1)} {p : Pt n}
    {α : Color} (ha₁ : H₁.lab a₁ = some p) (hay₁ : H₁.nb a₁ α = some y₁)
    (hylab₁ : H₁.lab y₁ = none) (hyβ₁ : ∀ β, β ≠ α → H₁.nb y₁ β = none)
    (ha₂ : H₂.lab a₂ = some p) (hay₂ : H₂.nb a₂ α = some y₂)
    (hylab₂ : H₂.lab y₂ = none) (hyβ₂ : ∀ β, β ≠ α → H₂.nb y₂ β = none)
    (hy₁ : ∀ u β, H₁.nb u β = some y₁ → H₁.lab u ≠ none)
    (hy₂ : ∀ u β, H₂.nb u β = some y₂ → H₂.lab u ≠ none)
    {I : DbReg (regSize n ℓ)} (h₁ : ShapeOf ℓ (AbsForest.dropLeaf H₁ y₁ hy₁) I)
    (h₂ : ShapeOf ℓ (AbsForest.dropLeaf H₂ y₂ hy₂) I) {I' : DbReg (regSize n ℓ)}
    (h : ShapeOf ℓ H₁ I') : ShapeOf ℓ H₂ I' := by
  obtain ⟨ϕ₁, hϕ₁, hI₁⟩ := h₁
  obtain ⟨ϕ₂, hϕ₂, hI₂⟩ := h₂
  obtain ⟨γ', hγ', -⟩ := (isDbOf_iff_isIso hϕ₁ hϕ₂ hI₁).1 hI₂
  have hiso := del_dropLeaf_isIso_extend ha₁ hay₁ hylab₁ hyβ₁ ha₂ hay₂ hylab₂ hyβ₂ hy₁ hy₂ hγ'
  set γ : Fin (m₁ + 1) ≃ Fin (m₂ + 1) :=
    (finSuccEquiv' y₁).trans ((Equiv.optionCongr γ').trans (finSuccEquiv' y₂).symm)
  obtain ⟨ϕ, hϕ, hI⟩ := h
  refine ⟨ϕ ∘ γ.symm, ⟨?_, hϕ.2.comp γ.symm.injective⟩, isDbOf_of_isIso hiso (fun u => ?_) hI⟩
  · rw [refWeight_iso hiso]
    convert hϕ.1 using 2
    funext u
    simp
  · simp

/-! #### Case 2 infrastructure -/

/-- The pattern of `H − y` induced by a pattern `F` of `H`. -/
def dropLeafPat {m : ℕ} (y : Fin (m + 1)) (F : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun u => y.succAbove u ∈ F

/-- **The coefficient of `J† dbMap_H(ζ)` on `H − y`** (Case 2):
`ζ⁻(ϕ⁻, x) = ∑_{z ∉ ϕ⁻(U⁻)} √κ_α(ϕ⁻ a', z) ζ(ϕ⁻ ∪ {y ↦ z}, x)`. -/
def leafDelCoef {m : ℕ} {X : Type} [Fintype X] (ℓ : ℕ) (α : Color) (y : Fin (m + 1))
    (a' : Fin m) :
    EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X) →ₗ[ℂ] EuclideanSpace ℂ ((Fin m → Pt n) × X) where
  toFun ζ := WithLp.toLp 2 fun q => ∑ z, if ∃ u, q.1 u = z then 0 else
    ((Real.sqrt (kappa ℓ α (q.1 a') z) : ℝ) : ℂ) * ζ (Fin.insertNth y z q.1, q.2)
  map_add' ζ ξ := by
    ext q
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  map_smul' c ζ := by
    ext q
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring

/-- Inserting a point keeps injectivity iff the point is new. -/
theorem del_insertNth_injective {m : ℕ} (y : Fin (m + 1)) (z : Pt n) (ϕ : Fin m → Pt n) :
    Function.Injective (Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) ↔
      Function.Injective ϕ ∧ ∀ u, ϕ u ≠ z := by
  constructor
  · intro h
    refine ⟨fun u v huv => Fin.succAbove_right_injective (p := y) (h (a₁ := y.succAbove u)
      (a₂ := y.succAbove v) ?_), fun u hu => ?_⟩
    · simpa [Fin.insertNth_apply_succAbove] using huv
    · have := @h (y.succAbove u) y (by simp [Fin.insertNth_apply_succAbove, hu])
      exact Fin.succAbove_ne y u this
  · rintro ⟨h1, h2⟩ i j hij
    rcases Fin.eq_self_or_eq_succAbove y i with hi | ⟨u, hi⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove y j with hj | ⟨v, hj⟩ <;>
      subst hi hj <;>
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hij
    all_goals first
      | rfl
      | exact absurd hij.symm (h2 _)
      | exact absurd hij (h2 _)
      | rw [h1 hij]

/-- Deleting a leaf removes at least one record. -/
theorem records_dropLeaf_le {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {α : Color}
    {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y) :
    (AbsForest.dropLeaf H y hy).records + 1 ≤ H.records := by
  set r := if a < y then (a, α, y) else (y, α, a)
  have hne : a ≠ y := fun h => H.nb_irrefl a α (h ▸ hay)
  have hr : r ∈ H.edges := by
    simp only [r, AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hlt
    · exact ⟨hay, hlt⟩
    · exact ⟨H.nb_symm _ _ _ hay, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩
  have hE : (AbsForest.dropLeaf H y hy).numEdges ≤ (H.edges.erase r).card := by
    refine Finset.card_le_card_of_injOn (fun q => (y.succAbove q.1, q.2.1, y.succAbove q.2.2))
      (fun q hq => ?_) (fun q _ q' _ h => ?_)
    · simp only [AbsForest.edges, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq
      obtain ⟨h1, h2⟩ := hq
      rw [dropLeaf_nb_eq_some] at h1
      refine Finset.mem_erase.2 ⟨fun h => ?_, ?_⟩
      · simp only [r] at h
        split_ifs at h <;> simp only [Prod.mk.injEq] at h
        · exact Fin.succAbove_ne y _ h.2.2
        · exact Fin.succAbove_ne y _ h.1
      · simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, Fin.strictMono_succAbove y h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact Prod.ext (Fin.succAbove_right_injective h1)
        (Prod.ext h2 (Fin.succAbove_right_injective h3))
  have hL : (AbsForest.dropLeaf H y hy).numLabels ≤ H.numLabels := by
    refine Finset.card_le_card_of_injOn y.succAbove (fun u hu => ?_)
      (fun u _ v _ h => Fin.succAbove_right_injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  have hcard := Finset.card_erase_of_mem hr
  have hpos : 0 < H.edges.card := Finset.card_pos.2 ⟨r, hr⟩
  unfold AbsForest.records AbsForest.numEdges at *
  omega

/-- `|Aut(H − y)| ≤ |Aut H|`: automorphisms of the leaf deletion extend by fixing `y`. -/
theorem card_aut_dropLeaf_le {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {p : Pt n}
    {α : Color} (ha : H.lab a = some p) (hay : H.nb a α = some y) (hylab : H.lab y = none)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) :
    (aut (AbsForest.dropLeaf H y hy)).card ≤ (aut H).card := by
  refine Finset.card_le_card_of_injOn
    (fun γ' => (finSuccEquiv' y).trans ((Equiv.optionCongr γ').trans (finSuccEquiv' y).symm))
    (fun γ' hγ' => ?_) (fun γ₁ _ γ₂ _ h => ?_)
  · simp only [aut, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    exact del_dropLeaf_isIso_extend ha hay hylab hyβ ha hay hylab hyβ hy hy hγ'
  · ext u
    have := congrArg (fun e : Equiv.Perm (Fin (m + 1)) => e (y.succAbove u)) h
    simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquiv'_symm_some] at this
    rw [Fin.succAbove_right_injective this]

/-- Pythagoras with multiplicity: if at most `K` of the vectors are nonzero at every basis
state, `‖∑ v_i‖² ≤ K ∑ ‖v_i‖²`. -/
theorem del_norm_sq_sum_le_count {ι Y : Type*} [Fintype Y] (s : Finset ι)
    (v : ι → EuclideanSpace ℂ Y) (K : ℕ) (hK : ∀ y, (s.filter fun i => v i y ≠ 0).card ≤ K) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ K * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpt : ∀ y, ‖(∑ i ∈ s, v i) y‖ ^ 2 ≤ K * ∑ i ∈ s, ‖v i y‖ ^ 2 := by
    intro y
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← Finset.sum_filter_ne_zero]
    calc ‖∑ i ∈ s.filter fun i => v i y ≠ 0, v i y‖ ^ 2
        ≤ (∑ i ∈ s.filter fun i => v i y ≠ 0, ‖v i y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (s.filter fun i => v i y ≠ 0).card *
            ∑ i ∈ s.filter fun i => v i y ≠ 0, ‖v i y‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ i ∈ s, ‖v i y‖ ^ 2 :=
          mul_le_mul (Nat.cast_le.2 (hK y)) (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  calc ∑ y, ‖(∑ i ∈ s, v i) y‖ ^ 2 ≤ ∑ y, K * ∑ i ∈ s, ‖v i y‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = K * ∑ i ∈ s, ‖v i‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq _).symm

/-- The boundary pattern of `H − y` at `ϕ⁻` is the induced pattern of the one of `H` at
`ϕ⁻ ∪ {y ↦ z}`. -/
theorem dropLeafPat_bdSet {m : ℕ} (B : Finset (Pt n)) (y : Fin (m + 1)) (z : Pt n)
    (ϕ : Fin m → Pt n) : dropLeafPat y (bdSet B (Fin.insertNth y z ϕ)) = bdSet B ϕ := by
  ext u
  simp [dropLeafPat, bdSet, Fin.insertNth_apply_succAbove]

/-- At most two patterns of `H` induce a given pattern of `H − y`. -/
theorem card_dropLeafPat_le {m : ℕ} (y : Fin (m + 1)) (G : Finset (Fin m))
    (s : Finset (Finset (Fin (m + 1)))) :
    (s.filter fun F => dropLeafPat y F = G).card ≤ 2 := by
  calc (s.filter fun F => dropLeafPat y F = G).card ≤ (Finset.univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn (fun F => decide (y ∈ F))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun F hF F' hF' h => ?_)
        simp only [Finset.mem_coe, Finset.mem_filter] at hF hF'
        simp only [decide_eq_decide] at h
        ext w
        rcases Fin.eq_self_or_eq_succAbove y w with rfl | ⟨u, rfl⟩
        · exact h
        · have h1 : u ∈ dropLeafPat y F ↔ u ∈ dropLeafPat y F' := by rw [hF.2, hF'.2]
          simpa [dropLeafPat] using h1
    _ = 2 := by simp

/-! From worker DELB. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- The neighbors of a leaf `y` hanging from `a` by the color `α`. -/
private theorem delb_leaf_nb {m : ℕ} {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none) {u : Fin m} {β : Color}
    (h : H.nb u β = some y) : u = a ∧ β = α := by
  have h1 := H.nb_symm _ _ _ h
  have hβ : β = α := by
    by_contra hβ
    rw [hyβ β hβ] at h1
    exact absurd h1 (by simp)
  subst hβ
  have h2 := H.nb_symm _ _ _ hay
  rw [h1] at h2
  exact ⟨Option.some.inj h2, rfl⟩

/-- **The edges of `H` are those of the leaf deletion `H − y`** (renumbered along
`y.succAbove`) **and the edge `a —α— y`** of the unlabelled leaf `y`. -/
theorem delb_edges_dropLeaf {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {α : Color}
    {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) :
    H.edges = insert (if a < y then (a, α, y) else (y, α, a))
        ((AbsForest.dropLeaf H y hy).edges.image
          fun q => (y.succAbove q.1, q.2.1, y.succAbove q.2.2)) ∧
      (if a < y then (a, α, y) else (y, α, a)) ∉ (AbsForest.dropLeaf H y hy).edges.image
          fun q => (y.succAbove q.1, q.2.1, y.succAbove q.2.2) := by
  have hya := H.nb_symm _ _ _ hay
  have hne : a ≠ y := fun h => H.nb_irrefl a α (h ▸ hay)
  constructor
  · ext ⟨u, β, v⟩
    rw [Finset.mem_insert, Finset.mem_image]
    simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨huv, hlt⟩
      by_cases hu : u = y
      · subst hu
        have hβ : β = α := by
          by_contra hβ
          rw [hyβ β hβ] at huv
          exact absurd huv (by simp)
        subst hβ
        rw [hya] at huv
        obtain rfl := Option.some.inj huv
        left
        rw [ite_eq_right (not_lt.2 hlt.le)]
      · by_cases hv : v = y
        · subst hv
          obtain ⟨rfl, rfl⟩ := delb_leaf_nb hay hyβ huv
          left
          rw [ite_eq_left hlt]
        · right
          obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
          obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
          exact ⟨u', β, v', ⟨dropLeaf_nb_eq_some.2 huv, Fin.succAbove_lt_succAbove_iff.1 hlt⟩,
            rfl, rfl, rfl⟩
    · rintro (h | ⟨u', β', v', ⟨h1, h2⟩, rfl, rfl, rfl⟩)
      · split_ifs at h with hlt
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hay, hlt⟩
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hya, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩
      · exact ⟨dropLeaf_nb_eq_some.1 h1, Fin.succAbove_lt_succAbove_iff.2 h2⟩
  · intro h
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
    split_ifs at hq <;> simp only [Prod.mk.injEq] at hq
    · exact Fin.succAbove_ne y _ hq.2.2
    · exact Fin.succAbove_ne y _ hq.1

/-- **The reference weight of `H` is that of the leaf deletion `H − y`, times the kernel of the
leaf's edge `a —α— y`.** -/
theorem delb_refWeight_dropLeaf {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)}
    {α : Color} {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (ϕ : Fin (m + 1) → Pt n) :
    refWeight ℓ H ϕ =
      refWeight ℓ (AbsForest.dropLeaf H y hy) (ϕ ∘ y.succAbove) * kappa ℓ α (ϕ a) (ϕ y) := by
  obtain ⟨h1, h2⟩ := delb_edges_dropLeaf (hy := hy) hay hyβ
  unfold refWeight
  rw [h1, Finset.prod_insert h2, Finset.prod_image fun q _ q' _ h => ?_, mul_comm]
  · congr 1
    split_ifs
    · rfl
    · exact kappa_symm _ _ _
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (Fin.succAbove_right_injective h1)
      (Prod.ext h2 (Fin.succAbove_right_injective h3))

/-- A valid assignment of `H` restricts to a valid assignment of the leaf deletion `H − y`. -/
theorem delb_valid_dropLeaf {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)}
    {α : Color} {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) {ϕ : Fin (m + 1) → Pt n} (hϕ : Valid ℓ H ϕ) :
    Valid ℓ (AbsForest.dropLeaf H y hy) (ϕ ∘ y.succAbove) := by
  refine ⟨?_, hϕ.2.comp Fin.succAbove_right_injective⟩
  have h := hϕ.1
  rw [delb_refWeight_dropLeaf (hy := hy) hay hyβ] at h
  have hw : 0 ≤ refWeight ℓ (AbsForest.dropLeaf H y hy) (ϕ ∘ y.succAbove) :=
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  refine lt_of_le_of_ne hw fun h0 => ?_
  rw [← h0, zero_mul] at h
  exact lt_irrefl _ h

/-- **The edge records of the leaf deletion** are those of `H` except the record of the leaf's
edge, which is the one at the slot of `ϕ a`. -/
theorem delb_mem_edgeRecs_dropLeaf {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)}
    {α : Color} {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) {ϕ : Fin (m + 1) → Pt n}
    (hϕ : Function.Injective ϕ) (b : EdgeClass ℓ) (x₁ x₂ : Fin (regSize n ℓ (some b))) :
    (x₁, x₂) ∈ edgeRecs (AbsForest.dropLeaf H y hy) (ϕ ∘ y.succAbove) b ↔
      (x₁, x₂) ∈ edgeRecs H ϕ b ∧ slot (ℓ := ℓ) (ϕ a) α ≠ some ⟨b, false, x₁⟩ ∧
        slot (ℓ := ℓ) (ϕ a) α ≠ some ⟨b, true, x₂⟩ := by
  rw [mem_edgeRecs_iff, mem_edgeRecs_iff]
  constructor
  · rintro ⟨u', v', β, h1, h2, h3⟩
    rw [dropLeaf_nb_eq_some] at h1
    simp only [Function.comp_apply] at h2 h3
    refine ⟨⟨_, _, β, h1, h2, h3⟩, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h4, rfl⟩ := slot_inj h2 h
      rw [hϕ h4, hay] at h1
      exact Fin.succAbove_ne y v' (Option.some.inj h1).symm
    · obtain ⟨h4, rfl⟩ := slot_inj h3 h
      rw [hϕ h4] at h1
      have h5 := H.nb_symm _ _ _ h1
      rw [hay] at h5
      exact Fin.succAbove_ne y u' (Option.some.inj h5).symm
  · rintro ⟨⟨u, v, β, h1, h2, h3⟩, hn1, hn2⟩
    by_cases hu : u = y
    · have h1' : H.nb y β = some v := hu ▸ h1
      have hβ : β = α := by
        by_contra hβ
        rw [hyβ β hβ] at h1'
        exact absurd h1' (by simp)
      subst hβ
      have h4 := H.nb_symm _ _ _ hay
      rw [h1'] at h4
      obtain rfl := Option.some.inj h4
      exact absurd h3 hn2
    · by_cases hv : v = y
      · obtain ⟨rfl, rfl⟩ := delb_leaf_nb hay hyβ (hv ▸ h1)
        exact absurd h2 hn1
      · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hu
        obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hv
        exact ⟨u', v', β, dropLeaf_nb_eq_some.2 h1, h2, h3⟩

/-- Equal slots of one class have equal sides and points. -/
private theorem delb_slot_some_inj {b : EdgeClass ℓ} {s s' : Bool}
    {e e' : Fin (regSize n ℓ (some b))}
    (h : (some ⟨b, s, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) =
      some ⟨b, s', e'⟩) : s = s' ∧ e = e' := by
  simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
  exact h

/-- **The database of the leaf deletion**: erasing the queried record (at the slot of `ϕ a`) from
the database of a valid assignment `ϕ` of `H` gives the database of `H − y` at `ϕ ∘ y.succAbove`
(`y` an unlabelled leaf hanging from `a` by `α`). -/
theorem delb_isDbOf_dropLeaf_eraseView {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)}
    {α : Color} {hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none} (hay : H.nb a α = some y)
    (hylab : H.lab y = none) (hyβ : ∀ β, β ≠ α → H.nb y β = none) {ϕ : Fin (m + 1) → Pt n}
    (hϕ : Function.Injective ϕ) {I : DbReg (regSize n ℓ)} (hI : IsDbOf H ϕ I) {b : EdgeClass ℓ}
    {inv : Bool} {e : Fin (regSize n ℓ (some b))}
    (hs : slot (ℓ := ℓ) (ϕ a) α = some ⟨b, inv, e⟩) :
    IsDbOf (AbsForest.dropLeaf H y hy) (ϕ ∘ y.succAbove) (delEraseView I b inv e) := by
  refine ⟨?_, fun b' => ?_⟩
  · rw [del_eraseView_none, hI.1]
    ext ⟨x, z⟩
    rw [mem_labRecs_iff, mem_labRecs_iff]
    constructor
    · rintro ⟨u, rfl, hu⟩
      have huy : u ≠ y := by
        rintro rfl
        rw [hylab] at hu
        exact absurd hu (by simp)
      obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq huy
      exact ⟨u', rfl, hu⟩
    · rintro ⟨u', rfl, hu⟩
      exact ⟨y.succAbove u', rfl, hu⟩
  · ext ⟨x₁, x₂⟩
    rw [delb_mem_edgeRecs_dropLeaf (hy := hy) hay hyβ hϕ, ← hI.2 b', hs]
    by_cases hb : b' = b
    · subst hb
      cases inv
      · have h1 : delEraseView I b' false e (some b') = (I (some b')).erase e := by
          simp [delEraseView]
        rw [h1, Database.mem_erase]
        refine and_congr_right fun _ => ⟨fun h => ⟨fun h' => h (delb_slot_some_inj h').2.symm,
          fun h' => absurd (delb_slot_some_inj h').1 (by decide)⟩, fun h h' => h.1 (by rw [h'])⟩
      · have h1 : delEraseView I b' true e (some b') = ((I (some b')).inverse.erase e).inverse := by
          simp [delEraseView]
        rw [h1, Database.mem_inverse, Database.mem_erase, Database.mem_inverse]
        refine and_congr_right fun _ => ⟨fun h => ⟨fun h' => absurd (delb_slot_some_inj h').1
          (by decide), fun h' => h (delb_slot_some_inj h').2.symm⟩, fun h h' => h.2 (by rw [h'])⟩
    · have hb' : (some b' : Option (EdgeClass ℓ)) ≠ some b := fun h => hb (Option.some.inj h)
      have h1 : delEraseView I b inv e (some b') = I (some b') := by
        simp [delEraseView, Function.update_of_ne hb']
      rw [h1]
      have hne : ∀ (s : Bool) (x : Fin (regSize n ℓ (some b'))),
          (some ⟨b, inv, e⟩ : Option (Σ c : EdgeClass ℓ, Bool × Fin (regSize n ℓ (some c)))) ≠
            some ⟨b', s, x⟩ := fun s x h => hb (Sigma.mk.inj_iff.1 (Option.some.inj h)).1.symm
      exact ⟨fun h => ⟨h, hne _ _, hne _ _⟩, fun h => h.1⟩

/-- Inserting a point and restricting along `succAbove` gives back the tuple. -/
private theorem delb_insertNth_comp {m : ℕ} (y : Fin (m + 1)) (z : Pt n) (ϕ : Fin m → Pt n) :
    (Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) ∘ y.succAbove = ϕ :=
  funext fun u => by rw [Function.comp_apply, Fin.insertNth_apply_succAbove]

/-- The coordinates of `dbMap` at a basis state. -/
private theorem delb_dbMap_apply {m : ℕ} {X : Type} [Fintype X] (H : AbsForest n m)
    (ζ : EuclideanSpace ℂ ((Fin m → Pt n) × X)) (q : X × DbReg (regSize n ℓ)) :
    dbMap ℓ H X ζ q = ∑ ϕ, if Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2 then ζ (ϕ, q.1) else 0 :=
  dbMap_apply_eq_sum H ζ q.1 q.2

/-- The coordinates of `leafDelCoef`. -/
private theorem delb_leafDelCoef_apply {m : ℕ} {X : Type} [Fintype X] (α : Color)
    (y : Fin (m + 1)) (a' : Fin m) (ζ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × X))
    (q : (Fin m → Pt n) × X) :
    leafDelCoef ℓ α y a' ζ q = ∑ z, if ∃ u, q.1 u = z then 0 else
      ((Real.sqrt (kappa ℓ α (q.1 a') z) : ℝ) : ℂ) * ζ (Fin.insertNth y z q.1, q.2) := rfl

end

/-- **`J†` on `dbMap` in Case 2** (proof-route helper of `del_leaf_shape`): for a forest `H` on
`m + 1` vertices whose queried vertex `a = y.succAbove a'` (labelled `p`) carries the edge
`a —α— y` to an unlabelled leaf `y`, and a coefficient vector `ζ` living on the algorithm basis
state `x₀` of the query `(labelOfPt p, α)`, `J† dbMap_H(ζ) = dbMap_{H − y}(ζ⁻)` with
`ζ⁻ = leafDelCoef ℓ α y a' ζ`.

Proof route: coordinates at `(x, I)`; for `x ≠ x₀` both sides vanish. For `x = x₀`,
`(J† v)(x₀, I) = |E_b|^{-1/2} ∑_{f free} v(x₀, setView I b inv e f)` if the queried record is absent
from `I`, else `0`. The valid assignments `ϕ` of `H` with `IsDbOf H ϕ (setView I b inv e f)` for
some
free `f` correspond bijectively to the pairs `(ϕ⁻, z)` with `ϕ⁻` valid for `H − y`,
`IsDbOf (H − y) ϕ⁻ I`, `z ∉ ϕ⁻(U⁻)` and `κ_α(ϕ⁻ a', z) ≠ 0`, via `ϕ = Fin.insertNth y z ϕ⁻`
(`refWeight H ϕ = refWeight (H − y) ϕ⁻ · κ_α(ϕ⁻ a', z)` since `y`'s only edge is `ay`;
`del_insertNth_injective`; `labRecs` agree as `y` is unlabelled; `edgeRecs` gain exactly the record
of `ay`, whose far slot is the slot of `z`, so `f` is determined by `z`, `slot_inj`); and
`|E_b|^{-1/2} = √κ_α(ϕ⁻ a', z)` (`kappa_eq_ite_of_slot`). If the queried record of `I` is present or
not permuted, every term of the right side has `κ = 0` (the slot of `ϕ⁻ a'` would be permuted and
unrecorded: `del_edgeQ_of_isDbOf`, `edge_lookup_eq_none_of_isDbOf` for `H − y` at `a'`). -/
theorem del_edgeJ_adjoint_dbMap_leaf {x₀ : QB n W} {α : Color} {m : ℕ} {H : AbsForest n (m + 1)}
    {a y : Fin (m + 1)} {a' : Fin m} {p : Pt n} (hq : queryOf x₀ = some (labelOfPt p, α))
    (ha : H.lab a = some p) (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hylab : H.lab y = none) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (ζ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × QB n W)) (hζ : ∀ ϕ x, x ≠ x₀ → ζ (ϕ, x) = 0) :
    ContinuousLinearMap.adjoint (edgeJ n ℓ W) (dbMap ℓ H (QB n W) ζ) =
      dbMap ℓ (AbsForest.dropLeaf H y hy) (QB n W) (leafDelCoef ℓ α y a' ζ) := by
  set H' := AbsForest.dropLeaf H y hy with hH'
  ext ⟨x, I⟩
  rw [del_edgeJ_adjoint_apply, dbMap_apply_eq_sum]
  simp only [delb_dbMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← (Fin.insertNthEquiv (fun _ => Pt n) y).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun ϕ' _ => ?_
  rw [delb_leafDelCoef_apply]
  dsimp only
  rw [show (if Valid ℓ H' ϕ' ∧ IsDbOf H' ϕ' I then ∑ z, (if ∃ u, ϕ' u = z then 0 else
      ((Real.sqrt (kappa ℓ α (ϕ' a') z) : ℝ) : ℂ) * ζ (Fin.insertNth y z ϕ', x)) else 0) =
      ∑ z, if Valid ℓ H' ϕ' ∧ IsDbOf H' ϕ' I then (if ∃ u, ϕ' u = z then 0 else
      ((Real.sqrt (kappa ℓ α (ϕ' a') z) : ℝ) : ℂ) * ζ (Fin.insertNth y z ϕ', x)) else 0 by
    split_ifs <;> simp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show (Fin.insertNthEquiv (fun _ => Pt n) y) (z, ϕ') = Fin.insertNth y z ϕ' from rfl]
  set ϕ : Fin (m + 1) → Pt n := Fin.insertNth y z ϕ' with hϕdef
  have hϕa : ϕ a = ϕ' a' := by rw [← haa, hϕdef, Fin.insertNth_apply_succAbove]
  have hϕy : ϕ y = z := by rw [hϕdef, Fin.insertNth_apply_same]
  have hcomp : ϕ ∘ y.succAbove = ϕ' := delb_insertNth_comp y z ϕ'
  by_cases hx : x = x₀
  swap
  · -- another algorithm basis state: both sides vanish
    rw [hζ ϕ x hx]
    refine (Finset.sum_eq_zero fun q _ => ?_).trans (by simp)
    by_cases hqx : q.1 = x
    · rw [hζ ϕ q.1 (hqx ▸ hx)]
      simp
    · rw [del_edgeJEntry_eq_zero_of_ne hqx, zero_mul]
  subst hx
  by_cases hV : Valid ℓ H ϕ
  · obtain ⟨I', hI', huniq⟩ := existsUnique_isDbOf (ℓ := ℓ) hV
    have hL : ∑ q : QB n W × DbReg (regSize n ℓ), edgeJEntry (n := n) (ℓ := ℓ) q.1 q.2 x I *
        (if Valid ℓ H ϕ ∧ IsDbOf H ϕ q.2 then ζ (ϕ, q.1) else 0) =
        edgeJEntry (n := n) (ℓ := ℓ) x I' x I * ζ (ϕ, x) := by
      rw [Finset.sum_eq_single (x, I') (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · rw [ite_eq_left ⟨hV, hI'⟩]
      · by_cases hqx : q.1 = x
        · have hqI : ¬ IsDbOf H ϕ q.2 := fun h => hq (Prod.ext hqx (huniq _ h))
          rw [ite_eq_right fun h => hqI h.2, mul_zero]
        · rw [del_edgeJEntry_eq_zero_of_ne hqx, zero_mul]
    rw [hL]
    obtain ⟨⟨b, inv, e, f, hE, hf⟩, -⟩ := del_shape_present hV hI' ha hay
    have hs : slot (ℓ := ℓ) (ϕ a) α = some ⟨b, inv, e⟩ := by
      obtain ⟨b₀, s₀, e₀, e₁, hs₀, -⟩ := exists_slot_of_valid hV hay
      rw [del_edgeQ_of_isDbOf hI' ha, hs₀] at hE
      obtain ⟨rfl, rfl, rfl⟩ := del_instr_inj hE
      exact hs₀
    have hD : IsDbOf H' ϕ' (delEraseView I' b inv e) := by
      rw [← hcomp]
      exact delb_isDbOf_dropLeaf_eraseView hay hylab hyβ hV.2 hI' hs
    have hV' : Valid ℓ H' ϕ' := by
      rw [← hcomp]
      exact delb_valid_dropLeaf hay hyβ hV
    have hnz : ¬ ∃ u, ϕ' u = z := by
      rintro ⟨u, hu⟩
      exact ((del_insertNth_injective y z ϕ').1 hV.2).2 u hu
    have hk : kappa ℓ α (ϕ' a') z = ((edgeSet n ℓ b).card : ℝ)⁻¹ := by
      rw [← hϕa, ← hϕy]
      exact del_kappa_of_isDbOf hV hI' ha hay hE
    rw [← del_edgeJ_adjoint_single_apply (x, I') (x, I),
      del_edgeJ_adjoint_single_of_present hq hE hf, PiLp.single_apply, ite_eq_right hnz, hk,
      Real.sqrt_inv]
    by_cases hI : I = delEraseView I' b inv e
    · subst hI
      rw [ite_eq_left rfl, ite_eq_left ⟨hV', hD⟩]
    · rw [ite_eq_right fun h => hI (Prod.ext_iff.1 h).2,
        ite_eq_right fun h => hI (isDbOf_unique h.2 hD), zero_mul]
  · rw [Finset.sum_eq_zero fun q _ => by rw [ite_eq_right fun h => hV h.1, mul_zero]]
    split_ifs with h hz
    · rfl
    · have hk : kappa ℓ α (ϕ' a') z = 0 := by
        by_contra hk
        refine hV ⟨?_, (del_insertNth_injective y z ϕ').2
          ⟨h.1.2, fun u hu => hz ⟨u, hu⟩⟩⟩
        rw [delb_refWeight_dropLeaf (hy := hy) hay hyβ, hcomp, hϕa, hϕy]
        exact mul_pos h.1.1 (lt_of_le_of_ne (kappa_nonneg _ _ _) (Ne.symm hk))
      rw [hk, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rfl

/-! From worker DELD. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### The weight of the deleted leaf -/

/-- **The weight of a position of the deleted leaf** (Case 2 of the deletion estimate): the kernel
`κ_α(x, z)` if `z` lies on the side of `B` prescribed by the pattern (`z ∈ B ↔ P`, where `P` is the
statement `y ∈ F`), and `0` otherwise. -/
private def deldWt (ℓ : ℕ) (α : Color) (B : Finset (Pt n)) (P : Prop) (x z : Pt n) : ℝ :=
  if (z ∈ B ↔ P) then kappa ℓ α x z else 0

private theorem deldWt_nonneg (α : Color) (B : Finset (Pt n)) (P : Prop) (x z : Pt n) :
    0 ≤ deldWt ℓ α B P x z := by
  unfold deldWt
  split_ifs
  · exact kappa_nonneg _ _ _
  · exact le_rfl

private theorem deldWt_le_kappa (α : Color) (B : Finset (Pt n)) (P : Prop) (x z : Pt n) :
    deldWt ℓ α B P x z ≤ kappa ℓ α x z := by
  unfold deldWt
  split_ifs
  · exact le_rfl
  · exact kappa_nonneg _ _ _

private theorem deldWt_sum_le_one (α : Color) (B : Finset (Pt n)) (P : Prop) (x : Pt n) :
    ∑ z, deldWt ℓ α B P x z ≤ 1 :=
  (Finset.sum_le_sum fun z _ => deldWt_le_kappa α B P x z).trans (sum_kappa_le_one α x)

/-! ### Sums over assignments with an inserted point -/

/-- Summing over the assignments of `m + 1` vertices is summing over the position `z` of `y` and
the assignment of the other `m` vertices. -/
private theorem deld_sum_insertNth {M : Type*} [AddCommMonoid M] {m : ℕ} (y : Fin (m + 1))
    (G : (Fin (m + 1) → Pt n) → M) :
    ∑ ϕ, G ϕ = ∑ ϕ : Fin m → Pt n, ∑ z, G (Fin.insertNth y z ϕ) := by
  rw [← (Fin.insertNthEquiv (fun _ => Pt n) y).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Summing over the assignments where `y` sits on the point of `v`. -/
private theorem deld_sum_coin {M : Type*} [AddCommMonoid M] {m : ℕ} (y : Fin (m + 1)) (v : Fin m)
    (G : (Fin (m + 1) → Pt n) → M) :
    ∑ ϕ, (if ϕ y = ϕ (y.succAbove v) then G ϕ else 0) =
      ∑ ϕ : Fin m → Pt n, G (Fin.insertNth y (ϕ v) ϕ) := by
  rw [deld_sum_insertNth y]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_ite_eq']
  simp

/-! ### The edges and weights of a leaf deletion -/

section Leaf

variable {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {a' : Fin m} {α : Color}

/-- The neighbors of the leaf `y`. -/
private theorem deld_nb_leaf (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    {β : Color} {v : Fin (m + 1)} (h : H.nb y β = some v) : β = α ∧ v = a := by
  have hβ : β = α := by
    by_contra hβ
    rw [hyβ β hβ] at h
    exact absurd h (by simp)
  subst hβ
  have h2 := H.nb_symm _ _ _ hay
  rw [h2] at h
  exact ⟨rfl, (Option.some.inj h).symm⟩

/-- An edge into the leaf `y` comes from `a`. -/
private theorem deld_nb_to_leaf (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    {β : Color} {u : Fin (m + 1)} (h : H.nb u β = some y) : β = α ∧ u = a :=
  deld_nb_leaf hay hyβ (H.nb_symm _ _ _ h)

/-- **The edges of `H` are the edges of `H − y` and the edge `a —α— y`.** -/
private theorem deld_edges_eq (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) :
    H.edges = insert (if a < y then (a, α, y) else (y, α, a))
      ((AbsForest.dropLeaf H y hy).edges.map
        ⟨fun q => (y.succAbove q.1, q.2.1, y.succAbove q.2.2), fun q q' h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.succAbove_right_injective h.1)
            (Prod.ext h.2.1 (Fin.succAbove_right_injective h.2.2))⟩) := by
  have hne : a ≠ y := fun h => H.nb_irrefl a α (h ▸ hay)
  ext ⟨u, β, v⟩
  rw [Finset.mem_insert, Finset.mem_map]
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases huy : u = y
    · subst huy
      obtain ⟨rfl, rfl⟩ := deld_nb_leaf hay hyβ h1
      left
      rw [ite_eq_right (not_lt.2 h2.le)]
    by_cases hvy : v = y
    · subst hvy
      obtain ⟨rfl, rfl⟩ := deld_nb_to_leaf hay hyβ h1
      left
      rw [ite_eq_left h2]
    · right
      obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq huy
      obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq hvy
      refine ⟨(u', β, v'), ⟨dropLeaf_nb_eq_some.2 h1, ?_⟩, rfl⟩
      exact (Fin.strictMono_succAbove y).lt_iff_lt.1 h2
  · rintro (h | ⟨⟨u', β', v'⟩, ⟨h1, h2⟩, h3⟩)
    · split_ifs at h with hlt
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hay, hlt⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨H.nb_symm _ _ _ hay, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩
    · change (y.succAbove u', β', y.succAbove v') = (u, β, v) at h3
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨dropLeaf_nb_eq_some.1 h1, Fin.strictMono_succAbove y h2⟩

/-- **The reference weight of `H` is that of `H − y` times the kernel of the leaf edge.** -/
private theorem deld_refWeight_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) :
    refWeight ℓ H (Fin.insertNth y z ϕ) =
      refWeight ℓ (AbsForest.dropLeaf H y hy) ϕ * kappa ℓ α (ϕ a') z := by
  unfold refWeight
  rw [deld_edges_eq haa hay hyβ hy, Finset.prod_insert, Finset.prod_map]
  · rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      change kappa ℓ q.2.1 ((Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) (y.succAbove q.1))
        ((Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) (y.succAbove q.2.2)) = _
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    · subst haa
      split_ifs
      · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        exact kappa_symm _ _ _
  · rw [Finset.mem_map]
    rintro ⟨q, _, h⟩
    split_ifs at h
    · change (y.succAbove q.1, q.2.1, y.succAbove q.2.2) = _ at h
      simp only [Prod.mk.injEq] at h
      exact Fin.succAbove_ne y _ h.2.2
    · change (y.succAbove q.1, q.2.1, y.succAbove q.2.2) = _ at h
      simp only [Prod.mk.injEq] at h
      exact Fin.succAbove_ne y _ h.1

/-- The boundary pattern of an assignment with an inserted point. -/
private theorem deld_bdSet_insertNth_eq_iff (B : Finset (Pt n)) (F : Finset (Fin (m + 1)))
    (z : Pt n)
    (ϕ : Fin m → Pt n) :
    bdSet B (Fin.insertNth y z ϕ) = F ↔ bdSet B ϕ = dropLeafPat y F ∧ (z ∈ B ↔ y ∈ F) := by
  constructor
  · intro h
    refine ⟨by rw [← dropLeafPat_bdSet B y z ϕ, h], ?_⟩
    rw [← h]
    simp [bdSet]
  · rintro ⟨h1, h2⟩
    ext w
    rcases Fin.eq_self_or_eq_succAbove y w with rfl | ⟨u, rfl⟩
    · simp [bdSet, h2]
    · have := Finset.ext_iff.1 h1 u
      simpa [bdSet, dropLeafPat] using this

/-- **The conditional distribution of `H` in terms of that of `H − y`**:
`μ_F(ϕ ∪ {y ↦ z}) = c · ν(ϕ) · w(ϕ a', z)` with a constant `c ≥ 0` (the ratio of the
normalizations) and the leaf weight `w` (`deldWt`). -/
private theorem deld_condDist_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (B : Finset (Pt n)) (F : Finset (Fin (m + 1))) :
    ∃ cc : ℝ, 0 ≤ cc ∧ ∀ ϕ z, condDist ℓ H B F (Fin.insertNth y z ϕ) =
      cc * condDist ℓ (AbsForest.dropLeaf H y hy) B (dropLeafPat y F) ϕ *
        deldWt ℓ α B (y ∈ F) (ϕ a') z := by
  set H' := AbsForest.dropLeaf H y hy
  set Z := ∑ ψ, if bdSet B ψ = F then refWeight ℓ H ψ else 0
  set Z' := ∑ ψ, if bdSet B ψ = dropLeafPat y F then refWeight ℓ H' ψ else 0
  have hw' : ∀ ψ, 0 ≤ if bdSet B ψ = dropLeafPat y F then refWeight ℓ H' ψ else 0 := by
    intro ψ
    split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl
  have hw : ∀ ψ, 0 ≤ if bdSet B ψ = F then refWeight ℓ H ψ else 0 := by
    intro ψ
    split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl
  have hZ' : 0 ≤ Z' := Finset.sum_nonneg fun ψ _ => hw' ψ
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun ψ _ => hw ψ
  refine ⟨Z' / Z, div_nonneg hZ' hZ, fun ϕ z => ?_⟩
  have hnum : (if bdSet B (Fin.insertNth y z ϕ) = F then refWeight ℓ H (Fin.insertNth y z ϕ)
      else 0) = (if bdSet B ϕ = dropLeafPat y F then refWeight ℓ H' ϕ else 0) *
        deldWt ℓ α B (y ∈ F) (ϕ a') z := by
    rw [deld_refWeight_insertNth haa hay hyβ hy]
    unfold deldWt
    by_cases h1 : bdSet B ϕ = dropLeafPat y F <;> by_cases h2 : (z ∈ B ↔ y ∈ F) <;>
      simp [h1, h2, deld_bdSet_insertNth_eq_iff, H']
  unfold condDist
  change (if bdSet B (Fin.insertNth y z ϕ) = F then refWeight ℓ H (Fin.insertNth y z ϕ)
      else 0) / Z = Z' / Z * ((if bdSet B ϕ = dropLeafPat y F then refWeight ℓ H' ϕ else 0) / Z')
        * deldWt ℓ α B (y ∈ F) (ϕ a') z
  rw [hnum]
  rcases hZ'.lt_or_eq with hpos | hzero
  · field_simp
  · have h0 : (if bdSet B ϕ = dropLeafPat y F then refWeight ℓ H' ϕ else 0) = 0 := by
      refine le_antisymm ?_ (hw' ϕ)
      calc _ ≤ Z' := Finset.single_le_sum (f := fun ψ => if bdSet B ψ = dropLeafPat y F then
            refWeight ℓ H' ψ else 0) (fun ψ _ => hw' ψ) (Finset.mem_univ ϕ)
        _ = 0 := hzero.symm
    rw [h0, ← hzero]
    simp

end Leaf

/-! ### Weighted vectors -/

section Weighted

variable {m : ℕ} {X : Type} [Fintype X]

/-- The squared norm of a weighted coefficient vector. -/
private theorem deld_norm_sq_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X f‖ ^ 2 = ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ‖((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hμ ϕ)]

/-- The inner product of weighted coefficient vectors. -/
private theorem deld_inner_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ⟪weightMap μ X f, weightMap μ X g⟫_ℂ = ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, g ϕ⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ⟪((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x, ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * g ϕ x⟫_ℂ = _
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h : ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * ((Real.sqrt (μ ϕ) : ℝ) : ℂ) = ((μ ϕ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ ϕ)]
  linear_combination (g ϕ x * (starRingEnd ℂ) (f ϕ x)) * h

/-- The squared norm of the injective part of a weighted coefficient vector. -/
private theorem deld_norm_sq_injProj_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖injProj n m X (weightMap μ X f)‖ ^ 2 =
      ∑ ϕ, if Function.Injective ϕ then μ ϕ * ‖f ϕ‖ ^ 2 else 0 := by
  have h : injProj n m X (weightMap μ X f) =
      weightMap μ X (fun ϕ => if Function.Injective ϕ then f ϕ else 0) := by
    ext p
    change diagProj _ _ p = _
    rw [diagProj_apply]
    change _ = ((Real.sqrt (μ p.1) : ℝ) : ℂ) * (if Function.Injective p.1 then f p.1 else 0) p.2
    split_ifs <;> simp [weightMap]
  rw [h, deld_norm_sq_weightMap hμ]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  split_ifs <;> simp

/-- **Cauchy–Schwarz with nonnegative weights**:
`‖∑ cᵢ vᵢ‖² ≤ (∑ cᵢ) ∑ cᵢ ‖vᵢ‖²`. -/
private theorem deld_norm_sq_sum_smul_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (v : ι → EuclideanSpace ℂ X) :
    ‖∑ i ∈ s, ((c i : ℝ) : ℂ) • v i‖ ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, ((c i : ℝ) : ℂ) • v i‖ ≤ ∑ i ∈ s, Real.sqrt (c i) *
      (Real.sqrt (c i) * ‖v i‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc i), ← mul_assoc,
      Real.mul_self_sqrt (hc i)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖v i‖)
  have h3 : ∀ i, Real.sqrt (c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  have h4 : ∀ i, (Real.sqrt (c i) * ‖v i‖) ^ 2 = c i * ‖v i‖ ^ 2 := fun i => by
    rw [mul_pow, h3]
  simp only [h3, h4] at h2
  calc ‖∑ i ∈ s, ((c i : ℝ) : ℂ) • v i‖ ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (c i) * (Real.sqrt (c i) * ‖v i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
private theorem deld_norm_sq_add_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h0 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

end Weighted

/-! ### `J†` on Case-2 coefficient vectors -/

section LeafCoef

variable {m : ℕ} {X : Type} [Fintype X]

/-- **The Case-2 coefficient in terms of `H − y`**: if `μ(ϕ ∪ {y ↦ z}) = c ν(ϕ) w(ϕ, z)` with
`w ≤ κ_α(ϕ a', ·)` a restriction of the kernel, then `leafDelCoef(√μ f) = √ν · √c ·
∑_{z ∉ ϕ(U⁻)} w(ϕ, z) f(ϕ ∪ {y ↦ z})`. -/
private theorem deld_leafDelCoef_weightMap (α : Color) (y : Fin (m + 1)) (a' : Fin m)
    {μ : (Fin (m + 1) → Pt n) → ℝ} {ν : (Fin m → Pt n) → ℝ} (hν : ∀ ϕ, 0 ≤ ν ϕ)
    (w : Pt n → Pt n → ℝ) (hw : ∀ x z, w x z = 0 ∨ w x z = kappa ℓ α x z) {cc : ℝ}
    (hcc : 0 ≤ cc) (hμ : ∀ ϕ z, μ (Fin.insertNth y z ϕ) = cc * ν ϕ * w (ϕ a') z)
    (f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X) :
    leafDelCoef ℓ α y a' (weightMap μ X f) = weightMap ν X (fun ϕ =>
      ((Real.sqrt cc : ℝ) : ℂ) • ∑ z, if ∃ u, ϕ u = z then 0 else
        ((w (ϕ a') z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) := by
  ext ⟨ϕ, x⟩
  simp only [leafDelCoef, weightMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · simp
  · rw [hμ]
    have hk : Real.sqrt (kappa ℓ α (ϕ a') z) * Real.sqrt (cc * ν ϕ * w (ϕ a') z) =
        Real.sqrt (ν ϕ) * (Real.sqrt cc * w (ϕ a') z) := by
      rcases hw (ϕ a') z with h0 | h0
      · rw [h0]
        simp
      · rw [h0, Real.sqrt_mul (mul_nonneg hcc (hν ϕ)), Real.sqrt_mul hcc]
        have hk0 := kappa_nonneg (ℓ := ℓ) α (ϕ a') z
        have : Real.sqrt (kappa ℓ α (ϕ a') z) * Real.sqrt (kappa ℓ α (ϕ a') z) =
            kappa ℓ α (ϕ a') z := Real.mul_self_sqrt hk0
        linear_combination (Real.sqrt cc * Real.sqrt (ν ϕ)) * this
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hk' := congrArg (fun r : ℝ => (r : ℂ)) hk
    push_cast at hk'
    linear_combination (f (Fin.insertNth y z ϕ) x) * hk'

/-- **The norm of a Case-2 coefficient vector** in terms of `H − y`. -/
private theorem deld_norm_sq_weightMap_insertNth (y : Fin (m + 1)) (a' : Fin m)
    {μ : (Fin (m + 1) → Pt n) → ℝ} (hμ0 : ∀ ϕ, 0 ≤ μ ϕ) {ν : (Fin m → Pt n) → ℝ}
    (w : Pt n → Pt n → ℝ) {cc : ℝ} (hμ : ∀ ϕ z, μ (Fin.insertNth y z ϕ) = cc * ν ϕ * w (ϕ a') z)
    (f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X f‖ ^ 2 =
      cc * ∑ ϕ, ν ϕ * ∑ z, w (ϕ a') z * ‖f (Fin.insertNth y z ϕ)‖ ^ 2 := by
  rw [deld_norm_sq_weightMap hμ0, deld_sum_insertNth y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hμ]
  ring

end LeafCoef

/-! ### Reachability in a graph with a pendant vertex -/

/-- The retraction of `Fin (m + 1)` onto `Fin m` sending `y` to `a'` and `y.succAbove u` to
`u`. -/
private def deldRetr {m : ℕ} (y : Fin (m + 1)) (a' : Fin m) (x : Fin (m + 1)) : Fin m :=
  (finSuccEquiv' y x).getD a'

private theorem deldRetr_succAbove {m : ℕ} (y : Fin (m + 1)) (a' u : Fin m) :
    deldRetr y a' (y.succAbove u) = u := by
  simp [deldRetr, finSuccEquiv'_succAbove]

private theorem deldRetr_self {m : ℕ} (y : Fin (m + 1)) (a' : Fin m) : deldRetr y a' y = a' := by
  simp [deldRetr, finSuccEquiv'_at]

/-- Reachability passes to the retraction (the pendant edge collapses). -/
private theorem deld_reach_retr {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {G' : SimpleGraph (Fin m)}
    {y : Fin (m + 1)} {a' : Fin m}
    (h1 : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (h2 : ∀ x, G.Adj y x → x = y.succAbove a') {x x' : Fin (m + 1)} (h : G.Reachable x x') :
    G'.Reachable (deldRetr y a' x) (deldRetr y a' x') := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    rcases Fin.eq_self_or_eq_succAbove y u with hu | ⟨u', rfl⟩
    · rw [hu] at huv ⊢
      rw [h2 v huv, deldRetr_self, deldRetr_succAbove]
    · rcases Fin.eq_self_or_eq_succAbove y v with hv | ⟨v', rfl⟩
      · rw [hv] at huv ⊢
        rw [h2 _ huv.symm, deldRetr_self, deldRetr_succAbove]
      · rw [deldRetr_succAbove, deldRetr_succAbove]
        exact ((h1 u' v').2 huv).reachable

/-- **Reachability between old vertices** of a graph with a pendant vertex `y`. -/
private theorem deld_reach_iff {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {G' : SimpleGraph (Fin m)}
    {y : Fin (m + 1)} {a' : Fin m}
    (h1 : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (h2 : ∀ x, G.Adj y x → x = y.succAbove a') (u v : Fin m) :
    G.Reachable (y.succAbove u) (y.succAbove v) ↔ G'.Reachable u v := by
  constructor
  · intro h
    have := deld_reach_retr h1 h2 h
    rwa [deldRetr_succAbove, deldRetr_succAbove] at this
  · intro h
    exact h.map ⟨y.succAbove, fun hab => (h1 _ _).1 hab⟩

/-- **Reachability of the pendant vertex `y`**. -/
private theorem deld_reach_y_iff {m : ℕ} {G : SimpleGraph (Fin (m + 1))} {G' : SimpleGraph (Fin m)}
    {y : Fin (m + 1)} {a' : Fin m}
    (h1 : ∀ u v, G'.Adj u v ↔ G.Adj (y.succAbove u) (y.succAbove v))
    (h2 : ∀ x, G.Adj y x → x = y.succAbove a') (u : Fin m) :
    G.Reachable (y.succAbove u) y ↔ G.Adj (y.succAbove a') y ∧ G'.Reachable u a' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨p⟩ := h.symm
      have hnil : ¬ p.Nil := fun hp => Fin.succAbove_ne y u hp.eq.symm
      have hadj := p.adj_snd hnil
      rw [h2 _ hadj] at hadj
      exact hadj.symm
    · have := deld_reach_retr h1 h2 h
      rwa [deldRetr_succAbove, deldRetr_self] at this
  · rintro ⟨hadj, hr⟩
    exact ((deld_reach_iff h1 h2 u a').2 hr).trans hadj.reachable

/-! ### The structure of `H` and `H − y` -/

section Struct

variable {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {a' : Fin m} {α : Color}

private theorem deld_graph_adj_iff (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (u v : Fin m) :
    (AbsForest.dropLeaf H y hy).graph.Adj u v ↔
      H.graph.Adj (y.succAbove u) (y.succAbove v) := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj, ne_eq, dropLeaf_nb_eq_some,
    Fin.succAbove_right_inj]

private theorem deld_graph_adj_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) {x : Fin (m + 1)} (h : H.graph.Adj y x) :
    x = y.succAbove a' := by
  rw [haa]
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
  · exact (deld_nb_leaf hay hyβ hβ).2
  · exact (deld_nb_to_leaf hay hyβ hβ).2

private theorem deld_treeGraph_adj_iff (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (z : Pt n)
    (ϕ : Fin m → Pt n) (u v : Fin m) :
    (treeGraph (AbsForest.dropLeaf H y hy) ϕ).Adj u v ↔
      (treeGraph H (Fin.insertNth y z ϕ)).Adj (y.succAbove u) (y.succAbove v) := by
  simp only [treeGraph, SimpleGraph.fromRel_adj, ne_eq, dropLeaf_nb_eq_some,
    Fin.succAbove_right_inj, Fin.insertNth_apply_succAbove]

private theorem deld_treeGraph_adj_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (ψ : Fin (m + 1) → Pt n) {x : Fin (m + 1)}
    (h : (treeGraph H ψ).Adj y x) : x = y.succAbove a' := by
  refine deld_graph_adj_y haa hay hyβ ?_
  simp only [treeGraph, AbsForest.graph, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨β, hβ, -⟩ | ⟨β, hβ, -⟩
  · exact Or.inl ⟨β, hβ⟩
  · exact Or.inr ⟨β, hβ⟩

private theorem deld_graph_adj_a_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y) :
    H.graph.Adj (y.succAbove a') y := by
  rw [haa]
  exact ⟨fun h => H.nb_irrefl a α (h ▸ hay), Or.inl ⟨α, hay⟩⟩

private theorem deld_treeGraph_adj_a_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (z : Pt n) (ϕ : Fin m → Pt n) :
    (treeGraph H (Fin.insertNth y z ϕ)).Adj (y.succAbove a') y ↔
      ¬ (ϕ a' ∈ weldPts n ∧ z ∈ weldPts n) := by
  subst haa
  simp only [treeGraph, SimpleGraph.fromRel_adj, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same]
  constructor
  · rintro ⟨-, ⟨β, hβ, hw⟩ | ⟨β, hβ, hw⟩⟩
    · exact hw
    · exact fun h => hw ⟨h.2, h.1⟩
  · intro hw
    exact ⟨Fin.succAbove_ne y a', Or.inl ⟨α, hay, hw⟩⟩

/-! #### Components, tree components and fixed sets -/

private theorem deld_mem_comp_iff (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (u v : Fin m) :
    y.succAbove v ∈ H.comp (y.succAbove u) ↔ v ∈ (AbsForest.dropLeaf H y hy).comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact deld_reach_iff (deld_graph_adj_iff hy) (fun x h => deld_graph_adj_y haa hay hyβ h) u v

private theorem deld_y_mem_comp_iff (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (u : Fin m) :
    y ∈ H.comp (y.succAbove u) ↔ a' ∈ (AbsForest.dropLeaf H y hy).comp u := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [deld_reach_y_iff (deld_graph_adj_iff hy) (fun x h => deld_graph_adj_y haa hay hyβ h) u]
  exact and_iff_right (deld_graph_adj_a_y haa hay)

private theorem deld_mem_treeComp_iff (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) (u v : Fin m) :
    y.succAbove v ∈ treeComp H (Fin.insertNth y z ϕ) (y.succAbove u) ↔
      v ∈ treeComp (AbsForest.dropLeaf H y hy) ϕ u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact deld_reach_iff (deld_treeGraph_adj_iff hy z ϕ)
    (fun x h => deld_treeGraph_adj_y haa hay hyβ _ h) u v

private theorem deld_y_mem_treeComp_iff (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) (u : Fin m) :
    y ∈ treeComp H (Fin.insertNth y z ϕ) (y.succAbove u) ↔
      ¬ (ϕ a' ∈ weldPts n ∧ z ∈ weldPts n) ∧ a' ∈ treeComp (AbsForest.dropLeaf H y hy) ϕ u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [deld_reach_y_iff (deld_treeGraph_adj_iff hy z ϕ)
    (fun x h => deld_treeGraph_adj_y haa hay hyβ _ h) u, deld_treeGraph_adj_a_y haa hay]

private theorem deld_mem_treeComp_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) {v : Fin m}
    (h : y.succAbove v ∈ treeComp H (Fin.insertNth y z ϕ) y) :
    v ∈ treeComp (AbsForest.dropLeaf H y hy) ϕ a' := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  have := (deld_reach_y_iff (deld_treeGraph_adj_iff hy z ϕ)
    (fun x h => deld_treeGraph_adj_y haa hay hyβ _ h) v).1 h.symm
  exact this.2.symm

private theorem deld_mem_fixSet_iff (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) (u v : Fin m) :
    y.succAbove v ∈ fixSet H (Fin.insertNth y z ϕ) (y.succAbove u) ↔
      v ∈ fixSet (AbsForest.dropLeaf H y hy) ϕ u := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [deld_mem_treeComp_iff haa hay hyβ hy]
  constructor
  · rintro (h | ⟨w, hw, hwv⟩)
    · exact Or.inl h
    · rcases Fin.eq_self_or_eq_succAbove y w with rfl | ⟨w', rfl⟩
      · have hva := Fin.succAbove_right_injective (deld_graph_adj_y haa hay hyβ hwv)
        subst hva
        exact Or.inl ((deld_y_mem_treeComp_iff haa hay hyβ hy z ϕ u).1 hw).2
      · rw [deld_mem_treeComp_iff haa hay hyβ hy] at hw
        exact Or.inr ⟨w', hw, (deld_graph_adj_iff hy w' v).2 hwv⟩
  · rintro (h | ⟨w, hw, hwv⟩)
    · exact Or.inl h
    · refine Or.inr ⟨y.succAbove w, ?_, (deld_graph_adj_iff hy w v).1 hwv⟩
      rwa [deld_mem_treeComp_iff haa hay hyβ hy]

private theorem deld_mem_fixSet_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) (ϕ : Fin m → Pt n) {v : Fin m}
    (h : y.succAbove v ∈ fixSet H (Fin.insertNth y z ϕ) y) :
    v ∈ fixSet (AbsForest.dropLeaf H y hy) ϕ a' := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with h | ⟨w, hw, hwv⟩
  · exact Or.inl (deld_mem_treeComp_y haa hay hyβ hy z ϕ h)
  · rcases Fin.eq_self_or_eq_succAbove y w with rfl | ⟨w', rfl⟩
    · have hva := Fin.succAbove_right_injective (deld_graph_adj_y haa hay hyβ hwv)
      subst hva
      exact Or.inl (mem_treeComp_self _ ϕ v)
    · exact Or.inr ⟨w', deld_mem_treeComp_y haa hay hyβ hy z ϕ hw,
        (deld_graph_adj_iff hy w' v).2 hwv⟩

/-! #### Fixed data and outsides -/

/-- Equal fixed data means agreement on the fixed set. -/
private theorem deld_eq_of_fixedData_eq {k : ℕ} {G : AbsForest n k} {ϕ ψ : Fin k → Pt n}
    {u v : Fin k}
    (h : fixedData G ϕ u = fixedData G ψ u) (hv : v ∈ fixSet G ϕ u) : ψ v = ϕ v := by
  have h2 := congrFun (congrArg Prod.snd h) v
  simp only [fixedData, hv, ite_true] at h2
  by_cases hv' : v ∈ fixSet G ψ u
  · simp only [hv', ite_true, Option.some.injEq] at h2
    exact h2.symm
  · simp [hv'] at h2

private theorem deld_fixedData_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) {ϕ ψ : Fin m → Pt n} {u : Fin m}
    (h : fixedData (AbsForest.dropLeaf H y hy) ϕ u = fixedData (AbsForest.dropLeaf H y hy) ψ u) :
    fixedData H (Fin.insertNth y z ϕ) (y.succAbove u) =
      fixedData H (Fin.insertNth y z ψ) (y.succAbove u) := by
  refine (fixedData_eq_of_eqOn_fixSet fun v hv => ?_).symm
  rcases Fin.eq_self_or_eq_succAbove y v with rfl | ⟨v', rfl⟩
  · simp
  · rw [deld_mem_fixSet_iff haa hay hyβ hy] at hv
    simp only [Fin.insertNth_apply_succAbove]
    exact deld_eq_of_fixedData_eq h hv

private theorem deld_fixedData_insertNth_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) {ϕ ψ : Fin m → Pt n}
    (h : fixedData (AbsForest.dropLeaf H y hy) ϕ a' =
      fixedData (AbsForest.dropLeaf H y hy) ψ a') :
    fixedData H (Fin.insertNth y z ϕ) y = fixedData H (Fin.insertNth y z ψ) y := by
  refine (fixedData_eq_of_eqOn_fixSet fun v hv => ?_).symm
  rcases Fin.eq_self_or_eq_succAbove y v with rfl | ⟨v', rfl⟩
  · simp
  · have hv' := deld_mem_fixSet_y haa hay hyβ hy z ϕ hv
    simp only [Fin.insertNth_apply_succAbove]
    exact deld_eq_of_fixedData_eq h hv'

private theorem deld_outside_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) {ϕ ψ : Fin m → Pt n} {c : Fin m}
    (h : outside (AbsForest.dropLeaf H y hy) c ϕ = outside (AbsForest.dropLeaf H y hy) c ψ) :
    outside H (y.succAbove c) (Fin.insertNth y z ϕ) =
      outside H (y.succAbove c) (Fin.insertNth y z ψ) := by
  funext v
  rcases Fin.eq_self_or_eq_succAbove y v with rfl | ⟨v', rfl⟩
  · simp [outside]
  · have h2 := congrFun h v'
    simp only [outside, Fin.insertNth_apply_succAbove, deld_mem_comp_iff haa hay hyβ hy] at h2 ⊢
    exact h2

private theorem deld_fixedData_removeNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {ϕ ψ : Fin (m + 1) → Pt n} {u : Fin m}
    (h : fixedData H ϕ (y.succAbove u) = fixedData H ψ (y.succAbove u)) :
    fixedData (AbsForest.dropLeaf H y hy) (fun v => ϕ (y.succAbove v)) u =
      fixedData (AbsForest.dropLeaf H y hy) (fun v => ψ (y.succAbove v)) u := by
  refine (fixedData_eq_of_eqOn_fixSet fun v hv => ?_).symm
  have hϕ : Fin.insertNth y (ϕ y) (fun v => ϕ (y.succAbove v)) = ϕ :=
    Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩
  rw [← deld_mem_fixSet_iff haa hay hyβ hy (ϕ y), hϕ] at hv
  exact deld_eq_of_fixedData_eq h hv

private theorem deld_outside_removeNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {ϕ ψ : Fin (m + 1) → Pt n} {c : Fin m}
    (h : outside H (y.succAbove c) ϕ = outside H (y.succAbove c) ψ) :
    outside (AbsForest.dropLeaf H y hy) c (fun v => ϕ (y.succAbove v)) =
      outside (AbsForest.dropLeaf H y hy) c (fun v => ψ (y.succAbove v)) := by
  funext v
  have h2 := congrFun h (y.succAbove v)
  simp only [outside, deld_mem_comp_iff haa hay hyβ hy] at h2 ⊢
  exact h2

end Struct

/-! ### Functions of fixed data -/

/-- A function that is constant on the classes of equal fixed data and outside is a function of
them. -/
private theorem deld_fixedFun_of_eq {k : ℕ} {G : AbsForest n k} {c u : Fin k} {X : Type} [Fintype X]
    {f : (Fin k → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ ϕ ψ, fixedData G ϕ u = fixedData G ψ u → outside G c ϕ = outside G c ψ →
      f ϕ = f ψ) : FixedFun G c u f := by
  refine ⟨fun d o => if hex : ∃ ψ, fixedData G ψ u = d ∧ outside G c ψ = o then
    f hex.choose else 0, fun ϕ => ?_⟩
  have hex : ∃ ψ, fixedData G ψ u = fixedData G ϕ u ∧ outside G c ψ = outside G c ϕ :=
    ⟨ϕ, rfl, rfl⟩
  beta_reduce
  rw [dite_eq_left hex]
  exact (h _ _ hex.choose_spec.1 hex.choose_spec.2).symm

/-- A function of the fixed data is constant on the classes. -/
private theorem deld_eq_of_fixedFun {k : ℕ} {G : AbsForest n k} {c u : Fin k} {X : Type} [Fintype X]
    {f : (Fin k → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun G c u f) {ϕ ψ : Fin k → Pt n}
    (h1 : fixedData G ϕ u = fixedData G ψ u) (h2 : outside G c ϕ = outside G c ψ) :
    f ϕ = f ψ := by
  obtain ⟨g, hg⟩ := hf
  rw [hg ϕ, hg ψ, h1, h2]

/-- Multiplying by a function of the location of a fixed vertex. -/
private theorem deld_fixedFun_smul_loc {k : ℕ} {G : AbsForest n k} {c u r : Fin k} {X : Type}
    [Fintype X] {f : (Fin k → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun G c u f)
    (hr : ∀ ϕ, r ∈ fixSet G ϕ u) (θ : Pt n → ℂ) :
    FixedFun G c u (fun ϕ => θ (ϕ r) • f ϕ) := by
  refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_
  rw [deld_eq_of_fixedFun hf h1 h2, deld_eq_of_fixedData_eq h1 (hr ϕ)]

/-! ### Transfer of coefficient spaces between `H` and `H − y` -/

section Transfer

variable {m : ℕ} {H : AbsForest n (m + 1)} {a y : Fin (m + 1)} {a' : Fin m} {α : Color}
variable {X : Type} [Fintype X]

/-- Splitting a sum over a subset of `Fin (m + 1)` at `y`. -/
private theorem deld_sum_split {M : Type*} [AddCommMonoid M] (S : Finset (Fin (m + 1)))
    (G : Fin (m + 1) → M) :
    ∑ u ∈ S, G u = (if y ∈ S then G y else 0) +
      ∑ u ∈ Finset.univ.filter (fun u => y.succAbove u ∈ S), G (y.succAbove u) := by
  have h1 : ∑ u ∈ S, G u = ∑ u, if u ∈ S then G u else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fin.sum_univ_succAbove _ y, Finset.sum_filter]

/-- The minimum of the image of a set under `y.succAbove`. -/
private theorem deld_min'_eq {S : Finset (Fin (m + 1))} {S' : Finset (Fin m)}
    (h : S = S'.image y.succAbove) (hS : S.Nonempty) (hS' : S'.Nonempty) :
    S.min' hS = y.succAbove (S'.min' hS') := by
  subst h
  exact Finset.min'_image (Fin.strictMono_succAbove y).monotone S' _

/-- A function of fixed data of `H` at an old vertex, composed with an insertion, is a function of
fixed data of `H − y`. -/
private theorem deld_fixedFun_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) {c u : Fin m} {k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H (y.succAbove c) (y.succAbove u) k) :
    FixedFun (AbsForest.dropLeaf H y hy) c u (fun ϕ => k (Fin.insertNth y z ϕ)) :=
  deld_fixedFun_of_eq fun _ _ h1 h2 => deld_eq_of_fixedFun hk
    (deld_fixedData_insertNth haa hay hyβ hy z h1) (deld_outside_insertNth haa hay hyβ hy z h2)

/-- The same at the leaf `y` itself: a function of `W^fix_y(H)` becomes a function of
`W^fix_{a'}(H − y)`. -/
private theorem deld_fixedFun_insertNth_y (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    (z : Pt n) {c : Fin m} {k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H (y.succAbove c) y k) :
    FixedFun (AbsForest.dropLeaf H y hy) c a' (fun ϕ => k (Fin.insertNth y z ϕ)) :=
  deld_fixedFun_of_eq fun _ _ h1 h2 => deld_eq_of_fixedFun hk
    (deld_fixedData_insertNth_y haa hay hyβ hy z h1) (deld_outside_insertNth haa hay hyβ hy z h2)

/-- **Coefficient spaces of components pass to `H − y`** (by inserting a fixed point for `y`),
provided `y` is not a boundary vertex or not in the component. -/
private theorem deld_compCoef_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {F : Finset (Fin (m + 1))} {c : Fin m}
    (hc : y ∉ F ∨ a' ∉ (AbsForest.dropLeaf H y hy).comp c)
    {k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hk : k ∈ compCoef H F (y.succAbove c) X)
    (z : Pt n) :
    (fun ϕ => k (Fin.insertNth y z ϕ)) ∈
      compCoef (AbsForest.dropLeaf H y hy) (dropLeafPat y F) c X := by
  have hyS : y ∉ F ∩ H.comp (y.succAbove c) := by
    intro h
    rw [Finset.mem_inter] at h
    rcases hc with hc | hc
    · exact hc h.1
    · exact hc ((deld_y_mem_comp_iff haa hay hyβ hy c).1 h.2)
  have hset : F ∩ H.comp (y.succAbove c) =
      (dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c).image y.succAbove := by
    ext w
    rcases Fin.eq_self_or_eq_succAbove y w with hw | ⟨w', rfl⟩
    · rw [hw]
      simp only [hyS, false_iff, Finset.mem_image, not_exists, not_and]
      exact fun x _ hx => Fin.succAbove_ne y x hx
    · rw [Finset.mem_image]
      constructor
      · intro h
        rw [Finset.mem_inter] at h
        refine ⟨w', Finset.mem_inter.2 ⟨?_, (deld_mem_comp_iff haa hay hyβ hy c w').1 h.2⟩, rfl⟩
        simp [dropLeafPat, h.1]
      · rintro ⟨x, hx, hxw⟩
        obtain rfl := Fin.succAbove_right_injective hxw
        rw [Finset.mem_inter] at hx ⊢
        refine ⟨?_, (deld_mem_comp_iff haa hay hyβ hy c x).2 hx.2⟩
        simpa [dropLeafPat] using hx.1
  by_cases hne : (F ∩ H.comp (y.succAbove c)).Nonempty
  · have hne' : (dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c).Nonempty := by
      rw [hset] at hne
      exact hne.of_image
    obtain ⟨g, hg, hkg⟩ := (mem_compCoef_of_nonempty hne).1 hk
    have hmin := deld_min'_eq hset hne hne'
    rw [mem_compCoef_of_nonempty hne']
    refine ⟨fun ϕ => g (Fin.insertNth y z ϕ), ?_, fun ϕ => ?_⟩
    · rw [hmin] at hg
      exact deld_fixedFun_insertNth haa hay hyβ hy z hg
    · rw [hkg, hmin]
      have hiff : F ∩ H.comp (y.succAbove c) ⊆ treeComp H (Fin.insertNth y z ϕ)
          (y.succAbove ((dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c).min' hne')) ↔
          dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c ⊆
            treeComp (AbsForest.dropLeaf H y hy) ϕ
              ((dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c).min' hne') := by
        rw [hset, Finset.image_subset_iff]
        exact forall₂_congr fun x _ => deld_mem_treeComp_iff haa hay hyβ hy z ϕ _ x
      simp only [hiff]
  · have hne' : ¬ (dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp c).Nonempty := by
      rw [hset] at hne
      exact fun h => hne (h.image _)
    obtain ⟨g, hg, hkg⟩ := (mem_compCoef_of_not_nonempty hne).1 hk
    rw [mem_compCoef_of_not_nonempty hne']
    refine ⟨fun u ϕ => g (y.succAbove u) (Fin.insertNth y z ϕ) +
      if u = a' ∧ y ∈ H.comp (y.succAbove c) then g y (Fin.insertNth y z ϕ) else 0,
      fun u => ?_, fun ϕ => ?_⟩
    · refine FixedFun.add (deld_fixedFun_insertNth haa hay hyβ hy z (hg (y.succAbove u))) ?_
      by_cases hu : u = a' ∧ y ∈ H.comp (y.succAbove c)
      · have h1 : (fun ϕ => if u = a' ∧ y ∈ H.comp (y.succAbove c) then
            g y (Fin.insertNth y z ϕ) else 0) = fun ϕ => g y (Fin.insertNth y z ϕ) :=
          funext fun ϕ => ite_eq_left hu
        rw [h1]
        obtain ⟨rfl, -⟩ := hu
        exact deld_fixedFun_insertNth_y haa hay hyβ hy z (hg y)
      · have h1 : (fun ϕ => if u = a' ∧ y ∈ H.comp (y.succAbove c) then
            g y (Fin.insertNth y z ϕ) else 0) = fun _ => 0 :=
          funext fun ϕ => ite_eq_right hu
        rw [h1]
        exact FixedFun.zero (X := X) (AbsForest.dropLeaf H y hy) c u
    · rw [hkg, deld_sum_split (y := y), Finset.sum_add_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr ?_ fun u _ => rfl
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact deld_mem_comp_iff haa hay hyβ hy c u
      · by_cases hyc : y ∈ H.comp (y.succAbove c)
        · have ha'c : a' ∈ (AbsForest.dropLeaf H y hy).comp c :=
            (deld_y_mem_comp_iff haa hay hyβ hy c).1 hyc
          rw [Finset.sum_eq_single a']
          · simp [hyc]
          · intro u _ hu
            simp [hu]
          · intro h
            exact absurd ha'c h
        · simp [hyc]

/-- **The coefficient space passes to `H − y`** if `y ∉ F`. -/
private theorem deld_coefS_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {F : Finset (Fin (m + 1))} (hyF : y ∉ F) {g : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ coefS H F X) (z : Pt n) :
    (fun ϕ => g (Fin.insertNth y z ϕ)) ∈
      coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X :=
  (Submodule.mem_iInf _).2 fun c => deld_compCoef_insertNth haa hay hyβ hy (Or.inl hyF)
    ((Submodule.mem_iInf _).1 hg (y.succAbove c)) z

/-- **Coefficients fixed at `a` pass to `H − y`**, also after multiplication by a function of the
location of `a'`. -/
private theorem deld_rootFixed_insertNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {F : Finset (Fin (m + 1))} {fa : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hfa : RootFixed H F a fa) (z : Pt n) (θ : Pt n → ℂ) :
    RootFixed (AbsForest.dropLeaf H y hy) (dropLeafPat y F) a'
      (fun ϕ => θ (ϕ a') • fa (Fin.insertNth y z ϕ)) := by
  obtain ⟨hfix, hbd, hoth⟩ := hfa
  subst haa
  refine ⟨?_, fun ϕ hϕ => ?_, fun c hc => ?_⟩
  · exact deld_fixedFun_smul_loc (deld_fixedFun_insertNth rfl hay hyβ hy z hfix)
      (fun ϕ => treeComp_subset_fixSet _ _ _ (mem_treeComp_self _ _ _)) θ
  · have hfa0 : fa (Fin.insertNth y z ϕ) ≠ 0 := right_ne_zero_of_smul hϕ
    have h := hbd _ hfa0
    intro w hw
    rw [Finset.mem_inter] at hw
    have h1 : y.succAbove w ∈ F ∩ H.comp (y.succAbove a') :=
      Finset.mem_inter.2 ⟨by simpa [dropLeafPat] using hw.1,
        (deld_mem_comp_iff rfl hay hyβ hy a' w).2 hw.2⟩
    exact (deld_mem_treeComp_iff rfl hay hyβ hy z ϕ a' w).1 (h h1)
  · have hc' : y.succAbove c ∉ H.comp (y.succAbove a') := by
      rw [deld_mem_comp_iff rfl hay hyβ hy]
      exact hc
    have ha'c : a' ∉ (AbsForest.dropLeaf H y hy).comp c := by
      intro h
      have h2 := comp_eq_of_mem h
      exact hc (h2 ▸ mem_comp_self (AbsForest.dropLeaf H y hy) c)
    have h1 := deld_compCoef_insertNth rfl hay hyβ hy (Or.inr ha'c) (hoth _ hc') z
    have h2 := compCoef_smul_outside (fun o => (o a').elim 0 θ) h1
    convert h2 using 2 with ϕ
    simp [outside, ha'c]

/-- **The averaged root part is good**: `∑_z w(ϕ a', z) f_a(ϕ ∪ {y ↦ z}) ∈ S(H − y, F⁻)`. -/
private theorem deld_avg_mem_coefS (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {F : Finset (Fin (m + 1))} {fa : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hfa : RootFixed H F a fa) (w : Pt n → Pt n → ℝ) :
    (fun ϕ => ∑ z, ((w (ϕ a') z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) ∈
      coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X := by
  have h : (fun ϕ => ∑ z, ((w (ϕ a') z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) =
      ∑ z, (fun ϕ => ((w (ϕ a') z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) := by
    funext ϕ
    rw [Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun z _ =>
    (deld_rootFixed_insertNth haa hay hyβ hy hfa z (fun x => ((w x z : ℝ) : ℂ))).mem_coefS

/-- **Back-transfer**: a function of the fixed data of `a'` in `H − y`, read on `ϕ ∘ y.succAbove`,
is a function of the fixed data of `a` in `H`. -/
private theorem deld_fixedFun_removeNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {k : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun (AbsForest.dropLeaf H y hy) a' a' k) :
    FixedFun H a a (fun ϕ => k (fun v => ϕ (y.succAbove v))) := by
  subst haa
  exact deld_fixedFun_of_eq fun _ _ h1 h2 => deld_eq_of_fixedFun hk
    (deld_fixedData_removeNth rfl hay hyβ hy h1) (deld_outside_removeNth rfl hay hyβ hy h2)

/-- Back-transfer of the boundary condition (`y ∉ F`). -/
private theorem deld_bdry_removeNth (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none)
    {F : Finset (Fin (m + 1))} (hyF : y ∉ F) {ϕ : Fin (m + 1) → Pt n}
    (h : dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp a' ⊆
      treeComp (AbsForest.dropLeaf H y hy) (fun v => ϕ (y.succAbove v)) a') :
    F ∩ H.comp a ⊆ treeComp H ϕ a := by
  subst haa
  intro w hw
  rw [Finset.mem_inter] at hw
  rcases Fin.eq_self_or_eq_succAbove y w with rfl | ⟨w', rfl⟩
  · exact absurd hw.1 hyF
  · have hϕ : Fin.insertNth y (ϕ y) (fun v => ϕ (y.succAbove v)) = ϕ :=
      Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩
    have h1 : w' ∈ dropLeafPat y F ∩ (AbsForest.dropLeaf H y hy).comp a' :=
      Finset.mem_inter.2 ⟨by simpa [dropLeafPat] using hw.1,
        (deld_mem_comp_iff rfl hay hyβ hy a' w').1 hw.2⟩
    have h2 := h h1
    rw [← deld_mem_treeComp_iff rfl hay hyβ hy (ϕ y), hϕ] at h2
    exact h2

end Transfer

/-! ### The root split at the vertex carrying the leaf -/

section Split

variable {m : ℕ} {X : Type} [Fintype X]

/-- The only neighbor of a leaf `y` hanging from `a`. -/
private theorem deld_leaf_adj {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) {x : Fin m} (h : H.graph.Adj y x) : x = a := by
  have hya := H.nb_symm _ _ _ hay
  have key : ∀ β, H.nb y β = some x → x = a := by
    intro β hβ
    by_cases hβα : β = α
    · subst hβα
      rw [hya] at hβ
      exact (Option.some.inj hβ).symm
    · rw [hyβ β hβα] at hβ
      exact absurd hβ (by simp)
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
  · exact key β hβ
  · exact key β (H.nb_symm _ _ _ hβ)

/-- A tree component containing the leaf `y` (and another vertex) contains `a`. -/
private theorem deld_mem_treeComp_of_leaf {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none) {ψ : Fin m → Pt n}
    {c : Fin m} (hy : y ∈ treeComp H ψ c) (hcy : c ≠ y) : a ∈ treeComp H ψ c := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨p⟩ := hy.symm
  cases p with
  | nil => exact absurd rfl hcy
  | @cons _ x _ h q =>
    have hx : x = a := by
      refine deld_leaf_adj hay hyβ ?_
      simp only [treeGraph, AbsForest.graph, SimpleGraph.fromRel_adj] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases h.2 with ⟨β, hβ, -⟩ | ⟨β, hβ, -⟩
      · exact Or.inl ⟨β, hβ⟩
      · exact Or.inr ⟨β, hβ⟩
    subst hx
    exact ⟨q.reverse⟩

/-- **Across a weld, the root is not in the tree component**: if the edge from `v` to its parent
(rooted at `a`) is a weld, then `a ∉ C^tree_v`. -/
private theorem deld_not_mem_treeComp_of_crossesWeld {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a v : Fin m} (hw : CrossesWeld H ψ a v) : a ∉ treeComp H ψ v := by
  obtain ⟨u, ⟨huv, hdist⟩, hu, hv⟩ := hw
  have hrv : H.graph.Reachable a v := by
    by_contra h
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h] at hdist
    omega
  have hru : H.graph.Reachable a u := hrv.trans huv.symm.reachable
  have hnr : ¬ (H.graph.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 H.acyclic huv)
  have hle : treeGraph H ψ ≤ H.graph.deleteEdges {s(u, v)} := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj]
    simp only [treeGraph, SimpleGraph.fromRel_adj] at hxy
    obtain ⟨hne, hxy⟩ := hxy
    refine ⟨?_, ?_⟩
    · simp only [AbsForest.graph, SimpleGraph.fromRel_adj]
      refine ⟨hne, ?_⟩
      rcases hxy with ⟨α, h1, _⟩ | ⟨α, h1, _⟩
      · exact Or.inl ⟨α, h1⟩
      · exact Or.inr ⟨α, h1⟩
    · intro he
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hu, hv⟩
        · exact h2 ⟨hv, hu⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hv, hu⟩
        · exact h2 ⟨hu, hv⟩
  have hau : (H.graph.deleteEdges {s(u, v)}).Reachable a u := by
    obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
    have he : s(u, v) ∉ p.edges := by
      intro he
      have hvs : v ∈ p.support := p.snd_mem_support_of_mem_edges he
      have h1 := SimpleGraph.dist_le (p.takeUntil v hvs)
      have h2 := p.length_takeUntil_le_length hvs
      omega
    exact ⟨p.toDeleteEdge _ he⟩
  intro ha
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact hnr ((ha.mono hle).trans hau).symm

/-- The leaf `y` is not in the fixed set of a vertex `v ≠ y` whose tree component misses `a`. -/
private theorem deld_leaf_not_mem_fixSet {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none) {ψ : Fin m → Pt n}
    {v : Fin m} (ha : a ∉ treeComp H ψ v) (hvy : v ≠ y) : y ∉ fixSet H ψ v := by
  intro h
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with h | ⟨w, hw, hwy⟩
  · exact ha (deld_mem_treeComp_of_leaf hay hyβ h hvy)
  · rw [deld_leaf_adj hay hyβ hwy.symm] at hw
    exact ha hw

/-- The leaf `y` has no strict descendants when the component is rooted at `a`. -/
private theorem deld_desc_leaf {H : AbsForest n m} {a y : Fin m} {α : Color}
    (hay : H.nb a α = some y)
    (hyβ : ∀ β, β ≠ α → H.nb y β = none) {w : Fin m} (hw : w ∈ desc H a y) : w = y := by
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hr, hd⟩ := hw
  have hadj : H.graph.Adj a y := ⟨fun h => H.nb_irrefl a α (h ▸ hay), Or.inl ⟨α, hay⟩⟩
  have h1 : H.graph.dist a y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
  by_contra hwy
  have hyw : H.graph.Reachable y w := hadj.symm.reachable.trans hr
  obtain ⟨p, hp⟩ := hyw.exists_walk_length_eq_dist
  cases p with
  | nil => exact hwy rfl
  | @cons _ x _ h q =>
    have hx : x = a := deld_leaf_adj hay hyβ h
    subst hx
    have h2 := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- **Weld-decomposition terms off the root are orthogonal to every function of `W^fix_a`** (add
the function to the root term and compare with `weldDecomp_orthogonal`). -/
private theorem deld_weldDecomp_orth_fixed {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset
    (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (hdec : IsWeldDecomp ℓ H B F a f fv)
    {v : Fin m} (hv : v ∈ H.comp a) (hva : v ≠ a) {k : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H a a k) :
    ∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ⟪fv v ϕ, k ϕ⟫_ℂ = 0 := by
  have hdk : IsWeldDecomp ℓ H B F a k (fun w => if w = a then k else 0) := by
    refine ⟨fun ϕ _ => ?_, fun w _ => ?_, fun w _ hwa ϕ hϕ => ?_, fun w _ hwa ϕ₀ => ?_⟩
    · change k ϕ = ∑ v ∈ H.comp a, (if v = a then k else 0) ϕ
      rw [← Finset.sum_apply, Finset.sum_ite_eq' (H.comp a) a, ite_eq_left (mem_comp_self H a)]
    · beta_reduce
      by_cases hw : w = a
      · rw [ite_eq_left hw]
        rw [hw]
        exact hk
      · rw [ite_eq_right hw]
        exact FixedFun.zero (X := X) H a w
    · simp [hwa] at hϕ
    · simp [hwa]
  have hsum := hdec.add hdk
  have h1 := weldDecomp_orthogonal hsum hv (mem_comp_self H a) hva (fun _ _ => 1)
  have h2 := weldDecomp_orthogonal hdec hv (mem_comp_self H a) hva (fun _ _ => 1)
  simp only [Pi.add_apply, hva, ite_true, ite_false, Pi.zero_apply, add_zero, mul_one,
    inner_add_right, mul_add, Finset.sum_add_distrib] at h1 h2
  rw [h2, zero_add] at h1
  exact h1

/-- A function depending only on the assignment outside the component of `c` is a function of
`outside H c` (copied from WT4). -/
private theorem deld_fun_of_outside {H : AbsForest n m} {c : Fin m} (G : (Fin m → Pt n) → ℂ)
    (hG : ∀ ϕ ψ, (∀ x ∉ H.comp c, ϕ x = ψ x) → G ϕ = G ψ) :
    ∃ θ : (Fin m → Option (Pt n)) → ℂ, ∀ ϕ, G ϕ = θ (outside H c ϕ) := by
  refine ⟨fun o => if h : ∃ ψ, outside H c ψ = o then G h.choose else 0, fun ϕ => ?_⟩
  have h : ∃ ψ, outside H c ψ = outside H c ϕ := ⟨ϕ, rfl⟩
  simp only [h, ↓reduceDIte]
  refine hG _ _ fun x hx => ?_
  have := congrFun h.choose_spec x
  simp only [outside, hx, ite_false, Option.some.injEq] at this
  exact this.symm

/-- Membership in a tree component is symmetric. -/
private theorem deld_mem_treeComp_comm {k : ℕ} {H : AbsForest n k} {ψ : Fin k → Pt n}
    {u v : Fin k} :
    u ∈ treeComp H ψ v ↔ v ∈ treeComp H ψ u := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Moving the leaf `y` does not change the outside of its component. -/
private theorem deld_outside_update {k : ℕ} {H : AbsForest n k} {a y : Fin k} (hya : y ∈ H.comp a)
    (ψ : Fin k → Pt n) (z : Pt n) : outside H a (Function.update ψ y z) = outside H a ψ := by
  funext v
  simp only [outside]
  split_ifs with hv
  · rfl
  · have hvy : v ≠ y := fun h => hv (h ▸ hya)
    rw [Function.update_of_ne hvy]

/-- **The root split (65) at the vertex `a` carrying the leaf `y`** [WT26, proof of Lemma 4.6]:
`f = f_a + g` on the support of `μ`, with `f_a` fixed at `a`, `g ∈ S(H, F)`,
`‖f_a‖²_μ + ‖g‖²_μ ≤ ‖f‖²_μ`, `g` orthogonal to every function of `W^fix_a` satisfying the boundary
condition, `g = 0` on the support if `y ∈ F`, and `g` independent of `ϕ y` if `y ∉ F`.
`F ∩ U_a ≠ ∅`: `f_a = 1[a ∈ C^tree_c] f` (disjoint supports); `F ∩ U_a = ∅`: Lemma 4.4 at `a`,
`f_a` the root term, `g` the terms off `a` and `y` (the leaf term vanishes on the support). -/
private theorem deld_split (H : AbsForest n m) {a y : Fin m}
    {α : Color} (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (B : Finset (Pt n)) (hB : ∀ x ∈ B, x ∉ weldPts n) (F : Finset (Fin m))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    ∃ fa g : (Fin m → Pt n) → EuclideanSpace ℂ X,
      RootFixed H F a fa ∧ g ∈ coefS H F X ∧
      (∀ ϕ, 0 < condDist ℓ H B F ϕ → f ϕ = fa ϕ + g ϕ) ∧
      ∑ ϕ, condDist ℓ H B F ϕ * ‖fa ϕ‖ ^ 2 + ∑ ϕ, condDist ℓ H B F ϕ * ‖g ϕ‖ ^ 2 ≤
        ∑ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 ∧
      (∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
        (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
        ∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0) ∧
      (y ∈ F → ∀ ϕ, 0 < condDist ℓ H B F ϕ → g ϕ = 0) ∧
      (y ∉ F → ∀ ϕ z, g (Function.update ϕ y z) = g ϕ) := by
  have hadj : H.graph.Adj a y := ⟨fun h => H.nb_irrefl a α (h ▸ hay), Or.inl ⟨α, hay⟩⟩
  have hya : y ∈ H.comp a := mem_comp_of_adj (mem_comp_self H a) hadj
  have hay' : y ≠ a := fun h => H.nb_irrefl a α (h ▸ hay)
  have hfa : f ∈ compCoef H F a X := (Submodule.mem_iInf _).1 hf a
  by_cases hne : (F ∩ H.comp a).Nonempty
  · -- the boundary-present split: disjoint supports
    set c := (F ∩ H.comp a).min' hne with hc
    have hcF : c ∈ F ∩ H.comp a := Finset.min'_mem _ hne
    have hca : c ∈ H.comp a := (Finset.mem_inter.1 hcF).2
    obtain ⟨gc, hgc, hfgc⟩ := (mem_compCoef_of_nonempty hne).1 hfa
    set fa : (Fin m → Pt n) → EuclideanSpace ℂ X :=
      fun ϕ => if a ∈ treeComp H ϕ c then f ϕ else 0 with hfadef
    have hfaR : RootFixed H F a fa := by
      refine ⟨deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_, fun ϕ hϕ => ?_, fun c' hc' => ?_⟩
      · have hT : treeComp H ϕ a = treeComp H ψ a := congrArg Prod.fst h1
        have hiff : a ∈ treeComp H ϕ c ↔ a ∈ treeComp H ψ c := by
          rw [deld_mem_treeComp_comm, deld_mem_treeComp_comm (ψ := ψ), hT]
        by_cases ha : a ∈ treeComp H ϕ c
        · have ha' := hiff.1 ha
          simp only [hfadef, ha, ha', ite_true]
          have hcaϕ : c ∈ treeComp H ϕ a := deld_mem_treeComp_comm.1 ha
          have hcaψ : c ∈ treeComp H ψ a := deld_mem_treeComp_comm.1 ha'
          have hD : fixedData H ϕ c = fixedData H ψ c := by
            rw [fixedData_eq_of_mem hcaϕ, h1, ← fixedData_eq_of_mem hcaψ]
          have hTc : treeComp H ϕ c = treeComp H ψ c := congrArg Prod.fst hD
          rw [hfgc ϕ, hfgc ψ, hTc, deld_eq_of_fixedFun hgc hD h2]
        · simp only [hfadef, ha, mt hiff.2 ha, ite_false]
      · simp only [hfadef] at hϕ
        split_ifs at hϕ with ha
        · have hsub : F ∩ H.comp a ⊆ treeComp H ϕ c := by
            by_contra hc'
            exact hϕ (by rw [hfgc ϕ, ite_eq_right hc'])
          rwa [treeComp_eq_of_mem ha]
        · exact absurd rfl hϕ
      · have hdis : ∀ x ∈ H.comp a, x ∉ H.comp c' := by
          intro x hx hx'
          have h1 := comp_eq_of_mem hx
          have h2 := comp_eq_of_mem hx'
          have h3 : c' ∈ H.comp a := by
            rw [← h1, h2]
            exact mem_comp_self H c'
          exact hc' h3
        obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := c')
          (fun ϕ => if a ∈ treeComp H ϕ c then (1 : ℂ) else 0) fun ϕ ψ h => by
            have hT : treeComp H ϕ c = treeComp H ψ c := treeComp_congr fun v hv =>
              h v (hdis v (by rwa [comp_eq_of_mem hca] at hv))
            simp only [hT]
        have h := compCoef_smul_outside θ ((Submodule.mem_iInf _).1 hf c')
        convert h using 2 with ϕ
        rw [← hθ ϕ]
        simp only [hfadef]
        split_ifs <;> simp
    set g : (Fin m → Pt n) → EuclideanSpace ℂ X := f - fa with hgdef
    have hgval : ∀ ϕ, g ϕ = if a ∈ treeComp H ϕ c then 0 else f ϕ := by
      intro ϕ
      simp only [hgdef, hfadef, Pi.sub_apply]
      split_ifs <;> simp
    refine ⟨fa, g, hfaR, Submodule.sub_mem _ hf hfaR.mem_coefS, fun ϕ _ => ?_, ?_, ?_, ?_, ?_⟩
    · simp [hgdef]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ϕ _ => le_of_eq ?_
      rw [hgval ϕ]
      simp only [hfadef]
      split_ifs <;> simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun ϕ _ => ?_
      by_cases hk0 : k ϕ = 0
      · rw [hk0, inner_zero_right, mul_zero]
      · have h1 := hk ϕ hk0 hcF
        have h2 : a ∈ treeComp H ϕ c := deld_mem_treeComp_comm.1 h1
        rw [hgval ϕ, ite_eq_left h2, inner_zero_left, mul_zero]
    · intro hyF ϕ hϕ
      rw [hgval ϕ]
      split_ifs with ha
      · rfl
      · by_contra hf0
        have hsub : F ∩ H.comp a ⊆ treeComp H ϕ c := by
          by_contra hc'
          exact hf0 (by rw [hfgc ϕ, ite_eq_right hc'])
        have hyc : y ∈ treeComp H ϕ c := hsub (Finset.mem_inter.2 ⟨hyF, hya⟩)
        have hbd : bdSet B ϕ = F := by
          by_contra hb
          rw [del_condDist_eq_zero hb] at hϕ
          exact lt_irrefl 0 hϕ
        have hyB : ϕ y ∈ B := by
          have : y ∈ bdSet B ϕ := hbd ▸ hyF
          simpa [bdSet] using this
        have hta : (treeGraph H ϕ).Adj y a := by
          simp only [treeGraph, SimpleGraph.fromRel_adj]
          exact ⟨hay', Or.inl ⟨α, H.nb_symm _ _ _ hay, fun h => hB _ hyB h.1⟩⟩
        apply ha
        simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hyc ⊢
        exact hyc.trans hta.reachable
    · intro hyF ϕ z
      have hcy : c ≠ y := fun h => hyF (h ▸ (Finset.mem_inter.1 hcF).1)
      have key : ∀ ψ : Fin m → Pt n, a ∉ treeComp H ψ c → ∀ z',
          fixedData H (Function.update ψ y z') c = fixedData H ψ c := by
        intro ψ hψ z'
        have hy' := deld_leaf_not_mem_fixSet hay hyβ hψ hcy
        exact fixedData_eq_of_eqOn_fixSet fun v hv =>
          Function.update_of_ne (show v ≠ y from fun h => hy' (h ▸ hv)) _ _
      by_cases ha : a ∈ treeComp H ϕ c
      · have ha' : a ∈ treeComp H (Function.update ϕ y z) c := by
          by_contra ha'
          have h1 := key _ ha' (ϕ y)
          rw [Function.update_idem, Function.update_eq_self] at h1
          have hT : treeComp H ϕ c = treeComp H (Function.update ϕ y z) c := congrArg Prod.fst h1
          exact ha' (hT ▸ ha)
        rw [hgval, hgval, ite_eq_left ha, ite_eq_left ha']
      · have h1 := key ϕ ha z
        have hT : treeComp H (Function.update ϕ y z) c = treeComp H ϕ c := congrArg Prod.fst h1
        rw [hgval, hgval, hT, ite_eq_right ha, ite_eq_right ha, hfgc, hfgc, hT,
          deld_eq_of_fixedFun hgc h1 (deld_outside_update hya ϕ z)]
  · -- the boundary-free split: Lemma 4.4 at `a`
    have hdisj : Disjoint F (H.comp a) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    have hyF : y ∉ F := fun h => Finset.disjoint_left.1 hdisj h hya
    have hμ0 : ∀ ϕ, 0 ≤ condDist ℓ H B F ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
    obtain ⟨fv, hdec, hpres⟩ := lemma_4_4 (ℓ := ℓ) H B F a hdisj hfa
    set S := ((H.comp a).erase a).erase y with hS
    have hSsub : ∀ v ∈ S, v ∈ H.comp a ∧ v ≠ a ∧ v ≠ y := by
      intro v hv
      simp only [hS, Finset.mem_erase] at hv
      exact ⟨hv.2.2, hv.2.1, hv.1⟩
    have hmemS : ∀ v ∈ H.comp a, fv v ∈ coefS H F X := fun v hv =>
      (Submodule.mem_iInf _).2 fun c => hpres c ((Submodule.mem_iInf _).1 hf c) v hv
    -- the leaf term vanishes on the support
    have hfy : ∀ ϕ, 0 < condDist ℓ H B F ϕ → fv y ϕ = 0 := by
      intro ϕ hϕ
      have h1 := hdec.2.2.2 y hya hay' ϕ
      rw [Finset.sum_eq_single ϕ] at h1
      · rcases smul_eq_zero.1 h1 with h | h
        · exact absurd (Complex.ofReal_eq_zero.1 h) hϕ.ne'
        · exact h
      · intro ψ hψ hψϕ
        exfalso
        apply hψϕ
        funext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        refine hψ w fun hw => ?_
        rw [Finset.mem_sdiff] at hw
        exact hw.2 (Finset.mem_singleton.2 (deld_desc_leaf hay hyβ hw.1))
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩) h
    have hsplit : ∀ ϕ, 0 < condDist ℓ H B F ϕ → f ϕ = fv a ϕ + ∑ v ∈ S, fv v ϕ := by
      intro ϕ hϕ
      rw [hdec.1 ϕ hϕ, ← Finset.add_sum_erase _ _ (mem_comp_self H a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hay', hya⟩), hfy ϕ hϕ, zero_add]
    have horthS : ∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ⟪fv a ϕ, ∑ v ∈ S, fv v ϕ⟫_ℂ = 0 := by
      simp only [inner_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨hv1, hv2, -⟩ := hSsub v hv
      have := weldDecomp_orthogonal hdec (mem_comp_self H a) hv1 (Ne.symm hv2) (fun _ _ => 1)
      simpa using this
    refine ⟨fv a, fun ϕ => ∑ v ∈ S, fv v ϕ, ⟨hdec.2.1 a (mem_comp_self H a), fun ϕ _ => ?_,
      fun c _ => hpres c ((Submodule.mem_iInf _).1 hf c) a (mem_comp_self H a)⟩, ?_, hsplit,
      ?_, ?_, fun h => absurd h hyF, fun _ ϕ z => ?_⟩
    · rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]
      exact Finset.empty_subset _
    · have : (fun ϕ => ∑ v ∈ S, fv v ϕ) = ∑ v ∈ S, fv v := by
        funext ϕ
        rw [Finset.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun v hv => hmemS v (hSsub v hv).1
    · refine le_of_eq ?_
      have hpt : ∀ ϕ, condDist ℓ H B F ϕ * ‖f ϕ‖ ^ 2 = condDist ℓ H B F ϕ * ‖fv a ϕ‖ ^ 2 +
          condDist ℓ H B F ϕ * ‖∑ v ∈ S, fv v ϕ‖ ^ 2 + 2 * (condDist ℓ H B F ϕ *
            RCLike.re ⟪fv a ϕ, ∑ v ∈ S, fv v ϕ⟫_ℂ) := by
        intro ϕ
        rcases (hμ0 ϕ).lt_or_eq with hϕ | hϕ
        · rw [hsplit ϕ hϕ, @norm_add_sq ℂ]
          ring
        · rw [← hϕ]
          ring
      rw [Finset.sum_congr rfl fun ϕ _ => hpt ϕ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hre : ∑ ϕ, condDist ℓ H B F ϕ * RCLike.re ⟪fv a ϕ, ∑ v ∈ S, fv v ϕ⟫_ℂ = 0 := by
        have h1 := congrArg Complex.re horthS
        rw [Complex.re_sum] at h1
        simpa [Complex.re_ofReal_mul] using h1
      rw [hre]
      ring
    · intro k hk _
      simp only [sum_inner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨hv1, hv2, -⟩ := hSsub v hv
      exact deld_weldDecomp_orth_fixed hdec hv1 hv2 hk
    · refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hv1, hv2, hv3⟩ := hSsub v hv
      have key : ∀ (ψ : Fin m → Pt n) (z' : Pt n), fv v ψ ≠ 0 →
          fv v (Function.update ψ y z') = fv v ψ := by
        intro ψ z' hψ
        have hcw := hdec.2.2.1 v hv1 hv2 ψ hψ
        have hy' := deld_leaf_not_mem_fixSet hay hyβ
          (deld_not_mem_treeComp_of_crossesWeld hcw) hv3
        have h1 : fixedData H (Function.update ψ y z') v = fixedData H ψ v :=
          fixedData_eq_of_eqOn_fixSet fun w hw =>
            Function.update_of_ne (show w ≠ y from fun h => hy' (h ▸ hw)) _ _
        exact deld_eq_of_fixedFun (hdec.2.1 v hv1) h1 (deld_outside_update hya ψ z')
      by_cases h0 : fv v ϕ = 0
      · by_cases h0' : fv v (Function.update ϕ y z) = 0
        · rw [h0, h0']
        · have h1 := key _ (ϕ y) h0'
          rw [Function.update_idem, Function.update_eq_self] at h1
          exact absurd h1.symm (by rw [h0]; exact h0')
      · exact key ϕ z h0

end Split

/-! ### Collisions of the deleted leaf -/

section Coll

variable {m : ℕ} {X : Type} [Fintype X]

/-- **Conditioning on the fixed data** (copied from WT4's proof of Lemma 4.5): if `k` is a function
of the fixed data of `u` and the outside of its component, and the event `E` has conditional
weight at most `ε` on every conditioning event where `k` does not vanish, then
`∑_E μ ‖k‖² ≤ ε ∑ μ ‖k‖²`. -/
private theorem deld_cond {H : AbsForest n m} {μ : (Fin m → Pt n) → ℝ}
    {c u : Fin m} (hu : u ∈ H.comp c) {k : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H c u k) (E : (Fin m → Pt n) → Prop) [DecidablePred E] (ε : ℝ)
    (h : ∀ ϕ₀, k ϕ₀ ≠ 0 → ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then μ ϕ else 0) ≤
      ε * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) :
    ∑ ϕ, (if E ϕ then μ ϕ * ‖k ϕ‖ ^ 2 else 0) ≤ ε * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := by
  obtain ⟨hf, hkf⟩ := hk
  set key : (Fin m → Pt n) → FixedData n m × (Fin m → Option (Pt n)) :=
    fun ϕ => (fixedData H ϕ u, outside H c ϕ) with hkey
  have hcomp : H.comp u = H.comp c := comp_eq_of_mem hu
  have hev : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ ↔ key ϕ = key ϕ₀ := by
    intro ϕ₀ ϕ
    simp only [FixedEv, hkey, Prod.mk.injEq, hcomp]
    refine and_congr Iff.rfl ⟨fun h' => funext fun v => ?_, fun h' v hv => ?_⟩
    · simp only [outside]
      split_ifs with hv
      · rfl
      · rw [h' v hv]
    · have := congrFun h' v
      simp only [outside, hv, ite_false, Option.some.injEq] at this
      exact this
  rw [← Finset.sum_fiberwise Finset.univ key, ← Finset.sum_fiberwise Finset.univ key,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  have hk' : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), k ϕ = hf κ.1 κ.2 := by
    intro ϕ hϕ
    rw [Finset.mem_filter] at hϕ
    rw [hkf ϕ, ← hϕ.2]
  have hL : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), (if E ϕ then μ ϕ * ‖k ϕ‖ ^ 2 else 0) =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), if E ϕ then μ ϕ else 0) *
        ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϕ hϕ => ?_
    rw [hk' ϕ hϕ]
    split_ifs <;> simp
  have hR : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ * ‖k ϕ‖ ^ 2 =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ) * ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ϕ hϕ => by rw [hk' ϕ hϕ]
  rw [hL, hR]
  have hsq : 0 ≤ ‖hf κ.1 κ.2‖ ^ 2 := sq_nonneg _
  by_cases hne : ∃ ϕ₀, key ϕ₀ = κ ∧ hf κ.1 κ.2 ≠ 0
  · obtain ⟨ϕ₀, hϕ₀, hne⟩ := hne
    have h0 := h ϕ₀ (by rw [hkf ϕ₀]; change hf (key ϕ₀).1 (key ϕ₀).2 ≠ 0; rw [hϕ₀]; exact hne)
    have hfilt : ∀ (P : (Fin m → Pt n) → Prop) [DecidablePred P],
        ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), (if P ϕ then μ ϕ else 0) =
          ∑ ϕ, if FixedEv H ϕ₀ u ϕ ∧ P ϕ then μ ϕ else 0 := by
      intro P _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [hev ϕ₀ ϕ, hϕ₀]
      by_cases h1 : key ϕ = κ <;> by_cases h2 : P ϕ <;> simp [h1, h2]
    have e2 := hfilt (fun _ => True)
    simp only [and_true, ite_true] at e2
    rw [hfilt E, e2]
    nlinarith
  · simp only [not_exists, not_and, not_not] at hne
    by_cases hκ : ∃ ϕ₀, key ϕ₀ = κ
    · obtain ⟨ϕ₀, hϕ₀⟩ := hκ
      rw [hne ϕ₀ hϕ₀]
      simp
    · simp only [not_exists] at hκ
      rw [Finset.filter_false_of_mem fun ϕ _ => hκ ϕ]
      simp

/-- If `Q ⊥ Z − Q` then `‖Q‖² ≤ ‖Z‖²`. -/
private theorem deld_norm_sq_le_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Q Z : E} (h : ⟪Q, Z - Q⟫_ℂ = 0) : ‖Q‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at this
  rw [sq, sq, this]
  nlinarith [mul_self_nonneg ‖Z - Q‖]

/-- Multiplying a coefficient fixed at `a` by a function of `W^fix_a`. -/
private theorem deld_rootFixed_smul_fixed {H : AbsForest n m} {F : Finset (Fin m)} {a : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : RootFixed H F a f)
    (θ : FixedData n m → ℂ) :
    RootFixed H F a (fun ϕ => θ (fixedData H ϕ a) • f ϕ) := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨hf1.smul_fixed (fun κ _ => θ κ), fun ϕ hϕ => hf2 ϕ (right_ne_zero_of_smul hϕ),
    fun c hc => ?_⟩
  have hdis : ∀ x ∈ H.comp a, x ∉ H.comp c := by
    intro x hx hx'
    have h1 := comp_eq_of_mem hx
    have h2 := comp_eq_of_mem hx'
    have h3 : c ∈ H.comp a := by
      rw [← h1, h2]
      exact mem_comp_self H c
    exact hc h3
  obtain ⟨θ', hθ'⟩ := deld_fun_of_outside (H := H) (c := c) (fun ϕ => θ (fixedData H ϕ a))
    fun ϕ ψ h => by
      rw [fixedData_congr fun v hv => h v (hdis v hv)]
  have h := compCoef_smul_outside θ' (hf3 c hc)
  convert h using 2 with ϕ
  rw [← hθ' ϕ]

/-- The leaf `y` (a neighbor of `a`) is always fixed at `a`. -/
private theorem deld_mem_fixSet_of_adj {H : AbsForest n m} {a y : Fin m} (hay : H.graph.Adj a y)
    (ϕ : Fin m → Pt n) : y ∈ fixSet H ϕ a := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨a, mem_treeComp_self H ϕ a, hay⟩

/-- **Per-vertex collision of the leaf, same component** (Codex's MINOR 1): for `v ≠ y` in the
component of `a`, `‖1[X_y = X_v] √μ f_a‖² ≤ 8/N ‖√μ f_a‖²`. The part where `v` is fixed at `a` is a
fixed–fixed coincidence: it lies in `S ∩ ker Π^{inj}` and is orthogonal to `1[X_y = X_v] f_a` (the
minimal-norm property of `f` and the orthogonality of `g` to functions of `W^fix_a`); where `v` is
free, Lemma 4.3 (`lemma_4_3_coin_one`, `y` fixed) gives `8/N`. -/
private theorem deld_coll_same (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n)
    (F : Finset (Fin m)) {a y : Fin m} (hay : H.graph.Adj a y)
    {f fa g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hmin : weightMap (condDist ℓ H (bdPts n ℓ) F) X f ∈
      (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    (hfa : RootFixed H F a fa)
    (hsplit : ∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fa ϕ + g ϕ)
    (horth : ∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
      (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0)
    {v : Fin m} (hv : v ∈ H.comp a) (hvy : v ≠ y) :
    ∑ ϕ, (if ϕ y = ϕ v then condDist ℓ H (bdPts n ℓ) F ϕ * ‖fa ϕ‖ ^ 2 else 0) ≤
      8 / 2 ^ n * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fa ϕ‖ ^ 2 := by
  set μ := condDist ℓ H (bdPts n ℓ) F with hμdef
  have hμ0 : ∀ ϕ, 0 ≤ μ ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hB := del_isBdSet_bdPts hℓ2 hℓn
  -- the free part and the fixed–fixed part
  let θk : FixedData n m → ℂ := fun κ => if κ.2 v ≠ none then 0 else 1
  let θh : FixedData n m → ℂ := fun κ => if κ.2 v ≠ none ∧ κ.2 y = κ.2 v then 1 else 0
  set k : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => θk (fixedData H ϕ a) • fa ϕ with hkdef
  set T : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => θh (fixedData H ϕ a) • fa ϕ with hTdef
  have hfixd : ∀ ϕ w, (fixedData H ϕ a).2 w = if w ∈ fixSet H ϕ a then some (ϕ w) else none :=
    fun _ _ => rfl
  have hyfix : ∀ ϕ, y ∈ fixSet H ϕ a := deld_mem_fixSet_of_adj hay
  have hkval : ∀ ϕ, k ϕ = if v ∈ fixSet H ϕ a then 0 else fa ϕ := by
    intro ϕ
    simp only [hkdef, θk, hfixd]
    split_ifs <;> simp_all
  have hTval : ∀ ϕ, T ϕ = if v ∈ fixSet H ϕ a ∧ ϕ y = ϕ v then fa ϕ else 0 := by
    intro ϕ
    simp only [hTdef, θh, hfixd, hyfix ϕ, ite_true]
    by_cases h1 : v ∈ fixSet H ϕ a <;> by_cases h2 : ϕ y = ϕ v <;> simp [h1, h2]
  have hdec : ∀ ϕ, (if ϕ y = ϕ v then fa ϕ else 0) = (if ϕ y = ϕ v then k ϕ else 0) + T ϕ := by
    intro ϕ
    rw [hkval, hTval]
    by_cases h1 : v ∈ fixSet H ϕ a <;> by_cases h2 : ϕ y = ϕ v <;> simp [h1, h2]
  have hTR : RootFixed H F a T := deld_rootFixed_smul_fixed hfa θh
  -- the fixed–fixed part is orthogonal to the collision
  have hfT : ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, T ϕ⟫_ℂ = 0 := by
    have hmem : weightMap μ X T ∈
        coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hTR.mem_coefS, ?_⟩
      rw [LinearMap.mem_ker]
      ext p
      change diagProj _ _ p = 0
      rw [diagProj_apply]
      split_ifs with hinj
      · change ((Real.sqrt (μ p.1) : ℝ) : ℂ) * T p.1 p.2 = 0
        rw [hTval]
        split_ifs with hc
        · exact absurd (hinj hc.2) (Ne.symm hvy)
        · simp
      · rfl
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hmin
    rw [deld_inner_weightMap hμ0] at h0
    have h1 := congrArg (starRingEnd ℂ) h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hgT : ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪g ϕ, T ϕ⟫_ℂ = 0 := horth T hTR.1 hTR.2.1
  have hfaT : ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪(if ϕ y = ϕ v then fa ϕ else 0), T ϕ⟫_ℂ = 0 := by
    have e : ∀ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪(if ϕ y = ϕ v then fa ϕ else 0), T ϕ⟫_ℂ =
        ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, T ϕ⟫_ℂ - ((μ ϕ : ℝ) : ℂ) * ⟪g ϕ, T ϕ⟫_ℂ := by
      intro ϕ
      rcases (hμ0 ϕ).lt_or_eq with hϕ | hϕ
      · rw [hsplit ϕ hϕ, inner_add_left, mul_add, add_sub_cancel_right]
        by_cases hc : ϕ y = ϕ v
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc, hTval, ite_eq_right (fun h => hc h.2)]
          simp
      · rw [← hϕ]
        simp
    rw [Finset.sum_congr rfl fun ϕ _ => e ϕ, Finset.sum_sub_distrib, hfT, hgT, sub_zero]
  -- `‖Q‖² ≤ ‖Z‖²`
  set Q := weightMap μ X (fun ϕ => if ϕ y = ϕ v then fa ϕ else 0) with hQ
  set Z := weightMap μ X (fun ϕ => if ϕ y = ϕ v then k ϕ else 0) with hZ
  have hQZ : Q = Z + weightMap μ X T := by
    rw [hQ, hZ, ← map_add]
    congr 1
    funext ϕ
    rw [Pi.add_apply, hdec]
  have hinner : ⟪Q, Z - Q⟫_ℂ = 0 := by
    rw [hQZ, sub_add_cancel_left, inner_neg_right, ← hQZ, hQ, deld_inner_weightMap hμ0, hfaT,
      neg_zero]
  have hle := deld_norm_sq_le_of_inner hinner
  rw [hQ, hZ, deld_norm_sq_weightMap hμ0, deld_norm_sq_weightMap hμ0] at hle
  -- the free part, by Lemma 4.3
  have hc := deld_cond (μ := μ) (mem_comp_self H a) (FixedFun.smul_fixed hfa.1
    fun κ _ => θk κ) (fun ϕ => ϕ y = ϕ v) (8 / 2 ^ n) ?_
  · calc ∑ ϕ, (if ϕ y = ϕ v then μ ϕ * ‖fa ϕ‖ ^ 2 else 0)
        = ∑ ϕ, μ ϕ * ‖if ϕ y = ϕ v then fa ϕ else 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ ϕ, μ ϕ * ‖if ϕ y = ϕ v then k ϕ else 0‖ ^ 2 := hle
      _ = ∑ ϕ, (if ϕ y = ϕ v then μ ϕ * ‖k ϕ‖ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          split_ifs <;> simp
      _ ≤ 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := hc
      _ ≤ 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϕ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hμ0 ϕ)
          rw [hkval]
          split_ifs <;> simp
  · intro ϕ₀ hk0
    have hk0' : k ϕ₀ ≠ 0 := hk0
    rw [hkval] at hk0'
    have hv' : v ∉ fixSet H ϕ₀ a := fun h => hk0' (by rw [ite_eq_left h])
    have hfa0 : fa ϕ₀ ≠ 0 := fun h => hk0' (by rw [h]; simp)
    have hF := hfa.2.1 ϕ₀ hfa0
    have h := lemma_4_3_coin_one hn hℓ2 hℓn hB H hm F ϕ₀ a hF hv hv' (Or.inl (hyfix ϕ₀))
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    simp only [eq_comm, hμdef]

end Coll

/-! ### The location of the root on the non-root terms: (67) -/

section Q67

variable {m : ℕ} {X : Type} [Fintype X]

/-- **Conditioning on the fixed data, weighted version**: if `k` is a function of the fixed data of
`u` (and the outside of its component) and the weight `w` has conditional mean at most `ε` on every
conditioning event where `k` does not vanish, then `∑ μ w ‖k‖² ≤ ε ∑ μ ‖k‖²`. -/
private theorem deld_cond_wt {H : AbsForest n m} {μ : (Fin m → Pt n) → ℝ}
    {c u : Fin m} (hu : u ∈ H.comp c) {k : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H c u k) (w : (Fin m → Pt n) → ℝ) (ε : ℝ)
    (h : ∀ ϕ₀, k ϕ₀ ≠ 0 → ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then μ ϕ * w ϕ else 0) ≤
      ε * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) :
    ∑ ϕ, μ ϕ * w ϕ * ‖k ϕ‖ ^ 2 ≤ ε * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := by
  obtain ⟨hf, hkf⟩ := hk
  set key : (Fin m → Pt n) → FixedData n m × (Fin m → Option (Pt n)) :=
    fun ϕ => (fixedData H ϕ u, outside H c ϕ) with hkey
  have hcomp : H.comp u = H.comp c := comp_eq_of_mem hu
  have hev : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ ↔ key ϕ = key ϕ₀ := by
    intro ϕ₀ ϕ
    simp only [FixedEv, hkey, Prod.mk.injEq, hcomp]
    refine and_congr Iff.rfl ⟨fun h' => funext fun v => ?_, fun h' v hv => ?_⟩
    · simp only [outside]
      split_ifs with hv
      · rfl
      · rw [h' v hv]
    · have := congrFun h' v
      simp only [outside, hv, ite_false, Option.some.injEq] at this
      exact this
  rw [← Finset.sum_fiberwise Finset.univ key, ← Finset.sum_fiberwise Finset.univ key,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  have hk' : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), k ϕ = hf κ.1 κ.2 := by
    intro ϕ hϕ
    rw [Finset.mem_filter] at hϕ
    rw [hkf ϕ, ← hϕ.2]
  have hL : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ * w ϕ * ‖k ϕ‖ ^ 2 =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ * w ϕ) * ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ϕ hϕ => by rw [hk' ϕ hϕ]
  have hR : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ * ‖k ϕ‖ ^ 2 =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ) * ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ϕ hϕ => by rw [hk' ϕ hϕ]
  rw [hL, hR]
  have hsq : 0 ≤ ‖hf κ.1 κ.2‖ ^ 2 := sq_nonneg _
  by_cases hne : ∃ ϕ₀, key ϕ₀ = κ ∧ hf κ.1 κ.2 ≠ 0
  · obtain ⟨ϕ₀, hϕ₀, hne⟩ := hne
    have h0 := h ϕ₀ (by rw [hkf ϕ₀]; change hf (key ϕ₀).1 (key ϕ₀).2 ≠ 0; rw [hϕ₀]; exact hne)
    have hfilt : ∀ (G : (Fin m → Pt n) → ℝ),
        ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), G ϕ =
          ∑ ϕ, if FixedEv H ϕ₀ u ϕ then G ϕ else 0 := by
      intro G
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [hev ϕ₀ ϕ, hϕ₀]
      by_cases h1 : key ϕ = κ <;> simp [h1]
    rw [hfilt (fun ϕ => μ ϕ * w ϕ), hfilt μ]
    nlinarith
  · simp only [not_exists, not_and, not_not] at hne
    by_cases hκ : ∃ ϕ₀, key ϕ₀ = κ
    · obtain ⟨ϕ₀, hϕ₀⟩ := hκ
      rw [hne ϕ₀ hϕ₀]
      simp
    · simp only [not_exists] at hκ
      rw [Finset.filter_false_of_mem fun ϕ _ => hκ ϕ]
      simp

/-- On the support of the reference weight, the kernel factor of every edge is positive. -/
private theorem deld_kappa_ne_zero {H : AbsForest n m} {ϕ : Fin m → Pt n} (hϕ : 0 < refWeight ℓ H ϕ)
    {u v : Fin m} {α : Color} (h : H.nb u α = some v) : kappa ℓ α (ϕ u) (ϕ v) ≠ 0 := by
  have hprod : refWeight ℓ H ϕ ≠ 0 := hϕ.ne'
  unfold refWeight at hprod
  rw [Finset.prod_ne_zero_iff] at hprod
  have huv : u ≠ v := fun e => H.nb_irrefl u α (e ▸ h)
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact hprod (u, α, v) (by simp [AbsForest.edges, h, hlt])
  · have := hprod (v, α, u) (by simp [AbsForest.edges, H.nb_symm _ _ _ h, hlt])
    rwa [kappa_symm] at this

/-- On the support of `μ_F`, a vertex off `F` with an edge lies in `V_mid`. -/
private theorem deld_mem_mid {H : AbsForest n m} {F : Finset (Fin m)} {ϕ : Fin m → Pt n}
    (hϕ : 0 < condDist ℓ H (bdPts n ℓ) F ϕ) {r w : Fin m} (hrF : r ∉ F)
    (hrw : H.graph.Adj r w) : ϕ r ∈ regionPts n ℓ \ bdPts n ℓ := by
  have hbd : bdSet (bdPts n ℓ) ϕ = F := by
    by_contra hb
    rw [del_condDist_eq_zero hb] at hϕ
    exact lt_irrefl 0 hϕ
  have hw : 0 < refWeight ℓ H ϕ := by
    unfold condDist at hϕ
    rw [ite_eq_left hbd] at hϕ
    by_contra hle
    push Not at hle
    have h0 : 0 ≤ ∑ ψ, (if bdSet (bdPts n ℓ) ψ = F then refWeight ℓ H ψ else 0) :=
      Finset.sum_nonneg fun ψ _ => by
        split_ifs
        · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
        · exact le_rfl
    have := div_nonpos_of_nonpos_of_nonneg hle h0
    linarith
  have hβ : ∃ β, H.nb r β = some w := by
    simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at hrw
    rcases hrw.2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact ⟨β, hβ⟩
    · exact ⟨β, H.nb_symm _ _ _ hβ⟩
  obtain ⟨β, hβ⟩ := hβ
  refine Finset.mem_sdiff.2 ⟨mem_regionPts_of_slot (α := β) fun hs => ?_, fun hB => ?_⟩
  · exact deld_kappa_ne_zero hw hβ (kappa_eq_zero_of_slot_eq_none hs (ϕ w))
  · have : r ∈ bdSet (bdPts n ℓ) ϕ := by simp [bdSet, hB]
    exact hrF (hbd ▸ this)

/-- A vertex `r` with another vertex in its component has a neighbor. -/
private theorem deld_exists_adj {H : AbsForest n m} {r v : Fin m} (hv : v ∈ H.comp r)
    (hvr : v ≠ r) :
    ∃ w, H.graph.Adj r w := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨p⟩ := hv
  cases p with
  | nil => exact absurd rfl hvr
  | @cons _ w _ h _ => exact ⟨w, h⟩

/-- **The per-class bound for (67)**: given `W^fix_u = W^fix_u(ϕ₀)` and the outside, with `r`
outside the tree component of `u`, the weight `Q(ϕ r)` has conditional mean at most
`8/N · ∑_{V_mid} Q + c₀`: if `r` is fixed it sits just across a weld (`Q ≤ c₀`), otherwise it is
free and Lemma 4.3 bounds each point by `8/N` (on the support `ϕ r ∈ V_mid`). -/
private theorem deld_class_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (H : AbsForest n m)
    (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m)) {u r : Fin m}
    (hru : r ∈ H.comp u) (ϕ₀ : Fin m → Pt n) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u)
    (hrT : r ∉ treeComp H ϕ₀ u)
    (hmid : ∀ ϕ, FixedEv H ϕ₀ u ϕ → 0 < condDist ℓ H (bdPts n ℓ) F ϕ →
      ϕ r ∈ regionPts n ℓ \ bdPts n ℓ)
    (Q : Pt n → ℝ) (S c₀ : ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (hS : ∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x ≤ S) (hc₀ : ∀ x ∈ weldPts n, Q x ≤ c₀)
    (hc₀0 : 0 ≤ c₀) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) else 0) ≤
      (8 / 2 ^ n * S + c₀) *
        ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H (bdPts n ℓ) F ϕ else 0 := by
  set ν := condDist ℓ H (bdPts n ℓ) F with hνdef
  have hν0 : ∀ ϕ, 0 ≤ ν ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun x _ => hQ x) hS
  have hE0 : 0 ≤ ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) :=
    Finset.sum_nonneg fun ϕ _ => by split_ifs <;> simp [hν0]
  by_cases hrf : r ∈ fixSet H ϕ₀ u
  · -- `r` is just across a weld
    have hweld : ϕ₀ r ∈ weldPts n := by
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hrf
      rcases hrf with h | ⟨w, hw, hwr⟩
      · exact absurd h hrT
      · by_contra hnw
        apply hrT
        simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine hw.trans (SimpleGraph.Adj.reachable ?_)
        simp only [treeGraph, AbsForest.graph, SimpleGraph.fromRel_adj] at hwr ⊢
        refine ⟨hwr.1, ?_⟩
        rcases hwr.2 with ⟨β, hβ⟩ | ⟨β, hβ⟩
        · exact Or.inl ⟨β, hβ, fun h => hnw h.2⟩
        · exact Or.inr ⟨β, hβ, fun h => hnw h.1⟩
    calc ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ * Q (ϕ r) else 0)
        ≤ ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ * c₀ else 0) := by
          refine Finset.sum_le_sum fun ϕ _ => ?_
          split_ifs with hϕ
          · have h1 : ϕ r = ϕ₀ r := (fixedEv_iff.1 hϕ).1 r hrf
            rw [h1]
            exact mul_le_mul_of_nonneg_left (hc₀ _ hweld) (hν0 ϕ)
          · exact le_rfl
      _ = c₀ * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          split_ifs <;> ring
      _ ≤ (8 / 2 ^ n * S + c₀) * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) := by
          refine mul_le_mul_of_nonneg_right ?_ hE0
          have : 0 ≤ 8 / 2 ^ n * S := by positivity
          linarith
  · -- `r` is free: Lemma 4.3
    have hpt := fun x => lemma_4_3_point hn hℓ2 hℓn (del_isBdSet_bdPts hℓ2 hℓn) H hm F ϕ₀ u hF
      hru hrf x
    have e1 : ∀ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ * Q (ϕ r) else 0) =
        ∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x *
          (if FixedEv H ϕ₀ u ϕ ∧ ϕ r = x then ν ϕ else 0) := by
      intro ϕ
      by_cases hϕ : FixedEv H ϕ₀ u ϕ
      · rcases (hν0 ϕ).lt_or_eq with hν | hν
        · rw [ite_eq_left hϕ, Finset.sum_eq_single (ϕ r)]
          · simp [hϕ, mul_comm]
          · intro x _ hx
            simp [Ne.symm hx]
          · intro h
            exact absurd (hmid ϕ hϕ hν) h
        · simp [← hν]
      · simp [hϕ]
    calc ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ * Q (ϕ r) else 0)
        = ∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x *
            ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ r = x then ν ϕ else 0) := by
          rw [Finset.sum_congr rfl fun ϕ _ => e1 ϕ, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x *
            (8 / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hQ x)
      _ = (∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x) * (8 / 2 ^ n) *
            ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ S * (8 / 2 ^ n) * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) := by
          gcongr
      _ ≤ (8 / 2 ^ n * S + c₀) * ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then ν ϕ else 0) := by
          refine mul_le_mul_of_nonneg_right ?_ hE0
          linarith

/-- `⟪x, x⟫ = ‖x‖²` with the complex coercion. -/
private theorem deld_inner_self_eq (x : EuclideanSpace ℂ X) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  exact_mod_cast inner_self_eq_norm_sq_to_K x

/-- Squared norm of an orthogonal sum (copied from WT4). -/
private theorem deld_norm_sq_sum_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h0 : ⟪x i, ∑ j ∈ s, x j⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => h i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) fun hij => hi (hij ▸ hj)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [sq, sq, this, ← sq, ← sq, ih fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb) hab]

/-- The part of a coefficient where `r` lies in the tree component of the least boundary vertex of
its component is fixed at `r`. -/
private theorem deld_rootFixed_ind {H : AbsForest n m} {F : Finset (Fin m)} {r : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hne : (F ∩ H.comp r).Nonempty) :
    RootFixed H F r
      (fun ϕ => if r ∈ treeComp H ϕ ((F ∩ H.comp r).min' hne) then f ϕ else 0) := by
  obtain ⟨gc, hgc, hfgc⟩ := (mem_compCoef_of_nonempty hne).1 ((Submodule.mem_iInf _).1 hf r)
  set c := (F ∩ H.comp r).min' hne with hc
  have hcF : c ∈ F ∩ H.comp r := Finset.min'_mem _ hne
  have hca : c ∈ H.comp r := (Finset.mem_inter.1 hcF).2
  refine ⟨deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_, fun ϕ hϕ => ?_, fun c' hc' => ?_⟩
  · have hT : treeComp H ϕ r = treeComp H ψ r := congrArg Prod.fst h1
    have hiff : r ∈ treeComp H ϕ c ↔ r ∈ treeComp H ψ c := by
      rw [deld_mem_treeComp_comm, deld_mem_treeComp_comm (ψ := ψ), hT]
    by_cases ha : r ∈ treeComp H ϕ c
    · have ha' := hiff.1 ha
      simp only [ha, ha', ite_true]
      have hcaϕ : c ∈ treeComp H ϕ r := deld_mem_treeComp_comm.1 ha
      have hcaψ : c ∈ treeComp H ψ r := deld_mem_treeComp_comm.1 ha'
      have hD : fixedData H ϕ c = fixedData H ψ c := by
        rw [fixedData_eq_of_mem hcaϕ, h1, ← fixedData_eq_of_mem hcaψ]
      have hTc : treeComp H ϕ c = treeComp H ψ c := congrArg Prod.fst hD
      rw [hfgc ϕ, hfgc ψ, hTc, deld_eq_of_fixedFun hgc hD h2]
    · simp only [ha, mt hiff.2 ha, ite_false]
  · beta_reduce at hϕ
    split_ifs at hϕ with ha
    · have hsub : F ∩ H.comp r ⊆ treeComp H ϕ c := by
        by_contra hc'
        exact hϕ (by rw [hfgc ϕ, ite_eq_right hc'])
      rwa [treeComp_eq_of_mem ha]
    · exact absurd rfl hϕ
  · have hdis : ∀ x ∈ H.comp r, x ∉ H.comp c' := by
      intro x hx hx'
      have h1 := comp_eq_of_mem hx
      have h2 := comp_eq_of_mem hx'
      have h3 : c' ∈ H.comp r := by
        rw [← h1, h2]
        exact mem_comp_self H c'
      exact hc' h3
    obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := c')
      (fun ϕ => if r ∈ treeComp H ϕ c then (1 : ℂ) else 0) fun ϕ ψ h => by
        have hT : treeComp H ϕ c = treeComp H ψ c := treeComp_congr fun v hv =>
          h v (hdis v (by rwa [comp_eq_of_mem hca] at hv))
        simp only [hT]
    have h := compCoef_smul_outside θ ((Submodule.mem_iInf _).1 hf c')
    convert h using 2 with ϕ
    rw [← hθ ϕ]
    split_ifs <;> simp

/-- **(67) for coefficients orthogonal to the root's fixed data**: if `G ∈ S(H, F)` is
`ν`-orthogonal to every coefficient fixed at `r`, then `E_ν[Q(X_r) ‖G‖²] ≤
(8/N · ∑_{V_mid} Q + c₀) E_ν ‖G‖²` for any weight `Q ≥ 0` with `Q ≤ c₀` on `V_weld`. The root term
of the decomposition at `r` (Lemma 4.4, resp. the part with `r ∈ C^tree_c`) vanishes by the
orthogonality; on the other terms `r` is free or just across a weld (`deld_class_bound`), and the
terms stay orthogonal after multiplication by `Q(ϕ r)` (`weldDecomp_orthogonal`). -/
private theorem deld_q67 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n) (F : Finset (Fin m)) (r : Fin m)
    {G : (Fin m → Pt n) → EuclideanSpace ℂ X} (hG : G ∈ coefS H F X)
    (horth : ∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, RootFixed H F r k →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪G ϕ, k ϕ⟫_ℂ = 0)
    (Q : Pt n → ℝ) (S c₀ : ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (hS : ∑ x ∈ regionPts n ℓ \ bdPts n ℓ, Q x ≤ S) (hc₀ : ∀ x ∈ weldPts n, Q x ≤ c₀)
    (hc₀0 : 0 ≤ c₀) :
    ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * Q (ϕ r) * ‖G ϕ‖ ^ 2 ≤
      (8 / 2 ^ n * S + c₀) * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖G ϕ‖ ^ 2 := by
  set ν := condDist ℓ H (bdPts n ℓ) F with hνdef
  have hν0 : ∀ ϕ, 0 ≤ ν ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun x _ => hQ x) hS
  have hε : 0 ≤ 8 / 2 ^ n * S + c₀ := by positivity
  have hGr : G ∈ compCoef H F r X := (Submodule.mem_iInf _).1 hG r
  by_cases hne : (F ∩ H.comp r).Nonempty
  · obtain ⟨gc, hgc, hGgc⟩ := (mem_compCoef_of_nonempty hne).1 hGr
    set c := (F ∩ H.comp r).min' hne with hc
    have hcF : c ∈ F ∩ H.comp r := Finset.min'_mem _ hne
    have hcr : c ∈ H.comp r := (Finset.mem_inter.1 hcF).2
    have hcomp : H.comp c = H.comp r := comp_eq_of_mem hcr
    have h0 := horth _ (deld_rootFixed_ind hG hne)
    have hz : ∀ ϕ, 0 < ν ϕ → r ∈ treeComp H ϕ c → G ϕ = 0 := by
      have e : ∀ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪G ϕ, (if r ∈ treeComp H ϕ c then G ϕ else 0)⟫_ℂ =
          ((if r ∈ treeComp H ϕ c then ν ϕ * ‖G ϕ‖ ^ 2 else 0 : ℝ) : ℂ) := by
        intro ϕ
        split_ifs
        · rw [deld_inner_self_eq]
          push_cast
          ring
        · simp
      rw [Finset.sum_congr rfl fun ϕ _ => e ϕ] at h0
      have h1 : ∑ ϕ, (if r ∈ treeComp H ϕ c then ν ϕ * ‖G ϕ‖ ^ 2 else 0) = 0 := by
        exact_mod_cast h0
      intro ϕ hν hr
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ϕ _ => by
        split_ifs
        · exact mul_nonneg (hν0 ϕ) (sq_nonneg _)
        · exact le_rfl).1 h1 ϕ (Finset.mem_univ ϕ)
      rw [ite_eq_left hr] at h2
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hν.ne'
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    set G' : (Fin m → Pt n) → EuclideanSpace ℂ X :=
      fun ϕ => if r ∈ treeComp H ϕ c then 0 else G ϕ with hG'def
    have hGG' : ∀ ϕ, 0 < ν ϕ → G' ϕ = G ϕ := by
      intro ϕ hν
      simp only [hG'def]
      split_ifs with hr
      · exact (hz ϕ hν hr).symm
      · rfl
    have hG'fix : FixedFun H r c G' := by
      refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_
      have hTc : treeComp H ϕ c = treeComp H ψ c := congrArg Prod.fst h1
      simp only [hG'def, hTc, hGgc ϕ, hGgc ψ, deld_eq_of_fixedFun hgc h1 h2]
    have key := deld_cond_wt (μ := ν) hcr hG'fix (fun ϕ => Q (ϕ r)) (8 / 2 ^ n * S + c₀)
      (fun ϕ₀ hG'0 => ?_)
    · have e1 : ∑ ϕ, ν ϕ * Q (ϕ r) * ‖G ϕ‖ ^ 2 = ∑ ϕ, ν ϕ * Q (ϕ r) * ‖G' ϕ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        rcases (hν0 ϕ).lt_or_eq with hν | hν
        · rw [hGG' ϕ hν]
        · rw [← hν]
          ring
      have e2 : ∑ ϕ, ν ϕ * ‖G' ϕ‖ ^ 2 = ∑ ϕ, ν ϕ * ‖G ϕ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        rcases (hν0 ϕ).lt_or_eq with hν | hν
        · rw [hGG' ϕ hν]
        · rw [← hν]
          ring
      rw [e1, ← e2]
      exact key
    · have hrT : r ∉ treeComp H ϕ₀ c := fun hr => hG'0 (by simp [hG'def, hr])
      have hG0 : G ϕ₀ ≠ 0 := fun h => hG'0 (by simp [hG'def, h])
      have hF0 : F ∩ H.comp r ⊆ treeComp H ϕ₀ c := by
        by_contra hc'
        exact hG0 (by rw [hGgc ϕ₀, ite_eq_right hc'])
      have hF : F ∩ H.comp c ⊆ treeComp H ϕ₀ c := by rwa [hcomp]
      have hrF : r ∉ F := fun h => hrT (hF0 (Finset.mem_inter.2 ⟨h, mem_comp_self H r⟩))
      have hcne : c ≠ r := fun h => hrT (h ▸ mem_treeComp_self H ϕ₀ c)
      obtain ⟨w, hw⟩ := deld_exists_adj hcr hcne
      have hru : r ∈ H.comp c := hcomp ▸ mem_comp_self H r
      exact deld_class_bound hn hℓ2 hℓn H hm F hru ϕ₀ hF hrT
        (fun ϕ _ hν => deld_mem_mid hν hrF hw) Q S c₀ hQ hS hc₀ hc₀0
  · have hdisj : Disjoint F (H.comp r) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    have hrF : r ∉ F := fun h => Finset.disjoint_left.1 hdisj h (mem_comp_self H r)
    obtain ⟨Gv, hdec, hpres⟩ := lemma_4_4 (ℓ := ℓ) H (bdPts n ℓ) F r hdisj hGr
    have hrootR : RootFixed H F r (Gv r) :=
      ⟨hdec.2.1 r (mem_comp_self H r), fun _ _ => by
        rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]
        exact Finset.empty_subset _,
        fun c _ => hpres c ((Submodule.mem_iInf _).1 hG c) r (mem_comp_self H r)⟩
    have hfr : ∀ ϕ, (fixedData H ϕ r).2 r = some (ϕ r) := by
      intro ϕ
      simp [fixedData, treeComp_subset_fixSet _ _ _ (mem_treeComp_self H ϕ r)]
    have horthv : ∀ v ∈ H.comp r, ∀ w ∈ H.comp r, v ≠ w → ∀ ψ : Pt n → ℝ,
        ∑ ϕ, ((ν ϕ * ψ (ϕ r) : ℝ) : ℂ) * ⟪Gv v ϕ, Gv w ϕ⟫_ℂ = 0 := by
      intro v hv w hw hvw ψ
      have h1 := weldDecomp_orthogonal hdec hv hw hvw (fun κ _ => (((κ.2 r).elim 0 ψ : ℝ) : ℂ))
      rw [← h1]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [hfr ϕ, hνdef]
      simp only [Option.elim]
      push_cast
      ring
    have hroot0 : ∀ ϕ, 0 < ν ϕ → Gv r ϕ = 0 := by
      have h0 := horth _ hrootR
      have e : ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪G ϕ, Gv r ϕ⟫_ℂ =
          ∑ ϕ, ((ν ϕ * ‖Gv r ϕ‖ ^ 2 : ℝ) : ℂ) := by
        calc ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪G ϕ, Gv r ϕ⟫_ℂ
            = ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪∑ v ∈ H.comp r, Gv v ϕ, Gv r ϕ⟫_ℂ := by
              refine Finset.sum_congr rfl fun ϕ _ => ?_
              rcases (hν0 ϕ).lt_or_eq with hν | hν
              · rw [hdec.1 ϕ hν]
              · rw [← hν]
                simp
          _ = ∑ v ∈ H.comp r, ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪Gv v ϕ, Gv r ϕ⟫_ℂ := by
              simp only [sum_inner, Finset.mul_sum]
              rw [Finset.sum_comm]
          _ = ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪Gv r ϕ, Gv r ϕ⟫_ℂ := by
              rw [Finset.sum_eq_single r]
              · intro v hv hvr
                have := horthv v hv r (mem_comp_self H r) hvr (fun _ => 1)
                simpa using this
              · intro h
                exact absurd (mem_comp_self H r) h
          _ = ∑ ϕ, ((ν ϕ * ‖Gv r ϕ‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun ϕ _ => ?_
              rw [deld_inner_self_eq]
              push_cast
              ring
      rw [e] at h0
      have h1 : ∑ ϕ, ν ϕ * ‖Gv r ϕ‖ ^ 2 = 0 := by exact_mod_cast h0
      intro ϕ hν
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ϕ _ =>
        mul_nonneg (hν0 ϕ) (sq_nonneg ‖Gv r ϕ‖)).1 h1 ϕ (Finset.mem_univ ϕ)
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hν.ne'
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    set S' := (H.comp r).erase r with hS'
    have hGS : ∀ ϕ, 0 < ν ϕ → G ϕ = ∑ v ∈ S', Gv v ϕ := fun ϕ hν => by
      rw [hdec.1 ϕ hν, ← Finset.add_sum_erase _ _ (mem_comp_self H r), hroot0 ϕ hν, zero_add]
    have hpyth : ∀ ψ : Pt n → ℝ, (∀ x, 0 ≤ ψ x) →
        ∑ ϕ, ν ϕ * ψ (ϕ r) * ‖∑ v ∈ S', Gv v ϕ‖ ^ 2 =
          ∑ v ∈ S', ∑ ϕ, ν ϕ * ψ (ϕ r) * ‖Gv v ϕ‖ ^ 2 := by
      intro ψ hψ
      have hμ'0 : ∀ ϕ, 0 ≤ ν ϕ * ψ (ϕ r) := fun ϕ => mul_nonneg (hν0 ϕ) (hψ _)
      have h1 := deld_norm_sq_weightMap hμ'0 (fun ϕ => ∑ v ∈ S', Gv v ϕ)
      have h2 : weightMap (fun ϕ => ν ϕ * ψ (ϕ r)) X (fun ϕ => ∑ v ∈ S', Gv v ϕ) =
          ∑ v ∈ S', weightMap (fun ϕ => ν ϕ * ψ (ϕ r)) X (Gv v) := by
        rw [← map_sum]
        congr 1
        funext ϕ
        rw [Finset.sum_apply]
      rw [h2, deld_norm_sq_sum_orth _ _ fun v hv w hw hvw => by
        rw [deld_inner_weightMap hμ'0]
        exact horthv v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw) hvw ψ] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun v _ => deld_norm_sq_weightMap hμ'0 _
    have hterm : ∀ v ∈ S', ∑ ϕ, ν ϕ * Q (ϕ r) * ‖Gv v ϕ‖ ^ 2 ≤
        (8 / 2 ^ n * S + c₀) * ∑ ϕ, ν ϕ * ‖Gv v ϕ‖ ^ 2 := by
      intro v hv
      obtain ⟨hvr, hvc⟩ := Finset.mem_erase.1 hv
      refine deld_cond_wt (μ := ν) hvc (hdec.2.1 v hvc) (fun ϕ => Q (ϕ r)) _ fun ϕ₀ h0 => ?_
      have hcw := hdec.2.2.1 v hvc hvr ϕ₀ h0
      have hrT := deld_not_mem_treeComp_of_crossesWeld hcw
      have hcomp : H.comp v = H.comp r := comp_eq_of_mem hvc
      have hru : r ∈ H.comp v := hcomp ▸ mem_comp_self H r
      have hF : F ∩ H.comp v ⊆ treeComp H ϕ₀ v := by
        rw [hcomp, Finset.disjoint_iff_inter_eq_empty.1 hdisj]
        exact Finset.empty_subset _
      obtain ⟨w, hw⟩ := deld_exists_adj hvc hvr
      exact deld_class_bound hn hℓ2 hℓn H hm F hru ϕ₀ hF hrT
        (fun ϕ _ hν => deld_mem_mid hν hrF hw) Q S c₀ hQ hS hc₀ hc₀0
    have e1 : ∀ ψ : Pt n → ℝ, ∑ ϕ, ν ϕ * ψ (ϕ r) * ‖G ϕ‖ ^ 2 =
        ∑ ϕ, ν ϕ * ψ (ϕ r) * ‖∑ v ∈ S', Gv v ϕ‖ ^ 2 := by
      intro ψ
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rcases (hν0 ϕ).lt_or_eq with hν | hν
      · rw [hGS ϕ hν]
      · rw [← hν]
        ring
    have e2 := e1 (fun _ => 1)
    have e3 := hpyth (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at e2 e3
    rw [e1 Q, hpyth Q hQ, e2, e3, Finset.mul_sum]
    exact Finset.sum_le_sum hterm

end Q67

/-! ### The conditional expectation on a component given its root's fixed data -/

section Proj

variable {m : ℕ} {X : Type} [Fintype X]

/-- `χ` on the component of `a`, `ϕ` elsewhere. -/
private def deldMerge (H : AbsForest n m) (a : Fin m) (χ ϕ : Fin m → Pt n) : Fin m → Pt n :=
  fun x => if x ∈ H.comp a then χ x else ϕ x

/-- Configurations on the component of `a` (normalized to `z₀` elsewhere). -/
private def deldNrm (H : AbsForest n m) (a : Fin m) (z₀ : Pt n) : Finset (Fin m → Pt n) :=
  Finset.univ.filter fun χ => ∀ x ∉ H.comp a, χ x = z₀

/-- The weight of the configuration `χ` of the component of `a` given the fixed data of `ϕ`. -/
private def deldCw (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (ϕ χ : Fin m → Pt n) : ℝ :=
  if fixedData H χ a = fixedData H ϕ a then compWeight ℓ H B F (H.comp a) χ else 0

/-- **The conditional expectation on the component of `a` given `W^fix_a`** and the assignment
elsewhere, for the weights of the component. -/
private def deldP (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (z₀ : Pt n) (h : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    (Fin m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => ∑ χ ∈ deldNrm H a z₀,
    (((∑ χ' ∈ deldNrm H a z₀, deldCw ℓ H B F a ϕ χ')⁻¹ * deldCw ℓ H B F a ϕ χ : ℝ) : ℂ) •
      h (deldMerge H a χ ϕ)

private theorem deldMerge_in {H : AbsForest n m} {a : Fin m} {χ ϕ : Fin m → Pt n} {x : Fin m}
    (hx : x ∈ H.comp a) : deldMerge H a χ ϕ x = χ x := by
  simp [deldMerge, hx]

private theorem deldMerge_out {H : AbsForest n m} {a : Fin m} {χ ϕ : Fin m → Pt n} {x : Fin m}
    (hx : x ∉ H.comp a) : deldMerge H a χ ϕ x = ϕ x := by
  simp [deldMerge, hx]

private theorem deld_comp_closed (H : AbsForest n m) (a : Fin m) :
    ∀ u v, u ∈ H.comp a → H.graph.Adj u v → v ∈ H.comp a :=
  fun _ _ hu huv => mem_comp_of_adj hu huv

private theorem deld_compl_closed (H : AbsForest n m) (a : Fin m) :
    ∀ u v, u ∈ (H.comp a)ᶜ → H.graph.Adj u v → v ∈ (H.comp a)ᶜ := by
  intro u v hu huv
  rw [Finset.mem_compl] at hu ⊢
  intro hv
  exact hu (mem_comp_of_adj hv huv.symm)

private theorem deldCw_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (a : Fin m)
    (ϕ χ : Fin m → Pt n) : 0 ≤ deldCw ℓ H B F a ϕ χ := by
  unfold deldCw
  split_ifs
  · exact compWeight_nonneg _ _ _ _ _
  · exact le_rfl

omit [Fintype X] in
/-- `deldP h ϕ` depends only on `W^fix_a(ϕ)` and on `ϕ` off the component of `a`. -/
private theorem deldP_congr (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (z₀ : Pt n) (h : (Fin m → Pt n) → EuclideanSpace ℂ X) {ϕ ϕ' : Fin m → Pt n}
    (h1 : fixedData H ϕ a = fixedData H ϕ' a) (h2 : ∀ x ∉ H.comp a, ϕ x = ϕ' x) :
    deldP ℓ H B F a z₀ h ϕ = deldP ℓ H B F a z₀ h ϕ' := by
  have hcw : ∀ χ, deldCw ℓ H B F a ϕ χ = deldCw ℓ H B F a ϕ' χ := fun χ => by
    simp only [deldCw, h1]
  have hm : ∀ χ, deldMerge H a χ ϕ = deldMerge H a χ ϕ' := fun χ => by
    funext x
    by_cases hx : x ∈ H.comp a
    · rw [deldMerge_in hx, deldMerge_in hx]
    · rw [deldMerge_out hx, deldMerge_out hx, h2 x hx]
  simp only [deldP, hcw, hm]

private theorem deldP_fixedFun (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (a : Fin m)
    (z₀ : Pt n) (h : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    FixedFun H a a (deldP ℓ H B F a z₀ h) := by
  refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => deldP_congr H B F a z₀ h h1 fun x hx => ?_
  have := congrFun h2 x
  simp only [outside, hx, ite_false, Option.some.injEq] at this
  exact this

/-- The product structure of `condDist` at the component of `a`. -/
private theorem deld_condDist_split {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} (ϕ : Fin m → Pt n) :
    condDist ℓ H B F ϕ = compWeight ℓ H B F (H.comp a) ϕ * compWeight ℓ H B F (H.comp a)ᶜ ϕ /
      ∑ ψ, (if bdSet B ψ = F then refWeight ℓ H ψ else 0) :=
  condDist_eq_compWeight (deld_comp_closed H a) ϕ

private theorem deld_Z_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) :
    0 ≤ ∑ ψ, (if bdSet B ψ = F then refWeight ℓ H ψ else 0) :=
  Finset.sum_nonneg fun ψ _ => by
    split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl

/-- On the support, all three factors of the product are positive. -/
private theorem deld_pos_factors {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {ϕ : Fin m → Pt n} (hϕ : 0 < condDist ℓ H B F ϕ) :
    0 < compWeight ℓ H B F (H.comp a) ϕ ∧ 0 < compWeight ℓ H B F (H.comp a)ᶜ ϕ ∧
      0 < ∑ ψ, (if bdSet B ψ = F then refWeight ℓ H ψ else 0) := by
  rw [deld_condDist_split (a := a)] at hϕ
  have h1 := compWeight_nonneg (ℓ := ℓ) H B F (H.comp a) ϕ
  have h2 := compWeight_nonneg (ℓ := ℓ) H B F (H.comp a)ᶜ ϕ
  have h3 := deld_Z_nonneg (ℓ := ℓ) H B F
  refine ⟨lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_,
    lt_of_le_of_ne h3 fun h => ?_⟩
  · rw [← h] at hϕ
    simp at hϕ
  · rw [← h] at hϕ
    simp at hϕ
  · rw [← h] at hϕ
    simp at hϕ

/-- The normalized configuration of `ϕ`. -/
private theorem deld_nrm_self (H : AbsForest n m) (a : Fin m) (z₀ : Pt n) (ϕ : Fin m → Pt n) :
    (fun x => if x ∈ H.comp a then ϕ x else z₀) ∈ deldNrm H a z₀ ∧
      deldMerge H a (fun x => if x ∈ H.comp a then ϕ x else z₀) ϕ = ϕ := by
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by simp [hx]⟩, ?_⟩
  funext x
  by_cases hx : x ∈ H.comp a
  · rw [deldMerge_in hx]
    simp [hx]
  · rw [deldMerge_out hx]

/-- **`deldP` fixes the functions of `W^fix_a` on the support.** -/
private theorem deldP_eq_self {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m}
    (z₀ : Pt n) {h : (Fin m → Pt n) → EuclideanSpace ℂ X} (hh : FixedFun H a a h)
    {ϕ : Fin m → Pt n} (hϕ : 0 < condDist ℓ H B F ϕ) : deldP ℓ H B F a z₀ h ϕ = h ϕ := by
  set D := ∑ χ' ∈ deldNrm H a z₀, deldCw ℓ H B F a ϕ χ' with hD
  have hterm : ∀ χ ∈ deldNrm H a z₀,
      (((D⁻¹ * deldCw ℓ H B F a ϕ χ : ℝ) : ℂ) • h (deldMerge H a χ ϕ)) =
        ((D⁻¹ * deldCw ℓ H B F a ϕ χ : ℝ) : ℂ) • h ϕ := by
    intro χ _
    by_cases hc : fixedData H χ a = fixedData H ϕ a
    · have h1 : fixedData H (deldMerge H a χ ϕ) a = fixedData H ϕ a := by
        rw [← hc]
        exact fixedData_congr fun x hx => deldMerge_in hx
      have h2 : outside H a (deldMerge H a χ ϕ) = outside H a ϕ := by
        funext x
        simp only [outside]
        split_ifs with hx
        · rfl
        · rw [deldMerge_out hx]
      rw [deld_eq_of_fixedFun hh h1 h2]
    · simp [deldCw, hc]
  rw [show deldP ℓ H B F a z₀ h ϕ = ∑ χ ∈ deldNrm H a z₀,
      (((D⁻¹ * deldCw ℓ H B F a ϕ χ : ℝ) : ℂ) • h (deldMerge H a χ ϕ)) from rfl,
    Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum]
  obtain ⟨hn0, hnm⟩ := deld_nrm_self H a z₀ ϕ
  have hDpos : 0 < D := by
    have h1 := (deld_pos_factors (a := a) hϕ).1
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun χ' => deldCw ℓ H B F a ϕ χ')
      (fun χ' _ => deldCw_nonneg H B F a ϕ χ') hn0)
    simp only [deldCw]
    rw [ite_eq_left (fixedData_congr fun x hx => by simp [hx])]
    rwa [compWeight_congr (deld_comp_closed H a) (ψ := ϕ) fun x hx => by simp [hx]]
  rw [← hD, inv_mul_cancel₀ hDpos.ne', Complex.ofReal_one, one_smul]

omit [Fintype X] in
/-- `deldP` only reads the support. -/
private theorem deldP_congr_supp {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} (z₀ : Pt n) {h₁ h₂ : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (heq : ∀ ψ, 0 < condDist ℓ H B F ψ → h₁ ψ = h₂ ψ) {ϕ : Fin m → Pt n}
    (hϕ : 0 < condDist ℓ H B F ϕ) : deldP ℓ H B F a z₀ h₁ ϕ = deldP ℓ H B F a z₀ h₂ ϕ := by
  obtain ⟨-, hc2, hZ⟩ := deld_pos_factors (a := a) hϕ
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases hcw : deldCw ℓ H B F a ϕ χ = 0
  · simp [hcw]
  · have hcw' : 0 < compWeight ℓ H B F (H.comp a) χ := by
      unfold deldCw at hcw
      split_ifs at hcw with hc
      · exact lt_of_le_of_ne (compWeight_nonneg _ _ _ _ _) (Ne.symm hcw)
      · exact absurd rfl hcw
    have hpos : 0 < condDist ℓ H B F (deldMerge H a χ ϕ) := by
      rw [deld_condDist_split (a := a),
        compWeight_congr (deld_comp_closed H a) (ψ := χ) fun x hx => deldMerge_in hx,
        compWeight_congr (deld_compl_closed H a) (ψ := ϕ) fun x hx =>
          deldMerge_out (Finset.mem_compl.1 hx)]
      positivity
    rw [heq _ hpos]

omit [Fintype X] in
/-- `deldP` is additive over finite sums. -/
private theorem deldP_sum (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (z₀ : Pt n) {ι : Type*} (s : Finset ι) (g : ι → (Fin m → Pt n) → EuclideanSpace ℂ X)
    (ϕ : Fin m → Pt n) :
    deldP ℓ H B F a z₀ (fun ψ => ∑ i ∈ s, g i ψ) ϕ = ∑ i ∈ s, deldP ℓ H B F a z₀ (g i) ϕ := by
  simp only [deldP, Finset.smul_sum]
  exact Finset.sum_comm

/-- The coefficient space of a component depends only on the component (copied from WT4). -/
private theorem deld_compCoef_congr {H : AbsForest n m} {F : Finset (Fin m)} {a c : Fin m}
    (hc : H.comp c = H.comp a) : compCoef H F c X = compCoef H F a X := by
  have ho : outside H c = outside H a := by
    funext ϕ v
    simp only [outside, hc]
  simp only [compCoef, FixedFun, ho, hc]

/-- `deldP` keeps functions of the fixed data of a vertex `w` of another component `U_v`. -/
private theorem deldP_fixedFun_other {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a v w : Fin m} (hva : ∀ x ∈ H.comp v, x ∉ H.comp a) (hw : w ∈ H.comp v) (z₀ : Pt n)
    {h : (Fin m → Pt n) → EuclideanSpace ℂ X} (hh : FixedFun H v w h) :
    FixedFun H v w (deldP ℓ H B F a z₀ h) := by
  refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_
  have hout : ∀ x ∉ H.comp v, ϕ x = ψ x := by
    intro x hx
    have := congrFun h2 x
    simp only [outside, hx, ite_false, Option.some.injEq] at this
    exact this
  have hfa : fixedData H ϕ a = fixedData H ψ a :=
    fixedData_congr fun x hx => hout x fun hxv => hva x hxv hx
  have hcw : ∀ χ, deldCw ℓ H B F a ϕ χ = deldCw ℓ H B F a ψ χ := fun χ => by
    simp only [deldCw, hfa]
  have hcomp : H.comp w = H.comp v := comp_eq_of_mem hw
  have hm : ∀ χ, h (deldMerge H a χ ϕ) = h (deldMerge H a χ ψ) := by
    intro χ
    refine deld_eq_of_fixedFun hh ?_ ?_
    · have e1 : fixedData H (deldMerge H a χ ϕ) w = fixedData H ϕ w :=
        fixedData_congr fun x hx => deldMerge_out (hva x (hcomp ▸ hx))
      have e2 : fixedData H (deldMerge H a χ ψ) w = fixedData H ψ w :=
        fixedData_congr fun x hx => deldMerge_out (hva x (hcomp ▸ hx))
      rw [e1, h1, ← e2]
    · funext x
      simp only [outside]
      split_ifs with hx
      · rfl
      · by_cases hxa : x ∈ H.comp a
        · rw [deldMerge_in hxa, deldMerge_in hxa]
        · rw [deldMerge_out hxa, deldMerge_out hxa, hout x hx]
  simp only [deldP, hcw, hm]

omit [Fintype X] in
/-- `deldP` keeps the weld support of a term of a decomposition at `v` (another component). -/
private theorem deldP_crossesWeld {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a v w : Fin m} (hva : ∀ x ∈ H.comp v, x ∉ H.comp a) (z₀ : Pt n)
    {h : (Fin m → Pt n) → EuclideanSpace ℂ X} (hh : ∀ ψ, h ψ ≠ 0 → CrossesWeld H ψ v w)
    {ϕ : Fin m → Pt n} (hϕ : deldP ℓ H B F a z₀ h ϕ ≠ 0) : CrossesWeld H ϕ v w := by
  obtain ⟨χ, _, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hϕ
  have h0 : h (deldMerge H a χ ϕ) ≠ 0 := right_ne_zero_of_smul hχ
  obtain ⟨u, hu, h1, h2⟩ := hh _ h0
  have hwv : w ∈ H.comp v := by
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hr
    have := hu.2
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr] at this
    omega
  have huv : u ∈ H.comp v := mem_comp_of_adj hwv hu.1.symm
  refine ⟨u, hu, ?_, ?_⟩
  · rwa [deldMerge_out (hva u huv)] at h1
  · rwa [deldMerge_out (hva w hwv)] at h2

/-- `deldP` keeps the coefficient spaces of the components other than that of `a`. -/
private theorem deldP_compCoef {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a c : Fin m} (hc : c ∉ H.comp a) (z₀ : Pt n) {h : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hh : h ∈ compCoef H F c X) : deldP ℓ H B F a z₀ h ∈ compCoef H F c X := by
  have hdis : ∀ x ∈ H.comp a, x ∉ H.comp c := by
    intro x hx hx'
    have h1 := comp_eq_of_mem hx
    have h2 := comp_eq_of_mem hx'
    have h3 : c ∈ H.comp a := by
      rw [← h1, h2]
      exact mem_comp_self H c
    exact hc h3
  have hP : deldP ℓ H B F a z₀ h = ∑ χ ∈ deldNrm H a z₀, fun ϕ =>
      (((∑ χ' ∈ deldNrm H a z₀, deldCw ℓ H B F a ϕ χ')⁻¹ * deldCw ℓ H B F a ϕ χ : ℝ) : ℂ) •
        h (deldMerge H a χ ϕ) := by
    funext ϕ
    rw [Finset.sum_apply]
    rfl
  rw [hP]
  refine Submodule.sum_mem _ fun χ _ => ?_
  have h1 : h ∘ deldMerge H a χ ∈ compCoef H F c X := by
    refine compCoef_comp (deldMerge H a χ) (fun ϕ x hx => deldMerge_out fun hxa => hdis x hxa hx)
      (fun ϕ ψ hϕψ => ?_) hh
    funext x
    simp only [outside]
    split_ifs with hx
    · rfl
    · by_cases hxa : x ∈ H.comp a
      · rw [deldMerge_in hxa, deldMerge_in hxa]
      · rw [deldMerge_out hxa, deldMerge_out hxa]
        have := congrFun hϕψ x
        simp only [outside, hx, ite_false] at this
        exact this
  obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := c)
    (fun ϕ => (((∑ χ' ∈ deldNrm H a z₀, deldCw ℓ H B F a ϕ χ')⁻¹ *
      deldCw ℓ H B F a ϕ χ : ℝ) : ℂ)) fun ϕ ψ hϕψ => by
        have hfa : fixedData H ϕ a = fixedData H ψ a :=
          fixedData_congr fun x hx => hϕψ x (hdis x hx)
        simp only [deldCw, hfa]
  have h2 := compCoef_smul_outside θ h1
  convert h2 using 2 with ϕ
  rw [← hθ ϕ]
  rfl

omit [Fintype X] in
/-- **`deldP` keeps the mean-zero conditions** on fibers varying only coordinates off the
component of `a`. -/
private theorem deldP_meanZero {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m}
    (z₀ : Pt n) {h : (Fin m → Pt n) → EuclideanSpace ℂ X} {Ds : Finset (Fin m)}
    (hD : ∀ x ∈ Ds, x ∉ H.comp a)
    (hmz : ∀ ϕ₀ : Fin m → Pt n, ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ x ∉ Ds, ϕ x = ϕ₀ x),
      ((condDist ℓ H B F ϕ : ℝ) : ℂ) • h ϕ = 0) (ϕ₀ : Fin m → Pt n) :
    ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ x ∉ Ds, ϕ x = ϕ₀ x),
      ((condDist ℓ H B F ϕ : ℝ) : ℂ) • deldP ℓ H B F a z₀ h ϕ = 0 := by
  set fib : (Fin m → Pt n) → Finset (Fin m → Pt n) :=
    fun ψ₀ => Finset.univ.filter (fun ϕ => ∀ x ∉ Ds, ϕ x = ψ₀ x) with hfib
  set cWA := compWeight ℓ H B F (H.comp a) with hcWA
  have hfA : ∀ ϕ ∈ fib ϕ₀, ∀ x ∈ H.comp a, ϕ x = ϕ₀ x := fun ϕ hϕ x hx =>
    (Finset.mem_filter.1 hϕ).2 x fun hxD => hD x hxD hx
  have hcoef : ∀ ϕ ∈ fib ϕ₀, ∀ χ, deldCw ℓ H B F a ϕ χ = deldCw ℓ H B F a ϕ₀ χ := by
    intro ϕ hϕ χ
    simp only [deldCw, fixedData_congr (hfA ϕ hϕ)]
  set c : (Fin m → Pt n) → ℝ := fun χ =>
    (∑ χ' ∈ deldNrm H a z₀, deldCw ℓ H B F a ϕ₀ χ')⁻¹ * deldCw ℓ H B F a ϕ₀ χ with hc
  have e1 : ∀ ϕ ∈ fib ϕ₀, deldP ℓ H B F a z₀ h ϕ =
      ∑ χ ∈ deldNrm H a z₀, ((c χ : ℝ) : ℂ) • h (deldMerge H a χ ϕ) := by
    intro ϕ hϕ
    simp only [deldP, hcoef ϕ hϕ, hc]
  rw [Finset.sum_congr rfl fun ϕ hϕ => by rw [e1 ϕ hϕ]]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun χ _ => ?_
  by_cases hχ : cWA χ = 0
  · have hc0 : c χ = 0 := by
      simp only [hc, deldCw]
      split_ifs
      · rw [← hcWA, hχ, mul_zero]
      · rw [mul_zero]
    simp [hc0]
  · -- the product formula along the fiber
    have hfac : ∀ ϕ ∈ fib ϕ₀, condDist ℓ H B F ϕ =
        (cWA ϕ₀ / cWA χ) * condDist ℓ H B F (deldMerge H a χ ϕ) := by
      intro ϕ hϕ
      rw [deld_condDist_split (a := a), deld_condDist_split (a := a) (deldMerge H a χ ϕ),
        compWeight_congr (deld_comp_closed H a) (ψ := ϕ₀) (hfA ϕ hϕ),
        compWeight_congr (deld_comp_closed H a) (ψ := χ) fun x hx => deldMerge_in hx,
        compWeight_congr (deld_compl_closed H a) (ψ := ϕ) (ϕ := deldMerge H a χ ϕ)
          fun x hx => deldMerge_out (Finset.mem_compl.1 hx)]
      rw [← hcWA]
      field_simp
    have hbij : ∑ ϕ ∈ fib ϕ₀, ((condDist ℓ H B F (deldMerge H a χ ϕ) : ℝ) : ℂ) •
        h (deldMerge H a χ ϕ) = ∑ ϕ' ∈ fib (deldMerge H a χ ϕ₀),
          ((condDist ℓ H B F ϕ' : ℝ) : ℂ) • h ϕ' := by
      refine Finset.sum_nbij' (deldMerge H a χ) (deldMerge H a ϕ₀) (fun ϕ hϕ => ?_)
        (fun ϕ' hϕ' => ?_) (fun ϕ hϕ => ?_) (fun ϕ' hϕ' => ?_) (fun ϕ _ => rfl)
      · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hϕ ⊢
        intro x hx
        by_cases hxa : x ∈ H.comp a
        · rw [deldMerge_in hxa, deldMerge_in hxa]
        · rw [deldMerge_out hxa, deldMerge_out hxa, hϕ x hx]
      · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hϕ' ⊢
        intro x hx
        by_cases hxa : x ∈ H.comp a
        · rw [deldMerge_in hxa]
        · rw [deldMerge_out hxa, hϕ' x hx, deldMerge_out hxa]
      · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
        funext x
        by_cases hxa : x ∈ H.comp a
        · rw [deldMerge_in hxa, ← hϕ x fun hxD => hD x hxD hxa]
        · rw [deldMerge_out hxa, deldMerge_out hxa]
      · simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at hϕ'
        funext x
        by_cases hxa : x ∈ H.comp a
        · rw [deldMerge_in hxa, hϕ' x fun hxD => hD x hxD hxa, deldMerge_in hxa]
        · rw [deldMerge_out hxa, deldMerge_out hxa]
    have e2 : ∀ ϕ ∈ fib ϕ₀, ((condDist ℓ H B F ϕ : ℝ) : ℂ) • (((c χ : ℝ) : ℂ) •
        h (deldMerge H a χ ϕ)) = ((c χ * (cWA ϕ₀ / cWA χ) : ℝ) : ℂ) •
          (((condDist ℓ H B F (deldMerge H a χ ϕ) : ℝ) : ℂ) • h (deldMerge H a χ ϕ)) := by
      intro ϕ hϕ
      rw [smul_smul, smul_smul, hfac ϕ hϕ]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.smul_sum, hbij, hmz, smul_zero]

/-- **Lemma 4.4 at `v` keeping the coefficients fixed at a vertex `a` of another component.** For
`f` fixed at `a` and a vertex `v` of another component `U_v` without boundary vertex, there is a
weld decomposition of `f` at the root `v` all of whose terms are still fixed at `a`: take the terms
of `lemma_4_4` (times the boundary indicator of `U_a`, a function of the outside of `U_v`) and
apply the conditional expectation `deldP` on `U_a` given `W^fix_a`, which acts only on the
coordinates of `U_a`, is linear, fixes `f` on the support, and keeps the four conditions of a weld
decomposition at `v` as well as the coefficient spaces of the other components. -/
private theorem deld_weldDecomp_rootFixed {H : AbsForest n m} (B : Finset (Pt n)) {F : Finset
    (Fin m)}
    {a v : Fin m} (hv : v ∉ H.comp a) (hFv : Disjoint F (H.comp v))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : RootFixed H F a f) :
    ∃ fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X, IsWeldDecomp ℓ H B F v f fv ∧
      ∀ w ∈ H.comp v, RootFixed H F a (fv w) := by
  have hdis : ∀ x ∈ H.comp v, x ∉ H.comp a := by
    intro x hx hxa
    have h1 := comp_eq_of_mem hx
    have h2 := comp_eq_of_mem hxa
    have h3 : v ∈ H.comp a := by
      rw [← h2, h1]
      exact mem_comp_self H v
    exact hv h3
  have hdis' : ∀ x ∈ H.comp a, x ∉ H.comp v := fun x hxa hxv => hdis x hxv hxa
  obtain ⟨fv, hdec, hpres⟩ := lemma_4_4 (ℓ := ℓ) H B F v hFv (hf.2.2 v hv)
  -- the boundary indicator of the component of `a`, a function of the outside of `U_v`
  obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := v)
    (fun ϕ => if F ∩ H.comp a ⊆ treeComp H ϕ a then (1 : ℂ) else 0) fun ϕ ψ h => by
      rw [treeComp_congr (ψ := ψ) fun x hx => h x (hdis' x hx)]
  have hfθ : (fun ϕ => θ (outside H v ϕ) • f ϕ) = f := by
    funext ϕ
    rw [← hθ ϕ]
    split_ifs with hc
    · rw [one_smul]
    · have h0 : f ϕ = 0 := by
        by_contra h0
        exact hc (hf.2.1 ϕ h0)
      rw [h0, smul_zero]
  have hdecθ := hdec.smul_outside θ
  rw [hfθ] at hdecθ
  set g : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun w ϕ => θ (outside H v ϕ) • fv w ϕ with hgdef
  set z₀ : Pt n := ⟨0, Nat.pos_of_ne_zero (by simp [labelMax])⟩ with hz₀
  have hgbd : ∀ w ψ, g w ψ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ψ a := by
    intro w ψ hψ
    have h0 : θ (outside H v ψ) ≠ 0 := left_ne_zero_of_smul hψ
    rw [← hθ ψ] at h0
    by_contra hc
    exact h0 (ite_eq_right hc)
  refine ⟨fun w => deldP ℓ H B F a z₀ (g w), ⟨fun ϕ hϕ => ?_, fun w hw => ?_,
    fun w hw hwv ϕ hϕ => ?_, fun w hw hwv ϕ₀ => ?_⟩, fun w hw => ⟨?_, fun ϕ hϕ => ?_,
    fun c hc => ?_⟩⟩
  · rw [← deldP_sum, deldP_congr_supp z₀ (h₂ := f) (fun ψ hψ => (hdecθ.1 ψ hψ).symm) hϕ,
      deldP_eq_self z₀ hf.1 hϕ]
  · exact deldP_fixedFun_other hdis hw z₀ (hdecθ.2.1 w hw)
  · exact deldP_crossesWeld hdis z₀ (hdecθ.2.2.1 w hw hwv) hϕ
  · refine deldP_meanZero z₀ (fun x hx => hdis x ?_) (hdecθ.2.2.2 w hw hwv) ϕ₀
    have hx' := (Finset.mem_sdiff.1 hx).1
    simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx'.1
  · exact deldP_fixedFun H B F a z₀ (g w)
  · obtain ⟨χ, _, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hϕ
    have hcoef := left_ne_zero_of_smul hχ
    have hg0 := right_ne_zero_of_smul hχ
    have hcw : deldCw ℓ H B F a ϕ χ ≠ 0 := by
      intro h0
      apply hcoef
      rw [h0, mul_zero, Complex.ofReal_zero]
    have hfd : fixedData H χ a = fixedData H ϕ a := by
      by_contra hne
      exact hcw (by simp [deldCw, hne])
    have hT : treeComp H (deldMerge H a χ ϕ) a = treeComp H ϕ a := by
      have e1 : fixedData H (deldMerge H a χ ϕ) a = fixedData H χ a :=
        fixedData_congr fun x hx => deldMerge_in hx
      exact congrArg Prod.fst (e1.trans hfd)
    rw [← hT]
    exact hgbd w _ hg0
  · by_cases hcv : c ∈ H.comp v
    · have hne : ¬ (F ∩ H.comp v).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty]
        exact Finset.disjoint_iff_inter_eq_empty.1 hFv
      rw [deld_compCoef_congr (comp_eq_of_mem hcv), mem_compCoef_of_not_nonempty hne]
      refine ⟨fun u => if u = w then deldP ℓ H B F a z₀ (g w) else fun _ => 0, fun u => ?_,
        fun ϕ => ?_⟩
      · by_cases huw : u = w
        · subst huw
          simp only [ite_true]
          exact deldP_fixedFun_other hdis hw z₀ (hdecθ.2.1 u hw)
        · simp only [huw, ite_false]
          exact FixedFun.zero H v u
      · rw [Finset.sum_eq_single w (fun u _ hu => by simp [hu]) (fun h => absurd hw h)]
        simp
    · have hcv' : ∀ x ∈ H.comp a, x ∉ H.comp c := by
        intro x hx hxc
        have h1 := comp_eq_of_mem hx
        have h2 := comp_eq_of_mem hxc
        have h3 : c ∈ H.comp a := by
          rw [← h1, h2]
          exact mem_comp_self H c
        exact hc h3
      have hfc : fv w ∈ compCoef H F c X := hpres c (hf.2.2 c hc) w hw
      obtain ⟨θ', hθ'⟩ := deld_fun_of_outside (H := H) (c := c)
        (fun ϕ => θ (outside H v ϕ)) fun ϕ ψ h => by
          rw [← hθ ϕ, ← hθ ψ, treeComp_congr (ψ := ψ) fun x hx => h x (hcv' x hx)]
      have hgc : g w ∈ compCoef H F c X := by
        have h := compCoef_smul_outside θ' hfc
        convert h using 2 with ϕ
        rw [← hθ' ϕ]
      exact deldP_compCoef hc z₀ hgc

end Proj

/-! ### Collisions of the leaf with a vertex of another component -/

section CollOther

variable {m : ℕ} {X : Type} [Fintype X]

/-- **Across a weld, the root is fixed only for its children** (copied from WT4's
`l45_not_mem_fixSet`). -/
private theorem deld_not_mem_fixSet_of_crossesWeld {H : AbsForest n m} {ϕ : Fin m → Pt n}
    {a v : Fin m}
    (hva : v ≠ a) (hadj : ¬ H.graph.Adj a v) (hw : CrossesWeld H ϕ a v) :
    a ∉ fixSet H ϕ v := by
  obtain ⟨u, ⟨huv, hdist⟩, hu, hv⟩ := hw
  have hrv : H.graph.Reachable a v := by
    by_contra h
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h] at hdist
    omega
  have hru : H.graph.Reachable a u := hrv.trans huv.symm.reachable
  have hnr : ¬ (H.graph.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 H.acyclic huv)
  have hle : treeGraph H ϕ ≤ H.graph.deleteEdges {s(u, v)} := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj]
    simp only [treeGraph, SimpleGraph.fromRel_adj] at hxy
    obtain ⟨hne, hxy⟩ := hxy
    refine ⟨?_, ?_⟩
    · simp only [AbsForest.graph, SimpleGraph.fromRel_adj]
      refine ⟨hne, ?_⟩
      rcases hxy with ⟨α, h1, _⟩ | ⟨α, h1, _⟩
      · exact Or.inl ⟨α, h1⟩
      · exact Or.inr ⟨α, h1⟩
    · intro he
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hu, hv⟩
        · exact h2 ⟨hv, hu⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hv, hu⟩
        · exact h2 ⟨hu, hv⟩
  have hau : (H.graph.deleteEdges {s(u, v)}).Reachable a u := by
    obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
    have he : s(u, v) ∉ p.edges := by
      intro he
      have hvs : v ∈ p.support := p.snd_mem_support_of_mem_edges he
      have h1 := SimpleGraph.dist_le (p.takeUntil v hvs)
      have h2 := p.length_takeUntil_le_length hvs
      omega
    exact ⟨p.toDeleteEdge _ he⟩
  intro ha
  simp only [fixSet, treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ha | ⟨x, hx, hxa⟩
  · exact hnr ((ha.mono hle).trans hau).symm
  · by_cases hxe : s(x, a) = s(u, v)
    · rcases Sym2.eq_iff.1 hxe with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hva h2.symm
      · subst h1 h2
        exact hadj huv
    · have hxa' : (H.graph.deleteEdges {s(u, v)}).Adj x a :=
        SimpleGraph.deleteEdges_adj.2 ⟨hxa, by simpa using hxe⟩
      exact hnr (((hx.mono hle).trans hxa'.reachable).trans hau).symm

/-- **Killing fixed–fixed coincidences**: a coefficient fixed at `a` supported on `X_y = X_v`
(`y ≠ v`) is orthogonal to `1[X_y = X_v] f_a` (the minimal-norm property of `f` and the
orthogonality of `g`). -/
private theorem deld_kill {H : AbsForest n m} {F : Finset (Fin m)} {a y v : Fin m} (hyv : y ≠ v)
    {f fa g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hmin : weightMap (condDist ℓ H (bdPts n ℓ) F) X f ∈
      (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    (hsplit : ∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fa ϕ + g ϕ)
    (horth : ∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
      (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0)
    {T : (Fin m → Pt n) → EuclideanSpace ℂ X} (hT : RootFixed H F a T)
    (hTc : ∀ ϕ, T ϕ ≠ 0 → ϕ y = ϕ v) :
    ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) *
      ⟪(if ϕ y = ϕ v then fa ϕ else 0), T ϕ⟫_ℂ = 0 := by
  set μ := condDist ℓ H (bdPts n ℓ) F with hμdef
  have hμ0 : ∀ ϕ, 0 ≤ μ ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hfT : ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, T ϕ⟫_ℂ = 0 := by
    have hmem : weightMap μ X T ∈
        coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hT.mem_coefS, ?_⟩
      rw [LinearMap.mem_ker]
      ext p
      change diagProj _ _ p = 0
      rw [diagProj_apply]
      split_ifs with hinj
      · change ((Real.sqrt (μ p.1) : ℝ) : ℂ) * T p.1 p.2 = 0
        by_cases h0 : T p.1 = 0
        · rw [h0]
          simp
        · exact absurd (hinj (hTc p.1 h0)) hyv
      · rfl
    have h0 := Submodule.inner_right_of_mem_orthogonal hmem hmin
    rw [deld_inner_weightMap hμ0] at h0
    have h1 := congrArg (starRingEnd ℂ) h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hgT : ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪g ϕ, T ϕ⟫_ℂ = 0 := horth T hT.1 hT.2.1
  have e : ∀ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪(if ϕ y = ϕ v then fa ϕ else 0), T ϕ⟫_ℂ =
      ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, T ϕ⟫_ℂ - ((μ ϕ : ℝ) : ℂ) * ⟪g ϕ, T ϕ⟫_ℂ := by
    intro ϕ
    rcases (hμ0 ϕ).lt_or_eq with hϕ | hϕ
    · rw [hsplit ϕ hϕ, inner_add_left, mul_add, add_sub_cancel_right]
      by_cases hc : ϕ y = ϕ v
      · rw [ite_eq_left hc]
      · have h0 : T ϕ = 0 := by
          by_contra h0
          exact hc (hTc ϕ h0)
        rw [ite_eq_right hc, h0]
        simp
    · rw [← hϕ]
      simp
  rw [Finset.sum_congr rfl fun ϕ _ => e ϕ, Finset.sum_sub_distrib, hfT, hgT, sub_zero]

/-- Weighted vectors only see the support of the weight. -/
private theorem deld_weightMap_congr {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    {f g : (Fin m → Pt n) → EuclideanSpace ℂ X} (h : ∀ ϕ, 0 < μ ϕ → f ϕ = g ϕ) :
    weightMap μ X f = weightMap μ X g := by
  ext p
  change ((Real.sqrt (μ p.1) : ℝ) : ℂ) * f p.1 p.2 = ((Real.sqrt (μ p.1) : ℝ) : ℂ) * g p.1 p.2
  rcases (hμ p.1).lt_or_eq with hp | hp
  · rw [h p.1 hp]
  · rw [← hp, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The coefficients fixed at the vertex `r` (`RootFixed`), as a subspace. -/
private def deldRF {k : ℕ} (G : AbsForest n k) (F : Finset (Fin k)) (r : Fin k) (X : Type)
    [Fintype X] : Submodule ℂ ((Fin k → Pt n) → EuclideanSpace ℂ X) where
  carrier := {f | RootFixed G F r f}
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    refine ⟨hf1.add hg1, fun ϕ hϕ => ?_, fun c hc => Submodule.add_mem _ (hf3 c hc) (hg3 c hc)⟩
    by_cases h : f ϕ = 0
    · refine hg2 ϕ fun h' => hϕ ?_
      simp [h, h']
    · exact hf2 ϕ h
  zero_mem' := ⟨FixedFun.zero G r r, fun _ h => absurd rfl h, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2, hf3⟩
    exact ⟨hf1.smul_fixed (fun _ _ => c),
      fun ϕ hϕ => hf2 ϕ (right_ne_zero_of_smul (show c • f ϕ ≠ 0 from hϕ)),
      fun d hd => Submodule.smul_mem _ c (hf3 d hd)⟩

/-- **Per-vertex collision of the leaf, other component** (Codex's MINOR 1): for `v` outside the
component of `a`, `‖1[X_y = X_v] √μ f_a‖² ≤ 8/N ‖√μ f_a‖² ≤ 16/N ‖√μ f‖²`. Decompose `f_a` at `v`
keeping it fixed at `a` (`deld_weldDecomp_rootFixed`; for `F ∩ U_v ≠ ∅` the indicator split); the
terms where `v` is fixed (the root term and the children of `v` across a weld) give fixed–fixed
coincidences, killed by `deld_kill`; on the other terms `v` is free (Lemma 4.3) and they stay
orthogonal after multiplication by `1[X_y = X_v]`, a function of `W^fix_v` and the outside. -/
private theorem deld_coll_other (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (hm : 8 * m * (bdPts n ℓ).card ≤ 2 ^ n)
    (F : Finset (Fin m)) {a y : Fin m} (hay : H.graph.Adj a y)
    {f fa g : (Fin m → Pt n) → EuclideanSpace ℂ X} (_hf : f ∈ coefS H F X)
    (hmin : weightMap (condDist ℓ H (bdPts n ℓ) F) X f ∈
      (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    (hfa : RootFixed H F a fa)
    (hsplit : ∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → f ϕ = fa ϕ + g ϕ)
    (horth : ∀ k : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
      (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0)
    (hnorm : ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖fa ϕ‖ ^ 2 ≤
      ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2)
    {v : Fin m} (hv : v ∉ H.comp a) :
    ∑ ϕ, (if ϕ y = ϕ v then condDist ℓ H (bdPts n ℓ) F ϕ * ‖fa ϕ‖ ^ 2 else 0) ≤
      16 / 2 ^ n * ∑ ϕ, condDist ℓ H (bdPts n ℓ) F ϕ * ‖f ϕ‖ ^ 2 := by
  set μ := condDist ℓ H (bdPts n ℓ) F with hμdef
  have hμ0 : ∀ ϕ, 0 ≤ μ ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hB := del_isBdSet_bdPts hℓ2 hℓn
  have hya : y ∈ H.comp a := mem_comp_of_adj (mem_comp_self H a) hay
  have hdisj : ∀ x ∈ H.comp a, x ∉ H.comp v := by
    intro x hx hx'
    have h1 := comp_eq_of_mem hx
    have h2 := comp_eq_of_mem hx'
    have h3 : v ∈ H.comp a := by
      rw [← h1, h2]
      exact mem_comp_self H v
    exact hv h3
  have hyv : y ≠ v := fun h => hv (h ▸ hya)
  have hyv' : y ∉ H.comp v := hdisj y hya
  have hyfix : ∀ ϕ, y ∈ fixSet H ϕ a := deld_mem_fixSet_of_adj hay
  have hnreach : ∀ (ϕ₀ : Fin m → Pt n) (u : Fin m), ¬ (freeGraph H ϕ₀ u).Reachable v y := by
    intro ϕ₀ u hr
    have hr' : H.graph.Reachable v y := hr.mono fun x z hxz => by
      simp only [freeGraph, SimpleGraph.fromRel_adj] at hxz
      rcases hxz.2 with h | h
      · exact h.1
      · exact h.1.symm
    apply hyv'
    simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr'
  have hfixv : ∀ ϕ, v ∈ fixSet H ϕ v := fun ϕ =>
    treeComp_subset_fixSet _ _ _ (mem_treeComp_self H ϕ v)
  have hout : ∀ ϕ, outside H v ϕ y = some (ϕ y) := fun ϕ => by simp [outside, hyv']
  -- agreement on `U_v` from the fixed data of `a` and its outside
  have hagree : ∀ ϕ ψ, outside H a ϕ = outside H a ψ → ∀ x ∈ H.comp v, ϕ x = ψ x := by
    intro ϕ ψ h x hx
    have hxa : x ∉ H.comp a := fun h' => hdisj x h' hx
    have := congrFun h x
    simp only [outside, hxa, ite_false, Option.some.injEq] at this
    exact this
  -- the reduction to the free part
  have hred : ∀ Z T : (Fin m → Pt n) → EuclideanSpace ℂ X, RootFixed H F a T →
      (∀ ϕ, T ϕ ≠ 0 → ϕ y = ϕ v) →
      (∀ ϕ, 0 < μ ϕ → (if ϕ y = ϕ v then fa ϕ else 0) = Z ϕ + T ϕ) →
      ∑ ϕ, (if ϕ y = ϕ v then μ ϕ * ‖fa ϕ‖ ^ 2 else 0) ≤ ∑ ϕ, μ ϕ * ‖Z ϕ‖ ^ 2 := by
    intro Z T hT hTc hZT
    have hQZT : weightMap μ X (fun ϕ => if ϕ y = ϕ v then fa ϕ else 0) =
        weightMap μ X Z + weightMap μ X T := by
      rw [← map_add]
      exact deld_weightMap_congr hμ0 fun ϕ hϕ => hZT ϕ hϕ
    have hinner : ⟪weightMap μ X (fun ϕ => if ϕ y = ϕ v then fa ϕ else 0),
        weightMap μ X Z - weightMap μ X (fun ϕ => if ϕ y = ϕ v then fa ϕ else 0)⟫_ℂ = 0 := by
      rw [hQZT, sub_add_cancel_left, inner_neg_right, ← hQZT, deld_inner_weightMap hμ0,
        deld_kill hyv hmin hsplit horth hT hTc, neg_zero]
    have hle := deld_norm_sq_le_of_inner hinner
    rw [deld_norm_sq_weightMap hμ0, deld_norm_sq_weightMap hμ0] at hle
    refine le_trans (le_of_eq ?_) hle
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    split_ifs <;> simp
  suffices hmain : ∑ ϕ, (if ϕ y = ϕ v then μ ϕ * ‖fa ϕ‖ ^ 2 else 0) ≤
      8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 by
    refine hmain.trans ?_
    have h0 : 0 ≤ ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 :=
      Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ0 ϕ) (sq_nonneg _)
    have h8 : (8 : ℝ) / 2 ^ n ≤ 16 / 2 ^ n :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 ≤ 16 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h8 h0
      _ ≤ 16 / 2 ^ n * ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm (by positivity)
  by_cases hne : (F ∩ H.comp v).Nonempty
  · -- boundary vertices in the component of `v`: the indicator split
    obtain ⟨kv, hkv, hfakv⟩ := (mem_compCoef_of_nonempty hne).1 (hfa.2.2 v hv)
    set c' := (F ∩ H.comp v).min' hne with hc'
    have hc'v : c' ∈ H.comp v := (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
    have hcomp' : H.comp c' = H.comp v := comp_eq_of_mem hc'v
    have hvc' : v ∈ H.comp c' := hcomp' ▸ mem_comp_self H v
    set T : (Fin m → Pt n) → EuclideanSpace ℂ X :=
      fun ϕ => if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0 with hTdef
    set k : (Fin m → Pt n) → EuclideanSpace ℂ X :=
      fun ϕ => if v ∈ fixSet H ϕ c' then 0 else fa ϕ with hkdef
    -- `fixSet H ϕ c'` only depends on `U_v`
    have hfixS : ∀ ϕ ψ, (∀ x ∈ H.comp v, ϕ x = ψ x) → fixSet H ϕ c' = fixSet H ψ c' := by
      intro ϕ ψ h
      refine fixSet_eq_of_eqOn_fixSet fun x hx => h x ?_
      rw [← hcomp']
      exact fixSet_subset_comp H ψ c' hx
    have hfixD : ∀ ϕ ψ, fixedData H ϕ c' = fixedData H ψ c' → fixSet H ϕ c' = fixSet H ψ c' :=
      fun ϕ ψ h1 => (fixSet_eq_of_eqOn_fixSet (H := H) (u := c')
        fun x hx => deld_eq_of_fixedData_eq h1 hx).symm
    have hcompc : ∀ c, c ∉ H.comp a → c ∉ H.comp v →
        y ∉ H.comp c ∧ ∀ x ∈ H.comp v, x ∉ H.comp c := by
      intro c hc hcv
      refine ⟨fun h' => hc ?_, fun x hx hxc => hcv ?_⟩
      · have h3 := comp_eq_of_mem h'
        rw [comp_eq_of_mem hya] at h3
        exact h3 ▸ mem_comp_self H c
      · rw [← comp_eq_of_mem hx, comp_eq_of_mem hxc]
        exact mem_comp_self H c
    have hTR : RootFixed H F a T := by
      refine ⟨deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_, fun ϕ hϕ => ?_, fun c hc => ?_⟩
      · have hy' : ψ y = ϕ y := deld_eq_of_fixedData_eq h1 (hyfix ϕ)
        have hv' : ϕ v = ψ v := hagree ϕ ψ h2 v (mem_comp_self H v)
        have hS := hfixS ϕ ψ (hagree ϕ ψ h2)
        change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0) =
          (if ψ y = ψ v ∧ v ∈ fixSet H ψ c' then fa ψ else 0)
        rw [hy', hv', hS, deld_eq_of_fixedFun hfa.1 h1 h2]
      · refine hfa.2.1 ϕ fun h0 => hϕ ?_
        change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0) = 0
        rw [h0, ite_self]
      · by_cases hcv : c ∈ H.comp v
        · rw [deld_compCoef_congr (comp_eq_of_mem hcv), mem_compCoef_of_nonempty hne]
          refine ⟨fun ϕ => if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then kv ϕ else 0,
            deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_, fun ϕ => ?_⟩
          · have hy' : ϕ y = ψ y := by
              have := congrFun h2 y
              rw [hout, hout] at this
              exact Option.some.inj this
            have hS := hfixD ϕ ψ h1
            change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then kv ϕ else 0) =
              (if ψ y = ψ v ∧ v ∈ fixSet H ψ c' then kv ψ else 0)
            by_cases hvf : v ∈ fixSet H ϕ c'
            · have hv' : ψ v = ϕ v := deld_eq_of_fixedData_eq h1 hvf
              rw [hy', hv', hS, deld_eq_of_fixedFun hkv h1 h2]
            · have hvf' : v ∉ fixSet H ψ c' := hS ▸ hvf
              rw [ite_eq_right (fun h => hvf h.2), ite_eq_right (fun h => hvf' h.2)]
          · change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0) =
              if F ∩ H.comp v ⊆ treeComp H ϕ c' then
                (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then kv ϕ else 0) else 0
            rw [hfakv ϕ]
            by_cases hP : ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c'
            · rw [ite_eq_left hP, ite_eq_left hP]
            · rw [ite_eq_right hP, ite_eq_right hP, ite_self]
        · obtain ⟨hyc, hUv⟩ := hcompc c hc hcv
          obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := c)
            (fun ϕ => if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then (1 : ℂ) else 0) fun ϕ ψ h => by
              have hS := hfixS ϕ ψ fun x hx => h x (hUv x hx)
              have hvv := h v (hUv v (mem_comp_self H v))
              change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then (1 : ℂ) else 0) =
                (if ψ y = ψ v ∧ v ∈ fixSet H ψ c' then (1 : ℂ) else 0)
              rw [h y hyc, hvv, hS]
          have h := compCoef_smul_outside θ (hfa.2.2 c hc)
          convert h using 2 with ϕ
          rw [← hθ ϕ]
          change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0) =
            (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then (1 : ℂ) else 0) • fa ϕ
          split_ifs <;> simp
    refine (hred (fun ϕ => if ϕ y = ϕ v then k ϕ else 0) T hTR (fun ϕ hϕ => ?_)
      (fun ϕ _ => ?_)).trans ?_
    · by_contra hc
      apply hϕ
      change (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0) = 0
      exact ite_eq_right fun h => hc h.1
    · change (if ϕ y = ϕ v then fa ϕ else 0) =
        (if ϕ y = ϕ v then (if v ∈ fixSet H ϕ c' then 0 else fa ϕ) else 0) +
          (if ϕ y = ϕ v ∧ v ∈ fixSet H ϕ c' then fa ϕ else 0)
      by_cases h1 : ϕ y = ϕ v <;> by_cases h2 : v ∈ fixSet H ϕ c' <;>
        simp only [h1, h2, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    · have hkfix : FixedFun H v c' k := by
        refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_
        have hS := hfixD ϕ ψ h1
        have hTc : treeComp H ϕ c' = treeComp H ψ c' := congrArg Prod.fst h1
        change (if v ∈ fixSet H ϕ c' then 0 else fa ϕ) = (if v ∈ fixSet H ψ c' then 0 else fa ψ)
        rw [hS, hfakv ϕ, hfakv ψ, hTc, deld_eq_of_fixedFun hkv h1 h2]
      have hc := deld_cond (μ := μ) hc'v hkfix (fun ϕ => ϕ y = ϕ v) (8 / 2 ^ n) ?_
      · calc ∑ ϕ, μ ϕ * ‖(if ϕ y = ϕ v then k ϕ else 0)‖ ^ 2
            = ∑ ϕ, (if ϕ y = ϕ v then μ ϕ * ‖k ϕ‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun ϕ _ => ?_
              split_ifs <;> simp
          _ ≤ 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := hc
          _ ≤ 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϕ _ => ?_) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (hμ0 ϕ)
              change ‖(if v ∈ fixSet H ϕ c' then 0 else fa ϕ)‖ ^ 2 ≤ _
              split_ifs <;> simp
      · intro ϕ₀ hk0
        have hk0' : (if v ∈ fixSet H ϕ₀ c' then 0 else fa ϕ₀) ≠ 0 := hk0
        have hv' : v ∉ fixSet H ϕ₀ c' := fun h => hk0' (ite_eq_left h)
        have hfa0 : fa ϕ₀ ≠ 0 := fun h => hk0' (by rw [h, ite_self])
        have hF : F ∩ H.comp c' ⊆ treeComp H ϕ₀ c' := by
          rw [hcomp']
          by_contra hc''
          exact hfa0 (by rw [hfakv ϕ₀, ite_eq_right hc''])
        have h := lemma_4_3_coin_one hn hℓ2 hℓn hB H hm F ϕ₀ c' hF hvc' hv'
          (Or.inr (hnreach ϕ₀ c'))
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        simp only [eq_comm, hμdef]
  · -- no boundary vertex in the component of `v`: decompose there
    have hFv : Disjoint F (H.comp v) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    obtain ⟨fv, hdec, hfvR⟩ := deld_weldDecomp_rootFixed (ℓ := ℓ) (bdPts n ℓ) hv hFv hfa
    set A := (H.comp v).filter (fun w => w ≠ v ∧ ¬ H.graph.Adj v w) with hAdef
    set N' := (H.comp v).filter (fun w => ¬ (w ≠ v ∧ ¬ H.graph.Adj v w)) with hN'def
    have hvfixN : ∀ w ∈ N', ∀ ϕ, v ∈ fixSet H ϕ w := by
      intro w hw ϕ
      simp only [hN'def, Finset.mem_filter, not_and, not_not] at hw
      by_cases hwv : w = v
      · rw [hwv]
        exact hfixv ϕ
      · simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨w, mem_treeComp_self H ϕ w, (hw.2 hwv).symm⟩
    -- the fixed–fixed part
    set T : (Fin m → Pt n) → EuclideanSpace ℂ X :=
      fun ϕ => if ϕ y = ϕ v then ∑ w ∈ N', fv w ϕ else 0 with hTdef
    have hTterm : ∀ w ∈ N', RootFixed H F a
        (fun ϕ => (if ϕ y = ϕ v then (1 : ℂ) else 0) • fv w ϕ) := by
      intro w hw
      have hwv : w ∈ H.comp v := (Finset.mem_filter.1 hw).1
      obtain ⟨hR1, hR2, hR3⟩ := hfvR w hwv
      refine ⟨deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_, fun ϕ hϕ => hR2 ϕ
        (right_ne_zero_of_smul hϕ), fun c hc => ?_⟩
      · have hy' : ψ y = ϕ y := deld_eq_of_fixedData_eq h1 (hyfix ϕ)
        have hv' : ϕ v = ψ v := hagree ϕ ψ h2 v (mem_comp_self H v)
        simp only [hy', hv', deld_eq_of_fixedFun hR1 h1 h2]
      · by_cases hcv : c ∈ H.comp v
        · rw [deld_compCoef_congr (comp_eq_of_mem hcv), mem_compCoef_of_not_nonempty hne]
          refine ⟨fun u => if u = w then
            (fun ϕ => (if ϕ y = ϕ v then (1 : ℂ) else 0) • fv w ϕ) else fun _ => 0,
            fun u => ?_, fun ϕ => ?_⟩
          · by_cases huw : u = w
            · subst huw
              simp only [ite_true]
              refine deld_fixedFun_of_eq fun ϕ ψ h1 h2 => ?_
              have hy' : ϕ y = ψ y := by
                have := congrFun h2 y
                rw [hout, hout] at this
                exact Option.some.inj this
              have hv' : ψ v = ϕ v := deld_eq_of_fixedData_eq h1 (hvfixN u hw ϕ)
              simp only [hy', hv', deld_eq_of_fixedFun (hdec.2.1 u hwv) h1 h2]
            · simp only [huw, ite_false]
              exact FixedFun.zero H v u
          · rw [Finset.sum_eq_single w (fun u _ hu => by simp [hu]) (fun h => absurd hwv h)]
            simp
        · obtain ⟨θ, hθ⟩ := deld_fun_of_outside (H := H) (c := c)
            (fun ϕ => if ϕ y = ϕ v then (1 : ℂ) else 0) fun ϕ ψ h => by
              have hyc : y ∉ H.comp c := by
                intro h'
                have h3 := comp_eq_of_mem h'
                rw [comp_eq_of_mem hya] at h3
                exact hc (h3 ▸ mem_comp_self H c)
              have hvc : v ∉ H.comp c := fun h' => hcv (by
                rw [comp_eq_of_mem h']
                exact mem_comp_self H c)
              simp only [h y hyc, h v hvc]
          have h := compCoef_smul_outside θ (hR3 c hc)
          convert h using 2 with ϕ
          rw [← hθ ϕ]
    have hTR : RootFixed H F a T := by
      have hsum : T = ∑ w ∈ N', (fun ϕ => (if ϕ y = ϕ v then (1 : ℂ) else 0) • fv w ϕ) := by
        funext ϕ
        rw [Finset.sum_apply, hTdef]
        simp only
        split_ifs <;> simp
      rw [hsum]
      exact (deldRF H F a X).sum_mem fun w hw => hTterm w hw
    refine (hred (fun ϕ => if ϕ y = ϕ v then ∑ w ∈ A, fv w ϕ else 0) T hTR
      (fun ϕ hϕ => ?_) (fun ϕ hϕ => ?_)).trans ?_
    · by_contra hc
      exact hϕ (by simp [hTdef, hc])
    · change _ = (if ϕ y = ϕ v then ∑ w ∈ A, fv w ϕ else 0) +
        (if ϕ y = ϕ v then ∑ w ∈ N', fv w ϕ else 0)
      rw [hdec.1 ϕ hϕ, ← Finset.sum_filter_add_sum_filter_not (H.comp v)
        (fun w => w ≠ v ∧ ¬ H.graph.Adj v w)]
      by_cases hc : ϕ y = ϕ v
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, add_zero]
    · -- orthogonality of the free terms after multiplication by the collision indicator
      have hψ : ∀ w ∈ H.comp v, ∀ w' ∈ H.comp v, w ≠ w' →
          ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪(if ϕ y = ϕ v then fv w ϕ else 0),
            (if ϕ y = ϕ v then fv w' ϕ else 0)⟫_ℂ = 0 := by
        intro w hw w' hw' hww'
        have h1 := weldDecomp_orthogonal hdec hw hw' hww'
          (fun κ o => if o y = κ.2 v then (1 : ℂ) else 0)
        rw [← h1]
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        have h2 : (fixedData H ϕ v).2 v = some (ϕ v) := by simp [fixedData, hfixv ϕ]
        rw [hμdef]
        simp only [h2, hout, Option.some.injEq]
        split_ifs <;> simp
      have hpyth : ∀ s ⊆ H.comp v, ∑ ϕ, μ ϕ * ‖(if ϕ y = ϕ v then ∑ w ∈ s, fv w ϕ else 0)‖ ^ 2 =
          ∑ w ∈ s, ∑ ϕ, μ ϕ * ‖(if ϕ y = ϕ v then fv w ϕ else 0)‖ ^ 2 := by
        intro s hs
        have h1 := deld_norm_sq_weightMap hμ0
          (fun ϕ => if ϕ y = ϕ v then ∑ w ∈ s, fv w ϕ else 0)
        have h2 : weightMap μ X (fun ϕ => if ϕ y = ϕ v then ∑ w ∈ s, fv w ϕ else 0) =
            ∑ w ∈ s, weightMap μ X (fun ϕ => if ϕ y = ϕ v then fv w ϕ else 0) := by
          rw [← map_sum]
          congr 1
          funext ϕ
          rw [Finset.sum_apply]
          split_ifs <;> simp
        rw [h2, deld_norm_sq_sum_orth _ _ fun w hw w' hw' hww' => by
          rw [deld_inner_weightMap hμ0]
          exact hψ w (hs hw) w' (hs hw') hww'] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun w _ => deld_norm_sq_weightMap hμ0 _
      -- the decomposition is orthogonal
      have hpyth1 : ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 = ∑ w ∈ H.comp v, ∑ ϕ, μ ϕ * ‖fv w ϕ‖ ^ 2 := by
        have h1 := deld_norm_sq_weightMap hμ0 (fun ϕ => ∑ w ∈ H.comp v, fv w ϕ)
        have h2 : weightMap μ X (fun ϕ => ∑ w ∈ H.comp v, fv w ϕ) =
            ∑ w ∈ H.comp v, weightMap μ X (fv w) := by
          rw [← map_sum]
          congr 1
          funext ϕ
          rw [Finset.sum_apply]
        rw [h2, deld_norm_sq_sum_orth _ _ fun w hw w' hw' hww' => by
          rw [deld_inner_weightMap hμ0]
          have := weldDecomp_orthogonal hdec hw hw' hww' (fun _ _ => 1)
          simpa using this] at h1
        have h3 : weightMap μ X fa = weightMap μ X (fun ϕ => ∑ w ∈ H.comp v, fv w ϕ) :=
          deld_weightMap_congr hμ0 fun ϕ hϕ => hdec.1 ϕ hϕ
        rw [← deld_norm_sq_weightMap hμ0, h3, deld_norm_sq_weightMap hμ0, ← h1]
        exact Finset.sum_congr rfl fun w _ => deld_norm_sq_weightMap hμ0 _
      have hterm : ∀ w ∈ A, ∑ ϕ, μ ϕ * ‖(if ϕ y = ϕ v then fv w ϕ else 0)‖ ^ 2 ≤
          8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fv w ϕ‖ ^ 2 := by
        intro w hw
        simp only [hAdef, Finset.mem_filter] at hw
        obtain ⟨hwv, hwne, hwadj⟩ := hw
        have hc := deld_cond (μ := μ) hwv (hdec.2.1 w hwv) (fun ϕ => ϕ y = ϕ v) (8 / 2 ^ n)
          fun ϕ₀ h0 => by
            have hcw := hdec.2.2.1 w hwv hwne ϕ₀ h0
            have hv' := deld_not_mem_fixSet_of_crossesWeld hwne hwadj hcw
            have hcomp : H.comp w = H.comp v := comp_eq_of_mem hwv
            have hF : F ∩ H.comp w ⊆ treeComp H ϕ₀ w := by
              rw [hcomp, Finset.disjoint_iff_inter_eq_empty.1 hFv]
              exact Finset.empty_subset _
            have h := lemma_4_3_coin_one hn hℓ2 hℓn hB H hm F ϕ₀ w hF
              (hcomp ▸ mem_comp_self H v) hv' (Or.inr (hnreach ϕ₀ w))
            refine le_trans (le_of_eq ?_) h
            refine Finset.sum_congr rfl fun ϕ _ => ?_
            simp only [eq_comm, hμdef]
        refine le_trans (le_of_eq ?_) hc
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        split_ifs <;> simp
      rw [hpyth A (Finset.filter_subset _ _), hpyth1, Finset.mul_sum]
      calc ∑ w ∈ A, ∑ ϕ, μ ϕ * ‖(if ϕ y = ϕ v then fv w ϕ else 0)‖ ^ 2
          ≤ ∑ w ∈ A, 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fv w ϕ‖ ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ w ∈ H.comp v, 8 / 2 ^ n * ∑ ϕ, μ ϕ * ‖fv w ϕ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun ϕ _ =>
              mul_nonneg (hμ0 ϕ) (sq_nonneg _))

end CollOther

/-! ### Coefficients fixed at a vertex form a subspace -/

/-- Multiplying a coefficient fixed at `r` by a function of the location of `r`. -/
private theorem deld_rootFixed_smul_loc {k : ℕ} {G : AbsForest n k} {F : Finset (Fin k)} {r : Fin k}
    {X : Type} [Fintype X] {f : (Fin k → Pt n) → EuclideanSpace ℂ X}
    (hf : RootFixed G F r f) (θ : Pt n → ℂ) :
    RootFixed G F r (fun ϕ => θ (ϕ r) • f ϕ) := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨deld_fixedFun_smul_loc hf1
    (fun ϕ => treeComp_subset_fixSet _ _ _ (mem_treeComp_self _ _ _)) θ,
    fun ϕ hϕ => hf2 ϕ (right_ne_zero_of_smul hϕ), fun c hc => ?_⟩
  have hrc : r ∉ G.comp c := fun h => hc (comp_eq_of_mem h ▸ mem_comp_self G c)
  have h := compCoef_smul_outside (fun o => (o r).elim 0 θ) (hf3 c hc)
  convert h using 2 with ϕ
  simp [outside, hrc]

/-! ### Small facts about the boundary and the weld -/

/-- Weld points are region points off the boundary. -/
private theorem deld_weld_mem_mid (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {x : Pt n} (hx : x ∈ weldPts n) :
    x ∈ regionPts n ℓ \ bdPts n ℓ := by
  refine Finset.mem_sdiff.2 ⟨?_, fun h =>
    (Finset.mem_sdiff.1 ((del_isBdSet_bdPts hℓ2 hℓn).2 h)).2 hx⟩
  unfold weldPts colPts at hx
  unfold regionPts colPts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  obtain ⟨v, hv, hc⟩ := hx
  exact ⟨v, hv, by omega⟩

/-- Off the boundary, the missing mass of the leaf weight is the boundary mass. -/
private theorem deld_one_sub_sum_deldWt (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (α : Color)
    {P : Prop} (hP : ¬ P) {x : Pt n} (hx : x ∈ regionPts n ℓ \ bdPts n ℓ) :
    1 - ∑ z, deldWt ℓ α (bdPts n ℓ) P x z = ∑ z ∈ bdPts n ℓ, kappa ℓ α x z := by
  have h1 := sum_kappa_eq_one hn hℓ2 hℓn α (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
  have h2 : ∑ z, deldWt ℓ α (bdPts n ℓ) P x z =
      ∑ z ∈ Finset.univ.filter (fun z => z ∉ bdPts n ℓ), kappa ℓ α x z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold deldWt
    by_cases hz : z ∈ bdPts n ℓ <;> simp [hz, hP]
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ bdPts n ℓ)
    (kappa ℓ α x)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h3
  rw [h2]
  linarith

/-! ### The redecomposition of the non-root part in `H − y` -/

/-- **The non-root part of the Case-2 coefficient in `H − y`** (Codex's fix for zero-survival
placements). For `y ∉ F`, the part `g` of the split (it does not depend on `ϕ y`, lies in `S(H, F)`
and is `μ`-orthogonal to the functions of `W^fix_a`) gives `g⁻ = g(· ∪ {y ↦ z₀})` in `S(H − y, F⁻)`;
let `r` be the `ν`-orthogonal projection of `g⁻` onto the coefficients fixed at `a'` and
`G = g⁻ − r`. Then `G = g⁻` wherever the survival `∑_z w(ϕ a', z)` is positive (there `g⁻` is
`ν`-orthogonal to the functions fixed at `a'`, transferred from `H`), and (67) holds for `G`
(`deld_q67`). -/
private theorem deld_redecomp (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {m : ℕ} {X : Type}
    [Fintype X] (H : AbsForest n (m + 1)) (hm : 8 * (m + 1) * (bdPts n ℓ).card ≤ 2 ^ n)
    {a y : Fin (m + 1)} {a' : Fin m} {α : Color}
    (haa : y.succAbove a' = a) (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (F : Finset (Fin (m + 1))) (hyF : y ∉ F)
    {g : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ coefS H F X)
    (hgy : ∀ ϕ z, g (Function.update ϕ y z) = g ϕ)
    (horth : ∀ k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
      (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0)
    {cc : ℝ} (hcc : 0 < cc)
    (hμ : ∀ ϕ z, condDist ℓ H (bdPts n ℓ) F (Fin.insertNth y z ϕ) =
      cc * condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
        deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z) :
    ∃ G ∈ coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X,
      (∀ ϕ, 0 < condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ →
        0 < ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z →
        ∀ z, G ϕ = g (Fin.insertNth y z ϕ)) ∧
      ∑ ϕ, condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
          ((1 - ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z) +
            m * insKappaMax ℓ α (ϕ a')) * ‖G ϕ‖ ^ 2 ≤
        (12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n *
          ∑ ϕ, condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
            ‖G ϕ‖ ^ 2 := by
  set ν := condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) with hνdef
  set μ := condDist ℓ H (bdPts n ℓ) F with hμdef
  set p : (Fin m → Pt n) → ℝ := fun ϕ => ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z with hpdef
  have hν0 : ∀ ϕ, 0 ≤ ν ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hp0 : ∀ ϕ, 0 ≤ p ϕ := fun ϕ => Finset.sum_nonneg fun z _ => deldWt_nonneg _ _ _ _ _
  -- the transferred coefficient
  set z₀ : Pt n := ⟨0, Nat.pos_of_ne_zero (by simp [labelMax])⟩ with hz₀
  set g' : (Fin m → Pt n) → EuclideanSpace ℂ X := fun ϕ => g (Fin.insertNth y z₀ ϕ) with hg'def
  have hg'S : g' ∈ coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X :=
    deld_coefS_insertNth haa hay hyβ hy hyF hg z₀
  have hgins : ∀ ϕ z, g (Fin.insertNth y z ϕ) = g' ϕ := by
    intro ϕ z
    have h1 : (Fin.insertNth y z₀ ϕ : Fin (m + 1) → Pt n) =
        Function.update (Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) y z₀ := by
      funext v
      rcases Fin.eq_self_or_eq_succAbove y v with hv | ⟨v', rfl⟩
      · rw [hv]
        simp
      · simp [Fin.succAbove_ne y v']
    simp only [hg'def, h1, hgy]
  -- the projection onto the coefficients fixed at `a'`
  set RF := deldRF (AbsForest.dropLeaf H y hy) (dropLeafPat y F) a' X with hRF
  set V := RF.map (weightMap ν X) with hV
  obtain ⟨r, hrRF, hr⟩ : ∃ r ∈ RF, weightMap ν X r = V.starProjection (weightMap ν X g') :=
    Submodule.mem_map.1 (V.starProjection_apply_mem _)
  set G := g' - r with hGdef
  have hGorth : ∀ k ∈ RF, ∑ ϕ, ((ν ϕ : ℝ) : ℂ) * ⟪G ϕ, k ϕ⟫_ℂ = 0 := by
    intro k hk
    have hmem : weightMap ν X G ∈ Vᗮ := by
      rw [hGdef, map_sub, hr]
      exact Submodule.sub_starProjection_mem_orthogonal _
    have h0 := Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem hk) hmem
    rwa [deld_inner_weightMap hν0] at h0
  refine ⟨G, Submodule.sub_mem _ hg'S (RootFixed.mem_coefS hrRF), fun ϕ hν hp z => ?_, ?_⟩
  · -- `g'` is `p ν`-orthogonal to the coefficients fixed at `a'`
    have hgorth : ∀ k ∈ RF, ∑ ϕ, ((ν ϕ * p ϕ : ℝ) : ℂ) * ⟪g' ϕ, k ϕ⟫_ℂ = 0 := by
      intro k hk
      obtain ⟨hk1, hk2, -⟩ := hk
      have h1 := horth (fun ψ => k (fun v => ψ (y.succAbove v)))
        (deld_fixedFun_removeNth haa hay hyβ hy hk1)
        (fun ψ hψ => deld_bdry_removeNth haa hay hyβ hy hyF (hk2 _ hψ))
      rw [deld_sum_insertNth y] at h1
      have h2 : ∀ ϕ', ∑ z, ((μ (Fin.insertNth y z ϕ') : ℝ) : ℂ) *
          ⟪g (Fin.insertNth y z ϕ'), k (fun v => (Fin.insertNth y z ϕ' : Fin (m + 1) → Pt n)
            (y.succAbove v))⟫_ℂ = (cc : ℂ) * (((ν ϕ' * p ϕ' : ℝ) : ℂ) * ⟪g' ϕ', k ϕ'⟫_ℂ) := by
        intro ϕ'
        calc ∑ z, ((μ (Fin.insertNth y z ϕ') : ℝ) : ℂ) *
              ⟪g (Fin.insertNth y z ϕ'), k (fun v => (Fin.insertNth y z ϕ' : Fin (m + 1) → Pt n)
                (y.succAbove v))⟫_ℂ
            = ∑ z, ((cc * ν ϕ' * deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ' a') z : ℝ) : ℂ) *
                ⟪g' ϕ', k ϕ'⟫_ℂ := Finset.sum_congr rfl fun z _ => by
              simp only [Fin.insertNth_apply_succAbove, hμ, hgins]
          _ = (cc : ℂ) * (((ν ϕ' * p ϕ' : ℝ) : ℂ) * ⟪g' ϕ', k ϕ'⟫_ℂ) := by
              rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← mul_assoc, ← Complex.ofReal_mul]
              congr 2
              rw [hpdef]
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
      simp only [h2, ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hcc.ne')
    have hprf : (fun ϕ => ((p ϕ : ℝ) : ℂ) • r ϕ) ∈ RF :=
      deld_rootFixed_smul_loc hrRF (fun x => ((∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) x z : ℝ) : ℂ))
    have h3 := hGorth _ hprf
    have h4 := hgorth r hrRF
    have h5 : ∑ ϕ, ((ν ϕ * p ϕ * ‖r ϕ‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have e : ∀ ϕ, ((ν ϕ * p ϕ * ‖r ϕ‖ ^ 2 : ℝ) : ℂ) =
          ((ν ϕ * p ϕ : ℝ) : ℂ) * ⟪g' ϕ, r ϕ⟫_ℂ -
            ((ν ϕ : ℝ) : ℂ) * ⟪G ϕ, ((p ϕ : ℝ) : ℂ) • r ϕ⟫_ℂ := by
        intro ϕ
        rw [inner_smul_right, hGdef, Pi.sub_apply, inner_sub_left, deld_inner_self_eq]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun ϕ _ => e ϕ, Finset.sum_sub_distrib, h4]
      rw [sub_eq_zero]
      exact h3.symm
    have h6 : ∑ ϕ, ν ϕ * p ϕ * ‖r ϕ‖ ^ 2 = 0 := by exact_mod_cast h5
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun ϕ _ =>
      mul_nonneg (mul_nonneg (hν0 ϕ) (hp0 ϕ)) (sq_nonneg ‖r ϕ‖)).1 h6 ϕ (Finset.mem_univ ϕ)
    have hr0 : r ϕ = 0 := by
      have := mul_pos hν hp
      rcases mul_eq_zero.1 h7 with h | h
      · exact absurd h this.ne'
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    rw [hgins, hGdef, Pi.sub_apply, hr0, sub_zero]
  · -- (67) for `G`
    have hQ := deld_q67 hn hℓ2 hℓn (AbsForest.dropLeaf H y hy)
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ m))) hm)
      (dropLeafPat y F) a' (Submodule.sub_mem _ hg'S (RootFixed.mem_coefS hrRF))
      (fun k hk => hGorth k hk)
      (fun x => (1 - ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) x z) + m * insKappaMax ℓ α x)
      ((bdPts n ℓ).card + m * (4 * ℓ + 4)) (((bdPts n ℓ).card + m) * (4 / 2 ^ n))
      (fun x => add_nonneg (by linarith [deldWt_sum_le_one (ℓ := ℓ) α (bdPts n ℓ) (y ∈ F) x])
        (mul_nonneg (Nat.cast_nonneg _) (insKappaMax_nonneg _ _))) ?_ ?_
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
    · refine hQ.trans (le_of_eq ?_)
      congr 1
      field_simp
      ring
    · calc ∑ x ∈ regionPts n ℓ \ bdPts n ℓ,
            ((1 - ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) x z) + m * insKappaMax ℓ α x)
          = ∑ x ∈ regionPts n ℓ \ bdPts n ℓ,
              (∑ z ∈ bdPts n ℓ, kappa ℓ α x z + m * insKappaMax ℓ α x) :=
            Finset.sum_congr rfl fun x hx => by
              rw [deld_one_sub_sum_deldWt hn hℓ2 hℓn α hyF hx]
        _ ≤ ∑ x, (∑ z ∈ bdPts n ℓ, kappa ℓ α x z + m * insKappaMax ℓ α x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
              add_nonneg (Finset.sum_nonneg fun z _ => kappa_nonneg _ _ _)
                (mul_nonneg (Nat.cast_nonneg _) (insKappaMax_nonneg _ _))
        _ ≤ (bdPts n ℓ).card + m * (4 * ℓ + 4) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            gcongr
            · calc ∑ z ∈ bdPts n ℓ, ∑ x, kappa ℓ α x z = ∑ z ∈ bdPts n ℓ, ∑ x, kappa ℓ α z x :=
                    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
                      kappa_symm α x z
                _ ≤ ∑ _z ∈ bdPts n ℓ, (1 : ℝ) := Finset.sum_le_sum fun z _ => sum_kappa_le_one α z
                _ = (bdPts n ℓ).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            · exact sum_insKappaMax_le α
    · intro x hx
      have hk := insKappaMax_le_of_weld hn hℓ2 hℓn α hx
      rw [deld_one_sub_sum_deldWt hn hℓ2 hℓn α hyF (deld_weld_mem_mid hℓ2 hℓn hx)]
      calc ∑ z ∈ bdPts n ℓ, kappa ℓ α x z + m * insKappaMax ℓ α x
          ≤ ∑ _z ∈ bdPts n ℓ, insKappaMax ℓ α x + m * insKappaMax ℓ α x :=
            add_le_add_left (Finset.sum_le_sum fun z _ => kappa_le_insKappaMax α x z) _
        _ = ((bdPts n ℓ).card + m) * insKappaMax ℓ α x := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ((bdPts n ℓ).card + m) * (4 / 2 ^ n) :=
            mul_le_mul_of_nonneg_left hk (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ### The size of the boundary (copied from INS / Codex's review probe) -/

/-- The number of points in one column. -/
private theorem deld_column_card (hn : 2 ≤ n) {c : ℕ} (hc : 0 < c) (hcn : c ≤ 2 * n + 1) :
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
private theorem deld_col_insert_card (c : ℕ) (S : Finset ℕ) (hc : c ∉ S) :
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
private theorem deld_card_bdPts (hn : 16 ≤ n) (hl : 2 ≤ ℓ) (hu : ℓ ≤ n - 4) :
    (bdPts n ℓ).card = 9 * 2 ^ (n - ℓ - 1) := by
  unfold bdPts
  rw [deld_col_insert_card _ _ (by simp; omega), deld_col_insert_card _ _ (by simp; omega),
    deld_col_insert_card _ _ (by simp)]
  rw [deld_column_card (by omega) (by omega) (by omega),
    deld_column_card (by omega) (by omega) (by omega),
    deld_column_card (by omega) (by omega) (by omega),
    deld_column_card (by omega) (by omega) (by omega)]
  rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
    min_eq_right (by omega)]
  have h1 : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  have h2 : 2 ^ (2 * n + 1 - (n + ℓ)) = 2 ^ (n - ℓ) * 2 := by
    rw [show 2 * n + 1 - (n + ℓ) = (n - ℓ) + 1 by omega, pow_succ]
  rw [show 2 * n + 1 - (n + ℓ + 1) = n - ℓ by omega, h2, h1]
  omega

/-- **The arithmetic of the Case-2 core estimate**: with `δ = (12|V_bd| + m(32ℓ + 36))/N` and
`m + 1 ≤ 2(t + 1)`, `4δ + 32m/N ≤ 2000 η_t²`, and `δ ≤ 1/2` once `2000 η_t² < 1`. -/
private theorem deld_arith (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t m : ℕ}
    (hm : m + 1 ≤ 2 * (t + 1)) :
    4 * ((12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n) + m * (32 / 2 ^ n) ≤
      2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) ∧
    (2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) < 1 →
      (12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n ≤ 1 / 2) := by
  have hp : (2 : ℝ) ^ n = 2 ^ (n - ℓ - 1) * 2 ^ ℓ * 2 := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hB : ((bdPts n ℓ).card : ℝ) = 9 * 2 ^ (n - ℓ - 1) := by
    rw [deld_card_bdPts hn hℓ2 hℓn]
    push_cast
    ring
  have hm' : (m : ℝ) + 1 ≤ 2 * (t + 1) := by exact_mod_cast hm
  have hℓ' : (ℓ : ℝ) + 4 ≤ n := by exact_mod_cast (show ℓ + 4 ≤ n by omega)
  have hA : (0 : ℝ) < 2 ^ (n - ℓ - 1) := by positivity
  have hL : (0 : ℝ) < 2 ^ ℓ := by positivity
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hD : (0 : ℝ) < 2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ := by positivity
  have hE : 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n =
      (2 * 2 ^ (n - ℓ - 1) + n * (t + 1)) / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
    rw [hp]
    field_simp
  have hδ : (12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n =
      (108 * 2 ^ (n - ℓ - 1) + m * (32 * ℓ + 36)) / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
    rw [hB, hp]
    ring
  have hm32 : (m : ℝ) * (32 / 2 ^ n) = 32 * m / (2 * 2 ^ (n - ℓ - 1) * 2 ^ ℓ) := by
    rw [hp]
    field_simp
  have h1 : (m : ℝ) ≤ 2 * t + 1 := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmℓ : (m : ℝ) * (128 * ℓ + 176) ≤ 256 * n * (t + 1) := by
    have h2 : (128 : ℝ) * ℓ + 176 ≤ 128 * n := by linarith
    calc (m : ℝ) * (128 * ℓ + 176) ≤ (2 * t + 1) * (128 * n) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 256 * n * (t + 1) := by nlinarith
  have hmℓ' : (m : ℝ) * (32 * ℓ + 36) ≤ 64 * n * (t + 1) := by
    have h2 : (32 : ℝ) * ℓ + 36 ≤ 32 * n := by linarith
    calc (m : ℝ) * (32 * ℓ + 36) ≤ (2 * t + 1) * (32 * n) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 64 * n * (t + 1) := by nlinarith
  rw [hE, hδ, hm32]
  constructor
  · rw [mul_div_assoc', ← add_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hD.le
    nlinarith
  · intro h
    rw [mul_div_assoc', div_lt_one hD] at h
    rw [div_le_iff₀ hD]
    nlinarith

/-! ### The part of the coefficient off the root's fixed data -/

/-- **The `g`-part of the Case-2 coefficient**: the averaged non-root part
`Γ(ϕ) = ∑_{z ∉ ϕ(U⁻)} w(ϕ a', z) g(ϕ ∪ {y ↦ z})` is within `2δ ∑ ν ∑_z w ‖g‖²` (squared) of a good
coefficient of `H − y`. For `y ∈ F`, `g` vanishes on the support and `G = 0`; for `y ∉ F`, `G` is
given by `deld_redecomp`, and `Γ − G = −(1 − ∑_{z ∉ ϕ(U⁻)} w) G` on the support. -/
private theorem deld_gpart (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {m : ℕ} {X : Type}
    [Fintype X] (H : AbsForest n (m + 1)) (hm : 8 * (m + 1) * (bdPts n ℓ).card ≤ 2 ^ n)
    {a y : Fin (m + 1)} {a' : Fin m} {α : Color}
    (haa : y.succAbove a' = a) (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (F : Finset (Fin (m + 1)))
    {g : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ coefS H F X)
    (hyF1 : y ∈ F → ∀ ϕ, 0 < condDist ℓ H (bdPts n ℓ) F ϕ → g ϕ = 0)
    (hyF2 : y ∉ F → ∀ ϕ z, g (Function.update ϕ y z) = g ϕ)
    (horth : ∀ k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X, FixedFun H a a k →
      (∀ ϕ, k ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ a) →
      ∑ ϕ, ((condDist ℓ H (bdPts n ℓ) F ϕ : ℝ) : ℂ) * ⟪g ϕ, k ϕ⟫_ℂ = 0)
    {cc : ℝ} (hcc : 0 < cc)
    (hμ : ∀ ϕ z, condDist ℓ H (bdPts n ℓ) F (Fin.insertNth y z ϕ) =
      cc * condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
        deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z)
    (hδ : (12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n ≤ 1 / 2) :
    ∃ G ∈ coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X,
      ∑ ϕ, (if Function.Injective ϕ then
        condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
          ‖(∑ z, if ∃ u, ϕ u = z then 0 else
            ((deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)) -
            G ϕ‖ ^ 2 else 0) ≤
        2 * ((12 * (bdPts n ℓ).card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n) *
          ∑ ϕ, condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
            ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2 := by
  set B := bdPts n ℓ with hBdef
  set ν := condDist ℓ (AbsForest.dropLeaf H y hy) B (dropLeafPat y F) with hνdef
  set w : (Fin m → Pt n) → Pt n → ℝ := fun ϕ z => deldWt ℓ α B (y ∈ F) (ϕ a') z with hwdef
  set δ := (12 * B.card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n with hδdef
  have hν0 : ∀ ϕ, 0 ≤ ν ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hw0 : ∀ ϕ z, 0 ≤ w ϕ z := fun ϕ z => deldWt_nonneg _ _ _ _ _
  have hw1 : ∀ ϕ, ∑ z, w ϕ z ≤ 1 := fun ϕ => deldWt_sum_le_one _ _ _ _
  have hδ0 : 0 ≤ δ := by positivity
  have hSg0 : 0 ≤ ∑ ϕ, ν ϕ * ∑ z, w ϕ z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2 :=
    Finset.sum_nonneg fun ϕ _ => mul_nonneg (hν0 ϕ)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hw0 ϕ z) (sq_nonneg _))
  -- `μ(ϕ ∪ {y ↦ z}) > 0` on the support of `ν w`
  have hpos : ∀ ϕ z, 0 < ν ϕ → w ϕ z ≠ 0 →
      0 < condDist ℓ H B F (Fin.insertNth y z ϕ) := by
    intro ϕ z hν hw
    rw [hμ]
    exact mul_pos (mul_pos hcc hν) (lt_of_le_of_ne (hw0 ϕ z) (Ne.symm hw))
  by_cases hyF : y ∈ F
  · refine ⟨0, Submodule.zero_mem _, le_trans (le_of_eq ?_) (mul_nonneg (by positivity) hSg0)⟩
    refine Finset.sum_eq_zero fun ϕ _ => ?_
    split_ifs with hinj
    · rcases (hν0 ϕ).lt_or_eq with hν | hν
      · have h0 : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) •
            g (Fin.insertNth y z ϕ)) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          split_ifs
          · rfl
          · by_cases hw : w ϕ z = 0
            · rw [hw, Complex.ofReal_zero, zero_smul]
            · rw [hyF1 hyF _ (hpos ϕ z hν hw), smul_zero]
        rw [h0, Pi.zero_apply, sub_zero, norm_zero]
        ring
      · rw [← hν, zero_mul]
    · rfl
  -- `y ∉ F`
  obtain ⟨G, hGS, hGeq, hGQ⟩ := deld_redecomp hn hℓ2 hℓn H hm haa hay hyβ hy F hyF hg
    (hyF2 hyF) horth hcc hμ
  refine ⟨G, hGS, ?_⟩
  set Qv : (Fin m → Pt n) → ℝ :=
    fun ϕ => (1 - ∑ z, w ϕ z) + m * insKappaMax ℓ α (ϕ a') with hQv
  have hQv1 : ∀ ϕ, 1 - ∑ z, w ϕ z ≤ Qv ϕ := fun ϕ =>
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (insKappaMax_nonneg _ _))
  -- the collision weight
  have hcoll : ∀ ϕ : Fin m → Pt n, (∑ z, if ∃ u, ϕ u = z then w ϕ z else 0) ≤
      m * insKappaMax ℓ α (ϕ a') := by
    intro ϕ
    have h1 : (∑ z, if ∃ u, ϕ u = z then w ϕ z else 0) =
        ∑ z ∈ Finset.univ.image ϕ, w ϕ z := by
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp
    rw [h1]
    calc ∑ z ∈ Finset.univ.image ϕ, w ϕ z ≤ ∑ u, w ϕ (ϕ u) :=
          Finset.sum_image_le_of_nonneg fun z _ => hw0 ϕ z
      _ ≤ ∑ _u : Fin m, insKappaMax ℓ α (ϕ a') :=
          Finset.sum_le_sum fun u _ =>
            (deldWt_le_kappa _ _ _ _ _).trans (kappa_le_insKappaMax _ _ _)
      _ = m * insKappaMax ℓ α (ϕ a') := by simp
  -- pointwise bound
  have hpt : ∀ ϕ : Fin m → Pt n, 0 < ν ϕ →
      ‖(∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)) -
        G ϕ‖ ^ 2 ≤ Qv ϕ * ‖G ϕ‖ ^ 2 := by
    intro ϕ hν
    set s := ∑ z, if ∃ u, ϕ u = z then 0 else w ϕ z with hs
    have hsplit : (∑ z, w ϕ z) = s + ∑ z, if ∃ u, ϕ u = z then w ϕ z else 0 := by
      rw [hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hw0]
    have hc0 : 0 ≤ ∑ z, (if ∃ u, ϕ u = z then w ϕ z else 0) :=
      Finset.sum_nonneg fun z _ => by split_ifs <;> simp [hw0]
    have hs1 : s ≤ 1 := by linarith [hw1 ϕ]
    have hsQ : 1 - s ≤ Qv ϕ := by
      have := hcoll ϕ
      simp only [hQv]
      linarith
    by_cases hp : 0 < ∑ z, w ϕ z
    · have hG : ∀ z, g (Fin.insertNth y z ϕ) = G ϕ := fun z => (hGeq ϕ hν hp z).symm
      have hΓ : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) •
          g (Fin.insertNth y z ϕ)) = ((s : ℝ) : ℂ) • G ϕ := by
        rw [hs, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hG z]
        split_ifs <;> simp
      rw [hΓ]
      have h2 : ((s : ℝ) : ℂ) • G ϕ - G ϕ = ((s - 1 : ℝ) : ℂ) • G ϕ := by
        rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      rw [h2, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    · have hp0 : ∑ z, w ϕ z = 0 := le_antisymm (not_lt.1 hp)
        (Finset.sum_nonneg fun z _ => hw0 ϕ z)
      have hwz : ∀ z, w ϕ z = 0 := fun z =>
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hw0 ϕ z).1 hp0 z (Finset.mem_univ z)
      have hΓ : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) •
          g (Fin.insertNth y z ϕ)) = 0 :=
        Finset.sum_eq_zero fun z _ => by simp [hwz z]
      rw [hΓ, zero_sub, norm_neg]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      have := hQv1 ϕ
      linarith
  -- the weighted bound for `G`
  have hGnorm : ∑ ϕ, ν ϕ * ‖G ϕ‖ ^ 2 ≤
      2 * ∑ ϕ, ν ϕ * ∑ z, w ϕ z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2 := by
    have hpw : ∀ ϕ : Fin m → Pt n, ν ϕ * ‖G ϕ‖ ^ 2 ≤
        ν ϕ * ∑ z, w ϕ z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2 + ν ϕ * Qv ϕ * ‖G ϕ‖ ^ 2 := by
      intro ϕ
      rcases (hν0 ϕ).lt_or_eq with hν | hν
      · by_cases hp : 0 < ∑ z, w ϕ z
        · have hG : ∀ z, g (Fin.insertNth y z ϕ) = G ϕ := fun z => (hGeq ϕ hν hp z).symm
          simp only [hG]
          rw [← Finset.sum_mul]
          have := hQv1 ϕ
          have h0 := mul_nonneg (hν0 ϕ) (sq_nonneg ‖G ϕ‖)
          nlinarith
        · have hp0 : ∑ z, w ϕ z = 0 := le_antisymm (not_lt.1 hp)
            (Finset.sum_nonneg fun z _ => hw0 ϕ z)
          have := hQv1 ϕ
          rw [hp0] at this
          have h0 : 0 ≤ ν ϕ * ∑ z, w ϕ z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2 :=
            mul_nonneg (hν0 ϕ) (Finset.sum_nonneg fun z _ => mul_nonneg (hw0 ϕ z) (sq_nonneg _))
          have h1 := mul_nonneg (hν0 ϕ) (sq_nonneg ‖G ϕ‖)
          nlinarith
      · rw [← hν]
        simp
    have h1 := Finset.sum_le_sum fun ϕ (_ : ϕ ∈ Finset.univ) => hpw ϕ
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ ϕ, ν ϕ * Qv ϕ * ‖G ϕ‖ ^ 2 ≤ δ * ∑ ϕ, ν ϕ * ‖G ϕ‖ ^ 2 := hGQ
    nlinarith
  calc _ ≤ ∑ ϕ, ν ϕ * Qv ϕ * ‖G ϕ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ϕ _ => ?_
        split_ifs
        · rcases (hν0 ϕ).lt_or_eq with hν | hν
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hpt ϕ hν) (hν0 ϕ)
          · rw [← hν]
            simp
        · rcases (hν0 ϕ).lt_or_eq with hν | hν
          · refine mul_nonneg (mul_nonneg (hν0 ϕ) ?_) (sq_nonneg _)
            have h1 := hQv1 ϕ
            have h2 := hw1 ϕ
            linarith
          · rw [← hν]
            simp
    _ ≤ δ * ∑ ϕ, ν ϕ * ‖G ϕ‖ ^ 2 := hGQ
    _ ≤ δ * (2 * ∑ ϕ, ν ϕ * ∑ z, w ϕ z * ‖g (Fin.insertNth y z ϕ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hGnorm hδ0
    _ = _ := by ring

/-- The final combination of the bounds of the core estimate. -/
private theorem deld_combine {A C δ Sg Sf K d m' : ℝ} (hA : A ≤ 2 * δ * Sg)
    (hC : C ≤ m' * (16 / d * Sf)) (hg : Sg ≤ Sf) (hδ : 0 ≤ δ) (hK : 4 * δ + m' * (32 / d) ≤ K)
    (hSf : 0 ≤ Sf) : 2 * A + 2 * C ≤ K * Sf := by
  have h1 : 2 * δ * Sg ≤ 2 * δ * Sf := mul_le_mul_of_nonneg_left hg (by positivity)
  have h2 : m' * (16 / d * Sf) = m' * (32 / d) * Sf / 2 := by ring
  have h3 := mul_le_mul_of_nonneg_right hK hSf
  nlinarith

/-! ### The core estimate and the target -/

/-- **The Case-2 core estimate in the coordinates of `H − y`**: with
`μ(ϕ ∪ {y ↦ z}) = c ν(ϕ) w(ϕ a', z)` (`c > 0`), there is a good coefficient `hh` of `H − y` with
`∑_{ϕ inj} ν ‖∑_{z ∉ ϕ(U⁻)} w f(ϕ ∪ {y ↦ z}) − hh‖² ≤ 2000 η_t² ∑ ν ∑_z w ‖f(ϕ ∪ {y ↦ z})‖²`.
Proof: trivial with `hh = 0` if `2000 η_t² ≥ 1` (Cauchy–Schwarz, `∑_z w ≤ 1`); otherwise split
`f = f_a + g` (`deld_split`), take `hh = ∑_z w f_a(ϕ ∪ {y ↦ z}) + G` (`deld_avg_mem_coefS`,
`deld_gpart`); the error is `(Γ − G) − C` with the collision part
`C(ϕ) = ∑_{z ∈ ϕ(U⁻)} w f_a(ϕ ∪ {y ↦ z})`, bounded vertex by vertex (`deld_coll_same`,
`deld_coll_other`). -/
private theorem deld_core (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n) {m : ℕ} (H : AbsForest n (m + 1))
    (hH : H.records ≤ t + 1) {a y : Fin (m + 1)} {a' : Fin m} {α : Color}
    (haa : y.succAbove a' = a) (hay : H.nb a α = some y) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (F : Finset (Fin (m + 1)))
    {X : Type} [Fintype X] {f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ coefS H F X)
    (hmin : weightMap (condDist ℓ H (bdPts n ℓ) F) X f ∈
      (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n (m + 1) X).toLinearMap)ᗮ)
    {cc : ℝ} (hcc : 0 < cc)
    (hμ : ∀ ϕ z, condDist ℓ H (bdPts n ℓ) F (Fin.insertNth y z ϕ) =
      cc * condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
        deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z) :
    ∃ hh ∈ coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X,
      ∑ ϕ, (if Function.Injective ϕ then
        condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
          ‖(∑ z, if ∃ u, ϕ u = z then 0 else
            ((deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) -
            hh ϕ‖ ^ 2 else 0) ≤
        2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
          ∑ ϕ, condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
            ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z * ‖f (Fin.insertNth y z ϕ)‖ ^ 2 := by
  set B := bdPts n ℓ with hBdef
  set ν := condDist ℓ (AbsForest.dropLeaf H y hy) B (dropLeafPat y F) with hνdef
  set μ := condDist ℓ H B F with hμdef
  set w : (Fin m → Pt n) → Pt n → ℝ := fun ϕ z => deldWt ℓ α B (y ∈ F) (ϕ a') z with hwdef
  set E := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n with hEdef
  set Sig : ((Fin (m + 1) → Pt n) → EuclideanSpace ℂ X) → ℝ :=
    fun k => ∑ ϕ, ν ϕ * ∑ z, w ϕ z * ‖k (Fin.insertNth y z ϕ)‖ ^ 2 with hSigdef
  have hν0 : ∀ ϕ, 0 ≤ ν ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hμ0 : ∀ ϕ, 0 ≤ μ ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hw0 : ∀ ϕ z, 0 ≤ w ϕ z := fun ϕ z => deldWt_nonneg _ _ _ _ _
  have hw1 : ∀ ϕ, ∑ z, w ϕ z ≤ 1 := fun ϕ => deldWt_sum_le_one _ _ _ _
  have hSig0 : ∀ k, 0 ≤ Sig k := fun k => Finset.sum_nonneg fun ϕ _ => mul_nonneg (hν0 ϕ)
    (Finset.sum_nonneg fun z _ => mul_nonneg (hw0 ϕ z) (sq_nonneg _))
  have hSig : ∀ k, ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 = cc * Sig k := by
    intro k
    have h := deld_norm_sq_weightMap_insertNth (X := X) y a' hμ0
      (fun x z => deldWt ℓ α B (y ∈ F) x z) hμ k
    rw [deld_norm_sq_weightMap hμ0] at h
    exact h
  have hpos : ∀ ϕ z, 0 < ν ϕ → w ϕ z ≠ 0 → 0 < μ (Fin.insertNth y z ϕ) := by
    intro ϕ z hν hw
    rw [hμ]
    exact mul_pos (mul_pos hcc hν) (lt_of_le_of_ne (hw0 ϕ z) (Ne.symm hw))
  have hmrec : m + 1 ≤ 2 * (t + 1) := H.card_le_two_mul_records.trans (by omega)
  have hm8 : 8 * (m + 1) * B.card ≤ 2 ^ n :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) h16
  obtain ⟨harith1, harith2⟩ := deld_arith hn hℓ2 hℓn hmrec
  -- the trivial bound
  have htriv : ∀ k : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X,
      ∑ ϕ, (if Function.Injective ϕ then ν ϕ * ‖(∑ z, if ∃ u, ϕ u = z then 0 else
        ((w ϕ z : ℝ) : ℂ) • k (Fin.insertNth y z ϕ))‖ ^ 2 else 0) ≤ Sig k := by
    intro k
    refine Finset.sum_le_sum fun ϕ _ => ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (hν0 ϕ)
      have hcs : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • k (Fin.insertNth y z ϕ)) =
          ∑ z, (((if ∃ u, ϕ u = z then 0 else w ϕ z : ℝ)) : ℂ) • k (Fin.insertNth y z ϕ) :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      rw [hcs]
      have hc0 : ∀ z, 0 ≤ (if ∃ u, ϕ u = z then 0 else w ϕ z) := fun z => by
        split_ifs <;> simp [hw0]
      refine (deld_norm_sq_sum_smul_le _ _ hc0 _).trans ?_
      have h1 : (∑ z, if ∃ u, ϕ u = z then 0 else w ϕ z) ≤ 1 :=
        (Finset.sum_le_sum fun z _ => by split_ifs <;> simp [hw0]).trans (hw1 ϕ)
      have h2 : ∑ z, (if ∃ u, ϕ u = z then 0 else w ϕ z) * ‖k (Fin.insertNth y z ϕ)‖ ^ 2 ≤
          ∑ z, w ϕ z * ‖k (Fin.insertNth y z ϕ)‖ ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
          (by split_ifs <;> simp [hw0]) (sq_nonneg _)
      have h3 : 0 ≤ ∑ z, (if ∃ u, ϕ u = z then 0 else w ϕ z) * ‖k (Fin.insertNth y z ϕ)‖ ^ 2 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hc0 z) (sq_nonneg _)
      nlinarith
    · exact mul_nonneg (hν0 ϕ) (Finset.sum_nonneg fun z _ => mul_nonneg (hw0 ϕ z) (sq_nonneg _))
  by_cases hE1 : 1 ≤ 2000 * E
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    simp only [Pi.zero_apply, sub_zero]
    exact (htriv f).trans (le_mul_of_one_le_left (hSig0 f) hE1)
  push Not at hE1
  have hδ := harith2 hE1
  have hBw : ∀ x ∈ B, x ∉ weldPts n := fun x hx hw =>
    (Finset.mem_sdiff.1 ((del_isBdSet_bdPts hℓ2 hℓn).2 hx)).2 hw
  obtain ⟨fa, g, hfa, hgS, hsplit, hnorm, horth, hyF1, hyF2⟩ :=
    deld_split (ℓ := ℓ) H hay hyβ B hBw F hf
  obtain ⟨G, hGS, hGb⟩ :=
    deld_gpart hn hℓ2 hℓn H hm8 haa hay hyβ hy F hgS hyF1 hyF2 horth hcc hμ hδ
  have hA := deld_avg_mem_coefS (X := X) haa hay hyβ hy hfa
    (fun x z => deldWt ℓ α B (y ∈ F) x z)
  refine ⟨_ + G, Submodule.add_mem _ hA hGS, ?_⟩
  -- norms of the parts
  have hfa0 : 0 ≤ ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 :=
    Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ0 ϕ) (sq_nonneg _)
  have hg0 : 0 ≤ ∑ ϕ, μ ϕ * ‖g ϕ‖ ^ 2 :=
    Finset.sum_nonneg fun ϕ _ => mul_nonneg (hμ0 ϕ) (sq_nonneg _)
  have hfa_le : ∑ ϕ, μ ϕ * ‖fa ϕ‖ ^ 2 ≤ ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := by linarith
  have hg_le : Sig g ≤ Sig f := by
    have h1 : cc * Sig g ≤ cc * Sig f := by
      rw [← hSig, ← hSig]
      linarith
    exact le_of_mul_le_mul_left h1 hcc
  -- the collisions, vertex by vertex
  have hadj : H.graph.Adj a y :=
    ⟨fun h => H.nb_irrefl a α (h ▸ hay), Or.inl ⟨α, hay⟩⟩
  have hcollv : ∀ v : Fin m, ∑ ϕ, ν ϕ * (w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) ≤
      16 / 2 ^ n * Sig f := by
    intro v
    have hyv : y.succAbove v ≠ y := Fin.succAbove_ne y v
    have hcoll : ∑ ψ, (if ψ y = ψ (y.succAbove v) then μ ψ * ‖fa ψ‖ ^ 2 else 0) ≤
        16 / 2 ^ n * ∑ ψ, μ ψ * ‖f ψ‖ ^ 2 := by
      by_cases hv : y.succAbove v ∈ H.comp a
      · refine (deld_coll_same hn hℓ2 hℓn H hm8 F hadj hmin hfa hsplit horth hv hyv).trans ?_
        have h8 : (8 : ℝ) / 2 ^ n ≤ 16 / 2 ^ n :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        calc 8 / 2 ^ n * ∑ ψ, μ ψ * ‖fa ψ‖ ^ 2 ≤ 16 / 2 ^ n * ∑ ψ, μ ψ * ‖fa ψ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h8 hfa0
          _ ≤ 16 / 2 ^ n * ∑ ψ, μ ψ * ‖f ψ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hfa_le (by positivity)
      · exact deld_coll_other hn hℓ2 hℓn H hm8 F hadj hf hmin hfa hsplit horth hfa_le hv
    have h1 : ∑ ψ, (if ψ y = ψ (y.succAbove v) then μ ψ * ‖fa ψ‖ ^ 2 else 0) =
        cc * ∑ ϕ, ν ϕ * (w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) := by
      rw [deld_sum_coin y v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [hμ]
      ring
    rw [h1, hSig] at hcoll
    have h2 : cc * ∑ ϕ, ν ϕ * (w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) ≤
        cc * (16 / 2 ^ n * Sig f) := by linarith
    exact le_of_mul_le_mul_left h2 hcc
  -- the pointwise decomposition of the error
  have hpt : ∀ ϕ : Fin m → Pt n,
      (if Function.Injective ϕ then ν ϕ * ‖(∑ z, if ∃ u, ϕ u = z then 0 else
        ((w ϕ z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) -
        ((fun ϕ => ∑ z, ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) + G) ϕ‖ ^ 2 else 0) ≤
      2 * (if Function.Injective ϕ then ν ϕ * ‖(∑ z, if ∃ u, ϕ u = z then 0 else
        ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)) - G ϕ‖ ^ 2 else 0) +
      2 * (ν ϕ * ∑ v, w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) := by
    intro ϕ
    have hR0 : 0 ≤ ν ϕ * ∑ v, w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2 :=
      mul_nonneg (hν0 ϕ) (Finset.sum_nonneg fun v _ => mul_nonneg (hw0 _ _) (sq_nonneg _))
    split_ifs with hinj
    swap
    · linarith
    rcases (hν0 ϕ).lt_or_eq with hν | hν
    swap
    · rw [← hν]
      simp
    set Γ := ∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)
      with hΓ
    set C := ∑ z, if ∃ u, ϕ u = z then ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ) else 0
      with hC
    have hf' : ∀ z, ((w ϕ z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ) =
        ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ) +
          ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ) := by
      intro z
      by_cases hw : w ϕ z = 0
      · simp [hw]
      · rw [hsplit _ (hpos ϕ z hν hw), smul_add]
    have e1 : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) =
        (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) + Γ := by
      rw [hΓ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · simp
      · exact hf' z
    have e2 : (∑ z, ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) =
        (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) + C := by
      rw [hC, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    have e3 : (∑ z, if ∃ u, ϕ u = z then 0 else ((w ϕ z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) -
        ((fun ϕ => ∑ z, ((w ϕ z : ℝ) : ℂ) • fa (Fin.insertNth y z ϕ)) + G) ϕ =
        (Γ - G ϕ) + -C := by
      rw [Pi.add_apply, e1, e2]
      abel
    -- the collision part
    have hCb : ‖C‖ ^ 2 ≤ ∑ v, w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2 := by
      have hC' : C = ∑ z, (((if ∃ u, ϕ u = z then w ϕ z else 0 : ℝ)) : ℂ) •
          fa (Fin.insertNth y z ϕ) := by
        rw [hC]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
      have hc0 : ∀ z, 0 ≤ (if ∃ u, ϕ u = z then w ϕ z else 0) := fun z => by
        split_ifs <;> simp [hw0]
      rw [hC']
      refine (deld_norm_sq_sum_smul_le _ _ hc0 _).trans ?_
      have h1 : (∑ z, if ∃ u, ϕ u = z then w ϕ z else 0) ≤ 1 :=
        (Finset.sum_le_sum fun z _ => by split_ifs <;> simp [hw0]).trans (hw1 ϕ)
      have h2 : ∑ z, (if ∃ u, ϕ u = z then w ϕ z else 0) * ‖fa (Fin.insertNth y z ϕ)‖ ^ 2 =
          ∑ v, w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2 := by
        have h3 : ∀ z, (if ∃ u, ϕ u = z then w ϕ z else 0) * ‖fa (Fin.insertNth y z ϕ)‖ ^ 2 =
            if z ∈ Finset.univ.image ϕ then w ϕ z * ‖fa (Fin.insertNth y z ϕ)‖ ^ 2 else 0 := by
          intro z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          split_ifs <;> simp
        simp only [h3]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_image fun u _ v _ h => hinj h]
      have h4 : 0 ≤ ∑ z, (if ∃ u, ϕ u = z then w ϕ z else 0) * ‖fa (Fin.insertNth y z ϕ)‖ ^ 2 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hc0 z) (sq_nonneg _)
      rw [← h2]
      nlinarith
    rw [e3]
    have h5 := deld_norm_sq_add_le (Γ - G ϕ) (-C)
    rw [norm_neg] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (hν0 ϕ)
    have h7 := mul_le_mul_of_nonneg_left hCb (hν0 ϕ)
    nlinarith
  have hC' : ∑ v, ∑ ϕ, ν ϕ * (w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) ≤
      m * (16 / 2 ^ n * Sig f) := by
    calc _ ≤ ∑ _v : Fin m, 16 / 2 ^ n * Sig f := Finset.sum_le_sum fun v _ => hcollv v
      _ = m * (16 / 2 ^ n * Sig f) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ ϕ, (2 * (if Function.Injective ϕ then ν ϕ * ‖(∑ z, if ∃ u, ϕ u = z then 0 else
        ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)) - G ϕ‖ ^ 2 else 0) +
        2 * (ν ϕ * ∑ v, w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2)) =
      2 * (∑ ϕ, if Function.Injective ϕ then ν ϕ * ‖(∑ z, if ∃ u, ϕ u = z then 0 else
        ((w ϕ z : ℝ) : ℂ) • g (Fin.insertNth y z ϕ)) - G ϕ‖ ^ 2 else 0) +
        2 * ∑ v, ∑ ϕ, ν ϕ * (w ϕ (ϕ v) * ‖fa (Fin.insertNth y (ϕ v) ϕ)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hδ0 : (0 : ℝ) ≤ (12 * B.card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (by positivity)
  refine (Finset.sum_le_sum fun ϕ _ => hpt ϕ).trans ?_
  rw [hsum]
  exact deld_combine (δ := (12 * B.card + m * (32 * ℓ + 36) : ℝ) / 2 ^ n) hGb hC' hg_le hδ0
    harith1 (hSig0 f)

end

/-- **Case 2, coefficient level** (proof-route helper of `del_leaf_shape`): for one boundary
pattern `F` of `H` (on `m + 1` vertices, at most `t + 1` records, queried vertex `a = y.succAbove
a'`
labelled `p`, unlabelled leaf `y` hanging from `a` by `α`) and a minimal-norm coefficient
`f ∈ S(H, F)` (orthogonal to `S ∩ ker Π^{inj}`, as given by `exists_coef_repr`), there is a good
coefficient `h ∈ S(H − y, F⁻)` (`F⁻ = dropLeafPat y F`) with
`‖Π^{inj}(leafDelCoef(√μ_F f) − √μ^{H−y}_{F⁻} h)‖² ≤ 2000 η_t² ‖√μ_F f‖²`.

Proof (DELD): `μ_F(ϕ ∪ {y ↦ z}) = c ν(ϕ) w(ϕ a', z)` (`deld_condDist_insertNth`); if `c = 0`
everything vanishes; otherwise `leafDelCoef(√μ_F f) = √ν √c ∑_{z ∉ ϕ(U⁻)} w f(ϕ ∪ {y ↦ z})`
(`deld_leafDelCoef_weightMap`), `‖√μ_F f‖² = c ∑ ν ∑_z w ‖f‖²`, and `deld_core` gives `hh`;
`h = √c hh`. -/
theorem del_leaf_coef (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (_h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (_h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) {m : ℕ} (H : AbsForest n (m + 1))
    (hH : H.records ≤ t + 1) {a y : Fin (m + 1)} {a' : Fin m} {p : Pt n} {α : Color}
    (_ha : H.lab a = some p) (haa : y.succAbove a' = a) (hay : H.nb a α = some y)
    (_hylab : H.lab y = none) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) (F : Finset (Fin (m + 1)))
    {X : Type} [Fintype X] {f : (Fin (m + 1) → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ coefS H F X)
    (hmin : weightMap (condDist ℓ H (bdPts n ℓ) F) X f ∈
      (coefSub ℓ H (bdPts n ℓ) F X ⊓ LinearMap.ker (injProj n (m + 1) X).toLinearMap)ᗮ) :
    ∃ h ∈ coefS (AbsForest.dropLeaf H y hy) (dropLeafPat y F) X,
      ‖injProj n m X (leafDelCoef ℓ α y a' (weightMap (condDist ℓ H (bdPts n ℓ) F) X f) -
          weightMap (condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F)) X h)‖ ^ 2
        ≤ 2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
          ‖weightMap (condDist ℓ H (bdPts n ℓ) F) X f‖ ^ 2 := by
  obtain ⟨cc, hcc0, hμ⟩ := deld_condDist_insertNth (ℓ := ℓ) haa hay hyβ hy (bdPts n ℓ) F
  have hν0 : ∀ ϕ, 0 ≤ condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ :=
    fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hμ0 : ∀ ϕ, 0 ≤ condDist ℓ H (bdPts n ℓ) F ϕ := fun ϕ => del_condDist_nonneg _ _ _ ϕ
  have hw : ∀ x z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) x z = 0 ∨
      deldWt ℓ α (bdPts n ℓ) (y ∈ F) x z = kappa ℓ α x z := by
    intro x z
    unfold deldWt
    split_ifs <;> simp
  have hE : 0 ≤ 2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) := by positivity
  rcases hcc0.lt_or_eq with hcc | hcc
  · obtain ⟨hh, hhS, hcore⟩ := deld_core hn hℓ2 hℓn h16 H hH haa hay hyβ hy F hf hmin hcc hμ
    refine ⟨((Real.sqrt cc : ℝ) : ℂ) • hh, Submodule.smul_mem _ _ hhS, ?_⟩
    rw [deld_leafDelCoef_weightMap α y a' hν0 _ hw hcc0 hμ f, ← map_sub,
      deld_norm_sq_injProj_weightMap hν0, deld_norm_sq_weightMap_insertNth y a' hμ0 _ hμ f]
    have hrw : ∀ ϕ : Fin m → Pt n,
        (if Function.Injective ϕ then
          condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
            ‖((fun ϕ => ((Real.sqrt cc : ℝ) : ℂ) • ∑ z, if ∃ u, ϕ u = z then 0 else
              ((deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z : ℝ) : ℂ) • f (Fin.insertNth y z ϕ)) -
              ((Real.sqrt cc : ℝ) : ℂ) • hh) ϕ‖ ^ 2 else 0) =
          cc * (if Function.Injective ϕ then
            condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
              ‖(∑ z, if ∃ u, ϕ u = z then 0 else
                ((deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z : ℝ) : ℂ) •
                  f (Fin.insertNth y z ϕ)) - hh ϕ‖ ^ 2 else 0) := by
      intro ϕ
      split_ifs
      · rw [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt hcc0]
        ring
      · ring
    simp only [hrw]
    rw [← Finset.mul_sum]
    calc _ ≤ cc * (2000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
          ∑ ϕ, condDist ℓ (AbsForest.dropLeaf H y hy) (bdPts n ℓ) (dropLeafPat y F) ϕ *
            ∑ z, deldWt ℓ α (bdPts n ℓ) (y ∈ F) (ϕ a') z * ‖f (Fin.insertNth y z ϕ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcore hcc0
      _ = _ := by ring
  · have hzero : ∀ ψ, condDist ℓ H (bdPts n ℓ) F ψ = 0 := by
      intro ψ
      have hψ : ψ = Fin.insertNth y (ψ y) (fun u => ψ (y.succAbove u)) :=
        (Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩).symm
      rw [hψ, hμ, ← hcc]
      ring
    have h0 : weightMap (condDist ℓ H (bdPts n ℓ) F) X f = 0 := by
      ext q
      simp [weightMap, hzero]
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [h0, map_zero, map_zero, sub_zero, map_zero, norm_zero]
    simp

/-- Two diagonal projections commute. -/
theorem del_diagProj_comm {Y : Type*} [Fintype Y] (P Q : Y → Prop) (v : EuclideanSpace ℂ Y) :
    diagProj P (diagProj Q v) = diagProj Q (diagProj P v) := by
  ext y
  simp only [diagProj_apply]
  split_ifs <;> rfl

/-- **Case 2 of the deletion estimate, one shape** [WT26, proof of Lemma 4.6, "Instead, assume
that `J†` deletes `y`", with the fix of Codex's statement review, MINOR 1]. Let `H` (on `m + 1`
vertices, at most `t + 1` records) have the queried vertex `a` (labelled `p`, `l = labelOfPt p`)
with the edge `a —α— y` to an unlabelled leaf `y`, and `H⁻ = AbsForest.dropLeaf H y`. Then the
image `J† ψ_H` of the part of `ψ` on the databases of `H` is within `100 η_t ‖ψ_H‖` of a vector of
`G(t)`, and the error is supported on the databases of `H⁻`.

Proof route (see the plan at the top of the file): coefficient representation of `ψ_H`
(`exists_coef_repr`); for `ζ` supported on `x₀`,
`J† dbMap_H(ζ) = dbMap_{H⁻}(ζ⁻)`, `ζ⁻(ϕ⁻) = ∑_{x ∉ ϕ⁻(U⁻)} √κ_α(ϕ⁻ a, x) ζ(ϕ⁻ ∪ {y ↦ x})`
(`Fin.insertNth y x ϕ⁻`). Group the patterns `F` of `H` by `F⁻ = F ∖ {y}`; for each `F⁻` build a
good coefficient `h_{F⁻} ∈ coefS H⁻ F⁻` with
`‖Π^{inj}(ζ⁻_{F⁻} − √μ^{H⁻}_{F⁻} h_{F⁻})‖² ≤ C η_t² (‖ξ_{F⁻}‖² + ‖ξ_{F⁻ ∪ {y}}‖²)`:
`h = g̃ + ∑_x κ(ϕ⁻ a, x) f_a(ϕ⁻ ∪ {y ↦ x})` (pattern constants included), where `g̃` is the part of
`f_{F⁻}` off `a`'s fixed data, re-decomposed in `H⁻` (Lemma 4.4 at `a`) with its root term removed
(this removes the mass on the "zero-survival" placements of `ϕ⁻ a`, all of whose `α`-neighbours lie
in `B`; on the other placements it equals the `H`-coefficient), bounded by (67) in `H⁻`, and the
collision part of `f_a` by the per-vertex bound `‖1[X_y = X_v] f_a‖² ≤ 16/N ‖f_a‖²`. The `F⁻`-pieces
have disjoint supports, `|Aut H⁻| ≤ |Aut H|`, and `|Aut H| ∑_F ‖ξ_F‖² ≤ 2 ‖ψ_H‖²`. -/
theorem del_leaf_shape (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ ¬ DelKeep (ℓ := ℓ) l α p.2) ψ)
    {m : ℕ} (H : AbsForest n (m + 1)) (hH : H.records ≤ t + 1) {a y : Fin (m + 1)} {p : Pt n}
    (hl : l = labelOfPt p) (ha : H.lab a = some p) (hay : H.nb a α = some y)
    (hylab : H.lab y = none) (hyβ : ∀ β, β ≠ α → H.nb y β = none)
    (hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) =>
          ShapeOf ℓ (AbsForest.dropLeaf H y hy) q.2)
        (ContinuousLinearMap.adjoint (edgeJ n ℓ W)
          (diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ) - φ) ∧
      ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W)
          (diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ) - φ‖ ^ 2 ≤
        10000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
          ‖diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ‖ ^ 2 := by
  have hℓ : ℓ + 2 ≤ n := by omega
  subst hl
  set B := bdPts n ℓ with hBdef
  have hmrec : m + 1 ≤ 2 * (t + 1) := H.card_le_two_mul_records.trans (by omega)
  have hm : 8 * (m + 1) * B.card ≤ 2 ^ n :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 8 * (m + 1) ≤ 16 * (t + 2))) h16
  have hm' : 64 * (n + 1) * (m + 1) ^ 3 ≤ 2 ^ n := by
    refine le_trans ?_ h512
    have h1 : (m + 1) ^ 3 ≤ (2 * (t + 2)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 64 * (n + 1) * (m + 1) ^ 3 ≤ 64 * (n + 1) * (2 * (t + 2)) ^ 3 :=
          Nat.mul_le_mul_left _ h1
      _ = 512 * (n + 1) * (t + 2) ^ 3 := by ring
  obtain ⟨f, hfS, hmin, hrepr, hnorm⟩ := exists_coef_repr hn hℓ2 hℓn hψ H hm hm'
  have hay' : a ≠ y := fun h => H.nb_irrefl a α (h ▸ hay)
  obtain ⟨a', haa⟩ := Fin.exists_succAbove_eq hay'
  set H' := AbsForest.dropLeaf H y hy
  choose h hhS hh using fun F =>
    del_leaf_coef hn hℓ2 hℓn h8 h16 h512 H hH ha haa hay hylab hyβ hy F (hfS F) (hmin F)
  set R := diagProj (fun q : (Fin (m + 1) → Pt n) × QB n W => q.2 = x₀)
  set R' := diagProj (fun q : (Fin m → Pt n) × QB n W => q.2 = x₀)
  set P₀ := diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀)
  set ψH := diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ
  set ξ := fun F => weightMap (condDist ℓ H B F) (QB n W) (f F)
  set ν := fun F => weightMap (condDist ℓ H' B (dropLeafPat y F)) (QB n W) (h F)
  set Lc := leafDelCoef (n := n) (X := QB n W) ℓ α y a'
  set E := (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n)
  have hE : 0 ≤ E := by positivity
  have hRx : ∀ (ζ : EuclideanSpace ℂ ((Fin (m + 1) → Pt n) × QB n W)) ϕ x, x ≠ x₀ →
      R ζ (ϕ, x) = 0 := fun ζ ϕ x hx => by
    rw [diagProj_apply]
    exact ite_eq_right hx
  have hx : P₀ ψH = ψH := by
    refine (supportedOn_iff_diagProj _ _).1 fun q hq => ?_
    rw [diagProj_apply]
    split_ifs with h
    · exact hsupp q fun h' => hq h'.1
    · rfl
  have hcomm : ∀ ζ, Lc (R (injProj n (m + 1) _ ζ)) = R' (injProj n m _ (Lc ζ)) := by
    intro ζ
    ext ⟨ϕ, x⟩
    simp only [Lc, leafDelCoef, LinearMap.coe_mk, AddHom.coe_mk, R', R, injProj,
      diagProj_apply]
    by_cases hx₀ : x = x₀
    · by_cases hϕ : Function.Injective ϕ
      · simp only [hx₀, hϕ, ite_true]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h1 : ∃ u, ϕ u = z
        · simp only [h1, ite_true]
        · have h2 : Function.Injective (Fin.insertNth y z ϕ : Fin (m + 1) → Pt n) :=
            (del_insertNth_injective y z ϕ).2 ⟨hϕ, fun u hu => h1 ⟨u, hu⟩⟩
          simp only [h1, h2, ite_true, ite_false]
      · simp [hϕ, del_insertNth_injective]
    · simp [hx₀]
  have hJ : ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψH =
      ∑ F, dbMap ℓ H' (QB n W) (R' (injProj n m _ (Lc (ξ F)))) := by
    rw [← hx, hrepr, map_sum, map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [del_dbMap_restrict, del_edgeJ_adjoint_dbMap_leaf hq ha haa hay hylab hyβ hy _ (hRx _),
      hcomm]
  have hrec' : H'.records ≤ t := by
    have := records_dropLeaf_le (hy := hy) hay
    change H'.records + 1 ≤ H.records at this
    omega
  have herr : ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψH - ∑ F, P₀ (dbMap ℓ H' (QB n W) (ν F)) =
      dbMap ℓ H' (QB n W) (∑ F, R' (injProj n m _ (Lc (ξ F) - ν F))) := by
    rw [hJ, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hc : injProj n m (QB n W) (R' (ν F)) = R' (injProj n m (QB n W) (ν F)) :=
      del_diagProj_comm _ _ _
    rw [del_dbMap_restrict, ← del_dbMap_injProj (ζ := R' (ν F)), hc, ← map_sub, ← map_sub,
      ← map_sub]
  refine ⟨∑ F, P₀ (dbMap ℓ H' (QB n W) (ν F)), Submodule.sum_mem _ fun F _ =>
    diagProj_fst_mem_goodSpaceW _ _ (fun x => x = x₀)
      (dbMap_mem_goodSpaceW B H' hrec' _ ⟨h F, hhS F, rfl⟩), ?_, ?_⟩
  · rw [herr]
    exact del_dbMap_supportedOn H' _
  · rw [herr]
    set e := fun F => R' (injProj n m _ (Lc (ξ F) - ν F))
    have hcount : ∀ q, (Finset.univ.filter fun F => e F q ≠ 0).card ≤ 2 := by
      rintro ⟨ϕ, x⟩
      refine le_trans (Finset.card_le_card fun F hF => ?_)
        (card_dropLeafPat_le y (bdSet B ϕ) Finset.univ)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
      by_contra hne
      apply hF
      simp only [e, R', injProj, diagProj_apply]
      split_ifs <;> try rfl
      rw [PiLp.sub_apply]
      have h1 : ν F (ϕ, x) = 0 := by
        change ((Real.sqrt (condDist ℓ H' B (dropLeafPat y F) ϕ) : ℝ) : ℂ) * h F ϕ x = 0
        rw [del_condDist_eq_zero (fun h' => hne h'.symm), Real.sqrt_zero, Complex.ofReal_zero,
          zero_mul]
      have h2 : Lc (ξ F) (ϕ, x) = 0 := by
        simp only [Lc, leafDelCoef, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun z _ => ?_
        split_ifs
        · rfl
        · change _ * (((Real.sqrt (condDist ℓ H B F (Fin.insertNth y z ϕ)) : ℝ) : ℂ) *
            f F (Fin.insertNth y z ϕ) x) = 0
          rw [del_condDist_eq_zero (fun h' => hne (by rw [← h', dropLeafPat_bdSet])),
            Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero]
      rw [h1, h2, sub_zero]
    have hb : ‖∑ F, e F‖ ^ 2 ≤ 2 * ∑ F, (2000 * E * ‖ξ F‖ ^ 2) := by
      refine (del_norm_sq_sum_le_count _ e 2 hcount).trans ?_
      push_cast
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by norm_num)
      exact (pow_le_pow_left₀ (norm_nonneg _) (del_norm_diagProj_le _ _) 2).trans (hh F)
    have haut := card_aut_dropLeaf_le ha hay hylab hyβ hy
    calc ‖dbMap ℓ H' (QB n W) (∑ F, e F)‖ ^ 2 ≤ (aut H').card * ‖∑ F, e F‖ ^ 2 :=
          norm_dbMap_sq_le H' _
      _ ≤ (aut H).card * (2 * ∑ F, (2000 * E * ‖ξ F‖ ^ 2)) :=
          mul_le_mul (Nat.cast_le.2 haut) hb (sq_nonneg _) (Nat.cast_nonneg _)
      _ = 4000 * E * ((aut H).card * ∑ F, ‖ξ F‖ ^ 2) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 4000 * E * (2 * ‖ψH‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ 10000 * E * ‖ψH‖ ^ 2 := by nlinarith [sq_nonneg ‖ψH‖]

/-- Case 2, one shape of any size, with the support of the error described by a database predicate
`S` of leaf-deletion shapes. -/
theorem del_leaf_step (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ ¬ DelKeep (ℓ := ℓ) l α p.2) ψ)
    {k : ℕ} (H : AbsForest n k) (hH : H.records ≤ t + 1) :
    ∃ S : DbReg (regSize n ℓ) → Prop,
      (∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
        SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀ ∧ S q.2)
          (ContinuousLinearMap.adjoint (edgeJ n ℓ W)
            (diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ) - φ) ∧
        ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W)
            (diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ) - φ‖ ^ 2 ≤
          10000 * (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) *
            ‖diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ‖ ^ 2) ∧
      ∀ I, S I → ∃ (m' : ℕ) (H' : AbsForest n (m' + 1)) (a' y' : Fin (m' + 1)) (p' : Pt n)
        (hy' : ∀ u β, H'.nb u β = some y' → H'.lab u ≠ none),
        l = labelOfPt p' ∧ H'.lab a' = some p' ∧ H'.nb a' α = some y' ∧ H'.lab y' = none ∧
        (∀ β, β ≠ α → H'.nb y' β = none) ∧ ShapeOf ℓ (AbsForest.dropLeaf H' y' hy') I ∧
        (∀ I', ShapeOf ℓ H' I' ↔ ShapeOf ℓ H I') ∧ ∃ I', ShapeOf ℓ H I' := by
  have hℓ : ℓ + 2 ≤ n := by omega
  set E : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n
  set ψH := diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ H q.2) ψ
  by_cases hz : ψH = 0
  · refine ⟨fun _ => False, ⟨0, Submodule.zero_mem _, ?_, ?_⟩, fun I hI => absurd hI id⟩
    · rw [hz, map_zero, sub_zero]
      exact fun q _ => rfl
    · rw [hz, map_zero, sub_zero, norm_zero]
      simp
  obtain ⟨q₀, hq₀⟩ : ∃ q, ψH q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hz (by ext q; rw [h q]; rfl)
  rw [diagProj_apply] at hq₀
  split_ifs at hq₀ with hsh
  swap
  · exact absurd rfl hq₀
  have hs := not_not.1 (mt (hsupp q₀) hq₀)
  obtain ⟨ϕ₀, hϕ₀, hI₀⟩ := hsh
  obtain ⟨a, y, p, rfl, ha, hay⟩ := del_structure hℓ hϕ₀ hI₀ hs.2.1
  have hleaf := mt (del_shape_present hϕ₀ hI₀ ha hay).2.2 hs.2.2
  simp only [not_or, not_not, not_exists, not_and] at hleaf
  obtain ⟨hylab, hyβ⟩ := hleaf
  obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by have := y.pos; omega⟩
  have hy : ∀ u β, H.nb u β = some y → H.lab u ≠ none := by
    intro u β hu
    have h1 := H.nb_symm _ _ _ hu
    have hβ : β = α := by
      by_contra hβ
      rw [hyβ β hβ] at h1
      exact absurd h1 (by simp)
    subst hβ
    have h2 := H.nb_symm _ _ _ hay
    rw [h1] at h2
    obtain rfl := Option.some.inj h2
    rw [ha]
    exact Option.some_ne_none _
  obtain ⟨φ, hφ, hsuppφ, hbound⟩ := del_leaf_shape hn hℓ2 hℓn h8 h16 h512 hq hψ hsupp H hH rfl
    ha hay hylab hyβ hy
  have hx : diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) ψH = ψH := by
    refine (supportedOn_iff_diagProj _ _).1 fun q hq => ?_
    rw [diagProj_apply]
    split_ifs with h
    · exact hsupp q fun h' => hq h'.1
    · rfl
  set J := ContinuousLinearMap.adjoint (edgeJ n ℓ W)
  have herr : J ψH - diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) φ =
      diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x₀) (J ψH - φ) := by
    rw [map_sub, ← del_edgeJ_adjoint_diagProj_fst, hx]
  refine ⟨ShapeOf ℓ (AbsForest.dropLeaf H y hy), ⟨diagProj (fun q => q.1 = x₀) φ,
    diagProj_fst_mem_goodSpaceW _ _ (fun x => x = x₀) hφ, ?_, ?_⟩, ?_⟩
  · rw [herr]
    intro q hq
    rw [diagProj_apply]
    split_ifs with h1
    · exact hsuppφ q fun h2 => hq ⟨h1, h2⟩
    · rfl
  · rw [herr]
    exact (pow_le_pow_left₀ (norm_nonneg _) (del_norm_diagProj_le _ _) 2).trans hbound
  · intro I hI
    exact ⟨m', H, a, y, p, hy, rfl, ha, hay, hylab, hyβ, hI, fun _ => Iff.rfl, q₀.2,
      ϕ₀, hϕ₀, hI₀⟩

/-- **Case 2 of the deletion estimate**: `J†` moves the Case-2 part of `G(t + 1) ∩ H₁` (one
algorithm basis state `x₀`) into `G(t)` up to `100 η_t`. The errors of different shapes are
orthogonal: they live on the databases of the leaf deletions, which determine the shapes
(`del_dropLeaf_shapeOf`). -/
theorem del_leaf_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {x₀ : QB n W} {l : Label n} {α : Color} (hq : queryOf x₀ = some (l, α))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
      p.1 = x₀ ∧ EdgePresent l α p.2 ∧ ¬ DelKeep (ℓ := ℓ) l α p.2) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - φ‖ ≤
        100 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ := by
  obtain ⟨ι, _, ms, Hs, hrec, hdisj, hdec⟩ := exists_shape_decomp (bdPts n ℓ) hψ
  set ψi : ι → EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) := fun i =>
    diagProj (fun q : QB n W × DbReg (regSize n ℓ) => ShapeOf ℓ (Hs i) q.2) ψ
  have hstep := fun i => del_leaf_step hn hℓ2 hℓn h8 h16 h512 hq hψ hsupp (Hs i) (hrec i)
  choose S hS hSprop using hstep
  choose φ hφ hsuppφ hbound using hS
  set E : ℝ := 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n
  have hE : 0 ≤ E := by positivity
  set J := ContinuousLinearMap.adjoint (edgeJ n ℓ W)
  refine ⟨∑ i, φ i, Submodule.sum_mem _ fun i _ => hφ i, ?_⟩
  have herr : J ψ - ∑ i, φ i = ∑ i, (J (ψi i) - φ i) := by
    conv_lhs => rw [hdec]
    rw [map_sum, Finset.sum_sub_distrib]
  have hdisjS : ∀ i j, i ≠ j → ∀ I, S i I → S j I → False := by
    intro i j hij I hi hj
    obtain ⟨m₁, H₁, a₁, y₁, p₁, hy₁, hl₁, ha₁, hay₁, hylab₁, hyβ₁, hI₁, hiff₁, I₁, hI₁'⟩ :=
      hSprop i I hi
    obtain ⟨m₂, H₂, a₂, y₂, p₂, hy₂, hl₂, ha₂, hay₂, hylab₂, hyβ₂, hI₂, hiff₂, -⟩ :=
      hSprop j I hj
    have hp : p₁ = p₂ := Fin.succ_injective _ (hl₁.symm.trans hl₂)
    subst hp
    have h := del_dropLeaf_shapeOf ha₁ hay₁ hylab₁ hyβ₁ ha₂ hay₂ hylab₂ hyβ₂ hy₁ hy₂ hI₁ hI₂
      ((hiff₁ I₁).2 hI₁')
    exact hdisj i j hij I₁ hI₁' ((hiff₂ I₁).1 h)
  have horth : ∀ i j, i ≠ j → ∀ q, (J (ψi i) - φ i) q = 0 ∨ (J (ψi j) - φ j) q = 0 := by
    intro i j hij q
    by_contra h
    simp only [not_or] at h
    exact hdisjS i j hij q.2 (not_not.1 (mt (hsuppφ i q) h.1)).2
      (not_not.1 (mt (hsuppφ j q) h.2)).2
  have hψi : ∀ i j, i ≠ j → ∀ q, ψi i q = 0 ∨ ψi j q = 0 := by
    intro i j hij q
    simp only [ψi, diagProj_apply]
    by_cases h : ShapeOf ℓ (Hs i) q.2
    · exact Or.inr (by rw [ite_eq_right_iff.2 fun h' => absurd h' (hdisj i j hij q.2 h)])
    · exact Or.inl (by rw [ite_eq_right_iff.2 fun h' => absurd h' h])
  have hnorm : ‖ψ‖ ^ 2 = ∑ i, ‖ψi i‖ ^ 2 := by
    conv_lhs => rw [hdec]
    exact del_norm_sq_sum_vec_of_disjoint Finset.univ ψi fun i _ j _ hij q => hψi i j hij q
  have h2 : ‖∑ i, (J (ψi i) - φ i)‖ ^ 2 ≤ 10000 * E * ‖ψ‖ ^ 2 := by
    rw [del_norm_sq_sum_vec_of_disjoint Finset.univ _ fun i _ j _ hij q => horth i j hij q,
      hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound i
  rw [herr]
  refine del_le_of_sq_le (by positivity) (h2.trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hE]
  nlinarith [sq_nonneg ‖ψ‖]

/-! ### One algorithm basis state -/

/-- **The deletion estimate on one algorithm basis state**: split by the Case-1 predicate
(`DelKeep`, constant on good supports) and add the two estimates (`45 + 100 ≤ 500`). -/
theorem del_estimate_single (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n) (x₀ : QB n W)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) ψ)
    (hx : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) => p.1 = x₀) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - φ‖ ≤
        500 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ := by
  have hℓ : ℓ + 2 ≤ n := by omega
  set η := Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n)
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  cases hq : queryOf x₀ with
  | none =>
    have h0 : ψ = 0 := by
      ext p
      by_cases hp : p.1 = x₀
      · refine hsupp p ?_
        rintro ⟨l, α, hl, -⟩
        rw [hp, hq] at hl
        exact absurd hl (by simp)
      · exact hx p hp
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [h0, map_zero, sub_zero, norm_zero, mul_zero]
  | some la =>
    obtain ⟨l, α⟩ := la
    have hP : ∀ p : QB n W × DbReg (regSize n ℓ), ψ p ≠ 0 →
        p.1 = x₀ ∧ EdgePresent l α p.2 := by
      intro p hp
      have h1 := not_not.1 (mt (hx p) hp)
      obtain ⟨l', α', hl', hE⟩ := not_not.1 (mt (hsupp p) hp)
      rw [h1, hq] at hl'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl').symm
      exact ⟨h1, hE⟩
    set ψ₁ := diagProj (fun p : QB n W × DbReg (regSize n ℓ) => DelKeep (ℓ := ℓ) l α p.2) ψ
    set ψ₂ := diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
      ¬ DelKeep (ℓ := ℓ) l α p.2) ψ
    have hψ₁ : ψ₁ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) :=
      diagProj_mem_goodSpaceW_of_const (fun D ϕ ϕ' I J hϕ hϕ' hI hJ =>
        delKeep_const hℓ hϕ hϕ' hI hJ l α) hψ
    have hψ₂ : ψ₂ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) :=
      diagProj_mem_goodSpaceW_of_const (fun D ϕ ϕ' I J hϕ hϕ' hI hJ =>
        (delKeep_const hℓ hϕ hϕ' hI hJ l α).not) hψ
    have hQ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
        p.1 = x₀ ∧ EdgePresent l α p.2) ψ := fun p hp => by_contra fun h => hp (hP p h)
    have hs₁ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
        p.1 = x₀ ∧ EdgePresent l α p.2 ∧ DelKeep (ℓ := ℓ) l α p.2) ψ₁ :=
      supportedOn_mono (fun p h => ⟨h.1.1, h.1.2, h.2⟩) (del_supportedOn_diagProj _ hQ)
    have hs₂ : SupportedOn (fun p : QB n W × DbReg (regSize n ℓ) =>
        p.1 = x₀ ∧ EdgePresent l α p.2 ∧ ¬ DelKeep (ℓ := ℓ) l α p.2) ψ₂ :=
      supportedOn_mono (fun p h => ⟨h.1.1, h.1.2, h.2⟩) (del_supportedOn_diagProj _ hQ)
    have hsplit : ψ = ψ₁ + ψ₂ := by
      ext p
      simp only [ψ₁, ψ₂, PiLp.add_apply, diagProj_apply]
      split_ifs <;> simp_all
    obtain ⟨φ₁, hφ₁, hb₁⟩ := del_keep_estimate hn hℓ2 hℓn h8 h16 h512 hq hψ₁ hs₁
    obtain ⟨φ₂, hφ₂, hb₂⟩ := del_leaf_estimate hn hℓ2 hℓn h8 h16 h512 hq hψ₂ hs₂
    refine ⟨φ₁ + φ₂, Submodule.add_mem _ hφ₁ hφ₂, ?_⟩
    have hn₁ : ‖ψ₁‖ ≤ ‖ψ‖ := del_norm_diagProj_le _ _
    have hn₂ : ‖ψ₂‖ ≤ ‖ψ‖ := del_norm_diagProj_le _ _
    calc ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - (φ₁ + φ₂)‖
        = ‖(ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ₁ - φ₁) +
            (ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ₂ - φ₂)‖ := by
          rw [hsplit, map_add]
          congr 1
          abel
      _ ≤ 45 * η * ‖ψ₁‖ + 100 * η * ‖ψ₂‖ := (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
      _ ≤ 45 * η * ‖ψ‖ + 100 * η * ‖ψ‖ := by gcongr
      _ ≤ 500 * η * ‖ψ‖ := by nlinarith [norm_nonneg ψ]

end

/-! From worker DEL. -/

section

variable {n ℓ : ℕ}
variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Deletion estimate** [WT26, (63), second part]: `J†` moves `G(t + 1) ∩ H₁` into `G(t)` up
to `500 η^{step}_t`. -/
theorem edge_delete_estimate (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {t : ℕ}
    (h8 : 8 * (t + 2) ≤ 2 ^ (n - ℓ)) (h16 : 16 * (t + 2) * (bdPts n ℓ).card ≤ 2 ^ n)
    (h512 : 512 * (n + 1) * (t + 2) ^ 3 ≤ 2 ^ n)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1))
    (hsupp : SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) ψ) :
    ∃ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      ‖ContinuousLinearMap.adjoint (edgeJ n ℓ W) ψ - φ‖ ≤
        500 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n) * ‖ψ‖ := by
  set S := goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) ⊓ LinearMap.ker
    (diagProj fun p : QB n W × DbReg (regSize n ℓ) =>
      ¬ EdgePresentQ (n := n) (ℓ := ℓ) (W := W) p).toLinearMap
  have hmemS : ∀ φ, φ ∈ S ↔ φ ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) (t + 1) ∧
      SupportedOn (EdgePresentQ (n := n) (ℓ := ℓ) (W := W)) φ := by
    intro φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    refine and_congr Iff.rfl ⟨fun h p hp => ?_, fun h => ?_⟩
    · have := congrArg (fun v : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) => v p) h
      simpa [diagProj_apply, hp] using this
    · exact del_diagProj_not_eq_zero h
  have key := approx_of_sectors (c := 500 * Real.sqrt (1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n))
    (Prod.fst : QB n W × DbReg (regSize n ℓ) → QB n W) S
    (goodSpaceW (QB n W) ℓ (bdPts n ℓ) t) (ContinuousLinearMap.adjoint (edgeJ n ℓ W))
    (fun k φ hφ => by
      rw [hmemS] at hφ ⊢
      refine ⟨diagProj_fst_mem_goodSpaceW _ _ (fun x => x = k) hφ.1, fun p hp => ?_⟩
      rw [diagProj_apply]
      split_ifs
      · exact hφ.2 p hp
      · rfl)
    (fun k φ hφ => diagProj_fst_mem_goodSpaceW _ _ (fun x => x = k) hφ)
    (fun k φ hφ => del_supportedOn_edgeJ_adjoint_fst k hφ)
    (by positivity)
    (fun k φ hφ hk => by
      rw [hmemS] at hφ
      exact del_estimate_single hn hℓ2 hℓn h8 h16 h512 k hφ.1 hφ.2 hk)
  exact key ψ ((hmemS ψ).2 ⟨hψ, hsupp⟩)

end

end QuantumQueryProblems.WeldedTrees.Good
