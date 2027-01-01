import QuantumQueryProblems.FourCycle.Subgraph.Mixed
import QuantumQueryProblems.FourCycle.Subgraph.Smoothing

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: successive sums over a rooted forest

Milestone S7 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S7. Forests and
smoothing for degree `d`"), first part: the **rooted-forest families** of the notes
(`subgraph-interpolation.tex`, p. 6, "Successive sums over a rooted forest"; gap e of the plan)
and **(12)**, with explicit constants and tails, on the law of copies `μ = negDist T H hE q`.

**Lists.** A list of slots is written newest first: `L = [i_r, …, i_1]`, so that
`D_L = ordProd D L = D_{i_r} ⋯ D_{i_1}` applies the earliest difference first (the notes' `𝒟_A`,
"earliest on the right"), and the next slot is consed on the left.

**Rooted-forest families** (gap e). A parent map `par : List ι → W` gives, for the list `L` of
slots chosen so far, the host vertex whose star contains the next slot: the image of the parent
of the next edge of the pattern, determined by the fixed images and the children chosen so far.
The **admissible lists** of length `k` (`admLists T par k`) are the lists built one slot at a
time in that way: `[]`, and `i :: L` for `L` admissible and `i` in the star of `par L`. A
**forest family** (`ForestFamily T H r`) is a finite set of pairs `(C, L)` of a copy and an
admissible list of length `r` of distinct slots of `C`, on which `(C, L) ↦ L` is injective: the
notes' family indexed by `λ`, with the copy `C(λ)`, the list of the slots of its `r` forest edges,
and any restriction on the labellings (injectivity included) allowed. The notes' normalized norm
is `‖h‖_av² = n^{-r} ∑_λ ‖h_{C(λ)}‖²`; the results below are stated for the unnormalized sum
`∑_λ`. The parents of the slots of `L` form `parSet par L ⊆ V(C)`; the sums of their stars are
the notes' partial sums `L_j` of `B_C`.

**Hypotheses** (`ForestHyp`): S4's star hypotheses `StarHyp` (Q1's `InteractionBound` for
`vertWeight U`, `|U| ≤ v`) and S3's degree event `DegreeBound` for the same weights, with one
occupancy bound `Λ` for all `U`; `forestHyp_of_pow` supplies both from S2 and S3 (with
`Λ = v ⌈4np⌉`). The energy coefficient of (6) is `a = 2Λ + 2pW`.

## Main results

* `sum_admLists_succ`, `card_admLists_le` (`n^k` lists), `parSet_subset_verts`,
  `ForestFamily.sum_le_sum_adm` (a nonnegative function of the list sums over the family to at
  most its sum over all admissible lists).
* **(12), first estimate** (`sum_admLists_levSum_le`, `ForestFamily.sum_levSum_le`): for every
  level `s ≤ r`,
  `∑_λ ∑_{J ⊑ L, |J| = s} ‖D_J f‖² ≤ C(r, s) n^{r−s} aˢ ‖f‖² + levTail W b' n a r ‖f‖∞²`, with
  `levTail W b' n a r = 2Wb' · r 8^r (n + a)^r`. Divided by `n^r`, the coefficient of `‖f‖²` is
  `C(r, s) (a/n)ˢ`, which is `O(pˢ)` when `a = O(np)` (at the copy parameters of S2 and S3,
  `a ≤ 12v · np` once `np ≥ 1`); for a unit vector `f` whose `‖f‖∞²` term is within the tail
  budget this is the notes' `‖𝒟_A f‖_av² ≲ pˢ`. The proof sums the last difference over its parent's
  star by (6) (`sum_star_jNormSq_condDiff_le`) and keeps or drops the newest slot of a sublist
  (`levSum_succ_cons`).
* **(12), second estimate** (`ForestFamily.sum_jNormSq_copyAvg_pow_le`): for `r ≤ v`, `r ≤ 2c`,
  `R ≥ 1`, `ν ≥ 1 + (a + 1)/R` and the scale condition `ν^{r−2} ≤ R²` of (9),
  `∑_λ ‖F_C^c D_L f‖² ≤ forestConst r · R^r ‖f‖² + forestTail … ‖f‖∞²`, with
  `forestConst r = 2^{r(r+1)(r+2)}`. Divided by `n^r`, the coefficient of `‖f‖²` is
  `forestConst r · (R/n)^r`: for a unit vector `f`, with the `‖f‖∞²` term separate, the notes'
  `‖F_C^c 𝒟_{[r]} f‖_av² ≲ (R/n)^r`.
  The proof is the notes': `‖F_C^c x‖² ≤ ⟨x, F_C^r x⟩` (`2c ≥ r`), (9) from `V(C)` to the parents
  `parSet L`, then `Y(k) = ∑_{L ∈ adm k} ⟨D_L f, F_{par L}^k D_L f⟩` satisfies
  `Y(k+1) ≤ 2^{r(r+1)} R Y(k) + …` (`sum_admLists_re_jInner_le`): enlarge the sum over the last
  child to its parent's whole star, apply (11) on the parents with the new parent, then (9) back
  to the old parents.
* **The S4 families at `r = 2`** (`AdmFamily.toForest`): an admissible family of S4 (a vertex `u`
  for the first slot and a parent function `v` for the second, any vertex `v(i)` depending on the
  first slot `i`) is a forest family with `r = 2`, the list `[j, i]` and the given parents
  `par [] = u`, `par [i] = v(i)`; `D_{[j,i]} = Dⱼ Dᵢ` (`AdmFamily.sum_toForest`). For S4's
  labelled families (`labFamily`) the second parent is dependent (`pb = ca`: `v(i)` the other end
  of `i`) or fixed (`pb ≠ ca`: `v(i)` one vertex); when the two children of the role are distinct
  these are a two-edge path rooted at an end, and two disjoint edges or two edges with a shared
  root (a fixed second parent with a shared child, as the role `(u, x, v, x)`, is allowed by
  `RoleOK` and excluded by S4's `roleSet`); the driver `Test/SubgraphForests.lean` compares (12)
  at `r = 2` with S4's (26′).

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). `ForestHyp` and
the two estimates of (12) are stated in the namespace `Extra` for the law with an extra forbidden
family `Fc`. The names above are the case `Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`),
with the statements they had before. `forestHyp_of_pow`, from S2 and S3, stays with the law of
copies; the forest families, the level sums and the constants of (12) do not depend on the law.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound)
open scoped Matrix MatrixOrder ComplexOrder

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] {A : Type} [Fintype A] [DecidableEq A]

/-! ## Helpers -/

section Helpers

/-- Degree bounds are monotone in the occupancy bound. -/
theorem DegreeBound.mono_occ {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G : (ι → Bool) → Prop}
    [DecidablePred G] {b Λ Λ' : ℝ} (h : DegreeBound μ w wmax G b Λ) (hΛ : Λ ≤ Λ') :
    DegreeBound μ w wmax G b Λ' where
  weight_nonneg := h.weight_nonneg
  sum_weight_le := h.sum_weight_le
  prob_le := h.prob_le
  occ_nonneg := h.occ_nonneg.trans hΛ
  occ_le x hx := (h.occ_le x hx).trans hΛ

/-- A level sum of a finite sum is the finite sum of the level sums. -/
theorem levSum_finset_sum {κ β : Type*} (s : Finset β) (g : β → List κ → ℝ) (L : List κ)
    (t : ℕ) : levSum (fun J => ∑ i ∈ s, g i J) L t = ∑ i ∈ s, levSum (g i) L t := by
  unfold levSum
  rw [← sum_map_finset_sum]
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  split_ifs <;> simp

/-- A level sum of terms at most `M ≥ 0` is at most `2^{|L|} M`. -/
theorem levSum_le_of_le {κ : Type*} {φ : List κ → ℝ} {L : List κ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ J ∈ L.sublists, φ J ≤ M) (t : ℕ) : levSum φ L t ≤ 2 ^ L.length * M := by
  unfold levSum
  calc (L.sublists.map fun J => if J.length = t then φ J else 0).sum
      ≤ (L.sublists.map fun _ => M).sum := List.sum_le_sum fun J hJ => by
        split_ifs
        · exact h J hJ
        · exact hM
    _ = 2 ^ L.length * M := by
        rw [List.map_const', List.sum_replicate, List.length_sublists, nsmul_eq_mul]
        push_cast; ring

/-- `‖F^t h‖² ≤ ⟨h, F^s h⟩` for `s ≤ 2t`. -/
theorem jNormSq_resolvent_pow_le_re {ρ : FinDist (ι → Bool)} {w : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hw : ∀ i, 0 ≤ w i) {s t : ℕ} (hst : s ≤ 2 * t) (h : JVec ρ.Supp A) :
    jNormSq (resolvent R (ρ.varOp w) ^ t * h)
      ≤ (jInner h (resolvent R (ρ.varOp w) ^ s * h)).re := by
  rw [← re_jInner_resolvent_pow_two_mul hR hw t h]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hst
  rw [hu]
  clear hu
  induction u with
  | zero => exact le_rfl
  | succ u ih => exact (re_jInner_resolvent_pow_succ_le hR hw (s + u) h).trans ih

end Helpers

/-! ## Admissible lists and parents -/

section Lists

variable (T : Host ι W n)

/-- **The admissible lists** of length `k` for the parent map `par` (newest slot first): `[]`, and
`i :: L` for `L` admissible and `i` in the star of the vertex `par L`. -/
def admLists (par : List ι → W) : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => (admLists par k).biUnion fun L => (T.star (par L)).image fun i => i :: L

/-- **The parents** of the slots of a list: `par L` for each nonempty suffix `i :: L`. -/
def parSet (par : List ι → W) : List ι → Finset W
  | [] => ∅
  | _ :: L => insert (par L) (parSet par L)

variable {T}

theorem admLists_zero (par : List ι → W) : admLists T par 0 = {[]} := rfl

theorem mem_admLists_succ {par : List ι → W} {k : ℕ} {L' : List ι} :
    L' ∈ admLists T par (k + 1)
      ↔ ∃ L ∈ admLists T par k, ∃ i ∈ T.star (par L), i :: L = L' := by
  simp only [admLists, mem_biUnion, mem_image]

theorem cons_mem_admLists {par : List ι → W} {k : ℕ} {L : List ι} (hL : L ∈ admLists T par k)
    {i : ι} (hi : i ∈ T.star (par L)) : i :: L ∈ admLists T par (k + 1) :=
  mem_admLists_succ.2 ⟨L, hL, i, hi, rfl⟩

theorem length_of_mem_admLists {par : List ι → W} {k : ℕ} {L : List ι}
    (hL : L ∈ admLists T par k) : L.length = k := by
  induction k generalizing L with
  | zero => rw [admLists_zero, mem_singleton] at hL; rw [hL]; rfl
  | succ k ih =>
    obtain ⟨L₀, hL₀, i, -, rfl⟩ := mem_admLists_succ.1 hL
    rw [List.length_cons, ih hL₀]

/-- The tail of an admissible list is admissible and its head is in the star of its parent. -/
theorem cons_mem_admLists_iff {par : List ι → W} {k : ℕ} {L : List ι} {i : ι} :
    i :: L ∈ admLists T par (k + 1) ↔ L ∈ admLists T par k ∧ i ∈ T.star (par L) := by
  rw [mem_admLists_succ]
  constructor
  · rintro ⟨L', hL', i', hi', he⟩
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    exact ⟨hL', hi'⟩
  · rintro ⟨hL, hi⟩
    exact ⟨L, hL, i, hi, rfl⟩

/-- **Summing over the admissible lists**, one slot at a time:
`∑_{L' ∈ adm (k+1)} φ(L') = ∑_{L ∈ adm k} ∑_{i ∈ B_{par L}} φ(i :: L)`. -/
theorem sum_admLists_succ {β : Type*} [AddCommMonoid β] (par : List ι → W) (k : ℕ)
    (φ : List ι → β) :
    ∑ L' ∈ admLists T par (k + 1), φ L'
      = ∑ L ∈ admLists T par k, ∑ i ∈ T.star (par L), φ (i :: L) := by
  rw [admLists, sum_biUnion]
  · refine sum_congr rfl fun L _ => ?_
    rw [sum_image]
    intro i _ j _ h
    exact (List.cons_eq_cons.1 h).1
  · intro L₁ _ L₂ _ hne
    refine disjoint_left.2 fun x hx₁ hx₂ => hne ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx₁
    obtain ⟨j, -, h⟩ := mem_image.1 hx₂
    exact ((List.cons_eq_cons.1 h).2).symm

/-- **At most `n^k` admissible lists**: each slot ranges over a star. -/
theorem card_admLists_le (par : List ι → W) (k : ℕ) : (admLists T par k).card ≤ n ^ k := by
  induction k with
  | zero => simp [admLists_zero]
  | succ k ih =>
    have h := sum_admLists_succ (T := T) par k fun _ => (1 : ℕ)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [h, pow_succ]
    calc ∑ L ∈ admLists T par k, (T.star (par L)).card
        ≤ ∑ _L ∈ admLists T par k, n := sum_le_sum fun L _ => T.card_star _
      _ = (admLists T par k).card * n := by rw [sum_const, smul_eq_mul]
      _ ≤ n ^ k * n := Nat.mul_le_mul_right n ih

theorem card_admLists_le_real (par : List ι → W) (k : ℕ) :
    ((admLists T par k).card : ℝ) ≤ (n : ℝ) ^ k := by
  exact_mod_cast card_admLists_le par k

theorem parSet_nil (par : List ι → W) : parSet par ([] : List ι) = ∅ := rfl

theorem parSet_cons (par : List ι → W) (i : ι) (L : List ι) :
    parSet par (i :: L) = insert (par L) (parSet par L) := rfl

theorem card_parSet_le (par : List ι → W) (L : List ι) : (parSet par L).card ≤ L.length := by
  induction L with
  | nil => simp [parSet_nil]
  | cons i L ih =>
    rw [parSet_cons, List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem parSet_subset_cons (par : List ι → W) (i : ι) (L : List ι) :
    parSet par L ⊆ parSet par (i :: L) := by
  rw [parSet_cons]; exact subset_insert _ _

/-- **The parents are vertices of the copy**: the slots of an admissible list in `C` lie in the
stars of their parents, so the parents are endpoints of slots of `C`. -/
theorem parSet_subset_verts {par : List ι → W} {k : ℕ} {L : List ι} (hL : L ∈ admLists T par k)
    {C : Finset ι} (hC : ∀ i ∈ L, i ∈ C) : parSet par L ⊆ T.verts C := by
  induction k generalizing L with
  | zero =>
    rw [admLists_zero, mem_singleton] at hL
    subst hL
    simp [parSet_nil]
  | succ k ih =>
    obtain ⟨L₀, hL₀, i, hi, rfl⟩ := mem_admLists_succ.1 hL
    rw [parSet_cons]
    refine insert_subset ?_ (ih hL₀ fun j hj => hC j (List.mem_cons_of_mem i hj))
    exact T.mem_verts.2 ⟨i, hC i List.mem_cons_self, T.mem_star.1 hi⟩

end Lists

/-! ## Forest families -/

section Families

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **A rooted-forest family** (gap e of the plan; the notes, p. 6): pairs `(C, L)` of a copy and
an admissible list of `r` distinct slots of `C` for the parent map `par`, with `(C, L) ↦ L`
injective. -/
structure ForestFamily (r : ℕ) where
  /-- The members `(C, L)`. -/
  mem : Finset (T.Copy H × List ι)
  /-- The parent map: the vertex whose star contains the next slot. -/
  par : List ι → W
  /-- Every list is admissible of length `r`. -/
  adm : ∀ m ∈ mem, m.2 ∈ admLists T par r
  /-- The slots of the list are slots of the copy. -/
  sub : ∀ m ∈ mem, ∀ i ∈ m.2, i ∈ m.1.1
  /-- The slots of the list are distinct. -/
  nodup : ∀ m ∈ mem, m.2.Nodup
  /-- The copy is determined by the list. -/
  injOn : Set.InjOn (fun m : T.Copy H × List ι => m.2) mem

namespace ForestFamily

variable {T H} {r : ℕ} (F : ForestFamily T H r)

/-- **Summing over a family**: a function of the list, nonnegative on the admissible lists, sums
over the family to at most its sum over all admissible lists. -/
theorem sum_le_sum_adm (φ : List ι → ℝ) (hφ : ∀ L ∈ admLists T F.par r, 0 ≤ φ L) :
    ∑ m ∈ F.mem, φ m.2 ≤ ∑ L ∈ admLists T F.par r, φ L := by
  rw [← sum_image (f := φ) F.injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun L hL => ?_) fun L hL _ => hφ L hL
  obtain ⟨m, hm, rfl⟩ := mem_image.1 hL
  exact F.adm m hm

/-- **At most `n^r` members.** -/
theorem card_le : (F.mem.card : ℝ) ≤ (n : ℝ) ^ r := by
  have h := F.sum_le_sum_adm (fun _ => (1 : ℝ)) fun _ _ => zero_le_one
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (card_admLists_le_real F.par r)

theorem parSet_subset {m : T.Copy H × List ι} (hm : m ∈ F.mem) :
    parSet F.par m.2 ⊆ T.verts m.1.1 :=
  parSet_subset_verts (F.adm m hm) (F.sub m hm)

theorem length_eq {m : T.Copy H × List ι} (hm : m ∈ F.mem) : m.2.length = r :=
  length_of_mem_admLists (F.adm m hm)

end ForestFamily

end Families

/-! ## Hypotheses -/

namespace Extra

section Hyp

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The forest hypotheses**: S4's star hypotheses and, for the same weights `vertWeight U`
(`|U| ≤ v`), S3's degree event with one occupancy bound `Λ`. -/
structure ForestHyp (wmax : ℝ) (G G' : (ι → Bool) → Prop) [DecidablePred G] [DecidablePred G']
    (b b' d Λ : ℝ) : Prop where
  /-- The interaction bounds (S2, S4). -/
  star : StarHyp T hE Fc q wmax G b d
  /-- The degree events (S3). -/
  degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
    DegreeBound (subCB T H hE Fc q) (T.vertWeight U) wmax G' b' Λ

variable {T hE Fc q}

theorem ForestHyp.interaction {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
    [DecidablePred G'] {b b' d Λ : ℝ} (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) {U : Finset W}
    (hU : U.card ≤ Fintype.card V) :
    InteractionBound (subCB T H hE Fc q) (T.vertWeight U) wmax G b d :=
  hF.star U hU

end Hyp

end Extra

empty_family ForestHyp ForestHyp.star ForestHyp.degree ForestHyp.interaction

/-! The constructor and the eliminators of `ForestHyp` before E1a, as the case `Fc = ∅` of those
of `Extra.ForestHyp`: `ForestHyp.mk` unfolds to `Extra.ForestHyp.mk`, so it is a pattern
(`match_pattern`), and `ForestHyp.rec`, `ForestHyp.recOn` and `ForestHyp.casesOn` elaborate as
eliminators (`elab_as_elim`). -/

section HypElim

universe u

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G] [DecidablePred G']
  {b b' d Λ : ℝ}

/-- The constructor of `ForestHyp`. -/
@[match_pattern] abbrev ForestHyp.mk (star : StarHyp T hE q wmax G b d)
    (degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
      DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) :
    ForestHyp T hE q wmax G G' b b' d Λ :=
  Extra.ForestHyp.mk star degree

/-- The recursor of `ForestHyp`. -/
@[elab_as_elim] noncomputable def ForestHyp.rec
    {motive : ForestHyp T hE q wmax G G' b b' d Λ → Sort u}
    (mk : (star : StarHyp T hE q wmax G b d) →
      (degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
        DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) →
      motive (ForestHyp.mk star degree))
    (t : ForestHyp T hE q wmax G G' b b' d Λ) : motive t :=
  Extra.ForestHyp.rec (motive := motive) mk t

/-- `ForestHyp.rec` with the hypothesis first. -/
@[elab_as_elim] noncomputable def ForestHyp.recOn
    {motive : ForestHyp T hE q wmax G G' b b' d Λ → Sort u}
    (t : ForestHyp T hE q wmax G G' b b' d Λ)
    (mk : (star : StarHyp T hE q wmax G b d) →
      (degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
        DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) →
      motive (ForestHyp.mk star degree)) : motive t :=
  Extra.ForestHyp.recOn (motive := motive) t mk

/-- Case analysis on `ForestHyp`. -/
@[elab_as_elim] noncomputable def ForestHyp.casesOn
    {motive : ForestHyp T hE q wmax G G' b b' d Λ → Sort u}
    (t : ForestHyp T hE q wmax G G' b b' d Λ)
    (mk : (star : StarHyp T hE q wmax G b d) →
      (degree : ∀ U : Finset W, U.card ≤ Fintype.card V →
        DegreeBound (subCB T H hE q) (T.vertWeight U) wmax G' b' Λ) →
      motive (ForestHyp.mk star degree)) : motive t :=
  Extra.ForestHyp.casesOn (motive := motive) t mk

end HypElim

section Hyp

variable (T : Host ι W n) {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- **The forest hypotheses from S2 and S3**: `starHyp_of_pow` and `degreeBound_vertWeight`, with
`Λ = v ⌈4np⌉`. -/
theorem forestHyp_of_pow {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 2 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ))
    (hK : momentConst H c ≤ 1 / 10) (A' : ℕ)
    (hk : ((Fintype.card V * momentOrder A' n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    (hD : (A' + 1) * Real.log n + Real.log 4 ≤ n * q.p) :
    ForestHyp T hE q (Fintype.card V * n) (Good T H (2 * (momentConst H c / q.p)) q)
      (fun x => ∀ w, T.degIn x w ≤ dThr n q) ((n : ℝ) ^ A')⁻¹
      (2 * n * Real.exp (-(cTail * n * q.p)))
      (min (4 * (momentConst H c / q.p)) (Fintype.card V * n))
      (Fintype.card V * dThr n q) where
  star := starHyp_of_pow T hE q hθ hγ hn hc0 hc1 hp hK A' hk hD
  degree U hU := (degreeBound_vertWeight T hE q hU).mono_occ
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (Nat.cast_nonneg _))

variable {T hE q}

/-- A single vertex satisfies the hypotheses (`v ≥ 2`). -/
theorem card_singleton_le (hE : H.edgeFinset.Nonempty) (w : W) :
    ({w} : Finset W).card ≤ Fintype.card V := by
  rw [card_singleton]; have := two_le_card_of_edge hE; omega

end Hyp

/-! ## The constants of (12) -/

/-- **The tail of the first estimate of (12)**: `2Wb' · k 8^k (n + a)^k`. -/
noncomputable def levTail (wmax b' : ℝ) (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  2 * wmax * b' * (k * 8 ^ k * ((n : ℝ) + a) ^ k)

/-- **The kernel of the tails of (9) and (11) up to `r`**:
`nineTail r + 2^r (r+1) ν^r (32 p² W³ b + 2Wb')`. -/
noncomputable def forestKernel (p wmax b' Λ b ν : ℝ) (r : ℕ) : ℝ :=
  nineTail p wmax b' Λ b ν r + 2 ^ r * (r + 1) * ν ^ r * (32 * p ^ 2 * wmax ^ 3 * b + 2 * wmax * b')

/-- **The constant of the second estimate of (12)**: `2^{r(r+1)(r+2)}`. -/
noncomputable def forestConst (r : ℕ) : ℝ := 2 ^ (r * (r + 1) * (r + 2))

/-- **The tail of the second estimate of (12)**: `(r+1) forestConst r 2^{r+1} R^r (4n)^r ·
forestKernel`. -/
noncomputable def forestTail (p wmax b' Λ b ν R : ℝ) (n r : ℕ) : ℝ :=
  (r + 1) * forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r
    * forestKernel p wmax b' Λ b ν r

/-! ## (12): the first estimate -/

namespace Extra

section TwelveA

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G' : (ι → Bool) → Prop}
  [DecidablePred G'] {b' Λ : ℝ}

/-- **(6) on one star**: `∑_{i ∈ B_w} ‖Dᵢ g‖² ≤ a ‖g‖² + 2Wb' ‖g‖∞²` with `a = 2Λ + 2pW`
(`energy_le_of_degreeBound` for `vertWeight {w}`, which is `1` on the star of `w`). -/
theorem sum_star_jNormSq_condDiff_le (w : W)
    (hD : DegreeBound (subCB T H hE Fc q) (T.vertWeight {w}) wmax G' b' Λ)
    (g : JVec (negDist T H hE Fc q).Supp A) :
    ∑ i ∈ T.star w, jNormSq ((negDist T H hE Fc q).condDiff i * g)
      ≤ (2 * Λ + 2 * q.p * wmax) * jNormSq g
        + 2 * wmax * b' * (negDist T H hE Fc q).infNormSq g := by
  have h : energy (negDist T H hE Fc q) (T.vertWeight {w}) g ≤ _ := energy_le_of_degreeBound hD g
  refine le_of_eq_of_le ?_ h
  unfold energy
  simp_rw [vertWeight_singleton, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-- `n · C(k, t+1) n^{k−(t+1)} = C(k, t+1) n^{k−t}`. -/
private lemma mul_choose_pow (x : ℝ) (k t : ℕ) :
    x * ((k.choose (t + 1) : ℝ) * x ^ (k - (t + 1))) = (k.choose (t + 1) : ℝ) * x ^ (k - t) := by
  by_cases h : t + 1 ≤ k
  · rw [show k - t = k - (t + 1) + 1 by omega, pow_succ]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **(12), first estimate, over the admissible lists**: for `1 ≤ n` and every level `t`,
`∑_{L ∈ adm k} ∑_{J ⊑ L, |J| = t} ‖D_J f‖² ≤ C(k, t) n^{k−t} aᵗ ‖f‖² + levTail W b' n a k ‖f‖∞²`,
`a = 2Λ + 2pW`, given the degree event on every single star. -/
theorem sum_admLists_levSum_le
    (hD : ∀ w : W, DegreeBound (subCB T H hE Fc q) (T.vertWeight {w}) wmax G' b' Λ)
    (hn : 1 ≤ (n : ℝ)) (par : List ι → W) (f : JVec (negDist T H hE Fc q).Supp A) (k t : ℕ) :
    ∑ L ∈ admLists T par k,
        levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f)) L t
      ≤ k.choose t * (n : ℝ) ^ (k - t) * (2 * Λ + 2 * q.p * wmax) ^ t * jNormSq f
        + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) k * (negDist T H hE Fc q).infNormSq f := by
  obtain ⟨w₀⟩ : Nonempty W := ⟨par []⟩
  have hD0 := hD w₀
  have hΛ := hD0.occ_nonneg; have hW := hD0.wmax_nonneg; have hb' := hD0.b_nonneg
  have hp := q.pos
  have ha0 : 0 ≤ 2 * Λ + 2 * q.p * wmax := by positivity
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN := jNormSq_nonneg f
  have hc : 0 ≤ 2 * wmax * b' := by positivity
  have hna : 1 ≤ (n : ℝ) + (2 * Λ + 2 * q.p * wmax) := by linarith
  have hφ : ∀ J, 0 ≤ jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f) :=
    fun J => jNormSq_nonneg _
  induction k generalizing t with
  | zero =>
    rw [admLists_zero, sum_singleton, levSum_nil]
    split_ifs with ht
    · subst ht; simp [levTail]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [levTail]
  | succ k ih =>
    set a := 2 * Λ + 2 * q.p * wmax with ha
    set φ : List ι → ℝ := fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f)
    rw [sum_admLists_succ]
    -- the tail sum over one list
    have hTinf : ∀ L ∈ admLists T par k, ∀ s,
        levSum (fun J => (negDist T H hE Fc q).infNormSq (ordProd (negDist T H hE Fc q).condDiff J *
            f)) L s ≤ 8 ^ k * (negDist T H hE Fc q).infNormSq f := by
      intro L hL s
      rw [← length_of_mem_admLists hL]
      have := levSum_le_of_le (L := L) (by positivity : (0 : ℝ) ≤ 4 ^ L.length *
          (negDist T H hE Fc q).infNormSq f)
        (fun J hJ => (infNormSq_ordProd_condDiff_mul_le (negDist T H hE Fc q) J f).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
            (List.mem_sublists.1 hJ).length_le) hX)) s
      calc _ ≤ 2 ^ L.length * (4 ^ L.length * (negDist T H hE Fc q).infNormSq f) := this
        _ = 8 ^ L.length * (negDist T H hE Fc q).infNormSq f := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    have hcard := card_admLists_le_real (T := T) par k
    have hE1 : levTail wmax b' n a k * (negDist T H hE Fc q).infNormSq f * ((n : ℝ) + a)
          + 2 * wmax * b' * ((n : ℝ) ^ k * (8 ^ k * (negDist T H hE Fc q).infNormSq f))
        ≤ levTail wmax b' n a (k + 1) * (negDist T H hE Fc q).infNormSq f := by
      unfold levTail
      have hnk : (n : ℝ) ^ k ≤ ((n : ℝ) + a) ^ (k + 1) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k).trans
          (pow_le_pow_right₀ hna (Nat.le_succ k))
      have h8 : (0 : ℝ) ≤ 8 ^ k := by positivity
      have e : 2 * wmax * b' * (((k + 1 : ℕ) : ℝ) * 8 ^ (k + 1) * ((n : ℝ) + a) ^ (k + 1))
            * (negDist T H hE Fc q).infNormSq f
          = 2 * wmax * b' * ((k : ℝ) * 8 ^ k * ((n : ℝ) + a) ^ k) *
              (negDist T H hE Fc q).infNormSq f
              * ((n : ℝ) + a) * 8
            + 2 * wmax * b' * (8 ^ k * (negDist T H hE Fc q).infNormSq f) *
                (8 * ((n : ℝ) + a) ^ (k +
                1)) := by
        push_cast; ring
      rw [e]
      have k1 : 0 ≤ 2 * wmax * b' * ((k : ℝ) * 8 ^ k * ((n : ℝ) + a) ^ k) *
          (negDist T H hE Fc q).infNormSq f
          * ((n : ℝ) + a) := by positivity
      have k2 := mul_le_mul_of_nonneg_left (hnk.trans (by
        have : (0 : ℝ) ≤ ((n : ℝ) + a) ^ (k + 1) := by positivity
        linarith : ((n : ℝ) + a) ^ (k + 1) ≤ 8 * ((n : ℝ) + a) ^ (k + 1)))
        (by positivity : (0 : ℝ) ≤ 2 * wmax * b' * (8 ^ k * (negDist T H hE Fc q).infNormSq f))
      nlinarith
    rcases t with _ | t
    · -- level zero: `levSum φ (i :: L) 0 = levSum φ L 0`
      simp_rw [levSum_zero_cons]
      have h1 : ∑ L ∈ admLists T par k, ∑ _i ∈ T.star (par L), levSum φ L 0
          ≤ ∑ L ∈ admLists T par k, (n : ℝ) * levSum φ L 0 := by
        refine sum_le_sum fun L _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_star _)
          (levSum_nonneg hφ L 0)
      rw [← mul_sum] at h1
      have h2 := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.sub_zero] at h2 ⊢
      have hTk : 0 ≤ levTail wmax b' n a k *
          (negDist T H hE Fc q).infNormSq f := by unfold levTail; positivity
      have h3 : levTail wmax b' n a k * (negDist T H hE Fc q).infNormSq f * (n : ℝ)
          ≤ levTail wmax b' n a k * (negDist T H hE Fc q).infNormSq f * ((n : ℝ) + a) :=
        mul_le_mul_of_nonneg_left (by linarith) hTk
      have h4 : 0 ≤ 2 * wmax * b' * ((n : ℝ) ^ k * (8 ^ k * (negDist T H hE Fc q).infNormSq
          f)) := by positivity
      calc _ ≤ (n : ℝ) * ∑ L ∈ admLists T par k, levSum φ L 0 := h1
        _ ≤ (n : ℝ) * ((n : ℝ) ^ k * jNormSq f + levTail wmax b' n a k *
            (negDist T H hE Fc q).infNormSq f) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) ^ (k + 1) * jNormSq f + levTail wmax b' n a (k + 1) *
            (negDist T H hE Fc q).infNormSq f := by
            rw [pow_succ]; nlinarith
    · -- level `t + 1`: keep or drop the newest slot
      simp_rw [levSum_succ_cons, sum_add_distrib]
      have h1 : ∑ L ∈ admLists T par k, ∑ _i ∈ T.star (par L), levSum φ L (t + 1)
          ≤ (n : ℝ) * ∑ L ∈ admLists T par k, levSum φ L (t + 1) := by
        rw [mul_sum]
        refine sum_le_sum fun L _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_star _)
          (levSum_nonneg hφ L (t + 1))
      have h2 : ∑ L ∈ admLists T par k, ∑ i ∈ T.star (par L), levSum (fun J => φ (i :: J)) L t
          ≤ a * ∑ L ∈ admLists T par k, levSum φ L t
            + 2 * wmax * b' * ((n : ℝ) ^ k * (8 ^ k * (negDist T H hE Fc q).infNormSq f)) := by
        have hL : ∀ L ∈ admLists T par k,
            ∑ i ∈ T.star (par L), levSum (fun J => φ (i :: J)) L t
              ≤ a * levSum φ L t + 2 * wmax * b' * (8 ^ k * (negDist T H hE Fc q).infNormSq f) := by
          intro L hL
          rw [← levSum_finset_sum]
          refine (levSum_mono (ψ := fun J => a * φ J
            + 2 * wmax * b' * (negDist T H hE Fc q).infNormSq
                (ordProd (negDist T H hE Fc q).condDiff J
                * f)) fun J _ _ => ?_).trans ?_
          · have := sum_star_jNormSq_condDiff_le (par L) (hD (par L))
              (ordProd (negDist T H hE Fc q).condDiff J * f)
            simp only [φ, ordProd_cons, Matrix.mul_assoc]
            exact this
          · rw [levSum_add, levSum_const_mul, levSum_const_mul]
            have := hTinf L hL t
            have := mul_le_mul_of_nonneg_left this hc
            linarith
        refine (sum_le_sum hL).trans ?_
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        have : ((admLists T par k).card : ℝ) *
            (2 * wmax * b' * (8 ^ k * (negDist T H hE Fc q).infNormSq f))
            ≤ 2 * wmax * b' * ((n : ℝ) ^ k * (8 ^ k * (negDist T H hE Fc q).infNormSq f)) := by
          have h0 : 0 ≤ 2 * wmax * b' * (8 ^ k * (negDist T H hE Fc q).infNormSq f) := by positivity
          nlinarith
        linarith
      have ih1 := ih (t + 1)
      have ih0 := ih t
      have hk1 := mul_le_mul_of_nonneg_left ih1 (Nat.cast_nonneg n)
      have hk0 := mul_le_mul_of_nonneg_left ih0 ha0
      have hmain : (n : ℝ) * ((k.choose (t + 1) : ℝ) * (n : ℝ) ^ (k - (t + 1)) * a ^ (t + 1)
            * jNormSq f)
          + a * ((k.choose t : ℝ) * (n : ℝ) ^ (k - t) * a ^ t * jNormSq f)
          = ((k + 1).choose (t + 1) : ℝ) * (n : ℝ) ^ (k + 1 - (t + 1)) * a ^ (t + 1)
            * jNormSq f := by
        rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
        have := mul_choose_pow (n : ℝ) k t
        push_cast
        rw [pow_succ]
        linear_combination (a ^ t * a * jNormSq f) * this
      have hTk : 0 ≤ levTail wmax b' n a k *
          (negDist T H hE Fc q).infNormSq f := by unfold levTail; positivity
      nlinarith

/-- **(12), first estimate, on a forest family**: for `1 ≤ n` and every level `s`,
`∑_{(C, L)} ∑_{J ⊑ L, |J| = s} ‖D_J f‖² ≤ C(r, s) n^{r−s} aˢ ‖f‖² + levTail W b' n a r ‖f‖∞²`.
Divided by `n^r`, the coefficient of `‖f‖²` is `C(r, s) (a/n)ˢ`, which is `O(pˢ)` when
`a = O(np)`; the `‖f‖∞²` term is separate. -/
theorem ForestFamily.sum_levSum_le {r : ℕ} (F : ForestFamily T H r)
    (hD : ∀ w : W, DegreeBound (subCB T H hE Fc q) (T.vertWeight {w}) wmax G' b' Λ)
    (hn : 1 ≤ (n : ℝ)) (f : JVec (negDist T H hE Fc q).Supp A) (s : ℕ) :
    ∑ m ∈ F.mem, levSum (fun J => jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f)) m.2 s
      ≤ r.choose s * (n : ℝ) ^ (r - s) * (2 * Λ + 2 * q.p * wmax) ^ s * jNormSq f
        + levTail wmax b' n (2 * Λ + 2 * q.p * wmax) r * (negDist T H hE Fc q).infNormSq f :=
  (F.sum_le_sum_adm (fun L => levSum (fun J =>
      jNormSq (ordProd (negDist T H hE Fc q).condDiff J * f)) L s)
      fun L _ => levSum_nonneg (fun _ => jNormSq_nonneg _) L s).trans
    (sum_admLists_levSum_le hD hn F.par f r s)

end TwelveA

/-! ## (12): the second estimate -/

section TwelveB

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {hE : H.edgeFinset.Nonempty}
  {Fc : ExtraFamily T H} {q : Density} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G']
  {b b' d Λ R ν : ℝ}

theorem one_le_nu (hD : DegreeBound (subCB T H hE Fc q) (T.vertWeight ∅) wmax G' b' Λ)
    (hR : 1 ≤ R) (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) : 1 ≤ ν := by
  have := hD.occ_nonneg; have := hD.wmax_nonneg; have := q.pos
  have : 0 ≤ (2 * Λ + 2 * q.p * wmax + 1) / R := by positivity
  linarith

/-- `nineTail` is monotone in the power. -/
theorem nineTail_mono (hD : DegreeBound (subCB T H hE Fc q) (T.vertWeight ∅) wmax G' b' Λ)
    (hb : 0 ≤ b) (hν : 1 ≤ ν) {k r : ℕ} (hkr : k ≤ r) :
    nineTail q.p wmax b' Λ b ν k ≤ nineTail q.p wmax b' Λ b ν r := by
  have hZ : 0 ≤ powZ q.p wmax b' Λ b := powZ_nonneg (μ := subCB T H hE Fc q) hD hb
  have hΘ := one_le_powTheta (wmax := wmax) hν
  unfold nineTail
  have h1 : (k : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast
      hkr) 3
  have h2 : powTheta ν wmax ^ (2 * k) ≤ powTheta ν wmax ^ (2 * r) :=
    pow_le_pow_right₀ hΘ (by omega)
  have h3 : (0 : ℝ) ≤ powTheta ν wmax ^ (2 * k) := by positivity
  calc (k : ℝ) ^ 3 * powZ q.p wmax b' Λ b * powTheta ν wmax ^ (2 * k)
      ≤ (r : ℝ) ^ 3 * powZ q.p wmax b' Λ b * powTheta ν wmax ^ (2 * k) := by gcongr
    _ ≤ (r : ℝ) ^ 3 * powZ q.p wmax b' Λ b * powTheta ν wmax ^ (2 * r) := by gcongr

theorem forestKernel_nonneg (hD : DegreeBound (subCB T H hE Fc q) (T.vertWeight ∅) wmax G' b' Λ)
    (hb : 0 ≤ b) (hν : 1 ≤ ν) (r : ℕ) : 0 ≤ forestKernel q.p wmax b' Λ b ν r := by
  have hZ : 0 ≤ powZ q.p wmax b' Λ b := powZ_nonneg (μ := subCB T H hE Fc q) hD hb
  have hΘ := one_le_powTheta (wmax := wmax) hν
  have := hD.wmax_nonneg; have := hD.b_nonneg; have := q.pos
  unfold forestKernel nineTail
  have : (0 : ℝ) ≤ ν := by linarith
  positivity

/-- **One step of the second estimate of (12)** ([notes, p. 6]): with
`Y(k) = ∑_{L ∈ adm k} ⟨D_L f, F_{par L}^k D_L f⟩` (`F_{par L}` the resolvent of the stars of the
parents of `L`), for `k + 1 ≤ r ≤ v`,
`Y(k+1) ≤ 2^{r(r+1)} R Y(k) + 2^{r+1} R · forestKernel · (4n)^k ‖f‖∞²`. -/
theorem sum_admLists_re_jInner_succ_le (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) {r : ℕ} (hr : r ≤ Fintype.card V)
    (hsc : ν ^ (r - 2) ≤ R ^ 2) (par : List ι → W) (f : JVec (negDist T H hE Fc q).Supp A) {k : ℕ}
    (hk : k + 1 ≤ r) :
    ∑ L ∈ admLists T par (k + 1), (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
        (vertAvg T hE Fc q R (parSet par L) ^ (k + 1)
          * (ordProd (negDist T H hE Fc q).condDiff L * f))).re
      ≤ 2 ^ (r * (r + 1)) * R * ∑ L ∈ admLists T par k,
          (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
            (vertAvg T hE Fc q R (parSet par L) ^ k *
                (ordProd (negDist T H hE Fc q).condDiff L * f))).re
        + 2 ^ (r + 1) * R * forestKernel q.p wmax b' Λ b ν r * (4 * (n : ℝ)) ^ k
          * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hν1 : 1 ≤ ν := one_le_nu hD0e hR hν
  have hb := hF.star.b_nonneg
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hK0 := forestKernel_nonneg hD0e hb hν1 r
  have hsc1 : ν ^ (k - 1) ≤ R ^ 2 := (pow_le_pow_right₀ hν1 (by omega)).trans hsc
  have hsc2 : ν ^ (k - 2) ≤ R ^ 2 := (pow_le_pow_right₀ hν1 (by omega)).trans hsc
  rw [sum_admLists_succ]
  -- the coefficients
  set c11 : ℝ := 2 ^ (k / 2 + 2) - 1 with hc11
  have hc11a : 0 ≤ c11 := by
    have : (1 : ℝ) ≤ 2 ^ (k / 2 + 2) := one_le_pow₀ (by norm_num)
    linarith
  have hc11b : c11 ≤ 2 ^ (r + 1) := by
    have : (2 : ℝ) ^ (k / 2 + 2) ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hcoef : c11 * 2 ^ (k * (k + 2)) ≤ 2 ^ (r * (r + 1)) := by
    have h1 : c11 ≤ 2 ^ (k + 2) := by
      have : (2 : ℝ) ^ (k / 2 + 2) ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc c11 * 2 ^ (k * (k + 2)) ≤ 2 ^ (k + 2) * 2 ^ (k * (k + 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ ((k + 1) * (k + 2)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (r * (r + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hk (by omega))
  set e11 : ℝ := 2 ^ k * (k + 1) * ν ^ k
    * ((32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2) with he11
  have hbW : 0 ≤ 32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b' := by
    have := hD0e.wmax_nonneg; have := hD0e.b_nonneg; positivity
  have htail : c11 * R * nineTail q.p wmax b' Λ b ν k + e11
      ≤ 2 ^ (r + 1) * R * forestKernel q.p wmax b' Λ b ν r := by
    have h9 := nineTail_mono hD0e hb hν1 (by omega : k ≤ r)
    have h90 : 0 ≤ nineTail q.p wmax b' Λ b ν k := by
      have := powZ_nonneg (μ := subCB T H hE Fc q) hD0e hb
      have := one_le_powTheta (wmax := wmax) hν1
      unfold nineTail; positivity
    have he : e11 ≤ 2 ^ r * (r + 1) * ν ^ r * (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') := by
      have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
      have h1 : (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') / R ^ 2
          ≤ 32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b' := div_le_self hbW hR2
      have h2 : (2 : ℝ) ^ k ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : ((k : ℝ) + 1) ≤ r + 1 := by
        have : (k : ℝ) ≤ r := by exact_mod_cast (by omega : k ≤ r)
        linarith
      have h4 : ν ^ k ≤ ν ^ r := pow_le_pow_right₀ hν1 (by omega)
      rw [he11]
      have : (0 : ℝ) ≤ ν ^ k := by positivity
      have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      gcongr
    have hK : forestKernel q.p wmax b' Λ b ν r
        = nineTail q.p wmax b' Λ b ν r
          + 2 ^ r * (r + 1) * ν ^ r * (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') := rfl
    have hp2 : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
    have h5 : c11 * R * nineTail q.p wmax b' Λ b ν k
        ≤ 2 ^ (r + 1) * R * nineTail q.p wmax b' Λ b ν r := by
      have := mul_le_mul hc11b (mul_le_mul_of_nonneg_left h9 hR0.le)
        (mul_nonneg hR0.le h90) (by positivity)
      linarith [mul_assoc c11 R (nineTail q.p wmax b' Λ b ν k),
        mul_assoc ((2 : ℝ) ^ (r + 1)) R (nineTail q.p wmax b' Λ b ν r)]
    have h6 : e11 ≤ 2 ^ (r + 1) * R
        * (2 ^ r * (r + 1) * ν ^ r * (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b')) := by
      have h0 : 0 ≤ 2 ^ r * (r + 1) * ν ^ r * (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') := by
        have : (0 : ℝ) ≤ ν := by linarith
        positivity
      have : (1 : ℝ) ≤ 2 ^ (r + 1) * R := one_le_mul_of_one_le_of_one_le hp2 hR
      nlinarith
    rw [hK]
    nlinarith
  -- the bound for one list
  have hL : ∀ L ∈ admLists T par k,
      ∑ i ∈ T.star (par L), (jInner (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f)
          (vertAvg T hE Fc q R (parSet par (i :: L)) ^ (k + 1)
            * (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f))).re
        ≤ 2 ^ (r * (r + 1)) * R * (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
            (vertAvg T hE Fc q R (parSet par L) ^ k *
                (ordProd (negDist T H hE Fc q).condDiff L * f))).re
          + 2 ^ (r + 1) * R * forestKernel q.p wmax b' Λ b ν r
            * (negDist T H hE Fc q).infNormSq (ordProd (negDist T H hE Fc q).condDiff L * f) := by
    intro L hL
    set h := ordProd (negDist T H hE Fc q).condDiff L * f
    set Up := insert (par L) (parSet par L) with hUp
    have hUpc : Up.card ≤ Fintype.card V :=
      (card_insert_le _ _).trans ((Nat.succ_le_succ ((card_parSet_le par L).trans
        (length_of_mem_admLists hL).le)).trans (by omega))
    have hLc : (parSet par L).card ≤ Fintype.card V :=
      ((card_parSet_le par L).trans (length_of_mem_admLists hL).le).trans (by omega)
    have hwU := T.vertWeight_nonneg Up
    -- enlarge to the whole star: `sPow`
    have hS : ∑ i ∈ T.star (par L), (jInner (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f)
          (vertAvg T hE Fc q R (parSet par (i :: L)) ^ (k + 1)
            * (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f))).re
        ≤ sPow (negDist T H hE Fc q) R (T.vertWeight Up) (k + 1) h := by
      unfold sPow
      have e : ∀ i, (jInner (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f)
            (vertAvg T hE Fc q R (parSet par (i :: L)) ^ (k + 1)
              * (ordProd (negDist T H hE Fc q).condDiff (i :: L) * f))).re
          = (jInner ((negDist T H hE Fc q).condDiff i * h)
              (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ (k + 1) * ((negDist T H
                  hE Fc q).condDiff i * h))).re := by
        intro i
        rw [ordProd_cons, Matrix.mul_assoc, parSet_cons]
        rfl
      simp_rw [e]
      have hnn : ∀ i, 0 ≤ (jInner ((negDist T H hE Fc q).condDiff i * h)
          (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ (k + 1) *
              ((negDist T H hE Fc q).condDiff i * h))).re :=
        fun i => re_jInner_resolvent_pow_nonneg hR0 hwU (k + 1) _
      calc ∑ i ∈ T.star (par L), (jInner ((negDist T H hE Fc q).condDiff i * h)
            (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ (k + 1) *
                ((negDist T H hE Fc q).condDiff i * h))).re
          ≤ ∑ i ∈ T.star (par L), T.vertWeight Up i * (jInner ((negDist T H hE Fc q).condDiff i * h)
            (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ (k + 1) *
                ((negDist T H hE Fc q).condDiff i * h))).re :=
            sum_le_sum fun i hi => le_mul_of_one_le_left (hnn i)
              (T.one_le_vertWeight (mem_insert_self _ _) hi)
        _ ≤ ∑ i, T.vertWeight Up i * (jInner ((negDist T H hE Fc q).condDiff i * h)
            (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ (k + 1) *
                ((negDist T H hE Fc q).condDiff i * h))).re :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
              mul_nonneg (hwU i) (hnn i)
    -- (11) on the new parents
    have h11 : sPow (negDist T H hE Fc q) R (T.vertWeight Up) (k + 1) h
        ≤ c11 * R * (jInner h (resolvent R ((negDist T H hE Fc q).varOp
            (T.vertWeight Up)) ^ k * h)).re
          + e11 * (negDist T H hE Fc q).infNormSq h :=
      sPow_succ_le_of_degreeBound (hF.degree Up hUpc) (hF.star Up hUpc) hR hν k hsc1 h
    -- (9) back to the old parents
    have h9 : (jInner h (resolvent R ((negDist T H hE Fc q).varOp (T.vertWeight Up)) ^ k * h)).re
        ≤ 2 ^ (k * (k + 2)) * (jInner h (vertAvg T hE Fc q R (parSet par L) ^ k * h)).re
          + nineTail q.p wmax b' Λ b ν k * (negDist T H hE Fc q).infNormSq h :=
      re_jInner_resolvent_pow_le_partial (hF.degree Up hUpc) (hF.star Up hUpc)
        (T.vertWeight_nonneg _) (T.vertWeight_mono (subset_insert _ _)) hR hν k hsc2 h
    have hXh := (negDist T H hE Fc q).infNormSq_nonneg h
    have hY0 : 0 ≤ (jInner h (vertAvg T hE Fc q R (parSet par L) ^ k * h)).re :=
      re_jInner_resolvent_pow_nonneg hR0 (T.vertWeight_nonneg _) k h
    have k1 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hc11a hR0.le)
    have k2 : c11 * R * (2 ^ (k * (k + 2)) * (jInner h (vertAvg T hE Fc q R (parSet par L) ^ k *
        h)).re)
        ≤ 2 ^ (r * (r + 1)) * R * (jInner h (vertAvg T hE Fc q R (parSet par L) ^ k * h)).re := by
      have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hR0.le hY0)
      linarith [this]
    have k3 := mul_le_mul_of_nonneg_right htail hXh
    nlinarith
  refine (sum_le_sum hL).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsum : ∑ L ∈ admLists T par k, (negDist T H hE Fc q).infNormSq
      (ordProd (negDist T H hE Fc q).condDiff L * f)
      ≤ (4 * (n : ℝ)) ^ k * (negDist T H hE Fc q).infNormSq f := by
    calc ∑ L ∈ admLists T par k, (negDist T H hE Fc q).infNormSq
          (ordProd (negDist T H hE Fc q).condDiff L * f)
        ≤ ∑ _L ∈ admLists T par k, 4 ^ k *
            (negDist T H hE Fc q).infNormSq f := sum_le_sum fun L hL => by
          have := infNormSq_ordProd_condDiff_mul_le (negDist T H hE Fc q) L f
          rwa [length_of_mem_admLists hL] at this
      _ = (admLists T par k).card * (4 ^ k * (negDist T H hE Fc q).infNormSq f) := by rw [sum_const,
          nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ k * (4 ^ k * (negDist T H hE Fc q).infNormSq f) :=
          mul_le_mul_of_nonneg_right (card_admLists_le_real par k) (by positivity)
      _ = (4 * (n : ℝ)) ^ k * (negDist T H hE Fc q).infNormSq f := by rw [mul_pow]; ring
  have := mul_le_mul_of_nonneg_left hsum (by positivity :
    (0 : ℝ) ≤ 2 ^ (r + 1) * R * forestKernel q.p wmax b' Λ b ν r)
  linarith

/-- **The recursion solved**: for `k ≤ r ≤ v` and `1 ≤ n`,
`Y(k) ≤ 2^{k r(r+1)} R^k ‖f‖² + k 2^{k r(r+1)} R^k (4n)^k 2^{r+1} forestKernel ‖f‖∞²`. -/
theorem sum_admLists_re_jInner_le (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ)) {r : ℕ}
    (hr : r ≤ Fintype.card V) (hsc : ν ^ (r - 2) ≤ R ^ 2) (par : List ι → W)
    (f : JVec (negDist T H hE Fc q).Supp A) {k : ℕ} (hk : k ≤ r) :
    ∑ L ∈ admLists T par k, (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
        (vertAvg T hE Fc q R (parSet par L) ^ k *
            (ordProd (negDist T H hE Fc q).condDiff L * f))).re
      ≤ (2 ^ (r * (r + 1))) ^ k * R ^ k * jNormSq f
        + k * (2 ^ (r * (r + 1))) ^ k * R ^ k * (4 * (n : ℝ)) ^ k * 2 ^ (r + 1)
          * forestKernel q.p wmax b' Λ b ν r * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hν1 : 1 ≤ ν := one_le_nu hD0e hR hν
  have hK0 := forestKernel_nonneg hD0e hF.star.b_nonneg hν1 r
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  set K : ℝ := 2 ^ (r * (r + 1))
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  induction k with
  | zero =>
    rw [admLists_zero, sum_singleton]
    simp [parSet_nil, jInner_self]
  | succ k ih =>
    have hstep := sum_admLists_re_jInner_succ_le hF hR hν hr hsc par f hk
    have ih' := ih (by omega)
    set Yk := ∑ L ∈ admLists T par k, (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
        (vertAvg T hE Fc q R (parSet par L) ^ k *
            (ordProd (negDist T H hE Fc q).condDiff L * f))).re
    set Yk1 := ∑ L ∈ admLists T par (k + 1), (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
        (vertAvg T hE Fc q R (parSet par L) ^ (k + 1) * (ordProd (negDist T H hE Fc q).condDiff L *
            f))).re
    set T₀ := forestKernel q.p wmax b' Λ b ν r
    set N := jNormSq f
    have hN := jNormSq_nonneg f
    have h4n : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hKk : (1 : ℝ) ≤ K ^ k := one_le_pow₀ hK1
    have hRk : (1 : ℝ) ≤ R ^ k := one_le_pow₀ hR
    have h4k : (1 : ℝ) ≤ (4 * (n : ℝ)) ^ k := one_le_pow₀ h4n
    have h2r : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
    set P := K ^ k * R ^ k * (4 * (n : ℝ)) ^ k * 2 ^ (r + 1) * T₀ *
        (negDist T H hE Fc q).infNormSq f
    set Q := 2 ^ (r + 1) * R * T₀ * (4 * (n : ℝ)) ^ k * (negDist T H hE Fc q).infNormSq f
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    have hstep' : Yk1 ≤ K * R * Yk + Q := by
      simp only [Q]; linarith [hstep]
    have hKR : 0 ≤ K * R := by positivity
    have k1 := mul_le_mul_of_nonneg_left ih' hKR
    -- `Q ≤ K R (4n) P`
    have hQP : Q ≤ K * R * (4 * (n : ℝ)) * P := by
      have e : K * R * (4 * (n : ℝ)) * P = Q * (K ^ (k + 1) * R ^ k * (4 * (n : ℝ))) := by
        simp only [P, Q]; ring
      rw [e]
      have : (1 : ℝ) ≤ K ^ (k + 1) * R ^ k * (4 * (n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hRk) h4n
      nlinarith
    have hkP : (k : ℝ) * (K * R * P) ≤ (k : ℝ) * (K * R * (4 * (n : ℝ)) * P) := by
      have : K * R * P ≤ K * R * (4 * (n : ℝ)) * P := by
        have : 0 ≤ K * R * P := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
    have e1 : K * R * (K ^ k * R ^ k * N + k * K ^ k * R ^ k * (4 * (n : ℝ)) ^ k * 2 ^ (r + 1)
          * T₀ * (negDist T H hE Fc q).infNormSq f)
        = K ^ (k + 1) * R ^ (k + 1) * N + (k : ℝ) * (K * R * P) := by
      simp only [P]; ring
    have e2 : ((k + 1 : ℕ) : ℝ) * K ^ (k + 1) * R ^ (k + 1) * (4 * (n : ℝ)) ^ (k + 1) * 2 ^ (r + 1)
          * T₀ * (negDist T H hE Fc q).infNormSq f
        = (k : ℝ) * (K * R * (4 * (n : ℝ)) * P) + K * R * (4 * (n : ℝ)) * P := by
      simp only [P]; push_cast; ring
    rw [e2]
    linarith

/-- **(12), second estimate** ([notes, p. 6]): for a forest family with `r ≤ v`, `r ≤ 2c`,
`1 ≤ n`, `R ≥ 1`, `ν ≥ 1 + (a + 1)/R` and `ν^{r−2} ≤ R²`,
`∑_{(C, L)} ‖F_C^c D_L f‖² ≤ forestConst r · R^r ‖f‖² + forestTail … ‖f‖∞²`.
Divided by `n^r`, the coefficient of `‖f‖²` is `forestConst r · (R/n)^r`; the `‖f‖∞²` term is
separate. -/
theorem ForestFamily.sum_jNormSq_copyAvg_pow_le {r : ℕ} (F : ForestFamily T H r)
    (hF : ForestHyp T hE Fc q wmax G G' b b' d Λ) (hR : 1 ≤ R)
    (hν : 1 + (2 * Λ + 2 * q.p * wmax + 1) / R ≤ ν) (hn : 1 ≤ (n : ℝ))
    (hr : r ≤ Fintype.card V) (hsc : ν ^ (r - 2) ≤ R ^ 2) {c : ℕ} (hc : r ≤ 2 * c)
    (f : JVec (negDist T H hE Fc q).Supp A) :
    ∑ m ∈ F.mem, jNormSq (copyAvg T hE Fc q R m.1 ^ c
        * (ordProd (negDist T H hE Fc q).condDiff m.2 * f))
      ≤ forestConst r * R ^ r * jNormSq f
        + forestTail q.p wmax b' Λ b ν R n r * (negDist T H hE Fc q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  have hD0e := hF.degree ∅ (by simp)
  have hν1 : 1 ≤ ν := one_le_nu hD0e hR hν
  have hb := hF.star.b_nonneg
  have hK0 := forestKernel_nonneg hD0e hb hν1 r
  have hX := (negDist T H hE Fc q).infNormSq_nonneg f
  have hN := jNormSq_nonneg f
  set ψ : List ι → ℝ := fun L => (jInner (ordProd (negDist T H hE Fc q).condDiff L * f)
    (vertAvg T hE Fc q R (parSet F.par L) ^ r * (ordProd (negDist T H hE Fc q).condDiff L * f))).re
  set χ : List ι → ℝ := fun L => (negDist T H hE Fc q).infNormSq
      (ordProd (negDist T H hE Fc q).condDiff
      L * f)
  set t9 := nineTail q.p wmax b' Λ b ν r
  have ht9 : 0 ≤ t9 := by
    have := powZ_nonneg (μ := subCB T H hE Fc q) hD0e hb
    have := one_le_powTheta (wmax := wmax) hν1
    unfold t9 nineTail; positivity
  -- one member
  have hm : ∀ m ∈ F.mem, jNormSq (copyAvg T hE Fc q R m.1 ^ c *
      (ordProd (negDist T H hE Fc q).condDiff
      m.2 * f))
      ≤ 2 ^ (r * (r + 2)) * ψ m.2 + t9 * χ m.2 := by
    intro m hm
    have hVc := T.card_verts_le m.1.2
    have h1 : jNormSq (copyAvg T hE Fc q R m.1 ^ c *
        (ordProd (negDist T H hE Fc q).condDiff m.2 * f))
        ≤ (jInner (ordProd (negDist T H hE Fc q).condDiff m.2 * f)
            (resolvent R ((negDist T H hE Fc q).varOp
            (T.vertWeight (T.verts m.1.1))) ^ r *
                (ordProd (negDist T H hE Fc q).condDiff m.2 * f))).re :=
      jNormSq_resolvent_pow_le_re hR0 (T.vertWeight_nonneg _) hc _
    have h2 := re_jInner_resolvent_pow_le_partial (hF.degree _ hVc) (hF.star _ hVc)
      (T.vertWeight_nonneg _) (T.vertWeight_mono (F.parSet_subset hm)) hR hν r hsc
      (ordProd (negDist T H hE Fc q).condDiff m.2 * f)
    exact h1.trans h2
  have hψ : ∀ L, 0 ≤ ψ L := fun L => re_jInner_resolvent_pow_nonneg hR0 (T.vertWeight_nonneg _) r _
  have hχ : ∀ L, 0 ≤ χ L := fun L => (negDist T H hE Fc q).infNormSq_nonneg _
  have hsum := (sum_le_sum hm).trans (F.sum_le_sum_adm (fun L => 2 ^ (r * (r + 2)) * ψ L
    + t9 * χ L) fun L _ => by have := hψ L; have := hχ L; positivity)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hY := sum_admLists_re_jInner_le hF hR hν hn hr hsc F.par f (le_refl r)
  have hχs : ∑ L ∈ admLists T F.par r, χ L ≤ (4 * (n : ℝ)) ^ r *
      (negDist T H hE Fc q).infNormSq f := by
    calc ∑ L ∈ admLists T F.par r, χ L ≤ ∑ _L ∈ admLists T F.par r, 4 ^ r *
          (negDist T H hE Fc q).infNormSq f :=
          sum_le_sum fun L hL => by
            have := infNormSq_ordProd_condDiff_mul_le (negDist T H hE Fc q) L f
            rwa [length_of_mem_admLists hL] at this
      _ = (admLists T F.par r).card * (4 ^ r * (negDist T H hE Fc q).infNormSq
          f) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ r * (4 ^ r * (negDist T H hE Fc q).infNormSq f) :=
          mul_le_mul_of_nonneg_right (card_admLists_le_real F.par r) (by positivity)
      _ = (4 * (n : ℝ)) ^ r * (negDist T H hE Fc q).infNormSq f := by rw [mul_pow]; ring
  -- the constants
  set K : ℝ := 2 ^ (r * (r + 1))
  have hKc : 2 ^ (r * (r + 2)) * K ^ r ≤ forestConst r := by
    unfold forestConst
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hfc1 : (1 : ℝ) ≤ forestConst r := one_le_pow₀ (by norm_num)
  have hRr : (1 : ℝ) ≤ R ^ r := one_le_pow₀ hR
  have h4n : (1 : ℝ) ≤ (4 * (n : ℝ)) ^ r := one_le_pow₀ (by linarith)
  have h2r : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
  have ht9K : t9 ≤ forestKernel q.p wmax b' Λ b ν r := by
    have : 0 ≤ 2 ^ r * (r + 1) * ν ^ r * (32 * q.p ^ 2 * wmax ^ 3 * b + 2 * wmax * b') := by
      have := hD0e.wmax_nonneg; have := hD0e.b_nonneg; have := q.pos
      have : (0 : ℝ) ≤ ν := by linarith
      positivity
    unfold forestKernel; linarith
  set T₀ := forestKernel q.p wmax b' Λ b ν r
  have hA : 2 ^ (r * (r + 2)) * (K ^ r * R ^ r * jNormSq f)
      ≤ forestConst r * R ^ r * jNormSq f := by
    have := mul_le_mul_of_nonneg_right hKc (by positivity : (0 : ℝ) ≤ R ^ r * jNormSq f)
    linarith [this]
  have hB : 2 ^ (r * (r + 2)) * ((r : ℝ) * K ^ r * R ^ r * (4 * (n : ℝ)) ^ r * 2 ^ (r + 1) * T₀
        * (negDist T H hE Fc q).infNormSq f)
      ≤ (r : ℝ) * (forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r * T₀
        * (negDist T H hE Fc q).infNormSq f) := by
    have := mul_le_mul_of_nonneg_right hKc (by positivity : (0 : ℝ)
      ≤ (r : ℝ) * R ^ r * (4 * (n : ℝ)) ^ r * 2 ^ (r + 1) * T₀ * (negDist T H hE Fc q).infNormSq f)
    linarith [this]
  have hC : t9 * ((4 * (n : ℝ)) ^ r * (negDist T H hE Fc q).infNormSq f)
      ≤ forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r * T₀ *
          (negDist T H hE Fc q).infNormSq f := by
    have h1 : t9 * ((4 * (n : ℝ)) ^ r * (negDist T H hE Fc q).infNormSq f)
        ≤ T₀ * ((4 * (n : ℝ)) ^ r * (negDist T H hE Fc q).infNormSq f) :=
      mul_le_mul_of_nonneg_right ht9K (by positivity)
    have h2 : (1 : ℝ) ≤ forestConst r * 2 ^ (r + 1) * R ^ r :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfc1 h2r) hRr
    have h3 : 0 ≤ T₀ * ((4 * (n : ℝ)) ^ r * (negDist T H hE Fc q).infNormSq f) := by positivity
    nlinarith
  have hfin : forestTail q.p wmax b' Λ b ν R n r * (negDist T H hE Fc q).infNormSq f
      = (r : ℝ) * (forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r * T₀ *
          (negDist T H hE Fc q).infNormSq f)
        + forestConst r * 2 ^ (r + 1) * R ^ r * (4 * (n : ℝ)) ^ r * T₀ *
            (negDist T H hE Fc q).infNormSq f := by
    unfold forestTail; ring
  have k1 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 2 ^ (r * (r + 2)))
  have k2 := mul_le_mul_of_nonneg_left hχs ht9
  rw [hfin]
  have e : 2 ^ (r * (r + 2)) * (K ^ r * R ^ r * jNormSq f + (r : ℝ) * K ^ r * R ^ r
        * (4 * (n : ℝ)) ^ r * 2 ^ (r + 1) * T₀ * (negDist T H hE Fc q).infNormSq f)
      = 2 ^ (r * (r + 2)) * (K ^ r * R ^ r * jNormSq f)
        + 2 ^ (r * (r + 2)) * ((r : ℝ) * K ^ r * R ^ r * (4 * (n : ℝ)) ^ r * 2 ^ (r + 1) * T₀
          * (negDist T H hE Fc q).infNormSq f) := by ring
  linarith

end TwelveB

end Extra

empty_family sum_star_jNormSq_condDiff_le sum_admLists_levSum_le ForestFamily.sum_levSum_le
  one_le_nu nineTail_mono forestKernel_nonneg sum_admLists_re_jInner_succ_le
  sum_admLists_re_jInner_le ForestFamily.sum_jNormSq_copyAvg_pow_le

/-! ## The S4 families at `r = 2` -/

section S4

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **The parent map of an admissible family** of S4: `par [] = u` (the first slot is in the star
of `u`) and `par (i :: _) = v(i)` (the second slot is in the star of `v(i)`). -/
def AdmFamily.forestPar (J : AdmFamily T H) (L : List ι) : W := L.head?.elim J.u J.v

/-- **An admissible family of S4 is a forest family with `r = 2`**: the member `(C, [j, i])` for
the triple `(C, i, j)`, with `D_{[j, i]} = Dⱼ Dᵢ` (`i` first) and the family's own parents
`par [] = u`, `par [i] = v(i)`, for any parent function `v` of the family. -/
def AdmFamily.toForest (J : AdmFamily T H) : ForestFamily T H 2 where
  mem := J.triples.image fun t => (t.1, [t.2.2, t.2.1])
  par := J.forestPar
  adm := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
    have h0 : ([] : List ι) ∈ admLists T J.forestPar 0 := by
      rw [admLists_zero]; exact mem_singleton_self _
    have h1 : [t.2.1] ∈ admLists T J.forestPar 1 := cons_mem_admLists h0 (J.fst_mem_star t ht)
    exact cons_mem_admLists h1 (J.snd_mem_star t ht)
  sub := by
    intro m hm i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    exacts [J.snd_mem t ht, J.fst_mem t ht]
  nodup := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
    simpa using (J.fst_ne_snd t ht).symm
  injOn := by
    intro m₁ hm₁ m₂ hm₂ h
    obtain ⟨t₁, ht₁, rfl⟩ := mem_image.1 hm₁
    obtain ⟨t₂, ht₂, rfl⟩ := mem_image.1 hm₂
    simp only [List.cons.injEq, and_true] at h
    rw [J.injOn ht₁ ht₂ (Prod.ext h.2 h.1)]

/-- **Sums over `toForest`** are sums over the triples. -/
theorem AdmFamily.sum_toForest (J : AdmFamily T H) (φ : T.Copy H × List ι → ℝ) :
    ∑ m ∈ J.toForest.mem, φ m = ∑ t ∈ J.triples, φ (t.1, [t.2.2, t.2.1]) := by
  refine sum_image fun t₁ _ t₂ _ h => ?_
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
  exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

/-- `D_{[j, i]} = Dⱼ Dᵢ`. -/
theorem ordProd_pair {X : Type} [Fintype X] [DecidableEq X] (O : ι → Matrix X X ℂ) (i j : ι)
    (g : JVec X A) : ordProd O [j, i] * g = O j * (O i * g) := by
  simp [ordProd_cons, ordProd_nil, Matrix.mul_assoc]

end S4

end QuantumQueryProblems.FourCycle.Subgraph
