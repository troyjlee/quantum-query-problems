import QuantumQueryProblems.FourCycle.Subgraph.Tails

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: admissible families of copies

Milestone S4 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, first part: the admissible families
of [Ta, Definition 14] (milestone Q4, `Quadratic.Families`) for the copies of a pattern `H` in an
abstract host `T` (`Subgraph.Host`), and the two kinds of families of a queried slot `e` (notes,
`subgraph-interpolation.tex`, p. 8; plan, section 3).

**Triples and families.** A triple `(C, i, j)` is a copy `C` with an ordered pair of slots. An
admissible family (`AdmFamily`) is a finite set of triples with `i ≠ j` slots of `C`, a vertex
`u` that is an endpoint of every first slot, for each first slot `i` a vertex `v i` that is an
endpoint of every second slot paired with `i`, and `(C, i, j) ↦ (i, j)` injective. As in Q4,
`AdmFamily.sum_le_sum_star` sums a function of the ordered pair over a family by the stars of
`u` and `v i`, and a family has at most `n²` triples (`AdmFamily.card_le`), since stars have at
most `n` slots.

**Labelled families.** A role `r = (pa, ca, pb, cb)` (`Role`) names two distinct edges
`s(pa, ca)`, `s(pb, cb)` of `H` with roots `pa`, `pb` and children `ca`, `cb`, where
`pa ≠ cb` (`RoleOK`). For a slot `e` and an assignment `σ : V → W`, `labFamily T H e r σ` is the
set of triples `(C, i, j)`, `i, j ≠ e`, for which some labelling `f` of `H` in the host agrees
with `σ` off the two children, `C` is the copy of `f`, and `i`, `j` are the slots of
`f(s(pa, ca))`, `f(s(pb, cb))`. Its vertices are `u = σ(pa)` and `v i = σ(pb)`, or the other
endpoint of `i` when `pb = ca`. The labelling is recovered from `(i, j)`: its value at `ca` is
the other endpoint of `i`, then its value at `pb`, then at `cb` the other endpoint of `j`
(`labFamily`, whose fields are proved in `mem_labTriples` and below).

**The two kinds of families** (notes, p. 8). The index set `famIdx T H e 𝒵` consists of a role,
a pin set `Z ∈ 𝒵` of vertices of `H` disjoint from the two (distinct) children, and an
assignment `σ` that sends the children and `Z` to endpoints of `e` (`pins`). For
* `𝒵 = pinsA H`, the edges `{c₁, c₂}` of `H`: the families of the copies **through** `e`
  (`classA`), at most `16 v⁶ |W|^{v−4}` of them (`card_famIdx_pinsA_le`);
* `𝒵 = pinsB V`, the singletons `{z}`: the families of the copies **not through `e` that meet an
  endpoint of `e`** (`classB`), at most `8 v⁵ |W|^{v−3}` of them (`card_famIdx_pinsB_le`).

A copy of the second kind may contain both endpoints of `e`; its pairs then have covers pinned at
either endpoint (the two choices of the pinned endpoint). That is not the multiplicity of the
indexed sums over `famIdx`, which is larger: the values of `σ` at the two children are part of the
index but are ignored by `labTriples` (the labelling agrees with `σ` off the children), so every
occupied index of the second kind comes with at least four indices giving the same triples, and
every family of the first kind also occurs among the indices of the second kind (pin set `{c₁}`
with the same `σ`). The class sums need only one cover per pair and their terms are nonnegative,
so these multiplicities only make the upper bounds weaker.

**Coverage** (`cover_classA`, `cover_classB`). Every pair `S` of slots of a copy of `classA e`
other than `e`, and every pair of slots of a copy of `classB e`, is `{i, j}` for a triple
`(C, i, j)` of a family of its kind. The orientation of the pair comes from the rooting lemma
`exists_rooting`: of two distinct edges `α`, `β` of `H`, each with an endpoint outside a pin
predicate `Z`, one can be the first, with a child outside `Z`, and the other the second, with a
child outside `Z` and outside the first edge, unless `α = s(a, a')`, `β = s(a, b')` with `a'`,
`b'` pinned. For `classA` the pins are the endpoints of the edge `ε` of `H` sent to `e`, and the
exception is a triangle `a a' b'`: this is where `H` must be **triangle-free** (`H.CliqueFree 3`,
which `InterpHyp H d` gives for `d ≥ 2`: `InterpHyp.cliqueFree_three`). For `classB` the pin is
one vertex and the exception would force `α = β`.

**Summing over the covers** (`sum_cover_le`, `sum_coverPairs_le`, `sum_coverSlots_le`,
`sum_coverCopies_le`).
Each triple covers exactly one pair of one copy, so for nonnegative terms a sum over the copies
of a class and their pairs (or their slots, or the copies themselves, when each copy has at least
two slots in play) is at most the sum over all triples of all families of its kind. This replaces
the exact multiplicities of [Ta, Lemma 18] for rectangles.

**Pattern facts.** `four_le_card_of_cliqueFree`: a triangle-free pattern with at least three
edges has at least four vertices.
-/

open Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## Triples and admissible families -/

section Adm

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **An admissible family** of copies ([Ta, Definition 14] for the copies of `H` in the host):
a finite set of triples `(C, i, j)` (stored as `(C, (i, j))`) with `i ≠ j` slots of `C`, such that
(a) the vertex `u` is an endpoint of every first slot `i`;
(b) for each first slot `i`, the vertex `v i` is an endpoint of every second slot paired with `i`;
(c) the map `(C, i, j) ↦ (i, j)` is injective on the family. -/
structure AdmFamily where
  /-- The triples `(C, i, j)` of the family. -/
  triples : Finset (T.Copy H × ι × ι)
  /-- The vertex `u` of (a). -/
  u : W
  /-- The vertex `v i` of (b), for each first slot `i`. -/
  v : ι → W
  /-- The first slot is a slot of the copy. -/
  fst_mem : ∀ t ∈ triples, t.2.1 ∈ t.1.1
  /-- The second slot is a slot of the copy. -/
  snd_mem : ∀ t ∈ triples, t.2.2 ∈ t.1.1
  /-- The two slots are distinct. -/
  fst_ne_snd : ∀ t ∈ triples, t.2.1 ≠ t.2.2
  /-- (a): `u` is an endpoint of every first slot. -/
  fst_mem_star : ∀ t ∈ triples, t.2.1 ∈ T.star u
  /-- (b): `v i` is an endpoint of every second slot paired with the first slot `i`. -/
  snd_mem_star : ∀ t ∈ triples, t.2.2 ∈ T.star (v t.2.1)
  /-- (c): the map `(C, i, j) ↦ (i, j)` is injective on the family. -/
  injOn : Set.InjOn (fun t : T.Copy H × ι × ι => t.2) triples

namespace AdmFamily

variable {T H} (J : AdmFamily T H)

/-- `u` is a vertex of the copy of every triple. -/
theorem u_mem_verts {t : T.Copy H × ι × ι} (ht : t ∈ J.triples) : J.u ∈ T.verts t.1.1 :=
  T.mem_verts.2 ⟨t.2.1, J.fst_mem t ht, T.mem_star.1 (J.fst_mem_star t ht)⟩

/-- `v(i)` is a vertex of the copy of every triple with first slot `i`. -/
theorem v_mem_verts {t : T.Copy H × ι × ι} (ht : t ∈ J.triples) : J.v t.2.1 ∈ T.verts t.1.1 :=
  T.mem_verts.2 ⟨t.2.2, J.snd_mem t ht, T.mem_star.1 (J.snd_mem_star t ht)⟩

/-- **Summing over a family.** A function `ψ(i, j)` of the ordered pair that is nonnegative on
`B_u × B_{v(i)}` sums over the family to at most `∑_{i ∈ B_u} ∑_{j ∈ B_{v(i)}} ψ(i, j)`. -/
theorem sum_le_sum_star (ψ : ι → ι → ℝ) (hψ : ∀ i ∈ T.star J.u, ∀ j ∈ T.star (J.v i), 0 ≤ ψ i j) :
    ∑ t ∈ J.triples, ψ t.2.1 t.2.2 ≤ ∑ i ∈ T.star J.u, ∑ j ∈ T.star (J.v i), ψ i j := by
  set P : Finset (ι × ι) := (T.star J.u ×ˢ univ).filter fun ij => ij.2 ∈ T.star (J.v ij.1)
    with hP
  have h1 : ∑ t ∈ J.triples, ψ t.2.1 t.2.2 =
      ∑ ij ∈ J.triples.image fun t => t.2, ψ ij.1 ij.2 :=
    (sum_image (f := fun ij => ψ ij.1 ij.2) J.injOn).symm
  have h2 : (J.triples.image fun t => t.2) ⊆ P := by
    intro ij hij
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hij
    exact mem_filter.mpr ⟨mem_product.mpr ⟨J.fst_mem_star t ht, mem_univ _⟩, J.snd_mem_star t ht⟩
  have h3 : ∑ ij ∈ P, ψ ij.1 ij.2 = ∑ i ∈ T.star J.u, ∑ j ∈ T.star (J.v i), ψ i j := by
    rw [hP, sum_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_ite_mem, univ_inter]
  rw [h1, ← h3]
  refine sum_le_sum_of_subset_of_nonneg h2 fun ij hij _ => ?_
  obtain ⟨hij1, hij2⟩ := mem_filter.mp hij
  exact hψ ij.1 (mem_product.mp hij1).1 ij.2 hij2

/-- **Each first slot occurs at most `n` times.** For `φ ≥ 0` on `B_u`,
`∑_𝒥 φ(i) ≤ n ∑_{i ∈ B_u} φ(i)`. -/
theorem sum_fst_le (φ : ι → ℝ) (hφ : ∀ i ∈ T.star J.u, 0 ≤ φ i) :
    ∑ t ∈ J.triples, φ t.2.1 ≤ n * ∑ i ∈ T.star J.u, φ i := by
  refine (J.sum_le_sum_star (fun i _ => φ i) fun i hi _ _ => hφ i hi).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_star (J.v i)) (hφ i hi)

/-- **`|𝒥| ≤ n²`.** -/
theorem card_le : J.triples.card ≤ n ^ 2 := by
  have h := J.sum_le_sum_star (fun _ _ => (1 : ℝ)) fun _ _ _ _ => zero_le_one
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h' : (J.triples.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    refine h.trans ?_
    calc ∑ i ∈ T.star J.u, ((T.star (J.v i)).card : ℝ) ≤ ∑ _i ∈ T.star J.u, (n : ℝ) :=
          sum_le_sum fun i _ => by exact_mod_cast T.card_star (J.v i)
      _ = (T.star J.u).card * n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * n := by gcongr; exact_mod_cast T.card_star J.u
      _ = (n : ℝ) ^ 2 := by ring
  exact_mod_cast h'

end AdmFamily

end Adm

/-! ## Labelled families -/

namespace Host

variable (T : Host ι W n)

/-- **The other endpoint** of the slot `i` than `w` (and `w` itself if `w` is not an endpoint). -/
noncomputable def otherEnd (w : W) (i : ι) : W :=
  if h : w ∈ T.ends i then Sym2.Mem.other h else w

theorem otherEnd_spec {w : W} {i : ι} (h : w ∈ T.ends i) : s(w, T.otherEnd w i) = T.ends i := by
  unfold otherEnd
  split_ifs
  exact Sym2.other_spec _

/-- The endpoints of a slot, as a finset of host vertices. -/
noncomputable def endsSet (e : ι) : Finset W := univ.filter fun w => w ∈ T.ends e

theorem mem_endsSet {e : ι} {w : W} : w ∈ T.endsSet e ↔ w ∈ T.ends e := by
  simp [endsSet]

theorem card_endsSet_le (e : ι) : (T.endsSet e).card ≤ 2 := T.card_filter_mem_ends_le e

end Host

/-- **A role** `(pa, ca, pb, cb)`: two edges `s(pa, ca)` and `s(pb, cb)` of the pattern, with roots
`pa`, `pb` and children `ca`, `cb`. The components are `r.1 = pa`, `r.2.1 = ca`, `r.2.2.1 = pb`,
`r.2.2.2 = cb`. -/
abbrev Role (V : Type) : Type := V × V × V × V

section Labelled

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **A valid role**: `s(pa, ca)` and `s(pb, cb)` are distinct edges of `H`, and `pa ≠ cb`. -/
def RoleOK (r : Role V) : Prop :=
  H.Adj r.1 r.2.1 ∧ H.Adj r.2.2.1 r.2.2.2 ∧ s(r.1, r.2.1) ≠ s(r.2.2.1, r.2.2.2) ∧ r.1 ≠ r.2.2.2

instance (r : Role V) : Decidable (RoleOK H r) := by
  unfold RoleOK
  infer_instance

/-- **The triples of a labelled family**: the triples `(C, i, j)` with `i, j ≠ e` for which some
labelling `f` of `H` in the host agrees with `σ` off the children `ca`, `cb`, has copy `C`, and
sends `s(pa, ca)` to the slot `i` and `s(pb, cb)` to the slot `j`; empty unless the role is
valid. -/
noncomputable def labTriples (e : ι) (r : Role V) (σ : V → W) : Finset (T.Copy H × ι × ι) := by
  classical
  exact univ.filter fun t => t.2.1 ≠ e ∧ t.2.2 ≠ e ∧ RoleOK H r ∧
    ∃ f ∈ labelings H T.top, (∀ a, a ≠ r.2.1 → a ≠ r.2.2.2 → f a = σ a) ∧
      T.pull (copyOf H f) = t.1.1 ∧ T.ends t.2.1 = s(f r.1, f r.2.1) ∧
        T.ends t.2.2 = s(f r.2.2.1, f r.2.2.2)

variable {T H}

theorem mem_labTriples {e : ι} {r : Role V} {σ : V → W} {t : T.Copy H × ι × ι} :
    t ∈ labTriples T H e r σ ↔ t.2.1 ≠ e ∧ t.2.2 ≠ e ∧ RoleOK H r ∧
      ∃ f ∈ labelings H T.top, (∀ a, a ≠ r.2.1 → a ≠ r.2.2.2 → f a = σ a) ∧
        T.pull (copyOf H f) = t.1.1 ∧ T.ends t.2.1 = s(f r.1, f r.2.1) ∧
          T.ends t.2.2 = s(f r.2.2.1, f r.2.2.2) := by
  unfold labTriples
  simp only [mem_filter, mem_univ, true_and]

/-- The edge of a valid role lies in the copy of the labelling. -/
private lemma mem_pull_copyOf {f : V ↪ W} {a b : V} (h : H.Adj a b) {i : ι}
    (hi : T.ends i = s(f a, f b)) : i ∈ T.pull (copyOf H f) :=
  T.mem_pull.2 (hi ▸ copyOf_mem_edge h)

/-- The labelling agrees with `σ` at the root `pa`. -/
private lemma eq_at_root {r : Role V} {σ : V → W} (hr : RoleOK H r) {f : V ↪ W}
    (hf : ∀ a, a ≠ r.2.1 → a ≠ r.2.2.2 → f a = σ a) : f r.1 = σ r.1 :=
  hf r.1 hr.1.ne hr.2.2.2

/-- The labelling at `pb`: `σ(pb)` if `pb ≠ ca`. -/
private lemma eq_at_pb {r : Role V} {σ : V → W} (hr : RoleOK H r) {f : V ↪ W}
    (hf : ∀ a, a ≠ r.2.1 → a ≠ r.2.2.2 → f a = σ a) (h : r.2.2.1 ≠ r.2.1) :
    f r.2.2.1 = σ r.2.2.1 :=
  hf r.2.2.1 h hr.2.1.ne

variable (T H) in
/-- **The labelled family** of a slot `e`, a role `r` and an assignment `σ`
(`labTriples T H e r σ`), with `u = σ(pa)` and `v i = σ(pb)`, or the other endpoint of `i` than
`σ(pa)` when `pb = ca`. -/
noncomputable def labFamily (e : ι) (r : Role V) (σ : V → W) : AdmFamily T H where
  triples := labTriples T H e r σ
  u := σ r.1
  v i := if r.2.2.1 = r.2.1 then T.otherEnd (σ r.1) i else σ r.2.2.1
  fst_mem t ht := by
    obtain ⟨-, -, hr, f, -, -, hC, hi, -⟩ := mem_labTriples.1 ht
    exact hC ▸ mem_pull_copyOf hr.1 hi
  snd_mem t ht := by
    obtain ⟨-, -, hr, f, -, -, hC, -, hj⟩ := mem_labTriples.1 ht
    exact hC ▸ mem_pull_copyOf hr.2.1 hj
  fst_ne_snd t ht := by
    obtain ⟨-, -, hr, f, -, -, -, hi, hj⟩ := mem_labTriples.1 ht
    intro h
    have h' : Sym2.map f s(r.1, r.2.1) = Sym2.map f s(r.2.2.1, r.2.2.2) := by
      rw [Sym2.map_mk, Sym2.map_mk, ← hi, ← hj, h]
    exact hr.2.2.1 (Sym2.map.injective f.injective h')
  fst_mem_star t ht := by
    obtain ⟨-, -, hr, f, -, hf, -, hi, -⟩ := mem_labTriples.1 ht
    rw [T.mem_star, hi, ← eq_at_root hr hf]
    exact Sym2.mem_mk_left _ _
  snd_mem_star t ht := by
    obtain ⟨-, -, hr, f, -, hf, -, hi, hj⟩ := mem_labTriples.1 ht
    rw [T.mem_star, hj]
    split_ifs with hpb
    · have hmem : σ r.1 ∈ T.ends t.2.1 := by
        rw [hi, ← eq_at_root hr hf]
        exact Sym2.mem_mk_left _ _
      have h := T.otherEnd_spec hmem
      rw [hi, eq_at_root hr hf, Sym2.congr_right] at h
      rw [h, hpb]
      exact Sym2.mem_mk_left _ _
    · rw [← eq_at_pb hr hf hpb]
      exact Sym2.mem_mk_left _ _
  injOn t ht t' ht' h := by
    obtain ⟨-, -, hr, f, -, hf, hC, hi, hj⟩ := mem_labTriples.1 (mem_coe.1 ht)
    obtain ⟨-, -, -, f', -, hf', hC', hi', hj'⟩ := mem_labTriples.1 (mem_coe.1 ht')
    have h1 : t.2.1 = t'.2.1 := congrArg Prod.fst h
    have h2 : t.2.2 = t'.2.2 := congrArg Prod.snd h
    have hpa : f r.1 = f' r.1 := (eq_at_root hr hf).trans (eq_at_root hr hf').symm
    have hca : f r.2.1 = f' r.2.1 := by
      have := hi.symm.trans ((congrArg T.ends h1).trans hi')
      rwa [hpa, Sym2.congr_right] at this
    have hpb : f r.2.2.1 = f' r.2.2.1 := by
      by_cases hpc : r.2.2.1 = r.2.1
      · rw [hpc]
        exact hca
      · exact (eq_at_pb hr hf hpc).trans (eq_at_pb hr hf' hpc).symm
    have hcb : f r.2.2.2 = f' r.2.2.2 := by
      have := hj.symm.trans ((congrArg T.ends h2).trans hj')
      rwa [hpb, Sym2.congr_right] at this
    have hff : f = f' := by
      ext a
      by_cases ha : a = r.2.1
      · rw [ha]
        exact hca
      by_cases hb : a = r.2.2.2
      · rw [hb]
        exact hcb
      rw [hf a ha hb, hf' a ha hb]
    have hCC : t.1 = t'.1 := Subtype.ext (hC.symm.trans (hff ▸ hC'))
    exact Prod.ext hCC h

theorem mem_labFamily {e : ι} {r : Role V} {σ : V → W} {t : T.Copy H × ι × ι} :
    t ∈ (labFamily T H e r σ).triples ↔ t ∈ labTriples T H e r σ := Iff.rfl

/-- **Neither slot of a labelled family is `e`.** -/
theorem labFamily_ne {e : ι} {r : Role V} {σ : V → W} {t : T.Copy H × ι × ι}
    (ht : t ∈ (labFamily T H e r σ).triples) : t.2.1 ≠ e ∧ t.2.2 ≠ e :=
  ⟨(mem_labTriples.1 ht).1, (mem_labTriples.1 ht).2.1⟩

end Labelled

/-! ## The index sets of the two kinds -/

section Index

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The pinned vertices** of a role and a pin set: the two children and the pin set. -/
def pins (r : Role V) (Z : Finset V) : Finset V := insert r.2.1 (insert r.2.2.2 Z)

/-- The valid (role, pin set) pairs: a valid role with distinct children outside the pin set. -/
def roleSet (𝒵 : Finset (Finset V)) : Finset (Role V × Finset V) :=
  (univ ×ˢ 𝒵).filter fun rZ =>
    RoleOK H rZ.1 ∧ rZ.1.2.1 ≠ rZ.1.2.2.2 ∧ rZ.1.2.1 ∉ rZ.2 ∧ rZ.1.2.2.2 ∉ rZ.2

/-- **The family index set** of the slot `e` for the pin sets `𝒵`: a valid (role, pin set) pair
and an assignment that sends the pinned vertices to endpoints of `e`. -/
noncomputable def famIdx (e : ι) (𝒵 : Finset (Finset V)) :
    Finset (Σ _ : Role V × Finset V, V → W) :=
  (roleSet H 𝒵).sigma fun rZ =>
    Fintype.piFinset fun a => if a ∈ pins rZ.1 rZ.2 then T.endsSet e else univ

/-- **The pin sets of the first kind**: the edges `{c₁, c₂}` of `H`. -/
noncomputable def pinsA : Finset (Finset V) :=
  ((univ : Finset (V × V)).filter fun c => H.Adj c.1 c.2).image fun c => {c.1, c.2}

variable (V) in
/-- **The pin sets of the second kind**: the singletons `{z}`. -/
noncomputable def pinsB : Finset (Finset V) := univ.image fun z : V => {z}

/-- **The copies through `e`.** -/
noncomputable def classA (e : ι) : Finset (T.Copy H) := univ.filter fun C => e ∈ C.1

/-- **The copies not through `e` that meet an endpoint of `e`.** -/
noncomputable def classB (e : ι) : Finset (T.Copy H) :=
  univ.filter fun C => e ∉ C.1 ∧ ∃ w ∈ T.ends e, w ∈ T.verts C.1

variable {T H}

theorem card_pins {r : Role V} {Z : Finset V} (h1 : r.2.1 ≠ r.2.2.2) (h2 : r.2.1 ∉ Z)
    (h3 : r.2.2.2 ∉ Z) : (pins r Z).card = Z.card + 2 := by
  rw [pins, card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem h3]

/-- The number of assignments of one valid (role, pin set) pair: at most
`2^{|Z|+2} |W|^{v−|Z|−2}`. -/
private lemma card_piFinset_le (e : ι) {r : Role V} {Z : Finset V} (h1 : r.2.1 ≠ r.2.2.2)
    (h2 : r.2.1 ∉ Z) (h3 : r.2.2.2 ∉ Z) :
    (Fintype.piFinset fun a => if a ∈ pins r Z then T.endsSet e else univ).card
      ≤ 2 ^ (Z.card + 2) * Fintype.card W ^ (Fintype.card V - (Z.card + 2)) := by
  rw [Fintype.card_piFinset]
  calc ∏ a, (if a ∈ pins r Z then T.endsSet e else univ).card
      ≤ ∏ a, (if a ∈ pins r Z then 2 else Fintype.card W) := by
        refine prod_le_prod fun a _ => ?_
        split_ifs
        · exact T.card_endsSet_le e
        · exact (card_univ).le
    _ = 2 ^ (Z.card + 2) * Fintype.card W ^ (Fintype.card V - (Z.card + 2)) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, card_pins h1 h2 h3]
        congr 2
        have : (univ.filter fun a => a ∉ pins r Z) = (pins r Z)ᶜ := by
          ext a
          simp
        rw [this, card_compl, card_pins h1 h2 h3]

/-- **Counting the families**: if every pin set of `𝒵` has `k` vertices, there are at most
`v⁴ |𝒵| 2^{k+2} |W|^{v−k−2}` families. -/
theorem card_famIdx_le (e : ι) {𝒵 : Finset (Finset V)} {k : ℕ} (hk : ∀ Z ∈ 𝒵, Z.card = k) :
    (famIdx T H e 𝒵).card
      ≤ Fintype.card V ^ 4 * 𝒵.card
          * (2 ^ (k + 2) * Fintype.card W ^ (Fintype.card V - (k + 2))) := by
  rw [famIdx, card_sigma]
  calc ∑ rZ ∈ roleSet H 𝒵,
        (Fintype.piFinset fun a => if a ∈ pins rZ.1 rZ.2 then T.endsSet e else univ).card
      ≤ ∑ _rZ ∈ roleSet H 𝒵, 2 ^ (k + 2) * Fintype.card W ^ (Fintype.card V - (k + 2)) := by
        refine sum_le_sum fun rZ hrZ => ?_
        obtain ⟨hrZ, -, h1, h2, h3⟩ := mem_filter.1 hrZ
        rw [← hk rZ.2 (mem_product.1 hrZ).2]
        exact card_piFinset_le e h1 h2 h3
    _ = (roleSet H 𝒵).card * (2 ^ (k + 2) * Fintype.card W ^ (Fintype.card V - (k + 2))) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card V ^ 4 * 𝒵.card
          * (2 ^ (k + 2) * Fintype.card W ^ (Fintype.card V - (k + 2))) := by
        gcongr
        calc (roleSet H 𝒵).card ≤ (univ ×ˢ 𝒵).card := card_filter_le _ _
          _ = Fintype.card V ^ 4 * 𝒵.card := by
              rw [card_product, card_univ]
              simp only [Fintype.card_prod]
              ring

theorem card_pinsA_le : (pinsA H).card ≤ Fintype.card V ^ 2 :=
  card_image_le.trans ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_prod, sq]))

theorem card_of_mem_pinsA {Z : Finset V} (hZ : Z ∈ pinsA H) : Z.card = 2 := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hZ
  exact card_pair (mem_filter.1 hc).2.ne

theorem card_pinsB_le : (pinsB V).card ≤ Fintype.card V := card_image_le.trans (card_univ).le

theorem card_of_mem_pinsB {Z : Finset V} (hZ : Z ∈ pinsB V) : Z.card = 1 := by
  obtain ⟨z, -, rfl⟩ := mem_image.1 hZ
  exact card_singleton z

/-- **The families of the first kind**: at most `16 v⁶ |W|^{v−4}`. -/
theorem card_famIdx_pinsA_le (e : ι) :
    (famIdx T H e (pinsA H)).card
      ≤ 16 * Fintype.card V ^ 6 * Fintype.card W ^ (Fintype.card V - 4) := by
  refine (card_famIdx_le e fun Z hZ => card_of_mem_pinsA hZ).trans ?_
  calc Fintype.card V ^ 4 * (pinsA H).card
        * (2 ^ (2 + 2) * Fintype.card W ^ (Fintype.card V - (2 + 2)))
      ≤ Fintype.card V ^ 4 * Fintype.card V ^ 2
          * (2 ^ (2 + 2) * Fintype.card W ^ (Fintype.card V - (2 + 2))) := by
        gcongr
        exact card_pinsA_le
    _ = 16 * Fintype.card V ^ 6 * Fintype.card W ^ (Fintype.card V - 4) := by ring

/-- **The families of the second kind**: at most `8 v⁵ |W|^{v−3}`. -/
theorem card_famIdx_pinsB_le (e : ι) :
    (famIdx T H e (pinsB V)).card
      ≤ 8 * Fintype.card V ^ 5 * Fintype.card W ^ (Fintype.card V - 3) := by
  refine (card_famIdx_le e fun Z hZ => card_of_mem_pinsB hZ).trans ?_
  calc Fintype.card V ^ 4 * (pinsB V).card
        * (2 ^ (1 + 2) * Fintype.card W ^ (Fintype.card V - (1 + 2)))
      ≤ Fintype.card V ^ 4 * Fintype.card V
          * (2 ^ (1 + 2) * Fintype.card W ^ (Fintype.card V - (1 + 2))) := by
        gcongr
        exact card_pinsB_le
    _ = 8 * Fintype.card V ^ 5 * Fintype.card W ^ (Fintype.card V - 3) := by ring

end Index

/-! ## Rooting a pair of edges -/

section Rooting

variable {H : SimpleGraph V}

/-- A non-diagonal unordered pair all of whose elements lie in `β` is `β`. -/
private lemma eq_of_forall_mem {α β : Sym2 V} (hα : ¬α.IsDiag) (h : ∀ x ∈ α, x ∈ β) : α = β := by
  induction α using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h' => hα (Sym2.mk_isDiag_iff.2 h')
    exact ((Sym2.mem_and_mem_iff hab).1 ⟨h a (Sym2.mem_mk_left a b),
      h b (Sym2.mem_mk_right a b)⟩).symm

/-- **The rooting lemma.** For two distinct non-diagonal pairs `α`, `β` and a pin predicate `Z`
with an unpinned element in each, there is a role `(pa, ca, pb, cb)` orienting `(α, β)` or
`(β, α)` with both children unpinned, `cb ≠ ca` and `cb ≠ pa`, unless `α = s(a, a')` and
`β = s(a, b')` with `a'`, `b'` pinned (the hypothesis `hT` excludes this). -/
theorem exists_rooting {α β : Sym2 V} (hα : ¬α.IsDiag) (hβ : ¬β.IsDiag) (hαβ : α ≠ β)
    (Z : V → Prop) (hαZ : ∃ x ∈ α, ¬Z x) (hβZ : ∃ x ∈ β, ¬Z x)
    (hT : ∀ a a' b', s(a, a') = α → s(a, b') = β → Z a' → Z b' → False) :
    ∃ pa ca pb cb : V, ((s(pa, ca) = α ∧ s(pb, cb) = β) ∨ (s(pa, ca) = β ∧ s(pb, cb) = α)) ∧
      ¬Z ca ∧ ¬Z cb ∧ cb ≠ ca ∧ cb ≠ pa := by
  by_cases h1 : ∃ cb ∈ β, ¬Z cb ∧ cb ∉ α
  · obtain ⟨ca, hca, hZca⟩ := hαZ
    obtain ⟨cb, hcb, hZcb, hcbα⟩ := h1
    refine ⟨Sym2.Mem.other hca, ca, Sym2.Mem.other hcb, cb,
      Or.inl ⟨?_, ?_⟩, hZca, hZcb, ?_, ?_⟩
    · rw [Sym2.eq_swap]
      exact Sym2.other_spec hca
    · rw [Sym2.eq_swap]
      exact Sym2.other_spec hcb
    · rintro rfl
      exact hcbα hca
    · intro h
      exact hcbα (h ▸ Sym2.other_mem hca)
  by_cases h2 : ∃ cb ∈ α, ¬Z cb ∧ cb ∉ β
  · obtain ⟨ca, hca, hZca⟩ := hβZ
    obtain ⟨cb, hcb, hZcb, hcbβ⟩ := h2
    refine ⟨Sym2.Mem.other hca, ca, Sym2.Mem.other hcb, cb,
      Or.inr ⟨?_, ?_⟩, hZca, hZcb, ?_, ?_⟩
    · rw [Sym2.eq_swap]
      exact Sym2.other_spec hca
    · rw [Sym2.eq_swap]
      exact Sym2.other_spec hcb
    · rintro rfl
      exact hcbβ hca
    · intro h
      exact hcbβ (h ▸ Sym2.other_mem hca)
  push Not at h1 h2
  obtain ⟨a, ha, hZa⟩ := hαZ
  have haβ : a ∈ β := h2 a ha hZa
  have hA := Sym2.other_spec ha
  have hB := Sym2.other_spec haβ
  exfalso
  refine hT a (Sym2.Mem.other ha) (Sym2.Mem.other haβ) hA hB ?_ ?_
  · by_contra hZ
    have h' : Sym2.Mem.other ha ∈ β := h2 _ (Sym2.other_mem ha) hZ
    have hne : a ≠ Sym2.Mem.other ha := (Sym2.other_ne hα ha).symm
    exact hαβ (hA.symm.trans ((Sym2.mem_and_mem_iff hne).1 ⟨haβ, h'⟩).symm)
  · by_contra hZ
    have h' : Sym2.Mem.other haβ ∈ α := h1 _ (Sym2.other_mem haβ) hZ
    have hne : a ≠ Sym2.Mem.other haβ := (Sym2.other_ne hβ haβ).symm
    exact hαβ (((Sym2.mem_and_mem_iff hne).1 ⟨ha, h'⟩).trans hB)

/-- **Rooting against an edge of a triangle-free pattern** (the first kind): for three distinct
edges `α`, `β`, `ε` of `H`, the rooting lemma applies with the endpoints of `ε` pinned. -/
theorem exists_rooting_edge (hT : H.CliqueFree 3) {α β ε : Sym2 V} (hα : α ∈ H.edgeSet)
    (hβ : β ∈ H.edgeSet) (hε : ε ∈ H.edgeSet) (hαβ : α ≠ β) (hαε : α ≠ ε) (hβε : β ≠ ε) :
    ∃ pa ca pb cb : V, ((s(pa, ca) = α ∧ s(pb, cb) = β) ∨ (s(pa, ca) = β ∧ s(pb, cb) = α)) ∧
      ca ∉ ε ∧ cb ∉ ε ∧ cb ≠ ca ∧ cb ≠ pa := by
  have hαd := H.not_isDiag_of_mem_edgeSet hα
  have hβd := H.not_isDiag_of_mem_edgeSet hβ
  refine exists_rooting hαd hβd hαβ (· ∈ ε) ?_ ?_ ?_
  · by_contra h
    push Not at h
    exact hαε (eq_of_forall_mem hαd h)
  · by_contra h
    push Not at h
    exact hβε (eq_of_forall_mem hβd h)
  · intro a a' b' hA hB ha' hb'
    have hne : a' ≠ b' := by
      rintro rfl
      exact hαβ (hA.symm.trans hB)
    have hεe : ε = s(a', b') := (Sym2.mem_and_mem_iff hne).1 ⟨ha', hb'⟩
    have h1 : H.Adj a a' := (H.mem_edgeSet).1 (hA ▸ hα)
    have h2 : H.Adj a b' := (H.mem_edgeSet).1 (hB ▸ hβ)
    have h3 : H.Adj a' b' := (H.mem_edgeSet).1 (hεe ▸ hε)
    exact hT {a, a', b'} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

/-- **Rooting against a vertex** (the second kind): for two distinct edges `α`, `β` of `H`, the
rooting lemma applies with one vertex `z` pinned. -/
theorem exists_rooting_vertex {α β : Sym2 V} (hα : α ∈ H.edgeSet) (hβ : β ∈ H.edgeSet)
    (hαβ : α ≠ β) (z : V) :
    ∃ pa ca pb cb : V, ((s(pa, ca) = α ∧ s(pb, cb) = β) ∨ (s(pa, ca) = β ∧ s(pb, cb) = α)) ∧
      ca ≠ z ∧ cb ≠ z ∧ cb ≠ ca ∧ cb ≠ pa := by
  have hαd := H.not_isDiag_of_mem_edgeSet hα
  have hβd := H.not_isDiag_of_mem_edgeSet hβ
  have hex : ∀ γ : Sym2 V, ¬γ.IsDiag → ∃ x ∈ γ, ¬x = z := fun γ hγ => by
    induction γ using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := fun h => hγ (Sym2.mk_isDiag_iff.2 h)
      by_cases hx : x = z
      · exact ⟨y, Sym2.mem_mk_right x y, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
  refine exists_rooting hαd hβd hαβ (· = z) (hex α hαd) (hex β hβd) ?_
  intro a a' b' hA hB ha' hb'
  exact hαβ (hA.symm.trans (ha'.trans hb'.symm ▸ hB))

/-- **A triangle-free pattern with at least three edges has at least four vertices**: root two
of three distinct edges against the third. -/
theorem four_le_card_of_cliqueFree [DecidableRel H.Adj] (hT : H.CliqueFree 3)
    (hm : 3 ≤ H.edgeFinset.card) : 4 ≤ Fintype.card V := by
  obtain ⟨α, hα, β, hβ, ε, hε, hαβ, hαε, hβε⟩ := two_lt_card.1 (by omega : 2 < H.edgeFinset.card)
  rw [SimpleGraph.mem_edgeFinset] at hα hβ hε
  obtain ⟨pa, ca, pb, cb, -, hca, hcb, hcc, -⟩ := exists_rooting_edge hT hα hβ hε hαβ hαε hβε
  have hεd := H.not_isDiag_of_mem_edgeSet hε
  induction ε using Sym2.ind with
  | h c₁ c₂ =>
    have h12 : c₁ ≠ c₂ := fun h => hεd (Sym2.mk_isDiag_iff.2 h)
    rw [Sym2.mem_iff, not_or] at hca hcb
    calc 4 = ({ca, cb, c₁, c₂} : Finset V).card := by
          rw [card_insert_of_notMem (by simp [hcc.symm, hca.1, hca.2]),
            card_insert_of_notMem (by simp [hcb.1, hcb.2]), card_pair h12]
      _ ≤ Fintype.card V := card_le_univ _

end Rooting

/-! ## Coverage -/

section Coverage

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The slot of a copy is the image of an edge of the pattern under its labelling. -/
private lemma exists_adj_of_mem {f : V ↪ W} {C : Finset ι} (hC : T.pull (copyOf H f) = C) {k : ι}
    (hk : k ∈ C) : ∃ a b, H.Adj a b ∧ T.ends k = s(f a, f b) := by
  obtain ⟨e', he', hmap⟩ := mem_copyOf.1 (T.mem_pull.1 (hC ▸ hk))
  induction e' using Sym2.ind with
  | h a b => exact ⟨a, b, he', by rw [← hmap, Sym2.map_mk]⟩

/-- **The core of the coverage**: a labelling `f` of the copy `C`, two slots `i, j ≠ e` that are
the images of the edges of a valid role with distinct children outside a pin set `Z ∈ 𝒵`, whose
pins `f` sends to endpoints of `e`, give the triple `(C, i, j)` of a family of `famIdx T H e 𝒵`. -/
private lemma exists_famIdx {𝒵 : Finset (Finset V)} {e : ι} {C : T.Copy H} {f : V ↪ W}
    (hf : f ∈ labelings H T.top) (hC : T.pull (copyOf H f) = C.1) {i j : ι} (hie : i ≠ e)
    (hje : j ≠ e) {r : Role V} (hr : RoleOK H r) (hcc : r.2.1 ≠ r.2.2.2) {Z : Finset V}
    (hZ : Z ∈ 𝒵) (hcaZ : r.2.1 ∉ Z) (hcbZ : r.2.2.2 ∉ Z) (hZe : ∀ a ∈ Z, f a ∈ T.ends e)
    {w₀ : W} (hw₀ : w₀ ∈ T.ends e) (hi : T.ends i = s(f r.1, f r.2.1))
    (hj : T.ends j = s(f r.2.2.1, f r.2.2.2)) :
    ∃ x ∈ famIdx T H e 𝒵, (C, i, j) ∈ (labFamily T H e x.1.1 x.2).triples := by
  set σ : V → W := fun a => if a = r.2.1 ∨ a = r.2.2.2 then w₀ else f a with hσ
  refine ⟨⟨(r, Z), σ⟩, ?_, ?_⟩
  · refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hZ⟩, hr, hcc, hcaZ, hcbZ⟩, ?_⟩
    refine Fintype.mem_piFinset.2 fun a => ?_
    dsimp only
    split_ifs with ha
    · rw [T.mem_endsSet, hσ]
      dsimp only
      split_ifs with hac
      · exact hw₀
      · push Not at hac
        have : a ∈ Z := by
          simp only [pins, mem_insert] at ha
          tauto
        exact hZe a this
    · exact mem_univ _
  · refine mem_labTriples.2 ⟨hie, hje, hr, f, hf, fun a ha hb => ?_, hC, hi, hj⟩
    simp [hσ, ha, hb]

/-- **Coverage, first kind**: for a triangle-free pattern, every pair `S` of slots of a copy
through `e` other than `e` is `{i, j}` for a triple `(C, i, j)` of a family of the first kind. -/
theorem cover_classA (hT : H.CliqueFree 3) {e : ι} {C : T.Copy H} (heC : e ∈ C.1) {S : Finset ι}
    (hS : S ∈ (C.1.erase e).powersetCard 2) :
    ∃ x ∈ famIdx T H e (pinsA H), ∃ t ∈ (labFamily T H e x.1.1 x.2).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S := by
  obtain ⟨f, hf, hC⟩ := Host.mem_slotCopies.1 C.2
  obtain ⟨hSC, hS2⟩ := mem_powersetCard.1 hS
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hS2
  have hiC := hSC (mem_insert_self i {j})
  have hjC := hSC (mem_insert_of_mem (mem_singleton_self j))
  obtain ⟨hie, hiC⟩ := mem_erase.1 hiC
  obtain ⟨hje, hjC⟩ := mem_erase.1 hjC
  obtain ⟨a₁, a₂, ha, hai⟩ := exists_adj_of_mem hC hiC
  obtain ⟨b₁, b₂, hb, hbj⟩ := exists_adj_of_mem hC hjC
  obtain ⟨c₁, c₂, hc, hce⟩ := exists_adj_of_mem hC heC
  have hne : ∀ {k l : ι} {x₁ x₂ y₁ y₂ : V}, k ≠ l → T.ends k = s(f x₁, f x₂) →
      T.ends l = s(f y₁, f y₂) → s(x₁, x₂) ≠ s(y₁, y₂) := fun hkl hk hl h => by
    apply hkl
    apply T.ends_injective
    rw [hk, hl, ← Sym2.map_mk, ← Sym2.map_mk, h]
  obtain ⟨pa, ca, pb, cb, hor, hca, hcb, hcc, hcp⟩ :=
    exists_rooting_edge hT ha hb hc (hne hij hai hbj) (hne hie hai hce) (hne hje hbj hce)
  have hZe : ∀ a ∈ ({c₁, c₂} : Finset V), f a ∈ T.ends e := fun a ha' => by
    rw [hce]
    rcases mem_insert.1 ha' with rfl | ha'
    · exact Sym2.mem_mk_left _ _
    · rw [mem_singleton.1 ha']
      exact Sym2.mem_mk_right _ _
  have hZ : ({c₁, c₂} : Finset V) ∈ pinsA H :=
    mem_image.2 ⟨(c₁, c₂), mem_filter.2 ⟨mem_univ _, hc⟩, rfl⟩
  have hnZ : ∀ {x : V}, x ∉ s(c₁, c₂) → x ∉ ({c₁, c₂} : Finset V) := fun hx => by
    simpa [Sym2.mem_iff] using hx
  have hw₀ : f c₁ ∈ T.ends e := hZe c₁ (mem_insert_self _ _)
  have hmap : ∀ {x y : V} {k : ι}, T.ends k = s(f x, f y) → ∀ {u w : V}, s(u, w) = s(x, y) →
      T.ends k = s(f u, f w) := fun hk u w h => by
    rw [hk, ← Sym2.map_mk, ← Sym2.map_mk, h]
  have hadj : ∀ {x y u w : V}, H.Adj x y → s(u, w) = s(x, y) → H.Adj u w := fun hxy h =>
    (H.mem_edgeSet).1 (h ▸ hxy)
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hr : RoleOK H (pa, ca, pb, cb) :=
      ⟨hadj ha h1, hadj hb h2, h1.trans_ne ((hne hij hai hbj).trans_eq h2.symm), hcp.symm⟩
    obtain ⟨x, hx, ht⟩ := exists_famIdx hf hC hie hje hr hcc.symm hZ (hnZ hca) (hnZ hcb) hZe hw₀
      (hmap hai h1) (hmap hbj h2)
    exact ⟨x, hx, _, ht, rfl, rfl⟩
  · have hr : RoleOK H (pa, ca, pb, cb) :=
      ⟨hadj hb h1, hadj ha h2, h1.trans_ne ((hne hij hai hbj).symm.trans_eq h2.symm), hcp.symm⟩
    obtain ⟨x, hx, ht⟩ := exists_famIdx hf hC hje hie hr hcc.symm hZ (hnZ hca) (hnZ hcb) hZe hw₀
      (hmap hbj h1) (hmap hai h2)
    exact ⟨x, hx, _, ht, rfl, pair_comm j i⟩

/-- **Coverage, second kind**: every pair `S` of slots of a copy not through `e` that contains an
endpoint `w` of `e` is `{i, j}` for a triple `(C, i, j)` of a family of the second kind. -/
theorem cover_classB {e : ι} {C : T.Copy H} (heC : e ∉ C.1) {w : W} (hw : w ∈ T.ends e)
    (hwC : w ∈ T.verts C.1) {S : Finset ι} (hS : S ∈ C.1.powersetCard 2) :
    ∃ x ∈ famIdx T H e (pinsB V), ∃ t ∈ (labFamily T H e x.1.1 x.2).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S := by
  obtain ⟨f, hf, hC⟩ := Host.mem_slotCopies.1 C.2
  obtain ⟨hSC, hS2⟩ := mem_powersetCard.1 hS
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hS2
  have hiC := hSC (mem_insert_self i {j})
  have hjC := hSC (mem_insert_of_mem (mem_singleton_self j))
  have hie : i ≠ e := fun h => heC (h ▸ hiC)
  have hje : j ≠ e := fun h => heC (h ▸ hjC)
  obtain ⟨a₁, a₂, ha, hai⟩ := exists_adj_of_mem hC hiC
  obtain ⟨b₁, b₂, hb, hbj⟩ := exists_adj_of_mem hC hjC
  -- the vertex `z` of `H` sent to `w`
  obtain ⟨k, hk, hwk⟩ := T.mem_verts.1 hwC
  obtain ⟨d₁, d₂, -, hdk⟩ := exists_adj_of_mem hC hk
  obtain ⟨z, hz⟩ : ∃ z, f z = w := by
    rw [hdk, Sym2.mem_iff] at hwk
    rcases hwk with h | h
    · exact ⟨d₁, h.symm⟩
    · exact ⟨d₂, h.symm⟩
  have hne : ∀ {k l : ι} {x₁ x₂ y₁ y₂ : V}, k ≠ l → T.ends k = s(f x₁, f x₂) →
      T.ends l = s(f y₁, f y₂) → s(x₁, x₂) ≠ s(y₁, y₂) := fun hkl hk hl h => by
    apply hkl
    apply T.ends_injective
    rw [hk, hl, ← Sym2.map_mk, ← Sym2.map_mk, h]
  obtain ⟨pa, ca, pb, cb, hor, hca, hcb, hcc, hcp⟩ :=
    exists_rooting_vertex ha hb (hne hij hai hbj) z
  have hZe : ∀ a ∈ ({z} : Finset V), f a ∈ T.ends e := fun a ha' => by
    rw [mem_singleton.1 ha', hz]
    exact hw
  have hZ : ({z} : Finset V) ∈ pinsB V := mem_image.2 ⟨z, mem_univ _, rfl⟩
  have hmap : ∀ {x y : V} {k : ι}, T.ends k = s(f x, f y) → ∀ {u w : V}, s(u, w) = s(x, y) →
      T.ends k = s(f u, f w) := fun hk u w h => by
    rw [hk, ← Sym2.map_mk, ← Sym2.map_mk, h]
  have hadj : ∀ {x y u w : V}, H.Adj x y → s(u, w) = s(x, y) → H.Adj u w := fun hxy h =>
    (H.mem_edgeSet).1 (h ▸ hxy)
  have hca' : ca ∉ ({z} : Finset V) := by simpa using hca
  have hcb' : cb ∉ ({z} : Finset V) := by simpa using hcb
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hr : RoleOK H (pa, ca, pb, cb) :=
      ⟨hadj ha h1, hadj hb h2, h1.trans_ne ((hne hij hai hbj).trans_eq h2.symm), hcp.symm⟩
    obtain ⟨x, hx, ht⟩ := exists_famIdx hf hC hie hje hr hcc.symm hZ hca' hcb' hZe hw
      (hmap hai h1) (hmap hbj h2)
    exact ⟨x, hx, _, ht, rfl, rfl⟩
  · have hr : RoleOK H (pa, ca, pb, cb) :=
      ⟨hadj hb h1, hadj ha h2, h1.trans_ne ((hne hij hai hbj).symm.trans_eq h2.symm), hcp.symm⟩
    obtain ⟨x, hx, ht⟩ := exists_famIdx hf hC hje hie hr hcc.symm hZ hca' hcb' hZe hw
      (hmap hbj h1) (hmap hai h2)
    exact ⟨x, hx, _, ht, rfl, pair_comm j i⟩

end Coverage

/-! ## Summing over the covers -/

section CoverSums

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] {κ : Type}

/-- **Each triple covers one pair of one copy.** For `φ ≥ 0`, summing over the copies of `𝒦`,
the pairs of `U C`, and the triples covering `(C, S)` gives at most the sum over all triples of
all families. -/
theorem sum_cover_le (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι) (φ : T.Copy H × ι × ι → ℝ) (hφ : ∀ t, 0 ≤ φ t) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard 2,
        ∑ x ∈ (I.sigma fun k => (F k).triples).filter
          (fun x => x.2.1 = C ∧ ({x.2.2.1, x.2.2.2} : Finset ι) = S), φ x.2
      ≤ ∑ k ∈ I, ∑ t ∈ (F k).triples, φ t := by
  classical
  set X := I.sigma fun k => (F k).triples with hX
  set key : (Σ _ : κ, T.Copy H × ι × ι) → T.Copy H × Finset ι :=
    fun x => (x.2.1, {x.2.2.1, x.2.2.2}) with hkey
  set P := (𝒦 ×ˢ (univ : Finset (Finset ι))).filter fun p => p.2 ∈ (U p.1).powersetCard 2
    with hP
  have h1 : ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard 2,
        ∑ x ∈ X.filter (fun x => x.2.1 = C ∧ ({x.2.2.1, x.2.2.2} : Finset ι) = S), φ x.2
      = ∑ p ∈ P, ∑ x ∈ X.filter (fun x => key x = p), φ x.2 := by
    rw [sum_finset_product P 𝒦 (fun C => (U C).powersetCard 2) (fun p => by
      simp only [hP, mem_filter, mem_product, mem_univ, and_true])]
    refine sum_congr rfl fun C _ => sum_congr rfl fun S _ => ?_
    exact sum_congr (filter_congr fun x _ => by simp only [hkey, Prod.ext_iff]) fun _ _ => rfl
  rw [h1]
  calc ∑ p ∈ P, ∑ x ∈ X.filter (fun x => key x = p), φ x.2
      = ∑ p ∈ P, ∑ x ∈ (X.filter fun x => key x ∈ P).filter (fun x => key x = p), φ x.2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [filter_filter]
        congr 1
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨hx, hxp⟩
          exact ⟨hx, hxp ▸ hp, hxp⟩
        · rintro ⟨hx, -, hxp⟩
          exact ⟨hx, hxp⟩
    _ = ∑ x ∈ X.filter (fun x => key x ∈ P), φ x.2 :=
        sum_fiberwise_of_maps_to (fun x hx => (mem_filter.1 hx).2) _
    _ ≤ ∑ x ∈ X, φ x.2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hφ _
    _ = ∑ k ∈ I, ∑ t ∈ (F k).triples, φ t := sum_sigma _ _ _

/-- **Summing over the covered pairs.** If every pair of `U C` (`C ∈ 𝒦`) is covered by a triple
of a family of `I`, and `χ(C, {i, j}) ≤ φ(C, i, j)` for every triple, then
`∑_{C ∈ 𝒦} ∑_{S ⊆ U C, |S| = 2} χ(C, S) ≤ ∑_{k ∈ I} ∑_{t ∈ F k} φ(t)`, for `φ ≥ 0`. -/
theorem sum_coverPairs_le (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I, ∃ t ∈ (F k).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S)
    (χ : T.Copy H → Finset ι → ℝ) (φ : T.Copy H × ι × ι → ℝ) (hφ : ∀ t, 0 ≤ φ t)
    (hχφ : ∀ k ∈ I, ∀ t ∈ (F k).triples, χ t.1 {t.2.1, t.2.2} ≤ φ t) :
    ∑ C ∈ 𝒦, ∑ S ∈ (U C).powersetCard 2, χ C S ≤ ∑ k ∈ I, ∑ t ∈ (F k).triples, φ t := by
  refine le_trans ?_ (sum_cover_le I F 𝒦 U φ hφ)
  refine sum_le_sum fun C hC => sum_le_sum fun S hS => ?_
  obtain ⟨k, hk, t, ht, rfl, rfl⟩ := hcov C hC S hS
  have hmem : (⟨k, t⟩ : Σ _ : κ, T.Copy H × ι × ι) ∈ (I.sigma fun k => (F k).triples).filter
      (fun x => x.2.1 = t.1 ∧ ({x.2.2.1, x.2.2.2} : Finset ι) = {t.2.1, t.2.2}) :=
    mem_filter.2 ⟨mem_sigma.2 ⟨hk, ht⟩, rfl, rfl⟩
  exact (hχφ k hk t ht).trans (single_le_sum (f := fun x : Σ _ : κ, T.Copy H × ι × ι => φ x.2)
    (fun x _ => hφ x.2) hmem)

/-- A nonnegative function on a set `U` of at least two elements sums to at most its sum over the
pairs of `U`, each pair counted with both its elements. -/
theorem sum_le_sum_powersetCard_two {U : Finset ι} (hU : 2 ≤ U.card) (ψ : ι → ℝ)
    (hψ : ∀ i, 0 ≤ ψ i) : ∑ i ∈ U, ψ i ≤ ∑ S ∈ U.powersetCard 2, ∑ i ∈ S, ψ i := by
  have h : ∀ S ∈ U.powersetCard 2, ∑ i ∈ S, ψ i = ∑ i ∈ U, if i ∈ S then ψ i else 0 :=
    fun S hS => by
      rw [sum_ite_mem, inter_eq_right.2 (mem_powersetCard.1 hS).1]
  rw [sum_congr rfl h, sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < U.card) i
  have hS : ({i, j} : Finset ι) ∈ U.powersetCard 2 :=
    mem_powersetCard.2 ⟨insert_subset hi (singleton_subset_iff.2 hj), card_pair hji.symm⟩
  have := single_le_sum (f := fun S => if i ∈ S then ψ i else 0)
    (fun S _ => by split_ifs <;> simp [hψ i]) hS
  simpa using this

/-- **Summing over the slots of the covered copies.** If every copy of `𝒦` has at least two slots
in `U C` and every pair of them is covered, then for `ψ ≥ 0`
`∑_{C ∈ 𝒦} ∑_{i ∈ U C} ψ(C, i) ≤ ∑_{k ∈ I} ∑_{(C, i, j) ∈ F k} (ψ(C, i) + ψ(C, j))`. -/
theorem sum_coverSlots_le (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι) (hU : ∀ C ∈ 𝒦, 2 ≤ (U C).card)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I, ∃ t ∈ (F k).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S)
    (ψ : T.Copy H → ι → ℝ) (hψ : ∀ C i, 0 ≤ ψ C i) :
    ∑ C ∈ 𝒦, ∑ i ∈ U C, ψ C i
      ≤ ∑ k ∈ I, ∑ t ∈ (F k).triples, (ψ t.1 t.2.1 + ψ t.1 t.2.2) := by
  refine (sum_le_sum fun C hC => sum_le_sum_powersetCard_two (hU C hC) (ψ C) (hψ C)).trans ?_
  refine sum_coverPairs_le I F 𝒦 U hcov (fun C S => ∑ i ∈ S, ψ C i) _
    (fun t => add_nonneg (hψ _ _) (hψ _ _)) fun k _ t ht => ?_
  rw [sum_pair ((F k).fst_ne_snd t ht)]

/-- **Summing over the covered copies.** If every copy of `𝒦` has at least two slots in `U C` and
every pair of them is covered, then for `φ ≥ 0`, `∑_{C ∈ 𝒦} φ(C) ≤ ∑_{k ∈ I} ∑_{t ∈ F k} φ(t.1)`. -/
theorem sum_coverCopies_le (I : Finset κ) (F : κ → AdmFamily T H) (𝒦 : Finset (T.Copy H))
    (U : T.Copy H → Finset ι) (hU : ∀ C ∈ 𝒦, 2 ≤ (U C).card)
    (hcov : ∀ C ∈ 𝒦, ∀ S ∈ (U C).powersetCard 2, ∃ k ∈ I, ∃ t ∈ (F k).triples,
      t.1 = C ∧ ({t.2.1, t.2.2} : Finset ι) = S)
    (φ : T.Copy H → ℝ) (hφ : ∀ C, 0 ≤ φ C) :
    ∑ C ∈ 𝒦, φ C ≤ ∑ k ∈ I, ∑ t ∈ (F k).triples, φ t.1 := by
  refine le_trans ?_ (sum_coverPairs_le I F 𝒦 U hcov (fun C _ => φ C) (fun t => φ t.1)
    (fun t => hφ _) fun _ _ _ _ => le_rfl)
  refine sum_le_sum fun C hC => ?_
  obtain ⟨S, hS⟩ := powersetCard_nonempty.2 (hU C hC)
  exact single_le_sum (f := fun _ => φ C) (fun _ _ => hφ C) hS

end CoverSums

/-! ## Interpolation hypotheses give triangle-freeness -/

section Triangle

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- **`InterpHyp H d` with `d ≥ 2` makes `H` triangle-free**: three edges of a triangle span a
cycle, but every three edges of `H` are acyclic. -/
theorem InterpHyp.cliqueFree_three {d : ℕ} (hH : InterpHyp H d) (hd : 2 ≤ d) : H.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  set J : Finset (Sym2 V) := {s(a, b), s(b, c), s(a, c)}
  have hJ : J ⊆ H.edgeFinset := by
    intro x hx
    simp only [J, mem_insert, mem_singleton] at hx
    rw [SimpleGraph.mem_edgeFinset]
    rcases hx with rfl | rfl | rfl
    · exact hab
    · exact hbc
    · exact hac
  have hac' := hH.acyclic J hJ (card_le_three.trans (by omega))
  have hbr := SimpleGraph.isAcyclic_iff_forall_isBridge.1 hac'
    (e := s(a, b)) (by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨by simp [J], by simpa using hab.ne⟩)
  apply SimpleGraph.isBridge_iff.1 hbr
  have hG : ∀ {x y : V}, s(x, y) ∈ J → s(x, y) ≠ s(a, b) → x ≠ y →
      ((SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).deleteEdges {s(a, b)}).Adj x y :=
    fun hxy hne hxy' => by
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨hxy, hxy'⟩, hne⟩
  have h1 : ((SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).deleteEdges {s(a, b)}).Adj a c :=
    hG (by simp [J]) (fun h => hbc.ne (Sym2.congr_right.1 h).symm) hac.ne
  have h2 : ((SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).deleteEdges {s(a, b)}).Adj c b :=
    hG (by simp [J, Sym2.eq_swap]) (fun h => by
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hac.ne h.symm
      · exact hab.ne h.symm) hbc.ne.symm
  exact h1.reachable.trans h2.reachable

end Triangle

end QuantumQueryProblems.FourCycle.Subgraph
