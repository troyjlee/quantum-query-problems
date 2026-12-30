import QuantumQueryProblems.FourCycle.Lower.RectangleSums

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Admissible families ([Ta, Definition 14, Lemma 18])

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). A **triple** `(C, i, j)` (`Triple n`) is a rectangle `C` with an ordered
pair `(i, j)` of slots. An **admissible family** ([Ta, Definition 14], `AdmFamily`) is a finite
set of triples, `i ≠ j` slots of `C`, with
* (a) a vertex `u` that is an endpoint of every first slot `i` (`i ∈ B_u`, `star u`);
* (b) for each first slot `i` a vertex `v(i)` that is an endpoint of every second slot `j`
  paired with `i`;
* (c) the map `(C, i, j) ↦ (i, j)` injective on the family.

The vertices `u` and `v(i)` may coincide, and a rectangle may occur in several triples, with
different ordered pairs.

[Ta, Lemma 18] organizes the pairs of slots of the rectangles meeting the queried edge
`e = (u, v)` into admissible families none of whose slots is `e`:
* **(a)** For `C = {u, r} × {v, b}` through `e` (`rectThrough e`) put `a = (u, b)`,
  `a′ = (r, v)`, `a″ = (r, b)`. The three pairs of `C ∖ {e}` in the orders `(a, a′)`, `(a, a″)`,
  `(a′, a″)` form three families `throughFamily e k`, `k : Fin 3`, with first and second
  vertices `(u, v)`, `(u, b)`, `(v, r)`.
* **(b)** For `C = {u, r} × {b, c}` with `b < c` in `𝓑_u` (`oneEndRow u v`: `u` a row of `C`,
  `v` not a column) put `A = (u, b)`, `B = (u, c)`, `D = (r, b)`, `E = (r, c)`. The six pairs of
  `C` in the orders `(A, B)`, `(D, E)`, `(A, D)`, `(B, E)`, `(A, E)`, `(B, D)` of [Ta, Table 2],
  one family for each row `k : Fin 6` of the table and each value `s : Fin n` of its fixed
  parameter (`r`, `r`, `c`, `b`, `c`, `b`), are `oneEndRowFamily u v k s` (the class `(k, s)`
  of a triple is `rowClass`). Transposition (`AdmFamily.swap`) gives the families
  `oneEndColFamily u v k s` of `𝓑_v` (`oneEndCol u v`). These are `6n + 6n = 12n` families.

## Orders as keys

Each order is the orientation along a key `κ : Fin n × Fin n → ℕ` that is injective on the
slots concerned: a pair `S = {i, j}` with `κ i < κ j` is oriented as `(i, j)` (`orient`,
`orient_pair`), and summing over the pairs `S ⊆ X` in this orientation is summing over the
ordered pairs `(i, j)` of `X` with `κ i < κ j` (`keyPairs`, `sum_keyPairs`).
* For (a), `throughRank e` is `0` on the row `u`, `1` on the column `v`, `2` off both and `3` at
  `e`: on `C` it numbers `a, a′, a″, e` as `0, 1, 2, 3`. The pairs through `e` are oriented as
  `(i, e)`.
* For (b), `rowKey u` gives `A, B, D, E` the increasing keys `b, c, n + b, n + c`;
  `colKey v` is its transpose.

The orientations `throughOrder e`, `rowOrder u` and `colOrder v` are order functions `o` for
[Ta, (8)] and [Ta, (9)] (`jNormSq_elevenMap_mul_le` and `jNormSq_phaseComm_elevenMap_mul_le` of
`Quadratic.Interpolation`): `throughOrder_spec`, `throughOrder_spec_erase`, `rowOrder_spec`,
`colOrder_spec`.

## Main results

* `AdmFamily` — [Ta, Definition 14].
* `AdmFamily.sum_le_sum_star` — a function `ψ(i, j)` of the ordered pair, nonnegative on
  `B_u × B_{v(i)}`, sums over a family to at most `∑_{i ∈ B_u} ∑_{j ∈ B_{v(i)}} ψ(i, j)`; with
  `AdmFamily.sum_fst_le` (each first slot occurs at most `n` times), `AdmFamily.card_le`
  (`|𝒥| ≤ n²`), `AdmFamily.card_filter_fst_le` (at most `n` triples per first slot),
  `AdmFamily.snd_injOn` (their second slots are distinct), `AdmFamily.u_mem_rectVerts` and
  `AdmFamily.v_mem_rectVerts` (`u` and `v(i)` are vertices of `C`).
* `throughFamily_mem`, `oneEndRowFamily_mem`, `oneEndColFamily_mem` — the rectangle of each
  triple is in its class, and neither slot is `e`.
* **[Ta, Lemma 18 (a)]** as summation identities over `𝒜 = rectThrough e`:
  `sum_throughFamily_pairs` (the pairs of `C ∖ {e}`, oriented by `throughOrder e`, are the
  triples of the three families), `sum_throughFamily_slots` (each slot of `C ∖ {e}` occurs in
  two triples) and `sum_throughFamily_rects` (each rectangle occurs in three).
* **[Ta, Lemma 18 (b)]** over `𝓑_u` and `𝓑_v`: `sum_oneEndRowFamily_pairs`,
  `sum_oneEndRowFamily_slots` (multiplicity `3`), `sum_oneEndRowFamily_rects` (multiplicity
  `6`), and `sum_oneEndColFamily_pairs`, `sum_oneEndColFamily_slots`,
  `sum_oneEndColFamily_rects`.
* `sum_powersetCard_throughOrder` — for `e ∈ C`, the six pairs of `C` in the order
  `throughOrder e` are the pairs `(i, e)`, `i ∈ C ∖ {e}`, and the three pairs of `C ∖ {e}`.

The multiplicities are those used in [Ta, §8]: for `𝒜`, "each rectangle occurs in the three
families, and every slot other than `e` occurs in two of its recorded pairs"; for `𝓑_u ∪ 𝓑_v`,
"the order-zero sums over triples count each rectangle six times, and the order-one sums count
each of its slots three times".
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open Finset

variable {n : ℕ}

/-! ## Triples and admissible families -/

/-- **A triple** `(C, i, j)` of [Ta, Definition 14]: a rectangle `C` and an ordered pair
`(i, j)` of slots, stored as `(C, (i, j))`: `t.1 = C`, `t.2.1 = i`, `t.2.2 = j`. -/
abbrev Triple (n : ℕ) : Type := Rect (Fin n) (Fin n) × (Fin n × Fin n) × (Fin n × Fin n)

/-- **An admissible family** ([Ta, Definition 14]): a finite set of triples `(C, i, j)` with
`i ≠ j` slots of `C`, such that
(a) the vertex `u` is an endpoint of every first slot `i`;
(b) for each first slot `i`, the vertex `v i` is an endpoint of every second slot `j` paired
with `i`;
(c) the map `(C, i, j) ↦ (i, j)` is injective on the family.
The vertices `u` and `v i` may coincide, and a rectangle may occur in several triples. -/
structure AdmFamily (n : ℕ) where
  /-- The triples `(C, i, j)` of the family. -/
  triples : Finset (Triple n)
  /-- The vertex `u` of (a). -/
  u : Vert n
  /-- The vertex `v i` of (b), for each first slot `i`. -/
  v : Fin n × Fin n → Vert n
  /-- The first slot is a slot of the rectangle. -/
  fst_mem_edges : ∀ t ∈ triples, t.2.1 ∈ t.1.edges
  /-- The second slot is a slot of the rectangle. -/
  snd_mem_edges : ∀ t ∈ triples, t.2.2 ∈ t.1.edges
  /-- The two slots are distinct. -/
  fst_ne_snd : ∀ t ∈ triples, t.2.1 ≠ t.2.2
  /-- (a): `u` is an endpoint of every first slot. -/
  fst_mem_star : ∀ t ∈ triples, t.2.1 ∈ star u
  /-- (b): `v i` is an endpoint of every second slot paired with the first slot `i`. -/
  snd_mem_star : ∀ t ∈ triples, t.2.2 ∈ star (v t.2.1)
  /-- (c): the map `(C, i, j) ↦ (i, j)` is injective on the family. -/
  injOn : Set.InjOn (fun t : Triple n => t.2) triples

/-- An endpoint of a slot of `C` is a vertex of `C`. -/
theorem mem_rectVerts_of_mem_star {C : Rect (Fin n) (Fin n)} {x : Fin n × Fin n} {w : Vert n}
    (hx : x ∈ C.edges) (hw : x ∈ star w) : w ∈ rectVerts C := by
  rw [Rect.mem_edges] at hx
  rcases w with a | b
  · rw [mem_star_inl] at hw
    rw [rectVerts, inl_mem_disjSum, ← hw]
    exact hx.1
  · rw [mem_star_inr] at hw
    rw [rectVerts, inr_mem_disjSum, ← hw]
    exact hx.2

namespace AdmFamily

variable (J : AdmFamily n)

/-- `u` is a vertex of the rectangle of every triple. -/
theorem u_mem_rectVerts {t : Triple n} (ht : t ∈ J.triples) : J.u ∈ rectVerts t.1 :=
  mem_rectVerts_of_mem_star (J.fst_mem_edges t ht) (J.fst_mem_star t ht)

/-- `v(i)` is a vertex of the rectangle of every triple with first slot `i`. -/
theorem v_mem_rectVerts {t : Triple n} (ht : t ∈ J.triples) : J.v t.2.1 ∈ rectVerts t.1 :=
  mem_rectVerts_of_mem_star (J.snd_mem_edges t ht) (J.snd_mem_star t ht)

/-- **Distinct second slots.** The triples with a given first slot have distinct second
slots. -/
theorem snd_injOn (i : Fin n × Fin n) :
    Set.InjOn (fun t : Triple n => t.2.2) (J.triples.filter fun t => t.2.1 = i) := by
  intro t ht t' ht' h
  rw [coe_filter] at ht ht'
  exact J.injOn ht.1 ht'.1 (Prod.ext (ht.2.trans ht'.2.symm) h)

/-- **Summing over a family.** A function `ψ(i, j)` of the ordered pair that is nonnegative on
`B_u × B_{v(i)}` sums over the family to at most `∑_{i ∈ B_u} ∑_{j ∈ B_{v(i)}} ψ(i, j)`: the
ordered pairs of the triples are distinct and lie there. -/
theorem sum_le_sum_star (ψ : Fin n × Fin n → Fin n × Fin n → ℝ)
    (hψ : ∀ i ∈ star J.u, ∀ j ∈ star (J.v i), 0 ≤ ψ i j) :
    ∑ t ∈ J.triples, ψ t.2.1 t.2.2 ≤ ∑ i ∈ star J.u, ∑ j ∈ star (J.v i), ψ i j := by
  set T : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    (star J.u ×ˢ univ).filter fun ij => ij.2 ∈ star (J.v ij.1) with hT
  have h1 : ∑ t ∈ J.triples, ψ t.2.1 t.2.2 =
      ∑ ij ∈ J.triples.image fun t => t.2, ψ ij.1 ij.2 :=
    (sum_image (f := fun ij => ψ ij.1 ij.2) J.injOn).symm
  have h2 : (J.triples.image fun t => t.2) ⊆ T := by
    intro ij hij
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hij
    exact mem_filter.mpr ⟨mem_product.mpr ⟨J.fst_mem_star t ht, mem_univ _⟩,
      J.snd_mem_star t ht⟩
  have h3 : ∑ ij ∈ T, ψ ij.1 ij.2 = ∑ i ∈ star J.u, ∑ j ∈ star (J.v i), ψ i j := by
    rw [hT, sum_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_ite_mem, univ_inter]
  rw [h1, ← h3]
  refine sum_le_sum_of_subset_of_nonneg h2 fun ij hij _ => ?_
  obtain ⟨hij1, hij2⟩ := mem_filter.mp hij
  exact hψ ij.1 (mem_product.mp hij1).1 ij.2 hij2

/-- **Each first slot occurs at most `n` times.** For `φ ≥ 0` on `B_u`,
`∑_𝒥 φ(i) ≤ n ∑_{i ∈ B_u} φ(i)`. -/
theorem sum_fst_le (φ : Fin n × Fin n → ℝ) (hφ : ∀ i ∈ star J.u, 0 ≤ φ i) :
    ∑ t ∈ J.triples, φ t.2.1 ≤ n * ∑ i ∈ star J.u, φ i := by
  have h := J.sum_le_sum_star (fun i _ => φ i) fun i hi _ _ => hφ i hi
  simp only [sum_const, card_star, nsmul_eq_mul] at h
  rwa [mul_sum]

/-- **At most `n` triples per first slot**: their second slots are distinct and lie in
`B_{v(i)}`. -/
theorem card_filter_fst_le (i : Fin n × Fin n) :
    #(J.triples.filter fun t => t.2.1 = i) ≤ n := by
  refine (card_le_card_of_injOn (fun t => t.2.2) (fun t ht => ?_) (J.snd_injOn i)).trans_eq
    (card_star (J.v i))
  obtain ⟨ht₀, rfl⟩ := mem_filter.mp (mem_coe.mp ht)
  exact J.snd_mem_star t ht₀

/-- **`|𝒥| ≤ n²`.** -/
theorem card_le : #J.triples ≤ n ^ 2 := by
  have h := J.sum_le_sum_star (fun _ _ => (1 : ℝ)) fun _ _ _ _ => zero_le_one
  simp only [sum_const, card_star, nsmul_eq_mul, mul_one] at h
  have h' : (#J.triples : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact h
  exact_mod_cast h'

/-! ### Transposition -/

end AdmFamily

/-- The transpose `(Cᵀ, iᵀ, jᵀ)` of a triple: rows and columns exchanged. -/
def swapTriple (t : Triple n) : Triple n := (t.1.swap, t.2.1.swap, t.2.2.swap)

@[simp] theorem swapTriple_swapTriple (t : Triple n) : swapTriple (swapTriple t) = t := rfl

theorem swapTriple_injective : Function.Injective (swapTriple (n := n)) := fun t t' h => by
  rw [← swapTriple_swapTriple t, h, swapTriple_swapTriple]

/-- Transposition maps the star of `w` to the star of the transposed vertex. -/
theorem swap_mem_star_swap {x : Fin n × Fin n} {w : Vert n} :
    x.swap ∈ star w.swap ↔ x ∈ star w := by
  rcases w with a | b <;> simp

namespace AdmFamily

/-- **The transpose of an admissible family**: its triples transposed, with the vertices
`u` and `v(i)` exchanged between rows and columns. -/
def swap (J : AdmFamily n) : AdmFamily n where
  triples := J.triples.map ⟨swapTriple, swapTriple_injective⟩
  u := J.u.swap
  v i := (J.v i.swap).swap
  fst_mem_edges t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp ht
    exact Rect.mem_edges_swap.mpr (J.fst_mem_edges t₀ ht₀)
  snd_mem_edges t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp ht
    exact Rect.mem_edges_swap.mpr (J.snd_mem_edges t₀ ht₀)
  fst_ne_snd t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp ht
    exact fun h => J.fst_ne_snd t₀ ht₀ (Prod.swap_injective h)
  fst_mem_star t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp ht
    exact swap_mem_star_swap.mpr (J.fst_mem_star t₀ ht₀)
  snd_mem_star t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp ht
    exact swap_mem_star_swap.mpr (J.snd_mem_star t₀ ht₀)
  injOn t ht t' ht' h := by
    obtain ⟨t₀, ht₀, rfl⟩ := mem_map.mp (mem_coe.mp ht)
    obtain ⟨t₁, ht₁, rfl⟩ := mem_map.mp (mem_coe.mp ht')
    have h' : t₀.2 = t₁.2 := by
      have := congrArg (fun ij : (Fin n × Fin n) × (Fin n × Fin n) => (ij.1.swap, ij.2.swap)) h
      simpa [swapTriple] using this
    rw [J.injOn ht₀ ht₁ h']

theorem mem_swap {J : AdmFamily n} {t : Triple n} :
    t ∈ J.swap.triples ↔ swapTriple t ∈ J.triples := by
  constructor
  · intro ht
    obtain ⟨t', ht', rfl⟩ := mem_map.mp ht
    simpa using ht'
  · intro ht
    exact mem_map.mpr ⟨swapTriple t, ht, swapTriple_swapTriple t⟩

theorem sum_swap {M : Type*} [AddCommMonoid M] (J : AdmFamily n) (Φ : Triple n → M) :
    ∑ t ∈ J.swap.triples, Φ t = ∑ t ∈ J.triples, Φ (swapTriple t) :=
  sum_map _ _ _

end AdmFamily

/-! ## Orienting pairs along a key -/

/-- The ordered pairs `(i, j)` of slots of `X` with `κ i < κ j`. -/
def keyPairs (κ : Fin n × Fin n → ℕ) (X : Finset (Fin n × Fin n)) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (X ×ˢ X).filter fun ij => κ ij.1 < κ ij.2

theorem mem_keyPairs {κ : Fin n × Fin n → ℕ} {X : Finset (Fin n × Fin n)}
    {ij : (Fin n × Fin n) × (Fin n × Fin n)} :
    ij ∈ keyPairs κ X ↔ ij.1 ∈ X ∧ ij.2 ∈ X ∧ κ ij.1 < κ ij.2 := by
  rw [keyPairs, mem_filter, mem_product, and_assoc]

/-- **The orientation of a pair along a key** `κ`: for `S = {i, j}` with `κ i < κ j` it is
`(i, j)` (`orient_pair`); when `S` has no such order it is the default `d`. -/
noncomputable def orient (κ : Fin n × Fin n → ℕ) (d : (Fin n × Fin n) × (Fin n × Fin n))
    (S : Finset (Fin n × Fin n)) : (Fin n × Fin n) × (Fin n × Fin n) :=
  if h : ∃ ij : (Fin n × Fin n) × (Fin n × Fin n), κ ij.1 < κ ij.2 ∧ S = {ij.1, ij.2} then
    h.choose else d

/-- The orientation of `{i, j}` with `κ i < κ j` is `(i, j)`. -/
theorem orient_pair {κ : Fin n × Fin n → ℕ} {d : (Fin n × Fin n) × (Fin n × Fin n)}
    {i j : Fin n × Fin n} (h : κ i < κ j) : orient κ d {i, j} = (i, j) := by
  have hex : ∃ ij : (Fin n × Fin n) × (Fin n × Fin n), κ ij.1 < κ ij.2 ∧
      ({i, j} : Finset (Fin n × Fin n)) = {ij.1, ij.2} := ⟨(i, j), h, rfl⟩
  rw [orient, dite_eq_left hex]
  obtain ⟨hlt, heq⟩ := hex.choose_spec
  have hi : i ∈ ({hex.choose.1, hex.choose.2} : Finset (Fin n × Fin n)) := by
    rw [← heq]; exact mem_insert_self i {j}
  have hj : j ∈ ({hex.choose.1, hex.choose.2} : Finset (Fin n × Fin n)) := by
    rw [← heq]; exact mem_insert_of_mem (mem_singleton_self j)
  rw [mem_insert, mem_singleton] at hi hj
  have hne : i ≠ j := ne_of_apply_ne κ h.ne
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact absurd (hi.trans hj.symm) hne
  · exact Prod.ext hi.symm hj.symm
  · rw [← hi, ← hj] at hlt
    exact absurd (hlt.trans h) (lt_irrefl _)
  · exact absurd (hi.trans hj.symm) hne

/-- **Orienting the pairs of `X`.** If `κ` is injective on `X`, a two-element subset `S` of `X`
is `{i, j}` for its orientation `(i, j)`, an ordered pair of `keyPairs κ X`. -/
theorem orient_spec {κ : Fin n × Fin n → ℕ} {d : (Fin n × Fin n) × (Fin n × Fin n)}
    {X S : Finset (Fin n × Fin n)} (hκ : Set.InjOn κ X) (hS : S ∈ X.powersetCard 2) :
    orient κ d S ∈ keyPairs κ X ∧ S = {(orient κ d S).1, (orient κ d S).2} := by
  obtain ⟨hSX, hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  have hx : x ∈ X := hSX (mem_insert_self x {y})
  have hy : y ∈ X := hSX (mem_insert_of_mem (mem_singleton_self y))
  have hκxy : κ x ≠ κ y := fun h => hxy (hκ hx hy h)
  rcases lt_or_gt_of_ne hκxy with h | h
  · rw [orient_pair h]
    exact ⟨mem_keyPairs.mpr ⟨hx, hy, h⟩, rfl⟩
  · rw [pair_comm, orient_pair h]
    exact ⟨mem_keyPairs.mpr ⟨hy, hx, h⟩, rfl⟩

/-- **Ordered pairs and two-element sets.** For `κ` injective on `X`, summing over the ordered
pairs `(i, j)` of `X` with `κ i < κ j` is summing over the pairs `S ⊆ X`, each in its
orientation along `κ`. -/
theorem sum_keyPairs {κ : Fin n × Fin n → ℕ} (d : (Fin n × Fin n) × (Fin n × Fin n))
    {X : Finset (Fin n × Fin n)} (hκ : Set.InjOn κ X) {M : Type*} [AddCommMonoid M]
    (Φ : (Fin n × Fin n) × (Fin n × Fin n) → M) :
    ∑ ij ∈ keyPairs κ X, Φ ij = ∑ S ∈ X.powersetCard 2, Φ (orient κ d S) := by
  refine sum_nbij' (fun ij => {ij.1, ij.2}) (orient κ d) (fun ij hij => ?_)
    (fun S hS => (orient_spec hκ hS).1) (fun ij hij => ?_)
    (fun S hS => (orient_spec hκ hS).2.symm) (fun ij hij => ?_)
  · obtain ⟨h1, h2, h3⟩ := mem_keyPairs.mp hij
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩,
      card_pair (ne_of_apply_ne κ h3.ne)⟩
  · exact orient_pair (mem_keyPairs.mp hij).2.2
  · rw [orient_pair (mem_keyPairs.mp hij).2.2]

/-- `κ` orders `C(|X|, 2)` pairs of `X`. -/
theorem card_keyPairs {κ : Fin n × Fin n → ℕ} {X : Finset (Fin n × Fin n)}
    (hκ : Set.InjOn κ X) : #(keyPairs κ X) = (#X).choose 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp [keyPairs]
  · simpa [card_powersetCard] using sum_keyPairs (x, x) hκ fun _ => (1 : ℕ)

/-- **Each element of `X` lies in `|X| − 1` of the ordered pairs.** -/
theorem sum_keyPairs_add {κ : Fin n × Fin n → ℕ} {X : Finset (Fin n × Fin n)}
    (hκ : Set.InjOn κ X) (g : Fin n × Fin n → ℝ) :
    ∑ ij ∈ keyPairs κ X, (g ij.1 + g ij.2) = ((#X - 1 : ℕ) : ℝ) * ∑ i ∈ X, g i := by
  rw [sum_add_distrib]
  have hswap : ∑ ij ∈ keyPairs κ X, g ij.2 =
      ∑ ij ∈ (X ×ˢ X).filter (fun ij => κ ij.2 < κ ij.1), g ij.1 := by
    refine sum_nbij' Prod.swap Prod.swap (fun ij hij => ?_) (fun ij hij => ?_)
      (fun ij _ => Prod.swap_swap ij) (fun ij _ => Prod.swap_swap ij) (fun ij _ => rfl)
    · obtain ⟨h1, h2, h3⟩ := mem_keyPairs.mp hij
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, h3⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp hij
      obtain ⟨h1, h1'⟩ := mem_product.mp h1
      exact mem_keyPairs.mpr ⟨h1', h1, h2⟩
  rw [hswap, keyPairs, ← sum_union (disjoint_filter.mpr fun ij _ h1 h2 => lt_asymm h1 h2),
    ← filter_or]
  have hfilt : ((X ×ˢ X).filter fun ij => κ ij.1 < κ ij.2 ∨ κ ij.2 < κ ij.1) =
      (X ×ˢ X).filter fun ij => ij.1 ≠ ij.2 := by
    refine filter_congr fun ij hij => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hij
    constructor
    · rintro (h | h) e
      · rw [e] at h; exact lt_irrefl _ h
      · rw [e] at h; exact lt_irrefl _ h
    · intro h
      exact lt_or_gt_of_ne fun e => h (hκ h1 h2 e)
  rw [hfilt, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  dsimp only
  rw [sum_const, nsmul_eq_mul, filter_ne, card_erase_of_mem hi]

/-- The triples `(C, i, j)` with `C ∈ 𝒞` and `(i, j)` an ordered pair of `X C` along `κ`. -/
def keyTriples (𝒞 : Finset (Rect (Fin n) (Fin n)))
    (X : Rect (Fin n) (Fin n) → Finset (Fin n × Fin n)) (κ : Fin n × Fin n → ℕ) :
    Finset (Triple n) :=
  (𝒞 ×ˢ univ).filter fun t => t.2 ∈ keyPairs κ (X t.1)

theorem mem_keyTriples {𝒞 : Finset (Rect (Fin n) (Fin n))}
    {X : Rect (Fin n) (Fin n) → Finset (Fin n × Fin n)} {κ : Fin n × Fin n → ℕ}
    {t : Triple n} : t ∈ keyTriples 𝒞 X κ ↔ t.1 ∈ 𝒞 ∧ t.2 ∈ keyPairs κ (X t.1) := by
  rw [keyTriples, mem_filter, mem_product, and_iff_left (mem_univ _)]

theorem sum_keyTriples (𝒞 : Finset (Rect (Fin n) (Fin n)))
    (X : Rect (Fin n) (Fin n) → Finset (Fin n × Fin n)) (κ : Fin n × Fin n → ℕ)
    {M : Type*} [AddCommMonoid M] (Φ : Triple n → M) :
    ∑ t ∈ keyTriples 𝒞 X κ, Φ t = ∑ C ∈ 𝒞, ∑ ij ∈ keyPairs κ (X C), Φ (C, ij) := by
  rw [keyTriples, sum_filter, sum_product]
  refine sum_congr rfl fun C _ => ?_
  dsimp only
  rw [sum_ite_mem, univ_inter]

/-! ## Two pair lemmas -/

/-- Two elements of a pair other than a third one coincide. -/
private lemma pair_eq_of_ne {α : Type} [DecidableEq α] (P : Pair α) {a x y : α} (ha : a ∈ P.1)
    (hx : x ∈ P.1) (hy : y ∈ P.1) (hxa : x ≠ a) (hya : y ≠ a) : x = y := by
  obtain ⟨w, -, hP⟩ := Pair.exists_eq_insert P ha
  rw [hP, mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx
  · exact absurd hx hxa
  · rcases hy with hy | hy
    · exact absurd hy hya
    · exact hx.trans hy.symm

/-- **Three common slots determine the rectangle.** -/
private lemma rect_eq_of_three {C C' : Rect (Fin n) (Fin n)} {x y z : Fin n × Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ C.edges) (hy : y ∈ C.edges)
    (hz : z ∈ C.edges) (hx' : x ∈ C'.edges) (hy' : y ∈ C'.edges) (hz' : z ∈ C'.edges) :
    C = C' := by
  refine Rect.eq_of_three_le_card_inter (C := C') (C' := C) ?_
  have hsub : ({x, y, z} : Finset (Fin n × Fin n)) ⊆ C.edges ∩ C'.edges := by
    intro w hw
    rw [mem_insert, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_inter.mpr ⟨hx, hx'⟩
    · exact mem_inter.mpr ⟨hy, hy'⟩
    · exact mem_inter.mpr ⟨hz, hz'⟩
  calc 3 = #({x, y, z} : Finset (Fin n × Fin n)) :=
        (card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩).symm
    _ ≤ _ := card_le_card hsub

/-! ## [Ta, Lemma 18 (a)]: the rectangles through `e` -/

/-- **The rank of a slot** `x` for the query `e = (u, v)`: `0` on the row `u` (off `e`), `1`
on the column `v` (off `e`), `2` off both, and `3` at `e`. On `C = {u, r} × {v, b}` through `e`
it numbers `a = (u, b)`, `a′ = (r, v)`, `a″ = (r, b)`, `e` as `0, 1, 2, 3`. -/
def throughRank (e x : Fin n × Fin n) : ℕ :=
  if x.1 = e.1 then (if x.2 = e.2 then 3 else 0) else (if x.2 = e.2 then 1 else 2)

/-- **The order of [Ta, Lemma 18 (a)]**: the orientation along `throughRank e`, so `(a, a′)`,
`(a, a″)`, `(a′, a″)` on `C ∖ {e}` and `(i, e)` for the pairs through `e`. -/
noncomputable def throughOrder (e : Fin n × Fin n) :
    Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
  orient (throughRank e) (e, e)

private lemma throughRank_eq_iff {e x y : Fin n × Fin n}
    (h : throughRank e x = throughRank e y) :
    (x.1 = e.1 ↔ y.1 = e.1) ∧ (x.2 = e.2 ↔ y.2 = e.2) := by
  unfold throughRank at h
  by_cases h1 : x.1 = e.1 <;> by_cases h2 : x.2 = e.2 <;> by_cases h3 : y.1 = e.1 <;>
    by_cases h4 : y.2 = e.2 <;> simp [h1, h2, h3, h4] at h ⊢

private lemma throughRank_le_two {e x : Fin n × Fin n} (h : x ≠ e) : throughRank e x ≤ 2 := by
  unfold throughRank
  by_cases h1 : x.1 = e.1
  · have h2 : x.2 ≠ e.2 := fun h2 => h (Prod.ext h1 h2)
    simp [h1, h2]
  · by_cases h2 : x.2 = e.2 <;> simp [h1, h2]

private lemma throughRank_eq_zero {e x : Fin n × Fin n} (h : throughRank e x = 0) :
    x.1 = e.1 ∧ x.2 ≠ e.2 := by
  unfold throughRank at h
  by_cases h1 : x.1 = e.1 <;> by_cases h2 : x.2 = e.2 <;> simp [h1, h2] at h ⊢

private lemma throughRank_eq_one {e x : Fin n × Fin n} (h : throughRank e x = 1) :
    x.1 ≠ e.1 ∧ x.2 = e.2 := by
  unfold throughRank at h
  by_cases h1 : x.1 = e.1 <;> by_cases h2 : x.2 = e.2 <;> simp [h1, h2] at h ⊢

private lemma throughRank_eq_two {e x : Fin n × Fin n} (h : throughRank e x = 2) :
    x.1 ≠ e.1 ∧ x.2 ≠ e.2 := by
  unfold throughRank at h
  by_cases h1 : x.1 = e.1 <;> by_cases h2 : x.2 = e.2 <;> simp [h1, h2] at h ⊢

/-- On a rectangle through `e`, a slot is determined by its position relative to the row and
the column of `e`. -/
private lemma eq_of_same_side {C : Rect (Fin n) (Fin n)} {e x y : Fin n × Fin n}
    (he : e ∈ C.edges) (hx : x ∈ C.edges) (hy : y ∈ C.edges) (h1 : x.1 = e.1 ↔ y.1 = e.1)
    (h2 : x.2 = e.2 ↔ y.2 = e.2) : x = y := by
  rw [Rect.mem_edges] at he hx hy
  refine Prod.ext ?_ ?_
  · by_cases hx1 : x.1 = e.1
    · exact hx1.trans (h1.mp hx1).symm
    · exact pair_eq_of_ne C.1 he.1 hx.1 hy.1 hx1 fun h => hx1 (h1.mpr h)
  · by_cases hx2 : x.2 = e.2
    · exact hx2.trans (h2.mp hx2).symm
    · exact pair_eq_of_ne C.2 he.2 hx.2 hy.2 hx2 fun h => hx2 (h2.mpr h)

/-- `throughRank e` is injective on the slots of a rectangle through `e`. -/
theorem throughRank_injOn {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)} (he : e ∈ C.edges) :
    Set.InjOn (throughRank e) C.edges := fun _ hx _ hy hxy =>
  eq_of_same_side he hx hy (throughRank_eq_iff hxy).1 (throughRank_eq_iff hxy).2

theorem throughRank_injOn_erase {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)}
    (he : e ∈ C.edges) : Set.InjOn (throughRank e) (C.edges.erase e) :=
  (throughRank_injOn he).mono (coe_subset.mpr (erase_subset e C.edges))

/-- `throughOrder e` orients each pair of a rectangle through `e`: the hypothesis `ho` of
[Ta, (8)] (`jNormSq_elevenMap_mul_le`). -/
theorem throughOrder_spec {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)} (he : e ∈ C.edges) :
    ∀ S ∈ C.edges.powersetCard 2, S = {(throughOrder e S).1, (throughOrder e S).2} :=
  fun _ hS => (orient_spec (throughRank_injOn he) hS).2

/-- `throughOrder e` orients each pair of `C ∖ {e}`: the hypothesis `ho` of [Ta, (9)]
(`jNormSq_phaseComm_elevenMap_mul_le`). -/
theorem throughOrder_spec_erase {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)}
    (he : e ∈ C.edges) :
    ∀ S ∈ (C.edges.erase e).powersetCard 2,
      S = {(throughOrder e S).1, (throughOrder e S).2} :=
  fun _ hS => (orient_spec (throughRank_injOn_erase he) hS).2

/-- **The pairs of a rectangle through `e`** in the order `throughOrder e`: the pairs `(i, e)`
for `i ∈ C ∖ {e}`, and the three pairs of `C ∖ {e}`. -/
theorem sum_powersetCard_throughOrder {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)}
    (he : e ∈ C.edges) {M : Type*} [AddCommMonoid M] (Φ : Fin n × Fin n → Fin n × Fin n → M) :
    ∑ S ∈ C.edges.powersetCard 2, Φ (throughOrder e S).1 (throughOrder e S).2 =
      ∑ i ∈ C.edges.erase e, Φ i e +
        ∑ S ∈ (C.edges.erase e).powersetCard 2, Φ (throughOrder e S).1 (throughOrder e S).2 := by
  rw [throughOrder, ← sum_keyPairs (e, e) (throughRank_injOn he) fun ij => Φ ij.1 ij.2,
    ← sum_keyPairs (e, e) (throughRank_injOn_erase he) fun ij => Φ ij.1 ij.2,
    ← sum_filter_add_sum_filter_not (keyPairs (throughRank e) C.edges) fun ij => ij.2 = e]
  have h3 : throughRank e e = 3 := by simp [throughRank]
  congr 1
  · refine sum_nbij' Prod.fst (fun i => (i, e)) (fun ij hij => ?_) (fun i hi => ?_)
      (fun ij hij => ?_) (fun i _ => rfl) (fun ij hij => ?_)
    · obtain ⟨hij, h2⟩ := mem_filter.mp hij
      obtain ⟨h1, -, hlt⟩ := mem_keyPairs.mp hij
      refine mem_erase.mpr ⟨fun h => ?_, h1⟩
      rw [h, h2] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨hie, hi⟩ := mem_erase.mp hi
      refine mem_filter.mpr ⟨mem_keyPairs.mpr ⟨hi, he, ?_⟩, rfl⟩
      rw [h3]
      exact (throughRank_le_two hie).trans_lt (by norm_num)
    · exact Prod.ext rfl (mem_filter.mp hij).2.symm
    · rw [(mem_filter.mp hij).2]
  · refine sum_congr ?_ fun _ _ => rfl
    ext ij
    rw [mem_filter, mem_keyPairs, mem_keyPairs, mem_erase, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2, hlt⟩, hne⟩
      refine ⟨⟨fun h => ?_, h1⟩, ⟨hne, h2⟩, hlt⟩
      rw [h, h3] at hlt
      exact absurd hlt (not_lt.mpr (throughRank_le_two hne |>.trans (by norm_num)))
    · rintro ⟨⟨-, h1⟩, ⟨hne, h2⟩, hlt⟩
      exact ⟨⟨h1, h2, hlt⟩, hne⟩

/-- The triples of [Ta, Lemma 18 (a)]: a rectangle `C` through `e` with an ordered pair of
`C ∖ {e}` of increasing rank. -/
def throughTriples (e : Fin n × Fin n) : Finset (Triple n) :=
  keyTriples (rectThrough e) (fun C => C.edges.erase e) (throughRank e)

/-- The family of a triple of `throughTriples e`: `0`, `1`, `2` for the ranks `(0, 1)`,
`(0, 2)`, `(1, 2)`, that is, for the orders `(a, a′)`, `(a, a″)`, `(a′, a″)`. -/
def throughClass (e : Fin n × Fin n) (t : Triple n) : Fin 3 :=
  if throughRank e t.2.1 = 0 then (if throughRank e t.2.2 = 1 then 0 else 1) else 2

/-- The first vertex of the family `k`: `u`, `u`, `v`. -/
def throughU (e : Fin n × Fin n) : Fin 3 → Vert n := ![.inl e.1, .inl e.1, .inr e.2]

/-- The second vertex of the family `k`, for the first slot `i`: `v`, the column `b` of `i`,
the row `r` of `i`. -/
def throughV (e : Fin n × Fin n) : Fin 3 → Fin n × Fin n → Vert n :=
  ![fun _ => .inr e.2, fun i => .inr i.2, fun i => .inl i.1]

private lemma throughTriples_spec {e : Fin n × Fin n} {t : Triple n}
    (ht : t ∈ throughTriples e) :
    e ∈ t.1.edges ∧ t.2.1 ∈ t.1.edges ∧ t.2.2 ∈ t.1.edges ∧ t.2.1 ≠ e ∧ t.2.2 ≠ e ∧
      throughRank e t.2.1 < throughRank e t.2.2 := by
  rw [throughTriples, mem_keyTriples, mem_rectThrough, mem_keyPairs, mem_erase,
    mem_erase] at ht
  exact ⟨ht.1, ht.2.1.2, ht.2.2.1.2, ht.2.1.1, ht.2.2.1.1, ht.2.2.2⟩

private lemma throughClass_spec {e : Fin n × Fin n} {t : Triple n}
    (ht : t ∈ throughTriples e) :
    (throughClass e t = 0 ∧ throughRank e t.2.1 = 0 ∧ throughRank e t.2.2 = 1) ∨
    (throughClass e t = 1 ∧ throughRank e t.2.1 = 0 ∧ throughRank e t.2.2 = 2) ∨
    (throughClass e t = 2 ∧ throughRank e t.2.1 = 1 ∧ throughRank e t.2.2 = 2) := by
  obtain ⟨-, -, -, -, hj, hlt⟩ := throughTriples_spec ht
  have hj2 := throughRank_le_two hj
  by_cases h1 : throughRank e t.2.1 = 0
  · by_cases h2 : throughRank e t.2.2 = 1
    · exact Or.inl ⟨by simp [throughClass, h1, h2], h1, h2⟩
    · exact Or.inr (Or.inl ⟨by simp [throughClass, h1, h2], h1, by omega⟩)
  · exact Or.inr (Or.inr ⟨by simp [throughClass, h1], by omega, by omega⟩)

/-- **[Ta, Lemma 18 (a)]**: the family `k` of the rectangles through `e`, of the triples
`(C, a, a′)`, `(C, a, a″)` or `(C, a′, a″)` for `k = 0, 1, 2`. -/
def throughFamily (e : Fin n × Fin n) (k : Fin 3) : AdmFamily n where
  triples := (throughTriples e).filter fun t => throughClass e t = k
  u := throughU e k
  v := throughV e k
  fst_mem_edges t ht := (throughTriples_spec (mem_filter.mp ht).1).2.1
  snd_mem_edges t ht := (throughTriples_spec (mem_filter.mp ht).1).2.2.1
  fst_ne_snd t ht :=
    ne_of_apply_ne (throughRank e) (throughTriples_spec (mem_filter.mp ht).1).2.2.2.2.2.ne
  fst_mem_star t ht := by
    obtain ⟨ht₀, rfl⟩ := mem_filter.mp ht
    rcases throughClass_spec ht₀ with ⟨hk, hi, -⟩ | ⟨hk, hi, -⟩ | ⟨hk, hi, -⟩ <;> rw [hk]
    · exact mem_star_inl.mpr (throughRank_eq_zero hi).1
    · exact mem_star_inl.mpr (throughRank_eq_zero hi).1
    · exact mem_star_inr.mpr (throughRank_eq_one hi).2
  snd_mem_star t ht := by
    obtain ⟨ht₀, rfl⟩ := mem_filter.mp ht
    obtain ⟨he, hi, hj, -, -, -⟩ := throughTriples_spec ht₀
    rw [Rect.mem_edges] at he hi hj
    rcases throughClass_spec ht₀ with ⟨hk, -, hj'⟩ | ⟨hk, hi', hj'⟩ | ⟨hk, hi', hj'⟩ <;> rw [hk]
    · exact mem_star_inr.mpr (throughRank_eq_one hj').2
    · have hi' := throughRank_eq_zero hi'
      have hj' := throughRank_eq_two hj'
      exact mem_star_inr.mpr (pair_eq_of_ne t.1.2 he.2 hj.2 hi.2 hj'.2 hi'.2)
    · have hi' := throughRank_eq_one hi'
      have hj' := throughRank_eq_two hj'
      exact mem_star_inl.mpr (pair_eq_of_ne t.1.1 he.1 hj.1 hi.1 hj'.1 hi'.1)
  injOn t ht t' ht' h := by
    obtain ⟨he, hi, hj, hie, hje, hlt⟩ := throughTriples_spec (mem_filter.mp ht).1
    obtain ⟨he', hi', hj', -, -, -⟩ := throughTriples_spec (mem_filter.mp ht').1
    have h1 : t.2.1 = t'.2.1 := congrArg Prod.fst h
    have h2 : t.2.2 = t'.2.2 := congrArg Prod.snd h
    rw [← h1] at hi'
    rw [← h2] at hj'
    exact Prod.ext
      (rect_eq_of_three (ne_of_apply_ne (throughRank e) hlt.ne) hie hje hi hj he hi' hj' he') h

/-- The rectangle of a triple of `throughFamily e k` is through `e`, and neither slot is
`e`. -/
theorem throughFamily_mem {e : Fin n × Fin n} {k : Fin 3} {t : Triple n}
    (ht : t ∈ (throughFamily e k).triples) : t.1 ∈ rectThrough e ∧ t.2.1 ≠ e ∧ t.2.2 ≠ e := by
  obtain ⟨he, -, -, hi, hj, -⟩ := throughTriples_spec (mem_filter.mp ht).1
  exact ⟨mem_rectThrough.mpr he, hi, hj⟩

/-- The three families partition `throughTriples e`. -/
theorem sum_throughFamily (e : Fin n × Fin n) {M : Type*} [AddCommMonoid M]
    (Φ : Triple n → M) :
    ∑ k : Fin 3, ∑ t ∈ (throughFamily e k).triples, Φ t =
      ∑ C ∈ rectThrough e, ∑ ij ∈ keyPairs (throughRank e) (C.edges.erase e), Φ (C, ij) := by
  have h := sum_fiberwise (throughTriples e) (throughClass e) Φ
  rw [throughTriples, sum_keyTriples] at h
  exact h

/-- **[Ta, Lemma 18 (a)], order two.** The pairs of `C ∖ {e}`, `C ∈ 𝒜`, in the order
`throughOrder e`, are the triples of the three families. -/
theorem sum_throughFamily_pairs (e : Fin n × Fin n) {M : Type*} [AddCommMonoid M]
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → Fin n × Fin n → M) :
    ∑ C ∈ rectThrough e, ∑ S ∈ (C.edges.erase e).powersetCard 2,
        Φ C (throughOrder e S).1 (throughOrder e S).2 =
      ∑ k : Fin 3, ∑ t ∈ (throughFamily e k).triples, Φ t.1 t.2.1 t.2.2 := by
  rw [sum_throughFamily e fun t => Φ t.1 t.2.1 t.2.2]
  exact sum_congr rfl fun C hC => (sum_keyPairs (e, e)
    (throughRank_injOn_erase (mem_rectThrough.mp hC)) fun ij => Φ C ij.1 ij.2).symm

/-- **[Ta, Lemma 18 (a)], order one.** Each slot of `C ∖ {e}` occurs in two triples. -/
theorem sum_throughFamily_slots (e : Fin n × Fin n)
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ) :
    2 * ∑ C ∈ rectThrough e, ∑ i ∈ C.edges.erase e, Φ C i =
      ∑ k : Fin 3, ∑ t ∈ (throughFamily e k).triples, (Φ t.1 t.2.1 + Φ t.1 t.2.2) := by
  rw [sum_throughFamily e fun t => Φ t.1 t.2.1 + Φ t.1 t.2.2, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  have he := mem_rectThrough.mp hC
  dsimp only
  rw [sum_keyPairs_add (throughRank_injOn_erase he) (Φ C), card_erase_of_mem he,
    Rect.card_edges]
  norm_num

/-- **[Ta, Lemma 18 (a)], order zero.** Each rectangle through `e` occurs in three
triples. -/
theorem sum_throughFamily_rects (e : Fin n × Fin n) (Φ : Rect (Fin n) (Fin n) → ℝ) :
    3 * ∑ C ∈ rectThrough e, Φ C =
      ∑ k : Fin 3, ∑ t ∈ (throughFamily e k).triples, Φ t.1 := by
  rw [sum_throughFamily e fun t => Φ t.1, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  have he := mem_rectThrough.mp hC
  dsimp only
  rw [sum_const, card_keyPairs (throughRank_injOn_erase he), card_erase_of_mem he,
    Rect.card_edges, nsmul_eq_mul]
  norm_num [Nat.choose]

/-! ## [Ta, Lemma 18 (b)]: the rectangles meeting one endpoint -/

/-- The element of the pair `P` other than `a` (for `a ∈ P`, `pairOther_spec`). -/
noncomputable def pairOther (P : Pair (Fin n)) (a : Fin n) : Fin n :=
  if h : ∃ b ∈ P.1, b ≠ a then h.choose else a

private lemma pairOther_spec (P : Pair (Fin n)) {a : Fin n} (ha : a ∈ P.1) :
    pairOther P a ∈ P.1 ∧ pairOther P a ≠ a := by
  have hex : ∃ b ∈ P.1, b ≠ a := by
    obtain ⟨w, hw, hP⟩ := Pair.exists_eq_insert P ha
    exact ⟨w, by rw [hP]; exact mem_insert_of_mem (mem_singleton_self w), hw⟩
  rw [pairOther, dite_eq_left hex]
  exact hex.choose_spec

/-- **The key of [Ta, Table 2]** for the row `u`: on `C = {u, r} × {b, c} ∈ 𝓑_u` with `b < c`
the slots `A = (u, b)`, `B = (u, c)`, `D = (r, b)`, `E = (r, c)` have the increasing keys
`b, c, n + b, n + c`. -/
def rowKey (u : Fin n) (x : Fin n × Fin n) : ℕ := (if x.1 = u then 0 else n) + (x.2 : ℕ)

/-- **The order of [Ta, Table 2]**: the orientation along `rowKey u`, so `(A, B)`, `(D, E)`,
`(A, D)`, `(B, E)`, `(A, E)`, `(B, D)`. -/
noncomputable def rowOrder (u : Fin n) :
    Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
  orient (rowKey u) ((u, u), (u, u))

/-- `rowKey u` is injective on the slots of a rectangle with the row `u`. -/
theorem rowKey_injOn {u : Fin n} {C : Rect (Fin n) (Fin n)} (hu : u ∈ C.rows) :
    Set.InjOn (rowKey u) C.edges := by
  intro x hx y hy hxy
  rw [mem_coe, Rect.mem_edges] at hx hy
  have hx2 := x.2.isLt
  have hy2 := y.2.isLt
  simp only [rowKey] at hxy
  by_cases h1 : x.1 = u <;> by_cases h2 : y.1 = u <;> simp only [h1, h2, ↓reduceIte] at hxy
  · exact Prod.ext (h1.trans h2.symm) (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext (pair_eq_of_ne C.1 hu hx.1 hy.1 h1 h2) (Fin.ext (by omega))

/-- `rowOrder u` orients each pair of a rectangle with the row `u`: the hypothesis `ho` of
[Ta, (8)] (`jNormSq_elevenMap_mul_le`). -/
theorem rowOrder_spec {u : Fin n} {C : Rect (Fin n) (Fin n)} (hu : u ∈ C.rows) :
    ∀ S ∈ C.edges.powersetCard 2, S = {(rowOrder u S).1, (rowOrder u S).2} :=
  fun _ hS => (orient_spec (rowKey_injOn hu) hS).2

/-- The triples of [Ta, Lemma 18 (b)] for `𝓑_u`: a rectangle `C ∈ 𝓑_u` with an ordered pair
of its slots of increasing `rowKey u`. -/
def rowTriples (u v : Fin n) : Finset (Triple n) :=
  keyTriples (oneEndRow u v) Rect.edges (rowKey u)

/-- **The class `(k, s)` of a triple of `rowTriples u v`**: the row `k` of [Ta, Table 2] and
the value `s` of its fixed parameter. With `C = {u, r} × {b, c}`, `b < c`:
`0`: `(A, B)`, `s = r`; `1`: `(D, E)`, `s = r`; `2`: `(A, D)`, `s = c`; `3`: `(B, E)`, `s = b`;
`4`: `(A, E)`, `s = c`; `5`: `(B, D)`, `s = b`. -/
noncomputable def rowClass (u : Fin n) (t : Triple n) : Fin 6 × Fin n :=
  if t.2.1.1 = u then
    if t.2.2.1 = u then (0, pairOther t.1.1 u)
    else if t.2.2.2 = t.2.1.2 then
      (if t.2.1.2 < pairOther t.1.2 t.2.1.2 then 2 else 3, pairOther t.1.2 t.2.1.2)
    else (if t.2.1.2 < t.2.2.2 then 4 else 5, t.2.2.2)
  else (1, t.2.1.1)

/-- The first vertex of the family `(k, s)` ([Ta, Table 2], "first star"): `r = s` for the row
`(D, E)`, `u` otherwise. -/
def rowU (u : Fin n) (k : Fin 6) (s : Fin n) : Vert n := .inl (if k = 1 then s else u)

/-- The second vertex of the family `(k, s)` for the first slot `i` ([Ta, Table 2], "second
star"): `u`; `r = s`; the column of `i` (`b`, resp. `c`); `s` (`c`, resp. `b`). -/
def rowV (u : Fin n) (k : Fin 6) (s : Fin n) (i : Fin n × Fin n) : Vert n :=
  if k = 0 then .inl u else if k = 1 then .inl s else if k = 2 ∨ k = 3 then .inr i.2
  else .inr s

/-- A third slot shared by the rectangles of the triples of the family `(k, s)` with first slot
`i`: `(s, i.2)`, `(u, i.2)` or `(u, s)`. -/
def rowThird (u : Fin n) (k : Fin 6) (s : Fin n) (i : Fin n × Fin n) : Fin n × Fin n :=
  if k = 0 then (s, i.2) else if k = 1 then (u, i.2) else (u, s)

private lemma rowTriples_spec {u v : Fin n} {t : Triple n} (ht : t ∈ rowTriples u v) :
    u ∈ t.1.rows ∧ v ∉ t.1.cols ∧ t.2.1 ∈ t.1.edges ∧ t.2.2 ∈ t.1.edges ∧
      rowKey u t.2.1 < rowKey u t.2.2 := by
  rw [rowTriples, mem_keyTriples, mem_keyPairs] at ht
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2.1, ht.2.2.2⟩

private lemma rowClass_spec {u v s : Fin n} {k : Fin 6} {t : Triple n} (ht : t ∈ rowTriples u v)
    (hk : rowClass u t = (k, s)) :
    (k = 0 ∧ t.2.1.1 = u ∧ t.2.2.1 = u ∧ s ∈ t.1.rows ∧ s ≠ u) ∨
    (k = 1 ∧ t.2.1.1 = s ∧ t.2.2.1 = s ∧ s ≠ u) ∨
    ((k = 2 ∨ k = 3) ∧ t.2.1.1 = u ∧ t.2.2.1 ≠ u ∧ t.2.2.2 = t.2.1.2 ∧ s ∈ t.1.cols ∧
      s ≠ t.2.1.2) ∨
    ((k = 4 ∨ k = 5) ∧ t.2.1.1 = u ∧ t.2.2.1 ≠ u ∧ t.2.2.2 = s ∧ s ≠ t.2.1.2) := by
  obtain ⟨hu, -, hi, hj, hlt⟩ := rowTriples_spec ht
  rw [Rect.mem_edges] at hi hj
  unfold rowClass at hk
  by_cases h1 : t.2.1.1 = u
  · by_cases h2 : t.2.2.1 = u
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact Or.inl ⟨rfl, h1, h2, pairOther_spec _ hu⟩
    · by_cases h3 : t.2.2.2 = t.2.1.2
      · have hs := pairOther_spec t.1.2 hi.2
        simp only [h1, h2, h3, ↓reduceIte, Prod.mk.injEq] at hk
        obtain ⟨hk, rfl⟩ := hk
        refine Or.inr (Or.inr (Or.inl ⟨?_, h1, h2, h3, hs⟩))
        split_ifs at hk
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
      · simp only [h1, h2, h3, ↓reduceIte, Prod.mk.injEq] at hk
        obtain ⟨hk, rfl⟩ := hk
        refine Or.inr (Or.inr (Or.inr ⟨?_, h1, h2, rfl, h3⟩))
        split_ifs at hk
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
  · simp only [h1, ↓reduceIte, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hj1 : t.2.2.1 ≠ u := by
      intro h
      simp only [rowKey, h1, h, ↓reduceIte] at hlt
      have := t.2.2.2.isLt
      omega
    exact Or.inr (Or.inl ⟨rfl, rfl, pair_eq_of_ne t.1.1 hu hj.1 hi.1 hj1 h1, h1⟩)

private lemma rowFam_fst_mem_star {u v s : Fin n} {k : Fin 6} {t : Triple n}
    (ht : t ∈ rowTriples u v) (hk : rowClass u t = (k, s)) : t.2.1 ∈ star (rowU u k s) := by
  rw [rowU, mem_star_inl]
  rcases rowClass_spec ht hk with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩ | ⟨hk, h1, -⟩ | ⟨hk, h1, -⟩
  · simpa using h1
  · simpa using h1
  · rcases hk with rfl | rfl <;> simpa using h1
  · rcases hk with rfl | rfl <;> simpa using h1

private lemma rowFam_snd_mem_star {u v s : Fin n} {k : Fin 6} {t : Triple n}
    (ht : t ∈ rowTriples u v) (hk : rowClass u t = (k, s)) :
    t.2.2 ∈ star (rowV u k s t.2.1) := by
  rcases rowClass_spec ht hk with ⟨rfl, -, h2, -⟩ | ⟨rfl, -, h2, -⟩ | ⟨hk, -, -, h2, -⟩ |
      ⟨hk, -, -, h2, -⟩
  · simpa [rowV] using h2
  · simpa [rowV] using h2
  · rcases hk with rfl | rfl <;> simpa [rowV] using h2
  · rcases hk with rfl | rfl <;> simpa [rowV] using h2

private lemma rowThird_spec {u v s : Fin n} {k : Fin 6} {t : Triple n}
    (ht : t ∈ rowTriples u v) (hk : rowClass u t = (k, s)) :
    rowThird u k s t.2.1 ∈ t.1.edges ∧ t.2.1 ≠ rowThird u k s t.2.1 ∧
      t.2.2 ≠ rowThird u k s t.2.1 := by
  obtain ⟨hu, -, hi, hj, -⟩ := rowTriples_spec ht
  rw [Rect.mem_edges] at hi hj
  have ne1 : ∀ {x y : Fin n × Fin n}, x.1 ≠ y.1 → x ≠ y := fun h e => h (congrArg Prod.fst e)
  have ne2 : ∀ {x y : Fin n × Fin n}, x.2 ≠ y.2 → x ≠ y := fun h e => h (congrArg Prod.snd e)
  rcases rowClass_spec ht hk with ⟨rfl, h1, h2, hs, hsu⟩ | ⟨rfl, h1, h2, hsu⟩ |
      ⟨hk, h1, h2, h3, hs, hsi⟩ | ⟨hk, h1, h2, h3, hsi⟩
  · simp only [rowThird, ↓reduceIte]
    refine ⟨Rect.mem_edges.mpr ⟨hs, hi.2⟩, ne1 ?_, ne1 ?_⟩
    · rw [h1]; exact hsu.symm
    · rw [h2]; exact hsu.symm
  · simp only [rowThird, Fin.reduceEq, ↓reduceIte]
    refine ⟨Rect.mem_edges.mpr ⟨hu, hi.2⟩, ne1 ?_, ne1 ?_⟩
    · rw [h1]; exact hsu
    · rw [h2]; exact hsu
  · have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have hk1 : k ≠ 1 := by rcases hk with rfl | rfl <;> decide
    simp only [rowThird, hk0, hk1, ↓reduceIte]
    exact ⟨Rect.mem_edges.mpr ⟨hu, hs⟩, ne2 hsi.symm, ne1 h2⟩
  · have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have hk1 : k ≠ 1 := by rcases hk with rfl | rfl <;> decide
    simp only [rowThird, hk0, hk1, ↓reduceIte]
    refine ⟨Rect.mem_edges.mpr ⟨hu, h3 ▸ hj.2⟩, ne2 hsi.symm, ne1 h2⟩

/-- **[Ta, Lemma 18 (b)], [Ta, Table 2]**: the family of `𝓑_u` for the row `k` of the table and
the value `s` of its fixed parameter. -/
noncomputable def oneEndRowFamily (u v : Fin n) (k : Fin 6) (s : Fin n) : AdmFamily n where
  triples := (rowTriples u v).filter fun t => rowClass u t = (k, s)
  u := rowU u k s
  v := rowV u k s
  fst_mem_edges t ht := (rowTriples_spec (mem_filter.mp ht).1).2.2.1
  snd_mem_edges t ht := (rowTriples_spec (mem_filter.mp ht).1).2.2.2.1
  fst_ne_snd t ht := ne_of_apply_ne (rowKey u) (rowTriples_spec (mem_filter.mp ht).1).2.2.2.2.ne
  fst_mem_star t ht := rowFam_fst_mem_star (mem_filter.mp ht).1 (mem_filter.mp ht).2
  snd_mem_star t ht := rowFam_snd_mem_star (mem_filter.mp ht).1 (mem_filter.mp ht).2
  injOn t ht t' ht' h := by
    obtain ⟨ht, hk⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨ht', hk'⟩ := mem_filter.mp (mem_coe.mp ht')
    obtain ⟨-, -, hi, hj, hlt⟩ := rowTriples_spec ht
    obtain ⟨-, -, hi', hj', -⟩ := rowTriples_spec ht'
    obtain ⟨hw, hiw, hjw⟩ := rowThird_spec ht hk
    obtain ⟨hw', -, -⟩ := rowThird_spec ht' hk'
    have h1 : t.2.1 = t'.2.1 := congrArg Prod.fst h
    have h2 : t.2.2 = t'.2.2 := congrArg Prod.snd h
    rw [← h1] at hi' hw'
    rw [← h2] at hj'
    exact Prod.ext
      (rect_eq_of_three (ne_of_apply_ne (rowKey u) hlt.ne) hiw hjw hi hj hw hi' hj' hw') h

/-- The rectangle of a triple of `oneEndRowFamily u v k s` is in `𝓑_u`, and neither slot is
`e = (u, v)`. -/
theorem oneEndRowFamily_mem {u v s : Fin n} {k : Fin 6} {t : Triple n}
    (ht : t ∈ (oneEndRowFamily u v k s).triples) :
    t.1 ∈ oneEndRow u v ∧ t.2.1 ≠ (u, v) ∧ t.2.2 ≠ (u, v) := by
  have ht := (mem_filter.mp ht).1
  have hC : t.1 ∈ oneEndRow u v := (mem_keyTriples.mp ht).1
  obtain ⟨-, -, hi, hj, -⟩ := rowTriples_spec ht
  have he := notMem_edges_of_mem_oneEndRow hC
  exact ⟨hC, fun h => he (h ▸ hi), fun h => he (h ▸ hj)⟩

/-- The families `(k, s)` partition `rowTriples u v`. -/
theorem sum_oneEndRowFamily (u v : Fin n) {M : Type*} [AddCommMonoid M] (Φ : Triple n → M) :
    ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndRowFamily u v k s).triples, Φ t =
      ∑ C ∈ oneEndRow u v, ∑ ij ∈ keyPairs (rowKey u) C.edges, Φ (C, ij) := by
  have h := sum_fiberwise (rowTriples u v) (rowClass u) Φ
  rw [Fintype.sum_prod_type, rowTriples, sum_keyTriples] at h
  exact h

/-- **[Ta, Lemma 18 (b)], order two, for `𝓑_u`.** The pairs of `C ∈ 𝓑_u` in the order
`rowOrder u` are the triples of the families `(k, s)`. -/
theorem sum_oneEndRowFamily_pairs (u v : Fin n) {M : Type*} [AddCommMonoid M]
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → Fin n × Fin n → M) :
    ∑ C ∈ oneEndRow u v, ∑ S ∈ C.edges.powersetCard 2, Φ C (rowOrder u S).1 (rowOrder u S).2 =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndRowFamily u v k s).triples, Φ t.1 t.2.1 t.2.2 := by
  rw [sum_oneEndRowFamily u v fun t => Φ t.1 t.2.1 t.2.2]
  refine sum_congr rfl fun C hC => (sum_keyPairs ((u, u), (u, u)) (rowKey_injOn ?_)
    fun ij => Φ C ij.1 ij.2).symm
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hC
  exact hC.1

/-- **[Ta, Lemma 18 (b)], order one, for `𝓑_u`.** Each slot of `C ∈ 𝓑_u` occurs in three
triples. -/
theorem sum_oneEndRowFamily_slots (u v : Fin n)
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ) :
    3 * ∑ C ∈ oneEndRow u v, ∑ i ∈ C.edges, Φ C i =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndRowFamily u v k s).triples,
        (Φ t.1 t.2.1 + Φ t.1 t.2.2) := by
  rw [sum_oneEndRowFamily u v fun t => Φ t.1 t.2.1 + Φ t.1 t.2.2, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hC
  dsimp only
  rw [sum_keyPairs_add (rowKey_injOn hC.1) (Φ C), Rect.card_edges]
  norm_num

/-- **[Ta, Lemma 18 (b)], order zero, for `𝓑_u`.** Each rectangle of `𝓑_u` occurs in six
triples. -/
theorem sum_oneEndRowFamily_rects (u v : Fin n) (Φ : Rect (Fin n) (Fin n) → ℝ) :
    6 * ∑ C ∈ oneEndRow u v, Φ C =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndRowFamily u v k s).triples, Φ t.1 := by
  rw [sum_oneEndRowFamily u v fun t => Φ t.1, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hC
  dsimp only
  rw [sum_const, card_keyPairs (rowKey_injOn hC.1), Rect.card_edges, nsmul_eq_mul]
  norm_num [Nat.choose]

/-! ### The transpose: `𝓑_v` -/

/-- The key of the transposed [Ta, Table 2] for the column `v`. -/
def colKey (v : Fin n) (x : Fin n × Fin n) : ℕ := rowKey v x.swap

/-- The order of the transposed [Ta, Table 2]: the orientation along `colKey v`. -/
noncomputable def colOrder (v : Fin n) :
    Finset (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) :=
  orient (colKey v) ((v, v), (v, v))

/-- `colKey v` is injective on the slots of a rectangle with the column `v`. -/
theorem colKey_injOn {v : Fin n} {C : Rect (Fin n) (Fin n)} (hv : v ∈ C.cols) :
    Set.InjOn (colKey v) C.edges := by
  intro x hx y hy hxy
  have h := rowKey_injOn (C := C.swap) hv (Rect.mem_edges_swap.mpr (mem_coe.mp hx))
    (Rect.mem_edges_swap.mpr (mem_coe.mp hy)) hxy
  exact Prod.swap_injective h

/-- `colOrder v` orients each pair of a rectangle with the column `v`: the hypothesis `ho` of
[Ta, (8)] (`jNormSq_elevenMap_mul_le`). -/
theorem colOrder_spec {v : Fin n} {C : Rect (Fin n) (Fin n)} (hv : v ∈ C.cols) :
    ∀ S ∈ C.edges.powersetCard 2, S = {(colOrder v S).1, (colOrder v S).2} :=
  fun _ hS => (orient_spec (colKey_injOn hv) hS).2

/-- **[Ta, Lemma 18 (b)] for `𝓑_v`**: the transpose of the family `(k, s)` of `𝓑_v` seen from
the column `v` as a row. -/
noncomputable def oneEndColFamily (u v : Fin n) (k : Fin 6) (s : Fin n) : AdmFamily n :=
  (oneEndRowFamily v u k s).swap

/-- The rectangle of a triple of `oneEndColFamily u v k s` is in `𝓑_v`, and neither slot is
`e = (u, v)`. -/
theorem oneEndColFamily_mem {u v s : Fin n} {k : Fin 6} {t : Triple n}
    (ht : t ∈ (oneEndColFamily u v k s).triples) :
    t.1 ∈ oneEndCol u v ∧ t.2.1 ≠ (u, v) ∧ t.2.2 ≠ (u, v) := by
  obtain ⟨hC, hi, hj⟩ := oneEndRowFamily_mem (AdmFamily.mem_swap.mp ht)
  refine ⟨?_, fun h => hi ?_, fun h => hj ?_⟩
  · rw [oneEndCol_eq_map_swap]
    exact mem_image.mpr ⟨t.1.swap, hC, rfl⟩
  · simp [swapTriple, h]
  · simp [swapTriple, h]

/-- The families `(k, s)` of `𝓑_v` partition the ordered pairs of its rectangles along
`colKey v`. -/
theorem sum_oneEndColFamily (u v : Fin n) {M : Type*} [AddCommMonoid M] (Φ : Triple n → M) :
    ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndColFamily u v k s).triples, Φ t =
      ∑ C ∈ oneEndCol u v, ∑ ij ∈ keyPairs (colKey v) C.edges, Φ (C, ij) := by
  simp only [oneEndColFamily, AdmFamily.sum_swap]
  rw [sum_oneEndRowFamily v u fun t => Φ (swapTriple t), oneEndCol_eq_map_swap,
    sum_image fun C _ C' _ h => Rect.swap_injective h]
  refine sum_congr rfl fun C _ => ?_
  refine sum_nbij' (fun ij => (ij.1.swap, ij.2.swap)) (fun ij => (ij.1.swap, ij.2.swap))
    (fun ij hij => ?_) (fun ij hij => ?_) (fun ij _ => rfl) (fun ij _ => rfl) (fun ij _ => rfl)
  · obtain ⟨h1, h2, h3⟩ := mem_keyPairs.mp hij
    exact mem_keyPairs.mpr ⟨Rect.mem_edges_swap.mpr h1, Rect.mem_edges_swap.mpr h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := mem_keyPairs.mp hij
    exact mem_keyPairs.mpr ⟨Rect.mem_edges_swap.mp h1, Rect.mem_edges_swap.mp h2, h3⟩

private lemma mem_cols_of_mem_oneEndCol {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hC : C ∈ oneEndCol u v) : v ∈ C.cols := by
  simp only [oneEndCol, mem_filter, mem_univ, true_and] at hC
  exact hC.1

/-- **[Ta, Lemma 18 (b)], order two, for `𝓑_v`.** -/
theorem sum_oneEndColFamily_pairs (u v : Fin n) {M : Type*} [AddCommMonoid M]
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → Fin n × Fin n → M) :
    ∑ C ∈ oneEndCol u v, ∑ S ∈ C.edges.powersetCard 2, Φ C (colOrder v S).1 (colOrder v S).2 =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndColFamily u v k s).triples, Φ t.1 t.2.1 t.2.2 := by
  rw [sum_oneEndColFamily u v fun t => Φ t.1 t.2.1 t.2.2]
  exact sum_congr rfl fun C hC => (sum_keyPairs ((v, v), (v, v))
    (colKey_injOn (mem_cols_of_mem_oneEndCol hC)) fun ij => Φ C ij.1 ij.2).symm

/-- **[Ta, Lemma 18 (b)], order one, for `𝓑_v`.** Each slot of `C ∈ 𝓑_v` occurs in three
triples. -/
theorem sum_oneEndColFamily_slots (u v : Fin n)
    (Φ : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ) :
    3 * ∑ C ∈ oneEndCol u v, ∑ i ∈ C.edges, Φ C i =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndColFamily u v k s).triples,
        (Φ t.1 t.2.1 + Φ t.1 t.2.2) := by
  rw [sum_oneEndColFamily u v fun t => Φ t.1 t.2.1 + Φ t.1 t.2.2, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  dsimp only
  rw [sum_keyPairs_add (colKey_injOn (mem_cols_of_mem_oneEndCol hC)) (Φ C), Rect.card_edges]
  norm_num

/-- **[Ta, Lemma 18 (b)], order zero, for `𝓑_v`.** Each rectangle of `𝓑_v` occurs in six
triples. -/
theorem sum_oneEndColFamily_rects (u v : Fin n) (Φ : Rect (Fin n) (Fin n) → ℝ) :
    6 * ∑ C ∈ oneEndCol u v, Φ C =
      ∑ k : Fin 6, ∑ s : Fin n, ∑ t ∈ (oneEndColFamily u v k s).triples, Φ t.1 := by
  rw [sum_oneEndColFamily u v fun t => Φ t.1, mul_sum]
  refine sum_congr rfl fun C hC => ?_
  dsimp only
  rw [sum_const, card_keyPairs (colKey_injOn (mem_cols_of_mem_oneEndCol hC)), Rect.card_edges,
    nsmul_eq_mul]
  norm_num [Nat.choose]

end QuantumQueryProblems.FourCycle.Quadratic
