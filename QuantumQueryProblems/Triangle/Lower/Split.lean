import QuantumQueryProblems.Triangle.Lower.DetectCost

/-!
# Splitting a vertex set: the combinatorics of the finder

The finder (`Finder.lean`) keeps a vertex set `S` that contains a triangle, and halves it at
every level. This module holds the combinatorial facts it uses.

* **Triangles inside a set** (`HasTriIn G U`).
* **Restricting a detector to a set.** `enumMap U m` lists `U` in increasing order on the first
  `|U|` vertices of `Fin m` and sends the other vertices to `none`. Through `pairMap` and
  `padRead`, detection on `m` vertices then asks for a triangle of `G` inside `U`, provided
  `|U| ≤ m` (`testFun_iff`).
* **Eight parts and their unions of three.** List `S` in increasing order; the element in
  position `i` lies in part `i mod 8`. A triangle meets at most three parts, so it lies in one
  of the 56 unions of three parts (`exists_partUnion`). Each union has at most `⌊m/2⌋`
  elements when `|S| ≤ m` and `m ≥ 25` (`card_partUnion_le`), since a part has at most
  `⌊|S|/8⌋ + 1` elements and `3(⌊m/8⌋ + 1) ≤ ⌊m/2⌋` for `m ≥ 25`.
* **The next set** (`nextSet`): the union whose test answered `true`. With correct test answers
  it still contains a triangle (`hasTriIn_nextSet`).
* **The base case** (`baseDecode`): once `|S| ≤ 24`, reading all pairs of `Fin 24` along
  `enumMap S 24` shows a triangle of `G` inside `S`, which is mapped back to `Fin N`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- **A triangle of `G` inside `U`.** -/
def HasTriIn {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) : Prop :=
  ∃ u v w, u ∈ U ∧ v ∈ U ∧ w ∈ U ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj u w

/-- A graph that is not triangle-free has a triangle inside the whole vertex set. -/
theorem hasTriIn_univ {N : ℕ} {G : SimpleGraph (Fin N)} (h : ¬ G.CliqueFree 3) :
    HasTriIn G Finset.univ := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.is3Clique_iff] at h
  obtain ⟨_, a, b, c, hab, hac, hbc, -⟩ := h
  exact ⟨a, b, c, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, hab, hbc, hac⟩

/-! ## Restricting a detector to a vertex set -/

/-- **Listing `U` in `Fin m`**: vertex `a < |U|` of `Fin m` is the `a`-th element of `U` in
increasing order; the other vertices map to `none`. -/
noncomputable def enumMap {N : ℕ} (U : Finset (Fin N)) (m : ℕ) : Fin m → Option (Fin N) :=
  fun a => if h : (a : ℕ) < U.card then some (U.orderEmbOfFin rfl ⟨a, h⟩) else none

/-- `enumMap` is injective where it is defined. -/
theorem enumMap_inj {N : ℕ} (U : Finset (Fin N)) (m : ℕ) :
    ∀ a b u, enumMap U m a = some u → enumMap U m b = some u → a = b := by
  intro a b u ha hb
  unfold enumMap at ha hb
  split_ifs at ha hb with h1 h2
  have := (U.orderEmbOfFin rfl).injective (Option.some_injective _ (ha.trans hb.symm))
  exact Fin.ext (Fin.mk.inj this)

/-- `enumMap` lands in `U`. -/
theorem enumMap_mem {N : ℕ} {U : Finset (Fin N)} {m : ℕ} {a : Fin m} {u : Fin N}
    (h : enumMap U m a = some u) : u ∈ U := by
  unfold enumMap at h
  split_ifs at h with h1
  rw [← Option.some_injective _ h]
  exact Finset.orderEmbOfFin_mem _ _ _

/-- When `|U| ≤ m`, every element of `U` is listed. -/
theorem exists_enumMap {N : ℕ} {U : Finset (Fin N)} {m : ℕ} (hU : U.card ≤ m) {u : Fin N}
    (hu : u ∈ U) : ∃ a, enumMap U m a = some u := by
  have hr : u ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  obtain ⟨i, hi⟩ := hr
  refine ⟨⟨i, lt_of_lt_of_le i.isLt hU⟩, ?_⟩
  simp [enumMap, i.isLt, hi]

/-- **The test of `U` at size `m`**: detection on `m` vertices, run on `G` restricted to `U`
(the other vertices of `Fin m` isolated). -/
noncomputable def testFun {N : ℕ} (U : Finset (Fin N)) (m : ℕ) (G : SimpleGraph (Fin N)) :
    Bool :=
  triDetect m (padRead (pairMap (enumMap U m)) (adjRead G))

/-- When `|U| ≤ m`, the test of `U` answers whether `G` has a triangle inside `U`. -/
theorem testFun_iff {N : ℕ} {U : Finset (Fin N)} {m : ℕ} (hU : U.card ≤ m)
    (G : SimpleGraph (Fin N)) : testFun U m G = true ↔ HasTriIn G U := by
  unfold testFun
  rw [triDetect_padRead_pairMap _ (enumMap_inj U m), graphOf_adjRead]
  constructor
  · rintro ⟨u, v, w, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, huv, hvw, huw⟩
    exact ⟨u, v, w, enumMap_mem ha, enumMap_mem hb, enumMap_mem hc, huv, hvw, huw⟩
  · rintro ⟨u, v, w, hu, hv, hw, huv, hvw, huw⟩
    exact ⟨u, v, w, exists_enumMap hU hu, exists_enumMap hU hv, exists_enumMap hU hw, huv, hvw,
      huw⟩

/-! ## Eight parts and their unions of three -/

/-- The three-element sets of parts. -/
abbrev Tri8 : Type := {T : Finset (Fin 8) // T.card = 3}

/-- An enumeration of the `56 = C(8, 3)` three-element sets of parts. -/
noncomputable def tri8Equiv : Fin 56 ≃ Tri8 :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len]; rfl)).symm

/-- **The union of the parts in `T`.** List `S` in increasing order; the element in position `i`
lies in part `i mod 8`. -/
noncomputable def partUnion {N : ℕ} (S : Finset (Fin N)) (T : Finset (Fin 8)) :
    Finset (Fin N) :=
  (Finset.univ.filter fun i : Fin S.card =>
      (⟨(i : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) ∈ T).map
    (S.orderEmbOfFin rfl).toEmbedding

/-- A union of parts of `S` lies in `S`. -/
theorem partUnion_subset {N : ℕ} (S : Finset (Fin N)) (T : Finset (Fin 8)) :
    partUnion S T ⊆ S := by
  intro x hx
  simp only [partUnion, Finset.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem _ _ _

/-- **A union of three parts is at most half as large**, once `|S| ≤ m` with `m ≥ 25`. -/
theorem card_partUnion_le {N : ℕ} {S : Finset (Fin N)} {T : Finset (Fin 8)} (hT : T.card = 3)
    {m : ℕ} (hS : S.card ≤ m) (hm : 25 ≤ m) : (partUnion S T).card ≤ m / 2 := by
  unfold partUnion
  rw [Finset.card_map]
  have hres : ∀ r : Fin 8,
      (Finset.univ.filter fun i : Fin S.card => (i : ℕ) % 8 = r).card ≤ S.card / 8 + 1 := by
    intro r
    calc _ ≤ (Finset.range (S.card / 8 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun i => (i : ℕ) / 8) ?_ ?_
          · intro i _
            simp only [Finset.coe_range, Set.mem_Iio]
            have := i.isLt
            omega
          · intro i hi j hj hij
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
            simp only at hij
            exact Fin.ext (by omega)
      _ = S.card / 8 + 1 := Finset.card_range _
  calc _ ≤ (T.biUnion fun r => Finset.univ.filter fun i : Fin S.card => (i : ℕ) % 8 = r).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_biUnion.2 ⟨_, hi, by simp⟩
    _ ≤ ∑ r ∈ T, (Finset.univ.filter fun i : Fin S.card => (i : ℕ) % 8 = r).card :=
        Finset.card_biUnion_le
    _ ≤ T.card • (S.card / 8 + 1) := Finset.sum_le_card_nsmul _ _ _ fun r _ => hres r
    _ ≤ m / 2 := by rw [hT, smul_eq_mul]; omega

/-- **A triangle inside `S` lies inside one of the 56 unions of three parts.** -/
theorem exists_partUnion {N : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)}
    (h : HasTriIn G S) : ∃ i : Fin 56, HasTriIn G (partUnion S (tri8Equiv i).1) := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw⟩ := h
  have hr : ∀ x ∈ S, ∃ i : Fin S.card, S.orderEmbOfFin rfl i = x := fun x hx => by
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨i₁, rfl⟩ := hr u hu
  obtain ⟨i₂, rfl⟩ := hr v hv
  obtain ⟨i₃, rfl⟩ := hr w hw
  let f : Fin S.card → Fin 8 := fun i => ⟨(i : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩
  have hcard : ({f i₁, f i₂, f i₃} : Finset (Fin 8)).card ≤ 3 := Finset.card_le_three
  obtain ⟨T, hsub, hT⟩ := Finset.exists_superset_card_eq hcard (by simp)
  refine ⟨tri8Equiv.symm ⟨T, hT⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  have hmem : ∀ i, f i ∈ T → S.orderEmbOfFin rfl i ∈ partUnion S T := fun i hi => by
    simp only [partUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, rfl⟩
  exact ⟨_, _, _, hmem _ (hsub (by simp)), hmem _ (hsub (by simp)), hmem _ (hsub (by simp)),
    huv, hvw, huw⟩

/-! ## The next set -/

/-- **The next vertex set**: the union of a test that answered `true`, or of the first union if
none did. -/
noncomputable def nextSet {N : ℕ} (S : Finset (Fin N)) (b : Fin 56 → Bool) : Finset (Fin N) :=
  partUnion S (tri8Equiv (if h : ∃ i, b i = true then h.choose else 0)).1

/-- The next set is at most half as large, whatever the test answers. -/
theorem card_nextSet_le {N : ℕ} {S : Finset (Fin N)} {m : ℕ} (hS : S.card ≤ m) (hm : 25 ≤ m)
    (b : Fin 56 → Bool) : (nextSet S b).card ≤ m / 2 := by
  unfold nextSet
  exact card_partUnion_le (tri8Equiv _).2 hS hm

/-- **With correct test answers, the next set still contains a triangle.** The tests are run at
size `m / 2`, which each union fits. -/
theorem hasTriIn_nextSet {N : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {m : ℕ}
    (hS : S.card ≤ m) (hm : 25 ≤ m) (hG : HasTriIn G S) :
    HasTriIn G (nextSet S fun i => testFun (partUnion S (tri8Equiv i).1) (m / 2) G) := by
  obtain ⟨i₀, hi₀⟩ := exists_partUnion hG
  have hfit : ∀ i, (partUnion S (tri8Equiv i).1).card ≤ m / 2 := fun i =>
    card_partUnion_le (tri8Equiv i).2 hS hm
  have hex : ∃ i, testFun (partUnion S (tri8Equiv i).1) (m / 2) G = true :=
    ⟨i₀, (testFun_iff (hfit i₀) G).2 hi₀⟩
  unfold nextSet
  rw [dite_eq_left hex]
  exact (testFun_iff (hfit _) G).1 hex.choose_spec

/-! ## The base case -/

/-- **Decoding a triangle from the read pairs of `Fin 24`.** If the record shows a triangle of
the graph on `Fin 24`, map its vertices to `Fin N` along `enumMap S 24`; otherwise output
`(v₀, v₀, v₀)`. -/
noncomputable def baseDecode {N : ℕ} (v₀ : Fin N) (S : Finset (Fin N))
    (r : Sym2 (Fin 24) → Option Bool) : Fin N × Fin N × Fin N := by
  classical
  exact if h : ∃ t, IsTriangleOut (graphOf fun e => (r e).getD false) t then
    ((enumMap S 24 h.choose.1).getD v₀, (enumMap S 24 h.choose.2.1).getD v₀,
      (enumMap S 24 h.choose.2.2).getD v₀)
  else (v₀, v₀, v₀)

/-- **The base case is exact**: if `|S| ≤ 24` and `G` has a triangle inside `S`, decoding the
complete record of the pairs of `Fin 24`, read along `enumMap S 24`, gives a triangle of `G`. -/
theorem baseDecode_good {N : ℕ} (v₀ : Fin N) {S : Finset (Fin N)} (hS : S.card ≤ 24)
    {G : SimpleGraph (Fin N)} (hG : HasTriIn G S) :
    IsTriangleOut G
      (baseDecode v₀ S fun e => some (padRead (pairMap (enumMap S 24)) (adjRead G) e)) := by
  have hg := enumMap_inj S 24
  have hgraph : (graphOf fun e => (some (padRead (pairMap (enumMap S 24)) (adjRead G) e)).getD
      false) = graphOf (padRead (pairMap (enumMap S 24)) (adjRead G)) := rfl
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw⟩ := hG
  obtain ⟨a, ha⟩ := exists_enumMap hS hu
  obtain ⟨b, hb⟩ := exists_enumMap hS hv
  obtain ⟨c, hc⟩ := exists_enumMap hS hw
  have hex : ∃ t, IsTriangleOut (graphOf fun e =>
      (some (padRead (pairMap (enumMap S 24)) (adjRead G) e)).getD false) t := by
    refine ⟨(a, b, c), ?_⟩
    simp only [IsTriangleOut, hgraph, adj_graphOf_padRead_pairMap _ hg, graphOf_adjRead]
    exact ⟨⟨u, v, ha, hb, huv⟩, ⟨v, w, hb, hc, hvw⟩, ⟨u, w, ha, hc, huw⟩⟩
  unfold baseDecode
  rw [dite_eq_left hex]
  have hspec := hex.choose_spec
  simp only [IsTriangleOut, hgraph, adj_graphOf_padRead_pairMap _ hg, graphOf_adjRead] at hspec
  obtain ⟨⟨u₁, v₁, hu₁, hv₁, h₁⟩, ⟨v₂, w₂, hv₂, hw₂, h₂⟩, ⟨u₃, w₃, hu₃, hw₃, h₃⟩⟩ := hspec
  rw [hu₃] at hu₁
  rw [hv₁] at hv₂
  rw [hw₂] at hw₃
  obtain rfl := Option.some_injective _ hu₁
  obtain rfl := Option.some_injective _ hv₂
  obtain rfl := Option.some_injective _ hw₃
  simp only [IsTriangleOut, hu₃, hv₁, hw₂, Option.getD_some]
  exact ⟨h₁, h₂, h₃⟩

end QuantumQueryProblems.Triangle.Lower
