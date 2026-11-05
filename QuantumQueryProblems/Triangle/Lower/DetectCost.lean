import QuantumQueryProblems.Triangle.Lower.Main
import QuantumQueryComplexity.Quantum.Characterization
import QuantumQueryComplexity.Quantum.Simulation
import QuantumQueryComplexity.Duality.Main
import QuantumQueryComplexity.OrAnd

/-!
# The cost of triangle detection, and its regularity

Triangle detection on `m` vertices as a **total** Boolean function of the pair bits:
`triDetect m x` is `true` iff the graph whose edges are the non-diagonal pairs read `true` by `x`
(`graphOf x`) contains a triangle. Diagonal bits are ignored. Its bounded-error XOR query
complexity is `detCost m`, the `D(m)` of the search-to-decision reduction of
Cornelissen–Gilani–Patro [CGP26, Lemma 3.4].

Two properties of `D` drive that reduction:

* **Monotonicity** (`detCost_mono`): `D(m) ≤ D(m')` for `m ≤ m'`. A graph on `m` vertices is
  padded with isolated vertices; the padding is the library's index restriction with known zeros.
* **Regularity** (`detCost_regular`): `√k · D(m) ≤ 2¹⁵·72 · D(km)`. A graph on `km` vertices can
  be `k` disjoint graphs on `m` vertices, so `triDetect (km)` contains `OR_k ∘ triDetect m` as a
  restriction. The library's characterization `(1/72)·ADV± ≤ Qˣ_{1/3} ≤ 2¹⁵·ADV±`
  (`xorQQuery_characterized_by_advPM`), exact composition `ADV±(f ∘ g) = ADV±(f)·ADV±(g)`
  (`advPM_composeFun_eq`) and `√k ≤ ADV±(OR_k)` (`sqrt_card_le_advPM_orN`) then give the bound.
  [CGP26] cite Reichardt's composition theorem for this step.

Regularity bounds the cost at small sizes by the cost at large sizes. This is what lets the
reduction recurse on smaller vertex sets without a logarithmic loss.

## Main definitions

* `graphOf x`, `triDetect m`, `detCost m`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- The graph on `Fin m` whose edges are the non-diagonal pairs read `true` by `x`. -/
def graphOf {m : ℕ} (x : Sym2 (Fin m) → Bool) : SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet {e | x e = true}

/-- **Triangle detection on `m` vertices**, a total Boolean function of the pair bits: `true` iff
`graphOf x` contains a triangle. -/
noncomputable def triDetect (m : ℕ) (x : Sym2 (Fin m) → Bool) : Bool := by
  classical exact decide (¬ (graphOf x).CliqueFree 3)

/-- **The detection cost** `D(m)`: the bounded-error (error `1/3`) XOR query complexity of
`triDetect m`. -/
noncomputable def detCost (m : ℕ) : ℕ :=
  xorQQueryOn (id : (Sym2 (Fin m) → Bool) → Sym2 (Fin m) → Bool) (triDetect m) (1 / 3)

/-- **Pairs along a partial vertex map.** `s(a, b)` goes to `s(u, v)` when `g a = some u` and
`g b = some v`, and to `none` (a known zero, for `padRead`) otherwise. -/
def pairMap {m n : ℕ} (g : Fin m → Option (Fin n)) : Sym2 (Fin m) → Option (Sym2 (Fin n)) :=
  Sym2.lift ⟨fun a b => (g a).bind fun u => (g b).map fun v => s(u, v), by
    intro a b
    cases ha : g a <;> cases hb : g b <;> simp [ha, hb, Sym2.eq_swap]⟩

/-- `triDetect` is `true` exactly when `graphOf x` has three pairwise adjacent vertices. -/
private theorem triDetect_eq_true_iff {m : ℕ} (x : Sym2 (Fin m) → Bool) :
    triDetect m x = true ↔
      ∃ a b c : Fin m, (graphOf x).Adj a b ∧ (graphOf x).Adj b c ∧ (graphOf x).Adj a c := by
  classical
  unfold triDetect
  rw [decide_eq_true_iff]
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.is3Clique_iff]
  constructor
  · rintro ⟨_, a, b, c, hab, hac, hbc, -⟩
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    exact ⟨{a, b, c}, a, b, c, hab, hac, hbc, rfl⟩

/-- Along a partial vertex map that is injective where defined, the graph of the pulled-back bits
is the pulled-back graph. -/
theorem adj_graphOf_padRead_pairMap {m n : ℕ} (g : Fin m → Option (Fin n))
    (hg : ∀ a b u, g a = some u → g b = some u → a = b) (y : Sym2 (Fin n) → Bool)
    (a b : Fin m) :
    (graphOf (padRead (pairMap g) y)).Adj a b ↔
      ∃ u v, g a = some u ∧ g b = some v ∧ (graphOf y).Adj u v := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, padRead, pairMap,
    Sym2.lift_mk]
  cases ha : g a with
  | none => simp
  | some u =>
    cases hb : g b with
    | none => simp
    | some v =>
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, exists_and_left,
        exists_eq_left']
      refine and_congr_right fun _ => not_congr ⟨fun hab => ?_, fun huv => hg a b u ha ?_⟩
      · subst hab
        exact Option.some_injective _ (ha.symm.trans hb)
      · rw [hb, huv]

/-- Along a partial vertex map that is injective where defined, detection on the pulled-back bits
asks for a triangle of `graphOf y` inside the image of the map. -/
theorem triDetect_padRead_pairMap {m n : ℕ} (g : Fin m → Option (Fin n))
    (hg : ∀ a b u, g a = some u → g b = some u → a = b) (y : Sym2 (Fin n) → Bool) :
    triDetect m (padRead (pairMap g) y) = true ↔
      ∃ u v w : Fin n, (∃ a, g a = some u) ∧ (∃ b, g b = some v) ∧ (∃ c, g c = some w) ∧
        (graphOf y).Adj u v ∧ (graphOf y).Adj v w ∧ (graphOf y).Adj u w := by
  simp only [triDetect_eq_true_iff, adj_graphOf_padRead_pairMap g hg]
  constructor
  · rintro ⟨a, b, c, ⟨u, v, ha, hb, huv⟩, ⟨v', w, hb', hc, hvw⟩, ⟨u', w', ha', hc', huw⟩⟩
    obtain rfl : v = v' := Option.some_injective _ (hb.symm.trans hb')
    obtain rfl : u = u' := Option.some_injective _ (ha.symm.trans ha')
    obtain rfl : w = w' := Option.some_injective _ (hc.symm.trans hc')
    exact ⟨u, v, w, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, huv, hvw, huw⟩
  · rintro ⟨u, v, w, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, huv, hvw, huw⟩
    exact ⟨a, b, c, ⟨u, v, ha, hb, huv⟩, ⟨v, w, hb, hc, hvw⟩, ⟨u, w, ha, hc, huw⟩⟩

/-- The detection cost is attained: some XOR algorithm detects with error `1/3` in exactly
`detCost m` queries. -/
theorem detCost_mem (m : ℕ) :
    detCost m ∈ XorQueryCounts (id : (Sym2 (Fin m) → Bool) → Sym2 (Fin m) → Bool)
      (triDetect m) (1 / 3) := by
  exact Nat.sInf_mem (xorQueryCounts_nonempty (fun x y hxy => by rw [show x = y from hxy])
    (by norm_num))

/-- Reading a graph's adjacency bits and forgetting the diagonal gives the graph back. -/
theorem graphOf_adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : graphOf (adjRead G) = G := by
  ext a b
  simp only [graphOf, adjRead, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_eq,
    SimpleGraph.mem_edgeSet]
  exact ⟨And.left, fun h => ⟨h, h.ne⟩⟩

/-- On adjacency bits, `triDetect` answers whether the graph contains a triangle. -/
theorem triDetect_adjRead {N : ℕ} (G : SimpleGraph (Fin N)) :
    triDetect N (adjRead G) = true ↔ ¬ G.CliqueFree 3 := by
  simp only [triDetect, decide_eq_true_eq, graphOf_adjRead]

/-- The partial vertex map `Fin m' → Option (Fin m)` keeping the vertices below `m`. -/
private def truncVert (m : ℕ) {m' : ℕ} (a : Fin m') : Option (Fin m) :=
  if h : (a : ℕ) < m then some ⟨a, h⟩ else none

/-- `truncVert` is injective where defined. -/
private theorem truncVert_inj {m m' : ℕ} (a b : Fin m') (u : Fin m)
    (ha : truncVert m a = some u) (hb : truncVert m b = some u) : a = b := by
  simp only [truncVert] at ha hb
  split_ifs at ha hb with h1 h2
  obtain rfl := Option.some_injective _ ha
  exact Fin.ext (congrArg Fin.val (Option.some_injective _ hb)).symm

/-- Every vertex of `Fin m` is hit by `truncVert`, at its copy in `Fin m'`. -/
private theorem truncVert_castLE {m m' : ℕ} (h : m ≤ m') (u : Fin m) :
    truncVert m (Fin.castLE h u) = some u := by
  simp [truncVert, u.isLt]

/-- **Monotonicity**: detection on `m` vertices is no harder than on `m' ≥ m` vertices. -/
theorem detCost_mono {m m' : ℕ} (h : m ≤ m') : detCost m ≤ detCost m' := by
  refine xorQQueryOn_le_of_padRead (pairMap (truncVert m)) ⟨_, detCost_mem m'⟩
    fun y => ⟨padRead (pairMap (truncVert m)) y, rfl, ?_⟩
  rw [Bool.eq_iff_iff, triDetect_padRead_pairMap _ truncVert_inj, triDetect_eq_true_iff]
  constructor
  · rintro ⟨u, v, w, -, -, -, huv, hvw, huw⟩
    exact ⟨u, v, w, huv, hvw, huw⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    exact ⟨u, v, w, ⟨_, truncVert_castLE h u⟩, ⟨_, truncVert_castLE h v⟩,
      ⟨_, truncVert_castLE h w⟩, huv, hvw, huw⟩

/-- **Pairs inside blocks.** For a block decomposition `e : Fin k × Fin m ≃ Fin n` of the vertices,
`s(u, v)` goes to block `i` and pair `s(a, b)` when `e.symm u = (i, a)` and `e.symm v = (i, b)`,
and to `none` (a known zero, for `padRead`) when `u` and `v` lie in different blocks. -/
private def blockMap {k m n : ℕ} (e : Fin k × Fin m ≃ Fin n) :
    Sym2 (Fin n) → Option (Fin k × Sym2 (Fin m)) :=
  Sym2.lift ⟨fun u v => if (e.symm u).1 = (e.symm v).1 then
      some ((e.symm u).1, s((e.symm u).2, (e.symm v).2)) else none, by
    intro u v
    by_cases h : (e.symm u).1 = (e.symm v).1
    · simp [h, Sym2.eq_swap]
    · simp [h, Ne.symm h]⟩

/-- Along `blockMap`, the graph of the pulled-back bits is the disjoint union of the block
graphs. -/
private theorem adj_graphOf_padRead_blockMap {k m n : ℕ} (e : Fin k × Fin m ≃ Fin n)
    (y : Fin k × Sym2 (Fin m) → Bool) (u v : Fin n) :
    (graphOf (padRead (blockMap e) y)).Adj u v ↔ (e.symm u).1 = (e.symm v).1 ∧
      (graphOf fun j => y ((e.symm u).1, j)).Adj (e.symm u).2 (e.symm v).2 := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, padRead, blockMap,
    Sym2.lift_mk]
  by_cases h : (e.symm u).1 = (e.symm v).1
  · have hne : u ≠ v ↔ (e.symm u).2 ≠ (e.symm v).2 := by
      rw [Ne, Ne, ← e.symm.injective.eq_iff, Prod.ext_iff]
      simp [h]
    simp [h, hne]
  · simp [h]

/-- `orN` is `true` exactly when some bit is `true`. -/
private theorem orN_eq_true_iff_exists {ι : Type*} [Fintype ι] (x : ι → Bool) :
    orN x = true ↔ ∃ i, x i = true := by
  simp [orN]

/-- Along `blockMap`, detection on the pulled-back bits is `OR` of detection in the blocks: a
triangle of a disjoint union of graphs lies inside one block. -/
private theorem triDetect_padRead_blockMap {k m n : ℕ} (e : Fin k × Fin m ≃ Fin n)
    (y : Fin k × Sym2 (Fin m) → Bool) :
    triDetect n (padRead (blockMap e) y) = composeFun orN (triDetect m) y := by
  rw [Bool.eq_iff_iff, triDetect_eq_true_iff]
  have hslice : ∀ i, slice y i = fun j => y (i, j) := fun i => funext fun j => slice_apply y i j
  simp only [composeFun, composeFunFam, orN_eq_true_iff_exists, tilde_apply, hslice,
    triDetect_eq_true_iff, adj_graphOf_padRead_blockMap]
  constructor
  · rintro ⟨a, b, c, ⟨hab, hab'⟩, ⟨hbc, hbc'⟩, ⟨-, hac'⟩⟩
    refine ⟨(e.symm a).1, (e.symm a).2, (e.symm b).2, (e.symm c).2, hab', ?_, hac'⟩
    rw [hab]
    exact hbc'
  · rintro ⟨i, a, b, c, hab, hbc, hac⟩
    exact ⟨e (i, a), e (i, b), e (i, c), by simpa using hab, by simpa using hbc,
      by simpa using hac⟩

/-- **Regularity**: `√k · D(m) ≤ 2¹⁵·72 · D(km)` for `k ≥ 1`, where `2¹⁵·72 = 2359296`. -/
theorem detCost_regular {k m : ℕ} (hk : 0 < k) :
    Real.sqrt k * detCost m ≤ 2359296 * detCost (k * m) := by
  have hQ : xorQQueryOn (id : (Fin k × Sym2 (Fin m) → Bool) → Fin k × Sym2 (Fin m) → Bool)
      (composeFun orN (triDetect m)) (1 / 3) ≤ detCost (k * m) :=
    xorQQueryOn_le_of_padRead (blockMap finProdFinEquiv) ⟨_, detCost_mem (k * m)⟩
      fun y => ⟨padRead (blockMap finProdFinEquiv) y, rfl, triDetect_padRead_blockMap _ y⟩
  have hQ' : (xorQQueryOn (id : (Fin k × Sym2 (Fin m) → Bool) → Fin k × Sym2 (Fin m) → Bool)
      (composeFun orN (triDetect m)) (1 / 3) : ℝ) ≤ detCost (k * m) := by
    exact_mod_cast hQ
  have hC := (xorQQuery_characterized_by_advPM
    (composeFun (orN : (Fin k → Bool) → Bool) (triDetect m))).1
  have hD : (detCost m : ℝ) ≤ 2 ^ 15 * advPM (triDetect m) :=
    (xorQQuery_characterized_by_advPM (triDetect m)).2
  have hcomp := advPM_composeFun_eq (orN : (Fin k → Bool) → Bool) (triDetect m)
  have hor := sqrt_card_le_advPM_orN (ι := Fin k)
  rw [Fintype.card_fin] at hor
  have hg := advPM_nonneg (triDetect m)
  calc Real.sqrt k * detCost m ≤ Real.sqrt k * (2 ^ 15 * advPM (triDetect m)) :=
        mul_le_mul_of_nonneg_left hD (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).le
    _ = 2 ^ 15 * (Real.sqrt k * advPM (triDetect m)) := by ring
    _ ≤ 2 ^ 15 * (advPM (orN : (Fin k → Bool) → Bool) * advPM (triDetect m)) := by
        gcongr
    _ = 2 ^ 15 * advPM (composeFun orN (triDetect m)) := by rw [hcomp]
    _ ≤ 2359296 * detCost (k * m) := by linarith

end QuantumQueryProblems.Triangle.Lower
