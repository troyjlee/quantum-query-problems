import QuantumQueryProblems.Triangle.Lower.Tripartite
import QuantumQueryComplexity.Quantum.JointState.Restrict

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1.1: an `Ω(N^{13/12})` lower bound for triangle finding

**Theorem 1.1** of Cornelissen–Gilani–Zhou [CGZ], with explicit constants `c = 1/50000` and
`N₀ = 3·10⁸`.  The input is an `N`-vertex simple graph `G` on `Fin N`, accessed in the unordered
adjacency model:
* the index type is `Sym2 (Fin N)`;
* the bit at `s(u, v)` is `1` iff `uv` is an edge (`adjRead`);
* diagonal pairs `s(v, v)` are queryable and always read `0`.

An algorithm outputs an ordered triple of vertices.  It succeeds on `G` if the triple is pairwise
adjacent in `G` (`IsTriangleOut`).  Any triangle counts, in any order.  If an algorithm makes `t`
XOR queries and succeeds with probability at least `2/3` on every `N`-vertex graph containing a
triangle, then `N^{13/12}/50000 ≤ t` (`theorem_1_1`).  For the value oracle the bound is
`N^{13/12}/100000 ≤ t` (`theorem_1_1_std`), via `QAlg.simToXor`.  Nothing is required on
triangle-free graphs.

**Proof.**
1. Put `n = ⌊N/3⌋ ≥ 10⁸` and embed `K_{n,n,n}` in `Fin N` (`embedV`); the remaining vertices are
   isolated.
2. A subgraph `y` of the host gives the `N`-vertex graph `liftGraph`.  Its adjacency read is the
   host read padded by known zeros (`adjRead_liftGraph`).
3. The library's index restriction (`QAlg.restrictIdx`) therefore runs the given algorithm on the
   host's edge coordinates, with the same number of queries.  Mapping outputs back to the host's
   vertices (`outMap`, `QAlg.postcomp`) turns every valid output into a valid host output
   (`triOut_of_isTriangleOut`).
4. On the support of the planted distribution the lifted graph contains a triangle
   (`not_cliqueFree_liftGraph`).  So the average success is at least `2/3`, and `√(2/3) > 4/5`.
5. Theorem 5.1 for `K_{n,n,n}` (`tripartite_bound`) gives `4/5 ≤ 4400 (t + 3) n^{-13/12}`.
6. Finally `n ≥ N/4` and `N ≥ 3·10⁸` absorb the constant `3`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-! ## The `N`-vertex input model -/

/-- **The unordered adjacency read** of an `N`-vertex graph: the bit at `s(u, v)` is `1` iff `uv`
is an edge.  Diagonal pairs read `0`. -/
noncomputable def adjRead {N : ℕ} (G : SimpleGraph (Fin N)) : Sym2 (Fin N) → Bool := fun e => by
  classical exact decide (e ∈ G.edgeSet)

/-- **A valid output**: an ordered triple of pairwise adjacent vertices. -/
def IsTriangleOut {N : ℕ} (G : SimpleGraph (Fin N)) (o : Fin N × Fin N × Fin N) : Prop :=
  G.Adj o.1 o.2.1 ∧ G.Adj o.2.1 o.2.2 ∧ G.Adj o.1 o.2.2

noncomputable instance {N : ℕ} (G : SimpleGraph (Fin N)) : DecidablePred (IsTriangleOut G) :=
  Classical.decPred _

/-! ## Embedding the host graph -/

section Embedding

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The subgraph of the host `G` formed by the present edges of `y`. -/
def presentGraph (y : Coord G → Bool) : SimpleGraph V where
  Adj a b := ∃ h : s(a, b) ∈ G.edgeFinset, y ⟨s(a, b), h⟩ = true
  symm := by
    constructor
    intro a b hab
    obtain ⟨h, hy⟩ := hab
    refine ⟨by rwa [Sym2.eq_swap], ?_⟩
    convert hy using 2
    exact Subtype.ext Sym2.eq_swap
  loopless := by
    constructor
    intro a ha
    obtain ⟨h, -⟩ := ha
    simp at h

end Embedding

variable {n N : ℕ}

/-- The embedding of `Fin 3 × Fin n` into `Fin N` (for `3n ≤ N`), `(i, j) ↦ 3j + i`. -/
def embedV (h : 3 * n ≤ N) : Fin 3 × Fin n ↪ Fin N where
  toFun v := ⟨3 * v.2 + v.1, by omega⟩
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hv
    simp only [Fin.mk.injEq] at hv
    ext <;> simp <;> omega

/-- **The `N`-vertex graph of a host subgraph** `y` of `K_{n,n,n}`: the image of its present
edges under `embedV`.  The other vertices are isolated. -/
def liftGraph (h : 3 * n ≤ N) (y : Coord (tripartite n) → Bool) : SimpleGraph (Fin N) :=
  (presentGraph (tripartite n) y).map (embedV h)

/-- **The coordinate map** `Sym2 (Fin N) → Option (host edge)`: the host edge whose image is the
pair, if there is one. -/
noncomputable def coordOf (h : 3 * n ≤ N) : Sym2 (Fin N) → Option (Coord (tripartite n)) :=
  fun e => by
    classical exact
      if he : ∃ c : Coord (tripartite n), Sym2.map (embedV h) c.1 = e then some he.choose
      else none

/-- **The output map** back to the host's vertices: the preimage under `embedV`, or an arbitrary
vertex off its image. -/
noncomputable def outMap [NeZero n] (h : 3 * n ≤ N) (o : Fin N × Fin N × Fin N) :
    (Fin 3 × Fin n) × (Fin 3 × Fin n) × (Fin 3 × Fin n) :=
  (Function.invFun (embedV h) o.1, Function.invFun (embedV h) o.2.1,
    Function.invFun (embedV h) o.2.2)

/-- Adjacency in the lifted graph, through the host coordinates. -/
private lemma liftGraph_adj_iff (h : 3 * n ≤ N) (y : Coord (tripartite n) → Bool) (u v : Fin N) :
    (liftGraph h y).Adj u v ↔
      ∃ c : Coord (tripartite n), Sym2.map (embedV h) c.1 = s(u, v) ∧ y c = true := by
  constructor
  · intro huv
    obtain ⟨a, b, ⟨hab, hy⟩, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
    exact ⟨⟨s(a, b), hab⟩, Sym2.map_mk _ _ _, hy⟩
  · rintro ⟨⟨e, he⟩, hmap, hy⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (SimpleGraph.map_adj (embedV h) (presentGraph _ y) _ _).mpr
          ⟨a, b, ⟨he, hy⟩, rfl, rfl⟩
      · exact ((SimpleGraph.map_adj (embedV h) (presentGraph _ y) _ _).mpr
          ⟨a, b, ⟨he, hy⟩, rfl, rfl⟩).symm

private lemma coordOf_eq_some (h : 3 * n ≤ N) {c : Coord (tripartite n)} {e : Sym2 (Fin N)}
    (hc : Sym2.map (embedV h) c.1 = e) : coordOf h e = some c := by
  have he : ∃ c : Coord (tripartite n), Sym2.map (embedV h) c.1 = e := ⟨c, hc⟩
  unfold coordOf
  rw [dite_eq_left he]
  exact congrArg some
    (Subtype.ext (Sym2.map.injective (embedV h).injective (he.choose_spec.trans hc.symm)))

private lemma coordOf_eq_none (h : 3 * n ≤ N) {e : Sym2 (Fin N)}
    (he : ¬ ∃ c : Coord (tripartite n), Sym2.map (embedV h) c.1 = e) : coordOf h e = none := by
  unfold coordOf
  exact dite_eq_right he

/-- **Coherent restriction and padding**: the adjacency read of the lifted graph is the host read
padded by known zeros. -/
theorem adjRead_liftGraph (h : 3 * n ≤ N) (y : Coord (tripartite n) → Bool) :
    adjRead (liftGraph h y) = padRead (coordOf h) y := by
  funext e
  induction e using Sym2.ind with
  | h u v =>
    have key : adjRead (liftGraph h y) s(u, v) = true ↔ (liftGraph h y).Adj u v := by
      unfold adjRead
      simp
    rw [Bool.eq_iff_iff, key, liftGraph_adj_iff]
    by_cases hc : ∃ c : Coord (tripartite n), Sym2.map (embedV h) c.1 = s(u, v)
    · obtain ⟨c, hc⟩ := hc
      simp only [padRead, coordOf_eq_some h hc]
      constructor
      · rintro ⟨c', hc', hy⟩
        have : c' = c := Subtype.ext (Sym2.map.injective (embedV h).injective (hc'.trans hc.symm))
        exact this ▸ hy
      · exact fun hy => ⟨c, hc, hy⟩
    · simp only [padRead, coordOf_eq_none h hc, Bool.false_eq_true, iff_false, not_exists,
        not_and]
      exact fun c hc' _ => hc ⟨c, hc'⟩

/-- A valid output for the lifted graph maps to a valid host output. -/
theorem triOut_of_isTriangleOut [NeZero n] (h : 3 * n ≤ N) (y : Coord (tripartite n) → Bool)
    (o : Fin N × Fin N × Fin N) (ho : IsTriangleOut (liftGraph h y) o) :
    TriOut (tripartite n) y (outMap h o) := by
  obtain ⟨u, v, w⟩ := o
  obtain ⟨huv, hvw, huw⟩ := ho
  obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
  obtain ⟨b', c, hbc, hb', rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hvw
  obtain rfl := ((embedV h).injective hb').symm
  obtain ⟨a', c', hac, ha', hc'⟩ := (SimpleGraph.map_adj _ _ _ _).mp huw
  obtain rfl := ((embedV h).injective ha').symm
  obtain rfl := ((embedV h).injective hc').symm
  have hinv : ∀ x, Function.invFun (embedV h) (embedV h x) = x :=
    Function.leftInverse_invFun (embedV h).injective
  simp only [outMap, hinv]
  obtain ⟨hab1, h1⟩ := hab
  obtain ⟨hbc1, h2⟩ := hbc
  obtain ⟨hac1, h3⟩ := hac
  have Gab : (tripartite n).Adj a b := by simpa using hab1
  have Gbc : (tripartite n).Adj b c := by simpa using hbc1
  have Gac : (tripartite n).Adj a c := by simpa using hac1
  refine ⟨⟨{a, b, c}, SimpleGraph.mem_cliqueFinset_iff.mpr
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨Gab, Gac, Gbc⟩)⟩, ?_, rfl⟩
  rintro ⟨e, he⟩ hi
  simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  induction e using Sym2.ind with
  | h u v =>
    have hne : u ≠ v := (tripartite n).ne_of_adj (by simpa using he)
    have hu := hi u (Sym2.mem_mk_left _ _)
    have hv := hi v (Sym2.mem_mk_right _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact h1 | exact h2 | exact h3
      | (convert h1 using 2; exact Subtype.ext Sym2.eq_swap)
      | (convert h2 using 2; exact Subtype.ext Sym2.eq_swap)
      | (convert h3 using 2; exact Subtype.ext Sym2.eq_swap)

/-- If a host candidate is present in `y`, the lifted graph contains a triangle. -/
theorem not_cliqueFree_liftGraph (h : 3 * n ≤ N) {y : Coord (tripartite n) → Bool}
    (hy : ∃ T : Tri (tripartite n), Present (tripartite n) T y) :
    ¬ (liftGraph h y).CliqueFree 3 := by
  obtain ⟨⟨T, hT⟩, hP⟩ := hy
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hT)
  have hlift : ∀ {u v}, (presentGraph (tripartite n) y).Adj u v →
      (liftGraph h y).Adj (embedV h u) (embedV h v) := fun huv =>
    (SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, huv, rfl, rfl⟩
  intro hfree
  refine hfree {embedV h a, embedV h b, embedV h c}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hlift ⟨by simpa using hab, hP _ ?_⟩,
      hlift ⟨by simpa using hac, hP _ ?_⟩, hlift ⟨by simpa using hbc, hP _ ?_⟩⟩) <;>
    simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
      Finset.mem_insert, Finset.mem_singleton] <;>
    rintro x (rfl | rfl) <;> simp

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 (XOR model)**, with `c = 1/50000` and `N₀ = 3·10⁸`.  Every algorithm that
makes `t` XOR queries in the unordered adjacency model, on every finite workspace, and finds a
triangle with probability at least `2/3` on every `N`-vertex graph containing one, satisfies
`N^{13/12}/50000 ≤ t`. -/
theorem theorem_1_1 (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 50000 ≤ t := by
  set n := N / 3 with hn_def
  have h3 : 3 * n ≤ N := Nat.mul_div_le N 3
  have hn : 100000000 ≤ n := by omega
  have h4 : N ≤ 4 * n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Tri (tripartite n)) := nonempty_tri_tripartite (by omega)
  have hbound := tripartite_bound hn ((A.restrictIdx (coordOf h3)).postcomp (outMap h3)) t
  have havg : (2 : ℝ) / 3 ≤ (posMix (tripartite n) (tripDensity n (by omega))).avgXorSuccessProb
      ((A.restrictIdx (coordOf h3)).postcomp (outMap h3)) t (fun ty => ty.2)
      (fun ty o => TriOut (tripartite n) ty.2 o) := by
    apply FinDist.le_avgXorSuccessProb_of_forall
    rintro ⟨T, y⟩ hmass
    have hpos := ((FinDist.mass_pos_mixture_iff _ _ T y).mp hmass).2
    have hP := ((uniqueTri_iff _ T y).mp ((mass_pos_posDist_iff _ _ T y).mp hpos)).1
    rw [xorSuccessProbOn_postcomp, xorSuccessProbOn_restrictIdx]
    refine (hA _ (not_cliqueFree_liftGraph h3 ⟨T, hP⟩)).trans ?_
    unfold xorSuccessProbOn
    rw [adjRead_liftGraph, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (triOut_of_isTriangleOut h3 y _ h1) h2
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  -- The real arithmetic.
  have hsq : (4 : ℝ) / 5 ≤ Real.sqrt ((2 : ℝ) / 3) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h45 := hsq.trans ((Real.sqrt_le_sqrt havg).trans hbound)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [neg_div, Real.rpow_neg hn0.le] at h45
  set Y := (n : ℝ) ^ ((13 : ℝ) / 12) with hY_def
  have hY : 0 < Y := Real.rpow_pos_of_pos hn0 _
  rw [← div_eq_mul_inv, le_div_iff₀ hY] at h45
  have hX : (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (4 : ℝ) ^ ((13 : ℝ) / 12) * Y := by
    rw [hY_def, ← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h4) (by norm_num)
  have hZ : (4 : ℝ) ^ ((13 : ℝ) / 12) ≤ 9 / 2 := by
    have hZ0 : (0 : ℝ) ≤ (4 : ℝ) ^ ((13 : ℝ) / 12) := Real.rpow_nonneg (by norm_num) _
    have h12 : ((4 : ℝ) ^ ((13 : ℝ) / 12)) ^ (12 : ℕ) = 4 ^ (13 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← pow_le_pow_iff_left₀ hZ0 (by norm_num) (by norm_num : (12 : ℕ) ≠ 0), h12]
    norm_num
  have hNX : (300000000 : ℝ) ≤ (N : ℝ) ^ ((13 : ℝ) / 12) := by
    have hN' : (300000000 : ℝ) ≤ N := by exact_mod_cast hN
    exact hN'.trans (Real.self_le_rpow_of_one_le (by linarith) (by norm_num))
  set X := (N : ℝ) ^ ((13 : ℝ) / 12)
  set Z := (4 : ℝ) ^ ((13 : ℝ) / 12)
  have hZY : Z * Y ≤ 9 / 2 * Y := mul_le_mul_of_nonneg_right hZ hY.le
  linarith

/-- **Theorem 1.1 (value oracle)**: with `t` value-oracle queries, `N^{13/12}/100000 ≤ t`. -/
theorem theorem_1_1_std (hN : 300000000 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
      2 / 3 ≤ successProbOn A t adjRead (fun G o => IsTriangleOut G o) G) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 100000 ≤ t := by
  have h := theorem_1_1 hN (A.simToXor t) (2 * t) fun G hG => by
    rw [xorSuccessProbOn_simToXor]
    exact hA G hG
  push_cast at h
  linarith

end QuantumQueryProblems.Triangle.Lower
