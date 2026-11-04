import QuantumQueryProblems.Triangle.Lower.StarAverages

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Sums over triangles (Lemma 5.5)

For a queried edge `e = uv`, Cornelissen–Gilani–Zhou [CGZ, Section 5.2] sum the conditional
variances `‖DᵢF_T f‖²` over the candidates meeting `e`.  These are `A_e = {T : e ∈ T}`
(`triThrough`) and `B_{u,v} = {T : u ∈ V(T), v ∉ V(T)}` (`triAt`).

Each term `‖F_T Dᵢ f‖²` is charged to a star by (5.20), and the stars are summed by (5.18).

* **For `T = {uv, uw, vw} ∈ A_e`:** the term for `uw` goes to the star at `u`, and the term for
  `vw` to the star at `v`.  Each edge occurs at most once in its star.
* **For `T ∋ u` with `v ∉ T`:**
  * The two edges at `u` go to the star at `u`.  Each edge there lies in at most `Δ` candidates.
  * The opposite edge `wz` goes to the star of one of its endpoints, chosen as a function of the
    edge alone.  There are at most `Δ` such endpoints, all adjacent to `u`.  For a fixed chosen
    endpoint, each edge occurs for at most one candidate through `u`.

Then (5.19) is applied termwise.  `A_e` contributes at most `2Δ` terms, and the candidates
through `u` at most `2Δ²` terms (at most `Δ²/2` candidates, 3 edges each).

Constants are explicit.  The paper's `c(R + Δp/R)` and `c(Δb + Δτ²/R²)` become
`24R + 2Δp/R` and `8Δb + 8Δτ²/R²`.  Its `c(ΔR + Δ²p/R)` and `c(Δ²b + Δ²τ²/R²)` become
`24ΔR + 2Δ²p/R` and `8Δ²b + 8Δ²τ²/R²`.  Here `τ² = 144p²Δ²b`.

## Main results

* `card_triThrough_le`, `card_tri_vertex_le` — the multiplicity bounds.
* `lemma_5_5_through` — **(5.21)**.
* `lemma_5_5_at` — **(5.22)**.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-- `A_e`: the candidates containing the edge `e`. -/
def triThrough (e : Coord G) : Finset (Tri G) := Finset.univ.filter fun T => e ∈ triEdges G T

/-- `B_{u,v}`: the candidates containing the vertex `u` but not the vertex `v`. -/
def triAt (u v : V) : Finset (Tri G) := Finset.univ.filter fun T => u ∈ T.1 ∧ v ∉ T.1

/-! ## Combinatorial helpers -/

private lemma tri_isNClique' (T : Tri G) : G.IsNClique 3 T.1 :=
  SimpleGraph.mem_cliqueFinset_iff.mp T.2

private lemma mem_triEdges_iff' {T : Tri G} {i : Coord G} :
    i ∈ triEdges G T ↔ ∀ v ∈ (i.1 : Sym2 V), v ∈ T.1 := by
  simp [triEdges]

private lemma adj_of_mem_tri {T : Tri G} {a b : V} (ha : a ∈ T.1) (hb : b ∈ T.1) (hab : a ≠ b) :
    G.Adj a b :=
  (tri_isNClique' G T).isClique ha hb hab

/-- Two candidates sharing two distinct edges coincide. -/
private lemma tri_eq_of_two_edges {T T' : Tri G} {i j : Coord G} (hij : i ≠ j)
    (hi : i ∈ triEdges G T) (hi' : i ∈ triEdges G T') (hj : j ∈ triEdges G T)
    (hj' : j ∈ triEdges G T') : T = T' := by
  by_contra hne
  exact hij (Finset.card_le_one.mp (card_triEdges_inter_le_one G hne) i
    (Finset.mem_inter.mpr ⟨hi, hi'⟩) j (Finset.mem_inter.mpr ⟨hj, hj'⟩))

/-- An edge of a candidate through `u` and `v` that avoids `u` contains `v`. -/
private lemma mem_edge_of_not_mem {T : Tri G} {u v : V} (huv : u ≠ v) (hu : u ∈ T.1)
    (hv : v ∈ T.1) {i : Coord G} (hi : i ∈ triEdges G T) (hui : u ∉ (i.1 : Sym2 V)) :
    v ∈ (i.1 : Sym2 V) := by
  obtain ⟨i, hi0⟩ := i
  induction i using Sym2.ind with | h x y => ?_
  have hxy : x ≠ y := G.ne_of_adj (by simpa using hi0)
  rw [mem_triEdges_iff'] at hi
  have hx : x ∈ T.1 := hi x (Sym2.mem_mk_left x y)
  have hy : y ∈ T.1 := hi y (Sym2.mem_mk_right x y)
  simp only [Sym2.mem_iff, not_or] at hui ⊢
  by_contra! h
  have hsub : ({u, v, x, y} : Finset V) ⊆ T.1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  rw [(tri_isNClique' G T).card_eq, Finset.card_insert_of_notMem (by simp [huv, hui.1, hui.2]),
    Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hxy] at hc
  omega

/-- **Charging.**  If every index `a ∈ P` is charged to `φ a ∈ K` with `t a ≤ g (φ a)`, `g ≥ 0`
on `K`, and at most `m k` indices are charged to each `k`, then `∑ t ≤ ∑ m g`. -/
private lemma sum_le_sum_mul_of_fiber {ι κ : Type*} [DecidableEq κ] (P : Finset ι)
    (K : Finset κ) (φ : ι → κ) (t : ι → ℝ) (g m : κ → ℝ) (hφ : ∀ a ∈ P, φ a ∈ K)
    (ht : ∀ a ∈ P, t a ≤ g (φ a)) (hg : ∀ k ∈ K, 0 ≤ g k)
    (hm : ∀ k ∈ K, ((P.filter fun a => φ a = k).card : ℝ) ≤ m k) :
    ∑ a ∈ P, t a ≤ ∑ k ∈ K, m k * g k := by
  calc ∑ a ∈ P, t a ≤ ∑ a ∈ P, g (φ a) := Finset.sum_le_sum ht
    _ = ∑ k ∈ K, ∑ a ∈ P with φ a = k, g k := (Finset.sum_fiberwise_of_maps_to' hφ g).symm
    _ = ∑ k ∈ K, ((P.filter fun a => φ a = k).card : ℝ) * g k := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, m k * g k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hm k hk) (hg k hk)

/-- `|A_e| ≤ Δ`. -/
theorem card_triThrough_le (e : Coord G) : (triThrough G e).card ≤ G.maxDegree :=
  card_tri_mem_le_maxDegree G e

/-- At most `Δ²/2` candidates contain a given vertex. -/
theorem card_tri_vertex_le (u : V) :
    ((Finset.univ.filter fun T : Tri G => u ∈ T.1).card : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 / 2 := by
  have hcard : (Finset.univ.filter fun T : Tri G => u ∈ T.1).card ≤ (G.degree u).choose 2 := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun T => T.1.erase u)
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hT
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [Finset.mem_erase] at hw
        rw [SimpleGraph.mem_neighborFinset]
        exact adj_of_mem_tri G hT hw.2 (Ne.symm hw.1)
      · rw [Finset.card_erase_of_mem hT, (tri_isNClique' G T).card_eq]
    · intro T hT T' hT' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hT hT'
      apply Subtype.ext
      rw [← Finset.insert_erase hT, ← Finset.insert_erase hT']
      exact congrArg (insert u) h
  have hd : (G.degree u : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree u
  have h0 : (0 : ℝ) ≤ G.degree u := Nat.cast_nonneg _
  calc ((Finset.univ.filter fun T : Tri G => u ∈ T.1).card : ℝ)
      ≤ ((G.degree u).choose 2 : ℕ) := by exact_mod_cast hcard
    _ = (G.degree u : ℝ) * (G.degree u - 1) / 2 := Nat.cast_choose_two ℝ _
    _ ≤ (G.maxDegree : ℝ) ^ 2 / 2 := by nlinarith

/-! ## Charging the terms to stars -/

/-- `A_e` has at most `2Δ` index pairs `(T, i)` with `i ∈ T ∖ e`. -/
private lemma card_through_pairs (e : Coord G) :
    (((triThrough G e).sigma fun T => (triEdges G T).erase e).card : ℝ) ≤ 2 * G.maxDegree := by
  have : ((triThrough G e).sigma fun T => (triEdges G T).erase e).card ≤ 2 * G.maxDegree := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2) fun T hT => by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2, card_triEdges],
      Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (card_triThrough_le G e)
  exact_mod_cast this

/-- `B_{u,v}` has at most `2Δ²` index pairs `(T, i)` with `i ∈ T`. -/
private lemma card_at_pairs (u v : V) :
    (((triAt G u v).sigma (triEdges G)).card : ℝ) ≤ 2 * (G.maxDegree : ℝ) ^ 2 := by
  have h3 : ((triAt G u v).sigma (triEdges G)).card = 3 * (triAt G u v).card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun T _ => card_triEdges G T, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsub : (triAt G u v).card ≤ (Finset.univ.filter fun T : Tri G => u ∈ T.1).card :=
    Finset.card_le_card fun T hT => by
      simp only [triAt, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact hT.1
  have hsub' : ((triAt G u v).card : ℝ)
      ≤ ((Finset.univ.filter fun T : Tri G => u ∈ T.1).card : ℝ) := by exact_mod_cast hsub
  have hv := card_tri_vertex_le G u
  rw [h3, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [sq_nonneg (G.maxDegree : ℝ)]

/-- **Charging for `A_e`.**  For `e = uv`, the term of `(T, i)` goes to the star at `u` if `u ∈ i`
and to the star at `v` otherwise; each edge is charged at most once. -/
private lemma charge_through (e : Coord G) (t : Tri G → Coord G → ℝ) (s : V → Coord G → ℝ)
    {K : ℝ} (ht : ∀ T i w, w ∈ T.1 → t T i ≤ s w i) (hs : ∀ w i, 0 ≤ s w i)
    (hS : ∀ w, ∑ i ∈ star G w, s w i ≤ K) :
    ∑ x ∈ (triThrough G e).sigma (fun T => (triEdges G T).erase e), t x.1 x.2 ≤ 2 * K := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with | h u v => ?_
  have huv : u ≠ v := G.ne_of_adj (by simpa using he)
  have hmem : ∀ x ∈ (triThrough G ⟨s(u, v), he⟩).sigma
      (fun T => (triEdges G T).erase ⟨s(u, v), he⟩),
      u ∈ x.1.1 ∧ v ∈ x.1.1 ∧ x.2 ∈ triEdges G x.1 ∧ x.2 ≠ ⟨s(u, v), he⟩ ∧
        ⟨s(u, v), he⟩ ∈ triEdges G x.1 := by
    rintro ⟨T, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase, triThrough, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    have hT := (mem_triEdges_iff' G).mp hx.1
    exact ⟨hT u (Sym2.mem_mk_left u v), hT v (Sym2.mem_mk_right u v), hx.2.2, hx.2.1, hx.1⟩
  let a : Coord G → V := fun i => if u ∈ (i.1 : Sym2 V) then u else v
  have ha : ∀ x ∈ (triThrough G ⟨s(u, v), he⟩).sigma
      (fun T => (triEdges G T).erase ⟨s(u, v), he⟩),
      a x.2 ∈ x.1.1 ∧ a x.2 ∈ (x.2.1 : Sym2 V) := by
    intro x hx
    obtain ⟨hu, hv, hi, -, -⟩ := hmem x hx
    by_cases h : u ∈ (x.2.1 : Sym2 V)
    · have hax : a x.2 = u := by simp only [a, h, ↓reduceIte]
      rw [hax]
      exact ⟨hu, h⟩
    · have hax : a x.2 = v := by simp only [a, h, ↓reduceIte]
      rw [hax]
      exact ⟨hv, mem_edge_of_not_mem G huv hu hv hi h⟩
  have key := sum_le_sum_mul_of_fiber
    ((triThrough G ⟨s(u, v), he⟩).sigma fun T => (triEdges G T).erase ⟨s(u, v), he⟩)
    (({u, v} : Finset V).sigma (star G))
    (fun x : Σ _ : Tri G, Coord G => (⟨a x.2, x.2⟩ : Σ _ : V, Coord G))
    (fun x => t x.1 x.2) (fun k => s k.1 k.2) (fun _ => 1) ?_ ?_ ?_ ?_
  · rw [Finset.sum_sigma ({u, v} : Finset V) (star G), Finset.sum_pair huv] at key
    simp only [one_mul] at key
    linarith [hS u, hS v]
  · intro x hx
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [a]
      split_ifs <;> simp
    · simp only [star, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ha x hx).2
  · intro x hx
    exact ht _ _ _ (ha x hx).1
  · intro k _
    exact hs _ _
  · intro k _
    rw [Nat.cast_le_one]
    apply Finset.card_le_one.mpr
    rintro ⟨T, i⟩ hx ⟨T', i'⟩ hy
    rw [Finset.mem_filter] at hx hy
    have hii : i = i' := by
      have := hx.2.trans hy.2.symm
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at this
      exact this.2
    subst hii
    obtain ⟨-, -, hi, hne, he1⟩ := hmem _ hx.1
    obtain ⟨-, -, hi', -, he1'⟩ := hmem _ hy.1
    obtain rfl : T = T' := tri_eq_of_two_edges G hne hi hi' he1 he1'
    rfl

/-- **Charging for `B_{u,v}`.**  The edges at `u` go to the star at `u` (each at most `Δ` times),
and an edge `i` avoiding `u` goes to the star at a fixed endpoint `c(i)`, a neighbour of `u`
(each at most once). -/
private lemma charge_at (u v : V) (t : Tri G → Coord G → ℝ) (s : V → Coord G → ℝ)
    {K : ℝ} (ht : ∀ T i w, w ∈ T.1 → t T i ≤ s w i) (hs : ∀ w i, 0 ≤ s w i)
    (hS : ∀ w, ∑ i ∈ star G w, s w i ≤ K) :
    ∑ x ∈ (triAt G u v).sigma (triEdges G), t x.1 x.2 ≤ 2 * G.maxDegree * K := by
  have hK : 0 ≤ K := (Finset.sum_nonneg fun i _ => hs u i).trans (hS u)
  have hmem : ∀ x ∈ (triAt G u v).sigma (triEdges G), u ∈ x.1.1 ∧ x.2 ∈ triEdges G x.1 := by
    rintro ⟨T, i⟩ hx
    simp only [Finset.mem_sigma, triAt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨hx.1.1, hx.2⟩
  let c : Coord G → V := fun i => (i.1 : Sym2 V).out.1
  have hc : ∀ i : Coord G, c i ∈ (i.1 : Sym2 V) := fun i => Sym2.out_fst_mem _
  let w : Coord G → V := fun i => if u ∈ (i.1 : Sym2 V) then u else c i
  have hw : ∀ x ∈ (triAt G u v).sigma (triEdges G), w x.2 ∈ x.1.1 ∧
      w x.2 ∈ (x.2.1 : Sym2 V) ∧ (w x.2 = u ∨ G.Adj u (w x.2)) := by
    intro x hx
    obtain ⟨hu, hi⟩ := hmem x hx
    by_cases h : u ∈ (x.2.1 : Sym2 V)
    · have hwx : w x.2 = u := by simp only [w, h, ↓reduceIte]
      rw [hwx]
      exact ⟨hu, h, Or.inl rfl⟩
    · have hwx : w x.2 = c x.2 := by simp only [w, h, ↓reduceIte]
      rw [hwx]
      have hcT : c x.2 ∈ x.1.1 := (mem_triEdges_iff' G).mp hi _ (hc x.2)
      refine ⟨hcT, hc x.2, Or.inr (adj_of_mem_tri G hu hcT ?_)⟩
      rintro heq
      exact h (heq ▸ hc x.2)
  let m : (Σ _ : V, Coord G) → ℝ := fun k => if k.1 = u then (G.maxDegree : ℝ) else 1
  have key := sum_le_sum_mul_of_fiber ((triAt G u v).sigma (triEdges G))
    ((insert u (G.neighborFinset u)).sigma (star G))
    (fun x : Σ _ : Tri G, Coord G => (⟨w x.2, x.2⟩ : Σ _ : V, Coord G))
    (fun x => t x.1 x.2) (fun k => s k.1 k.2) m ?_ ?_ ?_ ?_
  · rw [Finset.sum_sigma (insert u (G.neighborFinset u)) (star G),
      Finset.sum_insert (G.notMem_neighborFinset_self u)] at key
    have h1 : ∑ i ∈ star G u, m ⟨u, i⟩ * s u i = G.maxDegree * ∑ i ∈ star G u, s u i := by
      rw [Finset.mul_sum]
      simp [m]
    have h2 : ∑ y ∈ G.neighborFinset u, ∑ i ∈ star G y, m ⟨y, i⟩ * s y i
        = ∑ y ∈ G.neighborFinset u, ∑ i ∈ star G y, s y i := by
      refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun i _ => ?_
      have : y ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u y).mp hy)).symm
      simp [m, this]
    rw [h1, h2] at key
    have h3 : ∑ y ∈ G.neighborFinset u, ∑ i ∈ star G y, s y i ≤ G.degree u * K := by
      calc _ ≤ ∑ _ ∈ G.neighborFinset u, K := Finset.sum_le_sum fun y _ => hS y
        _ = G.degree u * K := by
          rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hd : (G.degree u : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree u
    have hΔ : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (hS u) hΔ, mul_le_mul_of_nonneg_right hd hK]
  · intro x hx
    obtain ⟨-, hwi, hwu⟩ := hw x hx
    rw [Finset.mem_sigma, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    refine ⟨hwu, ?_⟩
    simp only [star, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hwi
  · intro x hx
    exact ht _ _ _ (hw x hx).1
  · intro k _
    exact hs _ _
  · rintro ⟨w0, i0⟩ -
    by_cases h0 : w0 = u
    · subst h0
      have hle : (((triAt G w0 v).sigma (triEdges G)).filter
          fun x => (⟨w x.2, x.2⟩ : Σ _ : V, Coord G) = ⟨w0, i0⟩).card
          ≤ (Finset.univ.filter fun T : Tri G => i0 ∈ triEdges G T).card := by
        apply Finset.card_le_card_of_injOn Sigma.fst
        · rintro ⟨T, i⟩ hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx
          obtain ⟨hx, -, rfl⟩ := hx
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hmem _ hx).2⟩
        · rintro ⟨T, i⟩ hx ⟨T', i'⟩ hy (h : T = T')
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx hy
          obtain ⟨-, -, rfl⟩ := hx
          obtain ⟨-, -, rfl⟩ := hy
          subst h
          rfl
      have := hle.trans (card_tri_mem_le_maxDegree G i0)
      simp only [m, ↓reduceIte]
      exact_mod_cast this
    · simp only [m, h0, ↓reduceIte]
      rw [Nat.cast_le_one]
      apply Finset.card_le_one.mpr
      rintro ⟨T, i⟩ hx ⟨T', i'⟩ hy
      rw [Finset.mem_filter] at hx hy
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx hy
      obtain ⟨hx, hwx, hi0⟩ := hx
      obtain ⟨hy, -, hi0'⟩ := hy
      obtain rfl : i = i' := hi0.trans hi0'.symm
      obtain ⟨hu, hi⟩ := hmem _ hx
      obtain ⟨hu', hi'⟩ := hmem _ hy
      have hui : u ∉ (i.1 : Sym2 V) := by
        intro h
        apply h0
        rw [← hwx]
        simp only [w, h, ↓reduceIte]
      have hcu : u ≠ c i := fun heq => hui (heq ▸ hc i)
      have hcT : c i ∈ T.1 := (mem_triEdges_iff' G).mp hi _ (hc i)
      have hcT' : c i ∈ T'.1 := (mem_triEdges_iff' G).mp hi' _ (hc i)
      let j : Coord G := ⟨s(u, c i), by simpa using adj_of_mem_tri G hu hcT hcu⟩
      have hj : ∀ S : Tri G, u ∈ S.1 → c i ∈ S.1 → j ∈ triEdges G S := by
        intro S h1 h2
        rw [mem_triEdges_iff']
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      have hji : j ≠ i := by
        intro heq
        apply hui
        rw [← heq]
        exact Sym2.mem_mk_left _ _
      obtain rfl : T = T' := tri_eq_of_two_edges G hji (hj T hu hcT) (hj T' hu' hcT') hi hi'
      rfl

variable {R : ℝ}

/-- **(5.19) summed over index pairs.**  If `∑ ‖F_T Dᵢ f‖² ≤ M` over a set `P` of pairs `(T, i)`
with at most `N` elements, then `∑ ‖Dᵢ F_T f‖² ≤ 4M + N(p/R‖f‖² + 4τ²/R²‖f‖∞²)`. -/
private lemma sum_move_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b)
    (hR : 1 ≤ R) (f : JVec (negDist G q).Supp A) (P : Finset (Σ _ : Tri G, Coord G))
    {M N : ℝ} (hM : ∑ x ∈ P, jNormSq (triAvg G q R x.1 * ((negDist G q).condDiff x.2 * f)) ≤ M)
    (hN : (P.card : ℝ) ≤ N) :
    ∑ x ∈ P, jNormSq ((negDist G q).condDiff x.2 * (triAvg G q R x.1 * f))
      ≤ 4 * M + N * (q.p / R * jNormSq f
        + 4 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2
          * (negDist G q).infNormSq f) := by
  have hb0 : 0 ≤ b := ((negDist G q).probOf_nonneg _).trans hb
  have hp := q.pos.le
  have hf := jNormSq_nonneg f
  have hfi := (negDist G q).infNormSq_nonneg f
  have hR0 : 0 < R := by linarith
  have hτ : 0 ≤ 4 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg _)) (sq_nonneg _)) hb0)) (sq_nonneg _)
  obtain ⟨C, hCdef⟩ : ∃ C, C = q.p / R * jNormSq f
      + 4 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2 * (negDist G q).infNormSq f :=
    ⟨_, rfl⟩
  have hC : 0 ≤ C := hCdef ▸ add_nonneg (mul_nonneg (div_nonneg hp hR0.le) hf) (mul_nonneg hτ hfi)
  rw [← hCdef]
  calc _ ≤ ∑ x ∈ P, (4 * jNormSq (triAvg G q R x.1 * ((negDist G q).condDiff x.2 * f)) + C) :=
        Finset.sum_le_sum fun x _ => by
          have := lemma_5_4_move G q h1 h2 hb x.1 x.2 hR f
          linarith
    _ = 4 * ∑ x ∈ P, jNormSq (triAvg G q R x.1 * ((negDist G q).condDiff x.2 * f))
          + P.card * C := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * M + N * C := by gcongr

/-- **Lemma 5.5, (5.21).**  Assume `Δp ≥ 1`, `100Δp² ≤ 1`, and `μ₋(d* > d₀) ≤ b`, and put
`τ² = 144p²Δ²b`.  For every edge `e`, every `R ≥ 1` and every negative joint vector `f`,
`∑_{T∈A_e} ∑_{i∈T∖e} ‖DᵢF_T f‖² ≤ (24R + 2Δp/R)‖f‖² + (8Δb + 8Δτ²/R²)‖f‖∞²`. -/
theorem lemma_5_5_through (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (e : Coord G)
    (hR : 1 ≤ R) (f : JVec (negDist G q).Supp A) :
    ∑ T ∈ triThrough G e, ∑ i ∈ (triEdges G T).erase e,
        jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
      ≤ (24 * R + 2 * G.maxDegree * q.p / R) * jNormSq f
        + (8 * G.maxDegree * b
            + 8 * G.maxDegree * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2)
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  rw [Finset.sum_sigma']
  refine (sum_move_le G q h1 h2 hb hR f _
    (charge_through G e (fun T i => jNormSq (triAvg G q R T * ((negDist G q).condDiff i * f)))
      (fun w i => (jInner ((negDist G q).condDiff i * f)
        (starAvg G q R w * ((negDist G q).condDiff i * f))).re)
      (fun T i _ hw => jNormSq_triAvg_condDiff_le G q hR0 T hw i f)
      (fun w _ => jInner_starAvg_nonneg G q hR0 w _)
      (fun w => lemma_5_4_star G q h1 h2 hb w hR0 f))
    (card_through_pairs G e)).trans_eq ?_
  ring

/-- **Lemma 5.5, (5.22).**  Under the same hypotheses, for all vertices `u`, `v`, every `R ≥ 1`
and every negative joint vector `f`, `∑_{T∈B_{u,v}} ∑_{i∈T} ‖DᵢF_T f‖²` is at most
`(24ΔR + 2Δ²p/R)‖f‖² + (8Δ²b + 8Δ²τ²/R²)‖f‖∞²`. -/
theorem lemma_5_5_at (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (u v : V)
    (hR : 1 ≤ R) (f : JVec (negDist G q).Supp A) :
    ∑ T ∈ triAt G u v, ∑ i ∈ triEdges G T,
        jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
      ≤ (24 * G.maxDegree * R + 2 * (G.maxDegree : ℝ) ^ 2 * q.p / R) * jNormSq f
        + (8 * (G.maxDegree : ℝ) ^ 2 * b
            + 8 * (G.maxDegree : ℝ) ^ 2 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2)
          * (negDist G q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  rw [Finset.sum_sigma']
  refine (sum_move_le G q h1 h2 hb hR f _
    (charge_at G u v (fun T i => jNormSq (triAvg G q R T * ((negDist G q).condDiff i * f)))
      (fun w i => (jInner ((negDist G q).condDiff i * f)
        (starAvg G q R w * ((negDist G q).condDiff i * f))).re)
      (fun T i _ hw => jNormSq_triAvg_condDiff_le G q hR0 T hw i f)
      (fun w _ => jInner_starAvg_nonneg G q hR0 w _)
      (fun w => lemma_5_4_star G q h1 h2 hb w hR0 f))
    (card_at_pairs G u v)).trans_eq ?_
  ring

end QuantumQueryProblems.Triangle.Lower
