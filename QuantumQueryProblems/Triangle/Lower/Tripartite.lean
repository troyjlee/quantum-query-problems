import QuantumQueryProblems.Triangle.Lower.Theorem51
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The complete tripartite host graph

The proof of Theorem 1.1 (CGZ, page 35) applies Theorem 5.1 to the complete tripartite graph
`K_{n,n,n}`.  This is Mathlib's `completeEquipartiteGraph 3 n` on `Fin 3 × Fin n`
(`tripartite`), and it has:

* `Δ = 2n` (`maxDegree_tripartite`);
* `m = 3n²` (`card_edgeFinset_tripartite`);
* `M = n³` triangles, one vertex from each part (`card_tri_tripartite`).

The density is `p = 1/(10√(2n))` (`tripDensity`).  Then `p ≤ 1/(10√Δ)` holds with equality, and
`Δp = √(2n)/10 ≥ log(6n²) = log(2m)` once `n ≥ 10⁸` (`tripDensity_hyp`).  Theorem 5.1 then gives

  `√σ ≤ 2200 (t + 3) (2n)^{1/3} / (n^{3/2} p^{1/6}) ≤ 4400 (t + 3) n^{-13/12}`

(`tripartite_bound`), since `(2n)^{1/3}(10√(2n))^{1/6} n^{-3/2} = 3200^{1/12} n^{-13/12}` and
`3200^{1/12} < 2`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- **The complete tripartite graph** `K_{n,n,n}` on `Fin 3 × Fin n`: two vertices are adjacent
iff they lie in different parts. -/
abbrev tripartite (n : ℕ) : SimpleGraph (Fin 3 × Fin n) := SimpleGraph.completeEquipartiteGraph 3 n

/-- `Δ = 2n`. -/
theorem maxDegree_tripartite {n : ℕ} (hn : 0 < n) : (tripartite n).maxDegree = 2 * n := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [SimpleGraph.degree_completeEquipartiteGraph]
  · have := (tripartite n).degree_le_maxDegree ((0 : Fin 3), (⟨0, hn⟩ : Fin n))
    rwa [SimpleGraph.degree_completeEquipartiteGraph] at this

/-- `m = 3n²`. -/
theorem card_edgeFinset_tripartite (n : ℕ) : (tripartite n).edgeFinset.card = 3 * n ^ 2 := by
  rw [SimpleGraph.card_edgeFinset_completeEquipartiteGraph]
  rfl

/-- The graph `i ↦ (i, g i)` of `g : Fin 3 → Fin n`, as an embedding. -/
private def graphEmb (n : ℕ) (g : Fin 3 → Fin n) : Fin 3 ↪ Fin 3 × Fin n :=
  ⟨fun i => (i, g i), fun i j h => by simpa using congrArg Prod.fst h⟩

private lemma graphEmb_apply (n : ℕ) (g : Fin 3 → Fin n) (i : Fin 3) :
    graphEmb n g i = (i, g i) := rfl

private lemma mem_map_graphEmb (n : ℕ) (g : Fin 3 → Fin n) (x : Fin 3 × Fin n) :
    x ∈ Finset.univ.map (graphEmb n g) ↔ ∃ i, (i, g i) = x := by
  simp [graphEmb_apply]

/-- The triangle `{(i, g i) : i : Fin 3}` of `K_{n,n,n}` picked out by `g : Fin 3 → Fin n`. -/
private def triOfFun (n : ℕ) (g : Fin 3 → Fin n) : Tri (tripartite n) :=
  ⟨Finset.univ.map (graphEmb n g), by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    refine ⟨?_, by simp⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_map_graphEmb] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [SimpleGraph.completeEquipartiteGraph_adj]
    intro hij
    exact hxy (by simp only at hij; rw [hij])⟩

private lemma triOfFun_bijective (n : ℕ) : Function.Bijective (triOfFun n) := by
  constructor
  · intro g g' h
    funext i
    have hi : (i, g i) ∈ (triOfFun n g').1 := by
      rw [← h]
      exact (mem_map_graphEmb n g _).2 ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (mem_map_graphEmb n g' _).1 hi
    rw [Prod.mk.injEq] at hj
    obtain ⟨rfl, hj⟩ := hj
    exact hj.symm
  · rintro ⟨s, hs⟩
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs
    obtain ⟨hcl, hcard⟩ := hs
    have hinj : Set.InjOn Prod.fst (s : Set (Fin 3 × Fin n)) := by
      intro x hx y hy hxy
      by_contra hne
      exact (SimpleGraph.completeEquipartiteGraph_adj.1 (hcl hx hy hne)) hxy
    have himg : s.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have hex : ∀ i : Fin 3, ∃ x ∈ s, x.1 = i := by
      intro i
      have : i ∈ s.image Prod.fst := by rw [himg]; exact Finset.mem_univ i
      simpa using this
    choose f hfs hf1 using hex
    refine ⟨fun i => (f i).2, ?_⟩
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, rfl⟩ := (mem_map_graphEmb n _ x).1 hx
      have : f i = (i, (f i).2) := Prod.ext (hf1 i) rfl
      rw [← this]
      exact hfs i
    · simp [triOfFun, hcard]

/-- **The triangle count** `M = n³`: a triangle takes one vertex from each part. -/
theorem card_tri_tripartite (n : ℕ) : Fintype.card (Tri (tripartite n)) = n ^ 3 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (triOfFun_bijective n))]
  simp

/-- `K_{n,n,n}` has a triangle when `n ≥ 1`. -/
theorem nonempty_tri_tripartite {n : ℕ} (hn : 0 < n) : Nonempty (Tri (tripartite n)) :=
  ⟨triOfFun n fun _ => ⟨0, hn⟩⟩

/-- **The density** `p = 1/(10√(2n))`. -/
noncomputable def tripDensity (n : ℕ) (hn : 0 < n) : Density where
  p := 1 / (10 * Real.sqrt (2 * n))
  pos := by
    have : (0 : ℝ) < 2 * n := by positivity
    positivity
  le_half := by
    have h1 : (1 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **The density hypotheses (5.1) for `K_{n,n,n}`** with `C₀ = 1`, once `n ≥ 10⁸`. -/
theorem tripDensity_hyp {n : ℕ} (hn : 100000000 ≤ n) :
    (tripDensity n (by omega)).p ≤ 1 / (10 * Real.sqrt ((tripartite n).maxDegree : ℝ)) ∧
      Real.log (2 * ((tripartite n).edgeFinset.card : ℝ))
        ≤ (tripartite n).maxDegree * (tripDensity n (by omega)).p := by
  have hn0 : 0 < n := by omega
  have hp : (tripDensity n (by omega)).p = 1 / (10 * Real.sqrt (2 * n)) := rfl
  rw [maxDegree_tripartite hn0, card_edgeFinset_tripartite, hp]
  push_cast
  refine ⟨le_rfl, ?_⟩
  -- `w = (2n)^{1/4}`
  have hN : (0 : ℝ) ≤ 2 * n := by positivity
  obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ^ 2 = Real.sqrt (2 * n) :=
    ⟨Real.sqrt (Real.sqrt (2 * n)), Real.sqrt_nonneg _, Real.sq_sqrt (Real.sqrt_nonneg _)⟩
  have hw4 : w ^ 4 = 2 * n := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, Real.sq_sqrt hN]
  have hw100 : 100 ≤ w := by
    have h8 : (100 : ℝ) ^ 4 ≤ w ^ 4 := by
      rw [hw4]
      have : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hw0 h8
  have hwpos : 0 < w := by linarith
  have hlhs : 2 * (3 * (n : ℝ) ^ 2) = 3 / 2 * w ^ 8 := by
    have : (n : ℝ) = w ^ 4 / 2 := by linarith
    rw [this]; ring
  have hrhs : 2 * (n : ℝ) * (1 / (10 * Real.sqrt (2 * n))) = w ^ 2 / 10 := by
    rw [← hw2, show 2 * (n : ℝ) = w ^ 4 by linarith]
    field_simp
  rw [hlhs, hrhs, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h1 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hwpos
  push_cast
  nlinarith

private lemma pow_rpow_eq {x : ℝ} (hx : 0 ≤ x) (k m : ℕ) (r : ℝ) (h : (k : ℝ) * r = m) :
    (x ^ k) ^ r = x ^ m := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, h, Real.rpow_natCast]

private lemma exists_twelfth_root {a : ℝ} (ha : 0 < a) : ∃ x : ℝ, 0 < x ∧ x ^ 12 = a :=
  ⟨a ^ ((1 : ℝ) / 12), Real.rpow_pos_of_pos ha _, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num⟩

/-- **Theorem 5.1 for `K_{n,n,n}`**: for `n ≥ 10⁸`, every algorithm making `t` XOR queries to the
edges of `K_{n,n,n}` has average success `σ` under the planted distribution with
`√σ ≤ 4400 (t + 3) n^{-13/12}`. -/
theorem tripartite_bound {n : ℕ} (hn : 100000000 ≤ n) [Nonempty (Tri (tripartite n))]
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Coord (tripartite n)) Bool ((Fin 3 × Fin n) × (Fin 3 × Fin n) × (Fin 3 × Fin n)) W)
    (t : ℕ) :
    Real.sqrt ((posMix (tripartite n) (tripDensity n (by omega))).avgXorSuccessProb A t
        (fun ty => ty.2) (fun ty o => TriOut (tripartite n) ty.2 o))
      ≤ 4400 * ((t : ℝ) + 3) * (n : ℝ) ^ (-(13 : ℝ) / 12) := by
  have hn0 : 0 < n := by omega
  have h := theorem_5_1 (tripartite n) (tripDensity n (by omega)) (tripDensity_hyp hn).1
    (tripDensity_hyp hn).2 A t
  refine h.trans ?_
  have hp : (tripDensity n (by omega)).p = 1 / (10 * Real.sqrt (2 * n)) := rfl
  rw [maxDegree_tripartite hn0, card_tri_tripartite, hp]
  push_cast
  -- `x = n^{1/12}`, `y = 2^{1/12}`, `z = 10^{1/12}`
  obtain ⟨x, hx0, hx12⟩ := exists_twelfth_root (a := (n : ℝ)) (by exact_mod_cast hn0)
  obtain ⟨y, hy0, hy12⟩ := exists_twelfth_root (a := (2 : ℝ)) (by norm_num)
  obtain ⟨z, hz0, hz12⟩ := exists_twelfth_root (a := (10 : ℝ)) (by norm_num)
  have e0 : (2 * (n : ℝ)) = (y * x) ^ 12 := by rw [mul_pow, hy12, hx12]
  have e1 : ((y * x) ^ 12) ^ ((1 : ℝ) / 3) = (y * x) ^ 4 :=
    pow_rpow_eq (by positivity) 12 4 _ (by norm_num)
  have e2 : Real.sqrt ((y * x) ^ 12) = (y * x) ^ 6 := by
    rw [show (y * x) ^ 12 = ((y * x) ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have e3 : (1 / (10 * (y * x) ^ 6)) ^ ((1 : ℝ) / 6) = 1 / (z ^ 2 * y * x) := by
    have : 1 / (10 * (y * x) ^ 6) = (1 / (z ^ 2 * y * x)) ^ 6 := by
      rw [← hz12]
      field_simp
    rw [this, pow_rpow_eq (by positivity) 6 1 _ (by norm_num), pow_one]
  have e4 : Real.sqrt ((n : ℝ) ^ 3) = x ^ 18 := by
    rw [← hx12, show (x ^ 12) ^ 3 = (x ^ 18) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have e5 : (n : ℝ) ^ (-(13 : ℝ) / 12) = (x ^ 13)⁻¹ := by
    rw [← hx12, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show ((12 : ℕ) : ℝ) * (-(13 : ℝ) / 12) = -((13 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx0.le, Real.rpow_natCast]
  rw [e0, e1, e2, e3, e4, e5]
  have hyz : y ^ 5 * z ^ 2 ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by norm_num) ?_
    rw [show (y ^ 5 * z ^ 2) ^ 12 = (y ^ 12) ^ 5 * (z ^ 12) ^ 2 by ring, hy12, hz12]
    norm_num
  have key : 2200 * ((t : ℝ) + 3) * (y * x) ^ 4 / (x ^ 18 * (1 / (z ^ 2 * y * x)))
      = 2200 * ((t : ℝ) + 3) * (y ^ 5 * z ^ 2) * (x ^ 13)⁻¹ := by
    field_simp
  rw [key]
  calc 2200 * ((t : ℝ) + 3) * (y ^ 5 * z ^ 2) * (x ^ 13)⁻¹
      ≤ 2200 * ((t : ℝ) + 3) * 2 * (x ^ 13)⁻¹ := by gcongr
    _ = 4400 * ((t : ℝ) + 3) * (x ^ 13)⁻¹ := by ring

end QuantumQueryProblems.Triangle.Lower
