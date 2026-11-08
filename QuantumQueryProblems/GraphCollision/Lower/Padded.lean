import QuantumQueryProblems.GraphCollision.Lower.Main
import Mathlib.FieldTheory.Finite.GaloisField

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1.2: a hard graph on every large number of vertices

[CGKLPZ26, Theorem 1.2 and the last paragraph of the proof of Theorem 6.1]. For `n` vertices,
choose a power of two `q = 2^m` with `2q² ≤ n < 8q²`, take the incidence graph `G_q` over the
field of order `q`, add isolated vertices, and relabel to `Fin n`.

* **The power of two:** `m = ⌊log₄(n/2)⌋` (`gcExp n`) satisfies `2 · 4^m ≤ n < 8 · 4^m` for
  `n ≥ 2` (`two_mul_four_pow_gcExp_le`, `lt_eight_mul_four_pow_gcExp`), and `m ≥ 20` for
  `n ≥ 2^41` (`twenty_le_gcExp`).
* **The field:** `hardField n = GaloisField 2 m`, of order `2^m` for `n ≥ 8` (`card_hardField`).
* **The graph:** `hardGraph n` is `G_q` over `hardField n`, embedded into `Fin n` by `finEmb`
  (`hardGraph_eq_map`). Its vertices have degree `q` (the `2q²` vertices of `G_q`) or `0` (the
  added vertices) (`degree_hardGraph`, `card_filter_degree_hardGraph`). It depends only on `n`.
* **The comparison:** `√(n ln n) ≤ 6 q √(ln q)` for `n ≥ 2^41` (`sqrt_mul_log_le`), from
  `n < 8q²` and `q⁴ ≥ n`.

**Theorem 1.2.** For every `n ≥ 2^41`, every algorithm computing graph collision on `hardGraph n`
with error at most `1/3` in `t` value queries, on every finite workspace, has
`√(n ln n)/30000 ≤ t` (`theorem_1_2`), hence `Q₂(gc_{hardGraph n}) ≥ √(n ln n)/30000`
(`theorem_1_2_boundedErrorQQuery`). In the XOR-oracle model the constant is `1/60000`
(`theorem_1_2_xor`, `theorem_1_2_xorQQuery`). In the form of the paper, the graph is chosen before
the algorithm (`theorem_1_2_exists`).

Here `ln` is the natural logarithm (`Real.log`).
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset QuantumQueryComplexity QuantumQueryProblems.GraphCollision

noncomputable section

/-! ## The power of two -/

/-- **The exponent** `m = ⌊log₄(n/2)⌋`: `q = 2^m` satisfies `2q² ≤ n < 8q²` for `n ≥ 2`. -/
def gcExp (n : ℕ) : ℕ := Nat.log 4 (n / 2)

/-- `2q² ≤ n` for `q = 2^{gcExp n}` and `n ≥ 2`. -/
theorem two_mul_four_pow_gcExp_le {n : ℕ} (hn : 2 ≤ n) : 2 * 4 ^ gcExp n ≤ n := by
  have h1 : n / 2 ≠ 0 := by omega
  have h2 : 4 ^ gcExp n ≤ n / 2 := Nat.pow_log_le_self 4 h1
  omega

/-- `n < 8q²` for `q = 2^{gcExp n}`. -/
theorem lt_eight_mul_four_pow_gcExp (n : ℕ) : n < 8 * 4 ^ gcExp n := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (n / 2)
  rw [pow_succ] at h
  unfold gcExp
  omega

/-- `q ≥ 2^20` for `n ≥ 2^41`. -/
theorem twenty_le_gcExp {n : ℕ} (hn : 2 ^ 41 ≤ n) : 20 ≤ gcExp n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  norm_num at hn ⊢
  omega

/-! ## The field and the graph -/

/-- **The field of order `q = 2^{gcExp n}`**: `GaloisField 2 (gcExp n)`. -/
def hardField (n : ℕ) : Type := GaloisField 2 (gcExp n)

instance (n : ℕ) : Field (hardField n) := inferInstanceAs (Field (GaloisField 2 (gcExp n)))

instance (n : ℕ) : Finite (hardField n) := inferInstanceAs (Finite (GaloisField 2 (gcExp n)))

instance (n : ℕ) : Fintype (hardField n) := Fintype.ofFinite _

instance (n : ℕ) : DecidableEq (hardField n) := Classical.decEq _

/-- The field `hardField n` has `2^{gcExp n}` elements, for `n ≥ 8`. -/
theorem card_hardField {n : ℕ} (hn : 8 ≤ n) : Fintype.card (hardField n) = 2 ^ gcExp n := by
  have hm : gcExp n ≠ 0 := by
    have : 1 ≤ gcExp n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (gcExp n) hm

/-- **The hard graph on `n` vertices** [CGKLPZ26, proof of Theorem 6.1]: the incidence graph over
`hardField n`, with isolated vertices added and relabelled to `Fin n` (and the empty graph when
`n < 2q²`, which happens only for `n < 8`). -/
def hardGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h : Fintype.card (IncVertex (hardField n)) ≤ n then
    (incGraph (hardField n)).map (finEmb h)
  else ⊥

instance (n : ℕ) : DecidableRel (hardGraph n).Adj := Classical.decRel _

/-- `G_q` over `hardField n` has `2 · 4^{gcExp n}` vertices, for `n ≥ 8`. -/
private theorem hg_card_incVertex {n : ℕ} (hn : 8 ≤ n) :
    Fintype.card (IncVertex (hardField n)) = 2 * 4 ^ gcExp n := by
  rw [card_incVertex, card_hardField hn, ← pow_mul, mul_comm (gcExp n) 2, pow_mul]
  norm_num

/-- Equal graphs have equal degrees, whatever the `Fintype` instances of the neighbour sets. -/
private theorem hg_degree_congr {V : Type} {G G' : SimpleGraph V} (h : G = G') (v : V)
    [Fintype (G.neighborSet v)] [Fintype (G'.neighborSet v)] : G.degree v = G'.degree v := by
  subst h
  convert rfl

/-- **`hardGraph n` is `G_q` padded with isolated vertices**, for `n ≥ 8`. -/
theorem hardGraph_eq_map {n : ℕ} (hn : 8 ≤ n) :
    ∃ e : IncVertex (hardField n) ↪ Fin n, hardGraph n = (incGraph (hardField n)).map e := by
  have h : Fintype.card (IncVertex (hardField n)) ≤ n := by
    rw [hg_card_incVertex hn]
    exact two_mul_four_pow_gcExp_le (by omega)
  exact ⟨finEmb h, by rw [hardGraph, dite_eq_left h]⟩

/-- Every vertex of `hardGraph n` has degree `q = 2^{gcExp n}` or `0`, for `n ≥ 8`. -/
theorem degree_hardGraph {n : ℕ} (hn : 8 ≤ n) (i : Fin n) :
    (hardGraph n).degree i = 2 ^ gcExp n ∨ (hardGraph n).degree i = 0 := by
  obtain ⟨e, he⟩ := hardGraph_eq_map hn
  rw [hg_degree_congr he i]
  by_cases hi : ∃ v, e v = i
  · obtain ⟨v, rfl⟩ := hi
    left
    rw [degree_map_apply, degree_incGraph, card_hardField hn]
  · right
    push Not at hi
    exact degree_map_of_forall_ne _ e hi

/-- Exactly `2q²` vertices of `hardGraph n` are not isolated, for `n ≥ 8`. -/
theorem card_filter_degree_hardGraph {n : ℕ} (hn : 8 ≤ n) :
    (univ.filter fun i => (hardGraph n).degree i ≠ 0).card = 2 * 4 ^ gcExp n := by
  obtain ⟨e, he⟩ := hardGraph_eq_map hn
  have hset : (univ.filter fun i => (hardGraph n).degree i ≠ 0) = univ.map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    rw [hg_degree_congr he i]
    by_cases hi : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hi
      rw [degree_map_apply, degree_incGraph, card_hardField hn]
      exact iff_of_true (by positivity) ⟨v, rfl⟩
    · push Not at hi
      rw [degree_map_of_forall_ne _ e hi]
      exact iff_of_false (fun h => h rfl) (fun ⟨v, hv⟩ => hi v hv)
  rw [hset, card_map, card_univ, hg_card_incVertex hn]

/-! ## Theorem 1.2 -/

/-- **The comparison** [CGKLPZ26, proof of Theorem 6.1]: `√(n ln n) ≤ 6 q √(ln q)` for
`q = 2^{gcExp n}` and `n ≥ 2^41`. -/
theorem sqrt_mul_log_le {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) ≤ 6 * (((2 ^ gcExp n : ℕ) : ℝ) * √(Real.log (2 ^ gcExp n : ℕ))) := by
  set q : ℕ := 2 ^ gcExp n with hq
  have hq2 : 4 ^ gcExp n = q ^ 2 := by
    rw [hq, ← pow_mul, mul_comm (gcExp n) 2, pow_mul]
    norm_num
  have hlt : n < 8 * q ^ 2 := hq2 ▸ lt_eight_mul_four_pow_gcExp n
  have hq20 : 2 ^ 20 ≤ q := Nat.pow_le_pow_right (by norm_num) (twenty_le_gcExp hn)
  have h8 : 8 ≤ q ^ 2 := by nlinarith
  have hle : n ≤ q ^ 4 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hltR : (n : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by exact_mod_cast hlt.le
  have hleR : (n : ℝ) ≤ (q : ℝ) ^ 4 := by exact_mod_cast hle
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog : Real.log n ≤ 4 * Real.log q :=
    calc Real.log n ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log hn0 hleR
      _ = 4 * Real.log q := by rw [Real.log_pow]; norm_num
  have hprod : (n : ℝ) * Real.log n ≤ (6 * ((q : ℝ) * √(Real.log q))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlogq]
    calc (n : ℝ) * Real.log n ≤ (8 * (q : ℝ) ^ 2) * (4 * Real.log q) :=
          mul_le_mul hltR hlog hlogn (by positivity)
      _ ≤ 6 ^ 2 * ((q : ℝ) ^ 2 * Real.log q) := by nlinarith
  exact (Real.sqrt_le_left (by positivity)).2 hprod

/-- **Theorem 1.2** [CGKLPZ26], value oracle: for `n ≥ 2^41`, every algorithm computing graph
collision on `hardGraph n` with error at most `1/3` in `t` queries, on every finite workspace, has
`√(n ln n)/30000 ≤ t`. -/
theorem theorem_1_2 {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 30000 ≤ t := by
  have h8 : 8 ≤ n := le_trans (by norm_num) hn
  obtain ⟨e, he⟩ := hardGraph_eq_map h8
  have hgc : graphCollision (hardGraph n) =
      graphCollision ((incGraph (hardField n)).map e) := by
    funext x
    unfold graphCollision
    exact decide_eq_decide.mpr (by rw [he])
  rw [hgc] at hA
  have hq : 2 ^ 20 ≤ Fintype.card (hardField n) := by
    rw [card_hardField h8]
    exact Nat.pow_le_pow_right (by norm_num) (twenty_le_gcExp hn)
  have h61 := theorem_6_1_map hq e A t hA
  rw [card_hardField h8] at h61
  have hs := sqrt_mul_log_le hn
  linarith

/-- **Theorem 1.2** [CGKLPZ26], query complexity: `Q₂(gc_{hardGraph n}) ≥ √(n ln n)/30000` for
`n ≥ 2^41`. -/
theorem theorem_1_2_boundedErrorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 30000 ≤ boundedErrorQQuery (graphCollision (hardGraph n)) := by
  exact le_qQueryOn_real
    (queryCounts_nonempty (fun _ _ hxy => congrArg (graphCollision (hardGraph n)) hxy)
      (by norm_num))
    fun q _ _ _ A hA => theorem_1_2 hn A q hA

/-- **Theorem 1.2** [CGKLPZ26], XOR oracle: `√(n ln n)/60000 ≤ t`. -/
theorem theorem_1_2_xor {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 60000 ≤ t := by
  obtain ⟨W', _, _, A', hA'⟩ := two_mul_mem_queryCounts_of_xor (mem_xorQueryCounts hA)
  have h := theorem_1_2 hn A' (2 * t) hA'
  push_cast at h
  linarith

/-- **Theorem 1.2** [CGKLPZ26], XOR-oracle query complexity: at least `√(n ln n)/60000`. -/
theorem theorem_1_2_xorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 60000 ≤ xorQQueryOn id (graphCollision (hardGraph n)) (1 / 3) := by
  have hne := xorQueryCounts_nonempty (read := id) (f := graphCollision (hardGraph n))
    (ε := 1 / 3) (fun _ _ hxy => congrArg (graphCollision (hardGraph n)) hxy) (by norm_num)
  obtain ⟨W, _, _, A, hA⟩ := Nat.sInf_mem hne
  exact theorem_1_2_xor hn A _ hA

/-- **Theorem 1.2** [CGKLPZ26], in the form of the paper: for every `n ≥ 2^41` there is a graph on
`Fin n`, chosen before the algorithm, such that every algorithm computing graph collision on it
with error at most `1/3` in `t` value queries, on every finite workspace, has
`√(n ln n)/30000 ≤ t`. -/
theorem theorem_1_2_exists {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
        ComputesWithErrorOn A t id (graphCollision G) (1 / 3) → √(n * Real.log n) / 30000 ≤ t := by
  exact ⟨hardGraph n, inferInstance, fun A t hA => theorem_1_2 hn A t hA⟩

end

end QuantumQueryProblems.GraphCollision.Lower
