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
  sorry

/-- `n < 8q²` for `q = 2^{gcExp n}`. -/
theorem lt_eight_mul_four_pow_gcExp (n : ℕ) : n < 8 * 4 ^ gcExp n := by
  sorry

/-- `q ≥ 2^20` for `n ≥ 2^41`. -/
theorem twenty_le_gcExp {n : ℕ} (hn : 2 ^ 41 ≤ n) : 20 ≤ gcExp n := by
  sorry

/-! ## The field and the graph -/

/-- **The field of order `q = 2^{gcExp n}`**: `GaloisField 2 (gcExp n)`. -/
def hardField (n : ℕ) : Type := GaloisField 2 (gcExp n)

instance (n : ℕ) : Field (hardField n) := inferInstanceAs (Field (GaloisField 2 (gcExp n)))

instance (n : ℕ) : Finite (hardField n) := inferInstanceAs (Finite (GaloisField 2 (gcExp n)))

instance (n : ℕ) : Fintype (hardField n) := Fintype.ofFinite _

instance (n : ℕ) : DecidableEq (hardField n) := Classical.decEq _

/-- The field `hardField n` has `2^{gcExp n}` elements, for `n ≥ 8`. -/
theorem card_hardField {n : ℕ} (hn : 8 ≤ n) : Fintype.card (hardField n) = 2 ^ gcExp n := by
  sorry

/-- **The hard graph on `n` vertices** [CGKLPZ26, proof of Theorem 6.1]: the incidence graph over
`hardField n`, with isolated vertices added and relabelled to `Fin n` (and the empty graph when
`n < 2q²`, which happens only for `n < 8`). -/
def hardGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h : Fintype.card (IncVertex (hardField n)) ≤ n then
    (incGraph (hardField n)).map (finEmb h)
  else ⊥

instance (n : ℕ) : DecidableRel (hardGraph n).Adj := Classical.decRel _

/-- **`hardGraph n` is `G_q` padded with isolated vertices**, for `n ≥ 8`. -/
theorem hardGraph_eq_map {n : ℕ} (hn : 8 ≤ n) :
    ∃ e : IncVertex (hardField n) ↪ Fin n, hardGraph n = (incGraph (hardField n)).map e := by
  sorry

/-- Every vertex of `hardGraph n` has degree `q = 2^{gcExp n}` or `0`, for `n ≥ 8`. -/
theorem degree_hardGraph {n : ℕ} (hn : 8 ≤ n) (i : Fin n) :
    (hardGraph n).degree i = 2 ^ gcExp n ∨ (hardGraph n).degree i = 0 := by
  sorry

/-- Exactly `2q²` vertices of `hardGraph n` are not isolated, for `n ≥ 8`. -/
theorem card_filter_degree_hardGraph {n : ℕ} (hn : 8 ≤ n) :
    (univ.filter fun i => (hardGraph n).degree i ≠ 0).card = 2 * 4 ^ gcExp n := by
  sorry

/-! ## Theorem 1.2 -/

/-- **The comparison** [CGKLPZ26, proof of Theorem 6.1]: `√(n ln n) ≤ 6 q √(ln q)` for
`q = 2^{gcExp n}` and `n ≥ 2^41`. -/
theorem sqrt_mul_log_le {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) ≤ 6 * (((2 ^ gcExp n : ℕ) : ℝ) * √(Real.log (2 ^ gcExp n : ℕ))) := by
  sorry

/-- **Theorem 1.2** [CGKLPZ26], value oracle: for `n ≥ 2^41`, every algorithm computing graph
collision on `hardGraph n` with error at most `1/3` in `t` queries, on every finite workspace, has
`√(n ln n)/30000 ≤ t`. -/
theorem theorem_1_2 {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 30000 ≤ t := by
  sorry

/-- **Theorem 1.2** [CGKLPZ26], query complexity: `Q₂(gc_{hardGraph n}) ≥ √(n ln n)/30000` for
`n ≥ 2^41`. -/
theorem theorem_1_2_boundedErrorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 30000 ≤ boundedErrorQQuery (graphCollision (hardGraph n)) := by
  sorry

/-- **Theorem 1.2** [CGKLPZ26], XOR oracle: `√(n ln n)/60000 ≤ t`. -/
theorem theorem_1_2_xor {n : ℕ} (hn : 2 ^ 41 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t id (graphCollision (hardGraph n)) (1 / 3)) :
    √(n * Real.log n) / 60000 ≤ t := by
  sorry

/-- **Theorem 1.2** [CGKLPZ26], XOR-oracle query complexity: at least `√(n ln n)/60000`. -/
theorem theorem_1_2_xorQQuery {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    √(n * Real.log n) / 60000 ≤ xorQQueryOn id (graphCollision (hardGraph n)) (1 / 3) := by
  sorry

/-- **Theorem 1.2** [CGKLPZ26], in the form of the paper: for every `n ≥ 2^41` there is a graph on
`Fin n`, chosen before the algorithm, such that every algorithm computing graph collision on it
with error at most `1/3` in `t` value queries, on every finite workspace, has
`√(n ln n)/30000 ≤ t`. -/
theorem theorem_1_2_exists {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ {W : Type} [Fintype W] [DecidableEq W] (A : QAlg (Fin n) Bool Bool W) (t : ℕ),
        ComputesWithErrorOn A t id (graphCollision G) (1 / 3) → √(n * Real.log n) / 30000 ≤ t := by
  sorry

end

end QuantumQueryProblems.GraphCollision.Lower
