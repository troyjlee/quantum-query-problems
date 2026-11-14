import QuantumQueryProblems.GraphCollision.Upper.VolumeReduction
import QuantumQueryProblems.GraphCollision.Upper.DegreeReduction
import QuantumQueryProblems.GraphCollision.Reductions
import QuantumQueryComplexity.Quantum.IndexCopy
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1.1: graph collision with `Õ(n^{11/17})` queries

[CGKLPZ26, Theorem 1.1 and its proof, Section 4.3]. For every known graph `G` on a finite vertex
type with `n = |V|` vertices and every error `ε > 0`, one algorithm with

    upperBudget n ε = ⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉

value queries decides graph collision with error at most `ε` on every input (`exists_upper`,
`theorem_1_1`). Corollaries: the bounded-error query complexity is at most `upperBudget n (1/3)`,
hence at most `3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰` (`theorem_1_1_boundedErrorQQuery`,
`theorem_1_1_real`); in the XOR oracle model, twice the budget (`theorem_1_1_xor`,
`theorem_1_1_xorQQuery`); and for each `a : ℕ`, error `n^{-a}` with
`highProbBudget n a = ⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉` queries
(`theorem_1_1_high_probability`, the paper's "with high probability").

The algorithm, with `d = ⌈n^{7/17}⌉` and error `ε/2` for each stage:
1. degree reduction (Lemma 4.2, `exists_capDegrees`): report a collision, or return `D` with every
   degree of `isolate G D` at most `d` on every outcome of positive probability;
2. on the residual graph `H = isolate G (D ∪ highDegree (isolate G D) d)` (which is `isolate G D`
   on those outcomes, and has every degree at most `d` on every outcome), run the low-degree
   algorithm (Lemma 4.8, `exists_lowDegree`) on the bipartite double cover of `H` (Lemma 2.3,
   `doubleCover`), on `2n` labels, with the copied input `(v, b) ↦ x v`; each query to the copied
   input is one query to `x` (`Realizes.reindex`).

Cost. `capDegreesBudget n d (ε/2) ≤ 10¹⁴ n^{3/4} d^{-1/4} L³ (1 + ln(2/ε)) + 1` with
`n^{3/4} d^{-1/4} ≤ n^{11/17}`, and `lowDegBudget (2n) d (ε/2) ≤ 10³² T (1 + ln(2n + 1))²⁰
(1 + ln(2/ε)) + 1` with `T = max((2n)^{13/22} d^{3/22}, (2n)^{1/2} d^{1/3}) ≤ 1.8 n^{11/17}` (from
`d ≤ 2 n^{7/17}`: `13/22 + (7/17)(3/22) = 11/17` and `1/2 + (7/17)/3 = 65/102 < 11/17`); with
`1 + ln(2n + 1) ≤ 2 (1 + ln(n + 1))` and `1 + ln(2/ε) ≤ 1.7 (1 + ln(1/ε))` for `ε < 1`, the sum is
below `3.21·10³⁸ n^{11/17} L²⁰ (1 + ln(1/ε)) + 2 ≤ upperBudget n ε`. (The formal proof,
`mn_budget_le`, bounds the rounded factors `1.8` and `1.7` by `2`: `2 · 2 · 2²⁰ · 10³² < 4.2·10³⁸`,
which also fits.)

Correctness. On a positive input, degree reduction reports or keeps a collision in `isolate G D`
(on its support `H = isolate G D`), and the double cover has a collision of the copied input
(`hasCollision_doubleCover_iff`), which the low-degree algorithm accepts; on a negative input
degree reduction reports with probability at most `ε/2`, and `H ≤ G` has no collision. Each stage
errs with probability at most `ε/2`.

**Changes from the paper.** (1) High probability comes from the error parameter (every subroutine
costs `1 + ln(1/ε)`), not from `O(log n)` repetitions with a majority vote. (2) No separate case for
bounded `n`: the bound holds for every `n` with one constant (for `n ≤ 1` there is no edge). (3) The
graph is on any finite vertex type, not only `Fin n`. (4) Error `ε/2` per stage (the paper uses
`1/6` each for total error `1/3`). (5) Explicit constants: `10³⁹`, `(1 + ln(n + 1))²⁰` (the paper's
`Õ`); `L = 1 + ln(n + 1)` instead of `1 + log(2n)`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The query budget of Theorem 1.1** for `n` vertices and error `ε`:
`⌈10³⁹ n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))⌉`. -/
noncomputable def upperBudget (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε))⌉₊

/-- **The high-probability budget** for `n` vertices and error `n^{-a}`:
`⌈10³⁹ (a + 1) n^{11/17} (1 + ln(n + 1))²¹⌉`. -/
noncomputable def highProbBudget (n a : ℕ) : ℕ :=
  ⌈10 ^ 39 * (a + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21⌉₊

/-! ## The degree bound and the residual graph -/

/-- The degree bound `d = ⌈n^{7/17}⌉`. -/
private noncomputable def mnDeg (n : ℕ) : ℕ := ⌈(n : ℝ) ^ ((7 : ℝ) / 17)⌉₊

/-- **The sanitized residual graph** after degree reduction returns `D`: `G` with every
edge at `D` or at a vertex of degree above `d` in `isolate G D` deleted. -/
private abbrev mnRes (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (D : Finset V) :
    SimpleGraph V :=
  isolate G (D ∪ highDegree (isolate G D) d)

/-- Isolating a larger set gives a smaller graph. -/
private theorem rc_isolate_mono (G : SimpleGraph V) {D D' : Finset V} (h : D ⊆ D') :
    isolate G D' ≤ isolate G D :=
  fun _ _ huv => ⟨huv.1, fun hu => huv.2.1 (h hu), fun hv => huv.2.2 (h hv)⟩

/-- An isolated graph is a subgraph of the original one. -/
private theorem rc_isolate_le (G : SimpleGraph V) (D : Finset V) : isolate G D ≤ G :=
  fun _ _ huv => huv.1

/-- A vertex of the isolated set has degree `0`. -/
private theorem rc_degree_isolate_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {v : V} (hv : v ∈ D) : (isolate G D).degree v = 0 := by
  by_contra h
  obtain ⟨w, hw⟩ := ((isolate G D).degree_pos_iff_exists_adj v).1 (Nat.pos_of_ne_zero h)
  exact hw.2.1 hv

/-- Every degree of the residual graph is at most `d`, for every `D`. -/
private theorem mn_res_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (D : Finset V)
    (v : V) : (mnRes G d D).degree v ≤ d := by
  by_cases hv : v ∈ D ∪ highDegree (isolate G D) d
  · rw [rc_degree_isolate_of_mem G hv]
    exact Nat.zero_le d
  · have hv' : v ∉ highDegree (isolate G D) d := fun h => hv (mem_union_right _ h)
    simp only [highDegree, mem_filter, mem_univ, true_and, not_lt] at hv'
    exact (SimpleGraph.degree_le_of_le (rc_isolate_mono G subset_union_left)).trans hv'

/-- The residual graph is a subgraph of `G`. -/
private theorem mn_res_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (D : Finset V) :
    mnRes G d D ≤ G :=
  rc_isolate_le G _

/-- When every degree of `isolate G D` is at most `d`, the residual graph has the
collisions of `isolate G D`. -/
private theorem mn_res_hasCollision_iff (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    {D : Finset V} (hD : ∀ v, (isolate G D).degree v ≤ d) (x : V → Bool) :
    HasCollision (mnRes G d D) x ↔ HasCollision (isolate G D) x := by
  have h : highDegree (isolate G D) d = ∅ := by
    ext v
    simp only [highDegree, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
    exact hD v
  simp only [mnRes, h, union_empty]

/-- **The low-degree stage on the copied input** [CGKLPZ26, Lemmas 2.3 and 4.8]: for a
known graph `H` with every degree at most `d`, the low-degree algorithm on the double cover of
`H` (`2n` labels), read through `(v, b) ↦ x v`, decides graph collision on `H` with error `ε` in
`lowDegBudget (2n) d ε` queries to `x`. -/
private theorem mn_lowDeg_copied (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (lowDegBudget (2 * Fintype.card V) d ε) P ∧
      IsPromiseLaw P (HasCollision H) (fun x => ¬ HasCollision H x) ε := by
  have hAB : Disjoint (univ.filter fun p : V × Bool => p.2 = false)
      (univ.filter fun p : V × Bool => p.2 = true) := by
    rw [disjoint_filter]
    intro p _ hp
    simp [hp]
  have hbip : ∀ p q : V × Bool, (doubleCover H).Adj p q →
      p ∈ univ.filter (fun p : V × Bool => p.2 = false) ∧
          q ∈ univ.filter (fun p : V × Bool => p.2 = true) ∨
        p ∈ univ.filter (fun p : V × Bool => p.2 = true) ∧
          q ∈ univ.filter (fun p : V × Bool => p.2 = false) := by
    rintro ⟨u, b⟩ ⟨w, c⟩ h
    have hbc : b ≠ c := h.1
    cases b <;> cases c <;> simp_all
  have hdeg' : ∀ p, (doubleCover H).degree p ≤ d := fun p => by
    rw [degree_doubleCover]
    exact hdeg p.1
  obtain ⟨P, hP, hpos, hneg⟩ := exists_lowDegree (doubleCover H) _ _ hAB hbip hdeg' hε0
  rw [card_doubleCover_vertices] at hP
  refine ⟨fun x o => P (x ∘ Prod.fst) o, hP.reindex Prod.fst, fun x hx => ?_, fun x hx => ?_⟩
  · exact hpos _ ((hasCollision_doubleCover_iff x).2 hx)
  · exact hneg _ fun h => hx ((hasCollision_doubleCover_iff x).1 h)

/-! ## The composition: correctness -/

/-- A realized law is also realized with any larger budget (a copy of `vl_realizes_mono`). -/
private lemma cp_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A constant Boolean law needs no queries (a copy of `vg_realizes_const`). -/
private lemma cp_realizes_const (c : Bool) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- A realized law has total mass one (a copy of `Prog.prg_sum_eq_one`). -/
private lemma cp_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  have h1 := A.sum_prob (id x) q
  simp only [hA] at h1
  exact h1

/-- Marginalizing the first stage of an adaptive run (as `ba_sum_snd`). -/
private lemma cp_sum_snd {O : Type} [Fintype O] (F : O → Bool → ℝ) (b : Bool) :
    ∑ p ∈ univ.filter (fun p : O × Bool => p.2 = b), F p.1 p.2 = ∑ o, F o b := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  cases b <;> simp

/-- **The composition** (correctness of Theorem 1.1's algorithm for any `d ≥ 1`): degree
reduction with error `ε/2`, then the low-degree stage on the residual graph with error `ε/2`. -/
private theorem mn_compose (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (capDegreesBudget (Fintype.card V) d (ε / 2) +
          lowDegBudget (2 * Fintype.card V) d (ε / 2)) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨P₁, hP₁, hsupp, hpos, hneg⟩ := exists_capDegrees G hd hε2
  choose L hL hLp using fun D : Finset V =>
    mn_lowDeg_copied (mnRes G d D) (mn_res_degree_le G d D) hε2
  let P₂ : Option (Finset V) → (V → Bool) → Bool → ℝ := fun o x b =>
    match o with
    | none => if b = true then 1 else 0
    | some D => L D x b
  have hP₂ : ∀ o, Realizes (id : (V → Bool) → V → Bool)
      (lowDegBudget (2 * Fintype.card V) d (ε / 2)) (P₂ o) := by
    rintro (_ | D)
    · exact cp_realizes_mono (cp_realizes_const true) (Nat.zero_le _)
    · exact hL D
  have hbind := (Realizes.bind hP₁ hP₂).map Prod.snd
  refine ⟨fun x b => ∑ o, P₁ x o * P₂ o x b,
    hbind.congr fun x b => cp_sum_snd (fun o b => P₁ x o * P₂ o x b) b, ?_, ?_⟩
  · intro x hx
    have hterm : ∀ D : Finset V,
        (1 - ε / 2) * (if HasCollision (isolate G D) x then P₁ x (some D) else 0) ≤
          P₁ x (some D) * L D x true := by
      intro D
      split_ifs with hc
      · by_cases h0 : P₁ x (some D) = 0
        · rw [h0]
          simp
        · have hres : HasCollision (mnRes G d D) x :=
            (mn_res_hasCollision_iff G (hsupp x D h0) x).mpr hc
          have h1 := (hLp D).1 x hres
          have h2 := hP₁.nonneg x (some D)
          nlinarith
      · rw [mul_zero]
        exact mul_nonneg (hP₁.nonneg x _) ((hL D).nonneg x true)
    have hsum := Finset.sum_le_sum fun D (_ : D ∈ univ) => hterm D
    rw [← Finset.mul_sum] at hsum
    have hn0 := hP₁.nonneg x none
    have hp := hpos x hx
    change 1 - ε ≤ ∑ o, P₁ x o * P₂ o x true
    rw [Fintype.sum_option]
    simp only [P₂, ite_true, mul_one]
    nlinarith
  · intro x hx
    have hterm : ∀ D : Finset V, (1 - ε / 2) * P₁ x (some D) ≤ P₁ x (some D) * L D x false := by
      intro D
      have hres : ¬ HasCollision (mnRes G d D) x := fun h => hx (h.mono (mn_res_le G d D))
      have h1 := (hLp D).2 x hres
      have h2 := hP₁.nonneg x (some D)
      nlinarith
    have hsum := Finset.sum_le_sum fun D (_ : D ∈ univ) => hterm D
    rw [← Finset.mul_sum] at hsum
    have hone := cp_sum_eq_one hP₁ x
    rw [Fintype.sum_option] at hone
    have hn := hneg x hx
    change 1 - ε ≤ ∑ o, P₁ x o * P₂ o x false
    rw [Fintype.sum_option]
    simp only [P₂, Bool.false_eq_true, ite_false, mul_zero, zero_add]
    nlinarith

/-! ## The cost -/

/-- For `n ≥ 1` and `d = ⌈n^{7/17}⌉`: `1 ≤ n^{7/17} ≤ d ≤ 2 n^{7/17}`. -/
private theorem bc_deg_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ ((7 : ℝ) / 17) ∧ (n : ℝ) ^ ((7 : ℝ) / 17) ≤ mnDeg n ∧
      (mnDeg n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 17) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 ≤ (n : ℝ) ^ ((7 : ℝ) / 17) := Real.one_le_rpow hn1 (by norm_num)
  refine ⟨hy, Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 17) by linarith)
  unfold mnDeg
  linarith

/-- The degree-reduction factor: `n^{3/4} / d^{1/4} ≤ n^{11/17}` for `d = ⌈n^{7/17}⌉`. -/
private theorem bc_cap_factor {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((3 : ℝ) / 4) / (mnDeg n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((11 : ℝ) / 17) := by
  obtain ⟨hy, hyd, -⟩ := bc_deg_bounds hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < (mnDeg n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_iff₀ hd0]
  have h1 : (n : ℝ) ^ ((7 : ℝ) / 68) ≤ (mnDeg n : ℝ) ^ ((1 : ℝ) / 4) := by
    have : (n : ℝ) ^ ((7 : ℝ) / 68) = ((n : ℝ) ^ ((7 : ℝ) / 17)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_mul hn0.le]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by linarith) hyd (by norm_num)
  calc (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) ^ ((11 : ℝ) / 17) * (n : ℝ) ^ ((7 : ℝ) / 68) := by
        rw [← Real.rpow_add hn0]; norm_num
    _ ≤ (n : ℝ) ^ ((11 : ℝ) / 17) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 4) := by gcongr

/-- `2^a ≤ 2` for `a ≤ 1`. -/
private theorem bc_two_rpow_le {a : ℝ} (ha : a ≤ 1) : (2 : ℝ) ^ a ≤ 2 := by
  calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
    _ = 2 := Real.rpow_one 2

/-- The first term of `T`: `(2n)^{13/22} d^{3/22} ≤ 2 n^{11/17}` for `d = ⌈n^{7/17}⌉`. -/
private theorem bc_T1_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * n : ℝ) ^ ((13 : ℝ) / 22) * (mnDeg n : ℝ) ^ ((3 : ℝ) / 22) ≤
      2 * (n : ℝ) ^ ((11 : ℝ) / 17) := by
  obtain ⟨hy, -, hd2⟩ := bc_deg_bounds hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) ≤ mnDeg n := by positivity
  calc (2 * n : ℝ) ^ ((13 : ℝ) / 22) * (mnDeg n : ℝ) ^ ((3 : ℝ) / 22)
      ≤ (2 * n : ℝ) ^ ((13 : ℝ) / 22) * (2 * (n : ℝ) ^ ((7 : ℝ) / 17)) ^ ((3 : ℝ) / 22) := by
        gcongr
    _ = (2 : ℝ) ^ ((13 : ℝ) / 22 + 3 / 22) *
          (n : ℝ) ^ ((13 : ℝ) / 22 + 7 / 17 * (3 / 22)) := by
        rw [Real.mul_rpow (by norm_num) hn0.le, Real.mul_rpow (by norm_num) (by linarith),
          ← Real.rpow_mul hn0.le, Real.rpow_add (by norm_num), Real.rpow_add hn0]
        ring
    _ = (2 : ℝ) ^ ((8 : ℝ) / 11) * (n : ℝ) ^ ((11 : ℝ) / 17) := by norm_num
    _ ≤ 2 * (n : ℝ) ^ ((11 : ℝ) / 17) := by
        gcongr
        exact bc_two_rpow_le (by norm_num)

/-- The second term of `T`: `√(2n) d^{1/3} ≤ 2 n^{11/17}` for `d = ⌈n^{7/17}⌉`. -/
private theorem bc_T2_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * n) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (n : ℝ) ^ ((11 : ℝ) / 17) := by
  obtain ⟨hy, -, hd2⟩ := bc_deg_bounds hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) ≤ mnDeg n := by positivity
  calc Real.sqrt (2 * n) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 3)
      ≤ (2 * n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (n : ℝ) ^ ((7 : ℝ) / 17)) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow]
        gcongr
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2 + 1 / 3) * (n : ℝ) ^ ((1 : ℝ) / 2 + 7 / 17 * (1 / 3)) := by
        rw [Real.mul_rpow (by norm_num) hn0.le, Real.mul_rpow (by norm_num) (by linarith),
          ← Real.rpow_mul hn0.le, Real.rpow_add (by norm_num), Real.rpow_add hn0]
        ring
    _ ≤ 2 * (n : ℝ) ^ ((11 : ℝ) / 17) := by
        exact mul_le_mul (bc_two_rpow_le (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity) (by norm_num)

/-- The low-degree factor: `T' = max((2n)^{13/22} d^{3/22}, √(2n) d^{1/3}) ≤ 2 n^{11/17}`. -/
private theorem bc_T_le {n : ℕ} (hn : 1 ≤ n) :
    max ((2 * n : ℝ) ^ ((13 : ℝ) / 22) * (mnDeg n : ℝ) ^ ((3 : ℝ) / 22))
      (Real.sqrt (2 * n) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2 * (n : ℝ) ^ ((11 : ℝ) / 17) :=
  max_le (bc_T1_le hn) (bc_T2_le hn)

/-- `1 + ln(2n + 1) ≤ 2 (1 + ln(n + 1))`. -/
private theorem bc_log_n_le (n : ℕ) :
    1 + Real.log (2 * n + 1) ≤ 2 * (1 + Real.log (n + 1)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.log (2 * n + 1) ≤ Real.log (2 * (n + 1)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `1 + ln(1/(ε/2)) ≤ 2 (1 + ln(1/ε))` for `0 < ε < 1`. -/
private theorem bc_log_eps_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 + Real.log (1 / (ε / 2)) ≤ 2 * (1 + Real.log (1 / ε)) := by
  have h : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp
  rw [h, Real.log_mul (by norm_num) (by positivity)]
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `1 ≤ 1 + ln(n + 1)`. -/
private theorem bc_one_le_L (n : ℕ) : 1 ≤ 1 + Real.log (n + 1) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  linarith

/-- `1 ≤ 1 + ln(1/ε)` for `0 < ε ≤ 1`. -/
private theorem bc_one_le_E {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ 1 + Real.log (1 / ε) := by
  have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  linarith

/-- The degree-reduction stage: `capDegreesBudget n d (ε/2) ≤ 2·10¹⁴ X + 1` for
`d = ⌈n^{7/17}⌉`, with `X = n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))`. -/
private theorem bc_cap_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (capDegreesBudget n (mnDeg n) (ε / 2) : ℝ) ≤
      2 * 10 ^ 14 * ((n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
        (1 + Real.log (1 / ε))) + 1 := by
  have hL1 := bc_one_le_L n
  have hE' := bc_one_le_E (ε := ε / 2) (by linarith) (by linarith)
  have hcf := bc_cap_factor hn
  have hle := bc_log_eps_le hε0 hε1
  have hc0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) / (mnDeg n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hL0 : (0 : ℝ) ≤ (1 + Real.log (n + 1)) ^ 3 := by positivity
  unfold capDegreesBudget
  rw [mul_div_assoc]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  gcongr ?_ + 1
  calc 10 ^ 14 * ((n : ℝ) ^ ((3 : ℝ) / 4) / (mnDeg n : ℝ) ^ ((1 : ℝ) / 4)) *
        (1 + Real.log (n + 1)) ^ 3 * (1 + Real.log (1 / (ε / 2)))
      ≤ 10 ^ 14 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
          (2 * (1 + Real.log (1 / ε))) := by
        gcongr
        norm_num
    _ = 2 * 10 ^ 14 * ((n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
          (1 + Real.log (1 / ε))) := by ring

/-- The low-degree stage: `lowDegBudget (2n) d (ε/2) ≤ 2²²·10³² X + 1` for `d = ⌈n^{7/17}⌉`,
with `X = n^{11/17} (1 + ln(n + 1))²⁰ (1 + ln(1/ε))`. -/
private theorem bc_low_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (lowDegBudget (2 * n) (mnDeg n) (ε / 2) : ℝ) ≤
      2 ^ 22 * 10 ^ 32 * ((n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
        (1 + Real.log (1 / ε))) + 1 := by
  have hE' := bc_one_le_E (ε := ε / 2) (by linarith) (by linarith)
  have hle := bc_log_eps_le hε0 hε1
  have hlog := bc_log_n_le n
  have hL2 : 0 ≤ 1 + Real.log (2 * n + 1) := by
    have := bc_one_le_L (2 * n)
    push_cast at this
    linarith
  have hT := bc_T_le hn
  have hm0 : 0 ≤ min (Real.sqrt (2 * n * mnDeg n))
      (max ((2 * n : ℝ) ^ ((13 : ℝ) / 22) * (mnDeg n : ℝ) ^ ((3 : ℝ) / 22))
        (Real.sqrt (2 * n) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 3))) :=
    le_min (Real.sqrt_nonneg _) ((by positivity : (0 : ℝ) ≤ Real.sqrt (2 * n) *
      (mnDeg n : ℝ) ^ ((1 : ℝ) / 3)).trans (le_max_right _ _))
  unfold lowDegBudget
  push_cast
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  gcongr ?_ + 1
  calc 10 ^ 32 * min (Real.sqrt (2 * n * mnDeg n))
          (max ((2 * n : ℝ) ^ ((13 : ℝ) / 22) * (mnDeg n : ℝ) ^ ((3 : ℝ) / 22))
            (Real.sqrt (2 * n) * (mnDeg n : ℝ) ^ ((1 : ℝ) / 3))) *
        (1 + Real.log (2 * n + 1)) ^ 20 * (1 + Real.log (1 / (ε / 2)))
      ≤ 10 ^ 32 * (2 * (n : ℝ) ^ ((11 : ℝ) / 17)) * (2 * (1 + Real.log (n + 1))) ^ 20 *
          (2 * (1 + Real.log (1 / ε))) := by
        gcongr
        exact (min_le_right _ _).trans hT
    _ = 2 ^ 22 * 10 ^ 32 * ((n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
          (1 + Real.log (1 / ε))) := by ring

/-- `d ≥ 1` once `n ≥ 1`. -/
private theorem mn_one_le_deg {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mnDeg n :=
  Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)

/-- **The cost** of Theorem 1.1's algorithm with `d = ⌈n^{7/17}⌉`. -/
private theorem mn_budget_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    capDegreesBudget n (mnDeg n) (ε / 2) + lowDegBudget (2 * n) (mnDeg n) (ε / 2) ≤
      upperBudget n ε := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN1 : 1 ≤ (n : ℝ) ^ ((11 : ℝ) / 17) := Real.one_le_rpow hnR (by norm_num)
  have hL1 := bc_one_le_L n
  have hE1 := bc_one_le_E hε0 hε1.le
  have hX1 : 1 ≤ (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε)) := by
    have := one_le_pow₀ (n := 20) hL1
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hcap := bc_cap_le hn1 hε0 hε1
  have hlow := bc_low_le hn1 hε0 hε1
  have hup : 10 ^ 39 * ((n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log (1 / ε))) ≤ (upperBudget n ε : ℝ) := by
    unfold upperBudget
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    ring
  have : (capDegreesBudget n (mnDeg n) (ε / 2) : ℝ) + lowDegBudget (2 * n) (mnDeg n) (ε / 2) ≤
      upperBudget n ε := by
    linarith
  exact_mod_cast this

/-! ## The budgets of the corollaries -/

/-- `ln 3 ≤ 3/2`, from `ln 3 = ln 2 + ln (3/2)` and `ln x ≤ x - 1`. -/
private lemma nr_log_three_le : Real.log 3 ≤ 3 / 2 := by
  have h : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  linarith

/-- The bounded-error budget in real form, for every `n`. -/
private theorem mn_real_le (n : ℕ) :
    (upperBudget n (1 / 3) : ℝ) ≤
      3 * 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 := by
  unfold upperBudget
  rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : ((11 : ℝ) / 17) ≠ 0)]
  set P := (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 with hP
  have hP1 : 1 ≤ P := by
    have hA : 1 ≤ (n : ℝ) ^ ((11 : ℝ) / 17) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hB : 1 ≤ (1 + Real.log (n + 1)) ^ 20 := one_le_pow₀ (bc_one_le_L n)
    nlinarith
  have hlog3 := nr_log_three_le
  have hx : (10 : ℝ) ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
      (1 + Real.log 3) = 10 ^ 39 * P * (1 + Real.log 3) := by
    rw [hP]; ring
  have hR : (3 : ℝ) * 10 ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 =
      3 * 10 ^ 39 * P := by
    rw [hP]; ring
  rw [hx, hR]
  have h0 : 0 ≤ (10 : ℝ) ^ 39 * P * (1 + Real.log 3) := by positivity
  have hc := Nat.ceil_lt_add_one h0
  have hm : P * Real.log 3 ≤ P * (3 / 2) := mul_le_mul_of_nonneg_left hlog3 (by linarith)
  linarith

/-- The budget at error `n^{-a}` is at most the high-probability budget. -/
private theorem mn_highProb_le {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    upperBudget n ((n : ℝ) ^ (-(a : ℝ))) ≤ highProbBudget n a := by
  unfold upperBudget highProbBudget
  apply Nat.ceil_mono
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (1 / (n : ℝ) ^ (-(a : ℝ))) = a * Real.log n := by
    rw [Real.rpow_neg hn0.le, one_div, inv_inv, Real.log_rpow hn0]
  rw [hlog]
  have hL := bc_one_le_L n
  have hln : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn0 (by linarith)
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have key : 1 + a * Real.log n ≤ (a + 1) * (1 + Real.log ((n : ℝ) + 1)) := by
    linarith [mul_le_mul_of_nonneg_left hln ha]
  have hK : 0 ≤ (10 : ℝ) ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 := by
    positivity
  calc (10 : ℝ) ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
        (1 + a * Real.log n)
      ≤ (10 : ℝ) ^ 39 * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 20 *
        ((a + 1) * (1 + Real.log ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left key hK
    _ = 10 ^ 39 * (a + 1) * (n : ℝ) ^ ((11 : ℝ) / 17) * (1 + Real.log (n + 1)) ^ 21 := by
        ring

/-! ## From outcome laws to algorithms -/

/-- **From an outcome law to an algorithm**: a realized promise law for graph collision on `G`
(positive and negative inputs together are all inputs) is an algorithm on a finite workspace
computing `graphCollision G` with the same error and the same budget. -/
private lemma as_computes_of_law (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} {ε : ℝ}
    {P : (V → Bool) → Bool → ℝ} (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (hl : IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A q id (graphCollision G) ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := hP
  refine ⟨W, hW, hW', A, fun x => ?_⟩
  rw [hA x]
  by_cases hx : HasCollision G x
  · rw [(graphCollision_eq_true_iff x).2 hx]
    exact hl.1 x hx
  · have hf : graphCollision G x = false :=
      Bool.eq_false_iff.2 fun h => hx ((graphCollision_eq_true_iff x).1 h)
    rw [hf]
    exact hl.2 x hx

/-- No edge when `n ≤ 1`: graph collision has no positive input. -/
private lemma as_not_hasCollision (G : SimpleGraph V) (hn : ¬ 2 ≤ Fintype.card V)
    (x : V → Bool) : ¬ HasCollision G x := by
  rintro ⟨u, v, huv, -, -⟩
  exact hn (Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj huv⟩)

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1** [CGKLPZ26], as an outcome law: for every known graph `G` and every `ε > 0`, one
algorithm with `upperBudget n ε` value queries accepts every positive input and rejects every
negative input, each with probability at least `1 − ε`. -/
theorem exists_upper (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (upperBudget (Fintype.card V) ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ε := by
  -- an error of at least one: a constant law
  by_cases hε1 : 1 ≤ ε
  · refine ⟨_, cp_realizes_mono (cp_realizes_const true) (Nat.zero_le _), fun x _ => ?_,
      fun x _ => ?_⟩
    · simp only [ite_true]
      linarith
    · simp only [Bool.false_eq_true, ite_false]
      linarith
  push Not at hε1
  -- no edge (in particular `n ≤ 1`): no input is positive; reject
  by_cases hE : ∃ u v, G.Adj u v
  swap
  · refine ⟨_, cp_realizes_mono (cp_realizes_const false) (Nat.zero_le _), fun x hx => ?_,
      fun x _ => ?_⟩
    · obtain ⟨u, v, huv, -, -⟩ := hx
      exact absurd ⟨u, v, huv⟩ hE
    · simp only [ite_true]
      linarith
  -- the algorithm with `d = ⌈n^{7/17}⌉`
  obtain ⟨u, v, huv⟩ := hE
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj huv⟩
  obtain ⟨P, hP, hl⟩ := mn_compose G (mn_one_le_deg (n := Fintype.card V) (by omega)) hε0 hε1
  exact ⟨P, cp_realizes_mono hP (mn_budget_le hn hε0 hε1), hl⟩

/-- **Theorem 1.1** [CGKLPZ26]: for every known graph `G` and every `ε > 0`, some algorithm on a
finite workspace computes graph collision on `G` with error at most `ε` in `upperBudget n ε` value
queries. -/
theorem theorem_1_1 (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (upperBudget (Fintype.card V) ε) id (graphCollision G) ε := by
  obtain ⟨P, hP, hl⟩ := exists_upper G hε0
  exact as_computes_of_law G hP hl

/-- **Theorem 1.1** [CGKLPZ26], query complexity: `Q₂(gc_G) ≤ upperBudget n (1/3)`. -/
theorem theorem_1_1_boundedErrorQQuery (G : SimpleGraph V) [DecidableRel G.Adj] :
    boundedErrorQQuery (graphCollision G) ≤ upperBudget (Fintype.card V) (1 / 3) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_1_1 G (ε := 1 / 3) (by norm_num)
  exact qQueryOn_le hA

/-- **Theorem 1.1** [CGKLPZ26], query complexity with an explicit constant:
`Q₂(gc_G) ≤ 3·10³⁹ n^{11/17} (1 + ln(n + 1))²⁰`. -/
theorem theorem_1_1_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (boundedErrorQQuery (graphCollision G) : ℝ) ≤
      3 * 10 ^ 39 * (Fintype.card V : ℝ) ^ ((11 : ℝ) / 17) *
        (1 + Real.log (Fintype.card V + 1)) ^ 20 := by
  calc (boundedErrorQQuery (graphCollision G) : ℝ)
      ≤ upperBudget (Fintype.card V) (1 / 3) := by
        exact_mod_cast theorem_1_1_boundedErrorQQuery G
    _ ≤ _ := mn_real_le _

/-- **Theorem 1.1** [CGKLPZ26], XOR oracle: `2 · upperBudget n ε` XOR queries suffice for error
`ε`. -/
theorem theorem_1_1_xor (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      XorComputesWithErrorOn A (2 * upperBudget (Fintype.card V) ε) id (graphCollision G) ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_1_1 G hε0
  obtain ⟨W', hW2, hW2', B, hB⟩ := two_mul_mem_xorQueryCounts_of_std (mem_queryCounts hA)
  exact ⟨W', hW2, hW2', B, hB⟩

/-- **Theorem 1.1** [CGKLPZ26], XOR-oracle query complexity: at most `2 · upperBudget n (1/3)`. -/
theorem theorem_1_1_xorQQuery (G : SimpleGraph V) [DecidableRel G.Adj] :
    xorQQueryOn id (graphCollision G) (1 / 3) ≤ 2 * upperBudget (Fintype.card V) (1 / 3) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_1_1 G (ε := 1 / 3) (by norm_num)
  exact Nat.sInf_le (two_mul_mem_xorQueryCounts_of_std (mem_queryCounts hA))

/-- **Theorem 1.1 with high probability** [CGKLPZ26]: for each `a : ℕ`, some algorithm on a finite
workspace computes graph collision on `G` with error at most `n^{-a}` in `highProbBudget n a`
value queries. -/
theorem theorem_1_1_high_probability (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg V Bool Bool W),
      ComputesWithErrorOn A (highProbBudget (Fintype.card V) a) id (graphCollision G)
        ((Fintype.card V : ℝ) ^ (-(a : ℝ))) := by
  by_cases hn : 2 ≤ Fintype.card V
  · -- `ε = n^{-a} > 0`, and `upperBudget n ε ≤ highProbBudget n a`
    have hn1 : 1 ≤ Fintype.card V := by omega
    have hε0 : 0 < (Fintype.card V : ℝ) ^ (-(a : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    obtain ⟨P, hP, hl⟩ := exists_upper G hε0
    exact as_computes_of_law G (cp_realizes_mono hP (mn_highProb_le hn1 a)) hl
  · -- `n ≤ 1`: no edge, and the constant answer `false` is exact
    refine as_computes_of_law G (cp_realizes_mono (cp_realizes_const false) (Nat.zero_le _))
      ⟨fun x hx => absurd hx (as_not_hasCollision G hn x), fun x _ => ?_⟩
    have := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card V)) (-(a : ℝ))
    simp only [ite_true]
    linarith

end QuantumQueryProblems.GraphCollision.Upper
