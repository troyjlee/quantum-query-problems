import QuantumQueryProblems.FourCycle.Lower.StarAverages
import QuantumQueryComplexity.Quantum.Records.PhaseCommutator
import QuantumQueryComplexity.Quantum.JointState.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Sums over rectangles: Lemma "Rectangle multiplicities"

Fix the queried edge `e = (u, v)`. The paper's Lemma `lem:sums` (Rectangle multiplicities) sums
the conditional variances `‖Dᵢ F_C f‖²` over the rectangles meeting `e`. These are
* `𝒜` (`rectThrough e`): the rectangles through `e`;
* `𝓑_u` (`oneEndRow u v`): the rectangles containing the row `u` and avoiding the column `v`;
* `𝓑_v` (`oneEndCol u v`): the rectangles containing the column `v` and avoiding the row `u`.

A rectangle containing both endpoints contains `e` (`mem_edges_of_mem_of_mem`), so these are all
the rectangles with `h_C(e) ≠ 0` (`hC_eq_zero_of_notMem`); `h_C(e) = 2` on `𝒜` and `h_C(e) = 1`
on `𝓑_u` and `𝓑_v`.

**Charging.** As in the paper's proof, each term `‖F_C Dᵢ f‖²` is assigned to a star at an
endpoint `w` of `i` that is a vertex of `C`, bounded by (order) (`jNormSq_rectAvg_condDiff_le`)
by `⟨Dᵢ f, F_w Dᵢ f⟩`, and the stars are summed by (block) (`starAvg_block`). The assignment
depends only on the edge `i`:
* in `𝒜`, an edge in column `v` goes to the star at `v`, every other edge to the star at its row
  (adjacent edges at `u` to `u`, opposite edges to the other row `a`); each edge occurs at most
  `n - 1`, `n - 1` and `1` times (`card_mem_edges_adj_col_fin`, `card_mem_edges_adj_row_fin`,
  `card_mem_edges_opp`);
* in `𝓑_u`, every edge goes to the star at its row; an edge in row `u` occurs `(n-1)(n-2)`
  times and an edge in the other row `n - 2` times (`card_oneEndRow_mem_row_fin`,
  `card_oneEndRow_mem_other_fin`);
* in `𝓑_v`, the transposed assignment: every edge goes to the star at its column
  (`card_oneEndCol_mem_col`, `card_oneEndCol_mem_other`).

With `K = 3R‖f‖² + nb‖f‖∞²` from (block), the sums of `‖F_C Dᵢ f‖²` are at most `3nK` for `𝒜`
and `2n²K` for `𝓑_u` and `𝓑_v`. Then (move) (`rectAvg_move`) is applied to each of the at most
`3n²` (for `𝒜`) and `2n³` (for `𝓑_u`, `𝓑_v`) summands.

**Constants.** Assume `np ≥ 1`, `1000n²p³ ≤ 1`, `μ(max_w deg_x(w) > D) ≤ b` and `R ≥ 1`. The
exceptional coefficient of (move) is `64p²(4n)²b/R² = 1024n²p²b/R²`.
* **(sa)** (`rectangle_sums_through`):
  `S_A ≤ (36nR + 3n²p/R)‖f‖² + (12n²b + 3072n⁴p²b/R²)‖f‖∞²`, and so
  `S_A ≤ (36nR + 3n²p/R)‖f‖² + 780n⁴b‖f‖∞²` (`rectangle_sums_through_le`).
* **(sb)** (`rectangle_sums_oneEndRow`, `rectangle_sums_oneEndCol`):
  `S_B ≤ (24n²R + 2n³p/R)‖f‖² + (8n³b + 2048n⁵p²b/R²)‖f‖∞²`, and so
  `S_B ≤ (24n²R + 2n³p/R)‖f‖² + 520n⁵b‖f‖∞²` (`rectangle_sums_oneEndRow_le`,
  `rectangle_sums_oneEndCol_le`), for both `𝓑_u` and `𝓑_v`.

All hold for joint vectors on every finite workspace `A`.

**The resolvent identity** (the paper's (res)): `[Q_e, F_C] = (h_C(e)/R) F_C K_e F_C` with
`K_e = [D_e, Q_e]` the library's `FinDist.recordComm` (`rectAvg_phase_comm`), an instance of
the library's (4.15), `FinDist.phaseOp_comm_resolvent`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A] {R : ℝ}

/-! ## The families of rectangles meeting the queried edge -/

/-- **The family `𝒜`** for the query `e`: the rectangles through `e`. -/
def rectThrough (e : Fin n × Fin n) : Finset (Rect (Fin n) (Fin n)) :=
  univ.filter fun C => e ∈ C.edges

/-- `C ∈ 𝒜` exactly when `e` is an edge of `C`. -/
theorem mem_rectThrough {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)} :
    C ∈ rectThrough e ↔ e ∈ C.edges := by
  simp [rectThrough]

/-- `|𝒜| = (n - 1)²`. -/
theorem card_rectThrough (e : Fin n × Fin n) : #(rectThrough e) = (n - 1) ^ 2 :=
  card_mem_edges_fin e

/-- `|𝒜| ≤ n²`. -/
theorem card_rectThrough_le (e : Fin n × Fin n) : (#(rectThrough e) : ℝ) ≤ (n : ℝ) ^ 2 := by
  rw [card_rectThrough]
  exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le n 1) 2

private lemma cast_choose_le (m : ℕ) : (m : ℝ) * ((m.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 3 / 2 := by
  rw [Nat.cast_choose_two]
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith [sq_nonneg (m : ℝ)]

private lemma cast_pred_cube_le (n : ℕ) : ((n - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) 3

/-- `|𝓑_u| ≤ n³/2`. -/
theorem card_oneEndRow_le (u v : Fin n) : (#(oneEndRow u v) : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
  rw [card_oneEndRow, Fintype.card_fin, Nat.cast_mul]
  linarith [cast_choose_le (n - 1), cast_pred_cube_le n]

/-- `|𝓑_v| ≤ n³/2`. -/
theorem card_oneEndCol_le (u v : Fin n) : (#(oneEndCol u v) : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
  rw [card_oneEndCol, Fintype.card_fin, Nat.cast_mul]
  linarith [cast_choose_le (n - 1), cast_pred_cube_le n]

/-- `h_C(e) = 2` for a rectangle through `e`. -/
theorem hC_eq_two_of_mem_rectThrough {e : Fin n × Fin n} {C : Rect (Fin n) (Fin n)}
    (hmem : C ∈ rectThrough e) : hC C e = 2 := by
  rw [mem_rectThrough, Rect.mem_edges] at hmem
  rw [hC_eq]
  simp only [hmem.1, hmem.2, ite_true]
  norm_num

/-- A rectangle of `𝓑_u` does not contain `e = (u, v)`. -/
theorem notMem_edges_of_mem_oneEndRow {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hmem : C ∈ oneEndRow u v) : (u, v) ∉ C.edges := by
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hmem
  rw [Rect.mem_edges]
  exact fun h => hmem.2 h.2

/-- A rectangle of `𝓑_v` does not contain `e = (u, v)`. -/
theorem notMem_edges_of_mem_oneEndCol {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hmem : C ∈ oneEndCol u v) : (u, v) ∉ C.edges := by
  simp only [oneEndCol, mem_filter, mem_univ, true_and] at hmem
  rw [Rect.mem_edges]
  exact fun h => hmem.2 h.1

/-- `h_C(e) = 1` for a rectangle of `𝓑_u`. -/
theorem hC_eq_one_of_mem_oneEndRow {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hmem : C ∈ oneEndRow u v) : hC C (u, v) = 1 := by
  simp only [oneEndRow, mem_filter, mem_univ, true_and] at hmem
  rw [hC_eq]
  simp [hmem.1, hmem.2]

/-- `h_C(e) = 1` for a rectangle of `𝓑_v`. -/
theorem hC_eq_one_of_mem_oneEndCol {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hmem : C ∈ oneEndCol u v) : hC C (u, v) = 1 := by
  simp only [oneEndCol, mem_filter, mem_univ, true_and] at hmem
  rw [hC_eq]
  simp [hmem.1, hmem.2]

/-- **The rectangles away from `e`.** A rectangle outside `𝒜`, `𝓑_u` and `𝓑_v` contains
neither endpoint of `e = (u, v)`, so `h_C(e) = 0`. -/
theorem hC_eq_zero_of_notMem {u v : Fin n} {C : Rect (Fin n) (Fin n)}
    (hA : C ∉ rectThrough (u, v)) (hBu : C ∉ oneEndRow u v) (hBv : C ∉ oneEndCol u v) :
    hC C (u, v) = 0 := by
  simp only [rectThrough, oneEndRow, oneEndCol, mem_filter, mem_univ, true_and, Rect.mem_edges,
    not_and, not_not] at hA hBu hBv
  have hu : u ∉ C.rows := fun hu => hA hu (hBu hu)
  have hv : v ∉ C.cols := fun hv => hu (hBv hv)
  rw [hC_eq]
  simp [hu, hv]

/-! ## Charging the terms to stars -/

/-- **Charging.** If every index `a ∈ P` is charged to `φ a ∈ K` with `t a ≤ g (φ a)`, `g ≥ 0`
on `K`, and at most `m k` indices are charged to each `k`, then `∑ t ≤ ∑ m g`. -/
private lemma sum_le_sum_mul_of_fiber {ι κ : Type*} [DecidableEq κ] (P : Finset ι)
    (K : Finset κ) (φ : ι → κ) (t : ι → ℝ) (g m : κ → ℝ) (hφ : ∀ a ∈ P, φ a ∈ K)
    (ht : ∀ a ∈ P, t a ≤ g (φ a)) (hg : ∀ k ∈ K, 0 ≤ g k)
    (hm : ∀ k ∈ K, ((P.filter fun a => φ a = k).card : ℝ) ≤ m k) :
    ∑ a ∈ P, t a ≤ ∑ k ∈ K, m k * g k := by
  calc ∑ a ∈ P, t a ≤ ∑ a ∈ P, g (φ a) := sum_le_sum ht
    _ = ∑ k ∈ K, ∑ a ∈ P with φ a = k, g k := (sum_fiberwise_of_maps_to' hφ g).symm
    _ = ∑ k ∈ K, ((P.filter fun a => φ a = k).card : ℝ) * g k := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, m k * g k :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hm k hk) (hg k hk)

/-- **Charging to stars.** The pair `(C, i)`, `C ∈ S`, `i ∈ E(C)`, is charged to the star at
`w(i)`, a vertex of `C` and an endpoint of `i`. If every edge `j` occurs in at most
`m(w(j))` of the sets `E(C)`, where `m = (m_L, m_R)` is a weight on the rows and the columns, and
every star sum is at most `K`, then the sum is at most `(∑ m) K`. -/
private lemma charge (S : Finset (Rect (Fin n) (Fin n)))
    (E : Rect (Fin n) (Fin n) → Finset (Fin n × Fin n)) (wf : Fin n × Fin n → Vert n)
    (mL mR : Fin n → ℝ) (hw : ∀ C ∈ S, ∀ i ∈ E C, wf i ∈ rectVerts C ∧ i ∈ star (wf i))
    (hm0 : ∀ w, 0 ≤ Sum.elim mL mR w)
    (hm : ∀ C ∈ S, ∀ j ∈ E C, (#(S.filter fun C' => j ∈ E C') : ℝ) ≤ Sum.elim mL mR (wf j))
    (t : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ) (s : Vert n → Fin n × Fin n → ℝ) {K : ℝ}
    (ht : ∀ C i w, w ∈ rectVerts C → t C i ≤ s w i) (hs : ∀ w i, 0 ≤ s w i)
    (hS : ∀ w, ∑ i ∈ star w, s w i ≤ K) :
    ∑ x ∈ S.sigma E, t x.1 x.2 ≤ (∑ a, mL a + ∑ b, mR b) * K := by
  have key := sum_le_sum_mul_of_fiber (S.sigma E) (univ.sigma fun w : Vert n => star w)
    (fun x => (⟨wf x.2, x.2⟩ : Σ _ : Vert n, Fin n × Fin n)) (fun x => t x.1 x.2)
    (fun k => s k.1 k.2) (fun k => Sum.elim mL mR k.1) ?_ ?_ ?_ ?_
  · refine key.trans ?_
    calc ∑ k ∈ univ.sigma (fun w : Vert n => star w), Sum.elim mL mR k.1 * s k.1 k.2
        = ∑ w, Sum.elim mL mR w * ∑ j ∈ star w, s w j := by
          rw [sum_sigma]
          simp_rw [mul_sum]
      _ ≤ ∑ w, Sum.elim mL mR w * K :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hS w) (hm0 w)
      _ = (∑ a, mL a + ∑ b, mR b) * K := by
          rw [← sum_mul, Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
  · rintro ⟨C, i⟩ hx
    rw [mem_sigma] at hx
    exact mem_sigma.mpr ⟨mem_univ _, (hw C hx.1 i hx.2).2⟩
  · rintro ⟨C, i⟩ hx
    rw [mem_sigma] at hx
    exact ht C i _ (hw C hx.1 i hx.2).1
  · rintro ⟨w, j⟩ -
    exact hs w j
  · rintro ⟨w, j⟩ -
    rcases ((S.sigma E).filter fun x =>
        (⟨wf x.2, x.2⟩ : Σ _ : Vert n, Fin n × Fin n) = ⟨w, j⟩).eq_empty_or_nonempty with
      h | ⟨⟨C, i⟩, hx⟩
    · rw [h, card_empty, Nat.cast_zero]
      exact hm0 w
    · rw [mem_filter, mem_sigma] at hx
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx
      obtain ⟨⟨hC, hi⟩, h1, h2⟩ := hx
      subst h1
      subst h2
      refine le_trans ?_ (hm C hC i hi)
      have hle : ((S.sigma E).filter fun x =>
          (⟨wf x.2, x.2⟩ : Σ _ : Vert n, Fin n × Fin n) = ⟨wf i, i⟩).card
          ≤ (S.filter fun C' => i ∈ E C').card := by
        apply card_le_card_of_injOn Sigma.fst
        · rintro ⟨C', i'⟩ hx
          rw [mem_coe, mem_filter, mem_sigma] at hx
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx
          obtain ⟨⟨hC', hi'⟩, -, rfl⟩ := hx
          rw [mem_coe, mem_filter]
          exact ⟨hC', hi'⟩
        · rintro ⟨C', i'⟩ hx ⟨C'', i''⟩ hy (h : C' = C'')
          rw [mem_coe, mem_filter] at hx hy
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx hy
          obtain ⟨-, -, rfl⟩ := hx
          obtain ⟨-, -, rfl⟩ := hy
          subst h
          rfl
      exact_mod_cast hle

private lemma card_through_filter_le (e j : Fin n × Fin n) :
    #((rectThrough e).filter fun C => j ∈ C.edges.erase e)
      ≤ #(univ.filter fun C : Rect (Fin n) (Fin n) => e ∈ C.edges ∧ j ∈ C.edges) := by
  apply card_le_card
  intro C hC
  simp only [rectThrough, mem_filter, mem_univ, true_and, mem_erase] at hC ⊢
  exact ⟨hC.1, hC.2.2⟩

/-- **Charging for `𝒜`.** An edge in column `v` goes to the star at `v` (at most `n - 1` copies),
an edge in row `u` to the star at `u` (at most `n - 1` copies), and an opposite edge to the star
at its row (one copy). In total at most `3n` star sums. -/
private lemma charge_through (u v : Fin n) (t : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ)
    (s : Vert n → Fin n × Fin n → ℝ) {K : ℝ} (ht : ∀ C i w, w ∈ rectVerts C → t C i ≤ s w i)
    (hs : ∀ w i, 0 ≤ s w i) (hS : ∀ w, ∑ i ∈ star w, s w i ≤ K) :
    ∑ x ∈ (rectThrough (u, v)).sigma (fun C => C.edges.erase (u, v)), t x.1 x.2
      ≤ 3 * n * K := by
  refine (charge (rectThrough (u, v)) (fun C => C.edges.erase (u, v))
    (fun i => if i.2 = v then .inr v else .inl i.1)
    (fun a => 1 + if a = u then (n : ℝ) else 0) (fun b => if b = v then (n : ℝ) else 0)
    ?_ ?_ ?_ t s ht hs hS).trans_eq ?_
  · intro C hC i hi
    rw [mem_rectThrough, Rect.mem_edges] at hC
    have hi' := Rect.mem_edges.mp (mem_erase.mp hi).2
    by_cases h : i.2 = v
    · simp only [h, ite_true, rectVerts, inr_mem_disjSum, mem_star_inr, and_true]
      exact hC.2
    · simp only [h, ite_false, rectVerts, inl_mem_disjSum, mem_star_inl, and_true]
      exact hi'.1
  · rintro (a | b)
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simp only [Sum.elim_inr]
      split_ifs <;> positivity
  · rintro C - ⟨a, b⟩ hj
    have hne : (a, b) ≠ (u, v) := (mem_erase.mp hj).1
    refine le_trans (Nat.cast_le.mpr (card_through_filter_le _ _)) ?_
    by_cases hb : b = v
    · rw [hb] at hne ⊢
      have ha : u ≠ a := fun h => hne (by rw [h])
      simp only [ite_true, Sum.elim_inr]
      rw [card_mem_edges_adj_col_fin v ha]
      exact_mod_cast Nat.sub_le n 1
    · simp only [hb, ite_false, Sum.elim_inl]
      by_cases ha : a = u
      · rw [ha, card_mem_edges_adj_row_fin u (Ne.symm hb)]
        simp only [ite_true]
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
      · rw [card_mem_edges_opp (Ne.symm ha) (Ne.symm hb)]
        simp [ha]
  · simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_ite_eq', mem_univ, ite_true]
    ring

/-- **Charging for `𝓑_u`.** Every edge goes to the star at its row: an edge in row `u` occurs
`(n-1)(n-2) ≤ n²` times and an edge in another row `n - 2 ≤ n` times. In total at most `2n²`
star sums. -/
private lemma charge_oneEndRow (u v : Fin n) (t : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ)
    (s : Vert n → Fin n × Fin n → ℝ) {K : ℝ} (ht : ∀ C i w, w ∈ rectVerts C → t C i ≤ s w i)
    (hs : ∀ w i, 0 ≤ s w i) (hS : ∀ w, ∑ i ∈ star w, s w i ≤ K) :
    ∑ x ∈ (oneEndRow u v).sigma Rect.edges, t x.1 x.2 ≤ 2 * (n : ℝ) ^ 2 * K := by
  refine (charge (oneEndRow u v) Rect.edges (fun i => .inl i.1)
    (fun a => n + if a = u then (n : ℝ) ^ 2 else 0) (fun _ => 0)
    ?_ ?_ ?_ t s ht hs hS).trans_eq ?_
  · intro C _ i hi
    simp only [rectVerts, inl_mem_disjSum, mem_star_inl, and_true]
    exact (Rect.mem_edges.mp hi).1
  · rintro (a | b)
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simp only [Sum.elim_inr, le_refl]
  · rintro C hC ⟨a, b⟩ hj
    simp only [oneEndRow, mem_filter, mem_univ, true_and] at hC
    have hb : b ≠ v := fun h => hC.2 (h ▸ (Rect.mem_edges.mp hj).2)
    simp only [Sum.elim_inl]
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have h0 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases ha : a = u
    · rw [ha, card_oneEndRow_mem_row_fin u hb]
      simp only [ite_true, Nat.cast_mul]
      nlinarith
    · rw [card_oneEndRow_mem_other_fin ha hb]
      simp only [ha, ite_false, add_zero]
      exact hn2
  · simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
    ring

/-- **Charging for `𝓑_v`**, the transpose of `charge_oneEndRow`: every edge goes to the star at
its column. -/
private lemma charge_oneEndCol (u v : Fin n) (t : Rect (Fin n) (Fin n) → Fin n × Fin n → ℝ)
    (s : Vert n → Fin n × Fin n → ℝ) {K : ℝ} (ht : ∀ C i w, w ∈ rectVerts C → t C i ≤ s w i)
    (hs : ∀ w i, 0 ≤ s w i) (hS : ∀ w, ∑ i ∈ star w, s w i ≤ K) :
    ∑ x ∈ (oneEndCol u v).sigma Rect.edges, t x.1 x.2 ≤ 2 * (n : ℝ) ^ 2 * K := by
  refine (charge (oneEndCol u v) Rect.edges (fun i => .inr i.2) (fun _ => 0)
    (fun b => n + if b = v then (n : ℝ) ^ 2 else 0)
    ?_ ?_ ?_ t s ht hs hS).trans_eq ?_
  · intro C _ i hi
    simp only [rectVerts, inr_mem_disjSum, mem_star_inr, and_true]
    exact (Rect.mem_edges.mp hi).2
  · rintro (a | b)
    · simp only [Sum.elim_inl, le_refl]
    · simp only [Sum.elim_inr]
      split_ifs <;> positivity
  · rintro C hC ⟨a, b⟩ hj
    simp only [oneEndCol, mem_filter, mem_univ, true_and] at hC
    have ha : a ≠ u := fun h => hC.2 (h ▸ (Rect.mem_edges.mp hj).1)
    simp only [Sum.elim_inr]
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have h0 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases hb : b = v
    · rw [hb, card_oneEndCol_mem_col v ha, Fintype.card_fin]
      simp only [ite_true, Nat.cast_mul]
      nlinarith
    · rw [card_oneEndCol_mem_other ha hb, Fintype.card_fin]
      simp only [hb, ite_false, add_zero]
      exact hn2
  · simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
    ring

/-! ## Counting the summands -/

/-- `𝒜` has at most `3n²` index pairs `(C, i)` with `i ∈ C ∖ {e}`. -/
private lemma card_through_pairs (e : Fin n × Fin n) :
    (#((rectThrough e).sigma fun C => C.edges.erase e) : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
  have h3 : #((rectThrough e).sigma fun C => C.edges.erase e) = 3 * #(rectThrough e) := by
    rw [card_sigma, sum_congr rfl (g := fun _ => 3) fun C hC => by
        rw [card_erase_of_mem (mem_rectThrough.mp hC), Rect.card_edges],
      sum_const, smul_eq_mul, mul_comm]
  rw [h3, Nat.cast_mul, Nat.cast_ofNat]
  linarith [card_rectThrough_le e]

/-- A family of rectangles with at most `n³/2` members has at most `2n³` index pairs. -/
private lemma card_pairs_le {S : Finset (Rect (Fin n) (Fin n))} (hS : (#S : ℝ) ≤ (n : ℝ) ^ 3 / 2) :
    (#(S.sigma Rect.edges) : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
  have h4 : #(S.sigma Rect.edges) = 4 * #S := by
    rw [card_sigma, sum_congr rfl fun C _ => Rect.card_edges C, sum_const, smul_eq_mul,
      mul_comm]
  rw [h4, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-! ## Moving the differences -/

/-- **(move) summed over index pairs.** If `∑ ‖F_C Dᵢ f‖² ≤ M` over a set `P` of pairs `(C, i)`
with at most `N` elements, then `∑ ‖Dᵢ F_C f‖² ≤ 4M + N(p/R‖f‖² + (64p²(4n)²b/R²)‖f‖∞²)`. -/
private lemma sum_move_le (h1 : 1 ≤ (n : ℝ) * q.p) (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (hR : 1 ≤ R)
    (f : JVec (negDist n q).Supp A) (P : Finset (Σ _ : Rect (Fin n) (Fin n), Fin n × Fin n))
    {M N : ℝ}
    (hM : ∑ x ∈ P, jNormSq (rectAvg n q R x.1 * ((negDist n q).condDiff x.2 * f)) ≤ M)
    (hN : (#P : ℝ) ≤ N) :
    ∑ x ∈ P, jNormSq ((negDist n q).condDiff x.2 * (rectAvg n q R x.1 * f))
      ≤ 4 * M + N * (q.p / R * jNormSq f
        + 64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b / R ^ 2 * (negDist n q).infNormSq f) := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hp := q.pos.le
  have hR0 : 0 < R := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = q.p / R * jNormSq f
      + 64 * q.p ^ 2 * (4 * (n : ℝ)) ^ 2 * b / R ^ 2 * (negDist n q).infNormSq f :=
    ⟨_, rfl⟩
  have hc : 0 ≤ c := by
    rw [hcdef]
    have := jNormSq_nonneg f
    have := (negDist n q).infNormSq_nonneg f
    positivity
  rw [← hcdef]
  calc _ ≤ ∑ x ∈ P, (4 * jNormSq (rectAvg n q R x.1 * ((negDist n q).condDiff x.2 * f)) + c) :=
        sum_le_sum fun x _ => by
          have := rectAvg_move h1 h2 hb x.1 x.2 hR f
          linarith
    _ = 4 * ∑ x ∈ P, jNormSq (rectAvg n q R x.1 * ((negDist n q).condDiff x.2 * f))
          + #P * c := by
        rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 4 * M + N * c := by gcongr

/-! ## The lemma -/

/-- **Lemma (Rectangle multiplicities), (sa).** Assume `np ≥ 1`, `1000n²p³ ≤ 1` and
`μ(max_w deg_x(w) > D) ≤ b`. For every edge `e`, every `R ≥ 1` and every joint vector `f` on a
finite workspace,
`∑_{C∈𝒜} ∑_{i∈C∖{e}} ‖Dᵢ F_C f‖² ≤ (36nR + 3n²p/R)‖f‖² + (12n²b + 3072n⁴p²b/R²)‖f‖∞²`. -/
theorem rectangle_sums_through (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (e : Fin n × Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough e, ∑ i ∈ C.edges.erase e,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (36 * n * R + 3 * (n : ℝ) ^ 2 * q.p / R) * jNormSq f
        + (12 * (n : ℝ) ^ 2 * b + 3072 * (n : ℝ) ^ 4 * q.p ^ 2 * b / R ^ 2)
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  obtain ⟨u, v⟩ := e
  rw [sum_sigma']
  refine (sum_move_le h1 h2 hb hR f _
    (charge_through u v (fun C i => jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f)))
      (fun w i => (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R w * ((negDist n q).condDiff i * f))).re)
      (fun C i _ hw => jNormSq_rectAvg_condDiff_le hR0 C hw i f)
      (fun w _ => jInner_starAvg_nonneg hR0 w _)
      (fun w => starAvg_block h1 h2 hb w hR0 f))
    (card_through_pairs (u, v))).trans_eq ?_
  ring

/-- **Lemma (Rectangle multiplicities), (sb) for `𝓑_u`.** Under the same hypotheses, for all
`u`, `v`, every `R ≥ 1` and every joint vector `f` on a finite workspace,
`∑_{C∈𝓑_u} ∑_{i∈C} ‖Dᵢ F_C f‖² ≤ (24n²R + 2n³p/R)‖f‖² + (8n³b + 2048n⁵p²b/R²)‖f‖∞²`. -/
theorem rectangle_sums_oneEndRow (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (u v : Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, ∑ i ∈ C.edges,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (24 * (n : ℝ) ^ 2 * R + 2 * (n : ℝ) ^ 3 * q.p / R) * jNormSq f
        + (8 * (n : ℝ) ^ 3 * b + 2048 * (n : ℝ) ^ 5 * q.p ^ 2 * b / R ^ 2)
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  rw [sum_sigma']
  refine (sum_move_le h1 h2 hb hR f _
    (charge_oneEndRow u v
      (fun C i => jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f)))
      (fun w i => (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R w * ((negDist n q).condDiff i * f))).re)
      (fun C i _ hw => jNormSq_rectAvg_condDiff_le hR0 C hw i f)
      (fun w _ => jInner_starAvg_nonneg hR0 w _)
      (fun w => starAvg_block h1 h2 hb w hR0 f))
    (card_pairs_le (card_oneEndRow_le u v))).trans_eq ?_
  ring

/-- **Lemma (Rectangle multiplicities), (sb) for `𝓑_v`.** Under the same hypotheses, for all
`u`, `v`, every `R ≥ 1` and every joint vector `f` on a finite workspace,
`∑_{C∈𝓑_v} ∑_{i∈C} ‖Dᵢ F_C f‖² ≤ (24n²R + 2n³p/R)‖f‖² + (8n³b + 2048n⁵p²b/R²)‖f‖∞²`. -/
theorem rectangle_sums_oneEndCol (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (u v : Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, ∑ i ∈ C.edges,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (24 * (n : ℝ) ^ 2 * R + 2 * (n : ℝ) ^ 3 * q.p / R) * jNormSq f
        + (8 * (n : ℝ) ^ 3 * b + 2048 * (n : ℝ) ^ 5 * q.p ^ 2 * b / R ^ 2)
          * (negDist n q).infNormSq f := by
  have hR0 : 0 < R := by linarith
  rw [sum_sigma']
  refine (sum_move_le h1 h2 hb hR f _
    (charge_oneEndCol u v
      (fun C i => jNormSq (rectAvg n q R C * ((negDist n q).condDiff i * f)))
      (fun w i => (jInner ((negDist n q).condDiff i * f)
        (starAvg n q R w * ((negDist n q).condDiff i * f))).re)
      (fun C i _ hw => jNormSq_rectAvg_condDiff_le hR0 C hw i f)
      (fun w _ => jInner_starAvg_nonneg hR0 w _)
      (fun w => starAvg_block h1 h2 hb w hR0 f))
    (card_pairs_le (card_oneEndCol_le u v))).trans_eq ?_
  ring

/-! ### The paper's form

With `p ≤ 1/2` and `R ≥ 1`, the exceptional terms are at most `780n⁴b` and `520n⁵b`. -/

/-- `n^k ≤ n^l` for `0 < k ≤ l` and a natural number `n`. -/
private lemma pow_le_pow_of_nat {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    (n : ℝ) ^ k ≤ (n : ℝ) ^ l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (Nat.pos_iff_ne_zero.mp hk), zero_pow (by omega : l ≠ 0)]
  · exact pow_le_pow_right₀ (by exact_mod_cast hn) hkl

/-- `p²/R² ≤ 1/4`. -/
private lemma p_sq_div_le (hR : 1 ≤ R) : q.p ^ 2 / R ^ 2 ≤ 1 / 4 := by
  have hp := q.pos
  have hp2 : q.p ^ 2 ≤ 1 / 4 := by nlinarith [q.le_half]
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  calc q.p ^ 2 / R ^ 2 ≤ q.p ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) one_pos hR2
    _ ≤ 1 / 4 := by rw [div_one]; exact hp2

/-- The exceptional term of (sa): `(12n²b + 3072n⁴p²b/R²)‖f‖∞² ≤ 780n⁴b‖f‖∞²`. -/
private lemma exc_A_le {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    (12 * (n : ℝ) ^ 2 * b + 3072 * (n : ℝ) ^ 4 * q.p ^ 2 * b / R ^ 2)
        * (negDist n q).infNormSq f
      ≤ 780 * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hX : 3072 * (n : ℝ) ^ 4 * q.p ^ 2 * b / R ^ 2 ≤ 768 * (n : ℝ) ^ 4 * b := by
    have := mul_le_mul_of_nonneg_left (p_sq_div_le (q := q) hR)
      (by positivity : (0 : ℝ) ≤ 3072 * (n : ℝ) ^ 4 * b)
    calc 3072 * (n : ℝ) ^ 4 * q.p ^ 2 * b / R ^ 2
        = 3072 * (n : ℝ) ^ 4 * b * (q.p ^ 2 / R ^ 2) := by ring
      _ ≤ 3072 * (n : ℝ) ^ 4 * b * (1 / 4) := this
      _ = 768 * (n : ℝ) ^ 4 * b := by ring
  have hY : 12 * (n : ℝ) ^ 2 * b ≤ 12 * (n : ℝ) ^ 4 * b := by
    have := pow_le_pow_of_nat (n := n) (by norm_num : 0 < 2) (by norm_num : 2 ≤ 4)
    nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) ((negDist n q).infNormSq_nonneg f)

/-- The exceptional term of (sb): `(8n³b + 2048n⁵p²b/R²)‖f‖∞² ≤ 520n⁵b‖f‖∞²`. -/
private lemma exc_B_le {b : ℝ} (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    (8 * (n : ℝ) ^ 3 * b + 2048 * (n : ℝ) ^ 5 * q.p ^ 2 * b / R ^ 2)
        * (negDist n q).infNormSq f
      ≤ 520 * (n : ℝ) ^ 5 * b * (negDist n q).infNormSq f := by
  have hb0 : 0 ≤ b := ((negDist n q).probOf_nonneg _).trans hb
  have hX : 2048 * (n : ℝ) ^ 5 * q.p ^ 2 * b / R ^ 2 ≤ 512 * (n : ℝ) ^ 5 * b := by
    have := mul_le_mul_of_nonneg_left (p_sq_div_le (q := q) hR)
      (by positivity : (0 : ℝ) ≤ 2048 * (n : ℝ) ^ 5 * b)
    calc 2048 * (n : ℝ) ^ 5 * q.p ^ 2 * b / R ^ 2
        = 2048 * (n : ℝ) ^ 5 * b * (q.p ^ 2 / R ^ 2) := by ring
      _ ≤ 2048 * (n : ℝ) ^ 5 * b * (1 / 4) := this
      _ = 512 * (n : ℝ) ^ 5 * b := by ring
  have hY : 8 * (n : ℝ) ^ 3 * b ≤ 8 * (n : ℝ) ^ 5 * b := by
    have := pow_le_pow_of_nat (n := n) (by norm_num : 0 < 3) (by norm_num : 3 ≤ 5)
    nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) ((negDist n q).infNormSq_nonneg f)

/-- **(sa) in the paper's form**:
`∑_{C∈𝒜} ∑_{i∈C∖{e}} ‖Dᵢ F_C f‖² ≤ (36nR + 3n²p/R)‖f‖² + 780n⁴b‖f‖∞²`. -/
theorem rectangle_sums_through_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (e : Fin n × Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough e, ∑ i ∈ C.edges.erase e,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (36 * n * R + 3 * (n : ℝ) ^ 2 * q.p / R) * jNormSq f
        + 780 * (n : ℝ) ^ 4 * b * (negDist n q).infNormSq f := by
  refine (rectangle_sums_through h1 h2 hb e hR f).trans (add_le_add le_rfl ?_)
  exact exc_A_le hb hR f

/-- **(sb) in the paper's form**, for `𝓑_u`:
`∑_{C∈𝓑_u} ∑_{i∈C} ‖Dᵢ F_C f‖² ≤ (24n²R + 2n³p/R)‖f‖² + 520n⁵b‖f‖∞²`. -/
theorem rectangle_sums_oneEndRow_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (u v : Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndRow u v, ∑ i ∈ C.edges,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (24 * (n : ℝ) ^ 2 * R + 2 * (n : ℝ) ^ 3 * q.p / R) * jNormSq f
        + 520 * (n : ℝ) ^ 5 * b * (negDist n q).infNormSq f := by
  refine (rectangle_sums_oneEndRow h1 h2 hb u v hR f).trans (add_le_add le_rfl ?_)
  exact exc_B_le hb hR f

/-- **(sb) in the paper's form**, for `𝓑_v`:
`∑_{C∈𝓑_v} ∑_{i∈C} ‖Dᵢ F_C f‖² ≤ (24n²R + 2n³p/R)‖f‖² + 520n⁵b‖f‖∞²`. -/
theorem rectangle_sums_oneEndCol_le (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1) {b : ℝ}
    (hb : (negDist n q).probOf (fun x => dThr n q < maxDegIn x) ≤ b) (u v : Fin n)
    (hR : 1 ≤ R) (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ oneEndCol u v, ∑ i ∈ C.edges,
        jNormSq ((negDist n q).condDiff i * (rectAvg n q R C * f))
      ≤ (24 * (n : ℝ) ^ 2 * R + 2 * (n : ℝ) ^ 3 * q.p / R) * jNormSq f
        + 520 * (n : ℝ) ^ 5 * b * (negDist n q).infNormSq f := by
  refine (rectangle_sums_oneEndCol h1 h2 hb u v hR f).trans (add_le_add le_rfl ?_)
  exact exc_B_le hb hR f

/-! ## The resolvent identity -/

private lemma readPhase_eq_phaseOp (e : Fin n × Fin n) :
    readPhase (fun x : (negDist n q).Supp => x.1) e = (negDist n q).phaseOp e :=
  rfl

/-- **(res)**: `[Q_e, F_C] = (h_C(e)/R) F_C K_e F_C` with `K_e = [D_e, Q_e]`
(`FinDist.recordComm`), for `R > 0`. -/
theorem rectAvg_phase_comm (hR : 0 < R) (C : Rect (Fin n) (Fin n)) (e : Fin n × Fin n) :
    readPhase (fun x : (negDist n q).Supp => x.1) e * rectAvg n q R C
        - rectAvg n q R C * readPhase (fun x : (negDist n q).Supp => x.1) e
      = ((hC C e / R : ℝ) : ℂ) •
          (rectAvg n q R C * (negDist n q).recordComm e * rectAvg n q R C) := by
  rw [readPhase_eq_phaseOp, rectAvg, rectOp]
  exact (negDist n q).phaseOp_comm_resolvent hR (hC_nonneg C) e

end QuantumQueryProblems.FourCycle
