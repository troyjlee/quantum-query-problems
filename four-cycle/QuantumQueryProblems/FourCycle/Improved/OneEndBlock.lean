import QuantumQueryProblems.FourCycle.Improved.QuerySplit
import QuantumQueryProblems.FourCycle.Improved.OneEnd

/-!
# The one-endpoint block bounds (manuscript §8, the classes `𝓑_u` and `𝓑_v`)

For a rectangle `C` meeting exactly one endpoint of the queried slot `e = (u, v)` — say
`C ∈ 𝓑_u`, so `C` contains the row `u` but avoids the column `v` — the queried slot is not an
edge of `C`, and the local discrepancy vanishes (`phaseComm_elevenMap_of_not_mem`): the
per-block discrepancy is purely the image part,

  `g_C = T_C q_C`  with `q_C = [Q_e, F_C] f` the query error.

Lemma (c) of `Orient.lean` then bounds `‖g_C‖²` by `r_C ≤ 17` times `‖q_C‖²`, the four first
differences `‖D_x q_C‖²` over the slots of `C`, and the six second differences at the chosen
orientations of the pairs of slots — exactly the orientations recorded by the eight
one-endpoint families of `OneEnd.lean` (`T1`–`T4` for `𝓑_u`, `T5`–`T8` for `𝓑_v`):

  `‖g_C‖² ≤ 1105 ‖q_C‖² + (1105/p)(‖Dᵢq‖² + ‖Dⱼq‖² + ‖D_kq‖² + ‖D_lq‖²)`
    `+ (221/2p²)(‖DⱼDᵢq‖² + ‖D_lD_kq‖² + ‖D_kDᵢq‖² + ‖D_lDⱼq‖² + ‖D_lDᵢq‖² + ‖D_kDⱼq‖²)`,

where for the row anchor `C = oeC1 hn u r i j` the four slots are `i`, `j`, `k = (r, i.2)`
and `l = (r, j.2)`, and for the column anchor `C = oeC5 hn v w i j` they are `i`, `j`,
`k = (i.1, w)` and `l = (j.1, w)`. The constants are `65 · 17`, `65 · 17 / p` and
`(13/2) · 17 / p²`.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## Private helpers -/

/-- **Pair disequality from the first components.** -/
private lemma mk_ne_mk_left {α : Type} {a b c d : α} (h : a ≠ b) : (a, c) ≠ (b, d) := by
  intro he
  simp only [Prod.mk.injEq] at he
  exact h he.1

/-- **Pair disequality from the second components.** -/
private lemma mk_ne_mk_right {α : Type} {a b c d : α} (h : c ≠ d) : (a, c) ≠ (b, d) := by
  intro he
  simp only [Prod.mk.injEq] at he
  exact h he.2

/-- **Four-element orientation cover.** Every ordered pair of distinct elements of
`{i, j, k, l}` has one of its two orientations in any set `P` containing the six pairs
`(i, j)`, `(k, l)`, `(i, k)`, `(j, l)`, `(i, l)` and `(j, k)`. -/
private lemma cover_six {α : Type} [DecidableEq α] (i j k l : α)
    (P : Finset (α × α)) (hij : (i, j) ∈ P) (hkl : (k, l) ∈ P) (hik : (i, k) ∈ P)
    (hjl : (j, l) ∈ P) (hil : (i, l) ∈ P) (hjk : (j, k) ∈ P)
    {p : α × α} (h1 : p.1 ∈ ({i, j, k, l} : Finset α))
    (h2 : p.2 ∈ ({i, j, k, l} : Finset α)) (hne : p.1 ≠ p.2) :
    p ∈ P ∨ (p.2, p.1) ∈ P := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have memL : ∀ x y : α, (x, y) ∈ P → p.1 = x → p.2 = y → p ∈ P ∨ (p.2, p.1) ∈ P := by
    intro x y hxy ex ey
    left
    have h : p = (x, y) := Prod.ext ex ey
    rw [h]
    exact hxy
  have memR : ∀ x y : α, (y, x) ∈ P → p.1 = x → p.2 = y → p ∈ P ∨ (p.2, p.1) ∈ P := by
    intro x y hyx ex ey
    right
    have h : (p.2, p.1) = (y, x) := Prod.ext ey ex
    rw [h]
    exact hyx
  rcases h1 with e1 | e1 | e1 | e1
  · rcases h2 with e2 | e2 | e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact memL _ _ hij e1 e2
    · exact memL _ _ hik e1 e2
    · exact memL _ _ hil e1 e2
  · rcases h2 with e2 | e2 | e2 | e2
    · exact memR _ _ hij e1 e2
    · exact absurd (e1.trans e2.symm) hne
    · exact memL _ _ hjk e1 e2
    · exact memL _ _ hjl e1 e2
  · rcases h2 with e2 | e2 | e2 | e2
    · exact memR _ _ hik e1 e2
    · exact memR _ _ hjk e1 e2
    · exact absurd (e1.trans e2.symm) hne
    · exact memL _ _ hkl e1 e2
  · rcases h2 with e2 | e2 | e2 | e2
    · exact memR _ _ hil e1 e2
    · exact memR _ _ hjl e1 e2
    · exact memR _ _ hkl e1 e2
    · exact absurd (e1.trans e2.symm) hne

/-- **Scalar assembly for the one-endpoint block bound** (abstract reals, to keep the
arithmetic away from the large vector terms): with `Y ≤ 65 (r Q + (r/p) W) + (13/2)(r/p²) Z)`,
`r ≤ 17` and nonnegative atoms, `Y ≤ 1105 Q + (1105/p) W + (221/2p²) Z`. -/
private lemma oe_scalars {p r Y Q W Z : ℝ} (hp : 0 < p) (hr : r ≤ 17)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hc : Y ≤ 65 * (r * Q + r / p * W) + 13 / 2 * (r / p ^ 2) * Z) :
    Y ≤ 1105 * Q + 1105 / p * W + 221 / 2 / p ^ 2 * Z := by
  have hp2 : 0 < p ^ 2 := by nlinarith [hp]
  have hdivW : r / p ≤ 17 / p := by
    rw [div_le_div_iff₀ hp hp]
    exact mul_le_mul_of_nonneg_right hr hp.le
  have hdivZ : r / p ^ 2 ≤ 17 / p ^ 2 := by
    rw [div_le_div_iff₀ hp2 hp2]
    exact mul_le_mul_of_nonneg_right hr hp2.le
  have hinner : r * Q + r / p * W ≤ 17 * Q + 17 / p * W :=
    add_le_add (mul_le_mul_of_nonneg_right hr hQ) (mul_le_mul_of_nonneg_right hdivW hW)
  have hZ' : 13 / 2 * (r / p ^ 2) ≤ 13 / 2 * (17 / p ^ 2) :=
    mul_le_mul_of_nonneg_left hdivZ (by norm_num)
  have hstep : 65 * (r * Q + r / p * W) + 13 / 2 * (r / p ^ 2) * Z
      ≤ 65 * (17 * Q + 17 / p * W) + 13 / 2 * (17 / p ^ 2) * Z :=
    add_le_add (mul_le_mul_of_nonneg_left hinner (by norm_num))
      (mul_le_mul_of_nonneg_right hZ' hZ)
  calc Y ≤ 65 * (r * Q + r / p * W) + 13 / 2 * (r / p ^ 2) * Z := hc
    _ ≤ 65 * (17 * Q + 17 / p * W) + 13 / 2 * (17 / p ^ 2) * Z := hstep
    _ = 1105 * Q + 1105 / p * W + 221 / 2 / p ^ 2 * Z := by ring

/-! ## The row anchor (`𝓑_u`) -/

set_option maxHeartbeats 4000000 in
-- large explicit insert chains and set-abstraction in the covers
/-- **The one-endpoint block bound for the row class** (manuscript §8, the per-block step for
`𝓑_u`). For `C = oeC1 hn u r i j` — the rectangle of rows `{u, r}` and columns `{i.2, j.2}`
containing the row `u` and avoiding the column `v` of the queried slot `e = (u, v)` — with
`i ∈ oeB1 u v`, `j ∈ oeS1 u v i`, `r ≠ u` and fourth slots `k = (r, i.2)`, `l = (r, j.2)`,
the per-block discrepancy `g_C` obeys

  `‖g_C‖² ≤ 1105 ‖q_C‖² + (1105/p)(‖Dᵢq_C‖² + ‖Dⱼq_C‖²) + (1105/p)(‖D_kq_C‖² + ‖D_lq_C‖²)`
    `+ (221/2p²)(‖DⱼDᵢq_C‖² + ‖D_lD_kq_C‖² + ‖D_kDᵢq_C‖² + ‖D_lDⱼq_C‖²`
      `+ ‖D_lDᵢq_C‖² + ‖D_kDⱼq_C‖²)`,

where `q_C = [Q_e, F_C] f` is the query error. The six recorded pairs are exactly the pairs
of the templates `T1`–`T4` of `OneEnd.lean` at `C` (first slots of `T1`/`T2`, resp. the
diagonal pairs of `T3`/`T4`). Route: the split identity `phaseComm_elevenMap_rectAvg_mul`,
the vanishing of the local part (`e ∉ C.edges`, `phaseComm_elevenMap_of_not_mem`), and
Lemma (c) of `Orient.lean` over the full six-pair orientation cover, with `r_C ≤ 17`. -/
theorem oneEndRowBlock_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {u v r : Fin n} (hr : r ≠ u) {i j : Fin n × Fin n}
    (hi : i ∈ oeB1 u v) (hj : j ∈ oeS1 u v i)
    {R : ℝ} (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q (oeC1 hn u r i j)).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q (oeC1 hn u r i j) * rectAvg n q R (oeC1 hn u r i j)) (u, v) * f)
      ≤ 1105 * jNormSq (queryErr n q R (oeC1 hn u r i j) (u, v) f)
        + 1105 / q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R (oeC1 hn u r i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff j
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + 1105 / q.p * (jNormSq ((negDist n q).condDiff (r, i.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff (r, j.2)
              * queryErr n q R (oeC1 hn u r i j) (u, v) f))
        + 221 / 2 / q.p ^ 2 *
            (jNormSq ((negDist n q).condDiff j
                * ((negDist n q).condDiff i
                  * queryErr n q R (oeC1 hn u r i j) (u, v) f))
              + (jNormSq ((negDist n q).condDiff (r, j.2)
                  * ((negDist n q).condDiff (r, i.2)
                    * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                + (jNormSq ((negDist n q).condDiff (r, i.2)
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                  + (jNormSq ((negDist n q).condDiff (r, j.2)
                      * ((negDist n q).condDiff j
                        * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                    + (jNormSq ((negDist n q).condDiff (r, j.2)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC1 hn u r i j) (u, v) f))
                      + jNormSq ((negDist n q).condDiff (r, i.2)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC1 hn u r i j) (u, v) f))))))) := by
  classical
  set C := oeC1 hn u r i j with hCdef
  set k := (r, i.2) with hkdef
  set l := (r, j.2) with hlddef
  obtain ⟨hne_ij, hne_ik, hne_il, hne_jk, hne_jl, hne_kl, -, -, -, -⟩ :=
    oeC1_slots_ne hr hi hj
  rw [← hkdef] at hne_ik hne_jk
  rw [← hlddef] at hne_il hne_jl
  rw [← hkdef, ← hlddef] at hne_kl
  have hr17 : rC n q C ≤ 17 := rC_le n q C h1 h2
  have hedges : C.edges = insert i (insert j (insert k {l})) := by
    rw [hCdef, edges_oeC1 hn hr hi hj, ← hkdef, ← hlddef]
  have hiE : i ∈ C.edges := by rw [hedges]; simp
  have hjE : j ∈ C.edges := by rw [hedges]; simp
  have hkE : k ∈ C.edges := by rw [hedges]; simp
  have hlE : l ∈ C.edges := by rw [hedges]; simp
  -- the local part vanishes: `e = (u, v)` is not an edge of `C`
  have hneC : (u, v) ∉ C.edges := notMem_edges_oeC1 hn hr hi hj
  rw [phaseComm_elevenMap_rectAvg_mul C R (u, v) f,
    phaseComm_elevenMap_of_not_mem n q C hneC, Matrix.zero_mul, zero_add]
  set hQr := queryErr n q R C (u, v) f
  -- the six-pair orientation cover of the four slots
  have hPsub : (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
      (insert (i, l) {(j, k)}))))) ⊆ C.edges.offDiag := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hjE, hne_ij⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hkE, hlE, hne_kl⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hkE, hne_ik⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hjE, hlE, hne_jl⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hlE, hne_il⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hjE, hkE, hne_jk⟩
  have hcover : ∀ p ∈ C.edges.offDiag,
      p ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
          (insert (i, l) {(j, k)} :
            Finset ((Fin n × Fin n) × (Fin n × Fin n)))))))
        ∨ (p.2, p.1) ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
          (insert (i, l) {(j, k)} :
            Finset ((Fin n × Fin n) × (Fin n × Fin n))))))) := by
    intro p hp
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_offDiag.mp hp
    rw [hedges] at hm1 hm2
    exact cover_six i j k l
      (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l) (insert (i, l) {(j, k)})))))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hm1 hm2 hm3
  have hc := jNormSq_elevenMap_mul_cover_le n q C hQr hPsub hcover
  -- the four first differences
  have hWsum : ∑ x ∈ C.edges, jNormSq ((negDist n q).condDiff x * hQr)
      = jNormSq ((negDist n q).condDiff i * hQr)
        + (jNormSq ((negDist n q).condDiff j * hQr)
          + (jNormSq ((negDist n q).condDiff k * hQr)
            + jNormSq ((negDist n q).condDiff l * hQr))) := by
    rw [hedges, Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hne_ij h
        · exact hne_ik h
        · exact hne_il h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hne_jk h
        · exact hne_jl h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton] at hmem
        exact hne_kl hmem),
      Finset.sum_singleton]
  -- the six second differences
  have hZsum : ∑ p ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
        (insert (i, l) {(j, k)}))))),
        jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * hQr))
      = jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
        + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff k * hQr))
          + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
            + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff j * hQr))
              + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff i * hQr))
                + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))))) := by
    rw [Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h
        · exact mk_ne_mk_left hne_ik h
        · exact mk_ne_mk_right hne_jk h
        · exact mk_ne_mk_left hne_ij h
        · exact mk_ne_mk_right hne_jl h
        · exact mk_ne_mk_left hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact mk_ne_mk_left (Ne.symm hne_ik) h
        · exact mk_ne_mk_left (Ne.symm hne_jk) h
        · exact mk_ne_mk_left (Ne.symm hne_ik) h
        · exact mk_ne_mk_left (Ne.symm hne_jk) h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact mk_ne_mk_left hne_ij h
        · exact mk_ne_mk_right hne_kl h
        · exact mk_ne_mk_left hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact mk_ne_mk_left (Ne.symm hne_ij) h
        · exact mk_ne_mk_right (Ne.symm hne_kl) h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton] at hmem
        exact mk_ne_mk_left hne_ij hmem),
      Finset.sum_singleton]
  rw [hWsum, hZsum] at hc
  have hWnn : 0 ≤ jNormSq ((negDist n q).condDiff i * hQr)
      + (jNormSq ((negDist n q).condDiff j * hQr)
        + (jNormSq ((negDist n q).condDiff k * hQr)
          + jNormSq ((negDist n q).condDiff l * hQr))) :=
    add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
      (add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)))
  have hZnn : 0 ≤ jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
      + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff k * hQr))
        + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
          + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff j * hQr))
            + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff i * hQr))
              + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))))) :=
    add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
      (add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
        (add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)))))
  exact (oe_scalars q.pos hr17 (jNormSq_nonneg hQr) hWnn hZnn hc).trans
    (le_of_eq (by ring))

/-! ## The column anchor (`𝓑_v`) -/

set_option maxHeartbeats 4000000 in
-- large explicit insert chains and set-abstraction in the covers
/-- **The one-endpoint block bound for the column class** (manuscript §8, the per-block step
for `𝓑_v`): the transpose of `oneEndRowBlock_le`. For `C = oeC5 hn v w i j` — the rectangle
of rows `{i.1, j.1}` and columns `{v, w}` containing the column `v` and avoiding the row `u`
of the queried slot `e = (u, v)` — with `i ∈ oeB5 u v`, `j ∈ oeS5 u v i`, `w ≠ v` and fourth
slots `k = (i.1, w)`, `l = (j.1, w)`, the per-block discrepancy `g_C` obeys the same bound
with the six recorded pairs of the templates `T5`–`T8` of `OneEnd.lean`. -/
theorem oneEndColBlock_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {u v w : Fin n} (hw : w ≠ v) {i j : Fin n × Fin n}
    (hi : i ∈ oeB5 u v) (hj : j ∈ oeS5 u v i)
    {R : ℝ} (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q (oeC5 hn v w i j)).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q (oeC5 hn v w i j) * rectAvg n q R (oeC5 hn v w i j)) (u, v) * f)
      ≤ 1105 * jNormSq (queryErr n q R (oeC5 hn v w i j) (u, v) f)
        + 1105 / q.p * (jNormSq ((negDist n q).condDiff i
              * queryErr n q R (oeC5 hn v w i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff j
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
        + 1105 / q.p * (jNormSq ((negDist n q).condDiff (i.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff (j.1, w)
              * queryErr n q R (oeC5 hn v w i j) (u, v) f))
        + 221 / 2 / q.p ^ 2 *
            (jNormSq ((negDist n q).condDiff j
                * ((negDist n q).condDiff i
                  * queryErr n q R (oeC5 hn v w i j) (u, v) f))
              + (jNormSq ((negDist n q).condDiff (j.1, w)
                  * ((negDist n q).condDiff (i.1, w)
                    * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                + (jNormSq ((negDist n q).condDiff (i.1, w)
                    * ((negDist n q).condDiff i
                      * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                  + (jNormSq ((negDist n q).condDiff (j.1, w)
                      * ((negDist n q).condDiff j
                        * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                    + (jNormSq ((negDist n q).condDiff (j.1, w)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (oeC5 hn v w i j) (u, v) f))
                      + jNormSq ((negDist n q).condDiff (i.1, w)
                          * ((negDist n q).condDiff j
                            * queryErr n q R (oeC5 hn v w i j) (u, v) f))))))) := by
  classical
  set C := oeC5 hn v w i j with hCdef
  set k := (i.1, w) with hkdef
  set l := (j.1, w) with hlddef
  obtain ⟨hne_ij, hne_ik, hne_il, hne_jk, hne_jl, hne_kl, -, -, -, -⟩ :=
    oeC5_slots_ne hw hi hj
  rw [← hkdef] at hne_ik hne_jk
  rw [← hlddef] at hne_il hne_jl
  rw [← hkdef, ← hlddef] at hne_kl
  have hr17 : rC n q C ≤ 17 := rC_le n q C h1 h2
  have hedges : C.edges = insert i (insert j (insert k {l})) := by
    rw [hCdef, edges_oeC5 hn hw hi hj, ← hkdef, ← hlddef]
  have hiE : i ∈ C.edges := by rw [hedges]; simp
  have hjE : j ∈ C.edges := by rw [hedges]; simp
  have hkE : k ∈ C.edges := by rw [hedges]; simp
  have hlE : l ∈ C.edges := by rw [hedges]; simp
  -- the local part vanishes: `e = (u, v)` is not an edge of `C`
  have hneC : (u, v) ∉ C.edges := notMem_edges_oeC5 hn hw hi hj
  rw [phaseComm_elevenMap_rectAvg_mul C R (u, v) f,
    phaseComm_elevenMap_of_not_mem n q C hneC, Matrix.zero_mul, zero_add]
  set hQr := queryErr n q R C (u, v) f
  -- the six-pair orientation cover of the four slots
  have hPsub : (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
      (insert (i, l) {(j, k)}))))) ⊆ C.edges.offDiag := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hjE, hne_ij⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hkE, hlE, hne_kl⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hkE, hne_ik⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hjE, hlE, hne_jl⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hiE, hlE, hne_il⟩
    · subst hp
      exact Finset.mem_offDiag.mpr ⟨hjE, hkE, hne_jk⟩
  have hcover : ∀ p ∈ C.edges.offDiag,
      p ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
          (insert (i, l) {(j, k)} :
            Finset ((Fin n × Fin n) × (Fin n × Fin n)))))))
        ∨ (p.2, p.1) ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
          (insert (i, l) {(j, k)} :
            Finset ((Fin n × Fin n) × (Fin n × Fin n))))))) := by
    intro p hp
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_offDiag.mp hp
    rw [hedges] at hm1 hm2
    exact cover_six i j k l
      (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l) (insert (i, l) {(j, k)})))))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hm1 hm2 hm3
  have hc := jNormSq_elevenMap_mul_cover_le n q C hQr hPsub hcover
  -- the four first differences
  have hWsum : ∑ x ∈ C.edges, jNormSq ((negDist n q).condDiff x * hQr)
      = jNormSq ((negDist n q).condDiff i * hQr)
        + (jNormSq ((negDist n q).condDiff j * hQr)
          + (jNormSq ((negDist n q).condDiff k * hQr)
            + jNormSq ((negDist n q).condDiff l * hQr))) := by
    rw [hedges, Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hne_ij h
        · exact hne_ik h
        · exact hne_il h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hne_jk h
        · exact hne_jl h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton] at hmem
        exact hne_kl hmem),
      Finset.sum_singleton]
  -- the six second differences
  have hZsum : ∑ p ∈ (insert (i, j) (insert (k, l) (insert (i, k) (insert (j, l)
        (insert (i, l) {(j, k)}))))),
        jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * hQr))
      = jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
        + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff k * hQr))
          + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
            + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff j * hQr))
              + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff i * hQr))
                + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))))) := by
    rw [Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h
        · exact mk_ne_mk_left hne_ik h
        · exact mk_ne_mk_right hne_jk h
        · exact mk_ne_mk_left hne_ij h
        · exact mk_ne_mk_right hne_jl h
        · exact mk_ne_mk_left hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact mk_ne_mk_left (Ne.symm hne_ik) h
        · exact mk_ne_mk_left (Ne.symm hne_jk) h
        · exact mk_ne_mk_left (Ne.symm hne_ik) h
        · exact mk_ne_mk_left (Ne.symm hne_jk) h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact mk_ne_mk_left hne_ij h
        · exact mk_ne_mk_right hne_kl h
        · exact mk_ne_mk_left hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact mk_ne_mk_left (Ne.symm hne_ij) h
        · exact mk_ne_mk_right (Ne.symm hne_kl) h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton] at hmem
        exact mk_ne_mk_left hne_ij hmem),
      Finset.sum_singleton]
  rw [hWsum, hZsum] at hc
  have hWnn : 0 ≤ jNormSq ((negDist n q).condDiff i * hQr)
      + (jNormSq ((negDist n q).condDiff j * hQr)
        + (jNormSq ((negDist n q).condDiff k * hQr)
          + jNormSq ((negDist n q).condDiff l * hQr))) :=
    add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
      (add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)))
  have hZnn : 0 ≤ jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
      + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff k * hQr))
        + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
          + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff j * hQr))
            + (jNormSq ((negDist n q).condDiff l * ((negDist n q).condDiff i * hQr))
              + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))))) :=
    add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
      (add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _)
        (add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _)))))
  exact (oe_scalars q.pos hr17 (jNormSq_nonneg hQr) hWnn hZnn hc).trans
    (le_of_eq (by ring))

end QuantumQueryProblems.FourCycle.Improved
