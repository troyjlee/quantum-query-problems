import QuantumQueryProblems.FourCycle.Improved.Ups
import QuantumQueryProblems.FourCycle.Improved.Orient
import QuantumQueryProblems.FourCycle.Improved.Partition
import QuantumQueryProblems.FourCycle.Improved.QueryBound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The per-block split and the through-`e` query bound (manuscript §8)

Fix the queried slot `e = (u, v)`. The discrepancy of the comparison map at a block `C`,

  `g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`,

splits as `g_C = (Q⁺ₑT_C − T_CQₑ) h_C + T_C q_C` with `h_C = F_C f` the smoothed vector and
`q_C = [Q_e, F_C] f` the query error (`phaseComm_elevenMap_rectAvg_mul`, the paper's
eq:split-final). This file bounds `g_C` on the two classes of rectangles meeting `e`:

* **Through `e`** (`thruBlock_le`): for `C₁ = famC1 hn u v i j` with `i ∈ famA u v` and
  `j ∈ famA' u v`, writing `j'' = (j.1, i.2)`, the chosen orientations of the three pairs of
  `C₁ ∖ {e}` are `(i, j)`, `(i, j'')` and `(j, j'')` — exactly the pairs recorded by the three
  through-`e` families of `Partition.lean` at the same rectangle. The pairs containing `e` are
  oriented `(x, e)` and bounded by the contraction `‖D_e w‖ ≤ ‖w‖`.

* **One endpoint** (`oneEndBlock_le`): rectangles of `𝓑_u` and `𝓑_v`, where `e ∉ C` and the
  local discrepancy vanishes; the six pairs of `C` are recorded by the twelve one-endpoint
  families of `Partition.lean`.

The sums over the classes are then regrouped onto the family index sets, ready for the family
theorems of `FamilySecondSum.lean` and `QueryBound.lean`.
-/

namespace QuantumQueryProblems.FourCycle.Improved

open QuantumQueryComplexity QuantumQueryProblems.FourCycle Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {n : ℕ} {q : Density} {A : Type} [Fintype A] [DecidableEq A]

/-! ## The split identity -/

/-- **The split of the per-block discrepancy** (eq:split-final):
`g_C = (Q⁺ₑT_C − T_CQₑ) h_C + T_C q_C` with `h_C = F_C f` and `q_C = [Q_e, F_C] f`. -/
theorem phaseComm_elevenMap_rectAvg_mul (C : Rect (Fin n) (Fin n)) (R : ℝ)
    (e : Fin n × Fin n) (f : JVec (negDist n q).Supp A) :
    phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) e * f
      = phaseComm (fun y : (posDist n q C).Supp => y.1) (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q C) e * rectSmooth n q R C f
        + elevenMap n q C * queryErr n q R C e f := by
  rw [phaseComm_elevenMap_rectAvg, Matrix.add_mul]
  unfold rectSmooth queryErr
  simp only [Matrix.mul_assoc, Matrix.sub_mul]

/-! ## The edges of a through-`e` family rectangle -/

section ThroughEdges

/-- **The four edges of a family-1/2 rectangle.** For `i ∈ famA u v` and `j ∈ famA' u v` the
rectangle `famC1 hn u v i j` has rows `{u, j.1}` and columns `{v, i.2}`, so its edges are
exactly `e = (u,v)`, `(u, i.2)`, `(j.1, v)` and `(j.1, i.2)`. -/
theorem edges_famC1 (hn : 2 ≤ n) {u v : Fin n} {i j : Fin n × Fin n}
    (hi : i ∈ famA u v) (hj : j ∈ famA' u v) :
    (famC1 hn u v i j).edges
      = {(u, v), (u, i.2), (j.1, v), (j.1, i.2)} := by
  obtain ⟨hi1, hi2⟩ := (mem_famA u v).mp hi
  obtain ⟨hj1, hj2⟩ := (mem_famA' u v).mp hj
  have hrows := famC1_rows hn hj1 hi2
  have hcols := famC1_cols hn hj1 hi2
  ext x
  obtain ⟨x1, x2⟩ := x
  rw [Rect.edges, hrows, hcols, Finset.mem_product]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

end ThroughEdges

/-! ## Private helpers for the through-`e` block bound -/

/-- **Three-element orientation cover.** Every ordered pair of distinct elements of `{i, j, k}`
has one of its two orientations in any set `P` containing `(i, j)`, `(i, k)` and `(j, k)`. -/
private lemma cover_three {α : Type} [DecidableEq α] (i j k : α)
    (P : Finset (α × α)) (hij : (i, j) ∈ P) (hik : (i, k) ∈ P) (hjk : (j, k) ∈ P)
    {p : α × α} (h1 : p.1 ∈ ({i, j, k} : Finset α)) (h2 : p.2 ∈ ({i, j, k} : Finset α))
    (hne : p.1 ≠ p.2) : p ∈ P ∨ (p.2, p.1) ∈ P := by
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
  rcases h1 with e1 | e1 | e1
  · rcases h2 with e2 | e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact memL _ _ hij e1 e2
    · exact memL _ _ hik e1 e2
  · rcases h2 with e2 | e2 | e2
    · exact memR _ _ hij e1 e2
    · exact absurd (e1.trans e2.symm) hne
    · exact memL _ _ hjk e1 e2
  · rcases h2 with e2 | e2 | e2
    · exact memR _ _ hik e1 e2
    · exact memR _ _ hjk e1 e2
    · exact absurd (e1.trans e2.symm) hne

/-- Filtering the queried edge out of a four-element edge set. -/
private lemma mem_three_of_ne {α : Type} [DecidableEq α] (e i j k : α) {x : α}
    (hx : x ∈ ({e, i, j, k} : Finset α)) (hne : x ≠ e) : x ∈ ({i, j, k} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## The through-`e` block bound -/

/-- **Scalar assembly for the local-discrepancy part** (abstract reals, to keep the arithmetic
away from the large vector terms): if `X ≤ 12 (r/p²) Σ` with `r ≤ 17` and `Σ ≥ 0`, then
`2X ≤ (408/p²) Σ'` for any reassociation `Σ'` of `Σ`. -/
private lemma thru_scalars_A {p r X a1 a2 a3 : ℝ} (hp : 0 < p) (hr : r ≤ 17)
    (hnn : 0 ≤ a1 + (a2 + a3))
    (hd : X ≤ 12 * (r / p ^ 2) * (a1 + (a2 + a3))) :
    2 * X ≤ 408 / p ^ 2 * (a1 + a2 + a3) := by
  have hp2 : 0 < p ^ 2 := by nlinarith [hp]
  have hdiv2 : r / p ^ 2 ≤ 17 / p ^ 2 := by
    rw [div_le_div_iff₀ hp2 hp2]
    exact mul_le_mul_of_nonneg_right hr hp2.le
  have hs1 : 12 * (r / p ^ 2) ≤ 12 * (17 / p ^ 2) :=
    mul_le_mul_of_nonneg_left hdiv2 (by norm_num)
  have hs2 : (12 * (r / p ^ 2)) * (a1 + (a2 + a3)) ≤ (12 * (17 / p ^ 2)) * (a1 + (a2 + a3)) :=
    mul_le_mul_of_nonneg_right hs1 hnn
  calc 2 * X ≤ 2 * ((12 * (r / p ^ 2)) * (a1 + (a2 + a3))) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
    _ ≤ 2 * ((12 * (17 / p ^ 2)) * (a1 + (a2 + a3))) :=
        mul_le_mul_of_nonneg_left hs2 (by norm_num)
    _ = 408 / p ^ 2 * (a1 + a2 + a3) := by ring

/-- **Scalar assembly for the image part** (abstract reals): with `Y ≤ 65 (rQ + (r/p)W
+ (13/2)(r/p²)Z)`, `r ≤ 17`, the `e`-contractions `Ee ≤ Q`, `E1 ≤ Si`, `E2 ≤ Sj`, `E3 ≤ Sk`
and nonnegativity of all atoms, `2Y ≤ (2210 + 2210/p) Q + ((2210/p + 221/p²)(Si + Sj + Sk)
+ (221/p²)(V1 + V2 + V3))`. -/
private lemma thru_scalars_B {p r Y Q Ee Si Sj Sk E1 E2 E3 V1 V2 V3 : ℝ}
    (hp : 0 < p) (hr : r ≤ 17)
    (hQ : 0 ≤ Q) (hEe : 0 ≤ Ee) (hSi : 0 ≤ Si) (hSj : 0 ≤ Sj) (hSk : 0 ≤ Sk)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE3 : 0 ≤ E3)
    (hV1 : 0 ≤ V1) (hV2 : 0 ≤ V2) (hV3 : 0 ≤ V3)
    (hc : Y ≤ 65 * (r * Q + r / p * (Ee + (Si + (Sj + Sk))))
        + 13 / 2 * (r / p ^ 2) * (E1 + (E2 + (E3 + (V1 + (V2 + V3))))))
    (hcEe : Ee ≤ Q) (hcE1 : E1 ≤ Si) (hcE2 : E2 ≤ Sj) (hcE3 : E3 ≤ Sk) :
    2 * Y ≤ (2210 + 2210 / p) * Q
      + ((2210 / p + 221 / p ^ 2) * (Si + Sj + Sk)
        + 221 / p ^ 2 * (V1 + V2 + V3)) := by
  have hp2 : 0 < p ^ 2 := by nlinarith [hp]
  have hdiv1 : r / p ≤ 17 / p := by
    rw [div_le_div_iff₀ hp hp]
    exact mul_le_mul_of_nonneg_right hr hp.le
  have hdiv2 : r / p ^ 2 ≤ 17 / p ^ 2 := by
    rw [div_le_div_iff₀ hp2 hp2]
    exact mul_le_mul_of_nonneg_right hr hp2.le
  have hW : Ee + (Si + (Sj + Sk)) ≤ Q + (Si + (Sj + Sk)) := add_le_add_left hcEe _
  have hW' : E1 + (E2 + E3) ≤ Si + (Sj + Sk) := add_le_add hcE1 (add_le_add hcE2 hcE3)
  have hW0 : 0 ≤ Ee + (Si + (Sj + Sk)) :=
    add_nonneg hEe (add_nonneg hSi (add_nonneg hSj hSk))
  have hZ0 : 0 ≤ E1 + (E2 + (E3 + (V1 + (V2 + V3)))) :=
    add_nonneg hE1 (add_nonneg hE2 (add_nonneg hE3 (add_nonneg hV1 (add_nonneg hV2 hV3))))
  have hZ : E1 + (E2 + (E3 + (V1 + (V2 + V3)))) ≤ (Si + (Sj + Sk)) + (V1 + (V2 + V3)) := by
    have hstep : (E1 + (E2 + E3)) + (V1 + (V2 + V3))
        ≤ (Si + (Sj + Sk)) + (V1 + (V2 + V3)) :=
      add_le_add hW' (le_refl _)
    have hassoc : E1 + (E2 + (E3 + (V1 + (V2 + V3))))
        = (E1 + (E2 + E3)) + (V1 + (V2 + V3)) := by ring
    rw [hassoc]
    exact hstep
  calc 2 * Y ≤ 2 * (65 * (r * Q + r / p * (Ee + (Si + (Sj + Sk))))
          + 13 / 2 * (r / p ^ 2) * (E1 + (E2 + (E3 + (V1 + (V2 + V3)))))) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = 130 * (r * Q) + 130 * (r / p) * (Ee + (Si + (Sj + Sk)))
        + 13 * (r / p ^ 2) * (E1 + (E2 + (E3 + (V1 + (V2 + V3))))) := by ring
    _ ≤ 130 * (17 * Q) + 130 * (17 / p) * (Q + (Si + (Sj + Sk)))
        + 13 * (17 / p ^ 2) * ((Si + (Sj + Sk)) + (V1 + (V2 + V3))) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hQ) (by norm_num)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) hW hW0
            (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hp.le))
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv2 (by norm_num)) hZ hZ0
            (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hp2.le))
    _ = (2210 + 2210 / p) * Q + ((2210 / p + 221 / p ^ 2) * (Si + Sj + Sk)
        + 221 / p ^ 2 * (V1 + V2 + V3)) := by ring

set_option maxHeartbeats 8000000 in
/-- **The through-`e` block bound** (manuscript §8, the per-block step of the partition). For
`C₁ = famC1 hn u v i j` — the rectangle of rows `{u, j.1}` and columns `{v, i.2}` containing
the queried slot `e = (u, v)` — with `i ∈ famA u v`, `j ∈ famA' u v` and fourth slot
`j'' = (j.1, i.2)`, the per-block discrepancy `g_{C₁}` obeys

`‖g_{C₁}‖² ≤ (408/p²)(‖D_jD_ih‖² + ‖D_{j''}D_ih‖² + ‖D_{j''}D_jh‖²)
+ (2210 + 2210/p)‖q‖² + (2210/p + 221/p²)(‖D_iq‖² + ‖D_jq‖² + ‖D_{j''}q‖²)
+ (221/p²)(‖D_jD_iq‖² + ‖D_{j''}D_iq‖² + ‖D_{j''}D_jq‖²)`,

where `h = F_{C₁}f` is the smoothed vector and `q = [Q_e, F_{C₁}]f` the query error. The three
recorded pairs `(i, j)`, `(i, j'')`, `(j, j'')` are exactly the pairs of the three through-`e`
families of `Partition.lean` at `C₁`; the pairs touching `e` are contracted
(`‖D_ew‖² ≤ ‖w‖²`). Route: the split identity `phaseComm_elevenMap_rectAvg_mul`, then Lemma (d)
of `Orient.lean` for the local-discrepancy part (the three pairs of `C₁ ∖ {e}`) and Lemma (c)
for the image part (all six pairs), with `r_{C₁} ≤ 17`. -/
theorem thruBlock_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {u v : Fin n} {i j : Fin n × Fin n} (hi : i ∈ famA u v) (hj : j ∈ famA' u v)
    {R : ℝ} (f : JVec (negDist n q).Supp A) :
    jNormSq (phaseComm (fun y : (posDist n q (famC1 hn u v i j)).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q (famC1 hn u v i j) * rectAvg n q R (famC1 hn u v i j)) (u, v) * f)
      ≤ 408 / q.p ^ 2 *
          (jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
            + jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
            + jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f)))
        + ((2210 + 2210 / q.p) * jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
          + ((2210 / q.p + 221 / q.p ^ 2) *
            (jNormSq ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f)
              + jNormSq ((negDist n q).condDiff j * queryErr n q R (famC1 hn u v i j) (u, v) f)
              + jNormSq ((negDist n q).condDiff (j.1, i.2)
                * queryErr n q R (famC1 hn u v i j) (u, v) f))
            + 221 / q.p ^ 2 *
              (jNormSq ((negDist n q).condDiff j
                  * ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff i * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff j * queryErr n q R (famC1 hn u v i j) (u, v) f))))) := by
  classical
  obtain ⟨hiu, hiv⟩ := (mem_famA u v).mp hi
  obtain ⟨hjr, hjv⟩ := (mem_famA' u v).mp hj
  have hieq : i = (u, i.2) := Prod.ext hiu rfl
  have hjeq : j = (j.1, v) := Prod.ext rfl hjv
  set C := famC1 hn u v i j with hCdef
  set e := (u, v) with hedef
  set k := (j.1, i.2) with hkdef
  obtain ⟨hne_ij, hne_ik, hne_jk, hne_ie, hne_je, hne_ke⟩ := fam_slots_ne u v hi hj
  rw [← hkdef] at hne_ik hne_jk hne_ke
  rw [← hedef] at hne_ie hne_je hne_ke
  have hei : e ≠ i := Ne.symm hne_ie
  have hej : e ≠ j := Ne.symm hne_je
  have hek : e ≠ k := Ne.symm hne_ke
  have hij2 : j ≠ i := Ne.symm hne_ij
  have hik2 : k ≠ i := Ne.symm hne_ik
  have hjk2 : k ≠ j := Ne.symm hne_jk
  have hr17 : rC n q C ≤ 17 := rC_le n q C h1 h2
  -- the four edges of the rectangle
  have hedges : C.edges = insert e (insert i (insert j {k})) := by
    rw [hCdef, edges_famC1 hn hi hj, ← hedef, ← hkdef, ← hieq, ← hjeq]
  have hiE : i ∈ C.edges := by rw [hedges]; simp
  have hjE : j ∈ C.edges := by rw [hedges]; simp
  have hkE : k ∈ C.edges := by rw [hedges]; simp
  have heE : e ∈ C.edges := by rw [hedges]; simp
  -- the split identity and the parallelogram step
  rw [phaseComm_elevenMap_rectAvg_mul C R e f]
  set hSm := rectSmooth n q R C f with hSmdef
  set hQr := queryErr n q R C e f with hQrdef
  refine le_trans (jNormSq_add_le_two'' _ _) ?_
  -- Lemma (d): the local discrepancy at the three pairs of `C ∖ {e}`
  have hPsub : (insert (i, j) (insert (i, k) {(j, k)} :
      Finset ((Fin n × Fin n) × (Fin n × Fin n)))) ⊆ C.edges.offDiag := by
    intro p hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with hp' | hp' | hp'
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hiE, hjE, hne_ij⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hiE, hkE, hne_ik⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hjE, hkE, hne_jk⟩
  have hcover : ∀ p ∈ (C.edges.erase e).offDiag,
      p ∈ (insert (i, j) (insert (i, k) {(j, k)} :
        Finset ((Fin n × Fin n) × (Fin n × Fin n))))
      ∨ (p.2, p.1) ∈ (insert (i, j) (insert (i, k) {(j, k)} :
        Finset ((Fin n × Fin n) × (Fin n × Fin n)))) := by
    intro p hp'
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_offDiag.mp hp'
    rw [Finset.mem_erase] at hm1 hm2
    obtain ⟨hne1, hm1'⟩ := hm1
    obtain ⟨hne2, hm2'⟩ := hm2
    rw [hedges] at hm1' hm2'
    exact cover_three i j k _ (by simp) (by simp) (by simp)
      (mem_three_of_ne e i j k hm1' hne1) (mem_three_of_ne e i j k hm2' hne2) hm3
  have hSh : ∑ p ∈ (insert (i, j) (insert (i, k) {(j, k)} :
      Finset ((Fin n × Fin n) × (Fin n × Fin n)))),
      jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * hSm))
      = jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hSm))
        + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hSm))
          + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hSm))) := by
    rw [Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨-, h⟩ | ⟨h, -⟩
        · exact hne_jk h
        · exact hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, -⟩
        exact hne_ij h),
      Finset.sum_singleton]
  have hd := jNormSq_phaseComm_elevenMap_mul_cover_le n q C heE hSm hPsub hcover
  rw [hSh] at hd
  -- Lemma (c): the image part at all six pairs
  have hPsub' : (insert (i, e) (insert (j, e) (insert (k, e)
      (insert (i, j) (insert (i, k) {(j, k)} :
        Finset ((Fin n × Fin n) × (Fin n × Fin n))))))) ⊆ C.edges.offDiag := by
    intro p hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with hp' | hp' | hp' | hp' | hp' | hp'
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hiE, heE, hne_ie⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hjE, heE, hne_je⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hkE, heE, hne_ke⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hiE, hjE, hne_ij⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hiE, hkE, hne_ik⟩
    · subst hp'; exact Finset.mem_offDiag.mpr ⟨hjE, hkE, hne_jk⟩
  have hcover' : ∀ p ∈ C.edges.offDiag,
      p ∈ (insert (i, e) (insert (j, e) (insert (k, e)
        (insert (i, j) (insert (i, k) {(j, k)} :
          Finset ((Fin n × Fin n) × (Fin n × Fin n)))))))
      ∨ (p.2, p.1) ∈ (insert (i, e) (insert (j, e) (insert (k, e)
        (insert (i, j) (insert (i, k) {(j, k)} :
          Finset ((Fin n × Fin n) × (Fin n × Fin n))))))) := by
    intro p hp'
    obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_offDiag.mp hp'
    rw [hedges] at hm1 hm2
    by_cases h1e : p.1 = e
    · right
      have hp2m : p.2 ∈ ({i, j, k} : Finset (Fin n × Fin n)) :=
        mem_three_of_ne e i j k hm2 (fun h => hm3 (h1e.trans h.symm))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
      rcases hp2m with h | h | h
      · rw [show (p.2, p.1) = (i, e) from Prod.ext h h1e]; simp
      · rw [show (p.2, p.1) = (j, e) from Prod.ext h h1e]; simp
      · rw [show (p.2, p.1) = (k, e) from Prod.ext h h1e]; simp
    by_cases h2e : p.2 = e
    · left
      have hp1m : p.1 ∈ ({i, j, k} : Finset (Fin n × Fin n)) :=
        mem_three_of_ne e i j k hm1 h1e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1m
      rcases hp1m with h | h | h
      · rw [show p = (i, e) from Prod.ext h h2e]; simp
      · rw [show p = (j, e) from Prod.ext h h2e]; simp
      · rw [show p = (k, e) from Prod.ext h h2e]; simp
    · rcases cover_three i j k (insert (i, j) (insert (i, k) {(j, k)} :
        Finset ((Fin n × Fin n) × (Fin n × Fin n)))) (by simp) (by simp) (by simp)
        (mem_three_of_ne e i j k hm1 h1e) (mem_three_of_ne e i j k hm2 h2e) hm3 with h | h
      · exact Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_insert.mpr (Or.inr h))))))
      · exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_insert.mpr (Or.inr h))))))
  have hSe : ∑ x ∈ C.edges, jNormSq ((negDist n q).condDiff x * hQr)
      = jNormSq ((negDist n q).condDiff e * hQr)
        + (jNormSq ((negDist n q).condDiff i * hQr)
          + (jNormSq ((negDist n q).condDiff j * hQr)
            + jNormSq ((negDist n q).condDiff k * hQr))) := by
    rw [hedges, Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hei h
        · exact hej h
        · exact hek h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hne_ij h
        · exact hne_ik h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton] at hmem
        exact hne_jk hmem),
      Finset.sum_singleton]
  have hSq' : ∑ p ∈ (insert (i, e) (insert (j, e) (insert (k, e)
        (insert (i, j) (insert (i, k) {(j, k)} :
          Finset ((Fin n × Fin n) × (Fin n × Fin n))))))),
      jNormSq ((negDist n q).condDiff p.2 * ((negDist n q).condDiff p.1 * hQr))
      = jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff i * hQr))
        + (jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff j * hQr))
          + (jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff k * hQr))
            + (jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
              + (jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
                + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))))) := by
    rw [Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact hne_ij h
        · exact hne_ik h
        · exact hej h
        · exact hek h
        · exact hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact hne_jk h
        · exact hij2 h
        · exact hij2 h
        · exact hek h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact hik2 h
        · exact hik2 h
        · exact hjk2 h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨-, h⟩ | ⟨h, -⟩
        · exact hne_jk h
        · exact hne_ij h),
      Finset.sum_insert (by
        intro hmem
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, -⟩
        exact hne_ij h),
      Finset.sum_singleton]
  have hc := jNormSq_elevenMap_mul_cover_le n q C hQr hPsub' hcover'
  rw [hSe, hSq'] at hc
  -- the contractions at the queried slot
  have hcEe : jNormSq ((negDist n q).condDiff e * hQr) ≤ jNormSq hQr :=
    FinDist.jNormSq_condDiff_mul_le (negDist n q) e hQr
  have hcE1 : jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff i * hQr))
      ≤ jNormSq ((negDist n q).condDiff i * hQr) :=
    FinDist.jNormSq_condDiff_mul_le (negDist n q) e ((negDist n q).condDiff i * hQr)
  have hcE2 : jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff j * hQr))
      ≤ jNormSq ((negDist n q).condDiff j * hQr) :=
    FinDist.jNormSq_condDiff_mul_le (negDist n q) e ((negDist n q).condDiff j * hQr)
  have hcE3 : jNormSq ((negDist n q).condDiff e * ((negDist n q).condDiff k * hQr))
      ≤ jNormSq ((negDist n q).condDiff k * hQr) :=
    FinDist.jNormSq_condDiff_mul_le (negDist n q) e ((negDist n q).condDiff k * hQr)
  -- the local-discrepancy part
  have hA2 : 2 * jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1) (elevenMap n q C) e * hSm)
      ≤ 408 / q.p ^ 2 *
          (jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hSm))
            + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hSm))
            + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hSm))) :=
    thru_scalars_A q.pos hr17
      (add_nonneg (jNormSq_nonneg _) (add_nonneg (jNormSq_nonneg _) (jNormSq_nonneg _))) hd
  -- the image part
  have hB2 : 2 * jNormSq (elevenMap n q C * hQr)
      ≤ (2210 + 2210 / q.p) * jNormSq hQr
        + ((2210 / q.p + 221 / q.p ^ 2) *
          (jNormSq ((negDist n q).condDiff i * hQr)
            + jNormSq ((negDist n q).condDiff j * hQr)
            + jNormSq ((negDist n q).condDiff k * hQr))
          + 221 / q.p ^ 2 *
            (jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr))
              + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr))
              + jNormSq ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))) :=
    thru_scalars_B q.pos hr17 (jNormSq_nonneg hQr)
      (jNormSq_nonneg ((negDist n q).condDiff e * hQr))
      (jNormSq_nonneg ((negDist n q).condDiff i * hQr))
      (jNormSq_nonneg ((negDist n q).condDiff j * hQr))
      (jNormSq_nonneg ((negDist n q).condDiff k * hQr))
      (jNormSq_nonneg ((negDist n q).condDiff e * ((negDist n q).condDiff i * hQr)))
      (jNormSq_nonneg ((negDist n q).condDiff e * ((negDist n q).condDiff j * hQr)))
      (jNormSq_nonneg ((negDist n q).condDiff e * ((negDist n q).condDiff k * hQr)))
      (jNormSq_nonneg ((negDist n q).condDiff j * ((negDist n q).condDiff i * hQr)))
      (jNormSq_nonneg ((negDist n q).condDiff k * ((negDist n q).condDiff i * hQr)))
      (jNormSq_nonneg ((negDist n q).condDiff k * ((negDist n q).condDiff j * hQr)))
      hc hcEe hcE1 hcE2 hcE3
  exact add_le_add hA2 hB2

/-! ## The through-`e` sum regrouped onto the three families -/

/-- **Every rectangle through `e` is a family-1 rectangle.** A rectangle containing
`e = (u, v)` has rows `{u, r}` and columns `{v, b}` with `r ≠ u` and `b ≠ v`, hence is
`famC1 hn u v (u, b) (r, v)` with first slot `(u, b) ∈ famA u v` and second slot
`(r, v) ∈ famA' u v`. -/
private lemma exists_famC1_eq_of_mem_rectThrough (hn : 2 ≤ n) {u v : Fin n}
    {C : Rect (Fin n) (Fin n)} (hC : (u, v) ∈ C.edges) :
    ∃ i ∈ famA u v, ∃ j ∈ famA' u v, famC1 hn u v i j = C := by
  obtain ⟨hu, hv⟩ := Rect.mem_edges.mp hC
  have hu' : u ∈ C.rows := hu
  have hv' : v ∈ C.cols := hv
  obtain ⟨r, hru, hr⟩ := exists_other_of_card_two (s := C.rows) C.1.2 hu'
  obtain ⟨b, hbv, hc⟩ := exists_other_of_card_two (s := C.cols) C.2.2 hv'
  refine ⟨(u, b), (mem_famA u v).mpr ⟨rfl, hbv⟩, (r, v), (mem_famA' u v).mpr ⟨hru, rfl⟩, ?_⟩
  exact Rect.eq_of_rows_cols ((famC1_rows hn hru hbv).trans hr.symm)
    ((famC1_cols hn hru hbv).trans hc.symm)

/-- **Splitting a double sum at the summand.** -/
private lemma sum_sum_add {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F G : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (F i j + G i j)
      = (∑ i ∈ s, ∑ j ∈ t, F i j) + ∑ i ∈ s, ∑ j ∈ t, G i j :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib).trans Finset.sum_add_distrib

/-- **Pulling a constant out of a double sum.** -/
private lemma sum_sum_mul {ι κ : Type} (s : Finset ι) (t : Finset κ) (c : ℝ)
    (F : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, c * F i j = c * ∑ i ∈ s, ∑ j ∈ t, F i j := by
  simp only [Finset.mul_sum]

/-- **Linear regrouping of a double sum.** A fixed tenfold linear combination of per-pair
terms, summed over `s × t`, equals the same combination of the ten double sums. -/
private lemma sum_sum_lin {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (c1 c2 c3 c4 : ℝ) (X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (c1 * ((X1 i j + X2 i j) + X3 i j)
        + (c2 * X4 i j + (c3 * ((X5 i j + X6 i j) + X7 i j)
          + c4 * ((X8 i j + X9 i j) + X10 i j))))
      = c1 * ((∑ i ∈ s, ∑ j ∈ t, X1 i j + ∑ i ∈ s, ∑ j ∈ t, X2 i j)
          + ∑ i ∈ s, ∑ j ∈ t, X3 i j)
        + (c2 * ∑ i ∈ s, ∑ j ∈ t, X4 i j
          + (c3 * ((∑ i ∈ s, ∑ j ∈ t, X5 i j + ∑ i ∈ s, ∑ j ∈ t, X6 i j)
              + ∑ i ∈ s, ∑ j ∈ t, X7 i j)
            + c4 * ((∑ i ∈ s, ∑ j ∈ t, X8 i j + ∑ i ∈ s, ∑ j ∈ t, X9 i j)
              + ∑ i ∈ s, ∑ j ∈ t, X10 i j))) := by
  simp only [sum_sum_add, sum_sum_mul]

/-- **The family-2 regrouping bijection.** For any `i`, the map `j ↦ (j.1, i.2)` is a
bijection from `famA' u v` to `famS2 u v i` (inverse `k ↦ (k.1, v)`), so sums over the
second slots of family 1 regroup onto the second slots of family 2 whenever the summands
agree at the matching rectangle `famC1 hn u v i (j.1, i.2) = famC1 hn u v i j`. -/
private lemma sum_famS2_bij {n : ℕ} {u v : Fin n} {i : Fin n × Fin n}
    (F G : (Fin n × Fin n) → ℝ) (h : ∀ j ∈ famA' u v, F j = G (j.1, i.2)) :
    ∑ j ∈ famA' u v, F j = ∑ k ∈ famS2 u v i, G k := by
  refine Finset.sum_nbij' (fun j => (j.1, i.2)) (fun k => (k.1, v)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (mem_famS2 u v i).mpr ⟨((mem_famA' u v).mp hj).1, rfl⟩
  · intro k hk
    exact (mem_famA' u v).mpr ⟨((mem_famS2 u v i).mp hk).1, rfl⟩
  · intro j hj
    exact Prod.ext rfl (((mem_famA' u v).mp hj).2).symm
  · intro k hk
    exact Prod.ext rfl (((mem_famS2 u v i).mp hk).2).symm
  · intro j hj
    exact h j hj

/-- **The family-3 regrouping bijection.** For any `j`, the map `i ↦ (j.1, i.2)` is a
bijection from `famA u v` to `famS3 u v j` (inverse `k ↦ (u, k.2)`), so sums over the
first slots of family 1 regroup onto the second slots of family 3 whenever the summands
agree at the matching rectangle `famC3 hn u v j (j.1, i.2) = famC1 hn u v i j`. -/
private lemma sum_famS3_bij {n : ℕ} {u v : Fin n} {j : Fin n × Fin n}
    (F G : (Fin n × Fin n) → ℝ) (h : ∀ i ∈ famA u v, F i = G (j.1, i.2)) :
    ∑ i ∈ famA u v, F i = ∑ k ∈ famS3 u v j, G k := by
  refine Finset.sum_nbij' (fun i => (j.1, i.2)) (fun k => (u, k.2)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact (mem_famS3 u v j).mpr ⟨rfl, ((mem_famA u v).mp hi).2⟩
  · intro k hk
    exact (mem_famA u v).mpr ⟨rfl, ((mem_famS3 u v j).mp hk).2⟩
  · intro i hi
    exact Prod.ext (((mem_famA u v).mp hi).1).symm rfl
  · intro k hk
    exact Prod.ext (((mem_famS3 u v j).mp hk).1).symm rfl
  · intro i hi
    exact h i hi

set_option maxHeartbeats 8000000 in
/-- **The through-`e` sum bound, regrouped onto the three families** (manuscript §8,
`lem:partition`, the summation step over the rectangles through `e`). Summing the per-block
bound `thruBlock_le` over all rectangles through `e = (u, v)` — each such rectangle being
`famC1 hn u v i j` for exactly one pair `i ∈ famA u v`, `j ∈ famA' u v` — and regrouping the
ten double sums onto the family index sets (the family-2 and family-3 second slots by the
bijections `j ↦ (j.1, i.2)` and `i ↦ (j.1, i.2)`) gives:

* `P₂(h)` over families 1, 2, 3 with constant `408/p²`;
* `B₀(q)` over family 1 with constant `2210 + 2210/p`;
* `B₁(q)` over family 1 (both slots, joint form) and the second slots of family 2, with
  constant `2210/p + 221/p²`;
* `P₂(q)` over families 1, 2, 3 with constant `221/p²`.

The constants are exactly the per-block ones; the family theorems of `FamilySecondSum.lean`
and `QueryBound.lean` apply to each family sum at instantiation time. -/
theorem sum_thru_le (hn : 2 ≤ n) (h1 : 1 ≤ (n : ℝ) * q.p)
    (h2 : 1000 * (n : ℝ) ^ 2 * q.p ^ 3 ≤ 1)
    {u v : Fin n} {R : ℝ} (f : JVec (negDist n q).Supp A) :
    ∑ C ∈ rectThrough (u, v), jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
        (fun x : (negDist n q).Supp => x.1)
        (elevenMap n q C * rectAvg n q R C) (u, v) * f)
      ≤ 408 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v,
             jNormSq ((negDist n q).condDiff j
               * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
           + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
             jNormSq ((negDist n q).condDiff j
               * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
          + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j,
             jNormSq ((negDist n q).condDiff i
               * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f)))
        + ((2210 + 2210 / q.p) * ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
             jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
          + ((2210 / q.p + 221 / q.p ^ 2) * (∑ i ∈ famA u v, ∑ j ∈ famA' u v,
                 (jNormSq ((negDist n q).condDiff i
                     * queryErr n q R (famC1 hn u v i j) (u, v) f)
                   + jNormSq ((negDist n q).condDiff j
                     * queryErr n q R (famC1 hn u v i j) (u, v) f))
               + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
                 jNormSq ((negDist n q).condDiff j
                   * queryErr n q R (famC1 hn u v i j) (u, v) f))
          + 221 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v,
                 jNormSq ((negDist n q).condDiff j
                   * ((negDist n q).condDiff i
                     * queryErr n q R (famC1 hn u v i j) (u, v) f))
               + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
                 jNormSq ((negDist n q).condDiff j
                   * ((negDist n q).condDiff i
                     * queryErr n q R (famC1 hn u v i j) (u, v) f)))
             + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j,
                 jNormSq ((negDist n q).condDiff i
                   * ((negDist n q).condDiff j
                     * queryErr n q R (famC3 hn u v j i) (u, v) f))))) := by
  classical
  have hcov : ∀ C ∈ rectThrough (u, v), ∃ p ∈ famA u v ×ˢ famA' u v,
      famC1 hn u v p.1 p.2 = C := by
    intro C hC
    obtain ⟨i, hi, j, hj, heq⟩ :=
      exists_famC1_eq_of_mem_rectThrough hn ((mem_rectThrough).mp hC)
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, heq⟩
  -- the joint form of the family-1 `B₁(q)` sum
  have hjoint : (∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff i
          * queryErr n q R (famC1 hn u v i j) (u, v) f))
      + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
          * queryErr n q R (famC1 hn u v i j) (u, v) f)
      = ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          (jNormSq ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f)
            + jNormSq ((negDist n q).condDiff j
              * queryErr n q R (famC1 hn u v i j) (u, v) f)) :=
    (sum_sum_add (famA u v) (famA' u v) (fun i j => jNormSq ((negDist n q).condDiff i
          * queryErr n q R (famC1 hn u v i j) (u, v) f))
        (fun i j => jNormSq ((negDist n q).condDiff j
          * queryErr n q R (famC1 hn u v i j) (u, v) f))).symm
  -- family-2 regrouping of the `P₂(h)` second term
  have hB : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
      = ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)) :=
    Finset.sum_congr rfl fun i _ =>
      sum_famS2_bij (fun j => jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
        (fun k => jNormSq ((negDist n q).condDiff k
          * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i k) f)))
        (fun j _ => rfl)
  -- family-3 regrouping of the `P₂(h)` third term
  have hC : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f))
      = ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      sum_famS3_bij (fun i => jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f)))
        (fun k => jNormSq ((negDist n q).condDiff k
          * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j k) f)))
        (fun i _ => rfl)
  -- family-2 regrouping of the `B₁(q)` third term
  have hU3 : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
          * queryErr n q R (famC1 hn u v i j) (u, v) f)
      = ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
          * queryErr n q R (famC1 hn u v i j) (u, v) f) :=
    Finset.sum_congr rfl fun i _ =>
      sum_famS2_bij (fun j => jNormSq ((negDist n q).condDiff (j.1, i.2)
          * queryErr n q R (famC1 hn u v i j) (u, v) f))
        (fun k => jNormSq ((negDist n q).condDiff k
          * queryErr n q R (famC1 hn u v i k) (u, v) f))
        (fun j _ => rfl)
  -- family-2 regrouping of the `P₂(q)` second term
  have hV2 : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff i
            * queryErr n q R (famC1 hn u v i j) (u, v) f))
      = ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
          * ((negDist n q).condDiff i
            * queryErr n q R (famC1 hn u v i j) (u, v) f)) :=
    Finset.sum_congr rfl fun i _ =>
      sum_famS2_bij (fun j => jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff i
            * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        (fun k => jNormSq ((negDist n q).condDiff k
          * ((negDist n q).condDiff i
            * queryErr n q R (famC1 hn u v i k) (u, v) f)))
        (fun j _ => rfl)
  -- family-3 regrouping of the `P₂(q)` third term
  have hV3 : ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff j
            * queryErr n q R (famC1 hn u v i j) (u, v) f))
      = ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
          * ((negDist n q).condDiff j
            * queryErr n q R (famC3 hn u v j i) (u, v) f)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      sum_famS3_bij (fun i => jNormSq ((negDist n q).condDiff (j.1, i.2)
          * ((negDist n q).condDiff j
            * queryErr n q R (famC1 hn u v i j) (u, v) f)))
        (fun k => jNormSq ((negDist n q).condDiff k
          * ((negDist n q).condDiff j
            * queryErr n q R (famC3 hn u v j k) (u, v) f)))
        (fun i _ => rfl)
  calc
    ∑ C ∈ rectThrough (u, v), jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
          (fun x : (negDist n q).Supp => x.1)
          (elevenMap n q C * rectAvg n q R C) (u, v) * f)
        ≤ ∑ p ∈ famA u v ×ˢ famA' u v, jNormSq
            (phaseComm (fun y : (posDist n q (famC1 hn u v p.1 p.2)).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q (famC1 hn u v p.1 p.2)
                * rectAvg n q R (famC1 hn u v p.1 p.2)) (u, v) * f) :=
          sum_le_sum_comp_of_covers (famA u v ×ˢ famA' u v)
            (fun p => famC1 hn u v p.1 p.2) (rectThrough (u, v))
            (fun C => jNormSq (phaseComm (fun y : (posDist n q C).Supp => y.1)
              (fun x : (negDist n q).Supp => x.1)
              (elevenMap n q C * rectAvg n q R C) (u, v) * f))
            (fun C => jNormSq_nonneg _) hcov
    _ = ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq
          (phaseComm (fun y : (posDist n q (famC1 hn u v i j)).Supp => y.1)
            (fun x : (negDist n q).Supp => x.1)
            (elevenMap n q (famC1 hn u v i j)
              * rectAvg n q R (famC1 hn u v i j)) (u, v) * f) := by
          rw [Finset.sum_product]
    _ ≤ ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
          (408 / q.p ^ 2 *
              (jNormSq ((negDist n q).condDiff j
                  * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
                + jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
                + jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f)))
            + ((2210 + 2210 / q.p) * jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
              + ((2210 / q.p + 221 / q.p ^ 2) *
                  (jNormSq ((negDist n q).condDiff i
                      * queryErr n q R (famC1 hn u v i j) (u, v) f)
                    + jNormSq ((negDist n q).condDiff j
                      * queryErr n q R (famC1 hn u v i j) (u, v) f)
                    + jNormSq ((negDist n q).condDiff (j.1, i.2)
                      * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + 221 / q.p ^ 2 *
                    (jNormSq ((negDist n q).condDiff j
                        * ((negDist n q).condDiff i
                          * queryErr n q R (famC1 hn u v i j) (u, v) f))
                      + jNormSq ((negDist n q).condDiff (j.1, i.2)
                        * ((negDist n q).condDiff i
                          * queryErr n q R (famC1 hn u v i j) (u, v) f))
                      + jNormSq ((negDist n q).condDiff (j.1, i.2)
                        * ((negDist n q).condDiff j
                          * queryErr n q R (famC1 hn u v i j) (u, v) f)))))) :=
          Finset.sum_le_sum fun i hi =>
            Finset.sum_le_sum fun j hj => thruBlock_le hn h1 h2 hi hj f
    _ = 408 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
            + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
            + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f)))
          + ((2210 + 2210 / q.p) * ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
              jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
            + ((2210 / q.p + 221 / q.p ^ 2) * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v,
                  jNormSq ((negDist n q).condDiff i
                    * queryErr n q R (famC1 hn u v i j) (u, v) f)
                + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
                  * queryErr n q R (famC1 hn u v i j) (u, v) f))
              + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * queryErr n q R (famC1 hn u v i j) (u, v) f))
            + 221 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
                  * ((negDist n q).condDiff i
                    * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff i
                    * queryErr n q R (famC1 hn u v i j) (u, v) f)))
                + ∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff (j.1, i.2)
                  * ((negDist n q).condDiff j
                    * queryErr n q R (famC1 hn u v i j) (u, v) f))))) :=
          sum_sum_lin (famA u v) (famA' u v) (408 / q.p ^ 2) (2210 + 2210 / q.p)
            (2210 / q.p + 221 / q.p ^ 2) (221 / q.p ^ 2)
            (fun i j => jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
            (fun i j => jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
            (fun i j => jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff j * rectSmooth n q R (famC1 hn u v i j) f)))
            (fun i j => jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f))
            (fun i j => jNormSq ((negDist n q).condDiff i
              * queryErr n q R (famC1 hn u v i j) (u, v) f))
            (fun i j => jNormSq ((negDist n q).condDiff j
              * queryErr n q R (famC1 hn u v i j) (u, v) f))
            (fun i j => jNormSq ((negDist n q).condDiff (j.1, i.2)
              * queryErr n q R (famC1 hn u v i j) (u, v) f))
            (fun i j => jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i
                * queryErr n q R (famC1 hn u v i j) (u, v) f)))
            (fun i j => jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff i
                * queryErr n q R (famC1 hn u v i j) (u, v) f)))
            (fun i j => jNormSq ((negDist n q).condDiff (j.1, i.2)
              * ((negDist n q).condDiff j
                * queryErr n q R (famC1 hn u v i j) (u, v) f)))
    _ = 408 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v, jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f))
            + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i, jNormSq ((negDist n q).condDiff j
              * ((negDist n q).condDiff i * rectSmooth n q R (famC1 hn u v i j) f)))
          + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j, jNormSq ((negDist n q).condDiff i
              * ((negDist n q).condDiff j * rectSmooth n q R (famC3 hn u v j i) f)))
        + ((2210 + 2210 / q.p) * ∑ i ∈ famA u v, ∑ j ∈ famA' u v,
              jNormSq (queryErr n q R (famC1 hn u v i j) (u, v) f)
            + ((2210 / q.p + 221 / q.p ^ 2) * (∑ i ∈ famA u v, ∑ j ∈ famA' u v,
                  (jNormSq ((negDist n q).condDiff i
                      * queryErr n q R (famC1 hn u v i j) (u, v) f)
                    + jNormSq ((negDist n q).condDiff j
                      * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * queryErr n q R (famC1 hn u v i j) (u, v) f))
            + 221 / q.p ^ 2 * ((∑ i ∈ famA u v, ∑ j ∈ famA' u v,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (famC1 hn u v i j) (u, v) f))
                + ∑ i ∈ famA u v, ∑ j ∈ famS2 u v i,
                  jNormSq ((negDist n q).condDiff j
                    * ((negDist n q).condDiff i
                      * queryErr n q R (famC1 hn u v i j) (u, v) f)))
              + ∑ j ∈ famA' u v, ∑ i ∈ famS3 u v j,
                  jNormSq ((negDist n q).condDiff i
                    * ((negDist n q).condDiff j
                      * queryErr n q R (famC3 hn u v j i) (u, v) f))))) := by
      rw [hjoint, hB, hC, hU3, hV2, hV3]

end QuantumQueryProblems.FourCycle.Improved
