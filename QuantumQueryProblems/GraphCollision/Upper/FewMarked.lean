import QuantumQueryProblems.GraphCollision.Upper.BipartiteTest

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Few marked vertices in a cover

[CGKLPZ26, Lemma 2.9]. `U` is a known vertex cover of the known graph `G` on `n` vertices. The
test accepts every positive input and rejects every negative input with `|M ∩ U| ≤ k`, each with
error `ε`, using

    fewMarkedBudget n k ε = ⌈10¹³ √n (1 + k)^{1/6} (1 + ln(n + 1)) (1 + ln(1/ε))⌉

queries (`exists_fewMarkedTest`).

Construction: the bipartite graph on the labels `V × Bool` whose side `A = V × {false}` is a copy
of all vertices and whose side `B = U × {true}` is a copy of the cover, with `(u, false)`
adjacent to `(v, true)` when `G.Adj u v` and `v ∈ U`. The input is copied, `x̃ (v, c) = x v`. A
collision of `G` has an endpoint in `U`, so it gives a collision of the copy, and conversely; and
`|M̃ ∩ B| = |M ∩ U|`. The bipartite test (`exists_bipartiteTest`, with `a = n` and `b = |U| ≤ n`)
runs on the copy, and `Realizes.reindex` charges each copied label one original query. Its budget
is at most `fewMarkedBudget`: `√n + √|U| + (n²|U|k)^{1/6} ≤ 3√n (1 + k)^{1/6}` and
`1 + ln(n + |U| + 1) ≤ 2 (1 + ln(n + 1))`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the few-marked test**:
`⌈10¹³ √n (1 + k)^{1/6} (1 + ln(n + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def fewMarkedBudget (n k : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 13 * Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) * (1 + Real.log (n + 1)) *
      (1 + Real.log (1 / ε))⌉₊

/-- **The copy graph** on `V × Bool`: `(u, false) ~ (v, true)` when `G.Adj u v` and `v ∈ U`,
and symmetrically. -/
private def fm_copyGraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph (V × Bool) where
  Adj p q := (p.2 = false ∧ q.2 = true ∧ G.Adj p.1 q.1 ∧ q.1 ∈ U) ∨
    (p.2 = true ∧ q.2 = false ∧ G.Adj q.1 p.1 ∧ p.1 ∈ U)
  symm := ⟨fun p q h => by tauto⟩
  loopless := ⟨fun p h => by rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp_all⟩

/-- Adjacency in the copy graph is decidable. -/
private instance fm_decAdj (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    DecidableRel (fm_copyGraph G U).Adj :=
  fun p q => inferInstanceAs (Decidable ((p.2 = false ∧ q.2 = true ∧ G.Adj p.1 q.1 ∧ q.1 ∈ U) ∨
    (p.2 = true ∧ q.2 = false ∧ G.Adj q.1 p.1 ∧ p.1 ∈ U)))

/-- A collision of `G` is a collision of the copy, and conversely (`U` covers `G`). -/
private lemma fm_hasCollision_iff (G : SimpleGraph V) (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (x : V → Bool) :
    HasCollision G x ↔ HasCollision (fm_copyGraph G U) (x ∘ Prod.fst) := by
  constructor
  · rintro ⟨u, v, huv, hxu, hxv⟩
    rcases hU u v huv with hu | hv
    · exact ⟨(v, false), (u, true), Or.inl ⟨rfl, rfl, huv.symm, hu⟩, hxv, hxu⟩
    · exact ⟨(u, false), (v, true), Or.inl ⟨rfl, rfl, huv, hv⟩, hxu, hxv⟩
  · rintro ⟨p, q, hpq, hxp, hxq⟩
    rcases hpq with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · exact ⟨p.1, q.1, h, hxp, hxq⟩
    · exact ⟨q.1, p.1, h, hxq, hxp⟩

/-- The marked copies of `U` are the copies of the marked labels of `U`. -/
private lemma fm_card_marked (U : Finset V) (x : V → Bool) :
    (U ×ˢ ({true} : Finset Bool) ∩ marked (x ∘ Prod.fst)).card = (U ∩ marked x).card := by
  have h : U ×ˢ ({true} : Finset Bool) ∩ marked (x ∘ Prod.fst) =
      (U ∩ marked x) ×ˢ ({true} : Finset Bool) := by
    ext ⟨v, c⟩
    simp only [marked, mem_inter, mem_product, mem_singleton, mem_filter, mem_univ, true_and,
      Function.comp_apply]
    tauto
  rw [h, card_product, card_singleton, mul_one]

/-- `√n + √b + (n² b k)^{1/6} ≤ 3 √n (1 + k)^{1/6}` for `b ≤ n`. -/
private lemma fm_sum_le {n b : ℕ} (hb : b ≤ n) (k : ℕ) :
    Real.sqrt n + Real.sqrt b + ((n : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤
      3 * (Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6)) := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : 1 ≤ (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast hb
  have hsq : Real.sqrt b ≤ Real.sqrt n := Real.sqrt_le_sqrt hbn
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h3 : ((n : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤
      Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) := by
    have hle : (n : ℝ) ^ 2 * b * k ≤ (n : ℝ) ^ 3 * (1 + k) := by
      have h1 : (n : ℝ) ^ 2 * b * k ≤ (n : ℝ) ^ 2 * n * (1 + k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbn (by positivity)) (by linarith) hk0
          (by positivity)
      calc (n : ℝ) ^ 2 * b * k ≤ (n : ℝ) ^ 2 * n * (1 + k) := h1
        _ = (n : ℝ) ^ 3 * (1 + k) := by ring
    calc ((n : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) ≤ ((n : ℝ) ^ 3 * (1 + k)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = ((n : ℝ) ^ 3) ^ ((1 : ℝ) / 6) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
          norm_num
  have h4 := mul_le_mul_of_nonneg_left hk1 hsn
  rw [mul_one] at h4
  linarith

/-- `1 + ln(n + b + 1) ≤ 2 (1 + ln(n + 1))` for `b ≤ n`. -/
private lemma fm_log_le {n b : ℕ} (hb : b ≤ n) :
    1 + Real.log ((n : ℝ) + b + 1) ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) := by
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast hb
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have h1 : Real.log ((n : ℝ) + b + 1) ≤ Real.log (2 * ((n : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

/-- **The bipartite budget on the copy is at most the few-marked budget** (`b ≤ n`). -/
private lemma fm_budget_le {n b : ℕ} (hb : b ≤ n) (k : ℕ) (ε : ℝ) :
    bipartiteBudget n b k ε ≤ fewMarkedBudget n k ε := by
  unfold bipartiteBudget fewMarkedBudget
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have hY0 : 0 ≤ 1 + Real.log ((n : ℝ) + b + 1) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + b + 1)
    linarith
  have hZ0 : 0 ≤ 1 + Real.log ((n : ℝ) + 1) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1)
    linarith
  rcases lt_or_ge (1 + Real.log (1 / ε)) 0 with hL | hL
  · rw [Nat.ceil_eq_zero.mpr]
    · exact Nat.zero_le _
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hL.le
  · apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ hL
    have hK0 : 0 ≤ Real.sqrt n * (1 + (k : ℝ)) ^ ((1 : ℝ) / 6) := by positivity
    have h1 := mul_le_mul (fm_sum_le hb k) (fm_log_le hb) hY0 (by positivity)
    nlinarith [mul_nonneg hK0 hZ0]

/-- Padding: a realized law is realized with any larger budget (copy of the library's private
`prg_realizes_mono`). -/
private lemma fm_realizes_mono {q q' : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, _, _, A, hA⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q n, fun a o => by
    rw [padAlg_prob]; exact hA a o⟩

private theorem fm_exists_fewMarkedTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (fewMarkedBudget (Fintype.card V) k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (U ∩ marked x).card ≤ k)
        ε := by
  have hAB : ∀ u v, (fm_copyGraph G U).Adj u v →
      u ∈ (univ ×ˢ {false} : Finset (V × Bool)) ∧ v ∈ U ×ˢ ({true} : Finset Bool) ∨
        u ∈ U ×ˢ ({true} : Finset Bool) ∧ v ∈ (univ ×ˢ {false} : Finset (V × Bool)) := by
    rintro ⟨u, c⟩ ⟨v, d⟩ h
    rcases h with ⟨h1, h2, -, hv⟩ | ⟨h1, h2, -, hu⟩
    · left
      simp_all
    · right
      simp_all
  obtain ⟨P', hP', hlaw⟩ := exists_bipartiteTest (fm_copyGraph G U) _ _ hAB k hε0
  have hR := hP'.reindex Prod.fst
  have hA' : (univ ×ˢ {false} : Finset (V × Bool)).card = Fintype.card V := by simp
  have hB' : (U ×ˢ ({true} : Finset Bool)).card = U.card := by simp
  rw [hA', hB'] at hR
  refine ⟨fun x o => P' (x ∘ Prod.fst) o,
    fm_realizes_mono hR (fm_budget_le (card_le_univ U) k ε), ?_, ?_⟩
  · intro x hx
    exact hlaw.1 _ ((fm_hasCollision_iff G U hU x).mp hx)
  · rintro x ⟨hx, hk⟩
    refine hlaw.2 _ ⟨fun h => hx ((fm_hasCollision_iff G U hU x).mpr h), ?_⟩
    rw [fm_card_marked]
    exact hk

/-- **Few marked vertices in a cover** [CGKLPZ26, Lemma 2.9]: if `U` covers every edge of `G`,
one algorithm with `fewMarkedBudget n k ε` queries accepts every positive input and rejects
every negative input with `|M ∩ U| ≤ k`, each with probability at least `1 − ε`. -/
theorem exists_fewMarkedTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (fewMarkedBudget (Fintype.card V) k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (U ∩ marked x).card ≤ k)
        ε := by
  exact fm_exists_fewMarkedTest G U hU k hε0

end QuantumQueryProblems.GraphCollision.Upper
