import QuantumQueryProblems.GraphCollision.Upper.CoverTest
import QuantumQueryProblems.GraphCollision.Upper.Estimation
import QuantumQueryProblems.GraphCollision.Upper.LeastSquares

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Piece reduction

[CGKLPZ26, Section 4.2: Lemma 4.4, and Lemma 4.7 with Algorithm 9]. `n = |V|`; `ln` is
`Real.log`; `Realizes id q P` is one algorithm, chosen before the input, with exactly `q`
value-oracle queries and outcome law `P`.

* `exists_sampleSides` (Lemma 4.4): marked-neighbourhood sampling (Lemma 4.1) on both sides `A`
  and `B` of a graph, with declared count bounds `R_A`, `R_B`, thresholds `θ_A`, `θ_B` and error
  `ε/2` each. A reported collision is always real; on a positive input a collision is reported or
  survives, except with probability `ε`; and if `|A ∩ M| ≤ R_A` and `|B ∩ M| ≤ R_B`, then, except
  with probability `ε`, a collision is reported or every vertex has at most `θ_A` marked
  neighbours in `A` and at most `θ_B` in `B` in the residual graph. (For a piece of Appendix C,
  `piece_bounds` supplies `R_A = a p`, `R_B = b p` with `p = min(1, γℓ/m)` when its marked volume
  is at most `ℓ`, on the original active side sets, before any deletion; deletions change neither
  those sets nor their marked counts.)
* `exists_reduceVolume` (Lemma 4.7): Algorithm 9 on a bipartite graph with disjoint sides `A`, `B`
  of sizes `a`, `b`, degrees at most `d_A ≥ 1`, `d_B ≥ 1`, and `m` edges, with parameters
  `p ≥ 0`, `θ_A, θ_B, δ, τ_A, τ_B, s_A, s_B > 0`, `v_A = 2 s_A θ_A d_A ≤ δ²`,
  `v_B = 2 s_B θ_B d_B ≤ δ²`. Its output is `none` (**Yes**) or an edge list `E' ⊆ E(G)`
  (the retained graph `edgeGraph E'`). With `reduceBudget` queries on **every** execution:
  on a positive input a collision is reported or survives in `edgeGraph E'`, except with
  probability `ε`; and on a negative input with `|A ∩ M| ≤ a p` and `|B ∩ M| ≤ b p`, except with
  probability `ε`, the routine returns some `E'` whose marked volume is at most
  `a τ_A + b τ_B + 4 √(26 a b p δ)`.

Algorithm 9 (each of its seven calls with error `ε/7`):
1. sample marked neighbourhoods on `A` (count bound `a p`, threshold `θ_A`) and on `B` (`b p`,
   `θ_B`) (Lemma 4.4 with total error `2ε/7`, so `ε/7` per side); report a collision if found;
2. extract dense regions for the rows of `A`, then of `B` (Lemma 4.5); report a collision if a
   test accepts;
3. estimate the common-neighbour sums of each side (Lemma 4.6, sharp budget, count bounds `a p`,
   `b p`, `v_A`, `v_B`), giving `|e_v| ≤ η = 26 δ` on `A ∪ B` on a good execution;
4. `S = psiMin` for `k_A = a p`, `k_B = b p` and `P = thresholdSet S A B τ_A τ_B` (Lemma 4.3);
5. test the edges with an endpoint outside `P` with the cover test (Lemma 2.7), cover `V \ P` and
   bound `⌊b_out⌋`, `b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)` (`reduceCover`: Lemma 4.3's outside
   cover bound with `η = 26 δ`); report a collision if it accepts;
6. return the edges of `G[P]` (the current graph with every vertex outside `P` isolated).

**Changes from the paper.** (1) **No timeout.** The paper returns **Yes** when a global budget is
exceeded, because its cost bound holds only on good negative executions within the count bounds.
Here every call has a fixed budget on every execution (declared count bounds in Lemmas 4.1 and
4.6, known data in Lemma 4.5, a declared volume bound in Lemma 2.7, a cover of size at most `n`),
so the budget, `reduceBudget`, holds on every execution and no cutoff is needed; acceptance on
positive inputs needs no count bound. (2) Ambient size `n` in two local budgets, a chosen weaker
form: the sampling terms carry `√n` (Lemma 4.1 on the whole vertex type) instead of `√(a + b)`,
and the cover test is padded to a cover of size `n` (`coverBudget n n …`) instead of `|V \ P|`.
In Lemma 4.8 every piece cost is compared with `t ≥ √n`, which absorbs both. (3) Explicit
constants: `η = 26 δ`, `c_0 = 104`, error `ε/7` per call.

**Proof structure.** Lemma 4.4 is a two-call program (`exists_sampleNbr` on `A`, then on the
residual graph for `B`). Algorithm 9 is one program `rvProg` over its data `RvData` (the budgets
and outcome laws of the seven calls as functions of the earlier outcomes, and the known output
map). Its budget, its support and the two error compositions are proved once, generically over
the data; the assembly instantiates the data with Lemmas 4.4–4.6 and 2.7 and discharges the
promises: on positive inputs a lost collision is detected by a test (the extraction tests, or the
cover test on the edges with an endpoint outside `P`); on negative inputs within the count bounds
the six error allowances add to `ε`, and Lemma 4.3 gives both the retained bound and the cover
test's negative promise.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The outside-cover bound** of Algorithm 9 [CGKLPZ26, Lemmas 4.3 and 4.7]:
`b_out = 104 p δ (d_A b/τ_A² + d_B a/τ_B²)` (Lemma 4.3's `4 p η (…)` with `η = 26 δ`). -/
noncomputable def reduceCover (a b dA dB : ℕ) (p δ τA τB : ℝ) : ℝ :=
  104 * p * δ * (dA * b / τA ^ 2 + dB * a / τB ^ 2)

/-- **The budget of Algorithm 9** [CGKLPZ26, Lemma 4.7]: the sum of its seven calls with error
`ε/7` each — sampling on both sides (count bounds `a p`, `b p`), extraction on both sides,
estimation on both sides (sharp budget, `v_A = 2 s_A θ_A d_A`, `v_B = 2 s_B θ_B d_B`), and the
cover test with a cover of size at most `n` and bound `⌊b_out⌋`. -/
noncomputable def reduceBudget (n a b m dA dB : ℕ) (p θA θB δ τA τB sA sB ε : ℝ) : ℕ :=
  sampleNbrBudget n a (a * p) θA (ε / 7) + sampleNbrBudget n b (b * p) θB (ε / 7) +
    extractBudget n m sA θA θB dA δ (ε / 7) + extractBudget n m sB θB θA dB δ (ε / 7) +
    sharpEstimateBudget n a (a * p) (2 * sA * θA * dA) δ (ε / 7) +
    sharpEstimateBudget n b (b * p) (2 * sB * θB * dB) δ (ε / 7) +
    coverBudget n n ⌊reduceCover a b dA dB p δ τA τB⌋₊ (ε / 7)

/-! ## Lemma 4.4: sampling on both sides -/

/-- A realized law has total mass one (copy of `dc_sum_eq_one`). -/
private lemma ss_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-- A sum of the complementary part (copy of `dc_sum_ite_compl`). -/
private lemma ss_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- Isolating twice is isolating the union (copy of `dc_isolate_isolate_adj`). -/
private lemma ss_isolate_isolate_adj (G : SimpleGraph V) (D D' : Finset V) (u v : V) :
    (isolate (isolate G D) D').Adj u v ↔ (isolate G (D ∪ D')).Adj u v := by
  change (G.Adj u v ∧ u ∉ D ∧ v ∉ D) ∧ u ∉ D' ∧ v ∉ D' ↔ G.Adj u v ∧ u ∉ D ∪ D' ∧ v ∉ D ∪ D'
  simp only [mem_union]
  tauto

/-- Collisions after isolating twice (copy of `dc_hc_isolate_isolate`). -/
private lemma ss_hc_isolate_isolate (G : SimpleGraph V) (D D' : Finset V) (x : V → Bool) :
    HasCollision (isolate (isolate G D) D') x ↔ HasCollision (isolate G (D ∪ D')) x := by
  simp only [HasCollision, ss_isolate_isolate_adj]

/-- The neighbour bound after isolating twice (from `dc_nbr_isolate_isolate`). -/
private lemma ss_nbr_isolate_isolate (G : SimpleGraph V) [DecidableRel G.Adj]
    (D D' S : Finset V) (x : V → Bool) (θ : ℝ) :
    NbrBounded (isolate (isolate G D) D') S x θ ↔ NbrBounded (isolate G (D ∪ D')) S x θ := by
  have h : ∀ u, markedNbrs (isolate (isolate G D) D') S x u =
      markedNbrs (isolate G (D ∪ D')) S x u := fun u => by
    ext v
    simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset, ss_isolate_isolate_adj]
  simp only [NbrBounded, h]

/-- The neighbour bound survives isolating more vertices. -/
private lemma ss_nbr_mono (G : SimpleGraph V) [DecidableRel G.Adj] {D D' S : Finset V}
    (hD : D ⊆ D') {x : V → Bool} {θ : ℝ} (h : NbrBounded (isolate G D) S x θ) :
    NbrBounded (isolate G D') S x θ := fun u => by
  refine le_trans ?_ (h u)
  refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
  simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset] at hv ⊢
  exact ⟨⟨hv.1.1, fun h' => hv.1.2.1 (hD h'), fun h' => hv.1.2.2 (hD h')⟩, hv.2⟩

/-- The two-call program: sample with `P₁`; on `some D₁`, sample with `P₂ D₁` and return
`some (D₁ ∪ D₂)`; `none` from either call is returned. -/
private noncomputable def ss_prog {q₁ q₂ : ℕ} {P₁ : (V → Bool) → Option (Finset V) → ℝ}
    (h₁ : Realizes (id : (V → Bool) → V → Bool) q₁ P₁)
    {P₂ : Finset V → (V → Bool) → Option (Finset V) → ℝ}
    (h₂ : ∀ D, Realizes (id : (V → Bool) → V → Bool) q₂ (P₂ D)) :
    Prog V Bool (Option (Finset V)) :=
  .call (Option (Finset V)) q₁ P₁ h₁ fun o => match o with
    | none => .ret none
    | some D₁ => .call (Option (Finset V)) q₂ (P₂ D₁) (h₂ D₁) fun o' => match o' with
      | none => .ret none
      | some D₂ => .ret (some (D₁ ∪ D₂))

/-- The budget of the two-call program. -/
private lemma ss_budget {q₁ q₂ : ℕ} {P₁ : (V → Bool) → Option (Finset V) → ℝ}
    (h₁ : Realizes (id : (V → Bool) → V → Bool) q₁ P₁)
    {P₂ : Finset V → (V → Bool) → Option (Finset V) → ℝ}
    (h₂ : ∀ D, Realizes (id : (V → Bool) → V → Bool) q₂ (P₂ D)) :
    (ss_prog h₁ h₂).budget = q₁ + q₂ := by
  simp only [ss_prog, Prog.budget_call]
  congr 1
  refine le_antisymm (Finset.sup_le fun o _ => ?_) (Finset.le_sup_of_le (mem_univ (some ∅)) ?_)
  · rcases o with _ | D
    · exact Nat.zero_le _
    · refine (Nat.add_le_add_left (Finset.sup_le fun o _ => ?_) q₂).trans_eq (add_zero q₂)
      rcases o with _ | _ <;> exact le_rfl
  · simp [Prog.budget]

/-- The mass of `none`. -/
private lemma ss_law_none {q₁ q₂ : ℕ} {P₁ : (V → Bool) → Option (Finset V) → ℝ}
    (h₁ : Realizes (id : (V → Bool) → V → Bool) q₁ P₁)
    {P₂ : Finset V → (V → Bool) → Option (Finset V) → ℝ}
    (h₂ : ∀ D, Realizes (id : (V → Bool) → V → Bool) q₂ (P₂ D)) (x : V → Bool) :
    (ss_prog h₁ h₂).law x none = P₁ x none + ∑ D, P₁ x (some D) * P₂ D x none := by
  simp [ss_prog, Prog.law_call, Fintype.sum_option, Prog.law]

open Classical in
/-- The bad mass of a sampling call: the outcomes `some D` with `¬ K D`. -/
private lemma ss_bad {q : ℕ} {P : (V → Bool) → Option (Finset V) → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) (K : Finset V → Prop)
    [DecidablePred K] {e : ℝ} (hK : 1 - e ≤ P x none + ∑ D, if K D then P x (some D) else 0) :
    ∑ o, (if (∀ D, o = some D → K D) then 0 else P x o) ≤ e := by
  have h1 := ss_sum_eq_one h x
  rw [Fintype.sum_option] at h1 ⊢
  simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
    forall_eq', zero_add]
  rw [ss_sum_ite_compl]
  linarith

open Classical in
/-- **Error composition** for the two-call program: if the first call loses `K` with mass at
most `e`, and after `some D` with `K D` the second call loses `Q (D ∪ ·)` with mass at most
`e`, then the program reports or returns a set satisfying `Q`, except with mass `e + e`. -/
private lemma ss_pos {q₁ q₂ : ℕ} {P₁ : (V → Bool) → Option (Finset V) → ℝ}
    (h₁ : Realizes (id : (V → Bool) → V → Bool) q₁ P₁)
    {P₂ : Finset V → (V → Bool) → Option (Finset V) → ℝ}
    (h₂ : ∀ D, Realizes (id : (V → Bool) → V → Bool) q₂ (P₂ D)) (x : V → Bool)
    (K Q : Finset V → Prop) [DecidablePred K] [DecidablePred Q] {e : ℝ} (he : 0 ≤ e)
    (hS₁ : 1 - e ≤ P₁ x none + ∑ D, if K D then P₁ x (some D) else 0)
    (hS₂ : ∀ D, K D →
      1 - e ≤ P₂ D x none + ∑ D', if Q (D ∪ D') then P₂ D x (some D') else 0) :
    1 - (e + e) ≤ (ss_prog h₁ h₂).law x none +
      ∑ D, if Q D then (ss_prog h₁ h₂).law x (some D) else 0 := by
  have key : ∑ o, (if (∀ D, o = some D → Q D) then 0 else (ss_prog h₁ h₂).law x o) ≤ e + e := by
    unfold ss_prog
    refine Prog.bad_call_le x (fun o => ∀ D, o = some D → K D) _ he (ss_bad h₁ x K hS₁) ?_
    rintro (_ | D) hD
    · simpa [Prog.law] using he
    · refine (Prog.bad_call_le x (fun o => ∀ D', o = some D' → Q (D ∪ D')) _ le_rfl
        (ss_bad (h₂ D) x _ (hS₂ D (hD D rfl))) ?_).trans (by simp)
      rintro (_ | D') hD'
      · simp [Prog.law]
      · refine (Finset.sum_eq_zero fun o _ => ?_).le
        by_cases ho : o = some (D ∪ D')
        · simp [ho, hD' D' rfl]
        · simp [Prog.law, ho]
  have h2 := Prog.sum_law x (ss_prog h₁ h₂)
  rw [Fintype.sum_option] at key h2
  simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
    forall_eq', zero_add] at key
  rw [ss_sum_ite_compl] at key
  linarith

open Classical in
/-- **Sampling on both sides** [CGKLPZ26, Lemma 4.4]: Lemma 4.1 on `A` (count bound `R_A`,
threshold `θ_A`) and then on `B` (`R_B`, `θ_B`), each with error `ε/2`; `none` reports a
collision, `some D` returns the residual graph `isolate G D`. A reported collision is real; on a
positive input a collision is reported or survives, except with probability `ε`; and if
`|A ∩ M| ≤ R_A` and `|B ∩ M| ≤ R_B`, then, except with probability `ε`, a collision is reported or
every vertex has at most `θ_A` marked neighbours in `A` and at most `θ_B` in `B`. -/
private theorem ss_exists_sampleSides (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (RA RB : ℝ) {θA θB ε : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (sampleNbrBudget (Fintype.card V) A.card RA θA (ε / 2) +
          sampleNbrBudget (Fintype.card V) B.card RB θB (ε / 2)) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ RA → ((B ∩ marked x).card : ℝ) ≤ RB →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) A x θA ∧
          NbrBounded (isolate G D) B x θB then P x (some D) else 0 := by
  obtain ⟨P₁, h₁, hn₁, hp₁, hc₁⟩ := exists_sampleNbr G A RA hθA (half_pos hε0)
  choose P₂ h₂ hn₂ hp₂ hc₂ using fun D : Finset V =>
    exists_sampleNbr (isolate G D) B RB hθB (half_pos hε0)
  have he := (half_pos hε0).le
  refine ⟨fun x o => (ss_prog h₁ h₂).law x o, ss_budget h₁ h₂ ▸ (ss_prog h₁ h₂).realizes,
    fun x hx => ?_, fun x hx => ?_, fun x hA hB => ?_⟩
  · have h0 : ∀ D, P₂ D x none = 0 := fun D => hn₂ D x fun h =>
      hx (h.mono (fun _ _ huv => huv.1 : isolate G D ≤ G))
    simp [ss_law_none, hn₁ x hx, h0]
  · have := ss_pos h₁ h₂ x (fun D => HasCollision (isolate G D) x)
      (fun D => HasCollision (isolate G D) x) he (hp₁ x hx)
      fun D hD => (hp₂ D x hD).trans_eq (by simp only [ss_hc_isolate_isolate])
    rwa [add_halves] at this
  · have := ss_pos h₁ h₂ x (fun D => NbrBounded (isolate G D) A x θA)
      (fun D => NbrBounded (isolate G D) A x θA ∧ NbrBounded (isolate G D) B x θB) he (hc₁ x hA)
      fun D hD => (hc₂ D x hB).trans_eq (by
        simp only [ss_nbr_isolate_isolate, ss_nbr_mono G subset_union_left hD, true_and])
    rwa [add_halves] at this

open Classical in
/-- **Sampling on both sides** [CGKLPZ26, Lemma 4.4]: Lemma 4.1 on `A` (count bound `R_A`,
threshold `θ_A`) and then on `B` (`R_B`, `θ_B`), each with error `ε/2`; `none` reports a
collision, `some D` returns the residual graph `isolate G D`. A reported collision is real; on a
positive input a collision is reported or survives, except with probability `ε`; and if
`|A ∩ M| ≤ R_A` and `|B ∩ M| ≤ R_B`, then, except with probability `ε`, a collision is reported or
every vertex has at most `θ_A` marked neighbours in `A` and at most `θ_B` in `B`. -/
theorem exists_sampleSides (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (RA RB : ℝ) {θA θB ε : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset V) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (sampleNbrBudget (Fintype.card V) A.card RA θA (ε / 2) +
          sampleNbrBudget (Fintype.card V) B.card RB θB (ε / 2)) P ∧
      (∀ x, ¬ HasCollision G x → P x none = 0) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ D, if HasCollision (isolate G D) x then P x (some D) else 0) ∧
      ∀ x, ((A ∩ marked x).card : ℝ) ≤ RA → ((B ∩ marked x).card : ℝ) ≤ RB →
        1 - ε ≤ P x none + ∑ D, if NbrBounded (isolate G D) A x θA ∧
          NbrBounded (isolate G D) B x θB then P x (some D) else 0 := by
  exact ss_exists_sampleSides G A B RA RB hθA hθB hε0

/-! ## Algorithm 9 as a program over its data -/

/-- **The data of Algorithm 9**: the budgets and outcome laws of its seven calls as
functions of the earlier outcomes (the set `D` returned by sampling, the glued estimate `z`), the
side `A` used to glue the two side estimates, and the retained edge list. -/
private structure RvData (V : Type) [Fintype V] [DecidableEq V] where
  /-- The side whose estimates come from the first estimation. -/
  A : Finset V
  /-- The sampling budget. -/
  qS : ℕ
  /-- The sampling law: `none` reports a collision, `some D` continues on `isolate G D`. -/
  S : (V → Bool) → Option (Finset V) → ℝ
  /-- The sampling realization. -/
  hS : Realizes (id : (V → Bool) → V → Bool) qS S
  /-- The budget of the extraction test on `A`. -/
  qXA : ℕ
  /-- The extraction test on `A` after sampling returned `D` (`true` reports a collision). -/
  XA : Finset V → (V → Bool) → Bool → ℝ
  /-- Its realizations. -/
  hXA : ∀ D, Realizes (id : (V → Bool) → V → Bool) qXA (XA D)
  /-- The budget of the extraction test on `B`. -/
  qXB : ℕ
  /-- The extraction test on `B` after sampling returned `D` (`true` reports a collision). -/
  XB : Finset V → (V → Bool) → Bool → ℝ
  /-- Its realizations. -/
  hXB : ∀ D, Realizes (id : (V → Bool) → V → Bool) qXB (XB D)
  /-- The outcome types of the estimation on `A`. -/
  OA : Finset V → Type
  /-- They are finite. -/
  [fOA : ∀ D, Fintype (OA D)]
  /-- They have decidable equality. -/
  [dOA : ∀ D, DecidableEq (OA D)]
  /-- The estimates on `A`. -/
  zA : ∀ D, OA D → V → ℝ
  /-- The budget of the estimation on `A`. -/
  qEA : ℕ
  /-- The estimation laws on `A`. -/
  EA : ∀ D, (V → Bool) → OA D → ℝ
  /-- Their realizations. -/
  hEA : ∀ D, Realizes (id : (V → Bool) → V → Bool) qEA (EA D)
  /-- The outcome types of the estimation on `B`. -/
  OB : Finset V → Type
  /-- They are finite. -/
  [fOB : ∀ D, Fintype (OB D)]
  /-- They have decidable equality. -/
  [dOB : ∀ D, DecidableEq (OB D)]
  /-- The estimates on `B`. -/
  zB : ∀ D, OB D → V → ℝ
  /-- The budget of the estimation on `B`. -/
  qEB : ℕ
  /-- The estimation laws on `B`. -/
  EB : ∀ D, (V → Bool) → OB D → ℝ
  /-- Their realizations. -/
  hEB : ∀ D, Realizes (id : (V → Bool) → V → Bool) qEB (EB D)
  /-- The budget of the cover test. -/
  qC : ℕ
  /-- The cover test after `D` with glued estimate `z` (`true` reports a collision). -/
  C : Finset V → (V → ℝ) → (V → Bool) → Bool → ℝ
  /-- Its realizations. -/
  hC : ∀ D z, Realizes (id : (V → Bool) → V → Bool) qC (C D z)
  /-- The retained edge list after `D` with glued estimate `z`. -/
  out : Finset V → (V → ℝ) → Finset (Sym2 V)

attribute [instance] RvData.fOA RvData.dOA RvData.fOB RvData.dOB

/-- **The glued estimate**: `z_A` on `A`, `z_B` elsewhere. -/
private def rvGlue (A : Finset V) (zA zB : V → ℝ) (v : V) : ℝ := if v ∈ A then zA v else zB v

/-- **Algorithm 9** over its data: sample (report on `none`); test the extraction
on `A`, then on `B` (report if a test accepts); estimate on `A`, then on `B`; run the cover test
with the glued estimate (report if it accepts); return the retained edge list. -/
private noncomputable def rvProg (Dt : RvData V) : Prog V Bool (Option (Finset (Sym2 V))) :=
  .call (Option (Finset V)) Dt.qS Dt.S Dt.hS fun o =>
    match o with
    | none => .ret none
    | some D =>
      .call Bool Dt.qXA (Dt.XA D) (Dt.hXA D) fun bA =>
        if bA then .ret none else
          .call Bool Dt.qXB (Dt.XB D) (Dt.hXB D) fun bB =>
            if bB then .ret none else
              .call (Dt.OA D) Dt.qEA (Dt.EA D) (Dt.hEA D) fun oA =>
                .call (Dt.OB D) Dt.qEB (Dt.EB D) (Dt.hEB D) fun oB =>
                  .call Bool Dt.qC (Dt.C D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)))
                    (Dt.hC D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB))) fun bC =>
                      if bC then .ret none
                      else .ret (some (Dt.out D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB))))

/-! ## The nodes of Algorithm 9 -/

/-- The cover-test node of Algorithm 9 after `D` with glued estimate `z`. -/
private noncomputable def rp_nC (Dt : RvData V) (D : Finset V) (z : V → ℝ) :
    Prog V Bool (Option (Finset (Sym2 V))) :=
  .call Bool Dt.qC (Dt.C D z) (Dt.hC D z) fun bC =>
    if bC then .ret none else .ret (some (Dt.out D z))

/-- The two estimation nodes of Algorithm 9 after `D`, followed by the cover-test node. -/
private noncomputable def rp_nE (Dt : RvData V) (D : Finset V) :
    Prog V Bool (Option (Finset (Sym2 V))) :=
  .call (Dt.OA D) Dt.qEA (Dt.EA D) (Dt.hEA D) fun oA =>
    .call (Dt.OB D) Dt.qEB (Dt.EB D) (Dt.hEB D) fun oB =>
      rp_nC Dt D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB))

/-- The extraction-test node on `B` of Algorithm 9 after `D`. -/
private noncomputable def rp_nXB (Dt : RvData V) (D : Finset V) :
    Prog V Bool (Option (Finset (Sym2 V))) :=
  .call Bool Dt.qXB (Dt.XB D) (Dt.hXB D) fun bB => if bB then .ret none else rp_nE Dt D

/-- The extraction-test node on `A` of Algorithm 9 after `D`. -/
private noncomputable def rp_nXA (Dt : RvData V) (D : Finset V) :
    Prog V Bool (Option (Finset (Sym2 V))) :=
  .call Bool Dt.qXA (Dt.XA D) (Dt.hXA D) fun bA => if bA then .ret none else rp_nXB Dt D

/-- `rvProg` is the sampling call followed by the extraction-test node on `A`. -/
private lemma rp_prog_eq (Dt : RvData V) :
    rvProg Dt = .call (Option (Finset V)) Dt.qS Dt.S Dt.hS fun o =>
      match o with
      | none => .ret none
      | some D => rp_nXA Dt D := rfl

/-! ## The budget -/

/-- The budget of a call whose continuations all have budget at most `c`. -/
private lemma rp_budget_call_le {O O' : Type} [Fintype O'] [DecidableEq O'] {q : ℕ}
    {P : (V → Bool) → O' → ℝ} {hP : Realizes (id : (V → Bool) → V → Bool) q P}
    {k : O' → Prog V Bool O} {c : ℕ} (hk : ∀ o', (k o').budget ≤ c) :
    (Prog.call O' q P hP k).budget ≤ q + c := by
  rw [Prog.budget_call]
  exact Nat.add_le_add_left (Finset.sup_le fun o' _ => hk o') q

/-- The budget of a branch whose `true` side returns. -/
private lemma rp_budget_ite {O : Type} (b : Bool) (r : O) (k : Prog V Bool O) :
    (if b then Prog.ret r else k).budget ≤ k.budget := by
  cases b <;> simp [Prog.budget]

/-- **The budget of Algorithm 9** is at most the sum of its call budgets. -/
private theorem rp_rv_budget (Dt : RvData V) :
    (rvProg Dt).budget ≤ Dt.qS + Dt.qXA + Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC := by
  have hC : ∀ D z, (rp_nC Dt D z).budget ≤ Dt.qC := by
    intro D z
    rw [rp_nC]
    refine (rp_budget_call_le (c := 0) fun b => ?_).trans (by omega)
    cases b <;> simp [Prog.budget]
  have hE : ∀ D, (rp_nE Dt D).budget ≤ Dt.qEA + Dt.qEB + Dt.qC := by
    intro D
    rw [rp_nE]
    refine (rp_budget_call_le (c := Dt.qEB + Dt.qC) fun _ => ?_).trans (by omega)
    exact rp_budget_call_le fun _ => hC D _
  have hXB : ∀ D, (rp_nXB Dt D).budget ≤ Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC := by
    intro D
    rw [rp_nXB]
    refine (rp_budget_call_le (c := Dt.qEA + Dt.qEB + Dt.qC) fun b => ?_).trans (by omega)
    exact (rp_budget_ite b _ _).trans (hE D)
  have hXA : ∀ D, (rp_nXA Dt D).budget ≤ Dt.qXA + Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC := by
    intro D
    rw [rp_nXA]
    refine (rp_budget_call_le (c := Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC) fun b => ?_).trans
      (by omega)
    exact (rp_budget_ite b _ _).trans (hXB D)
  rw [rp_prog_eq]
  refine (rp_budget_call_le (c := Dt.qXA + Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC) fun o => ?_).trans
    (by omega)
  cases o with
  | none => simp [Prog.budget]
  | some D => exact hXA D

/-! ## The support -/

/-- The return of `none` has no mass on `some E'`. -/
private lemma rp_law_ret_none (x : V → Bool) (E' : Finset (Sym2 V)) :
    (Prog.ret none : Prog V Bool (Option (Finset (Sym2 V)))).law x (some E') = 0 := by
  simp [Prog.law]

/-- Support of the cover-test node. -/
private lemma rp_support_nC (Dt : RvData V) (D : Finset V) (z : V → ℝ) (x : V → Bool)
    (E' : Finset (Sym2 V)) (h : (rp_nC Dt D z).law x (some E') ≠ 0) : E' = Dt.out D z := by
  rw [rp_nC, Prog.law_call, Fintype.sum_bool] at h
  by_contra hne
  simp [Prog.law, hne] at h

/-- Support of the estimation nodes. -/
private lemma rp_support_nE (Dt : RvData V) (D : Finset V) (x : V → Bool)
    (E' : Finset (Sym2 V)) (h : (rp_nE Dt D).law x (some E') ≠ 0) : ∃ z, E' = Dt.out D z := by
  rw [rp_nE, Prog.law_call] at h
  obtain ⟨oA, -, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Prog.law_call] at hA
  obtain ⟨oB, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hA)
  exact ⟨_, rp_support_nC Dt D _ x E' (right_ne_zero_of_mul hB)⟩

/-- Support of the extraction-test node on `B`. -/
private lemma rp_support_nXB (Dt : RvData V) (D : Finset V) (x : V → Bool)
    (E' : Finset (Sym2 V)) (h : (rp_nXB Dt D).law x (some E') ≠ 0) : ∃ z, E' = Dt.out D z := by
  rw [rp_nXB, Prog.law_call, Fintype.sum_bool] at h
  simp only [↓reduceIte, Bool.false_eq_true, rp_law_ret_none, mul_zero, zero_add] at h
  exact rp_support_nE Dt D x E' (right_ne_zero_of_mul h)

/-- Support of the extraction-test node on `A`. -/
private lemma rp_support_nXA (Dt : RvData V) (D : Finset V) (x : V → Bool)
    (E' : Finset (Sym2 V)) (h : (rp_nXA Dt D).law x (some E') ≠ 0) : ∃ z, E' = Dt.out D z := by
  rw [rp_nXA, Prog.law_call, Fintype.sum_bool] at h
  simp only [↓reduceIte, Bool.false_eq_true, rp_law_ret_none, mul_zero, zero_add] at h
  exact rp_support_nXB Dt D x E' (right_ne_zero_of_mul h)

/-- **Support**: every returned edge list is `out D z` for some `D` and `z`. -/
private theorem rp_rv_support (Dt : RvData V) (x : V → Bool) (E' : Finset (Sym2 V))
    (h : (rvProg Dt).law x (some E') ≠ 0) : ∃ D z, E' = Dt.out D z := by
  rw [rp_prog_eq, Prog.law_call] at h
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  cases o with
  | none => simp [Prog.law] at ho
  | some D => exact ⟨D, rp_support_nXA Dt D x E' (right_ne_zero_of_mul ho)⟩

/-! ## Positive composition -/

/-- A return of a correct value has no bad mass. -/
private lemma rp_bad_ret {O : Type} [Fintype O] [DecidableEq O] (x : V → Bool)
    (Corr : O → Prop) [DecidablePred Corr] {r : O} (hr : Corr r) :
    ∑ o, (if Corr o then 0 else (Prog.ret r : Prog V Bool O).law x o) = 0 := by
  refine Finset.sum_eq_zero fun o _ => ?_
  by_cases ho : o = r
  · subst ho
    simp [hr]
  · simp [Prog.law, ho]

/-- A call whose continuations all have bad mass at most `ε'` has bad mass at most `ε'`. -/
private lemma rp_bad_all {O O' : Type} [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']
    (x : V → Bool) {q : ℕ} {P : (V → Bool) → O' → ℝ}
    {hP : Realizes (id : (V → Bool) → V → Bool) q P} {k : O' → Prog V Bool O}
    (Corr : O → Prop) [DecidablePred Corr] {ε' : ℝ} (hε' : 0 ≤ ε')
    (hk : ∀ o', ∑ o, (if Corr o then 0 else (k o').law x o) ≤ ε') :
    ∑ o, (if Corr o then 0 else (Prog.call O' q P hP k).law x o) ≤ ε' := by
  have h := Prog.bad_call_le x (hP := hP) (k := k) (fun _ => True) Corr hε' (ε := 0)
    (by simp) fun o' _ => hk o'
  linarith

/-- A test whose accepting branch returns a correct value has at most the bad mass of its
rejecting branch. -/
private lemma rp_bad_test_le {O : Type} [Fintype O] [DecidableEq O] (x : V → Bool) {q : ℕ}
    {P : (V → Bool) → Bool → ℝ} (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (Corr : O → Prop) [DecidablePred Corr] {r : O} (hr : Corr r) (k : Prog V Bool O) {ε' : ℝ}
    (hε' : 0 ≤ ε') (hk : ∑ o, (if Corr o then 0 else k.law x o) ≤ ε') :
    ∑ o, (if Corr o then 0 else
      (Prog.call Bool q P hP fun b => if b then Prog.ret r else k).law x o) ≤ ε' := by
  refine rp_bad_all x Corr hε' fun b => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk
  · simp only [↓reduceIte, rp_bad_ret x Corr hr]
    exact hε'

/-- A test that accepts except with probability `e`, whose accepting branch returns a correct
value, has bad mass at most `e`. -/
private lemma rp_bad_test_acc {O : Type} [Fintype O] [DecidableEq O] (x : V → Bool) {q : ℕ}
    {P : (V → Bool) → Bool → ℝ} (hP : Realizes (id : (V → Bool) → V → Bool) q P)
    (Corr : O → Prop) [DecidablePred Corr] {r : O} (hr : Corr r) (k : Prog V Bool O) {e : ℝ}
    (he : 1 - e ≤ P x true) :
    ∑ o, (if Corr o then 0 else
      (Prog.call Bool q P hP fun b => if b then Prog.ret r else k).law x o) ≤ e := by
  have h := Prog.bad_call_le x (hP := hP) (k := fun b => if b then Prog.ret r else k)
    (fun b => b = true) Corr le_rfl (ε := e) ?_ ?_
  · linarith
  · have h1 := ss_sum_eq_one hP x
    rw [Fintype.sum_bool] at h1
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith
  · rintro b rfl
    simp only [↓reduceIte, rp_bad_ret x Corr hr, le_refl]

/-- Bad mass of the cover-test node. -/
private lemma rp_bad_nC (Dt : RvData V) (x : V → Bool) (Corr : Option (Finset (Sym2 V)) → Prop)
    [DecidablePred Corr] (hnone : Corr none) (D : Finset V) (z : V → ℝ) {e₄ : ℝ} (he₄ : 0 ≤ e₄)
    (hC : ¬ Corr (some (Dt.out D z)) → 1 - e₄ ≤ Dt.C D z x true) :
    ∑ o, (if Corr o then 0 else (rp_nC Dt D z).law x o) ≤ e₄ := by
  rw [rp_nC]
  by_cases hq : Corr (some (Dt.out D z))
  · exact rp_bad_test_le x (Dt.hC D z) Corr hnone _ he₄ ((rp_bad_ret x Corr hq).le.trans he₄)
  · exact rp_bad_test_acc x (Dt.hC D z) Corr hnone _ (hC hq)

/-- Bad mass of the estimation nodes. -/
private lemma rp_bad_nE (Dt : RvData V) (x : V → Bool) (Corr : Option (Finset (Sym2 V)) → Prop)
    [DecidablePred Corr] (hnone : Corr none) (D : Finset V) {e₄ : ℝ} (he₄ : 0 ≤ e₄)
    (hC : ∀ z, ¬ Corr (some (Dt.out D z)) → 1 - e₄ ≤ Dt.C D z x true) :
    ∑ o, (if Corr o then 0 else (rp_nE Dt D).law x o) ≤ e₄ := by
  rw [rp_nE]
  exact rp_bad_all x Corr he₄ fun _ => rp_bad_all x Corr he₄ fun _ =>
    rp_bad_nC Dt x Corr hnone D _ he₄ (hC _)

/-- Bad mass of the extraction-test node on `B`. -/
private lemma rp_bad_nXB (Dt : RvData V) (x : V → Bool) (Corr : Option (Finset (Sym2 V)) → Prop)
    [DecidablePred Corr] (hnone : Corr none) (D : Finset V) (KB : Prop) {e₃ e₄ : ℝ}
    (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (hXB : ¬ KB → 1 - e₃ ≤ Dt.XB D x true)
    (hC : KB → ∀ z, ¬ Corr (some (Dt.out D z)) → 1 - e₄ ≤ Dt.C D z x true) :
    ∑ o, (if Corr o then 0 else (rp_nXB Dt D).law x o) ≤ e₃ + e₄ := by
  rw [rp_nXB]
  by_cases hk : KB
  · exact (rp_bad_test_le x (Dt.hXB D) Corr hnone _ he₄
      (rp_bad_nE Dt x Corr hnone D he₄ (hC hk))).trans (by linarith)
  · exact (rp_bad_test_acc x (Dt.hXB D) Corr hnone _ (hXB hk)).trans (by linarith)

/-- Bad mass of the extraction-test node on `A`. -/
private lemma rp_bad_nXA (Dt : RvData V) (x : V → Bool) (Corr : Option (Finset (Sym2 V)) → Prop)
    [DecidablePred Corr] (hnone : Corr none) (D : Finset V) (KA KB : Prop) {e₂ e₃ e₄ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (hXA : ¬ KA → 1 - e₂ ≤ Dt.XA D x true)
    (hXB : KA → ¬ KB → 1 - e₃ ≤ Dt.XB D x true)
    (hC : KB → ∀ z, ¬ Corr (some (Dt.out D z)) → 1 - e₄ ≤ Dt.C D z x true) :
    ∑ o, (if Corr o then 0 else (rp_nXA Dt D).law x o) ≤ e₂ + e₃ + e₄ := by
  rw [rp_nXA]
  by_cases hk : KA
  · exact (rp_bad_test_le x (Dt.hXA D) Corr hnone _ (add_nonneg he₃ he₄)
      (rp_bad_nXB Dt x Corr hnone D KB he₃ he₄ (hXB hk) hC)).trans (by linarith)
  · exact (rp_bad_test_acc x (Dt.hXA D) Corr hnone _ (hXA hk)).trans (by linarith)

/-- Bad mass of Algorithm 9 on a positive input. -/
private lemma rp_bad_prog (Dt : RvData V) (x : V → Bool)
    (Corr : Option (Finset (Sym2 V)) → Prop) [DecidablePred Corr] (hnone : Corr none)
    (K KA KB : Finset V → Prop) [DecidablePred K] {e₁ e₂ e₃ e₄ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (hS : 1 - e₁ ≤ Dt.S x none + ∑ D, if K D then Dt.S x (some D) else 0)
    (hXA : ∀ D, K D → ¬ KA D → 1 - e₂ ≤ Dt.XA D x true)
    (hXB : ∀ D, KA D → ¬ KB D → 1 - e₃ ≤ Dt.XB D x true)
    (hC : ∀ D z, KB D → ¬ Corr (some (Dt.out D z)) → 1 - e₄ ≤ Dt.C D z x true) :
    ∑ o, (if Corr o then 0 else (rvProg Dt).law x o) ≤ e₁ + (e₂ + e₃ + e₄) := by
  rw [rp_prog_eq]
  classical
  refine Prog.bad_call_le x (fun o' => ∀ D, o' = some D → K D) Corr
    (add_nonneg (add_nonneg he₂ he₃) he₄) ?_ ?_
  · have h1 := ss_sum_eq_one Dt.hS x
    rw [Fintype.sum_option] at h1 ⊢
    simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
      forall_eq', zero_add]
    rw [ss_sum_ite_compl]
    linarith
  · intro o' hg
    cases o' with
    | none => exact (rp_bad_ret x Corr hnone).le.trans (add_nonneg (add_nonneg he₂ he₃) he₄)
    | some D =>
      exact rp_bad_nXA Dt x Corr hnone D (KA D) (KB D) he₂ he₃ he₄ (hXA D (hg D rfl)) (hXB D)
        fun hk z => hC D z hk

/-- **Positive composition** of Algorithm 9 (bad mass `≤ e₁ + e₂ + e₃ + e₄`). -/
private theorem rp_rv_pos (Dt : RvData V) (x : V → Bool) (K KA KB : Finset V → Prop)
    [DecidablePred K] (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] {e₁ e₂ e₃ e₄ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (hS : 1 - e₁ ≤ Dt.S x none + ∑ D, if K D then Dt.S x (some D) else 0)
    (hXA : ∀ D, K D → ¬ KA D → 1 - e₂ ≤ Dt.XA D x true)
    (hXB : ∀ D, KA D → ¬ KB D → 1 - e₃ ≤ Dt.XB D x true)
    (hC : ∀ D z, KB D → ¬ Q (Dt.out D z) → 1 - e₄ ≤ Dt.C D z x true) :
    1 - (e₁ + e₂ + e₃ + e₄) ≤ (rvProg Dt).law x none +
      ∑ E', if Q E' then (rvProg Dt).law x (some E') else 0 := by
  classical
  have h1 := rp_bad_prog Dt x (fun o => ∀ E', o = some E' → Q E') (by simp) K KA KB
    he₂ he₃ he₄ hS hXA hXB fun D z hk hq => hC D z hk fun h => hq fun E' hE => by
      cases hE
      exact h
  have h2 := Prog.sum_law x (rvProg Dt)
  rw [Fintype.sum_option] at h1 h2
  simp only [reduceCtorEq, IsEmpty.forall_iff, implies_true, ↓reduceIte, Option.some.injEq,
    forall_eq', zero_add] at h1
  rw [ss_sum_ite_compl] at h1
  linarith

/-! ## Negative composition -/

/-- The mass of a realized law outside a good event of mass at least `1 - e` is at most `e`. -/
private lemma rn_bad_le {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool)
    (G : O → Prop) [DecidablePred G] {e : ℝ} (hG : 1 - e ≤ ∑ o, if G o then P x o else 0) :
    ∑ o, (if G o then 0 else P x o) ≤ e := by
  rw [ss_sum_ite_compl, ss_sum_eq_one h x]
  linarith

/-- The mass of a realized Boolean test at `true` is at most `e` when it rejects with
probability at least `1 - e`. -/
private lemma rn_bad_false {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) {e : ℝ}
    (hG : 1 - e ≤ P x false) : ∑ b, (if b = false then 0 else P x b) ≤ e := by
  refine rn_bad_le h x _ ?_
  simpa [Fintype.sum_bool] using hG

/-- A correct return has no bad mass. -/
private lemma rn_bad_ret {O : Type} [Fintype O] [DecidableEq O] (Corr : O → Prop)
    [DecidablePred Corr] (o₀ : O) (h : Corr o₀) (x : V → Bool) :
    ∑ o, (if Corr o then 0 else (Prog.ret o₀ : Prog V Bool O).law x o) ≤ 0 := by
  refine le_of_eq (Finset.sum_eq_zero fun o _ => ?_)
  simp only [Prog.law]
  split_ifs with h1 h2
  · rfl
  · subst h2
    exact absurd h h1
  · rfl

/-- **The bad mass of Algorithm 9 on negative inputs**: six error compositions along its calls. -/
private lemma rn_bad (Dt : RvData V) (x : V → Bool) (W : Finset V → Prop) [DecidablePred W]
    (GA : ∀ D, Dt.OA D → Prop) [∀ D, DecidablePred (GA D)]
    (GB : ∀ D, Dt.OB D → Prop) [∀ D, DecidablePred (GB D)]
    (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] {e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (he₅ : 0 ≤ e₅) (he₆ : 0 ≤ e₆)
    (hS : 1 - e₁ ≤ ∑ D, if W D then Dt.S x (some D) else 0)
    (hXA : ∀ D, W D → 1 - e₂ ≤ Dt.XA D x false)
    (hXB : ∀ D, W D → 1 - e₃ ≤ Dt.XB D x false)
    (hEA : ∀ D, W D → 1 - e₄ ≤ ∑ oA, if GA D oA then Dt.EA D x oA else 0)
    (hEB : ∀ D, W D → 1 - e₅ ≤ ∑ oB, if GB D oB then Dt.EB D x oB else 0)
    (hC : ∀ D oA oB, W D → GA D oA → GB D oB →
      1 - e₆ ≤ Dt.C D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)) x false)
    (hQ : ∀ D oA oB, W D → GA D oA → GB D oB →
      Q (Dt.out D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)))) :
    ∑ o, (if ∃ E', o = some E' ∧ Q E' then 0 else (rvProg Dt).law x o) ≤
      e₁ + (e₂ + (e₃ + (e₄ + (e₅ + (e₆ + 0))))) := by
  refine Prog.bad_call_le x (fun o' => ∃ D, o' = some D ∧ W D) _ (by linarith) ?_ ?_
  · refine rn_bad_le Dt.hS x _ ?_
    rw [Fintype.sum_option]
    simpa using hS
  · rintro o' ⟨D, rfl, hW⟩
    dsimp only
    refine Prog.bad_call_le x (fun b => b = false) _ (by linarith)
      (rn_bad_false (Dt.hXA D) x (hXA D hW)) ?_
    rintro b rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prog.bad_call_le x (fun b => b = false) _ (by linarith)
      (rn_bad_false (Dt.hXB D) x (hXB D hW)) ?_
    rintro b rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prog.bad_call_le x (GA D) _ (by linarith) (rn_bad_le (Dt.hEA D) x _ (hEA D hW)) ?_
    intro oA hA
    refine Prog.bad_call_le x (GB D) _ (by linarith) (rn_bad_le (Dt.hEB D) x _ (hEB D hW)) ?_
    intro oB hB
    refine Prog.bad_call_le x (fun b => b = false) _ le_rfl
      (rn_bad_false (Dt.hC D _) x (hC D oA oB hW hA hB)) ?_
    rintro b rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact rn_bad_ret _ _ ⟨_, rfl, hQ D oA oB hW hA hB⟩ x

/-- **Negative composition**: if sampling returns some `D` with `W D` except with
probability `e₁`, and after every such `D` both extraction tests reject except with probabilities
`e₂`, `e₃`, the estimations are good (`G_A`, `G_B`) except with probabilities `e₄`, `e₅`, and after
good estimates the cover test rejects except with probability `e₆` and the output satisfies `Q`,
then Algorithm 9 returns an edge list satisfying `Q` except with probability
`e₁ + ⋯ + e₆`. -/
private theorem rn_rv_neg (Dt : RvData V) (x : V → Bool) (W : Finset V → Prop) [DecidablePred W]
    (GA : ∀ D, Dt.OA D → Prop) [∀ D, DecidablePred (GA D)]
    (GB : ∀ D, Dt.OB D → Prop) [∀ D, DecidablePred (GB D)]
    (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] {e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (he₅ : 0 ≤ e₅) (he₆ : 0 ≤ e₆)
    (hS : 1 - e₁ ≤ ∑ D, if W D then Dt.S x (some D) else 0)
    (hXA : ∀ D, W D → 1 - e₂ ≤ Dt.XA D x false)
    (hXB : ∀ D, W D → 1 - e₃ ≤ Dt.XB D x false)
    (hEA : ∀ D, W D → 1 - e₄ ≤ ∑ oA, if GA D oA then Dt.EA D x oA else 0)
    (hEB : ∀ D, W D → 1 - e₅ ≤ ∑ oB, if GB D oB then Dt.EB D x oB else 0)
    (hC : ∀ D oA oB, W D → GA D oA → GB D oB →
      1 - e₆ ≤ Dt.C D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)) x false)
    (hQ : ∀ D oA oB, W D → GA D oA → GB D oB →
      Q (Dt.out D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)))) :
    1 - (e₁ + e₂ + e₃ + e₄ + e₅ + e₆) ≤
      ∑ E', if Q E' then (rvProg Dt).law x (some E') else 0 := by
  have hbad := rn_bad Dt x W GA GB Q he₂ he₃ he₄ he₅ he₆ hS hXA hXB hEA hEB hC hQ
  have h1 := Prog.sum_law x (rvProg Dt)
  rw [Fintype.sum_option] at h1 hbad
  have knone : (if ∃ E', (none : Option (Finset (Sym2 V))) = some E' ∧ Q E' then 0
      else (rvProg Dt).law x none) = (rvProg Dt).law x none := by
    simp
  have ksome : ∀ E', ((if ∃ E'', some E' = some E'' ∧ Q E'' then 0
      else (rvProg Dt).law x (some E')) + if Q E' then (rvProg Dt).law x (some E') else 0) =
      (rvProg Dt).law x (some E') := by
    intro E'
    by_cases h : Q E' <;> simp [h]
  rw [knone] at hbad
  have hsum := Finset.sum_congr rfl fun E' (_ : E' ∈ univ) => ksome E'
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-! ## The four facts about the program -/

/-- **The budget of Algorithm 9** is at most the sum of its seven call budgets. -/
private theorem rv_budget (Dt : RvData V) :
    (rvProg Dt).budget ≤ Dt.qS + Dt.qXA + Dt.qXB + Dt.qEA + Dt.qEB + Dt.qC := by
  exact rp_rv_budget Dt

/-- **Support**: every returned edge list is `out D z` for some `D` and `z`. -/
private theorem rv_support (Dt : RvData V) (x : V → Bool) (E' : Finset (Sym2 V))
    (h : (rvProg Dt).law x (some E') ≠ 0) : ∃ D z, E' = Dt.out D z := by
  exact rp_rv_support Dt x E' h

/-- **Positive composition**: if sampling reports or keeps `K` except with
probability `e₁`, the extraction test on `A` reports the loss of `K` (to `¬ K_A`) except with
probability `e₂`, the test on `B` the loss of `K_A` (to `¬ K_B`) except with probability `e₃`, and
the cover test, under `K_B`, reports every `D, z` whose output fails `Q`, except with probability
`e₄`, then Algorithm 9 reports or returns an edge list satisfying `Q` except with probability
`e₁ + e₂ + e₃ + e₄`. -/
private theorem rv_pos (Dt : RvData V) (x : V → Bool) (K KA KB : Finset V → Prop)
    [DecidablePred K] (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] {e₁ e₂ e₃ e₄ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (hS : 1 - e₁ ≤ Dt.S x none + ∑ D, if K D then Dt.S x (some D) else 0)
    (hXA : ∀ D, K D → ¬ KA D → 1 - e₂ ≤ Dt.XA D x true)
    (hXB : ∀ D, KA D → ¬ KB D → 1 - e₃ ≤ Dt.XB D x true)
    (hC : ∀ D z, KB D → ¬ Q (Dt.out D z) → 1 - e₄ ≤ Dt.C D z x true) :
    1 - (e₁ + e₂ + e₃ + e₄) ≤ (rvProg Dt).law x none +
      ∑ E', if Q E' then (rvProg Dt).law x (some E') else 0 := by
  exact rp_rv_pos Dt x K KA KB Q he₂ he₃ he₄ hS hXA hXB hC

/-- **Negative composition**: if sampling returns some `D` with `W D` except with
probability `e₁`, and after every such `D` both extraction tests reject except with probabilities
`e₂`, `e₃`, the estimations are good (`G_A`, `G_B`) except with probabilities `e₄`, `e₅`, and after
good estimates the cover test rejects except with probability `e₆` and the output satisfies `Q`,
then Algorithm 9 returns an edge list satisfying `Q` except with probability
`e₁ + ⋯ + e₆`. -/
private theorem rv_neg (Dt : RvData V) (x : V → Bool) (W : Finset V → Prop) [DecidablePred W]
    (GA : ∀ D, Dt.OA D → Prop) [∀ D, DecidablePred (GA D)]
    (GB : ∀ D, Dt.OB D → Prop) [∀ D, DecidablePred (GB D)]
    (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] {e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄) (he₅ : 0 ≤ e₅) (he₆ : 0 ≤ e₆)
    (hS : 1 - e₁ ≤ ∑ D, if W D then Dt.S x (some D) else 0)
    (hXA : ∀ D, W D → 1 - e₂ ≤ Dt.XA D x false)
    (hXB : ∀ D, W D → 1 - e₃ ≤ Dt.XB D x false)
    (hEA : ∀ D, W D → 1 - e₄ ≤ ∑ oA, if GA D oA then Dt.EA D x oA else 0)
    (hEB : ∀ D, W D → 1 - e₅ ≤ ∑ oB, if GB D oB then Dt.EB D x oB else 0)
    (hC : ∀ D oA oB, W D → GA D oA → GB D oB →
      1 - e₆ ≤ Dt.C D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)) x false)
    (hQ : ∀ D oA oB, W D → GA D oA → GB D oB →
      Q (Dt.out D (rvGlue Dt.A (Dt.zA D oA) (Dt.zB D oB)))) :
    1 - (e₁ + e₂ + e₃ + e₄ + e₅ + e₆) ≤
      ∑ E', if Q E' then (rvProg Dt).law x (some E') else 0 := by
  exact rn_rv_neg Dt x W GA GB Q he₂ he₃ he₄ he₅ he₆ hS hXA hXB hEA hEB hC hQ

/-! ## Graph facts for Algorithm 9 -/

/-- A graph of a subset of the edges is a subgraph. -/
private theorem rg_rv_edgeGraph_le {H : SimpleGraph V} [DecidableRel H.Adj] {E : Finset (Sym2 V)}
    (h : E ⊆ H.edgeFinset) : edgeGraph E ≤ H := by
  intro u v huv
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj] at huv
  have := h huv.1
  rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this

/-- Isolating a set gives a subgraph. -/
private theorem rg_rv_isolate_le (G : SimpleGraph V) (D : Finset V) : isolate G D ≤ G :=
  fun _ _ h => h.1

/-- Degrees grow with the graph. -/
private theorem rg_rv_degree_le {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H' ≤ H) (v : V) : H'.degree v ≤ H.degree v :=
  SimpleGraph.degree_le_of_le hle

/-- Edge counts grow with the graph. -/
private theorem rg_rv_card_edgeFinset_le {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (hle : H' ≤ H) : H'.edgeFinset.card ≤ H.edgeFinset.card :=
  Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)

/-- A subgraph of a graph bipartite between `A` and `B` is bipartite between them. -/
private theorem rg_rv_bip_mono {H H' : SimpleGraph V} (hle : H' ≤ H) {A B : Finset V}
    (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∀ u v, H'.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A :=
  fun u v h => hbip u v (hle h)

/-- Bounded marked neighbourhoods survive in subgraphs. -/
private theorem rg_rv_nbr_mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H' ≤ H) {S : Finset V} {x : V → Bool} {θ : ℝ} (h : NbrBounded H S x θ) :
    NbrBounded H' S x θ := by
  intro u
  refine le_trans ?_ (h u)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right
    (fun w hw => by simpa using hle (by simpa using hw)))

/-- The extraction budget grows with the edge count (for `ε ≤ 1`). -/
private theorem rg_rv_extractBudget_mono {n m m' : ℕ} (hm : m ≤ m') {sA θA θB : ℝ} {dA : ℕ}
    {δ ε : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (_hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    extractBudget n m sA θA θB dA δ ε ≤ extractBudget n m' sA θA θB dA δ ε := by
  unfold extractBudget
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hN : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by have := n.cast_nonneg (α := ℝ); linarith)
  have hX : 0 ≤ 1 / Real.sqrt sA + Real.sqrt (dA / δ) +
      (θB / θA) ^ ((1 : ℝ) / 6) / sA ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_nonneg (div_nonneg hθB hθA.le) ((1 : ℝ) / 6)
    have := Real.rpow_nonneg hsA.le ((1 : ℝ) / 3)
    positivity
  gcongr

/-- The cover-test budget grows with the cover size (for `ε ≤ 1`). -/
private theorem rg_rv_coverBudget_mono {n u u' b : ℕ} (hu : u ≤ u') {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : coverBudget n u b ε ≤ coverBudget n u' b ε := by
  unfold coverBudget
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  gcongr

/-- For `v ∈ A` on a graph bipartite between disjoint `A` and `B`, a vertex `w ∉ A` has no
common neighbour with `v`. -/
private lemma rg_cn_empty {H : SimpleGraph V} [DecidableRel H.Adj] {A B : Finset V}
    (hAB : Disjoint A B) (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {v w : V}
    (hv : v ∈ A) (hw : w ∉ A) : (commonNeighbors H v w).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  simp only [commonNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
  have hd := Finset.disjoint_left.mp hAB
  rcases hbip v u hu.1 with ⟨_, huB⟩ | ⟨hvB, _⟩
  · rcases hbip w u hu.2 with ⟨hwA, _⟩ | ⟨_, huA⟩
    · exact hw hwA
    · exact hd huA huB
  · exact hd hv hvB

/-- The error of the glued estimate at `v ∈ A` is the error of the side estimate. -/
private lemma rg_sumErr_side {H : SimpleGraph V} [DecidableRel H.Adj] {A B : Finset V}
    (hAB : Disjoint A B) (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    (x : V → Bool) (z : V → ℝ) {v : V} (hv : v ∈ A) :
    z v - ∑ w ∈ marked x, ((commonNeighbors H v w).card : ℝ) =
      z v - (coefSum H v (A ∩ marked x) : ℝ) := by
  rw [coefSum, Nat.cast_sum, Finset.inter_comm]
  congr 1
  refine (Finset.sum_subset Finset.inter_subset_left fun w hw hwA => ?_).symm
  have hwA' : w ∉ A := by simpa [hw] using hwA
  simp [rg_cn_empty hAB hbip hv hwA']

/-- **Gluing the side estimates**: on a graph bipartite between disjoint `A` and
`B`, estimates within `η` of `∑_{w ∈ A ∩ M} c_uw` on `A` and of `∑_{w ∈ B ∩ M} c_uw` on `B` glue to
`|e_v| ≤ η` on `A ∪ B`. -/
private theorem rg_rv_glue (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (hAB : Disjoint A B)
    (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (x : V → Bool) (zA zB : V → ℝ)
    {η : ℝ} (hA : ∀ u ∈ A, |zA u - coefSum H u (A ∩ marked x)| ≤ η)
    (hB : ∀ u ∈ B, |zB u - coefSum H u (B ∩ marked x)| ≤ η) :
    ∀ v ∈ A ∪ B, |sumErr H (rvGlue A zA zB) x v| ≤ η := by
  intro v hv
  unfold sumErr
  by_cases hvA : v ∈ A
  · rw [rg_sumErr_side hAB hbip x _ hvA]
    simpa [rvGlue, hvA] using hA v hvA
  · have hvB : v ∈ B := by simpa [hvA] using hv
    have hbip' : ∀ u v, H.Adj u v → u ∈ B ∧ v ∈ A ∨ u ∈ A ∧ v ∈ B :=
      fun u v h => (hbip u v h).symm
    rw [rg_sumErr_side hAB.symm hbip' x _ hvB]
    simpa [rvGlue, hvA] using hB v hvB

/-- The edges with an endpoint outside `P` are covered by `V \ P`. -/
private theorem rg_rv_out_cover (H : SimpleGraph V) (P : Finset V) :
    ∀ u v, (H \ isolate H (univ \ P)).Adj u v → u ∈ univ \ P ∨ v ∈ univ \ P := by
  intro u v huv
  rw [SimpleGraph.sdiff_adj] at huv
  by_contra hc
  simp only [not_or] at hc
  exact huv.2 ⟨huv.1, hc.1, hc.2⟩

/-- A collision of `H` lies in the edges with an endpoint outside `P`, or in
`H[P]`. -/
private theorem rg_rv_hc_split (H : SimpleGraph V) (P : Finset V) (x : V → Bool)
    (h : HasCollision H x) :
    HasCollision (H \ isolate H (univ \ P)) x ∨ HasCollision (isolate H (univ \ P)) x := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  by_cases hi : (isolate H (univ \ P)).Adj u v
  · exact Or.inr ⟨u, v, hi, hu, hv⟩
  · exact Or.inl ⟨u, v, (SimpleGraph.sdiff_adj _ _ _ _).2 ⟨huv, hi⟩, hu, hv⟩

/-- The outside edges have no more marked volume on `V \ P` than `H`. -/
private theorem rg_rv_out_vol_le (H : SimpleGraph V) [DecidableRel H.Adj] (P : Finset V)
    (x : V → Bool) :
    markedVol (H \ isolate H (univ \ P)) (univ \ P) x ≤ markedVol H (univ \ P) x :=
  Finset.sum_le_sum fun _ _ => SimpleGraph.degree_le_of_le sdiff_le

/-- The graph of the edge list of `H` has the adjacency of `H`. -/
private lemma rg_edgeGraph_adj (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (edgeGraph H.edgeFinset).Adj u v ↔ H.Adj u v := by
  rw [edgeGraph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- The graph of the edge list of `H` has the collisions of `H`. -/
private theorem rg_rv_hc_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → Bool) :
    HasCollision (edgeGraph H.edgeFinset) x ↔ HasCollision H x := by
  simp only [HasCollision, rg_edgeGraph_adj]

/-- The graph of the edge list of `H` has the marked volumes of `H`. -/
private theorem rg_rv_markedVol_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (x : V → Bool) : markedVol (edgeGraph H.edgeFinset) S x = markedVol H S x := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, rg_edgeGraph_adj]

/-- A graph of a subset of the edges is a subgraph. -/
private theorem rv_edgeGraph_le {H : SimpleGraph V} [DecidableRel H.Adj] {E : Finset (Sym2 V)}
    (h : E ⊆ H.edgeFinset) : edgeGraph E ≤ H := by
  exact rg_rv_edgeGraph_le h

/-- Isolating a set gives a subgraph. -/
private theorem rv_isolate_le (G : SimpleGraph V) (D : Finset V) : isolate G D ≤ G := by
  exact rg_rv_isolate_le G D

/-- Degrees grow with the graph. -/
private theorem rv_degree_le {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H' ≤ H) (v : V) : H'.degree v ≤ H.degree v := by
  exact rg_rv_degree_le hle v

/-- Edge counts grow with the graph. -/
private theorem rv_card_edgeFinset_le {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj]
    (hle : H' ≤ H) : H'.edgeFinset.card ≤ H.edgeFinset.card := by
  exact rg_rv_card_edgeFinset_le hle

/-- A subgraph of a graph bipartite between `A` and `B` is bipartite between them. -/
private theorem rv_bip_mono {H H' : SimpleGraph V} (hle : H' ≤ H) {A B : Finset V}
    (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) :
    ∀ u v, H'.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
  exact rg_rv_bip_mono hle hbip

/-- Bounded marked neighbourhoods survive in subgraphs. -/
private theorem rv_nbr_mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hle : H' ≤ H) {S : Finset V} {x : V → Bool} {θ : ℝ} (h : NbrBounded H S x θ) :
    NbrBounded H' S x θ := by
  exact rg_rv_nbr_mono hle h

/-- The extraction budget grows with the edge count (for `ε ≤ 1`). -/
private theorem rv_extractBudget_mono {n m m' : ℕ} (hm : m ≤ m') {sA θA θB : ℝ} {dA : ℕ} {δ ε : ℝ}
    (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 ≤ θB) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    extractBudget n m sA θA θB dA δ ε ≤ extractBudget n m' sA θA θB dA δ ε := by
  exact rg_rv_extractBudget_mono hm hsA hθA hθB hδ hε0 hε1

/-- The cover-test budget grows with the cover size (for `ε ≤ 1`). -/
private theorem rv_coverBudget_mono {n u u' b : ℕ} (hu : u ≤ u') {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : coverBudget n u b ε ≤ coverBudget n u' b ε := by
  exact rg_rv_coverBudget_mono hu hε0 hε1

/-- **Gluing the side estimates**: on a graph bipartite between disjoint `A` and
`B`, estimates within `η` of `∑_{w ∈ A ∩ M} c_uw` on `A` and of `∑_{w ∈ B ∩ M} c_uw` on `B` glue to
`|e_v| ≤ η` on `A ∪ B`. -/
private theorem rv_glue (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (hAB : Disjoint A B)
    (hbip : ∀ u v, H.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (x : V → Bool) (zA zB : V → ℝ)
    {η : ℝ} (hA : ∀ u ∈ A, |zA u - coefSum H u (A ∩ marked x)| ≤ η)
    (hB : ∀ u ∈ B, |zB u - coefSum H u (B ∩ marked x)| ≤ η) :
    ∀ v ∈ A ∪ B, |sumErr H (rvGlue A zA zB) x v| ≤ η := by
  exact rg_rv_glue H A B hAB hbip x zA zB hA hB

/-- The edges with an endpoint outside `P` are covered by `V \ P`. -/
private theorem rv_out_cover (H : SimpleGraph V) (P : Finset V) :
    ∀ u v, (H \ isolate H (univ \ P)).Adj u v → u ∈ univ \ P ∨ v ∈ univ \ P := by
  exact rg_rv_out_cover H P

/-- A collision of `H` lies in the edges with an endpoint outside `P`, or in
`H[P]`. -/
private theorem rv_hc_split (H : SimpleGraph V) (P : Finset V) (x : V → Bool)
    (h : HasCollision H x) :
    HasCollision (H \ isolate H (univ \ P)) x ∨ HasCollision (isolate H (univ \ P)) x := by
  exact rg_rv_hc_split H P x h

/-- The outside edges have no more marked volume on `V \ P` than `H`. -/
private theorem rv_out_vol_le (H : SimpleGraph V) [DecidableRel H.Adj] (P : Finset V)
    (x : V → Bool) :
    markedVol (H \ isolate H (univ \ P)) (univ \ P) x ≤ markedVol H (univ \ P) x := by
  exact rg_rv_out_vol_le H P x

/-- The graph of the edge list of `H` has the collisions of `H`. -/
private theorem rv_hc_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → Bool) :
    HasCollision (edgeGraph H.edgeFinset) x ↔ HasCollision H x := by
  exact rg_rv_hc_edgeGraph H x

/-- The graph of the edge list of `H` has the marked volumes of `H`. -/
private theorem rv_markedVol_edgeGraph (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (x : V → Bool) : markedVol (edgeGraph H.edgeFinset) S x = markedVol H S x := by
  exact rg_rv_markedVol_edgeGraph H S x

/-! ## Assembly of Algorithm 9 -/

/-- Padding a realization to a larger budget (a copy of `sc_realizes_mono`). -/
private lemma ra_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- The graph after sampling returned `D` and the extraction on the rows of `A`. -/
private noncomputable abbrev ra_H2 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (sA θA : ℝ) (dA : ℕ) (δ : ℝ) (D : Finset V) : SimpleGraph V :=
  edgeGraph (extractOut (isolate G D) A sA θA dA δ)

/-- The graph after sampling returned `D` and both extractions. -/
private noncomputable abbrev ra_H (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (sA sB θA θB : ℝ) (dA dB : ℕ) (δ : ℝ) (D : Finset V) : SimpleGraph V :=
  edgeGraph (extractOut (ra_H2 G A sA θA dA δ D) B sB θB dB δ)

/-- The threshold set of Algorithm 9 in `H` for the estimate `z`. -/
private noncomputable abbrev ra_P (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (p τA τB : ℝ) (z : V → ℝ) : Finset V :=
  thresholdSet H (psiMin H A B (A.card * p) (B.card * p) z) A B τA τB

/-- The extraction tests on a family of graphs, chosen for every `D` and padded to `m` edges. -/
private lemma ra_extract (F : Finset V → SimpleGraph V) [∀ D, DecidableRel (F D).Adj]
    (A B : Finset V) (hAB : Disjoint A B)
    (hbip : ∀ D u v, (F D).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {dA m : ℕ}
    (hdA : ∀ D, ∀ u ∈ A, (F D).degree u ≤ dA) (hm : ∀ D, (F D).edgeFinset.card ≤ m)
    {sA θA θB δ e : ℝ} (hsA : 0 < sA) (hθA : 0 < θA) (hθB : 0 < θB) (hδ : 0 < δ)
    (he0 : 0 < e) (he1 : e ≤ 1) :
    ∃ X : Finset V → (V → Bool) → Bool → ℝ,
      (∀ D, Realizes (id : (V → Bool) → V → Bool)
        (extractBudget (Fintype.card V) m sA θA θB dA δ e) (X D)) ∧
      ∀ D, IsPromiseLaw (X D)
        (fun x => HasCollision (F D) x ∧
          ¬ HasCollision (edgeGraph (extractOut (F D) A sA θA dA δ)) x)
        (fun x => ¬ HasCollision (F D) x ∧ NbrBounded (F D) B x θB) e := by
  have h := fun D => (exists_extract (F D) A B hAB (hbip D) (hdA D) hsA hθA hθB.le hδ he0).2.2
  choose X hX hXp using h
  exact ⟨X, fun D => ra_realizes_mono (hX D)
    (rv_extractBudget_mono (hm D) hsA hθA hθB.le hδ he0 he1), hXp⟩

/-- The sharp estimations on a family of graphs, chosen for every `D`. -/
private lemma ra_estimate (H : Finset V → SimpleGraph V) [∀ D, DecidableRel (H D).Adj]
    (A : Finset V) (R : ℝ) {v δ e : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2)
    (he : 0 < e) :
    ∃ (O : Finset V → Type) (_ : ∀ D, Fintype (O D)) (_ : ∀ D, DecidableEq (O D))
      (z : ∀ D, O D → V → ℝ) (P : ∀ D, (V → Bool) → O D → ℝ),
      (∀ D, Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card R v δ e) (P D)) ∧
      ∀ D x, ((A ∩ marked x).card : ℝ) ≤ R → (∀ u ∈ A, RowSplit (H D) A x δ v u) →
        1 - e ≤ ∑ o, if ∀ u ∈ A, |z D o u - coefSum (H D) u (A ∩ marked x)| ≤ 26 * δ
          then P D x o else 0 := by
  have h := fun D => exists_estimateSums_sharp (H D) A R hδ hv hvδ he
  choose O fO dO z P hP hgood using h
  exact ⟨O, fO, dO, z, P, hP, hgood⟩

/-- The cover tests of the outside edges, chosen for every `D` and `z`, padded to covers of
size `n`. -/
private lemma ra_cover (H : Finset V → SimpleGraph V) [∀ D, DecidableRel (H D).Adj]
    (Pf : Finset V → (V → ℝ) → Finset V) (b : ℕ) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∃ C : Finset V → (V → ℝ) → (V → Bool) → Bool → ℝ,
      (∀ D z, Realizes (id : (V → Bool) → V → Bool)
        (coverBudget (Fintype.card V) (Fintype.card V) b e) (C D z)) ∧
      ∀ D z, IsPromiseLaw (C D z) (HasCollision (H D \ isolate (H D) (univ \ Pf D z)))
        (fun x => ¬ HasCollision (H D \ isolate (H D) (univ \ Pf D z)) x ∧
          markedVol (H D \ isolate (H D) (univ \ Pf D z)) (univ \ Pf D z) x ≤ b) e := by
  have h := fun D z => exists_coverTest (H D \ isolate (H D) (univ \ Pf D z)) (univ \ Pf D z)
    (rv_out_cover (H D) (Pf D z)) b he0
  choose C hC hCp using h
  exact ⟨C, fun D z => ra_realizes_mono (hC D z) (rv_coverBudget_mono (card_le_univ _) he0 he1),
    hCp⟩

/-- **Lemma 4.3 in the final graph** of Algorithm 9: with side estimates within `26 δ`, the
retained graph has the stated marked volume, and on a negative input the outside edges have
marked volume at most `⌊b_out⌋` on `V \ P`. -/
private lemma ra_sep (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) (A B : Finset V) (hAB : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {dA dB : ℕ}
    (hdA : ∀ v ∈ A, G.degree v ≤ dA) (hdB : ∀ v ∈ B, G.degree v ≤ dB) {p δ τA τB : ℝ}
    (hp : 0 ≤ p) (hτA : 0 < τA) (hτB : 0 < τB) (x : V → Bool) (hx : ¬ HasCollision G x)
    (hMA : ((A ∩ marked x).card : ℝ) ≤ A.card * p)
    (hMB : ((B ∩ marked x).card : ℝ) ≤ B.card * p)
    (zA zB : V → ℝ) (hA : ∀ u ∈ A, |zA u - coefSum H u (A ∩ marked x)| ≤ 26 * δ)
    (hB : ∀ u ∈ B, |zB u - coefSum H u (B ∩ marked x)| ≤ 26 * δ) :
    (markedVol (edgeGraph (isolate H (univ \ ra_P H A B p τA τB (rvGlue A zA zB))).edgeFinset)
        univ x : ℝ) ≤
        A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ) ∧
      markedVol (H \ isolate H (univ \ ra_P H A B p τA τB (rvGlue A zA zB)))
        (univ \ ra_P H A B p τA τB (rvGlue A zA zB)) x ≤
        ⌊reduceCover A.card B.card dA dB p δ τA τB⌋₊ := by
  have hbipH := rv_bip_mono hle hbip
  have hdAH : ∀ v ∈ A, H.degree v ≤ dA := fun v hv => (rv_degree_le hle v).trans (hdA v hv)
  have hdBH : ∀ v ∈ B, H.degree v ≤ dB := fun v hv => (rv_degree_le hle v).trans (hdB v hv)
  have hz := rv_glue H A B hAB hbipH x zA zB hA hB
  have hS := psiMin_spec H A B (kA := A.card * p) (kB := B.card * p)
    (mul_nonneg (Nat.cast_nonneg _) hp) (mul_nonneg (Nat.cast_nonneg _) hp) (rvGlue A zA zB)
  obtain ⟨h1, h2⟩ := separate_thresholds H A B hAB hbipH hdAH hdBH hτA hτB x (rvGlue A zA zB)
    hMA hMB hz hS
  have hxH : ¬ HasCollision H x := fun h => hx (h.mono hle)
  constructor
  · rw [rv_markedVol_edgeGraph]
    convert h1 using 4
    ring
  · apply Nat.le_floor
    calc (markedVol (H \ isolate H (univ \ ra_P H A B p τA τB (rvGlue A zA zB)))
          (univ \ ra_P H A B p τA τB (rvGlue A zA zB)) x : ℝ)
        ≤ markedVol H (univ \ ra_P H A B p τA τB (rvGlue A zA zB)) x := by
          exact_mod_cast rv_out_vol_le H _ x
      _ ≤ 4 * p * (26 * δ) * (dA * B.card / τA ^ 2 + dB * A.card / τB ^ 2) := h2 hxH
      _ = reduceCover A.card B.card dA dB p δ τA τB := by
          unfold reduceCover
          ring

open Classical in
/-- **Algorithm 9** for `ε < 1` (the main case of `exists_reduceVolume`). -/
private theorem ra_main (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA1 : 1 ≤ dA) (hdB1 : 1 ≤ dB) (hdA : ∀ v ∈ A, G.degree v ≤ dA)
    (hdB : ∀ v ∈ B, G.degree v ≤ dB) {p θA θB δ τA τB sA sB ε : ℝ} (hp : 0 ≤ p)
    (hθA : 0 < θA) (hθB : 0 < θB) (hδ : 0 < δ) (hτA : 0 < τA) (hτB : 0 < τB) (hsA : 0 < sA)
    (hsB : 0 < sB) (hvA : 2 * sA * θA * dA ≤ δ ^ 2) (hvB : 2 * sB * θB * dB ≤ δ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (reduceBudget (Fintype.card V) A.card B.card G.edgeFinset.card dA dB p θA θB δ τA τB sA
          sB ε) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ G.edgeFinset) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * p →
        ((B ∩ marked x).card : ℝ) ≤ B.card * p →
        1 - ε ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤
          A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ)
          then P x (some E') else 0 := by
  have he0 : 0 < ε / 7 := by positivity
  have he1 : ε / 7 ≤ 1 := by linarith
  have hvA0 : 0 < 2 * sA * θA * dA := by
    have : (0 : ℝ) < dA := by exact_mod_cast hdA1
    positivity
  have hvB0 : 0 < 2 * sB * θB * dB := by
    have : (0 : ℝ) < dB := by exact_mod_cast hdB1
    positivity
  -- the graphs after sampling, after extraction on `A`, and after extraction on `B`
  have hle1 : ∀ D, isolate G D ≤ G := rv_isolate_le G
  have bip1 : ∀ D u v, (isolate G D).Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A :=
    fun D => rv_bip_mono (hle1 D) hbip
  have deg1 : ∀ D, ∀ u ∈ A, (isolate G D).degree u ≤ dA :=
    fun D u hu => (rv_degree_le (hle1 D) u).trans (hdA u hu)
  have ex1 := fun D =>
    exists_extract (isolate G D) A B hAB (bip1 D) (deg1 D) hsA hθA hθB.le hδ he0
  have hle2' : ∀ D, ra_H2 G A sA θA dA δ D ≤ isolate G D := fun D => rv_edgeGraph_le (ex1 D).1
  have hle2 : ∀ D, ra_H2 G A sA θA dA δ D ≤ G := fun D => (hle2' D).trans (hle1 D)
  have bip2 : ∀ D u v, (ra_H2 G A sA θA dA δ D).Adj u v → u ∈ B ∧ v ∈ A ∨ u ∈ A ∧ v ∈ B :=
    fun D u v h => (rv_bip_mono (hle2 D) hbip u v h).symm
  have deg2 : ∀ D, ∀ u ∈ B, (ra_H2 G A sA θA dA δ D).degree u ≤ dB :=
    fun D u hu => (rv_degree_le (hle2 D) u).trans (hdB u hu)
  have ex2 := fun D =>
    exists_extract (ra_H2 G A sA θA dA δ D) B A hAB.symm (bip2 D) (deg2 D) hsB hθB hθA.le hδ he0
  have hle3' : ∀ D, ra_H G A B sA sB θA θB dA dB δ D ≤ ra_H2 G A sA θA dA δ D :=
    fun D => rv_edgeGraph_le (ex2 D).1
  have hle3i : ∀ D, ra_H G A B sA sB θA θB dA dB δ D ≤ isolate G D :=
    fun D => (hle3' D).trans (hle2' D)
  have hle3 : ∀ D, ra_H G A B sA sB θA θB dA dB δ D ≤ G := fun D => (hle3i D).trans (hle1 D)
  -- the laws of the seven calls
  obtain ⟨PS, hPS, hPSneg, hPSpos, hPScnt⟩ := exists_sampleSides G A B (A.card * p) (B.card * p)
    hθA hθB (by positivity : (0 : ℝ) < 2 * (ε / 7))
  rw [show 2 * (ε / 7) / 2 = ε / 7 by ring] at hPS
  obtain ⟨XA, hXA, hXAp⟩ := ra_extract (isolate G) A B hAB bip1 deg1
    (fun D => rv_card_edgeFinset_le (hle1 D)) hsA hθA hθB hδ he0 he1
  obtain ⟨XB, hXB, hXBp⟩ := ra_extract (ra_H2 G A sA θA dA δ) B A hAB.symm bip2 deg2
    (fun D => rv_card_edgeFinset_le (hle2 D)) hsB hθB hθA hδ he0 he1
  obtain ⟨OA, fOA, dOA, zA, EA, hEA, hEAg⟩ := ra_estimate (ra_H G A B sA sB θA θB dA dB δ) A
    (A.card * p) hδ hvA0 hvA he0
  obtain ⟨OB, fOB, dOB, zB, EB, hEB, hEBg⟩ := ra_estimate (ra_H G A B sA sB θA θB dA dB δ) B
    (B.card * p) hδ hvB0 hvB he0
  obtain ⟨C, hC, hCp⟩ := ra_cover (ra_H G A B sA sB θA θB dA dB δ)
    (fun D z => ra_P (ra_H G A B sA sB θA θB dA dB δ D) A B p τA τB z)
    ⌊reduceCover A.card B.card dA dB p δ τA τB⌋₊ he0 he1
  let Dt : RvData V :=
    { A := A
      qS := _
      S := PS
      hS := hPS
      qXA := _
      XA := XA
      hXA := hXA
      qXB := _
      XB := XB
      hXB := hXB
      OA := OA
      fOA := fOA
      dOA := dOA
      zA := zA
      qEA := _
      EA := EA
      hEA := hEA
      OB := OB
      fOB := fOB
      dOB := dOB
      zB := zB
      qEB := _
      EB := EB
      hEB := hEB
      qC := _
      C := C
      hC := hC
      out := fun D z => (isolate (ra_H G A B sA sB θA θB dA dB δ D)
        (univ \ ra_P (ra_H G A B sA sB θA θB dA dB δ D) A B p τA τB z)).edgeFinset }
  refine ⟨fun x o => (rvProg Dt).law x o, ra_realizes_mono (rvProg Dt).realizes (rv_budget Dt),
    fun x E' hE' => ?_, fun x hx => ?_, fun x hx hMA hMB => ?_⟩
  · obtain ⟨D, z, rfl⟩ := rv_support Dt x E' hE'
    exact SimpleGraph.edgeFinset_mono ((rv_isolate_le _ _).trans (hle3 D))
  · have hCpos : ∀ D z, HasCollision (ra_H G A B sA sB θA θB dA dB δ D) x →
        ¬ HasCollision (edgeGraph (Dt.out D z)) x → 1 - ε / 7 ≤ Dt.C D z x true := by
      intro D z h1 h2
      rcases rv_hc_split _ (ra_P (ra_H G A B sA sB θA θB dA dB δ D) A B p τA τB z) x h1 with
        h | h
      · exact (hCp D z).1 x h
      · exact absurd ((rv_hc_edgeGraph _ x).2 h) h2
    have h := rv_pos Dt x (fun D => HasCollision (isolate G D) x)
      (fun D => HasCollision (ra_H2 G A sA θA dA δ D) x)
      (fun D => HasCollision (ra_H G A B sA sB θA θB dA dB δ D) x)
      (fun E' => HasCollision (edgeGraph E') x) he0.le he0.le he0.le (hPSpos x hx)
      (fun D h1 h2 => (hXAp D).1 x ⟨h1, h2⟩) (fun D h1 h2 => (hXBp D).1 x ⟨h1, h2⟩) hCpos
    exact le_trans (by linarith) h
  · have hS : 1 - 2 * (ε / 7) ≤ ∑ D, if NbrBounded (isolate G D) A x θA ∧
        NbrBounded (isolate G D) B x θB then PS x (some D) else 0 := by
      have h1 := hPScnt x hMA hMB
      rwa [hPSneg x hx, zero_add] at h1
    have h := rv_neg Dt x
      (fun D => NbrBounded (isolate G D) A x θA ∧ NbrBounded (isolate G D) B x θB)
      (fun D oA => ∀ u ∈ A,
        |zA D oA u - coefSum (ra_H G A B sA sB θA θB dA dB δ D) u (A ∩ marked x)| ≤ 26 * δ)
      (fun D oB => ∀ u ∈ B,
        |zB D oB u - coefSum (ra_H G A B sA sB θA θB dA dB δ D) u (B ∩ marked x)| ≤ 26 * δ)
      (fun E' => (markedVol (edgeGraph E') univ x : ℝ) ≤
        A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ))
      he0.le he0.le he0.le he0.le he0.le hS
      (fun D hW => (hXAp D).2 x ⟨fun h => hx (h.mono (hle1 D)), hW.2⟩)
      (fun D hW => (hXBp D).2 x ⟨fun h => hx (h.mono (hle2 D)), rv_nbr_mono (hle2' D) hW.1⟩)
      (fun D hW => hEAg D x hMA fun u hu => rowSplit_of_sparseRow _ A hsA hδ.le x
        (SparseRow.mono (hle3' D) ((ex1 D).2.1 u hu)) ((rv_degree_le (hle3 D) u).trans (hdA u hu))
        (rv_nbr_mono (hle3i D) hW.1))
      (fun D hW => hEBg D x hMB fun u hu => rowSplit_of_sparseRow _ B hsB hδ.le x
        ((ex2 D).2.1 u hu) ((rv_degree_le (hle3 D) u).trans (hdB u hu))
        (rv_nbr_mono (hle3i D) hW.2))
      (fun D oA oB _ hA hB => (hCp D (rvGlue A (zA D oA) (zB D oB))).2 x
        ⟨fun h => hx (h.mono (sdiff_le.trans (hle3 D))),
          (ra_sep G _ (hle3 D) A B hAB hbip hdA hdB hp hτA hτB x hx hMA hMB (zA D oA) (zB D oB)
            hA hB).2⟩)
      (fun D oA oB _ hA hB => (ra_sep G _ (hle3 D) A B hAB hbip hdA hdB hp hτA hτB x hx hMA hMB
        (zA D oA) (zB D oB) hA hB).1)
    exact le_trans (le_of_eq (by ring)) h

open Classical in
/-- **Piece reduction** [CGKLPZ26, Lemma 4.7 and Algorithm 9]: on a bipartite graph with disjoint
sides `A`, `B`, degrees at most `d_A ≥ 1`, `d_B ≥ 1`, and parameters with `v_A, v_B ≤ δ²`, one
algorithm with `reduceBudget n |A| |B| |E(G)| d_A d_B p θ_A θ_B δ τ_A τ_B s_A s_B ε` queries on
every execution returns `none` (**Yes**) or an edge list `E' ⊆ E(G)`; on a positive input a
collision is reported or survives in `edgeGraph E'`, except with probability `ε`; and on a
negative input with `|A ∩ M| ≤ |A| p` and `|B ∩ M| ≤ |B| p`, except with probability `ε`, it
returns an edge list of marked volume at most `|A| τ_A + |B| τ_B + 4 √(26 |A| |B| p δ)`. -/
private theorem ra_exists_reduceVolume (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA1 : 1 ≤ dA) (hdB1 : 1 ≤ dB) (hdA : ∀ v ∈ A, G.degree v ≤ dA)
    (hdB : ∀ v ∈ B, G.degree v ≤ dB) {p θA θB δ τA τB sA sB ε : ℝ} (hp : 0 ≤ p)
    (hθA : 0 < θA) (hθB : 0 < θB) (hδ : 0 < δ) (hτA : 0 < τA) (hτB : 0 < τB) (hsA : 0 < sA)
    (hsB : 0 < sB) (hvA : 2 * sA * θA * dA ≤ δ ^ 2) (hvB : 2 * sB * θB * dB ≤ δ ^ 2)
    (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (reduceBudget (Fintype.card V) A.card B.card G.edgeFinset.card dA dB p θA θB δ τA τB sA
          sB ε) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ G.edgeFinset) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * p →
        ((B ∩ marked x).card : ℝ) ≤ B.card * p →
        1 - ε ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤
          A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ)
          then P x (some E') else 0 := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨fun x o => (Prog.ret none : Prog V Bool (Option (Finset (Sym2 V)))).law x o,
      ra_realizes_mono (Prog.ret none).realizes (Nat.zero_le _), fun x E' h => ?_,
      fun x _ => ?_, fun x _ _ _ => ?_⟩
    · simp [Prog.law] at h
    · simp [Prog.law]
      linarith
    · simp [Prog.law]
      linarith
  · exact ra_main G A B hAB hbip hdA1 hdB1 hdA hdB hp hθA hθB hδ hτA hτB hsA hsB hvA hvB hε0 hε1

open Classical in
/-- **Piece reduction** [CGKLPZ26, Lemma 4.7 and Algorithm 9]: on a bipartite graph with disjoint
sides `A`, `B`, degrees at most `d_A ≥ 1`, `d_B ≥ 1`, and parameters with `v_A, v_B ≤ δ²`, one
algorithm with `reduceBudget n |A| |B| |E(G)| d_A d_B p θ_A θ_B δ τ_A τ_B s_A s_B ε` queries on
every execution returns `none` (**Yes**) or an edge list `E' ⊆ E(G)`; on a positive input a
collision is reported or survives in `edgeGraph E'`, except with probability `ε`; and on a
negative input with `|A ∩ M| ≤ |A| p` and `|B ∩ M| ≤ |B| p`, except with probability `ε`, it
returns an edge list of marked volume at most `|A| τ_A + |B| τ_B + 4 √(26 |A| |B| p δ)`. -/
theorem exists_reduceVolume (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : Disjoint A B) (hbip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A)
    {dA dB : ℕ} (hdA1 : 1 ≤ dA) (hdB1 : 1 ≤ dB) (hdA : ∀ v ∈ A, G.degree v ≤ dA)
    (hdB : ∀ v ∈ B, G.degree v ≤ dB) {p θA θB δ τA τB sA sB ε : ℝ} (hp : 0 ≤ p)
    (hθA : 0 < θA) (hθB : 0 < θB) (hδ : 0 < δ) (hτA : 0 < τA) (hτB : 0 < τB) (hsA : 0 < sA)
    (hsB : 0 < sB) (hvA : 2 * sA * θA * dA ≤ δ ^ 2) (hvB : 2 * sB * θB * dB ≤ δ ^ 2)
    (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Option (Finset (Sym2 V)) → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (reduceBudget (Fintype.card V) A.card B.card G.edgeFinset.card dA dB p θA θB δ τA τB sA
          sB ε) P ∧
      (∀ x E', P x (some E') ≠ 0 → E' ⊆ G.edgeFinset) ∧
      (∀ x, HasCollision G x →
        1 - ε ≤ P x none + ∑ E', if HasCollision (edgeGraph E') x then P x (some E') else 0) ∧
      ∀ x, ¬ HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * p →
        ((B ∩ marked x).card : ℝ) ≤ B.card * p →
        1 - ε ≤ ∑ E', if (markedVol (edgeGraph E') univ x : ℝ) ≤
          A.card * τA + B.card * τB + 4 * Real.sqrt (26 * A.card * B.card * p * δ)
          then P x (some E') else 0 := by
  exact ra_exists_reduceVolume G A B hAB hbip hdA1 hdB1 hdA hdB hp hθA hθB hδ hτA hτB hsA hsB
    hvA hvB hε0

end QuantumQueryProblems.GraphCollision.Upper
