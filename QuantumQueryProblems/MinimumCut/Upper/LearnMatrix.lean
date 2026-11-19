import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryProblems.MinimumCut.Contraction
import QuantumQueryProblems.MinimumCut.Upper.Enumeration
import Mathlib.Data.Sym.Card

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Proposition 14 and the subroutines of Lemma 18 in the adjacency matrix model

[AL, Proposition 14, Algorithms 1, 4 and 5, Lemma 18]. The input is any finite family `X` of
weighted graphs `G x` on `Fin n`, read through the adjacency matrix (`matrixRead code`). The
algorithm knows a decoder `dec : C → ℚ` with `dec (code w) = w` for every weight of every input
graph; the bounds hold for every finite alphabet and every such code. Each result gives one
algorithm on a finite workspace, chosen before the input, with an explicit fixed query budget and
error at most `1/16` on every input; `exists_alg_amplify` lowers the error to `2^{-s}` at `4s`
times the budget.

* **Proposition 14** (`proposition_14_matrix`): given a minimum-cut shore `S` of every input graph
  with edge-weight ratio at most `τ ≥ 1`, the edges of `Δ(S)` with at most `57344 n√(nτ)` queries.
  The cut has at most `(n - 1) τ` edges (`card_cutEdges_le`), so bounded enumeration with that cap
  finds it. The paper first normalizes the weights with `O(n)` queries; the count bound holds for
  the ratio directly, so no normalization is needed.
* **LearnContraction** (`learnContraction_matrix`, Algorithm 4): for a public partition `P` and cap
  `M`, the crossing edges of `P` with their weights, or `none` when there are more than `M`
  (`learnContraction`), with `enumBudget (n choose 2) M` queries. The cap counts the original
  crossing edges, as Lemma 18 needs, not the edges of the quotient graph.
* **FindMaxWeight** (Algorithm 5) and its minimization analogue used for normalization in the proof
  of Theorem 19 (`findMaxWeight_matrix`, `findMinWeight_matrix`): `maxWeight` and `minWeight` with
  `⌊8192 (1 + 24 √(n choose 2))⌋` queries, by maximum finding.
* **FindMinStar** (`findMinStar_matrix`, Algorithm 1): the least weighted degree with the least
  vertex attaining it (`starMin`), with `⌊8192 (1 + 48 (n - 1) √n)⌋` queries: maximum finding over
  the `n` vertices composed with the `n - 1` reads that evaluate a weighted degree.

The bounds come from adversary duals (`hasDual_enumUpTo`, the library's maximum-finding and
composition duals) through the library's uniform extraction (`exists_alg_of_hasDualOn`), followed
by free classical post-processing of the output.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset QuantumQueryComplexity

/-! ## The outputs -/

section Targets

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The output of LearnContraction** [AL, Algorithm 4], with the cap on the original crossing
edges: the crossing edges of `P` with their weights when there are at most `M` of them, and `none`
otherwise. -/
def learnContraction (G : WGraph V) (P : Finpartition (univ : Finset V)) (M : ℕ) :
    Option (Finset (Sym2 V × ℚ)) :=
  if (crossingEdges G P).card ≤ M then
    some ((crossingEdges G P).image fun e => (e, G.wPair e))
  else none

/-- **The largest weight** of `G` [AL, Algorithm 5], `0` if `G` has no edge. -/
def maxWeight (G : WGraph V) : ℚ :=
  if h : G.edges.Nonempty then G.edges.sup' h G.wPair else 0

/-- **The smallest positive weight** of `G`, `0` if `G` has no edge. The proof of Theorem 19
divides the weights by it. -/
def minWeight (G : WGraph V) : ℚ :=
  if h : G.edges.Nonempty then G.edges.inf' h G.wPair else 0

end Targets

/-- **The minimum star** [AL, Algorithm 1]: the least weighted degree
`d_min = min_v w(Δ({v}))`, together with the least vertex attaining it; `none` without vertices. -/
def starMin {n : ℕ} (G : WGraph (Fin n)) : Option (ℚ × Fin n) :=
  if h : (univ : Finset (Fin n)).Nonempty then
    some (ofLex (univ.inf' h fun v => toLex (cutWeight G {v}, v)))
  else none

/-- `starMin` returns `d_min` (`minStar`) and a vertex attaining it. -/
theorem starMin_spec {n : ℕ} (G : WGraph (Fin n)) (hn : 0 < n) :
    ∃ v, starMin G = some (minStar G, v) ∧ cutWeight G {v} = minStar G := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' hne fun v => toLex (cutWeight G {v}, v)
  have hmin : cutWeight G {v} = minStar G := by
    rw [minStar, dite_eq_left hne]
    refine le_antisymm (le_inf' hne _ fun u _ => ?_) (inf'_le _ (mem_univ v))
    have hle : toLex (cutWeight G {v}, v) ≤ toLex (cutWeight G {u}, u) := by
      rw [← hv]
      exact inf'_le _ (mem_univ u)
    rcases Prod.Lex.toLex_le_toLex.1 hle with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  refine ⟨v, ?_, hmin⟩
  rw [starMin, dite_eq_left hne, hv, hmin]
  rfl

/-- The vertex returned by `starMin` is the least vertex of least weighted degree. -/
theorem starMin_least {n : ℕ} (G : WGraph (Fin n)) {d : ℚ} {v : Fin n}
    (h : starMin G = some (d, v)) {u : Fin n} (hu : cutWeight G {u} = minStar G) : v ≤ u := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨u, mem_univ u⟩
  obtain ⟨v', hv', -⟩ := starMin_spec G u.pos
  rw [h] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
  have hdef : starMin G = some (ofLex (univ.inf' hne fun w => toLex (cutWeight G {w}, w))) := by
    rw [starMin, dite_eq_left hne]
  rw [h] at hdef
  have heq : univ.inf' hne (fun w => toLex (cutWeight G {w}, w)) = toLex (minStar G, v) := by
    rw [Option.some.inj hdef]
    rfl
  have hle : univ.inf' hne (fun w => toLex (cutWeight G {w}, w)) ≤ toLex (cutWeight G {u}, u) :=
    inf'_le _ (mem_univ u)
  rw [heq, hu] at hle
  rcases Prod.Lex.toLex_le_toLex.1 hle with h1 | ⟨-, h2⟩
  · exact absurd h1 (lt_irrefl _)
  · exact h2

namespace Upper

/-! ## The size of a minimum cut -/

/-- **A minimum cut has at most `(n - 1) τ` edges** when the edge-weight ratio is at most `τ`
[AL, proof of Proposition 14]: each cut edge weighs at least `a`, the lightest cut edge, and the
cut weighs at most a star, at most `(n - 1) τ a`. -/
theorem card_cutEdges_le {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V} {S : Finset V}
    (hS : IsMinShore G S) {τ : ℝ} (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    ((cutEdges G S).card : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * τ := by
  obtain ⟨⟨⟨v, hv⟩, ⟨v', hv'⟩⟩, hle⟩ := hS
  have hvv' : v ≠ v' := fun h => (mem_compl.1 hv') (h ▸ hv)
  have hcard : (2 : ℝ) ≤ Fintype.card V := by
    have h2 : ({v, v'} : Finset V).card = 2 := card_pair hvv'
    have := card_le_univ ({v, v'} : Finset V)
    rw [h2] at this
    exact_mod_cast this
  rcases (cutEdges G S).eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hτ
  obtain ⟨e₀, he₀, hmin⟩ := exists_min_image (cutEdges G S) G.wPair hne
  have he₀' := mem_filter.1 he₀
  have ha : 0 < G.wPair e₀ := (mem_filter.1 he₀'.1).2
  obtain ⟨p, -, q, -, rfl⟩ := he₀'.2
  rw [WGraph.wPair_mk] at ha hmin
  -- the cut weighs at least `|Δ(S)| a`
  have h1 : ((cutEdges G S).card : ℝ) * (G.w p q : ℝ) ≤ (cutWeight G S : ℝ) := by
    rw [cutWeight_eq_sum_cutEdges, Rat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    exact_mod_cast hmin e he
  -- and at most the star of `v`
  have hstar : IsShore ({v} : Finset V) :=
    ⟨singleton_nonempty v, ⟨v', by simpa using hvv'.symm⟩⟩
  have h2 : (cutWeight G S : ℝ) ≤ (cutWeight G {v} : ℝ) := by exact_mod_cast hle _ hstar
  have h3 : (cutWeight G {v} : ℝ) ≤ ((Fintype.card V : ℝ) - 1) * (τ * G.w p q) := by
    rw [cutWeight, sum_singleton, Rat.cast_sum]
    calc ∑ u ∈ ({v} : Finset V)ᶜ, ((G.w v u : ℚ) : ℝ)
        ≤ ∑ _u ∈ ({v} : Finset V)ᶜ, τ * (G.w p q : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          rcases (G.nonneg v u).lt_or_eq with hpos | hzero
          · exact hratio v u p q hpos ha
          · rw [← hzero, Rat.cast_zero]
            exact mul_nonneg hτ (by exact_mod_cast ha.le)
      _ = ((Fintype.card V : ℝ) - 1) * (τ * G.w p q) := by
          rw [sum_const, card_compl, card_singleton, nsmul_eq_mul, Nat.cast_sub]
          · simp
          · have : Nonempty V := ⟨v⟩
            exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hpq : (0 : ℝ) < G.w p q := by exact_mod_cast ha
  have key : ((cutEdges G S).card : ℝ) * G.w p q ≤ (((Fintype.card V : ℝ) - 1) * τ) * G.w p q := by
    nlinarith
  exact le_of_mul_le_mul_right key hpq

/-! ## Helpers -/

section Helpers

variable {ι σ O O' X : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype X]
  [DecidableEq O] [DecidableEq O']

/-- Post-processing the output and padding the budget. -/
private lemma exists_alg_post {read : X → ι → σ} {f : X → O} {f' : X → O'} {q B : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A q read f ε)
    (φ : O → O') (hφ : ∀ x, φ (f x) = f' x) (hqB : q ≤ B) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O' W),
      ComputesWithErrorOn A B read f' ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  have h1 := hA.postcomp φ
  rw [show (fun x => φ (f x)) = f' from funext hφ] at h1
  exact queryCounts_upward (mem_queryCounts h1) hqB

/-- A constant output, padded to any budget. -/
private lemma exists_alg_const {read : X → ι → σ} {f : X → O} (c : O) (hf : ∀ x, f x = c)
    (B : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A B read f ε :=
  queryCounts_upward (mem_queryCounts (computesWithErrorOn_const read c hf hε)) (Nat.zero_le B)

end Helpers

variable {n : ℕ}

private lemma card_pair_eq : Fintype.card (Pair n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

private lemma wPair_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (e : Sym2 V) :
    0 ≤ G.wPair e :=
  Sym2.ind (fun u v => G.nonneg u v) e

private lemma not_isDiag_of_mem_edges {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {e : Sym2 V} (he : e ∈ G.edges) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    intro hd
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    simp [WGraph.edges, G.loopless] at he

private lemma mem_edges_of_mem_cutEdges {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {S : Finset V} {e : Sym2 V} (he : e ∈ cutEdges G S) : e ∈ G.edges :=
  (mem_filter.1 he).1

private lemma mem_edges_of_mem_crossingEdges {V : Type} [Fintype V] [DecidableEq V]
    {G : WGraph V} {P : Finpartition (univ : Finset V)} {e : Sym2 V}
    (he : e ∈ crossingEdges G P) : e ∈ G.edges :=
  (mem_filter.1 he).1

/-- The pairs of `Pair n` lying in a set `E` of non-diagonal unordered pairs: as many as `E`, and
their underlying pairs are `E`. -/
private lemma filter_pair (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ((univ : Finset (Pair n)).filter fun j => j.1 ∈ E).card = E.card ∧
      ((univ : Finset (Pair n)).filter fun j => j.1 ∈ E).image Subtype.val = E := by
  have him : ((univ : Finset (Pair n)).filter fun j => j.1 ∈ E).image Subtype.val = E := by
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro he
      exact ⟨⟨e, hE e he⟩, he, rfl⟩
  refine ⟨?_, him⟩
  conv_rhs => rw [← him]
  rw [card_image_of_injective _ Subtype.val_injective]

/-- `dec` recovers the weight of an unordered pair. -/
private lemma dec_wPair {C : Type} {code : ℚ → C} {dec : C → ℚ} {G : WGraph (Fin n)}
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) (e : Sym2 (Fin n)) :
    dec (code (G.wPair e)) = G.wPair e :=
  Sym2.ind (fun u v => hdec u v) e

variable {C : Type} [Fintype C] [DecidableEq C] {X : Type} [Fintype X]

/-! ## Proposition 14 -/

/-- **Proposition 14, adjacency matrix** [AL]: given a minimum-cut shore `S` of every input graph,
whose edge-weight ratio is at most `τ ≥ 1`, one algorithm returns the edges of `Δ(S)` with error
at most `1/16` and at most `57344 n√(nτ)` matrix queries. -/
theorem proposition_14_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (S : Finset (Fin n)) {τ : ℝ} (hτ : 1 ≤ τ) (hmin : ∀ x, IsMinShore (G x) S)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Finset (Sym2 (Fin n))) W),
      ComputesWithErrorOn A ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊
        (fun x => matrixRead code (G x)) (fun x => cutEdges (G x) S) (1 / 16) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact exists_alg_const ∅ (fun x => isEmptyElim x) _ (by norm_num)
  obtain ⟨x₀⟩ := hX
  have hn : 1 ≤ n := by
    obtain ⟨⟨⟨v, -⟩, -⟩, -⟩ := hmin x₀
    exact Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact v.elim0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := ⌊((n : ℝ) - 1) * τ⌋₊ with ht
  let mark : Pair n → C → Bool := fun e c =>
    decide ((∃ u ∈ S, ∃ v ∈ Sᶜ, e.1 = s(u, v)) ∧ 0 < dec c)
  have key : ∀ x, ((enumUpTo mark t (matrixRead code (G x))).getD ∅).image
      (fun p => p.1.1) = cutEdges (G x) S := by
    intro x
    have hset : markedSet mark (matrixRead code (G x))
        = (univ : Finset (Pair n)).filter fun j => j.1 ∈ cutEdges (G x) S := by
      ext j
      simp only [markedSet, mem_filter, mem_univ, true_and, mark, matrixRead,
        dec_wPair (hdec x), decide_eq_true_eq, cutEdges, WGraph.edges]
      tauto
    obtain ⟨hcard, him⟩ := filter_pair (cutEdges (G x) S)
      fun e he => not_isDiag_of_mem_edges (mem_edges_of_mem_cutEdges he)
    have hle : (markedSet mark (matrixRead code (G x))).card ≤ t := by
      rw [hset, hcard, ht]
      apply Nat.le_floor
      exact card_cutEdges_le (hmin x) (by linarith) (hratio x) |>.trans (by simp)
    rw [enumUpTo, ite_eq_left hle, Option.getD_some, image_image, hset]
    exact him
  refine exists_alg_post (exists_enum_alg (fun x => matrixRead code (G x)) mark t)
    (fun o => (o.getD ∅).image fun p => p.1.1) key ?_
  rw [card_pair_eq, enumBudget]
  apply Nat.floor_le_floor
  -- `8192 (1 + 8 √(N (t + 1))) ≤ 57344 n √(nτ)`
  have hN : (n.choose 2 : ℝ) * 2 ≤ n * n := by
    have h1 : n.choose 2 * 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast h1
  have ht1 : (t : ℝ) + 1 ≤ n * τ := by
    have h1 : (t : ℝ) ≤ ((n : ℝ) - 1) * τ := Nat.floor_le (by nlinarith)
    nlinarith
  have hnτ : (1 : ℝ) ≤ n * τ := by nlinarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt (n * τ) := Real.one_le_sqrt.mpr hnτ
  have hsq : 8 * Real.sqrt ((n.choose 2 : ℝ) * ((t : ℝ) + 1)) ≤ 6 * n * Real.sqrt (n * τ) := by
    have hN0 : (0 : ℝ) ≤ n.choose 2 := by positivity
    have h64 : Real.sqrt (64 * ((n.choose 2 : ℝ) * ((t : ℝ) + 1)))
        = 8 * Real.sqrt ((n.choose 2 : ℝ) * ((t : ℝ) + 1)) := by
      rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h36 : Real.sqrt ((6 * n) ^ 2 * (n * τ)) = 6 * n * Real.sqrt (n * τ) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [← h64, ← h36]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_right ht1 hN0
    nlinarith
  nlinarith

/-! ## LearnContraction -/

/-- **LearnContraction, adjacency matrix** [AL, Algorithm 4 and Lemma 18]: for a public partition
`P` and cap `M`, one algorithm returns the crossing edges of `P` with their weights, or `none` when
there are more than `M` of them, with error at most `1/16` and `enumBudget (n choose 2) M`
matrix queries. -/
theorem learnContraction_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v)
    (P : Finpartition (univ : Finset (Fin n))) (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) C (Option (Finset (Sym2 (Fin n) × ℚ))) W),
      ComputesWithErrorOn A (enumBudget (n.choose 2) M)
        (fun x => matrixRead code (G x)) (fun x => learnContraction (G x) P M) (1 / 16) := by
  classical
  let mark : Pair n → C → Bool := fun e c =>
    decide ((¬ ∃ p ∈ P.parts, ∀ y ∈ e.1, y ∈ p) ∧ 0 < dec c)
  have key : ∀ x, (enumUpTo mark M (matrixRead code (G x))).map
      (fun F => F.image fun p => (p.1.1, dec p.2)) = learnContraction (G x) P M := by
    intro x
    have hset : markedSet mark (matrixRead code (G x))
        = (univ : Finset (Pair n)).filter fun j => j.1 ∈ crossingEdges (G x) P := by
      ext j
      simp only [markedSet, mem_filter, mem_univ, true_and, mark, matrixRead,
        dec_wPair (hdec x), decide_eq_true_eq, crossingEdges, WGraph.edges]
      tauto
    obtain ⟨hcard, him⟩ := filter_pair (crossingEdges (G x) P)
      fun e he => not_isDiag_of_mem_edges (mem_edges_of_mem_crossingEdges he)
    rw [enumUpTo, learnContraction, hset, hcard]
    split_ifs
    · rw [Option.map_some, image_image]
      conv_rhs => rw [← him, image_image]
      refine congrArg some (image_congr fun j _ => ?_)
      simp [matrixRead, dec_wPair (hdec x)]
    · rfl
  refine exists_alg_post (exists_enum_alg (fun x => matrixRead code (G x)) mark M)
    (fun o => o.map fun F => F.image fun p => (p.1.1, dec p.2)) key ?_
  rw [card_pair_eq]

/-! ## Extreme weights -/

/-- With fewer than two vertices there is no edge. -/
private lemma edges_eq_empty_of_lt {G : WGraph (Fin n)} (hn : n < 2) : G.edges = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => not_isDiag_of_mem_edges he ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff]
    exact Fin.ext (by omega)

private lemma pair_nonempty (hn : 2 ≤ n) : Nonempty (Pair n) :=
  ⟨⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Sym2.mk_isDiag_iff]⟩⟩

/-- The largest weight is the maximum over all pairs. -/
private lemma maxFun_wPair (G : WGraph (Fin n)) [Nonempty (Pair n)] :
    (maxFun fun j : Pair n => G.wPair j.1) = maxWeight G := by
  rw [maxFun_eq_iff, maxWeight]
  split_ifs with h
  · obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup' h G.wPair
    refine ⟨⟨⟨e, not_isDiag_of_mem_edges he⟩, hmax.symm⟩, fun j => ?_⟩
    by_cases hj : j.1 ∈ G.edges
    · exact le_sup' G.wPair hj
    · have h0 : G.wPair j.1 ≤ 0 := not_lt.mp fun hp => hj (mem_filter.2 ⟨mem_univ _, hp⟩)
      exact h0.trans ((wPair_nonneg G e).trans (le_sup' G.wPair he))
  · have h0 : ∀ j : Pair n, G.wPair j.1 = 0 := fun j =>
      le_antisymm (not_lt.mp fun hp => h ⟨j.1, mem_filter.2 ⟨mem_univ _, hp⟩⟩)
        (wPair_nonneg G _)
    exact ⟨⟨Classical.arbitrary _, h0 _⟩, fun j => (h0 j).le⟩

/-- The smallest positive weight is the minimum over all pairs of positive weight. -/
private lemma maxFun_posWeight (G : WGraph (Fin n)) [Nonempty (Pair n)] :
    (maxFun fun j : Pair n =>
        OrderDual.toDual (if 0 < G.wPair j.1 then ((G.wPair j.1 : ℚ) : WithTop ℚ) else ⊤))
      = OrderDual.toDual (if h : G.edges.Nonempty then ((G.edges.inf' h G.wPair : ℚ) : WithTop ℚ)
          else ⊤) := by
  rw [maxFun_eq_iff]
  split_ifs with h
  · obtain ⟨e, he, hmin⟩ := exists_mem_eq_inf' h G.wPair
    have hpos : 0 < G.wPair e := (mem_filter.1 he).2
    refine ⟨⟨⟨e, not_isDiag_of_mem_edges he⟩, ?_⟩, fun j => ?_⟩
    · simp [hpos, hmin]
    · rw [OrderDual.toDual_le_toDual]
      split_ifs with hj
      · have hj' : j.1 ∈ G.edges := mem_filter.2 ⟨mem_univ _, hj⟩
        exact WithTop.coe_le_coe.mpr (inf'_le G.wPair hj')
      · exact le_top
  · have h0 : ∀ j : Pair n, ¬ 0 < G.wPair j.1 := fun j hp =>
      h ⟨j.1, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    exact ⟨⟨Classical.arbitrary _, by simp [h0]⟩, fun j => by simp [h0]⟩


/-- **FindMaxWeight, adjacency matrix** [AL, Algorithm 5 and Lemma 18]: the largest weight with
error at most `1/16` and `⌊8192 (1 + 24 √(n choose 2))⌋` matrix queries. -/
theorem findMaxWeight_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * Real.sqrt (n.choose 2))⌋₊
        (fun x => matrixRead code (G x)) (fun x => maxWeight (G x)) (1 / 16) := by
  classical
  rcases lt_or_ge n 2 with hn | hn
  · refine exists_alg_const 0 (fun x => ?_) _ (by norm_num)
    rw [maxWeight, edges_eq_empty_of_lt hn]
    simp
  have := pair_nonempty hn
  set Sv : Finset ℚ := univ.image dec
  let m : C → {q // q ∈ Sv} := fun c => ⟨dec c, mem_image_of_mem _ (mem_univ c)⟩
  have : Nonempty {q // q ∈ Sv} := ⟨m (code 0)⟩
  have hd := hasDual_maxMap (ι := Pair n) (A := {q // q ∈ Sv}) m
  refine exists_alg_post
    (exists_alg_of_hasDualOn (hd.restrictToOn fun x => matrixRead code (G x)) (by positivity))
    (fun a => (a : ℚ)) (fun x => ?_) ?_
  · have hstrict : StrictMono (fun a : {q // q ∈ Sv} => (a : ℚ)) := fun _ _ h => h
    rw [← maxFun_strictMono hstrict, ← maxFun_wPair]
    simp [m, matrixRead, dec_wPair (hdec x)]
  · rw [card_pair_eq]

/-- **The smallest positive weight, adjacency matrix** [AL, proof of Theorem 19]: with error at
most `1/16` and `⌊8192 (1 + 24 √(n choose 2))⌋` matrix queries. -/
theorem findMinWeight_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C ℚ W),
      ComputesWithErrorOn A ⌊8192 * (1 + 24 * Real.sqrt (n.choose 2))⌋₊
        (fun x => matrixRead code (G x)) (fun x => minWeight (G x)) (1 / 16) := by
  classical
  rcases lt_or_ge n 2 with hn | hn
  · refine exists_alg_const 0 (fun x => ?_) _ (by norm_num)
    rw [minWeight, edges_eq_empty_of_lt hn]
    simp
  have := pair_nonempty hn
  let m₀ : C → (WithTop ℚ)ᵒᵈ := fun c =>
    OrderDual.toDual (if 0 < dec c then ((dec c : ℚ) : WithTop ℚ) else ⊤)
  set Sv : Finset (WithTop ℚ)ᵒᵈ := univ.image m₀
  let m : C → {q // q ∈ Sv} := fun c => ⟨m₀ c, mem_image_of_mem _ (mem_univ c)⟩
  have : Nonempty {q // q ∈ Sv} := ⟨m (code 0)⟩
  have hd := hasDual_maxMap (ι := Pair n) (A := {q // q ∈ Sv}) m
  refine exists_alg_post
    (exists_alg_of_hasDualOn (hd.restrictToOn fun x => matrixRead code (G x)) (by positivity))
    (fun a => WithTop.untopD 0 (OrderDual.ofDual (a : (WithTop ℚ)ᵒᵈ))) (fun x => ?_) ?_
  · have hstrict : StrictMono (fun a : {q // q ∈ Sv} => (a : (WithTop ℚ)ᵒᵈ)) := fun _ _ h => h
    rw [← maxFun_strictMono hstrict]
    have hval : (fun j : Pair n => ((m (matrixRead code (G x) j) : {q // q ∈ Sv}) :
        (WithTop ℚ)ᵒᵈ)) = fun j : Pair n => OrderDual.toDual
          (if 0 < (G x).wPair j.1 then (((G x).wPair j.1 : ℚ) : WithTop ℚ) else ⊤) := by
      funext j
      simp [m, m₀, matrixRead, dec_wPair (hdec x)]
    rw [hval, maxFun_posWeight, minWeight]
    split_ifs <;> rfl
  · rw [card_pair_eq]

/-! ## The minimum star -/

/-- **FindMinStar, adjacency matrix** [AL, Algorithm 1 and Lemma 18]: the least weighted degree
with the least vertex attaining it, with error at most `1/16` and `⌊8192 (1 + 48 (n - 1) √n)⌋`
matrix queries. -/
theorem findMinStar_matrix (G : X → WGraph (Fin n)) (code : ℚ → C) (dec : C → ℚ)
    (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) C (Option (ℚ × Fin n)) W),
      ComputesWithErrorOn A ⌊8192 * (1 + 48 * ((n : ℝ) - 1) * Real.sqrt n)⌋₊
        (fun x => matrixRead code (G x)) (fun x => starMin (G x)) (1 / 16) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine exists_alg_const none (fun x => ?_) _ (by norm_num)
    simp [starMin]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- a vertex is valued by its weighted degree and its label, in the dual lexicographic order
  let e : (v : Fin n) → {u : Fin n // u ≠ v} → Pair n := fun v u =>
    ⟨s(v, u.1), fun h => u.2 (Sym2.mk_isDiag_iff.1 h).symm⟩
  let g : Fin n → (Pair n → C) → (Lex (ℚ × Fin n))ᵒᵈ := fun v y =>
    OrderDual.toDual (toLex (∑ u : {u : Fin n // u ≠ v}, dec (y (e v u)), v))
  have hg : ∀ v, HasDual (g v) (2 * ((n : ℝ) - 1)) := by
    intro v
    have he : Function.Injective (e v) := fun a b hab =>
      Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val hab))
    have h := (hasDual_two_mul_card (ι := {u : Fin n // u ≠ v}) (σ := C)
      fun z => OrderDual.toDual (toLex (∑ u, dec (z u), v))).pullback he
    have hc : (Fintype.card {u : Fin n // u ≠ v} : ℝ) = n - 1 := by
      rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
    rw [hc] at h
    exact h
  have hmax := HasDual.max' (Pi := Fin n) (A := (Lex (ℚ × Fin n))ᵒᵈ) (by linarith) hg
  have : Nonempty (Lex (ℚ × Fin n))ᵒᵈ := ⟨OrderDual.toDual (toLex (0, ⟨0, hn⟩))⟩
  refine exists_alg_post
    (exists_alg_of_hasDualOn (hmax.restrictToOn fun x => matrixRead code (G x))
      (by positivity))
    (fun a => some (ofLex (OrderDual.ofDual a))) (fun x => ?_) ?_
  · have hval : ∀ v, g v (matrixRead code (G x))
        = OrderDual.toDual (toLex (cutWeight (G x) {v}, v)) := by
      intro v
      have hsum : ∑ u : {u : Fin n // u ≠ v}, dec (matrixRead code (G x) (e v u))
          = cutWeight (G x) {v} := by
        rw [cutWeight, sum_singleton]
        rw [Finset.sum_subtype ({v}ᶜ : Finset (Fin n)) (p := fun u => u ≠ v)
          (fun u => by simp)]
        refine sum_congr rfl fun u _ => ?_
        simp [e, matrixRead, hdec x]
      simp only [g, hsum]
    have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty
    have hmf : (maxFun fun v => g v (matrixRead code (G x)))
        = OrderDual.toDual (univ.inf' hne fun v => toLex (cutWeight (G x) {v}, v)) := by
      rw [maxFun_eq_iff]
      obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' hne fun v => toLex (cutWeight (G x) {v}, v)
      refine ⟨⟨v, by rw [hval, hv]⟩, fun u => ?_⟩
      rw [hval, OrderDual.toDual_le_toDual]
      exact inf'_le _ (mem_univ u)
    rw [hmf, starMin, dite_eq_left hne]
    rfl
  · apply le_of_eq
    congr 2
    rw [Fintype.card_fin]
    ring

end Upper

end QuantumQueryProblems.MinimumCut
