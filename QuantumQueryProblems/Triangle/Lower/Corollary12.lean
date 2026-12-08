import QuantumQueryProblems.Triangle.Lower.SubgraphReduction
import QuantumQueryProblems.Triangle.Lower.Detection
import QuantumQueryProblems.Triangle.Upper.PlainEndpoints

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Corollary 1.2: detecting a connected non-bipartite subgraph

Cornelissen–Gilani–Zhou, Corollary 1.2: for every fixed connected non-bipartite graph `H`,
detecting `H` as a subgraph of an `N`-vertex graph needs `Ω(N^{13/12})` quantum queries. They
derive it from [GZ26, Corollary 5.3] and the search-to-decision reduction of [CGP26]. Here the
reduction from triangles is the deterministic one of `SubgraphReduction`, and the triangle bound
is `detection_lower`.

For `H` on a finite type `U` with `k = |U|` vertices and `N ≥ 3·10⁸ k`, put `n = ⌊N/k⌋`. A
detector for `H` on `N` vertices, run on `triRed H col G` placed on `Fin N` with the remaining
vertices isolated, detects triangles in `G` on `n` vertices with the same number of queries: each
adjacency bit of the placed graph is a known constant or one adjacency bit of `G`. So
`detection_lower` applies, and `n ≥ N/(2k)`.

* `corollary_1_2`: XOR oracle, `(N/(2k))^{13/12}/(2·10¹⁶) ≤ t`.
* `corollary_1_2_std`: value oracle, `(N/(2k))^{13/12}/(4·10¹⁶) ≤ t`.
* `Plain.corollary_1_2_plain`: standard XOR model on the pairs of distinct vertices,
  `(N/(2k))^{13/12}/(2·10¹⁶) ≤ t`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped SimpleGraph

/-- **A correct output for detecting `H`**: `true` exactly when the graph contains `H` as a
subgraph. -/
def IsSubgraphDetectOut {U : Type} (H : SimpleGraph U) {N : ℕ} (G : SimpleGraph (Fin N))
    (b : Bool) : Prop :=
  b = true ↔ H ⊑ G

noncomputable instance {U : Type} (H : SimpleGraph U) {N : ℕ} (G : SimpleGraph (Fin N)) :
    DecidablePred (IsSubgraphDetectOut H G) :=
  Classical.decPred _

/-! ## A known mask on the oracle -/

section Mask

open Matrix

variable {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- **XOR-ing a known mask into the input.** `maskAlg A m` applies the XOR oracle of the fixed
string `m` after each query, so on input `a` it runs as `A` on `m ⊕ a` (`xorState_maskAlg`). -/
noncomputable def maskAlg (A : QAlg ι Bool O W) (m : ι → Bool) : QAlg ι Bool O W where
  init := A.init
  init_isQState := A.init_isQState
  step
    | 0 => A.step 0
    | t + 1 => A.step (t + 1) * xorOracleMat m
  step_unitary
    | 0 => A.step_unitary 0
    | _ + 1 => Submonoid.mul_mem _ (A.step_unitary _) (xorOracleMat_mem_unitaryGroup m)
  readout := A.readout

/-- Two XOR oracles in a row are the XOR oracle of the sum. -/
private lemma xorOracleMat_mulVec_mulVec (m a : ι → Bool) (ψ : QBasis ι Bool W → ℂ) :
    xorOracleMat m *ᵥ (xorOracleMat a *ᵥ ψ) = xorOracleMat (fun i => xor (m i) (a i)) *ᵥ ψ := by
  funext p
  rw [xorOracleMat_mulVec_apply, xorOracleMat_mulVec_apply, xorOracleMat_mulVec_apply]
  rcases p with ⟨_ | i, t, w⟩
  · rfl
  · cases t with
    | none => rfl
    | some b => simp

/-- **The masked state**: after `t` queries on input `a`, `maskAlg A m` is in the state of `A`
after `t` queries on input `m ⊕ a`. -/
lemma xorState_maskAlg [DecidableEq O] (A : QAlg ι Bool O W) (m a : ι → Bool) (t : ℕ) :
    xorState (maskAlg A m) a t = xorState A (fun i => xor (m i) (a i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [xorState_succ, xorState_succ, ih,
      show (maskAlg A m).step (t + 1) = A.step (t + 1) * xorOracleMat m from rfl,
      ← Matrix.mulVec_mulVec, xorOracleMat_mulVec_mulVec]

/-- **The masked success**: `maskAlg A m` succeeds on the read `read x` with the probability with
which `A` succeeds on `m ⊕ read x`, for every relation. -/
lemma xorSuccessProbOn_maskAlg [DecidableEq O] {X : Type} [Fintype X] (A : QAlg ι Bool O W)
    (m : ι → Bool) (t : ℕ) (read : X → ι → Bool) (Good : X → O → Prop)
    [∀ x, DecidablePred (Good x)] (x : X) :
    xorSuccessProbOn (maskAlg A m) t read Good x
      = xorSuccessProbOn A t (fun x i => xor (m i) (read x i)) Good x := by
  rw [xorSuccessProbOn, xorSuccessProbOn, xorState_maskAlg]
  rfl

end Mask

/-! ## Placing the reduction graph on `Fin N` -/

section Place

/-- Equivalent predicates have the same good mass. -/
private lemma goodProb_congr_pred' {B O : Type} [Fintype B] (rd : B → O)
    (P Q : O → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ y, P y ↔ Q y)
    (ψ : B → ℂ) : goodProb rd P ψ = goodProb rd Q ψ := by
  classical
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun x _ => by simp only [h]

private lemma adjRead_eq_true_iff {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) :
    adjRead G s(u, v) = true ↔ G.Adj u v := by
  unfold adjRead
  simp

/-- In a connected non-bipartite graph every vertex has a neighbour. -/
private lemma exists_adj_of_connected {U : Type} {H : SimpleGraph U} (hconn : H.Connected)
    (hbip : ¬ H.Colorable 2) (h : U) : ∃ h', H.Adj h h' := by
  by_contra hno
  push Not at hno
  have key : ∀ y, y = h := fun y => by
    by_contra hy
    obtain ⟨p⟩ := hconn.preconnected h y
    cases p with
    | nil => exact hy rfl
    | cons hadj _ => exact hno _ hadj
  exact hbip ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {a b} hab =>
    absurd ((key a).trans (key b).symm) hab.ne⟩

/-- **Isolated vertices do not matter**: if every vertex of `H` has a neighbour, `H` is contained
in the image of `K` under an injective map exactly when it is contained in `K`. -/
private lemma isContained_map_iff {U V V' : Type} {H : SimpleGraph U} {K : SimpleGraph V}
    (f : V ↪ V') (hH : ∀ h, ∃ h', H.Adj h h') : H ⊑ K.map f ↔ H ⊑ K := by
  refine ⟨fun ⟨ψ⟩ => ?_, fun h => h.trans ⟨(SimpleGraph.Embedding.map f K).toCopy⟩⟩
  have hrange : ∀ h, ∃ a, f a = ψ h := fun h => by
    obtain ⟨h', hh'⟩ := hH h
    obtain ⟨-, a, b, -, ha, -⟩ := (SimpleGraph.map_adj' _ _ _ _).mp (ψ.toHom.map_rel hh')
    exact ⟨a, ha⟩
  choose back hback using hrange
  refine ⟨⟨⟨back, fun {x y} hxy => ?_⟩, fun x y hxy => ψ.injective ?_⟩⟩
  · have h2 : (K.map f).Adj (ψ x) (ψ y) := ψ.toHom.map_rel hxy
    rwa [← hback x, ← hback y, SimpleGraph.map_adj_apply] at h2
  · have h2 := congrArg f (show back x = back y from hxy)
    rw [hback, hback] at h2
    exact h2

/-- **Each bit of the placed graph is a known constant or one bit of `G`**: for each pair `e` of
vertices of `Fin N` there are `o` and `b` with `adjRead (P G) e = b ⊕ padRead o (adjRead G) e`
for every graph `G` on `Fin n`, where `P G` is `triRed H col G` placed by `f`. -/
private lemma exists_bit {U : Type} (H : SimpleGraph U) (col : U → Fin 3) {n N : ℕ}
    (f : U × Fin n ↪ Fin N) (e : Sym2 (Fin N)) :
    ∃ (o : Option (Sym2 (Fin n))) (b : Bool), ∀ G : SimpleGraph (Fin n),
      adjRead ((triRed H col G).map f) e = xor b (padRead (fun _ => o) (adjRead G) e) := by
  classical
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : (∃ p, f p = i) ∧ ∃ q, f q = j
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hij
      by_cases hH : H.Adj p.1 q.1
      · by_cases hc : col p.1 = col q.1
        · refine ⟨none, decide (p.2 = q.2), fun G => ?_⟩
          rw [Bool.eq_iff_iff, adjRead_eq_true_iff, SimpleGraph.map_adj_apply, triRed_adj]
          simp [padRead, hH, hc]
        · refine ⟨some s(p.2, q.2), false, fun G => ?_⟩
          rw [Bool.eq_iff_iff, adjRead_eq_true_iff, SimpleGraph.map_adj_apply, triRed_adj]
          simp [padRead, hH, hc, adjRead_eq_true_iff]
      · refine ⟨none, false, fun G => ?_⟩
        rw [Bool.eq_iff_iff, adjRead_eq_true_iff, SimpleGraph.map_adj_apply, triRed_adj]
        simp [padRead, hH]
    · refine ⟨none, false, fun G => ?_⟩
      rw [Bool.eq_iff_iff, adjRead_eq_true_iff]
      simp only [padRead, Bool.false_xor, Bool.false_eq_true, iff_false]
      rw [SimpleGraph.map_adj']
      rintro ⟨-, a, b, -, ha, hb⟩
      exact hij ⟨⟨a, ha⟩, b, hb⟩

end Place

/-- **[CGZ] Corollary 1.2**, XOR oracle on `Sym2 (Fin N)`. For a connected non-bipartite graph `H`
on a finite type `U` and `N ≥ 3·10⁸ |U|`, an algorithm making `t` queries that says whether the
graph contains `H`, correctly with probability at least `2/3` on every `N`-vertex graph, has
`(N/(2|U|))^{13/12}/(2·10¹⁶) ≤ t`. -/
theorem corollary_1_2 {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ xorSuccessProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t := by
  classical
  obtain ⟨col, hcol⟩ := exists_triangle_reduction H hconn hbip
  have hH := exists_adj_of_connected hconn hbip
  set k := Fintype.card U with hk
  have hk0 : 0 < k := Fintype.card_pos_iff.mpr hconn.nonempty
  set n := N / k with hn
  have hn0 : 300000000 ≤ n := (Nat.le_div_iff_mul_le hk0).mpr hN
  obtain ⟨f⟩ : Nonempty (U × Fin n ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_div_le N k)
  choose φ m hφ using fun e => exists_bit H col f e
  -- the triangle detector: mask the known ones, pad the known zeros
  have hB : ∀ G : SimpleGraph (Fin n), 2 / 3 ≤
      xorSuccessProbOn ((maskAlg A m).restrictIdx φ) t adjRead (fun G b => IsDetectOut G b) G := by
    intro G
    have hread : (fun i => xor (m i) (padRead φ (adjRead G) i))
        = adjRead ((triRed H col G).map f) := funext fun e => (hφ e G).symm
    rw [xorSuccessProbOn_restrictIdx, xorSuccessProbOn_maskAlg, xorSuccessProbOn, hread]
    refine (hA ((triRed H col G).map f)).trans_eq (goodProb_congr_pred' _ _ _ (fun b => ?_) _)
    simp only [IsSubgraphDetectOut, IsDetectOut, isContained_map_iff f hH, hcol]
  have hdet := detection_lower hn0 _ t hB
  have hNn : (N : ℝ) / (2 * k) ≤ n := by
    have h1 : N < n * k + k := Nat.lt_div_mul_add hk0
    have h2 : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
    have h3 : N ≤ 2 * k * n := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by linarith : N ≤ n * (2 * k))
  calc ((N : ℝ) / (2 * k)) ^ ((13 : ℝ) / 12) / 20000000000000000
      ≤ (n : ℝ) ^ ((13 : ℝ) / 12) / 20000000000000000 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hNn (by norm_num))
          (by norm_num)
    _ ≤ t := hdet

/-- **[CGZ] Corollary 1.2**, value oracle: `(N/(2|U|))^{13/12}/(4·10¹⁶) ≤ t`. -/
theorem corollary_1_2_std {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ successProbOn A t adjRead (fun G b => IsSubgraphDetectOut H G b) G) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 40000000000000000 ≤ t := by
  have h := corollary_1_2 H hconn hbip hN (A.simToXor t) (2 * t) fun G => by
    rw [xorSuccessProbOn_simToXor]
    exact hA G
  push_cast at h
  linarith

end QuantumQueryProblems.Triangle.Lower

namespace QuantumQueryProblems.Triangle.Plain

open QuantumQueryComplexity QuantumQueryComplexity.Plain Lower
open scoped SimpleGraph

/-- The embedding preserves relational success. -/
private lemma goodProb_toXor_state {ι O W : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
    [DecidableEq O] [Fintype W] [DecidableEq W] (A : PAlg ι O W) (Good : O → Prop)
    [DecidablePred Good] (a : ι → Bool) (t : ℕ) :
    goodProb A.toXor.readout Good (xorState A.toXor a t)
      = goodProb A.readout Good (A.state a t) := by
  rw [goodProb_eq_sum, goodProb_eq_sum]
  simp only [qProb_toXor_state]

/-- From the standard model to the XOR model on `Sym2 (Fin N)`, along the inclusion of the
distinct pairs. -/
private lemma xorSuccessProbOn_toXor_restrictIdx {N : ℕ} {O W : Type} [Fintype O]
    [DecidableEq O] [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) O W) (t : ℕ)
    (Good : SimpleGraph (Fin N) → O → Prop) [∀ G, DecidablePred (Good G)]
    (G : SimpleGraph (Fin N)) :
    xorSuccessProbOn (A.toXor.restrictIdx fun e : OffDiag N => some e.1) t adjRead Good G
      = goodProb A.readout (Good G) (A.state (offRead G) t) := by
  rw [xorSuccessProbOn_restrictIdx, xorSuccessProbOn]
  exact goodProb_toXor_state A (Good G) (offRead G) t

/-- **[CGZ] Corollary 1.2 in the standard model.** For a connected non-bipartite graph `H` on a
finite type `U` and `N ≥ 3·10⁸ |U|`, an algorithm on any finite workspace making `t` standard XOR
queries to the pairs of distinct vertices, that says whether the graph contains `H`, correctly
with probability at least `2/3` on every `N`-vertex graph, has
`(N/(2|U|))^{13/12}/(2·10¹⁶) ≤ t`. -/
theorem corollary_1_2_plain {U : Type} [Fintype U] (H : SimpleGraph U)
    (hconn : H.Connected) (hbip : ¬ H.Colorable 2) {N : ℕ}
    (hN : 300000000 * Fintype.card U ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : ∀ G : SimpleGraph (Fin N),
      2 / 3 ≤ goodProb A.readout (fun b => IsSubgraphDetectOut H G b) (A.state (offRead G) t)) :
    ((N : ℝ) / (2 * Fintype.card U)) ^ ((13 : ℝ) / 12) / 20000000000000000 ≤ t :=
  corollary_1_2 H hconn hbip hN _ t fun G => (hA G).trans_eq
    (xorSuccessProbOn_toXor_restrictIdx A t (fun G b => IsSubgraphDetectOut H G b) G).symm

end QuantumQueryProblems.Triangle.Plain
