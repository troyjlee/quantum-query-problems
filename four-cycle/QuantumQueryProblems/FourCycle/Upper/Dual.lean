import QuantumQueryProblems.FourCycle.Upper.LearningGraph
import QuantumQueryComplexity.LearningGraph.Extended

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The extended learning graph and the dual adversary solution for four-cycle detection

*A superlinear quantum query lower bound for four-cycle detection*, Section 8.2 ("Weights and
flows"), Lemma 29 (The learning graph), and Theorem 28, the library's extended learning graph
theorem (`ExtLearningGraph.hasDualOn`; Carette–Laurière–Magniez, Theorem 3.3).

Each query node `q` gets two positive weights `w₀(q), w₁(q)` (`weight t`), with a parameter
`t > 0` (the paper's `λ`):

* a row node whose recorded answers contain `k` ones: `w₀ = h(k) = (t + k)(t + k + 1)/t` (`hW`),
  `w₁ = N`;
* a continuation node with completed neighborhood `S`: `w₀ = 1`, `w₁ = max(1, |S|)`.

The extended learning graph (`upperGraph`) has the vertices, arcs and labels of
`Upper.LearningGraph`. A graph crosses each arc `a` at one node `q` (`Arc.node`). A graph `G`
without a four-cycle has the weight `w_{G_e}(q)` on `a` if it visits `q`, with queried edge `e`,
and `0` otherwise (`negArcWeight`); a graph `H` has the weight `w_{1−H_e}(q)` if it visits `q`
(`posArcWeight`), and if it has a four-cycle it sends a unit flow along the path of its chosen pair
(`pathOf`). The two weights agree where `G` and `H` agree on the tail label of an arc and differ
at its queried edge, because they then cross it at the same node and visit that node together
(`node_eq_and_negVisits_iff_of_agree`). The negative complexity of `G` is the total weight of the
nodes it visits, `∑_q negPay` (`sum_negArcWeight`), and the positive complexity of `H` is
`∑_q posPay`, the sum of `1/w_{1−H_e}(q)` along its path (`sum_posComplexity`); these are the
squared norms of the coefficients `negCoef` and `posCoef` (`sum_negCoef_sq`, `sum_posCoef_sq`),
whose bounds `Upper.WitnessCosts` proves.
`hasDualOn_upper`: witness sizes at most `A` and `B` give a promise dual of cost `√A·√B`.
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

variable {N : ℕ}

/-! ## Weights and coefficients -/

/-- **The row weight** `h(k) = (t + k)(t + k + 1)/t` after `k` ones. -/
noncomputable def hW (t : ℝ) (k : ℕ) : ℝ := (t + k) * (t + k + 1) / t

/-- The number of ones recorded in an answer prefix. -/
noncomputable def onesIn (p : Fin N → Option Bool) : ℕ := #(univ.filter fun w => p w = some true)

/-- **The node weights** `w_b(q)`: `w₀ = h(k)`, `w₁ = N` on a row node with `k` recorded ones;
`w₀ = 1`, `w₁ = max(1, |S|)` on a continuation node with completed neighborhood `S`. -/
noncomputable def weight (t : ℝ) (b : Bool) : Node N → ℝ
  | .inl ⟨_, _, p⟩ => if b then (N : ℝ) else hW t (onesIn p)
  | .inr ⟨_, S, _, _, _⟩ => if b then max 1 (#S : ℝ) else 1

theorem weight_pos {t : ℝ} (ht : 0 < t) (b : Bool) (q : Node N) : 0 < weight t b q := by
  rcases q with ⟨v, w, p⟩ | ⟨v, S, u, w, p⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast v.pos
    cases b
    · simp only [weight, Bool.false_eq_true, ite_false, hW]
      positivity
    · simpa [weight] using hN
  · cases b <;> simp [weight]

/-- **The negative coefficients for node weights `w`**: `√(w_{G_e}(q))` at a node `q` visited by
`G` with queried edge `e`, and `0` otherwise. -/
noncomputable def negCoefW (w : Bool → Node N → ℝ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N))
    (q : Node N) : ℝ := by
  classical exact
    if NegVisits G q ∧ q.edge = e then Real.sqrt (w (adjRead G e) q) else 0

/-- **The positive coefficients for node weights `w`** along the path of `(v, u)`:
`1/√(w_{1−H_e}(q))` at a visited node `q` with queried edge `e`, and `0` otherwise. -/
noncomputable def posCoefW (w : Bool → Node N → ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N)
    (e : Sym2 (Fin N)) (q : Node N) : ℝ := by
  classical exact
    if PosVisits H v u q ∧ q.edge = e then 1 / Real.sqrt (w (!adjRead H e) q) else 0

/-- **The negative coefficients** of the construction: `negCoefW` at the weights `weight t`. -/
noncomputable def negCoef (t : ℝ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (q : Node N) :
    ℝ :=
  negCoefW (weight t) G e q

/-- **The positive coefficients** of the construction: `posCoefW` at the weights `weight t`. -/
noncomputable def posCoef (t : ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N) (e : Sym2 (Fin N))
    (q : Node N) : ℝ :=
  posCoefW (weight t) H v u e q

/-- What a negative graph pays at a node: the weight of its answer if it visits the node. -/
noncomputable def negPay (t : ℝ) (G : SimpleGraph (Fin N)) (q : Node N) : ℝ := by
  classical exact if NegVisits G q then weight t (adjRead G q.edge) q else 0

/-- What a positive graph pays at a node of its path: the reciprocal weight of the opposite
answer. -/
noncomputable def posPay (t : ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N) (q : Node N) : ℝ := by
  classical exact if PosVisits H v u q then 1 / weight t (!adjRead H q.edge) q else 0

/-- The squared norm of the negative witness is the total weight of the visited nodes. -/
theorem sum_negCoef_sq {t : ℝ} (ht : 0 < t) (G : SimpleGraph (Fin N)) :
    ∑ e, ∑ q, negCoef t G e q * negCoef t G e q = ∑ q, negPay t G q := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : NegVisits G q
  · have hw := (weight_pos ht (adjRead G q.edge) q).le
    simp [negCoef, negCoefW, negPay, hq, ite_mul, mul_ite, Real.mul_self_sqrt hw]
  · simp [negCoef, negCoefW, negPay, hq]

/-- The squared norm of the positive witness is the total reciprocal weight along its path. -/
theorem sum_posCoef_sq {t : ℝ} (ht : 0 < t) (H : SimpleGraph (Fin N)) (v u : Fin N) :
    ∑ e, ∑ q, posCoef t H v u e q * posCoef t H v u e q = ∑ q, posPay t H v u q := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : PosVisits H v u q
  · have hw := (weight_pos ht (!adjRead H q.edge) q).le
    simp only [posCoef, posCoefW, posPay, hq, true_and, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hw, one_div]
  · simp [posCoef, posCoefW, posPay, hq]

/-! ## The extended learning graph -/

/-- **The negative weight** of an arc for a graph: what the graph pays at the node where it
crosses the arc. -/
noncomputable def negArcWeight (t : ℝ) (G : SimpleGraph (Fin N)) (a : Arc N) : ℝ :=
  negPay t G (a.node G)

/-- **The positive weight** of an arc for a graph: the weight of the opposite answer at the node
where it crosses the arc, if it visits that node, and `0` otherwise. -/
noncomputable def posArcWeight (t : ℝ) (H : SimpleGraph (Fin N)) (a : Arc N) : ℝ := by
  classical
  exact if NegVisits H (a.node H) then weight t (!adjRead H a.edge) (a.node H) else 0

open Classical in
/-- **The path of a graph**: the path of its chosen pair if it has a four-cycle. -/
noncomputable def pathOf (H : SimpleGraph (Fin N)) : List (Arc N) :=
  if h : HasFourCycle H then posPath H (posPair h).1 (posPair h).2 else []

theorem pathOf_of_hasFourCycle {H : SimpleGraph (Fin N)} (h : HasFourCycle H) :
    pathOf H = posPath H (posPair h).1 (posPair h).2 := by
  classical
  rw [pathOf, dite_eq_left h]

private theorem hasFourCycle_of_answer {H : SimpleGraph (Fin N)} (h : fourCycleAnswer H = true) :
    HasFourCycle H :=
  (fourCycleAnswer_eq_true_iff _).1 h

private theorem not_hasFourCycle_of_answer {G : SimpleGraph (Fin N)}
    (h : fourCycleAnswer G = false) : ¬ HasFourCycle G := by
  rw [← fourCycleAnswer_eq_true_iff, h]
  simp

/-- A sum over the nodes of a function supported on the nodes a graph visits is the sum over the
arcs at the nodes where the graph crosses them. -/
theorem sum_arc_node {G : SimpleGraph (Fin N)} (f : Node N → ℝ)
    (hf : ∀ q, f q ≠ 0 → NegVisits G q) : ∑ a : Arc N, f (a.node G) = ∑ q, f q := by
  refine Fintype.sum_of_injective (Arc.node G) (Arc.node_injective G) _ _ (fun q hq => ?_)
    fun _ => rfl
  by_contra hne
  exact hq ⟨q.arc, node_arc_of_negVisits (hf q hne)⟩

/-- **The extended learning graph** of the four-cycle strategy, for a family of graphs
`g : X → SimpleGraph (Fin N)` read through `Lower.adjRead` and deciding `Lower.fourCycleAnswer`:
the vertices, arcs and labels of `Upper.LearningGraph`, the negative weights `negArcWeight`, the
positive weights `posArcWeight`, and unit flows along the paths `pathOf`. -/
noncomputable def upperGraph {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t : ℝ}
    (ht : 0 < t) :
    ExtLearningGraph (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x)) (Vtx N)
      (Arc N) :=
  ExtLearningGraph.ofPaths Vtx.root Arc.tail Arc.head Vtx.label Arc.edge rfl label_head
    (fun x a => negArcWeight t (g x) a) (fun x a => posArcWeight t (g x) a)
    (fun y a _ => by
      classical
      unfold negArcWeight negPay
      split_ifs
      · exact (weight_pos ht _ _).le
      · exact le_rfl)
    (fun x a _ => by
      classical
      unfold posArcWeight
      split_ifs
      · exact (weight_pos ht _ _).le
      · exact le_rfl)
    (fun x y a _ _ hagree hd => by
      classical
      obtain ⟨hnode, hiff⟩ := node_eq_and_negVisits_iff_of_agree (G := g y) (H := g x)
        fun i hi => (hagree i hi).symm
      have hb : adjRead (g y) a.edge = !adjRead (g x) a.edge := by
        revert hd
        cases adjRead (g x) a.edge <;> cases adjRead (g y) a.edge <;> simp
      unfold negArcWeight negPay posArcWeight
      rw [Arc.edge_node, hnode, hb]
      rw [hnode] at hiff
      by_cases hx : NegVisits (g x) (a.node (g x))
      · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (fun h => hx (hiff.mp h)), ite_eq_right hx])
    (fun x => pathOf (g x))
    (fun x hx => by
      rw [pathOf_of_hasFourCycle (hasFourCycle_of_answer hx)]
      exact posPath_ne_nil _ _ _)
    (fun x hx => by
      rw [pathOf_of_hasFourCycle (hasFourCycle_of_answer hx)]
      exact posPath_nodup _ _ _)
    (fun x hx => by
      rw [pathOf_of_hasFourCycle (hasFourCycle_of_answer hx)]
      exact posPath_isChain _ _ _)
    (fun x hx => by
      rw [pathOf_of_hasFourCycle (hasFourCycle_of_answer hx)]
      exact posPath_start _ _ _)
    (fun x a hx ha => by
      classical
      have h := hasFourCycle_of_answer hx
      rw [pathOf_of_hasFourCycle h, mem_posPath] at ha
      have hv := negVisits_of_posVisits (isPosPair_posPair h).1 ha
      unfold posArcWeight
      rw [ite_eq_left hv]
      exact (weight_pos ht _ _).ne')
    (fun x y hx hy => by
      have h := hasFourCycle_of_answer hx
      rw [pathOf_of_hasFourCycle h]
      exact posPath_cert (not_hasFourCycle_of_answer hy) (isPosPair_posPair h))

theorem upperGraph_p {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t : ℝ} (ht : 0 < t)
    (x : X) (a : Arc N) : (upperGraph g ht).p x a = if a ∈ pathOf (g x) then 1 else 0 := by
  by_cases ha : a ∈ pathOf (g x) <;> simp [upperGraph, ExtLearningGraph.ofPaths, ha]

theorem upperGraph_w₀ {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t : ℝ} (ht : 0 < t)
    (x : X) (a : Arc N) : (upperGraph g ht).w₀ x a = negArcWeight t (g x) a := rfl

theorem upperGraph_w₁ {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t : ℝ} (ht : 0 < t)
    (x : X) (a : Arc N) : (upperGraph g ht).w₁ x a = posArcWeight t (g x) a := rfl

/-- **The negative complexity** of a graph is the total weight of the nodes it visits. -/
theorem sum_negArcWeight (t : ℝ) (G : SimpleGraph (Fin N)) :
    ∑ a, negArcWeight t G a = ∑ q, negPay t G q := by
  classical
  refine sum_arc_node _ fun q hq => ?_
  unfold negPay at hq
  by_contra hv
  exact hq (by rw [ite_eq_right hv])

/-- **The positive complexity** of a graph with a four-cycle is the sum of the reciprocal weights
along the path of its chosen pair. -/
theorem sum_posComplexity {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t : ℝ}
    (ht : 0 < t) (x : X) (h : HasFourCycle (g x)) :
    ∑ a, (upperGraph g ht).p x a ^ 2 / (upperGraph g ht).w₁ x a
      = ∑ q, posPay t (g x) (posPair h).1 (posPair h).2 q := by
  classical
  have hu := (isPosPair_posPair h).1
  rw [← sum_arc_node (G := g x) _ fun q hq => by
    unfold posPay at hq
    by_contra hv
    exact hq (by rw [ite_eq_right fun hp => hv (negVisits_of_posVisits hu hp)])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [upperGraph_p, upperGraph_w₁, pathOf_of_hasFourCycle h]
  simp only [mem_posPath]
  unfold posPay posArcWeight
  rw [Arc.edge_node]
  by_cases ha : PosVisits (g x) (posPair h).1 (posPair h).2 (a.node (g x))
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left (negVisits_of_posVisits hu ha)]
    ring
  · rw [ite_eq_right ha, ite_eq_right ha]
    ring

/-- **The dual certificate.** If every graph of the family without a four-cycle has negative
witness size at most `A > 0` and every graph with a four-cycle has positive witness size at most
`B > 0` (for its chosen pair), the family has a promise dual of cost at most `√A·√B`: the extended
learning graph theorem applied to `upperGraph`. -/
theorem hasDualOn_upper {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t A B : ℝ}
    (ht : 0 < t) (hA0 : 0 < A) (hB0 : 0 < B)
    (hA : ∀ x, ¬ HasFourCycle (g x) →
      ∑ e, ∑ q, negCoef t (g x) e q * negCoef t (g x) e q ≤ A)
    (hB : ∀ x (h : HasFourCycle (g x)),
      ∑ e, ∑ q, posCoef t (g x) (posPair h).1 (posPair h).2 e q
        * posCoef t (g x) (posPair h).1 (posPair h).2 e q ≤ B) :
    HasDualOn (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x))
      (Real.sqrt A * Real.sqrt B) := by
  rw [← Real.sqrt_mul hA0.le]
  refine (upperGraph g ht).hasDualOn hA0 hB0 (fun y hy => ?_) (fun x hx => ?_)
  · have hle := hA y (not_hasFourCycle_of_answer hy)
    rw [sum_negCoef_sq ht] at hle
    simpa only [upperGraph_w₀, sum_negArcWeight] using hle
  · have h := hasFourCycle_of_answer hx
    have hle := hB x h
    rw [sum_posCoef_sq ht] at hle
    rw [sum_posComplexity g ht x h]
    exact hle

end QuantumQueryProblems.FourCycle.Upper
