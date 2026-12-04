import QuantumQueryProblems.MinimumSTCut

/-!
# Endpoint statements of the weighted minimum s–t cut bounds

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/MinimumSTCutEndpoints.lean

The endpoints named in the README are restated here in full, with every hypothesis and constant
written out, and each restatement is proved by the theorem it restates. A change that weakens an
endpoint, or changes what it says, breaks this file. The definitions the statements rest on are
restated by their defining equations first. The axioms of the endpoints are checked by
`MinimumSTCutAxioms.lean`.

The **upper** bound is existential: one finite workspace and one algorithm, chosen before the
graph, work for every graph with at most `m` edges and every order of its neighbour lists. Every
**lower** bound holds for every finite workspace `Space`, every algorithm `A` on it and every query
count `T`.
-/

namespace QuantumQueryProblems.Test.MinimumSTCutEndpoints

open QuantumQueryComplexity MinimumCut MinimumSTCut MinimumSTCut.Lower MinimumSTCut.Upper

/-! ## Definitions -/

/-- A minimum `s`–`t` shore contains the source `s` and not the sink `t`, and its cut weight is at
most that of every other such set. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (s t : V) (S : Finset V) :
    IsMinSTShore G s t S ↔
      (s ∈ S ∧ t ∉ S) ∧ ∀ T : Finset V, s ∈ T ∧ t ∉ T → cutWeight G S ≤ cutWeight G T :=
  Iff.rfl

/-- The feasible shores are the sets that contain `s` and not `t`. -/
example {V : Type} [Fintype V] [DecidableEq V] (s t : V) (S : Finset V) :
    S ∈ shores s t ↔ s ∈ S ∧ t ∉ S :=
  mem_shores

/-- The exact minimum value is the least cut weight of a feasible shore (`0` when `s = t`, where
there is none). -/
example {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (s t : V) :
    stMinCut G s t =
      if h : (shores s t).Nonempty then (shores s t).inf' h (cutWeight G) else 0 :=
  rfl

/-- A value output is correct when it decodes to the exact minimum value. -/
example {V C : Type} [Fintype V] [DecidableEq V] (decode : C → ℚ) (G : WGraph V) (s t : V)
    (o : C) :
    IsValueOutput decode G s t o ↔ decode o = stMinCut G s t :=
  Iff.rfl

/-- The weight promise: every positive weight lies in `[1, τ]`. -/
example {n : ℕ} (τ : ℝ) (G : WGraph (Fin n)) :
    HasWeightCap τ G ↔ ∀ u v, 0 < G.w u v → 1 ≤ G.w u v ∧ (G.w u v : ℝ) ≤ τ :=
  Iff.rfl

/-- A joint answer of the upper bound is good when its shore is a minimum `s`–`t` shore and its
value code, a finite set of records `(u, v, c)`, decodes to the exact minimum value: the sum of the
decoded weights `dec c`. -/
example {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] (dec : C → ℚ) (G : WGraph (Fin n))
    (s t : Fin n) (o : JointSTAnswer n C) :
    SweepAnswerGood dec G s t o ↔
      IsMinSTShore G s t o.1 ∧ ∑ e ∈ o.2, dec e.2.2 = stMinCut G s t :=
  Iff.rfl

/-- The logarithmic factor of the budget is `⌈log₂ n⌉ + 1`. -/
example (n : ℕ) : sweepLog n = Nat.clog 2 n + 1 :=
  rfl

/-- The public edge count of the hard family is the number of edges of each of its graphs. -/
example {n : ℕ} (hn : 33 ≤ n) (τ : ℝ) (z : OffDiag (allSizeQ n) → Bool) :
    (allSizeHardGraph hn τ z).edges.card = hardFamilyEdges hn τ :=
  allSizeHardGraph_edges_eq_public hn τ z

/-! ## Theorem 1: the upper bound -/

open scoped Classical in
/-- **Theorem 1.** For vertices `s ≠ t` of `Fin n`, a public bound `m` on the number of edges and
`τ ≥ 1`, one algorithm on one finite workspace `W` returns, with probability at least `2/3`, a
minimum `s`–`t` shore together with a code of the exact cut value, within
`weightedSTQueryBudget n m τ` adjacency-array queries. It does so for every graph on `Fin n` with
at most `m` edges whose positive rational weights lie in `[1, τ]` and are recovered by the
encoding (`dec ∘ code` fixes them), and for every valid neighbour table `nb`, whatever the order of
its neighbour lists. -/
example {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0 :=
  orderedOrUnorderedArray_stMinCut_upper code dec s t hst m τ hτ

/-- **Theorem 1, the budget in closed form.** For `n ≥ 1` and `τ ≥ 1`, the budget is at most
`n + min(2m, 4.8·10¹³ n√(nτ) (⌈log₂ n⌉ + 1)⁶)`. -/
example (n m : ℕ) {τ : ℝ} (hn : 0 < n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n m τ : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) :=
  weightedSTQueryBudget_le n m hn hτ

/-! ## Theorem 2: the lower bounds -/

/-- **Theorem 2, cut value, every `n ≥ 33`.** On the hard family `allSizeHardGraph hn τ z` on
`Fin n`, with source `allSizeSource hn` and sink `allSizeTerminal hn`, indexed by the switch
patterns `z` of the counting promise, every algorithm that outputs the exact minimum cut value with
error at most `1/3` from the sorted adjacency arrays makes at least `min(n², n√(nτ))/48960`
queries. -/
example {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z o => IsValueOutput valueDecode (allSizeHardGraph hn τ z.1)
        (allSizeSource hn) (allSizeTerminal hn) o)
      (1 / 3)) :
    min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T :=
  all_n_ordered_value_lower hn hτ code valueDecode A T hA

/-- **Theorem 2, minimum shore, every `n ≥ 33`.** The same family and bound for every algorithm
that outputs a minimum `s`–`t` shore with error at most `1/3`. -/
example {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun z : CountPromise (OffDiag (allSizeQ n)) (countingLevel (allSizeQ n) (allSizeW n τ)) =>
        orderedRead code (allSizeHardGraph hn τ z.1))
      (fun z S =>
        IsMinSTShore (allSizeHardGraph hn τ z.1) (allSizeSource hn) (allSizeTerminal hn) S)
      (1 / 3)) :
    min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960 ≤ T :=
  all_n_ordered_shore_lower hn hτ code A T hA

/-- **Theorem 2, the hard family is dense**: it has at least `n²/256` edges. -/
example {n : ℕ} {τ : ℝ} (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    n ^ 2 ≤ 256 * hardFamilyEdges hn τ :=
  hardFamilyEdges_dense hn hτ

/-- **Theorem 2, cut value, `n = 4q + 1`.** For `q ≥ 8` a multiple of eight and an integer
weight bound `1 ≤ W ≤ q`, on the family `hardGraph q W x` (source `source q`, sink `terminal q`),
every algorithm that outputs the exact minimum cut value with error at most `1/3` from the sorted
adjacency arrays makes at least `n√(nW)/6120` queries, `n = 4q + 1`. -/
example {q W : ℕ} (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W) (hWq : W ≤ q)
    {C O Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C) (valueDecode : O → ℚ)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C) O Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x o => IsValueOutput valueDecode (hardGraph q W x.1) (source q) (terminal q) o)
      (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T :=
  ordered_value_lower hq hq8 hW hWq code valueDecode A T hA

/-- **Theorem 2, minimum shore, `n = 4q + 1`.** The same family and bound for every algorithm
that outputs a minimum `s`–`t` shore with error at most `1/3`. -/
example {q W : ℕ} (hq : 8 ≤ q) (hq8 : 8 ∣ q) (hW : 1 ≤ W) (hWq : W ≤ q)
    {C Space : Type} [Fintype C] [DecidableEq C] [Fintype Space] [DecidableEq Space]
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (4 * q + 1)) (ArrayAnswer (4 * q + 1) C)
      (Finset (Fin (4 * q + 1))) Space) (T : ℕ)
    (hA : SolvesWithErrorOn A T
      (fun x : CountPromise (OffDiag q) (countingLevel q W) => orderedRead code (hardGraph q W x.1))
      (fun x S => IsMinSTShore (hardGraph q W x.1) (source q) (terminal q) S) (1 / 3)) :
    ((4 * q + 1 : ℕ) : ℝ) * Real.sqrt (((4 * q + 1 : ℕ) : ℝ) * W) / 6120 ≤ T :=
  ordered_shore_lower hq hq8 hW hWq code A T hA

/-! ## Theorems 1 and 2 together: one public model -/

open scoped Classical in
/-- **Tightness in one public model.** Fix the hard family on `Fin n` (`n ≥ 33`), its source and
sink, and its public edge count `m`, with an encoding that recovers the weights `1` and
`allSizeW n τ`. Over all graphs with at most `m` edges, weights in `[1, τ]` and any neighbour
order: the algorithm of Theorem 1 returns both answers within `weightedSTQueryBudget n m τ`
queries, and every algorithm that returns the exact value, or a minimum shore, with probability at
least `2/3` makes at least `min(n², n√(nτ))/48960` queries. -/
example {n : ℕ} {τ : ℝ} {C : Type} [Fintype C] [DecidableEq C] (hn : 33 ≤ n) (hτ : 1 ≤ τ)
    (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    let s := allSizeSource hn
    let t := allSizeTerminal hn
    let m := hardFamilyEdges hn τ
    let bound := min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0) ∧
    (∀ {O W : Type} [Fintype W] [DecidableEq W] (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsValueOutput value G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsMinSTShore G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) :=
  stMinCut_dense_query_bounds hn hτ code dec hOne hHeavy

end QuantumQueryProblems.Test.MinimumSTCutEndpoints
