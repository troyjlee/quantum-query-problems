import QuantumQueryProblems.WeldedTrees.Lower.Main
import QuantumQueryProblems.WeldedTrees.WordSim

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the value-oracle and adjacency-list lower bounds (WT9)

The lower bounds of `Lower/Main.lean` are for the paper's word-XOR neighbor oracle. This file
transfers Theorem 1.1 and the two query lower bounds to two other oracle models, each through a
simulation with a stated overhead. Both models are the library's standard query
`|i, ⊥⟩ ↔ |i, y i⟩` (`QAlg.state`, `oracleMap`) on a table over labels, so there are no addresses
above `M` and no bit encoding.

* **Value oracle:** the label table `y = Function.uncurry F : Label n × Color → Label n`,
  `y (l, α) = F l α`. One value query costs two word-XOR queries (`value_simulation`).
* **Adjacency-list oracle:** `y = adjOf F : Label n × Fin 3 → Option (Label n)`; port `j` of `v`
  is the `j`-th neighbor of `v` in increasing label order, `none` if `v` has at most `j`
  neighbors (the third port of the two roots, every port of a label that is not a vertex). The
  neighbors are the labels `F v α ≠ v` (`nbrSet`); an absent edge of color `α` is the fixed point
  `F v α = v`, as in `IsWeldedTrees` and `IsWalk`, so no colors are revealed. One adjacency query
  costs six word-XOR queries (`adjacency_simulation`): three compute the colored neighbors, the
  sorted `j`-th one is swapped into the answer register, three uncompute.

Both simulations are instances of the generic `exists_wordSim` (`WordSim.lean`) and hold for every
neighbor function `F` and every relation on outputs. For the adjacency list, port `j` of `v` is
decoded from the three colored answers at the word of `v` by `adjPort` (`adjPort_oracleOf`). A
simulation with `k` word queries per query multiplies the constant of Theorem 1.1 by at most `k³`
and divides the query constant by `k`:

| Model | Theorem 1.1 | Query bounds (average, worst case) |
|---|---|---|
| word-XOR (`Lower/Main.lean`) | `6 · 10¹⁵` | `c = 1/(18 · 10¹⁵)` |
| value, `k = 2` | `48 · 10¹⁵` | `c = 1/(36 · 10¹⁵)` |
| adjacency list, `k = 6` | `1296 · 10¹⁵` | `c = 1/(108 · 10¹⁵)` |

As in `Lower/Main.lean`: label-only outputs (`IsWalk`), the hard distribution `D_sing n ⌊2n/3⌋`
fixed before the algorithm, every finite workspace, `q ≥ 1`, every height `n ≥ 16`; the worst
case is over all valid labelled welded trees graphs `IsWeldedTrees n F 0 e`, which the algorithm
sees through `Function.uncurry F` or `adjOf F`. The average success is the library's
`FinDist.avgSuccessProb`; the success on one input is
`goodProb A.readout (fun p => IsWalk F 0 p e) (A.state y q)`.

## Main statements

* `value_simulation`, `adjacency_simulation`: the simulations, with overheads `2` and `6`.
* `theorem_1_1_value`, `query_lower_bound_value`, `query_lower_bound_worstCase_value`.
* `theorem_1_1_adjacency`, `query_lower_bound_adjacency`,
  `query_lower_bound_worstCase_adjacency`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n : ℕ}

/-! ### The adjacency-list oracle -/

/-- **The neighbors of `v`** in the graph of the neighbor function `F`: the labels `F v α` other
than `v` (an absent edge of color `α` is the fixed point `F v α = v`). -/
def nbrSet (F : Label n → Color → Label n) (v : Label n) : Finset (Label n) :=
  (Finset.univ.image (F v)).erase v

/-- **The adjacency-list input** of `F`: port `j` of `v` holds the `j`-th neighbor of `v` in
increasing label order, and `none` if `v` has at most `j` neighbors. -/
def adjOf (F : Label n → Color → Label n) : Label n × Fin 3 → Option (Label n)
  | (v, j) => ((nbrSet F v).sort (· ≤ ·))[(j : ℕ)]?

/-- **Decoding a port from the three colored answers** at `v`: the words `ws α` are read as labels
(a word that is not a label counts as `v`, i.e. no edge), and port `j` is the `j`-th of the labels
other than `v`, in increasing order. -/
def adjPort (v : Label n) (j : Fin 3) (ws : Color → Word n) : Option (Label n) :=
  (((Finset.univ.image fun α => (wordLabel? (ws α)).getD v).erase v).sort (· ≤ ·))[j.val]?

/-- On the word-XOR oracle's answers at the word of `v`, the decoding is the adjacency list. -/
theorem adjPort_oracleOf (F : Label n → Color → Label n) (p : Label n × Fin 3) :
    adjPort p.1 p.2 (fun α => oracleOf F (labelWord p.1, α)) = adjOf F p := by
  rcases p with ⟨v, j⟩
  simp [adjPort, adjOf, nbrSet, oracleOf_labelWord, wordLabel?_labelWord]

/-- A simulation with equal success on every neighbor function has equal average success under
`D_sing`. -/
private theorem avgSuccessProb_eq_avgWord {I S W W' O : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {ℓ q Q : ℕ} (A : QAlg I S O W) (B : QAlg (Query n) (Word n) O W')
    (y : (Label n → Color → Label n) → I → S)
    (h : ∀ F (G : O → Prop) [DecidablePred G],
      wordSuccessProb B Q (oracleOf F) G = goodProb A.readout G (A.state (y F) q))
    (G : WTInput n ℓ → O → Prop) [∀ s, DecidablePred (G s)] :
    (Dsing n ℓ).avgSuccessProb A q (fun s => y (nbLabel s)) G =
      avgWordSuccessProb (Dsing n ℓ) B Q oracleInput G := by
  unfold FinDist.avgSuccessProb avgWordSuccessProb successProbOn oracleInput
  exact Finset.sum_congr rfl fun s _ => congrArg ((Dsing n ℓ).mass s * ·) (h _ _).symm

/-! ### The simulations -/

/-- **One value query costs two word-XOR queries.** Every algorithm `A` making value queries to
the label table `(l, α) ↦ F l α` has a simulation `B` on a larger finite workspace, independent of
`F`, such that for every `q`, every neighbor function `F` and every relation `G` on outputs, `B`
after `2q` word-XOR queries to `oracleOf F` succeeds with the probability that `A` after `q` value
queries succeeds. -/
theorem value_simulation {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg (Query n) (Word n) O W'),
      ∀ (q : ℕ) (F : Label n → Color → Label n) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * q) (oracleOf F) G =
          goodProb A.readout G (A.state (Function.uncurry F) q) := by
  -- `k = 1`: the word address of `(l, α)` is `(labelWord l, α)`; decode the answer as a label.
  obtain ⟨W', f, dec, B, h⟩ := exists_wordSim (k := 1) (by decide)
    (fun p _ => (labelWord p.1, p.2)) (fun p ws => (wordLabel? (ws 0)).getD p.1) A
  refine ⟨W', f, dec, B, fun q F G _ => ?_⟩
  have table_eq : (fun p : Label n × Color => F p.1 p.2) = Function.uncurry F := by
    funext ⟨v, a⟩; rfl
  simpa only [mul_one, oracleOf_labelWord, wordLabel?_labelWord, Option.getD_some, table_eq]
    using h q (oracleOf F) G

/-- **One adjacency-list query costs six word-XOR queries.** Every algorithm `A` making queries
to the adjacency list `adjOf F` has a simulation `B` on a larger finite workspace, independent of
`F`, such that for every `q`, every neighbor function `F` and every relation `G` on outputs, `B`
after `6q` word-XOR queries to `oracleOf F` succeeds with the probability that `A` after `q`
adjacency queries succeeds. -/
theorem adjacency_simulation {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg (Query n) (Word n) O W'),
      ∀ (q : ℕ) (F : Label n → Color → Label n) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (6 * q) (oracleOf F) G =
          goodProb A.readout G (A.state (adjOf F) q) := by
  -- `k = 3`: the word addresses of `(v, j)` are `(labelWord v, α)` for the three colors `α`.
  obtain ⟨W', f, dec, B, h⟩ := exists_wordSim (k := 3) (by decide)
    (fun p α => (labelWord p.1, α)) (fun p => adjPort p.1 p.2) A
  refine ⟨W', f, dec, B, fun q F G _ => ?_⟩
  simpa only [adjPort_oracleOf] using h q (oracleOf F) G

/-! ### The value oracle -/

/-- **Theorem 1.1 for the value oracle, `C = 48 · 10¹⁵`**: with `ℓ = ⌊2n/3⌋`, an algorithm making
`q ≥ 1` value queries to the label table outputs an entrance–exit walk with average probability at
most `48 · 10¹⁵ (q/2^{n/3} + n q³/2^n)` over `σ ∼ D_sing n ℓ`, for every `n ≥ 16`. -/
theorem theorem_1_1_value (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => Function.uncurry (nbLabel σ))
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      48 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  obtain ⟨W', _, _, B, hB⟩ := value_simulation A
  rw [avgSuccessProb_eq_avgWord A B Function.uncurry (hB q)
    (fun s p => IsWalk (nbLabel s) 0 p (exitLabel s))]
  refine (theorem_1_1_explicit hn W' B (q := 2 * q) (by omega)).trans ?_
  push_cast
  have hpos : 0 ≤ (q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  linear_combination 36 * 10 ^ 15 * hpos

/-- **The value-oracle query bound, `c = 1/(36 · 10¹⁵)`**: success at least `2/3` on average over
`D_sing n ⌊2n/3⌋` needs `(2^n/(n + 1))^{1/3}/(36 · 10¹⁵)` value queries, for every `n ≥ 16`. -/
theorem query_lower_bound_value (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ (Dsing n (2 * n / 3)).avgSuccessProb A q
      (fun σ => Function.uncurry (nbLabel σ))
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (36 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨W', _, _, B, hB⟩ := value_simulation A
  rw [avgSuccessProb_eq_avgWord A B Function.uncurry (hB q)
    (fun s p => IsWalk (nbLabel s) 0 p (exitLabel s))] at hA
  have h := query_lower_bound_explicit hn W' B (q := 2 * q) (by omega) hA
  push_cast at h
  linarith

/-- **The value-oracle worst case, `c = 1/(36 · 10¹⁵)`**: an algorithm that outputs an
entrance–exit walk with probability at least `2/3` from value queries to the label table of every
valid labelled welded trees graph of height `n ≥ 16` with entrance `0` makes at least
`(2^n/(n + 1))^{1/3}/(36 · 10¹⁵)` queries. -/
theorem query_lower_bound_worstCase_value (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Color) (Label n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (Function.uncurry F) q)) :
    1 / (36 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨W', _, _, B, hB⟩ := value_simulation A
  have h := query_lower_bound_worstCase_explicit hn W' B (q := 2 * q) (by omega)
    (fun F e hF => (hA F e hF).trans_eq (hB q F _).symm)
  push_cast at h
  linarith

/-! ### The adjacency-list oracle -/

/-- **Theorem 1.1 for the adjacency-list oracle, `C = 1296 · 10¹⁵`**: with `ℓ = ⌊2n/3⌋`, an
algorithm making `q ≥ 1` adjacency-list queries outputs an entrance–exit walk with average
probability at most `1296 · 10¹⁵ (q/2^{n/3} + n q³/2^n)` over `σ ∼ D_sing n ℓ`, for every
`n ≥ 16`. -/
theorem theorem_1_1_adjacency (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => adjOf (nbLabel σ))
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      1296 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  obtain ⟨W', _, _, B, hB⟩ := adjacency_simulation A
  rw [avgSuccessProb_eq_avgWord A B adjOf (hB q) (fun s p => IsWalk (nbLabel s) 0 p (exitLabel s))]
  refine (theorem_1_1_explicit hn W' B (q := 6 * q) (by omega)).trans ?_
  push_cast
  have hpos : 0 ≤ (q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  linear_combination 1260 * 10 ^ 15 * hpos

/-- **The adjacency-list query bound, `c = 1/(108 · 10¹⁵)`**: success at least `2/3` on average
over `D_sing n ⌊2n/3⌋` needs `(2^n/(n + 1))^{1/3}/(108 · 10¹⁵)` adjacency-list queries, for every
`n ≥ 16`. -/
theorem query_lower_bound_adjacency (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : 2 / 3 ≤ (Dsing n (2 * n / 3)).avgSuccessProb A q (fun σ => adjOf (nbLabel σ))
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ))) :
    1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨W', _, _, B, hB⟩ := adjacency_simulation A
  rw [avgSuccessProb_eq_avgWord A B adjOf (hB q)
    (fun s p => IsWalk (nbLabel s) 0 p (exitLabel s))] at hA
  have h := query_lower_bound_explicit hn W' B (q := 6 * q) (by omega) hA
  push_cast at h
  linarith

/-- **The adjacency-list worst case, `c = 1/(108 · 10¹⁵)`**: an algorithm that outputs an
entrance–exit walk with probability at least `2/3` from the adjacency list of every valid
labelled welded trees graph of height `n ≥ 16` with entrance `0` makes at least
`(2^n/(n + 1))^{1/3}/(108 · 10¹⁵)` queries. -/
theorem query_lower_bound_worstCase_adjacency (hn : 16 ≤ n) (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) {q : ℕ}
    (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q)) :
    1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q := by
  obtain ⟨W', _, _, B, hB⟩ := adjacency_simulation A
  have h := query_lower_bound_worstCase_explicit hn W' B (q := 6 * q) (by omega)
    (fun F e hF => (hA F e hF).trans_eq (hB q F _).symm)
  push_cast at h
  linarith

end QuantumQueryProblems.WeldedTrees
