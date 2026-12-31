import QuantumQueryProblems.FourCycle.Quadratic.Parameters
import QuantumQueryProblems.FourCycle.Lower.Main
import QuantumQueryProblems.FourCycle.Lower.MaskedFinder
import QuantumQueryProblems.FourCycle.PlainEndpoints

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 1 of [Ta]: an `Ω(N^{13/12})` lower bound for four-cycle detection

[Ta] is The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle Detection*
(29 December 2026). This is milestone Q9 of `four-cycle/LOWER_BOUND_13_12_PLAN.md`: **Theorem 1**
of [Ta], with the explicit constants `a = 10⁻¹²` and `N₀ = 10²⁰`. The model is that of the
`Ω(N^{19/18})` endpoints of `Lower.Main`, unchanged. Both claims are two-sided bounded-error
**decision** bounds: the algorithm outputs a bit, which must be `fourCycleAnswer G` (`true` iff
`G` contains a four-cycle, `fourCycleAnswer_eq_true_iff`) with probability at least `2/3` on
every input of the domain (the library's `XorComputesWithErrorOn`, or `ComputesWithErrorOn` for
the value oracle, at error `1/3`), on any finite workspace.

* `detection_lower`, the first claim: the input is an arbitrary graph `G : SimpleGraph (Fin N)`,
  read in the unordered adjacency model (`adjRead`: the bit at `s(u, v)` is `1` iff `uv` is an
  edge; diagonal pairs read `0`). Every XOR decider correct on every graph makes
  `t ≥ N^{13/12}/10¹²` queries for `N ≥ 10²⁰`.
* `unique_bipartite_detection_lower`, the second claim: the input is the cross-edge bits
  `x : Fin (N / 2) × Fin (N - N / 2) → Bool` of a graph on two publicly known parts of sizes
  `⌊N/2⌋` and `⌈N/2⌉` (the graph `bipGraph x`), promised to contain at most one four-cycle
  (`PromisedBip`). Every XOR decider makes `t ≥ N^{13/12}/10¹²` queries for `N ≥ 10²⁰`.
* The value-oracle versions (`_std`) give `N^{13/12}/(2·10¹²) ≤ t`, via `QAlg.simToXor`.
* The standard XOR model of [Ta, §3], `|e, b, w⟩ ↦ |e, b ⊕ x_e, w⟩` with a one-bit answer
  register: the same bounds, by the reductions of `PlainEndpoints`. `detection_lower_plain`
  queries the pairs of distinct vertices (`OffDiag N`, read by `offRead`);
  `unique_bipartite_detection_lower_plain` queries the cross-edge bits themselves (`x.1`); and
  `unique_bipartite_detection_lower_plain_offDiag` is the full adjacency oracle on the promised
  graphs: it queries the pairs of distinct vertices of the graph `liftBip` places on `Fin N`.
* `theorem_1` and `theorem_1_bipartite`: the two claims in the words of [Ta]: there are `a > 0`
  and `N₀` such that for every `N ≥ N₀` every decider makes at least `a·N^{13/12}` queries.

A four-cycle is four distinct vertices with the four cyclic edges present; chords are allowed
(`HasFourCycle`). The distributions, the hidden rectangle and the analytic hypotheses of
milestones Q1–Q8 do not appear in the statements.

**Proof** ([Ta, §8.3], with the final step of the `Ω(N^{19/18})` development in place of
[Ta, Lemma 2] and majority amplification; plan, §4.2).
1. *The promised square instance* (`promised_square_bound`). Let `A` decide `hasRect` on
   `Promised n` (inputs `Fin n × Fin n → Bool` with at most one rectangle) with `t` XOR queries.
   The masked finder of `Lower` (`maskedFinder_successProbOn`) is a value-oracle algorithm with
   `672t` queries that outputs the rectangle with probability at least `49/4096` on every input
   with exactly one rectangle. Every input in the support of the planted mixture `posMix` has
   exactly one rectangle, so the finder's average success is at least `49/4096`. The planted
   finding bound of milestone Q8 for value-oracle algorithms (`finding_bound13_params_std`),
   applied to the finder at `q = 672t` value queries, has the factor `2q + 4 = 1344t + 4`, so
   `7/64 ≤ (1344t + 4)√quadConst · n^{-13/12}` for `n ≥ 10¹⁹`.
2. *The public bipartition* (`unique_bipartite_detection_lower`). With `n = ⌊N/2⌋ ≤ m = ⌈N/2⌉`,
   a square input is embedded as the cross-edge bits on `Fin n × Fin m` whose columns `j ≥ n`
   are known zeros (`padIdx`; for odd `N` this leaves one isolated vertex). Restricting a
   decider for `PromisedBip n m` along `padIdx` gives a decider for `Promised n` with the same
   query count (`promised_of_bip`). Step 1 applies, as `n ≥ 5·10¹⁹`. With `√quadConst ≤ 2·10⁷`
   (`sqrt_quadConst_le`), `N ≤ 3n` and `3^{13/12} ≤ 4`, it gives
   `N^{13/12} ≤ 4n^{13/12} ≤ (5.12·10⁹/7)(1344t + 4)`; and `n^{13/12} ≥ n ≥ 5·10¹⁹` forces
   `t ≥ 2·10⁸`, which absorbs the verifier cost `4`: `N^{13/12} ≤ 10¹²t`.
3. *Arbitrary graphs* (`detection_lower`). A bipartite input `x` is the `N`-vertex graph
   `liftBip h x`, the image of `bipGraph x` under `Fin n ⊕ Fin m ≃ Fin N` (rows first). Its
   adjacency read is `x` padded with known zeros along `crossIdx` (`adjRead_liftBip`), and it has
   a four-cycle iff `bipGraph x` does (`hasFourCycle_map_iff`). So a decider correct on every
   `N`-vertex graph restricts to a decider for `PromisedBip n m` with the same query count, and
   step 2 applies.

**The numerals** (Decision D3, revised by the user on 2026-12-30 from the proposed `N ≥ 10³⁰`
and `N^{13/12}/10²⁴ ≤ t`). `N₀ = 10²⁰` comes from the degree tail of milestone Q8, which needs
`n ≥ 10¹⁹` (`tail_le13`); `10¹²` exceeds the slope `4·(64/7)·1344·2·10⁷ ≈ 9.83·10¹¹` of step 2.
`quadConst = 3.21664·10¹⁴` comes from the explicit constants `qb13K₁ = 2·10⁹` and
`qb13K₂ = 10¹¹` of the query bound `queryBound13`.

The helpers `xorComputes_simToXor` and `bip_of_graph` of `Lower.Main` and `padRead_some_val` of
`PlainEndpoints` are private there and are reproduced here; everything else this module uses
from those modules is public.
-/

namespace QuantumQueryProblems.FourCycle.Quadratic

open QuantumQueryComplexity QuantumQueryComplexity.Plain Finset
open QuantumQueryProblems.FourCycle.Lower (PromisedBip adjRead fourCycleAnswer
  fourCycleAnswer_eq_true_iff padIdx promised_of_bip liftBip crossIdx adjRead_liftBip
  hasFourCycle_map_iff xorComputes_restrictIdx)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)

/-! ## Transferring deciders -/

/-- **Value oracle to XOR oracle** for deciders: `2t` XOR queries simulate `t` value queries
(`Lower.Main`'s private helper, reproduced). -/
private lemma xorComputes_simToXor {ι O X W : Type} [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] [DecidableEq O] [Fintype X] {A : QAlg ι Bool O W} {t : ℕ}
    {read : X → ι → Bool} {f : X → O} {ε : ℝ} (hA : ComputesWithErrorOn A t read f ε) :
    XorComputesWithErrorOn (A.simToXor t) (2 * t) read f ε := by
  intro x
  have h := xorSuccessProbOn_simToXor A t read (fun x o => o = f x) x
  rw [xorSuccessProbOn, successProbOn, goodProb_eq, goodProb_eq] at h
  rw [h]
  exact hA x

/-! ## The promised square instance -/

/-- **The promised square instance** ([Ta, §8.3]). For `n ≥ 10¹⁹`, an algorithm that decides
whether an `n × n` bipartite input contains a rectangle, with `t` XOR queries and error at most
`1/3` on every input with at most one rectangle, satisfies
`7/64 ≤ (1344t + 4)√quadConst · n^{-13/12}`: the masked finder (`672t` value queries, success at
least `49/4096`) against the planted finding bound `finding_bound13_params_std`. -/
theorem promised_square_bound {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  have h := finding_bound13_params_std hn (maskedFinder A t) (672 * t)
  have : Nonempty (Rect (Fin n) (Fin n)) :=
    nonempty_rect_fin_of_two_le (le_trans (by norm_num) hn)
  have havg : (49 / 4096 : ℝ) ≤ (posMix n (qOf n)).avgSuccessProb (maskedFinder A t) (672 * t)
      (fun ty => ty.2) (fun ty o => RectOut n ty.2 o) := by
    apply FinDist.le_avgSuccessProb_of_forall
    rintro ⟨C, y⟩ hmass
    have hu := (mass_pos_posDist_iff n (qOf n) C y).mp
      ((FinDist.mass_pos_mixture_iff _ _ C y).mp hmass).2
    have hcard : #(presentRects y) = 1 := by
      rw [card_eq_one]
      exact ⟨C, by ext C'; simp [presentRects, hu C']⟩
    exact maskedFinder_successProbOn A t hA hcard
  have hsq : (7 / 64 : ℝ) ≤ Real.sqrt ((posMix n (qOf n)).avgSuccessProb (maskedFinder A t)
      (672 * t) (fun ty => ty.2) (fun ty o => RectOut n ty.2 o)) := by
    have h764 : Real.sqrt (49 / 4096) = 7 / 64 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [← h764]
    exact Real.sqrt_le_sqrt havg
  refine hsq.trans (h.trans (le_of_eq ?_))
  push_cast
  ring

/-! ## The public bipartition -/

/-- `3^{13/12} ≤ 4`. -/
private lemma three_rpow_le : (3 : ℝ) ^ ((13 : ℝ) / 12) ≤ 4 := by
  have h0 : (0 : ℝ) ≤ (3 : ℝ) ^ ((13 : ℝ) / 12) := Real.rpow_nonneg (by norm_num) _
  have h12 : ((3 : ℝ) ^ ((13 : ℝ) / 12)) ^ (12 : ℕ) = 3 ^ (13 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (12 : ℕ) ≠ 0), h12]
  norm_num

/-- **[Ta, Theorem 1], public bipartition and at most one four-cycle (XOR oracle).** For
`N ≥ 10²⁰`, an algorithm that decides whether a graph on the public parts `Fin (N / 2)` and
`Fin (N - N / 2)` contains a four-cycle, with `t` XOR queries to the cross-edge bits and error at
most `1/3` on every such graph with at most one four-cycle, satisfies `N^{13/12}/10¹² ≤ t`. -/
theorem unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have hN' : 100000000000000000000 ≤ N := by norm_num at hN; exact hN
  have hnm : N / 2 ≤ N - N / 2 := by omega
  have hn5 : 50000000000000000000 ≤ N / 2 := by omega
  have h3 : N ≤ 3 * (N / 2) := by omega
  have key := promised_square_bound (by omega) (A.restrictIdx padIdx) t (promised_of_bip hnm hA)
  set n := N / 2 with hn_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn5' : (5 * 10 ^ 19 : ℝ) ≤ n := by
    have : ((50000000000000000000 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn5
    norm_num at this ⊢
    exact this
  set Y := (n : ℝ) ^ ((13 : ℝ) / 12) with hY_def
  have hY : 0 < Y := Real.rpow_pos_of_pos hn0 _
  rw [Real.rpow_neg hn0.le, ← hY_def, ← div_eq_mul_inv, le_div_iff₀ hY] at key
  have hS : (1344 * (t : ℝ) + 4) * Real.sqrt quadConst ≤ (1344 * (t : ℝ) + 4) * (2 * 10 ^ 7) :=
    mul_le_mul_of_nonneg_left sqrt_quadConst_le (by positivity)
  have hYn : (n : ℝ) ≤ Y := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hX : (N : ℝ) ^ ((13 : ℝ) / 12) ≤ 4 * Y := by
    calc (N : ℝ) ^ ((13 : ℝ) / 12) ≤ (3 * (n : ℝ)) ^ ((13 : ℝ) / 12) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3) (by norm_num)
      _ = (3 : ℝ) ^ ((13 : ℝ) / 12) * Y := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 4 * Y := mul_le_mul_of_nonneg_right three_rpow_le hY.le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **[Ta, Theorem 1], public bipartition and at most one four-cycle (value oracle)**:
`N^{13/12}/(2·10¹²) ≤ t` for `N ≥ 10²⁰`. -/
theorem unique_bipartite_detection_lower_std {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t := by
  have h := unique_bipartite_detection_lower hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-! ## Arbitrary graphs -/

/-- A decider for all `N`-vertex graphs restricts to a decider for the public bipartition
(`Lower.Main`'s private helper, reproduced). -/
private lemma bip_of_graph {N : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {A : QAlg (Sym2 (Fin N)) Bool Bool W} {t : ℕ}
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    XorComputesWithErrorOn (A.restrictIdx (crossIdx (show N / 2 + (N - N / 2) = N by omega))) t
      (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) := by
  refine xorComputes_restrictIdx A _ t hA fun y =>
    ⟨liftBip (show N / 2 + (N - N / 2) = N by omega) y.1, adjRead_liftBip _ y.1, ?_⟩
  rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
    hasFourCycle_map_iff]

/-- **[Ta, Theorem 1], four-cycle detection (XOR oracle on `Sym2 (Fin N)`).** For `N ≥ 10²⁰`,
an algorithm that decides whether an `N`-vertex graph contains a four-cycle, with `t` XOR queries
in the unordered adjacency model and error at most `1/3` on every `N`-vertex graph, satisfies
`N^{13/12}/10¹² ≤ t`. -/
theorem detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  unique_bipartite_detection_lower hN _ t (bip_of_graph hA)

/-- **[Ta, Theorem 1], four-cycle detection (value oracle)**: `N^{13/12}/(2·10¹²) ≤ t` for
`N ≥ 10²⁰`. -/
theorem detection_lower_std {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t := by
  have h := detection_lower hN (A.simToXor t) (2 * t) (xorComputes_simToXor hA)
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h ⊢
  linarith

/-! ## The standard XOR model

The bounds above use the library's oracle model, whose XOR oracle has an idle query index and a
blank answer. `detection_lower` and `detection_lower_std` read graphs through `adjRead` on
`Sym2 (Fin N)`, diagonal pairs included; the bipartite bounds read the cross-edge bits
themselves (`x.1` on `Fin (N / 2) × Fin (N - N / 2)`). The model of [Ta, §3] is the standard
XOR oracle `|e, b, w⟩ ↦ |e, b ⊕ x_e, w⟩` on the entries of the adjacency matrix. The library's
standard model (`QuantumQueryComplexity.Quantum.PlainOracle`), with the pairs of distinct
vertices `OffDiag N` as indices and the read `offRead`, is that oracle
(`detection_lower_plain`, and `unique_bipartite_detection_lower_plain_offDiag` on the promised
graphs placed on `Fin N` by `liftBip`); `unique_bipartite_detection_lower_plain` keeps the
cross-edge bits as indices. As in `PlainEndpoints`, a standard-model decider is a library
decider with the same query count (`xorComputes_toXor`), and the bounds carry over with the
same constants. -/

/-- The library read, restricted along the inclusion of the distinct pairs, is the standard read
(`PlainEndpoints`' private helper, reproduced). -/
private lemma padRead_some_val {N : ℕ} (G : SimpleGraph (Fin N)) :
    padRead (fun e : OffDiag N => some e.1) (adjRead G) = offRead G :=
  funext fun _ => rfl

/-- **[Ta, Theorem 1] in the standard model.** For `N ≥ 10²⁰`, an algorithm making `t` standard
XOR queries to the pairs of distinct vertices, on any finite workspace, that decides whether an
`N`-vertex graph contains a four-cycle with error at most `1/3` on every graph, has
`N^{13/12}/10¹² ≤ t`. -/
theorem detection_lower_plain {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  detection_lower hN _ t (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => some e.1) t
    (xorComputes_toXor hA) fun G => ⟨G, padRead_some_val G, rfl⟩)

/-- **[Ta, Theorem 1] in the standard model, public bipartition and at most one four-cycle.**
For `N ≥ 10²⁰`, an algorithm making `t` standard XOR queries to the cross-edge bits of a graph on
the public parts `Fin (N / 2)` and `Fin (N - N / 2)`, that decides whether the graph contains a
four-cycle with error at most `1/3` on every such graph with at most one four-cycle, has
`N^{13/12}/10¹² ≤ t`. -/
theorem unique_bipartite_detection_lower_plain {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  unique_bipartite_detection_lower hN A.toXor t (xorComputes_toXor hA)

/-- **[Ta, Theorem 1] in the standard model, public bipartition and at most one four-cycle,
with the full adjacency oracle.** For `N ≥ 10²⁰`, an algorithm making `t` standard XOR queries to
the pairs of distinct vertices of `Fin N`, on any finite workspace, that decides whether the
graph contains a four-cycle with error at most `1/3` on every graph with at most one four-cycle
whose edges all join the public parts `{0, …, N/2 − 1}` and `{N/2, …, N − 1}`, has
`N^{13/12}/10¹² ≤ t`. The promised graphs are those of `unique_bipartite_detection_lower_plain`,
placed on `Fin N` by `liftBip`. Every pair inside a part is a known zero, so restricting the
algorithm to the cross pairs (`crossIdx`) gives a decider for `unique_bipartite_detection_lower`
with the same query count. -/
theorem unique_bipartite_detection_lower_plain_offDiag {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type}
    [Fintype W] [DecidableEq W] (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedBip (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => fourCycleAnswer (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  have h : N / 2 + (N - N / 2) = N := Nat.add_sub_of_le (Nat.div_le_self N 2)
  refine unique_bipartite_detection_lower hN _ t
    (xorComputes_restrictIdx A.toXor (fun e : OffDiag N => crossIdx h e.1) t
      (xorComputes_toXor hA) fun y => ⟨y, ?_, ?_⟩)
  · funext e
    change adjRead (liftBip h y.1) e.1 = _
    rw [adjRead_liftBip]
    rfl
  · change fourCycleAnswer (liftBip h y.1) = fourCycleAnswer (bipGraph y.1)
    rw [Bool.eq_iff_iff, fourCycleAnswer_eq_true_iff, fourCycleAnswer_eq_true_iff, liftBip,
      hasFourCycle_map_iff]

/-! ## Theorem 1 in the words of [Ta] -/

/-- **[Ta, Theorem 1]**, first claim, in the paper's form: there are constants `a > 0` and `N₀`
such that for every `N ≥ N₀`, every algorithm, on any finite workspace, that decides with `t` XOR
queries in the unordered adjacency model whether an `N`-vertex graph contains a four-cycle, with
error at most `1/3` on every graph, has `a·N^{13/12} ≤ t`. The witnesses are `a = 10⁻¹²` and
`N₀ = 10²⁰` (`detection_lower`). -/
theorem theorem_1 : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3) → a * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t := by
  refine ⟨1 / 10 ^ 12, by norm_num, 10 ^ 20, ?_⟩
  intro N hN W _ _ A t hA
  rw [one_div_mul_eq_div]
  exact detection_lower hN A t hA

/-- **[Ta, Theorem 1]**, second claim, in the paper's form: the same lower bound for graphs with
the known bipartition of sizes `⌊N/2⌋`, `⌈N/2⌉` (the cross-edge bits of `PromisedBip`) that
contain at most one four-cycle, with the same witnesses `a = 10⁻¹²` and `N₀ = 10²⁰`
(`unique_bipartite_detection_lower`). -/
theorem theorem_1_bipartite : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3) →
      a * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t := by
  refine ⟨1 / 10 ^ 12, by norm_num, 10 ^ 20, ?_⟩
  intro N hN W _ _ A t hA
  rw [one_div_mul_eq_div]
  exact unique_bipartite_detection_lower hN A t hA

end QuantumQueryProblems.FourCycle.Quadratic
