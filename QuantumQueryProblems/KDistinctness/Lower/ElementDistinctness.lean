import QuantumQueryProblems.KDistinctness.Lower.Highlighted
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Element Distinctness: the search lower bound

[Bel26, Sections 5.1 and 6.3, Theorem 6.10]: finding the pair of equal elements in an input
`x ∈ Z_qⁿ` with exactly one such pair. For `q ≥ n²`, an algorithm making `t` queries succeeds
with average probability `σ` satisfying `√σ = O((1 + t^{3/2})/n)`, so constant success needs
`Ω(n^{2/3})` queries.

**The collections** [Bel26, Section 6.3, Figure 6.2]:
* `M₂`: one highlighted pair and singletons elsewhere; the types are the 2-subsets of `[n]`
  (`PairIdx n`, `pairPart`, `pairHl`). This is the relaxed Element Distinctness problem.
* `M₁`: all singletons, one highlighted; the types are the indices (`singlePart`, `singleHl`).
* `M◦₁`: the partition into singletons, unhighlighted; one type (`unitPart`). Its transfer
  operator preserves norms, `‖Υ◦₁ ψ‖ = ‖ψ‖` [Bel26, (3.30)].

**The proof.**
* Anti-concentration (`ed_antiConc`, [Bel26, Theorem 5.2]): `Υ⁻X≤t` is `γ`-anti-concentrated
  with `γ = √(2/C(n−2−t, 2))`, by local alterations (`local_alterations`) with `K = C(n−2−t, 2)`,
  `K' = 1` and `C = 2`.
* Knowledge (`ed_knowledge`, [Bel26, Theorem 6.9]): `‖Υ⁺₂ψ_t‖ ≤ 4t^{3/2}/n`, from
  `‖Υ⁺₁ψ‖² ≤ (t/n)‖ψ‖²` (`ed_knowOp_single_le`, (6.4), Lemma 6.8),
  `‖Ψ^∂₂ψ‖² ≤ (2/(n−1))‖Υ⁺₁ψ‖²` (`ed_gainOp_pair_le`, Corollary 6.7, Lemma 6.6), and the
  knowledge bound [Bel26, Corollary 3.24] (`FinDist.jNorm_knowOp_jointZqState_le`).
* The relaxed problem (`ed_relaxed_zq`): the framework [Bel26, Lemma 3.18]
  (`FinDist.sqrt_avgZqSuccessProb_le_of_knowledge`) gives `√σ ≤ γ + δ`.
* The strict problem (`ed_strict_le_relaxed_zq`, [Bel26, Proposition 4.4]): for `q ≥ n²`, the
  average over the inputs with exactly one pair of equal elements is at most twice the relaxed
  average.

**The endpoints** (Theorem 6.10), with explicit constants, for `n ≥ 2` and `q ≥ n²`:
* `theorem_6_10_zq`: phase oracle over `Z_q`, `√σ ≤ (8 + 6 t^{3/2})/n`;
* `theorem_6_10_std`: value oracle, `√σ ≤ (8 + 17 t^{3/2})/n`, through the simulation of the
  value oracle by two phase queries (`QAlg.simStdToZq`);
* `theorem_6_10_zq_two_thirds`, `theorem_6_10_std_two_thirds`: success at least `2/3` on every
  input with exactly one pair of equal elements needs `n^{2/3}/6` phase queries, or
  `n^{2/3}/12` value queries, for `n ≥ 30`.

The output is a subset of `[n]`; it is valid when it is a pair of equal elements
(`IsKEqual 2`). On the inputs with exactly one such pair, that pair is the only valid output.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-! ## The collections -/

/-- The 2-subsets of `[n]`, the types of the collection `M₂`. -/
abbrev PairIdx (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

instance [h : Fact (2 ≤ n)] : Nonempty (PairIdx n) :=
  ⟨⟨{⟨0, by have := h.out; omega⟩, ⟨1, by have := h.out; omega⟩},
    Finset.card_pair (by simp [Fin.ext_iff])⟩⟩

instance [h : Fact (2 ≤ n)] : NeZero n := ⟨by have := h.out; omega⟩

/-- `M₂`: the pair `s` as a block, singletons elsewhere. -/
def pairPart (s : PairIdx n) : Part n :=
  blockPart s.1 (Finset.card_pos.mp (by rw [s.2]; norm_num))

/-- `M₂`: the pair is highlighted. -/
def pairHl (s : PairIdx n) : Finset (Fin n) := s.1

/-- `M₁`: all singletons. -/
def singlePart (_ : Fin n) : Part n := ⊥

/-- `M₁`: the singleton `{a}` is highlighted. -/
def singleHl (a : Fin n) : Finset (Fin n) := {a}

/-- `M◦₁`: all singletons, one type, no highlighting. -/
def unitPart (_ : Unit) : Part n := ⊥

/-- **Exactly one pair of equal elements** [Bel26, Definition 4.8 with `k = 2`]: exactly one
2-subset of `[n]` carries equal values. These are the inputs of the strict Element Distinctness
problem. -/
def IsUniqueCollision (x : Fin n → ZMod q) : Prop :=
  (univ.filter (IsKEqual 2 x)).card = 1

instance : DecidablePred (IsUniqueCollision (n := n) (q := q)) := fun x => by
  unfold IsUniqueCollision; infer_instance

/-! ## Anti-concentration -/

/-- **Element Distinctness, anti-concentration** [Bel26, Theorem 5.2]: for `t + 4 ≤ n`, the
transferred no-knowledge part of the records of size at most `t`, `Υ⁻X≤t`, is
`√(2/C(n−2−t, 2))`-anti-concentrated for finding the pair. -/
theorem ed_antiConc [Fact (2 ≤ n)] {t : ℕ} (ht : t + 4 ≤ n) :
    (relaxedDist pairPart q).IsAntiConc (KEqualOut 2 pairPart)
      (Real.sqrt (2 / ((n - 2 - t).choose 2 : ℝ)))
      (LinearMap.range (Matrix.toLin'
        (knowOp (unifZ n q) (relaxedDist pairPart q) rRead rType (fun μ => (hlKnow pairHl μ)ᶜ)
          * (unifZ n q).recLe t))) := sorry

/-! ## Knowledge -/

/-- **(6.4)** [Bel26, Lemma 6.8 for `M₁` and `M◦₁`]: for `ψ` with at most `t` records,
`‖Υ⁺₁ψ‖² ≤ (t/n)‖ψ‖²`. -/
theorem ed_knowOp_single_le [Fact (2 ≤ n)] {B : Type} [Fintype B] (t : ℕ)
    (ψ : JVec (unifZ n q).Supp B) (hψ : (unifZ n q).recLe t * ψ = ψ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist singlePart q) rRead rType (hlKnow singleHl) * ψ)
      ≤ (t / n : ℝ) * jNormSq ψ := sorry

/-- **Corollary 6.7 for `k = 2`** [Bel26, Lemma 6.6 for `M₂` and `M₁`]:
`‖Ψ^∂₂ψ‖² ≤ (2/(n−1))‖Υ⁺₁ψ‖²`. -/
theorem ed_gainOp_pair_le [Fact (2 ≤ n)] {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl) ψ)
      ≤ (2 / ((n : ℝ) - 1))
        * jNormSq (knowOp (unifZ n q) (relaxedDist singlePart q) rRead rType (hlKnow singleHl)
            * ψ) := sorry

/-- **Element Distinctness, knowledge** [Bel26, Theorem 6.9]: after `t` phase queries the
knowledge of the pair is at most `4t^{3/2}/n`. -/
theorem ed_knowledge [Fact (2 ≤ n)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNorm (knowOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl)
        * (unifZ n q).jointZqState id A t)
      ≤ 4 * t * Real.sqrt t / n := sorry

/-! ## The relaxed and the strict problem -/

/-- **The relaxed problem** [Bel26, Lemma 3.18 with Theorems 5.2 and 6.9]: for `t + 4 ≤ n`, an
algorithm making `t` phase queries finds the planted pair with average probability `σ`
satisfying `√σ ≤ √(2/C(n−2−t, 2)) + 4t^{3/2}/n`. -/
theorem ed_relaxed_zq [Fact (2 ≤ n)] {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) {t : ℕ} (ht : t + 4 ≤ n) :
    Real.sqrt ((relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart))
      ≤ Real.sqrt (2 / ((n - 2 - t).choose 2 : ℝ)) + 4 * t * Real.sqrt t / n := sorry

/-- **From the strict to the relaxed problem** [Bel26, Proposition 4.4]: for `q ≥ n²`, the
average success over the inputs with exactly one pair of equal elements is at most twice the
average success on the relaxed problem. -/
theorem ed_strict_le_relaxed_zq [Fact (2 ≤ n)] (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    (∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ)
      ≤ 2 * (relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart) := sorry

/-! ## Theorem 6.10 -/

/-- **Theorem 6.10**, phase oracle over `Z_q`. For `n ≥ 2` and `q ≥ n²`, every algorithm making
`t` phase queries, on every finite workspace, finds the pair of equal elements with average
probability `σ`, over the inputs with exactly one such pair, satisfying
`√σ ≤ (8 + 6 t^{3/2})/n`. -/
theorem theorem_6_10_zq (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 6 * t * Real.sqrt t) / n := sorry

/-- **Theorem 6.10**, value oracle: the same with `√σ ≤ (8 + 17 t^{3/2})/n`. -/
theorem theorem_6_10_std (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        successProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 17 * t * Real.sqrt t) / n := sorry

/-- **Theorem 6.10**, phase oracle, constant success: for `n ≥ 30` and `q ≥ n²`, an algorithm
that finds the pair with probability at least `2/3` on every input with exactly one pair of
equal elements makes at least `n^{2/3}/6` phase queries. -/
theorem theorem_6_10_zq_two_thirds (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 6 ≤ t := sorry

/-- **Theorem 6.10**, value oracle, constant success: at least `n^{2/3}/12` value queries. -/
theorem theorem_6_10_std_two_thirds (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ successProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 12 ≤ t := sorry

end QuantumQueryProblems.KDistinctness.Lower
