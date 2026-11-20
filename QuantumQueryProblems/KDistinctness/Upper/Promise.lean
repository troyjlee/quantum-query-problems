import QuantumQueryComplexity.KD.Defs
import QuantumQueryProblems.KDistinctness.Lower.Orbit

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the promise

The core construction of [Bel12, Section 6] is a dual adversary solution on the promise
`KBounded k`: **every value occurs at most `k` times**. On this promise, for `k ≥ 1`,
`kdFun k x = true` iff some value occurs exactly `k` times (`kdFun_eq_true_iff_of_kBounded`; at
`k = 0` the empty word is a counterexample), and the set of all copies of such a value is the
certificate used by the construction (`Construction.lean`).

The promise is chosen so that both reductions stay inside it:
* every negative input of `kdFun k` is `KBounded k` (`kBounded_of_kdFun_eq_false`);
* every input with exactly one `k`-subset of equal elements is `KBounded k` for `k ≥ 1`
  (`IsUniqueKEqual.kBounded`), so the search upper bound pairs with the search lower bound of
  [Bel26, Theorem 6.16];
* `KBounded k` is closed under restriction to a subset of the indices (`KBounded.comp`), which the
  decision-to-search halving and the random restriction for the total function both use.

It replaces the paper's assumption of a unique `k`-tuple, which [Bel12] uses twice. In the cost of
stage `I.s` it bounds the number of `s`-tuples of equal elements by `O(n)`; `KBounded k` gives at
most `n (k − 1)^{s−1}` injective such tuples. In the proof of Lemma 9 it ensures that no element of
the positive input outside its `k`-tuple carries the marked value; choosing the certificate `M(x)`
as **all** copies of a value occurring exactly `k` times gives the same. (The number of faults is
bounded by the negativity of the other input.)

`KEqualSet k x r` is the valid-output relation of the search problem over any alphabet: `r` is a
set of `k` indices carrying equal values. Over `Z_q` it is `Lower.IsKEqual` (`isKEqual_iff`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [DecidableEq σ]

/-- **The promise** `KBounded k x`: every value occurs at most `k` times in `x`. Stated through the
indices, so that it is decidable over any alphabet. -/
def KBounded (k : ℕ) (x : ι → σ) : Prop :=
  ∀ i, (univ.filter (fun j => x j = x i)).card ≤ k

instance (k : ℕ) : DecidablePred (KBounded (ι := ι) (σ := σ) k) := fun x => by
  unfold KBounded; infer_instance

/-- `r` is **a set of `k` equal elements** of `x`, over any alphabet. -/
def KEqualSet (k : ℕ) (x : ι → σ) (r : Finset ι) : Prop :=
  r.card = k ∧ ∀ i ∈ r, ∀ j ∈ r, x i = x j

instance (k : ℕ) (x : ι → σ) : DecidablePred (KEqualSet k x) := fun r => by
  unfold KEqualSet; infer_instance

/-- Over `Z_q`, `KEqualSet` is the relation `IsKEqual` of the lower bound. -/
theorem isKEqual_iff {n q k : ℕ} (x : Fin n → ZMod q) (r : Finset (Fin n)) :
    Lower.IsKEqual k x r ↔ KEqualSet k x r :=
  Iff.rfl

/-- **Restriction**: a restriction of a `KBounded k` input along an injective map of indices is
`KBounded k`. -/
theorem KBounded.comp {k : ℕ} {x : ι → σ} (h : KBounded k x) {ι' : Type} [Fintype ι']
    [DecidableEq ι'] (e : ι' → ι) (he : Function.Injective e) : KBounded k (x ∘ e) := by
  sorry

/-- Every negative input of `kdFun k` is `KBounded k`. -/
theorem kBounded_of_kdFun_eq_false {k : ℕ} {x : ι → σ} (h : kdFun k x = false) :
    KBounded k x := by
  sorry

/-- Every input over `Z_q` with exactly one `k`-subset of equal elements is `KBounded k`
(`k ≥ 1`). -/
theorem IsUniqueKEqual.kBounded {n q k : ℕ} (hk : 1 ≤ k) {x : Fin n → ZMod q}
    (h : Lower.IsUniqueKEqual k x) : KBounded k x := by
  sorry

/-- Every input over `Z_q` with exactly one `k`-subset of equal elements is a positive input of
`kdFun k`. -/
theorem IsUniqueKEqual.kdFun_eq_true {n q k : ℕ} {x : Fin n → ZMod q}
    (h : Lower.IsUniqueKEqual k x) : kdFun k x = true := by
  sorry

/-- On `KBounded k` inputs, `kdFun k x = true` iff some value occurs exactly `k` times
(`k ≥ 1`). -/
theorem kdFun_eq_true_iff_of_kBounded {k : ℕ} (hk : 1 ≤ k) {x : ι → σ} (h : KBounded k x) :
    kdFun k x = true ↔ ∃ i, (univ.filter (fun j => x j = x i)).card = k := by
  sorry

end QuantumQueryProblems.KDistinctness.Upper
