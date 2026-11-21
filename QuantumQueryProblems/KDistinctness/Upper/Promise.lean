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

The promise is chosen to serve both reductions:
* every negative input of `kdFun k` is `KBounded k` (`kBounded_of_kdFun_eq_false`);
* every input with exactly one `k`-subset of equal elements is `KBounded k` for `k ≥ 1`
  (`IsUniqueKEqual.kBounded`), so the search upper bound pairs with the search lower bound of
  [Bel26, Theorem 6.16];
* `KBounded k` is closed under restriction to a subset of the indices (`KBounded.comp`). The
  decision-to-search reduction stays inside the promise: every input it tests is a restriction of
  a `KBounded k` input. The random restriction for the total function may test a sample outside
  the promise (for example the whole input, at scale `0`); there the test's output is arbitrary,
  and its error guarantee is used only on the restrictions of negative inputs (negative and
  `KBounded k`) and on the good samples of positive inputs (positive and `KBounded k`).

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
  intro i
  calc (univ.filter (fun j => (x ∘ e) j = (x ∘ e) i)).card
      = ((univ.filter (fun j => (x ∘ e) j = (x ∘ e) i)).map ⟨e, he⟩).card := (card_map _).symm
    _ ≤ (univ.filter (fun j => x j = x (e i))).card := by
        apply card_le_card
        intro t ht
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
          Function.comp_apply] at ht ⊢
        obtain ⟨a, ha, rfl⟩ := ht
        exact ha
    _ ≤ k := h (e i)

/-- A set of `k` indices on which `x` is constant gives a positive input of `kdFun k`. -/
theorem kdFun_eq_true_of_card {k : ℕ} {x : ι → σ} {s : Finset ι} (hs : s.card = k)
    (hc : ∀ i ∈ s, ∀ j ∈ s, x i = x j) : kdFun k x = true := by
  let e : s ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)
  rw [kdFun_eq_true_iff]
  exact ⟨fun i => (e.symm i).1, fun a b hab => e.symm.injective (Subtype.ext hab),
    fun i j => hc _ (e.symm i).2 _ (e.symm j).2⟩

/-- A value taken at least `k` times gives a positive input of `kdFun k`. -/
theorem kdFun_eq_true_of_le_card {k : ℕ} {x : ι → σ} {v : σ}
    (h : k ≤ (univ.filter (fun j => x j = v)).card) : kdFun k x = true := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq h
  refine kdFun_eq_true_of_card hcard fun i hi j hj => ?_
  have h1 := hs hi
  have h2 := hs hj
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  rw [h1, h2]

/-- A negative input of `kdFun k` takes every value fewer than `k` times. -/
theorem card_filter_lt_of_kdFun_eq_false {k : ℕ} {y : ι → σ} (hy : kdFun k y = false) (v : σ) :
    (univ.filter (fun j => y j = v)).card < k := by
  by_contra hlt
  have := kdFun_eq_true_of_le_card (not_lt.mp hlt)
  rw [hy] at this
  exact Bool.false_ne_true this

/-- A positive input of `kdFun k` (`k ≥ 1`) takes some value at least `k` times. -/
theorem exists_le_card_of_kdFun_eq_true {k : ℕ} (hk : 1 ≤ k) {x : ι → σ}
    (h : kdFun k x = true) : ∃ i, k ≤ (univ.filter (fun j => x j = x i)).card := by
  obtain ⟨a, ha, hc⟩ := kdFun_eq_true_iff.mp h
  refine ⟨a ⟨0, hk⟩, ?_⟩
  calc k = (univ.image a).card := by
        rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin]
    _ ≤ _ := card_le_card fun t ht => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp ht
        simp only [mem_filter, mem_univ, true_and]
        exact hc i ⟨0, hk⟩

/-- Every negative input of `kdFun k` is `KBounded k`. -/
theorem kBounded_of_kdFun_eq_false {k : ℕ} {x : ι → σ} (h : kdFun k x = false) :
    KBounded k x := fun i => (card_filter_lt_of_kdFun_eq_false h (x i)).le

/-- Every input over `Z_q` with exactly one `k`-subset of equal elements is `KBounded k`
(`k ≥ 1`). -/
theorem IsUniqueKEqual.kBounded {n q k : ℕ} (hk : 1 ≤ k) {x : Fin n → ZMod q}
    (h : Lower.IsUniqueKEqual k x) : KBounded k x := by
  intro i
  by_contra hlt
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hlt))
  have hsx : ∀ t ∈ s, x t = x i := fun t ht => by simpa using hs ht
  obtain ⟨p, hp, q', hq, hpq⟩ := one_lt_card.mp (by omega : 1 < s.card)
  have hmem : ∀ u ∈ s, s.erase u ∈ univ.filter (Lower.IsKEqual k x) := fun u hu => by
    rw [mem_filter, isKEqual_iff]
    refine ⟨mem_univ _, by rw [card_erase_of_mem hu, hcard]; rfl, fun a ha b hb => ?_⟩
    rw [hsx a (mem_of_mem_erase ha), hsx b (mem_of_mem_erase hb)]
  have hne : s.erase p ≠ s.erase q' := fun he => by
    have : q' ∈ s.erase p := mem_erase.mpr ⟨Ne.symm hpq, hq⟩
    rw [he] at this
    exact (notMem_erase q' s) this
  have h2 := card_le_one.mp (le_of_eq h) _ (hmem p hp) _ (hmem q' hq)
  exact hne h2

/-- Every input over `Z_q` with exactly one `k`-subset of equal elements is a positive input of
`kdFun k`. -/
theorem IsUniqueKEqual.kdFun_eq_true {n q k : ℕ} {x : Fin n → ZMod q}
    (h : Lower.IsUniqueKEqual k x) : kdFun k x = true := by
  obtain ⟨r, hr⟩ := card_eq_one.mp h
  have hmem : r ∈ univ.filter (Lower.IsKEqual k x) := by rw [hr]; exact mem_singleton_self r
  rw [mem_filter, isKEqual_iff] at hmem
  exact kdFun_eq_true_of_card hmem.2.1 hmem.2.2

/-- On `KBounded k` inputs, `kdFun k x = true` iff some value occurs exactly `k` times
(`k ≥ 1`). -/
theorem kdFun_eq_true_iff_of_kBounded {k : ℕ} (hk : 1 ≤ k) {x : ι → σ} (h : KBounded k x) :
    kdFun k x = true ↔ ∃ i, (univ.filter (fun j => x j = x i)).card = k := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := exists_le_card_of_kdFun_eq_true hk hx
    exact ⟨i, le_antisymm (h i) hi⟩
  · rintro ⟨i, hi⟩
    exact kdFun_eq_true_of_le_card hi.ge

end QuantumQueryProblems.KDistinctness.Upper
