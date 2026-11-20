import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# k-distinctness upper bound: labels

[Bel12, Section 6, "Labels"]. A **label** is `ℓ = (i; d_1, …, d_{i−1}; D)` with `1 ≤ i ≤ k − 1`
(the level), `d_j ∈ [k − j]` and `∅ ≠ D ⊆ [k − i]`. A label at level `i ≥ 2` **reads from** the
labels `(i − 1; d_1, …, d_{i−2}; K)` with `d_{i−1} ∈ K`. There are
`L_i = (k−1)!/(k−i)! · (2^{k−i} − 1)` labels at level `i` (`card_level`).

**Representation.** Everything is stored `0`-based in `Fin k`, so that the type of labels is finite
and every label has exactly one representation:
* `level : Fin k` is `i`, with `1 ≤ i` required;
* `pre j` for `j + 1 < i` is `d_{j+1} − 1`, so `d_{j+1} ∈ [k − j − 1]` reads
  `pre j + j + 2 ≤ k`; the entries `pre j` with `j + 1 ≥ i` are `0`;
* `D` is the `0`-based image of the paper's `D`, so `D ⊆ [k − i]` reads `d + i < k` for `d ∈ D`.

`Label k` is the subtype of the valid raw labels. `μ(D) = min D` is `muF D d₀` (the default `d₀`
is returned for `D = ∅`, which never occurs in a valid `D`-tuple).

For `k = 2` there is one label `(1; ; {1})`. For `k = 3` there are three labels at level 1
(`D ∈ {{1}, {2}, {1, 2}}`) and two at level 2 (`(2; 1; {1})`, `(2; 2; {1})`); `(2; 1; {1})` reads
from `(1; {1})` and `(1; {1, 2})`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

/-- Raw label data `(i; d_1, …, d_{i−1}; D)`, stored `0`-based (see the module docstring). -/
structure RawLabel (k : ℕ) where
  /-- The level `i`. -/
  level : Fin k
  /-- `pre j = d_{j+1} − 1` for `j + 1 < i`, and `0` otherwise. -/
  pre : Fin k → Fin k
  /-- The set `D`, `0`-based. -/
  D : Finset (Fin k)
  deriving DecidableEq, Fintype

namespace RawLabel

variable {k : ℕ}

/-- **Validity** of raw label data: `1 ≤ i`; `d_{j+1} ∈ [k − j − 1]` for `j + 1 < i` and canonical
zeros beyond; `∅ ≠ D ⊆ [k − i]`. -/
def IsLabel (ℓ : RawLabel k) : Prop :=
  1 ≤ ℓ.level.val ∧
  (∀ j : Fin k, j.val + 1 < ℓ.level.val → (ℓ.pre j).val + j.val + 2 ≤ k) ∧
  (∀ j : Fin k, ℓ.level.val ≤ j.val + 1 → ℓ.pre j = ⟨0, by have := ℓ.level.isLt; omega⟩) ∧
  ℓ.D.Nonempty ∧ ∀ d ∈ ℓ.D, d.val + ℓ.level.val < k

instance : DecidablePred (IsLabel (k := k)) := fun ℓ => by unfold IsLabel; infer_instance

end RawLabel

/-- **Labels** [Bel12, Section 6]. -/
abbrev Label (k : ℕ) := {ℓ : RawLabel k // ℓ.IsLabel}

namespace Label

variable {k : ℕ}

/-- The level of a label, as a natural number (`1 ≤ ℓ.level ≤ k − 1`). -/
def level (ℓ : Label k) : ℕ := ℓ.1.level.val

/-- `ℓ` **reads from** `ℓ'`: `ℓ = (i; d_1, …, d_{i−1}; D)` with `i ≥ 2` and
`ℓ' = (i − 1; d_1, …, d_{i−2}; K)` with `d_{i−1} ∈ K`. -/
def ReadsFrom (ℓ ℓ' : Label k) : Prop :=
  ℓ'.level + 1 = ℓ.level ∧
  (∀ j : Fin k, j.val + 1 < ℓ'.level → ℓ'.1.pre j = ℓ.1.pre j) ∧
  ∃ h : ℓ'.level - 1 < k, ℓ.1.pre ⟨ℓ'.level - 1, h⟩ ∈ ℓ'.1.D

instance : DecidableRel (ReadsFrom (k := k)) := fun ℓ ℓ' => by unfold ReadsFrom; infer_instance

/-- **The number of labels at level `i`**: `L_i = (k−1)!/(k−i)! · (2^{k−i} − 1)` for
`1 ≤ i ≤ k − 1`, written with the descending factorial `(k−1)!/(k−i)! = (k−1)(k−2)⋯(k−i+1)`. -/
theorem card_level {i : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    (univ.filter (fun ℓ : Label k => ℓ.level = i)).card
      = (k - 1).descFactorial (i - 1) * (2 ^ (k - i) - 1) := by
  classical
  have hk0 : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk0⟩
  let P : Finset (Fin k → Fin k) := Fintype.piFinset fun j : Fin k =>
    if j.val + 1 < i then univ.filter (fun a : Fin k => a.val + j.val + 2 ≤ k) else {z0}
  let Ds : Finset (Finset (Fin k)) := (univ.filter fun d : Fin k => d.val + i < k).powerset.erase ∅
  have hbij : (univ.filter (fun ℓ : Label k => ℓ.level = i)).card = (P ×ˢ Ds).card := by
    refine card_bij (fun ℓ _ => (ℓ.1.pre, ℓ.1.D)) (fun ℓ hℓ => ?_) (fun ℓ hℓ ℓ' hℓ' h => ?_)
      (fun pD hpD => ?_)
    · have hl : ℓ.1.level.val = i := (mem_filter.mp hℓ).2
      obtain ⟨-, hpre, hzero, hne, hD⟩ := ℓ.2
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, mem_erase.mpr
        ⟨hne.ne_empty, mem_powerset.mpr fun d hd => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      · by_cases hj : j.val + 1 < i
        · rw [ite_eq_left hj]
          exact mem_filter.mpr ⟨mem_univ _, hpre j (by omega)⟩
        · rw [ite_eq_right hj, mem_singleton]
          exact hzero j (by omega)
      · have := hD d hd; omega
    · have hl : ℓ.1.level.val = i := (mem_filter.mp hℓ).2
      have hl' : ℓ'.1.level.val = i := (mem_filter.mp hℓ').2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have key : ∀ a b : RawLabel k, a.level = b.level → a.pre = b.pre → a.D = b.D → a = b := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ e1 e2 e3
        simp only at e1 e2 e3
        subst e1 e2 e3
        rfl
      exact Subtype.ext (key _ _ (Fin.ext (hl.trans hl'.symm)) h1 h2)
    · obtain ⟨hp, hDs⟩ := mem_product.mp hpD
      have hp' := Fintype.mem_piFinset.mp hp
      obtain ⟨hne, hsub⟩ := mem_erase.mp hDs
      have hsub' := mem_powerset.mp hsub
      refine ⟨⟨⟨⟨i, hik⟩, pD.1, pD.2⟩, ⟨hi, fun j hj => ?_, fun j hj => ?_,
        nonempty_iff_ne_empty.mpr hne, fun d hd => ?_⟩⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · have := hp' j
        simp only at hj
        rw [ite_eq_left hj] at this
        exact (mem_filter.mp this).2
      · have := hp' j
        simp only at hj
        rw [ite_eq_right (by omega)] at this
        exact mem_singleton.mp this
      · exact (mem_filter.mp (hsub' hd)).2
  have hfin : ∀ m, m ≤ k → (univ.filter fun a : Fin k => a.val < m).card = m := by
    intro m hm
    have : (univ.filter fun a : Fin k => a.val < m).map Fin.valEmbedding = range m := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [← card_map, this, card_range]
  have hP : P.card = (k - 1).descFactorial (i - 1) := by
    rw [Fintype.card_piFinset]
    have hj : ∀ j : Fin k, ((if j.val + 1 < i then
        univ.filter (fun a : Fin k => a.val + j.val + 2 ≤ k)
        else {z0}) : Finset (Fin k)).card = if j.val + 1 < i then k - 1 - j.val else 1 := by
      intro j
      split_ifs with h
      · rw [show (univ.filter fun a : Fin k => a.val + j.val + 2 ≤ k)
            = univ.filter fun a : Fin k => a.val < k - 1 - j.val by
          ext a; simp only [mem_filter, mem_univ, true_and]; omega]
        exact hfin _ (by omega)
      · rfl
    rw [Finset.prod_congr rfl fun j _ => hj j,
      Fin.prod_univ_eq_prod_range (fun j => if j + 1 < i then k - 1 - j else 1) k,
      ← prod_filter, Nat.descFactorial_eq_prod_range]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hD : Ds.card = 2 ^ (k - i) - 1 := by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset]
    congr 2
    rw [show (univ.filter fun d : Fin k => d.val + i < k)
        = univ.filter fun d : Fin k => d.val < k - i by
      ext d; simp only [mem_filter, mem_univ, true_and]; omega]
    exact hfin _ (by omega)
  rw [hbij, card_product, hP, hD]

end Label

/-- `μ(D) = min D`, with a default `d₀` for the empty set (never used on a valid `D`-tuple). -/
def muF {k : ℕ} (D : Finset (Fin k)) (d₀ : Fin k) : Fin k :=
  if h : D.Nonempty then D.min' h else d₀

end QuantumQueryProblems.KDistinctness.Upper
