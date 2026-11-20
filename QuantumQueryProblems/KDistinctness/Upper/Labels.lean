import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic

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
  sorry

end Label

/-- `μ(D) = min D`, with a default `d₀` for the empty set (never used on a valid `D`-tuple). -/
def muF {k : ℕ} (D : Finset (Fin k)) (d₀ : Fin k) : Fin k :=
  if h : D.Nonempty then D.min' h else d₀

end QuantumQueryProblems.KDistinctness.Upper
