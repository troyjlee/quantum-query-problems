import QuantumQueryProblems.KDistinctness.Upper.Labels
import Mathlib.Data.Fintype.Option

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# k-distinctness upper bound: labelled sets and assignments with `⋆`

[Bel12, Section 6, "Labels" and the paragraph after it].

**Labelled sets.** A labelled set `S : LSet n k = Fin n → Option (Label k)` loads index `t` into the
part `S t`, or does not load it; parts are disjoint by construction. `partSize S ℓ` is `|S_ℓ|`, and
`levelOf S t` is the level of the part of `t` (`0` if `t` is not loaded).

**The order** (`LSet.Precedes`): by level, then by index, so all of level `i` precedes level `i+1`.
`S.before j` is the part of `S` preceding `j`; it is the loaded set of the stage-I arc that loads
`j`.

**Assignments with `⋆`.** The assignment of an input `z` on `S` (`assign z S`) shows, at a loaded
index `t`, either `z t` or `⋆` (`none`):
* an element at level `1` shows its value;
* an element `t` at a label `ℓ` of level `i ≥ 2` shows `z t` iff `z t` equals the shown value of
  some element in a part that `ℓ` reads from, and `⋆` otherwise.

`shownUpTo z S m` is the set of loaded elements of level at most `m` that show their value, defined
by recursion on the level; `shown z S = shownUpTo z S k`. `Matched z S ℓ v` says that `v` equals the
shown value of some element of `S` in a part read by `ℓ`: an element at a label `ℓ` of level `≥ 2`
is **matched** when its value is (computed in the loaded set before it is added). Two inputs
**agree on `S`** when `assign z S = assign z' S`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

/-- **Labelled sets** [Bel12, Section 6]: `S t` is the part of index `t`, or `none` if `t` is not
loaded. -/
abbrev LSet (n k : ℕ) := Fin n → Option (Label k)

namespace LSet

variable {n k : ℕ}

/-- The size `|S_ℓ|` of the part `ℓ`. -/
def partSize (S : LSet n k) (ℓ : Label k) : ℕ := (univ.filter (fun t => S t = some ℓ)).card

/-- The level of the part of `t` in `S`, and `0` if `t` is not loaded. -/
def levelOf (S : LSet n k) (t : Fin n) : ℕ :=
  match S t with
  | none => 0
  | some ℓ => ℓ.level

/-- **The order on a labelled set** [Bel12, Section 6]: `t` precedes `j` in `S` when its level is
smaller, or the levels are equal and `t < j`. -/
def Precedes (S : LSet n k) (t j : Fin n) : Prop :=
  S.levelOf t < S.levelOf j ∨ (S.levelOf t = S.levelOf j ∧ t < j)

instance (S : LSet n k) (t j : Fin n) : Decidable (S.Precedes t j) := by
  unfold Precedes; infer_instance

/-- The part of `S` preceding `j`: the loaded set of the stage-I arc loading `j`. -/
def before (S : LSet n k) (j : Fin n) : LSet n k :=
  fun t => if S.Precedes t j then S t else none

end LSet

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- The loaded elements of `S` of level at most `m` that show their value in the assignment of `z`
on `S`. Level `1` elements always show; an element at a label `ℓ` of level `m + 1 ≥ 2` shows iff
some shown element in a part read by `ℓ` has the same value. -/
def shownUpTo (z : Fin n → σ) (S : LSet n k) : ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 => shownUpTo z S m ∪ univ.filter (fun t => ∃ ℓ : Label k, S t = some ℓ ∧
      ℓ.level = m + 1 ∧
      (m = 0 ∨ ∃ t' ∈ shownUpTo z S m, ∃ ℓ' : Label k, S t' = some ℓ' ∧ ℓ.ReadsFrom ℓ' ∧
        z t' = z t))

/-- The loaded elements of `S` that show their value in the assignment of `z` on `S` (all levels
are below `k`). -/
def shown (z : Fin n → σ) (S : LSet n k) : Finset (Fin n) := shownUpTo z S k

/-- `v` is **matched** for the label `ℓ` in the assignment of `z` on `S`: it is the shown value of
some element of `S` in a part that `ℓ` reads from. -/
def Matched (z : Fin n → σ) (S : LSet n k) (ℓ : Label k) (v : σ) : Prop :=
  ∃ t' ∈ shown z S, ∃ ℓ' : Label k, S t' = some ℓ' ∧ ℓ.ReadsFrom ℓ' ∧ z t' = v

instance (z : Fin n → σ) (S : LSet n k) (ℓ : Label k) (v : σ) : Decidable (Matched z S ℓ v) := by
  unfold Matched; infer_instance

/-- **The assignment of `z` on `S`**: `none` at an index that is not loaded, `some none` (the symbol
`⋆`) at a loaded index that does not show its value, and `some (some (z t))` at one that does. -/
def assign (z : Fin n → σ) (S : LSet n k) : Fin n → Option (Option σ) :=
  fun t => (S t).map fun _ => if t ∈ shown z S then some (z t) else none

end QuantumQueryProblems.KDistinctness.Upper
