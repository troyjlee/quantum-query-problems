import QuantumQueryProblems.KDistinctness.Upper.Assignment
import QuantumQueryProblems.KDistinctness.Upper.Promise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the construction of [Bel12, Section 6]

The dual adversary solution, as arcs carrying amplitudes, for arbitrary part sizes and weights.
Feasibility is stated in `Feasibility.lean`; the generic arc-system dual that turns it into a
`DualPairOn` is milestone KU1 (library).

**Sizes and key vertices.** `r i` is the size of every part at level `i`.
* `IsV1 r S`: `|S_ℓ| = r_{level ℓ}` for every label (the vertices `V_1`).
* A `D`-tuple for stage `s` (`IsDTuple k s Dt`) is `D_1, …, D_{s−1}` with `∅ ≠ D_i ⊆ [k − i]`,
  stored `0`-based at the indices `0, …, s − 2` of `Dt : Fin k → Finset (Fin k)`, and `∅` beyond.
* `keyLabel Dt i` is the label `(i; μ(D_1), …, μ(D_{i−1}); D_i)`.
* `IsVs r s Dt S`: `|S_ℓ| = r_{level ℓ} + 1` at the key labels of levels `1, …, s − 1` and
  `r_{level ℓ}` elsewhere (the vertices `V_s(D_1, …, D_{s−1})`).

**The certificate.** For a positive `KBounded k` input `x`, `cert k x = M(x)` is the set of all
copies of the value of the least index whose value occurs exactly `k` times; `certElem k x i` is
its `i`-th element `a_i` (`1`-based, in increasing order). `R ∈ V_1` is **consistent** with `x`
(`Consistent`) when no element of `M(x)` is loaded. `insertCert k x Dt m R` is
`R[D_1←a_1, …, D_m←a_m]`: it loads `a_i` into the part `keyLabel Dt i`.

**Normalization.** `qNorm n k r = 1/#{R ∈ V_1 avoiding {0, …, k − 1}}`; the number of `R ∈ V_1`
consistent with `x` is the same for every positive `KBounded k` input (relabel the indices), so
`q` does not depend on the input.

**Arcs** (`Arc n k`). `stI R j` is the stage-I arc of `R` loading `j` (stage `I.s` when `j` is in a
level-`s` part of `R`); its loaded set is `R.before j`. `stII s Dt S j` is the stage-II.`s` arc from
`S ∈ V_s(Dt)` loading `j ∉ S`; its loaded set is `S`. The arc type is the full finite type of such
data; the amplitudes vanish off the valid arcs. `state z e` is the assignment of `z` on the loaded
set of `e`.

**Amplitudes** (`amp`), with `q = qNorm n k r`, components `Fin 2`, and the weights `w`:

* stage I.1: `√(q/w₁(1))` for a positive `x` taking the arc, `√(q w₁(1))` for a negative `y`;
* stage I.`s`, `s ≥ 2`: for `x`, `(√(q/w₁(s)), 0)` if `x_j` is matched and `(0, √(q/w₀(s)))` if
  not; for `y`, `(√(q w₁(s)), √(q w₀(s)))` if `y_j` is matched and `(√(q w₁(s)), 0)` if not;
* stage II.`s` at `S ∈ V_s(D_1, …, D_{s−1})`: `√(q/w_II(s))` for `x`, and `ε √(q w_II(s))` for
  `y`, with `ε = (−1)^{s+1+Σ_i #D_i}`.

A positive input takes the stage-I arcs of each consistent `R`, and for each `s ∈ [1, k]` and each
`D`-tuple the stage-II arc `(R[D_1←a_1, …, D_{s−1}←a_{s−1}], a_s)`. All other amplitudes are `0`.
The paper's stage-I.1 and stage-II weights `w` are `w₁(1)` and `w_II(s)`; on stage I.`s` its
`w₁, w₀` are `w₁(s), w₀(s)`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-! ## Sizes, `D`-tuples and key vertices -/

/-- The total size `r = ∑_ℓ r_{level ℓ}` of a vertex of `V_1`. -/
def totalSize (k : ℕ) (r : ℕ → ℕ) : ℕ := ∑ ℓ : Label k, r ℓ.level

/-- `S ∈ V_1`: every part `ℓ` has size `r_{level ℓ}`. -/
def IsV1 (r : ℕ → ℕ) (S : LSet n k) : Prop := ∀ ℓ, S.partSize ℓ = r ℓ.level

instance (r : ℕ → ℕ) : DecidablePred (IsV1 (n := n) (k := k) r) := fun S => by
  unfold IsV1; infer_instance

/-- **A `D`-tuple for stage `s`**: `D_{i+1}` is stored at index `i`, nonempty and inside
`[k − i − 1]` (`0`-based) for `i + 1 < s`, and `∅` for `i + 1 ≥ s`. -/
def IsDTuple (k s : ℕ) (Dt : Fin k → Finset (Fin k)) : Prop :=
  ∀ i : Fin k, (i.val + 1 < s → (Dt i).Nonempty ∧ ∀ d ∈ Dt i, d.val + i.val + 1 < k) ∧
    (s ≤ i.val + 1 → Dt i = ∅)

instance (k s : ℕ) : DecidablePred (IsDTuple k s) := fun Dt => by
  unfold IsDTuple; infer_instance

/-- **The key label** `(i; μ(D_1), …, μ(D_{i−1}); D_i)` of a `D`-tuple at level `i`, or `none` if
the data is not a valid label. It is a valid label whenever `1 ≤ i < s ≤ k` and
`IsDTuple k s Dt`. -/
def keyLabel (Dt : Fin k → Finset (Fin k)) (i : ℕ) : Option (Label k) :=
  if h : i < k then
    let ℓ : RawLabel k :=
      { level := ⟨i, h⟩
        pre := fun j => if j.val + 1 < i then muF (Dt j) j else ⟨0, by omega⟩
        D := Dt ⟨i - 1, by omega⟩ }
    if hv : ℓ.IsLabel then some ⟨ℓ, hv⟩ else none
  else none

/-- `ℓ` is the key label of `Dt` at one of the levels `1, …, s − 1`. -/
def IsKeyLabel (s : ℕ) (Dt : Fin k → Finset (Fin k)) (ℓ : Label k) : Prop :=
  ∃ i, 1 ≤ i ∧ i < s ∧ keyLabel Dt i = some ℓ

instance (s : ℕ) (Dt : Fin k → Finset (Fin k)) : DecidablePred (IsKeyLabel s Dt) := fun ℓ => by
  unfold IsKeyLabel
  exact decidable_of_iff (∃ i ∈ Finset.range s, 1 ≤ i ∧ keyLabel Dt i = some ℓ)
    ⟨fun ⟨i, hi, h1, h2⟩ => ⟨i, h1, Finset.mem_range.mp hi, h2⟩,
      fun ⟨i, h1, hi, h2⟩ => ⟨i, Finset.mem_range.mpr hi, h1, h2⟩⟩

/-- `S ∈ V_s(D_1, …, D_{s−1})`: size `r_{level ℓ} + 1` at the key labels of levels `1, …, s − 1`
and `r_{level ℓ}` elsewhere. Only a size profile: it describes the vertices of `V_s` together with
`1 ≤ s ≤ k` and `IsDTuple k s Dt`, which `amp` checks separately. -/
def IsVs (r : ℕ → ℕ) (s : ℕ) (Dt : Fin k → Finset (Fin k)) (S : LSet n k) : Prop :=
  ∀ ℓ, S.partSize ℓ = r ℓ.level + if IsKeyLabel s Dt ℓ then 1 else 0

instance (r : ℕ → ℕ) (s : ℕ) (Dt : Fin k → Finset (Fin k)) :
    DecidablePred (IsVs (n := n) r s Dt) := fun S => by
  unfold IsVs; infer_instance

/-! ## The certificate -/

/-- **The certificate** `M(x)`: all copies of the value of the least index whose value occurs
exactly `k` times (`∅` if there is none). -/
def cert (k : ℕ) (x : Fin n → σ) : Finset (Fin n) :=
  let P := univ.filter (fun i => (univ.filter (fun j => x j = x i)).card = k)
  if h : P.Nonempty then univ.filter (fun j => x j = x (P.min' h)) else ∅

/-- `a_i`, the `i`-th element (`1`-based, increasing) of the certificate, if it exists; `none` at
`i = 0`. -/
def certElem (k : ℕ) (x : Fin n → σ) : ℕ → Option (Fin n)
  | 0 => none
  | i + 1 => ((cert k x).sort (· ≤ ·))[i]?

/-- `R ∈ V_1` is **consistent** with `x`: no element of `M(x)` is loaded. -/
def Consistent (k : ℕ) (r : ℕ → ℕ) (x : Fin n → σ) (R : LSet n k) : Prop :=
  IsV1 r R ∧ ∀ t ∈ cert k x, R t = none

instance (r : ℕ → ℕ) (x : Fin n → σ) : DecidablePred (Consistent k r x) := fun R => by
  unfold Consistent; infer_instance

/-- `R[D_1←a_1, …, D_m←a_m]`: load `a_i` into the part `keyLabel Dt i`, for `i = 1, …, m`. It is
the paper's vertex when `R` is consistent with `x`, `IsDTuple k s Dt` and `m < s ≤ k` (then every
`keyLabel Dt i` is a label and every `a_i` exists and is not loaded in `R`); otherwise it is only
data (a `none` key label would unload `a_i`). -/
def insertCert (k : ℕ) (x : Fin n → σ) (Dt : Fin k → Finset (Fin k)) : ℕ → LSet n k → LSet n k
  | 0, R => R
  | m + 1, R =>
    match certElem k x (m + 1) with
    | none => insertCert k x Dt m R
    | some t => Function.update (insertCert k x Dt m R) t (keyLabel Dt (m + 1))

/-! ## Normalization and weights -/

/-- **The normalization** `q = 1/#{R ∈ V_1 consistent with x}`, computed for the certificate
`{0, …, k − 1}`. It is that number for every positive `KBounded k` input (which needs `k ≤ n`); for
`n < k` the filter avoids every index. -/
noncomputable def qNorm (n k : ℕ) (r : ℕ → ℕ) : ℝ :=
  1 / ((univ.filter (fun R : LSet n k => IsV1 r R ∧ ∀ t : Fin n, t.val < k → R t = none)).card : ℝ)

/-- **Arc weights**, by stage: `w1 s` and `w0 s` are the weights `w₁, w₀` of stage `I.s` (`w1 1`
is the weight of stage `I.1`), and `wII s` is the weight of stage `II.s`. -/
structure Weights where
  /-- The weight `w₁` of stage `I.s` (and the weight of stage `I.1` at `s = 1`). -/
  w1 : ℕ → ℝ
  /-- The weight `w₀` of stage `I.s`, `s ≥ 2`. -/
  w0 : ℕ → ℝ
  /-- The weight of stage `II.s`. -/
  wII : ℕ → ℝ

/-- All weights are positive. -/
def Weights.Pos (w : Weights) : Prop := ∀ s, 0 < w.w1 s ∧ 0 < w.w0 s ∧ 0 < w.wII s

/-! ## Arcs, states and amplitudes -/

/-- **Arcs**: `stI R j` (stage I, from `R ∈ V_1`, loading `j ∈ R`) and `stII s Dt S j` (stage
`II.s`, from `S ∈ V_s(Dt)`, loading `j ∉ S`). Invalid data carries zero amplitude. -/
inductive Arc (n k : ℕ)
  | stI (R : LSet n k) (j : Fin n)
  | stII (s : Fin (k + 1)) (Dt : Fin k → Finset (Fin k)) (S : LSet n k) (j : Fin n)
  deriving DecidableEq, Fintype

namespace Arc

/-- The index an arc loads (queries). -/
def load : Arc n k → Fin n
  | stI _ j => j
  | stII _ _ _ j => j

/-- The loaded set of an arc: `R.before j` on stage I, `S` on stage II. -/
def loaded : Arc n k → LSet n k
  | stI R j => R.before j
  | stII _ _ S _ => S

end Arc

/-- **The state** of `z` on an arc: its assignment on the arc's loaded set. -/
def state (z : Fin n → σ) (e : Arc n k) : Fin n → Option (Option σ) := assign z e.loaded

open scoped Classical in
/-- **The amplitudes** of the dual vector of `z` on the arc `e`, component `c` (the table in the
module docstring). Positive inputs are those with `kdFun k z = true`. -/
noncomputable def amp (k : ℕ) (r : ℕ → ℕ) (w : Weights) (z : Fin n → σ) :
    Arc n k → Fin 2 → ℝ
  | .stI R j, c =>
    match R j with
    | none => 0
    | some ℓ =>
      if kdFun k z then
        if Consistent k r z R then
          if ℓ.level = 1 then (if c = 0 then Real.sqrt (qNorm n k r / w.w1 1) else 0)
          else if Matched z (R.before j) ℓ (z j) then
            (if c = 0 then Real.sqrt (qNorm n k r / w.w1 ℓ.level) else 0)
          else (if c = 1 then Real.sqrt (qNorm n k r / w.w0 ℓ.level) else 0)
        else 0
      else
        if IsV1 r R then
          if ℓ.level = 1 then (if c = 0 then Real.sqrt (qNorm n k r * w.w1 1) else 0)
          else if c = 0 then Real.sqrt (qNorm n k r * w.w1 ℓ.level)
          else if Matched z (R.before j) ℓ (z j) then Real.sqrt (qNorm n k r * w.w0 ℓ.level)
          else 0
        else 0
  | .stII s Dt S j, c =>
    if c = 0 ∧ 1 ≤ s.val ∧ IsDTuple k s Dt then
      if kdFun k z then
        if ∃ R, Consistent k r z R ∧ S = insertCert k z Dt (s.val - 1) R ∧
            certElem k z s.val = some j then
          Real.sqrt (qNorm n k r / w.wII s)
        else 0
      else
        if IsVs r s Dt S ∧ S j = none then
          (-1 : ℝ) ^ (s.val + 1 + ∑ i, (Dt i).card) * Real.sqrt (qNorm n k r * w.wII s)
        else 0
    else 0

end QuantumQueryProblems.KDistinctness.Upper
