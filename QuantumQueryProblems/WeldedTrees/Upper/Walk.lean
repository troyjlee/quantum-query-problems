import QuantumQueryProblems.WeldedTrees.Upper.Transduction
import QuantumQueryComplexity.Quantum.ReadGadget
import QuantumQueryComplexity.Quantum.Transducer

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: the walk with adjacency-list queries (statements of milestone UB5)

Belovs's walk of `Upper/Transduction.lean` (milestone UB4) as an operator built from the
adjacency-list oracle `adjOf F`, and as a routine of the library's query model: §3.4 of
`docs/welded-trees/UPPER_BOUND_PLAN.md` ([Bel24, §2.2], diffuse and shift).

## The register walk

The walk register is `WalkReg n = Option (Label n) × Option (Label n)` of UB4. For a label `u`
in the first register, the **diffusion** reflects the second register about the vector

  `φ_u = ∑_{w ∈ nbrSet F u} |w⟩ + c_u |⊥⟩`,

whose `⊥`-coefficient `c_u` is `1` at the entrance `u = 0` (the dangling edge `ss′`, weight
`W₀ = 1`), `√W_{2n+2}` at a label `u ≠ 0` that passes the exit test of UB3 (port `1` holds a label
and port `2` is `none`; on a valid instance this is exactly the exit), and `0` otherwise.

* `φ_u` is computed from the three port answers `s` at `u` alone (`portVec n u s`): the
  coefficient of `|w⟩` is the number of ports holding `w`, and the exit test reads `s 1` and `s 2`
  (`ExitPorts`). On the answers of `adjOf F` it is the vector above (`portVec_adjOf`).
* The block is `D_u = I − 2|φ_u⟩⟨φ_u|/‖φ_u‖²` (`diffBlock`): it negates `φ_u` and fixes its
  orthogonal complement (`diffBlock_mulVec_self`, `diffBlock_mulVec_of_orthogonal`), and it is
  unitary for **every** vector, the zero vector included (block `I`). Mathlib's
  `Submodule.reflection` is `2P − I`, the negative of `D_u` on the active rows but not on the
  identity rows; the sign survives a step (`⟨s|U|s⟩` is `1/3` here and `−1/3` with the other
  sign), so it is tested on `|s⟩` (`qInner_srcVec_regWalk_srcVec`).
* The diffusion `D` acts on the second register controlled by the first, as `D_u` on the row of
  a label `u` and as the identity on the row `⊥` (`diffMat x`, the library's reads-controlled
  operator `readCtrlMat` with the ports `portAddr n` of the first register). The shift `Sw` swaps
  the two registers (`swapMat`), and one step of the walk is `U_reg = Sw D Sw D` (`regWalk x`).

All three are defined for **every** input `x : Label n × Fin 3 → Option (Label n)`, valid or not,
and are unitary for every input (`regWalk_mem_unitaryGroup`).

## Why it is Belovs's walk

UB4 realized `ℂ^{E ∪ E′}` inside the functions on `WalkReg n`, with edges oriented from `A` (even
columns) to `B` (odd columns), so its embedding here is the identity. Call a register state
**oriented** (`Oriented col`) if its first label, when present, is in `A` and its second label,
when present, is in `B`. The edge states `|u, w⟩` (`u ∈ A`) and the dangling states `|0, ⊥⟩`,
`|⊥, e⟩` are oriented. On a vector supported on oriented states, `D` acts as `R_A`, `Sw D Sw` as
`R_B`, and so `U_reg` as `U = R_B R_A` (`regWalk_mulVec_of_oriented`). The oriented states also
include non-edges such as `|u, w⟩` with `u ∈ A`, `w ∈ B` not adjacent, and `|⊥, ⊥⟩`; both walks fix
them. This is the double cover `G × K₂` of [Bel24, §2.2]: the reversals of the edge states and of
the two dangling edges (`|w, u⟩`, `|⊥, 0⟩`, `|e, ⊥⟩`) span the second component, where `U_reg`
differs from `U`, and the walk started at `|s⟩` never enters it.

## Main statements

* `regWalk_mulVec_of_oriented`: `U_reg ψ = U ψ` for every `ψ` supported on oriented states, on a
  valid instance of positive height.
* `neg_regWalk_mulVec_srcVec_add_catalyst`: the transduction of UB4 for `−U_reg`,
  `−U_reg (|s⟩ + v) = (−1)^{n+1} |t⟩ + v`; `regWalk_transduces` packages it as the library's
  `Transduces`, with the privacy predicate `walkPriv` ("both registers hold labels"), and
  `exists_regWalk_transduces` gives a catalyst with `‖v‖² ≤ 5 (n + 1)` from `IsWeldedTrees`
  alone.
* `qInner_srcVec_regWalk_srcVec`: the sign test `⟨s|U_reg|s⟩ = 1/3`.
* `exists_diffRoutine`, `exists_walkRoutine`: routines of `6` and `12` queries to the swap oracle,
  fixed before the input, acting as `D` and `−U_reg` on the parked sector of the library's read
  gadget (`readPark`: query registers idle, answer register and scratch blank) for **every**
  input.

The controlled walk step of the transducer algorithm is the library's `QRoutine.control` of the
`12`-query routine, inside `exists_transducerRoutine_of_realizes`; it is used in `Upper/Exit.lean`.

## Status

Milestone UB5: statements for review; the proofs are `sorry`.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees QuantumQueryComplexity Matrix

variable {n : ℕ}

/-! ### The diffusion from the port answers -/

/-- **The ports of the first walk register**: the three ports `(u, 0)`, `(u, 1)`, `(u, 2)` of a
label `u`, and no read (`none`) when the register holds `⊥`. -/
def portAddr (n : ℕ) : Option (Label n) → Fin 3 → Option (Label n × Fin 3)
  | some u => fun j => some (u, j)
  | none => fun _ => none

/-- **The exit test on port answers** (UB3's `exitTest_iff` without its guard `u ≠ 0`): slot `1` is
not `some none` and slot `2` is `some none`. After the reads at a label `u`, slot `j` holds
`some (adjOf F (u, j))`, and the test says that port `1` holds a label and port `2` holds `none`.
On a scratch content that no completed read produces (slot `1` blank), it need not mean that. -/
def ExitPorts (s : ReadScratch (Option (Label n)) 3) : Prop :=
  s 1 ≠ some none ∧ s 2 = some none

instance : DecidablePred (ExitPorts (n := n)) := fun s => by
  unfold ExitPorts; infer_instance

/-- **The vector `φ_u` from the port answers `s` at `u`**: the coefficient of `|w⟩` is the number
of ports holding `w`; the coefficient of `|⊥⟩` is `1` at the entrance `u = 0`, `√W_{2n+2}` at a
label `u ≠ 0` whose answers pass the exit test, and `0` otherwise. -/
noncomputable def portVec (n : ℕ) (u : Label n) (s : ReadScratch (Option (Label n)) 3) :
    Option (Label n) → ℂ
  | some w => ((Finset.univ.filter fun j => s j = some (some w)).card : ℂ)
  | none => if u = 0 then 1 else if ExitPorts s then ((Real.sqrt (exitWeight n) : ℝ) : ℂ) else 0

/-- **The reflection `I − 2|φ⟩⟨φ|/‖φ‖²`** about the hyperplane orthogonal to `φ` (the identity
for `φ = 0`). -/
noncomputable def diffBlock {D : Type} [Fintype D] [DecidableEq D] (φ : D → ℂ) : Matrix D D ℂ :=
  1 - (2 : ℂ) • (((qNormSq φ : ℂ)⁻¹) • vecMulVec φ (star φ))

/-- **The blocks of the diffusion**: `D_u = diffBlock (portVec n u s)` on the row of a label `u`
with port answers `s`, and the identity on the row `⊥`. A row with `φ_u = 0` is also the identity;
on a valid instance of positive height these are the labels outside the graph. The entrance row
is never the identity: `φ_0` has `|⊥⟩` with weight `1` for every table. -/
noncomputable def diffBlocks (n : ℕ) :
    Option (Label n) → ReadScratch (Option (Label n)) 3 →
      Matrix (Option (Label n)) (Option (Label n)) ℂ
  | some u, s => diffBlock (portVec n u s)
  | none, _ => 1

/-- **The diffusion `D`** on input `x`: the second register is reflected by `D_u`, controlled by
the label `u` in the first register, with `φ_u` computed from the three ports of `u` read from `x`
(the library's reads-controlled operator). -/
noncomputable def diffMat (x : Label n × Fin 3 → Option (Label n)) :
    Matrix (WalkReg n) (WalkReg n) ℂ :=
  readCtrlMat (portAddr n) (diffBlocks n) x

/-- **The shift `Sw`**: swap the two walk registers. -/
noncomputable def swapMat (n : ℕ) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  qPerm (Equiv.prodComm (Option (Label n)) (Option (Label n)))

/-- **One step of the register walk**, `U_reg = Sw D Sw D` on input `x`. -/
noncomputable def regWalk (x : Label n × Fin 3 → Option (Label n)) :
    Matrix (WalkReg n) (WalkReg n) ℂ :=
  swapMat n * diffMat x * swapMat n * diffMat x

/-- **The privacy predicate of the transducer**: both registers hold labels. The register states
with a `⊥`, the dangling edges `|s⟩` and `|t⟩` among them, are public. -/
def walkPriv (p : WalkReg n) : Prop := p.1 ≠ none ∧ p.2 ≠ none

/-- **Oriented register states**: the first label, when present, is in part `A` (an even column),
and the second label, when present, is in part `B` (an odd column). The edge states of UB4 and
the two dangling edges are oriented; so are the non-edges between the two parts and `|⊥, ⊥⟩`. -/
def Oriented (col : Label n → Option ℕ) (p : WalkReg n) : Prop :=
  (∀ u, p.1 = some u → InA col u) ∧ (∀ w, p.2 = some w → InB col w)

/-- **The workspace of the walk routines**: the read gadget's three answer slots, then the two
walk registers. -/
abbrev WalkWork (n : ℕ) : Type :=
  ReadWork (Option (Label n)) (Option (Label n)) (Option (Label n)) 3

/-! ### The reflection blocks -/

/-- `diffBlock φ` is unitary, for every vector `φ`. -/
theorem diffBlock_mem_unitaryGroup {D : Type} [Fintype D] [DecidableEq D] (φ : D → ℂ) :
    diffBlock φ ∈ Matrix.unitaryGroup D ℂ := by
  sorry

/-- `diffBlock φ` negates `φ`. -/
theorem diffBlock_mulVec_self {D : Type} [Fintype D] [DecidableEq D] (φ : D → ℂ) :
    diffBlock φ *ᵥ φ = -φ := by
  sorry

/-- `diffBlock φ` fixes the orthogonal complement of `φ`. -/
theorem diffBlock_mulVec_of_orthogonal {D : Type} [Fintype D] [DecidableEq D] {φ f : D → ℂ}
    (h : qInner φ f = 0) : diffBlock φ *ᵥ f = f := by
  sorry

/-- **The register walk is unitary on every input**, valid or not. -/
theorem regWalk_mem_unitaryGroup (x : Label n × Fin 3 → Option (Label n)) :
    regWalk x ∈ Matrix.unitaryGroup (WalkReg n) ℂ := by
  sorry

/-! ### Valid instances -/

/-- **On a valid instance of positive height, `φ_u` is the star of `u` in the second register**:
the neighbors of `u` with weight `1`, plus `|⊥⟩` with weight `1` at the entrance and `√W_{2n+2}`
at the exit. -/
theorem portVec_adjOf {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    portVec n u (readAnswers (portAddr n) (adjOf F) (some u)) =
      (∑ w ∈ nbrSet F u, qBasis (some w)) +
        ((if u = 0 then 1 else 0) + if u = e then ((Real.sqrt (exitWeight n) : ℝ) : ℂ) else 0) •
          qBasis none := by
  sorry

/-- **The register walk is Belovs's walk on the oriented states**: on a valid instance of
positive height, `U_reg ψ = U ψ` for every `ψ` supported on oriented register states. -/
theorem regWalk_mulVec_of_oriented {F : Label n → Color → Label n} {col : Label n → Option ℕ}
    {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col)
    (ψ : WalkReg n → ℂ) (hψ : ∀ p, ¬ Oriented col p → ψ p = 0) :
    regWalk (adjOf F) *ᵥ ψ = walkU F col e *ᵥ ψ := by
  sorry

/-- **The transduction for the register walk**: `−U_reg (|s⟩ + v) = (−1)^{n+1} |t⟩ + v` with the
catalyst `v` of UB4. -/
theorem neg_regWalk_mulVec_srcVec_add_catalyst {F : Label n → Color → Label n}
    {col : Label n → Option ℕ} {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    (-regWalk (adjOf F)) *ᵥ (srcVec n + catalyst F col) =
      ((-1 : ℂ) ^ (n + 1)) • tgtVec e + catalyst F col := by
  sorry

/-- **`−U_reg` transduces `|s⟩` into `(−1)^{n+1} |t⟩`** with the catalyst of UB4, in the sense of
the library's `Transduces`, with privacy `walkPriv`. -/
theorem regWalk_transduces {F : Label n → Color → Label n} {col : Label n → Option ℕ}
    {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col) :
    Transduces walkPriv (-regWalk (adjOf F)) (srcVec n) (((-1 : ℂ) ^ (n + 1)) • tgtVec e)
      (catalyst F col) := by
  sorry

/-- **A catalyst of squared norm at most `5 (n + 1)`** for `−U_reg`, on every valid instance of
positive height. -/
theorem exists_regWalk_transduces {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) :
    ∃ v : WalkReg n → ℂ,
      Transduces walkPriv (-regWalk (adjOf F)) (srcVec n) (((-1 : ℂ) ^ (n + 1)) • tgtVec e) v ∧
        qNormSq v ≤ 5 * (n + 1) := by
  sorry

/-- **The sign test** `⟨s|U_reg|s⟩ = 1/3`, as for Belovs's walk (`qInner_srcVec_walkU_srcVec`). -/
theorem qInner_srcVec_regWalk_srcVec {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) :
    qInner (srcVec n) (regWalk (adjOf F) *ᵥ srcVec n) = 1 / 3 := by
  sorry

/-! ### The routines -/

/-- **The diffusion with `6` queries**: one routine, fixed before the input, that acts as `D` on
the parked sector for every input (the library's read gadget: read the three ports, reflect,
read them again). -/
theorem exists_diffRoutine (n : ℕ) :
    ∃ R : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n), R.len = 6 ∧
      ∀ (x : Label n × Fin 3 → Option (Label n)) (Φ : WalkReg n → ℂ),
        R.run x *ᵥ readPark Φ = readPark (diffMat x *ᵥ Φ) := by
  sorry

/-- **One step `−U_reg` of the walk with `12` queries**: one routine, fixed before the input, that
acts as `−U_reg` on the parked sector for every input. -/
theorem exists_walkRoutine (n : ℕ) :
    ∃ R : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n), R.len = 12 ∧
      ∀ (x : Label n × Fin 3 → Option (Label n)) (Φ : WalkReg n → ℂ),
        R.run x *ᵥ readPark Φ = readPark ((-regWalk x) *ᵥ Φ) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Upper
