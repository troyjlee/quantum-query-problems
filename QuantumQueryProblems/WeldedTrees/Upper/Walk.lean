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
and port `2` is `none`; on a valid instance of positive height this is exactly the exit), and `0`
otherwise. At height `0` a valid instance may join the two roots by two parallel edges; the exit
then has a single neighbor and fails the test, which is why the statements about valid instances
assume `1 ≤ n` (exit finding handles height `0` separately).

* `φ_u` is computed from the three port answers `s` at `u` alone (`portVec n u s`): the
  coefficient of `|w⟩` is the number of ports holding `w`, and the exit test reads `s 1` and `s 2`
  (`ExitPorts`). On the answers of `adjOf F` it is the vector above (`portVec_adjOf`).
* The block is `D_u = I − 2|φ_u⟩⟨φ_u|/‖φ_u‖²` (`diffBlock`): it negates `φ_u` and fixes its
  orthogonal complement (`diffBlock_mulVec_self`, `diffBlock_mulVec_of_orthogonal`), and it is
  unitary for **every** vector, the zero vector included (block `I`). Mathlib's
  `Submodule.reflection` gives `2P − I = −D_u` on the row of every label `u`, including the rows
  with `φ_u = 0` (where it is `−I`); only the row `⊥` stays `I`. The sign survives a step
  (`⟨s|U|s⟩` is `1/3` here and `−1/3` with the other sign), so it is tested on `|s⟩`
  (`qInner_srcVec_regWalk_srcVec`).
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

## Status and proofs

Milestone UB5: all statements are proved.
* **The blocks.** `diffBlock φ` is `−(2P − I)` for the projector `P = |φ⟩⟨φ|/‖φ‖²` (`P = 0` for
  `φ = 0`), hence unitary; `D` is the library's reads-controlled operator of unitary blocks, so
  `U_reg` is unitary on every input.
* **`φ_u` on valid instances of positive height.** The sorted neighbor list has no duplicates and
  at most three entries, so each neighbor occupies exactly one port
  (`card_filter_getElem?_eq_some`); the `⊥`-coefficient is UB3's `exitTest_iff`.
* **The walk on oriented states.** On a valid instance the stars of UB4 are the vectors `φ_u`
  placed in a row (`starVec_eq_rowVec_of_inA`, `starVec_eq_rowVec_of_inB`), so the columns of `D`
  at oriented states are those of `R_A`, and the columns of `Sw D Sw` those of `R_B`
  (`diffMat_apply_eq_refl`). `R_A` keeps vectors supported on oriented states supported there,
  because a neighbor of a label of `A` is in `B` (`starVec_eq_zero_of_not_oriented`). The
  transduction then follows from UB4's, since `|s⟩` and the catalyst are supported on oriented
  states.
* **The routines.** `exists_diffRoutine` is the library's `exists_readGadget`; the walk step is two
  read gadgets interleaved with the free unitaries `Sw` and `−Sw` lifted to the gadget's basis.

The proofs adapt the probes of the UB5 statement review.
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

/-- The negative of a unitary is unitary. -/
theorem neg_mem_unitaryGroup_of_mem {D : Type} [Fintype D] [DecidableEq D] {U : Matrix D D ℂ}
    (h : U ∈ Matrix.unitaryGroup D ℂ) : -U ∈ Matrix.unitaryGroup D ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h ⊢
  simpa using h

/-- `diffBlock φ` is unitary, for every vector `φ`. -/
theorem diffBlock_mem_unitaryGroup {D : Type} [Fintype D] [DecidableEq D] (φ : D → ℂ) :
    diffBlock φ ∈ Matrix.unitaryGroup D ℂ := by
  -- `diffBlock φ = −(2P − I)` for the projector `P = |φ⟩⟨φ|/‖φ‖²` (`P = 0` for `φ = 0`).
  let P := (qNormSq φ : ℂ)⁻¹ • vecMulVec φ (star φ)
  have hP : IsQProjector P := by
    constructor
    · simp [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec]
    · have hd : star φ ⬝ᵥ φ = (qNormSq φ : ℂ) := qInner_self φ
      by_cases h : (qNormSq φ : ℂ) = 0
      · simp [P, h]
      · simp only [P, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hd, vecMulVec_smul,
          smul_smul, inv_mul_cancel₀ h, mul_one]
  have h : diffBlock φ = -qRefl P := by simp [diffBlock, P, qRefl]
  rw [h]
  exact neg_mem_unitaryGroup_of_mem (qRefl_mem_unitaryGroup hP)

/-- `diffBlock φ` negates `φ`. -/
theorem diffBlock_mulVec_self {D : Type} [Fintype D] [DecidableEq D] (φ : D → ℂ) :
    diffBlock φ *ᵥ φ = -φ := by
  by_cases h : φ = 0
  · simp [h]
  have hnorm : (qNormSq φ : ℂ) ≠ 0 := by
    exact_mod_cast fun heq => h (qNormSq_eq_zero_iff.mp heq)
  rw [diffBlock, sub_mulVec, one_mulVec, smul_mulVec, rankOne_mulVec, qInner_self,
    inv_mul_cancel₀ hnorm, one_smul, two_smul]
  abel

/-- `diffBlock φ` fixes the orthogonal complement of `φ`. -/
theorem diffBlock_mulVec_of_orthogonal {D : Type} [Fintype D] [DecidableEq D] {φ f : D → ℂ}
    (h : qInner φ f = 0) : diffBlock φ *ᵥ f = f := by
  rw [diffBlock, sub_mulVec, one_mulVec, smul_mulVec, rankOne_mulVec, h]
  simp

/-- Every block of the diffusion is unitary, for every scratch content. -/
theorem diffBlocks_mem_unitaryGroup (c : Option (Label n)) (s : ReadScratch (Option (Label n)) 3) :
    diffBlocks n c s ∈ Matrix.unitaryGroup (Option (Label n)) ℂ := by
  cases c with
  | none => exact one_mem _
  | some u => exact diffBlock_mem_unitaryGroup _

/-- The shift is unitary. -/
theorem swapMat_mem_unitaryGroup (n : ℕ) : swapMat n ∈ Matrix.unitaryGroup (WalkReg n) ℂ :=
  qPerm_mem_unitaryGroup _

/-- **The register walk is unitary on every input**, valid or not. -/
theorem regWalk_mem_unitaryGroup (x : Label n × Fin 3 → Option (Label n)) :
    regWalk x ∈ Matrix.unitaryGroup (WalkReg n) ℂ := by
  have hd := readCtrlMat_mem_unitaryGroup (portAddr n) diffBlocks_mem_unitaryGroup x
  exact mul_mem (mul_mem (mul_mem (swapMat_mem_unitaryGroup n) hd) (swapMat_mem_unitaryGroup n)) hd

/-! ### Valid instances -/

/-- In a list without duplicates of length at most `3`, an element occupies exactly one of the
three slots `l[0]?`, `l[1]?`, `l[2]?`, and a non-element none. -/
theorem card_filter_getElem?_eq_some {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup)
    (hl : l.length ≤ 3) (w : α) :
    (Finset.univ.filter fun j : Fin 3 => l[j.val]? = some w).card = if w ∈ l then 1 else 0 := by
  by_cases hw : w ∈ l
  · let i : Fin 3 := ⟨l.idxOf w, (List.idxOf_lt_length_iff.mpr hw).trans_le hl⟩
    have hi : l[i.val]? = some w := List.getElem?_idxOf hw
    have hs : (Finset.univ.filter fun j : Fin 3 => l[j.val]? = some w) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        obtain ⟨hjlen, hjeq⟩ := List.getElem?_eq_some_iff.mp hj
        apply Fin.ext
        change j.val = l.idxOf w
        rw [← hjeq]
        exact (nd.idxOf_getElem _ _).symm
      · rintro rfl
        exact hi
    simp [hs, hw]
  · have hn (j : Fin 3) : l[j.val]? ≠ some w := fun h => hw (List.mem_of_getElem? h)
    simp [hw, hn]

/-- **On a valid instance of positive height, `φ_u` is the star of `u` in the second register**:
the neighbors of `u` with weight `1`, plus `|⊥⟩` with weight `1` at the entrance and `√W_{2n+2}`
at the exit. -/
theorem portVec_adjOf {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) (u : Label n) :
    portVec n u (readAnswers (portAddr n) (adjOf F) (some u)) =
      (∑ w ∈ nbrSet F u, qBasis (some w)) +
        ((if u = 0 then 1 else 0) + if u = e then ((Real.sqrt (exitWeight n) : ℝ) : ℂ) else 0) •
          qBasis none := by
  funext o
  cases o with
  | some w =>
    let l := (nbrSet F u).sort (· ≤ ·)
    have hmax : (nbrSet F u).card ≤ 3 := calc
      _ ≤ (Finset.univ.image (F u)).card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset Color).card := Finset.card_image_le
      _ = 3 := rfl
    have hs := card_filter_getElem?_eq_some l (Finset.sort_nodup ..) (by simpa [l] using hmax) w
    simp [l] at hs
    simp [portVec, readAnswers, portAddr, adjOf, hs, Finset.sum_apply]
  | none =>
    have hp : (u ≠ 0 ∧ ExitPorts (readAnswers (portAddr n) (adjOf F) (some u))) ↔ u = e := by
      simpa [ExitPorts, readAnswers, portAddr] using exitTest_iff hn hF u
    have he : e ≠ 0 := ((exitTest_iff hn hF e).mpr rfl).1
    by_cases h0 : u = 0
    · subst u
      simp [portVec, he.symm, Finset.sum_apply]
    · have hi : ExitPorts (readAnswers (portAddr n) (adjOf F) (some u)) ↔ u = e :=
        ⟨fun h => hp.mp ⟨h0, h⟩, fun h => (hp.mpr h).2⟩
      by_cases h : u = e
      · subst u
        simp [portVec, he, hi.mpr rfl, Finset.sum_apply]
      · simp [portVec, h0, hi, h, Finset.sum_apply]

/-! ### The register walk on oriented states

The diffusion acts on the row of a label `u` as the reflection about `φ_u` placed in that row
(`rowVec`, `rowProj`, `diffMat_adjOf_apply`). The star `ψ_u` of UB4 is `φ_u` placed in the row
`u` of the first register for `u ∈ A` (`starVec_eq_rowVec_of_inA`), and of the second register for
`u ∈ B` (`starVec_eq_rowVec_of_inB`). So on the columns of oriented states `D` has the entries of
`R_A`, and `Sw D Sw` those of `R_B` (`diffMat_apply_eq_refl`), and `R_A` keeps vectors supported
on oriented states supported there (`starVec_eq_zero_of_not_oriented`). -/

/-- The register swap. -/
abbrev regSwap (n : ℕ) : Equiv.Perm (WalkReg n) :=
  Equiv.prodComm (Option (Label n)) (Option (Label n))

/-- The vector `v` placed in the row `u`, read through the basis permutation `E`: its value at
`p` is `v (E p).2` if `(E p).1 = u`, and `0` otherwise. -/
def rowVec (E : Equiv.Perm (WalkReg n)) (u : Label n) (v : Option (Label n) → ℂ) (p : WalkReg n) :
    ℂ :=
  if (E p).1 = some u then v (E p).2 else 0

theorem qNormSq_rowVec (E : Equiv.Perm (WalkReg n)) (u : Label n) (v : Option (Label n) → ℂ) :
    qNormSq (rowVec E u v) = qNormSq v := by
  calc
    _ = ∑ p : WalkReg n, Complex.normSq (if p.1 = some u then v p.2 else 0) :=
      Equiv.sum_comp E (fun p : WalkReg n => Complex.normSq (if p.1 = some u then v p.2 else 0))
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single (some u) (fun b hb => by simp [hb])]
      simp [qNormSq_def]

/-- The entries of the projector part of `D` on input `adjOf F`: on the column of a state with a
label `u` in the first register, the projector onto `φ_u` in that row. -/
noncomputable def rowProj (F : Label n → Color → Label n) (p t : WalkReg n) : ℂ :=
  match t.1 with
  | none => 0
  | some u => if p.1 = some u then
      (qNormSq (portVec n u (readAnswers (portAddr n) (adjOf F) (some u))) : ℂ)⁻¹ *
        (portVec n u (readAnswers (portAddr n) (adjOf F) (some u)) p.2 *
          star (portVec n u (readAnswers (portAddr n) (adjOf F) (some u)) t.2)) else 0

theorem diffMat_adjOf_apply (F : Label n → Color → Label n) (p t : WalkReg n) :
    diffMat (adjOf F) p t = (1 : Matrix _ _ ℂ) p t - 2 * rowProj F p t := by
  rcases p with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  cases c with
  | none =>
    by_cases ha : a = none <;> simp [diffMat, readCtrlMat, diffBlocks, rowProj, one_apply, ha]
  | some u =>
    by_cases ha : a = some u <;>
      simp [diffMat, readCtrlMat, diffBlocks, diffBlock, rowProj, one_apply, ha,
        vecMulVec_apply, Matrix.smul_apply]

/-- **A column of `D` is a column of a star reflection**: if the stars of the labels in `part` are
the vectors `φ_u` placed in rows through `E`, then on every column `t` whose label `(E t).1`, when
present, is in `part`, the entries of `D` at `(E p, E t)` are those of `I − 2 P_part`. -/
theorem diffMat_apply_eq_refl {F : Label n → Color → Label n} {e : Label n}
    {col : Label n → Option ℕ} (E : Equiv.Perm (WalkReg n)) (part : Label n → Prop)
    [DecidablePred part]
    (hstar : ∀ u, part u →
      starVec F col e u = rowVec E u (portVec n u (readAnswers (portAddr n) (adjOf F) (some u))))
    (p t : WalkReg n) (ht : ∀ u, (E t).1 = some u → part u) :
    diffMat (adjOf F) (E p) (E t) = (1 - (2 : ℂ) • starProj F col e part) p t := by
  let entry := fun u : Label n => (qNormSq (starVec F col e u) : ℂ)⁻¹ *
    (starVec F col e u p * star (starVec F col e u t))
  have hsum : starProj F col e part p t = ∑ u ∈ Finset.univ.filter part, entry u := by
    simp only [starProj, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, entry]
  have vanish (u : Label n) (hu : part u) (hne : (E t).1 ≠ some u) : entry u = 0 := by
    simp [entry, hstar u hu, rowVec, hne]
  have hp : starProj F col e part p t = rowProj F (E p) (E t) := by
    rw [hsum]
    cases h : (E t).1 with
    | none =>
      rw [Finset.sum_eq_zero (fun u hu => vanish u (Finset.mem_filter.mp hu).2 (by simp [h]))]
      simp [rowProj, h]
    | some u =>
      have hu := ht u h
      rw [Finset.sum_eq_single u (fun w hw hwne =>
        vanish w (Finset.mem_filter.mp hw).2 (by simpa [h] using Ne.symm hwne))
        (fun hu' => False.elim (hu' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)))]
      by_cases z : (E p).1 = some u <;>
        simp [entry, hstar u hu, qNormSq_rowVec, rowVec, h, z, rowProj]
  simp [diffMat_adjOf_apply, Matrix.sub_apply, Matrix.smul_apply, hp, Matrix.one_apply]

/-- The star of a label of part `A` is `φ_u` placed in the row `u` of the first register. -/
theorem starVec_eq_rowVec_of_inA {F : Label n → Color → Label n} {e : Label n}
    {col : Label n → Option ℕ} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (u : Label n) (hu : InA col u) :
    starVec F col e u =
      rowVec (Equiv.refl _) u (portVec n u (readAnswers (portAddr n) (adjOf F) (some u))) := by
  have heB : InB col e := ⟨_, (hcol.2.1 e).mpr rfl, by omega⟩
  have hue : u ≠ e := fun h => not_inA_of_inB col heB (h ▸ hu)
  funext ⟨a, b⟩
  by_cases ha : a = some u
  · subst a
    simp only [rowVec, Equiv.refl_apply, ite_true, portVec_adjOf hn ⟨hinv, col, hcol⟩]
    cases b with
    | none =>
      rw [starVec_some_none_of_inA F col e hu]
      by_cases h : u = 0
      · subst u
        simp [Finset.sum_apply, hue]
      · simp [Finset.sum_apply, hue, h]
    | some w => simp [starVec_some_some_of_inA F col e hu, Finset.sum_apply]
  · rw [starVec_eq_zero_of_inA F col e hu _ ha]
    simp [rowVec, ha]

/-- The star of a label of part `B` is `φ_u` placed in the row `u` of the second register. -/
theorem starVec_eq_rowVec_of_inB {F : Label n → Color → Label n} {e : Label n}
    {col : Label n → Option ℕ} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) (u : Label n) (hu : InB col u) :
    starVec F col e u =
      rowVec (regSwap n) u (portVec n u (readAnswers (portAddr n) (adjOf F) (some u))) := by
  have h0A : InA col 0 := ⟨0, (hcol.1 0).mpr rfl, rfl⟩
  have hu0 : u ≠ 0 := fun h => not_inA_of_inB col hu (h ▸ h0A)
  funext ⟨a, b⟩
  by_cases hb : b = some u
  · subst b
    change starVec F col e u (a, some u) =
      if some u = some u then portVec n u (readAnswers (portAddr n) (adjOf F) (some u)) a else 0
    rw [ite_eq_left rfl, portVec_adjOf hn ⟨hinv, col, hcol⟩]
    cases a with
    | none =>
      rw [starVec_none_some_of_inB F col e hu]
      by_cases h : u = e
      · subst u
        simp [Finset.sum_apply, hu0]
      · simp [Finset.sum_apply, hu0, h]
    | some w => simp [starVec_some_some_of_inB F col e hu, Finset.sum_apply]
  · rw [starVec_eq_zero_of_inB F col e hu _ hb]
    simp [rowVec, regSwap, hb]

/-- A neighbor of a label of part `A` is in part `B`. -/
theorem inB_of_mem_nbrSet_of_inA {F : Label n → Color → Label n} {e a b : Label n}
    {col : Label n → Option ℕ} (hcol : IsColumnFn n F 0 e col) (ha : InA col a)
    (hb : b ∈ nbrSet F a) : InB col b := by
  obtain ⟨c, hca, hp⟩ := ha
  rcases col_of_mem_nbrSet hcol (Option.mem_def.mp hca) hb with h | ⟨hpos, h⟩
  · exact ⟨c + 1, h, by omega⟩
  · exact ⟨c - 1, h, by omega⟩

/-- The stars of part `A` vanish off the oriented states. -/
theorem starVec_eq_zero_of_not_oriented {F : Label n → Color → Label n} {e u : Label n}
    {col : Label n → Option ℕ} (hcol : IsColumnFn n F 0 e col) (hu : InA col u) (p : WalkReg n)
    (hp : ¬ Oriented col p) : starVec F col e u p = 0 := by
  rcases p with ⟨a, b⟩
  by_cases ha : a = some u
  · subst a
    cases b with
    | none => exact False.elim (hp (by simpa [Oriented] using hu))
    | some w =>
      have hw : w ∉ nbrSet F u := fun h =>
        hp (by simpa [Oriented] using And.intro hu (inB_of_mem_nbrSet_of_inA hcol hu h))
      simp [starVec_some_some_of_inA F col e hu, hw]
  · exact starVec_eq_zero_of_inA F col e hu _ ha

/-- Conjugating by the shift permutes the entries. -/
theorem swapMat_mul_mul_swapMat_apply (D : Matrix (WalkReg n) (WalkReg n) ℂ) (p t : WalkReg n) :
    (swapMat n * D * swapMat n) p t = D (regSwap n p) (regSwap n t) := by
  have single (M : Matrix (WalkReg n) (WalkReg n) ℂ) (a b : WalkReg n) :
      (M *ᵥ qBasis b) a = M a b := by
    simp [Matrix.mulVec, dotProduct, qBasis_apply, mul_ite]
  rw [← single (swapMat n * D * swapMat n) p t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    swapMat, qPerm_mulVec_apply, qPerm_mulVec_qBasis, single]
  rfl

/-- **The register walk is Belovs's walk on the oriented states**: on a valid instance of
positive height, `U_reg ψ = U ψ` for every `ψ` supported on oriented register states. -/
theorem regWalk_mulVec_of_oriented {F : Label n → Color → Label n} {col : Label n → Option ℕ}
    {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col)
    (ψ : WalkReg n → ℂ) (hψ : ∀ p, ¬ Oriented col p → ψ p = 0) :
    regWalk (adjOf F) *ᵥ ψ = walkU F col e *ᵥ ψ := by
  have hA : diffMat (adjOf F) *ᵥ ψ = reflA F col e *ᵥ ψ := by
    funext p
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : Oriented col t
    · exact congrArg (· * ψ t)
        (diffMat_apply_eq_refl (Equiv.refl _) _ (starVec_eq_rowVec_of_inA hn hinv hcol) p t ht.1)
    · simp [hψ t ht]
  let v := reflA F col e *ᵥ ψ
  have hv (p : WalkReg n) (hp : ¬ Oriented col p) : v p = 0 := by
    simp only [v, reflA, sub_mulVec, one_mulVec, smul_mulVec, starProj_mulVec, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hψ p hp]
    rw [Finset.sum_eq_zero (fun u hu => by
      rw [starVec_eq_zero_of_not_oriented hcol (Finset.mem_filter.mp hu).2 p hp, mul_zero])]
    simp
  conv_lhs => rw [regWalk, ← Matrix.mulVec_mulVec, hA]
  conv_rhs => rw [walkU, ← Matrix.mulVec_mulVec]
  funext p
  apply Finset.sum_congr rfl
  intro t _
  change _ * v t = _ * v t
  by_cases ht : Oriented col t
  · exact congrArg (· * v t) ((swapMat_mul_mul_swapMat_apply (diffMat (adjOf F)) p t).trans
      (diffMat_apply_eq_refl (regSwap n) _ (starVec_eq_rowVec_of_inB hn hinv hcol) p t ht.2))
  · simp [hv t ht]

/-- `|s⟩` is supported on an oriented state. -/
theorem srcVec_eq_zero_of_not_oriented {F : Label n → Color → Label n} {e : Label n}
    {col : Label n → Option ℕ} (hcol : IsColumnFn n F 0 e col) (p : WalkReg n)
    (hp : ¬ Oriented col p) : srcVec n p = 0 := by
  have hs : Oriented col (some 0, none) := by
    simpa [Oriented] using (show InA col 0 from ⟨0, (hcol.1 0).mpr rfl, rfl⟩)
  have hne : p ≠ (some 0, none) := fun h => hp (h ▸ hs)
  simp [srcVec, hne]

/-- The catalyst of UB4 is supported on oriented states. -/
theorem catalyst_eq_zero_of_not_oriented {F : Label n → Color → Label n} {e : Label n}
    {col : Label n → Option ℕ} (hcol : IsColumnFn n F 0 e col) (p : WalkReg n)
    (hp : ¬ Oriented col p) : catalyst F col p = 0 := by
  rcases p with ⟨a, b⟩
  cases a with
  | none => exact catalyst_eq_zero_of_none _ _ (Or.inl rfl)
  | some u =>
    cases b with
    | none => exact catalyst_eq_zero_of_none _ _ (Or.inr rfl)
    | some w =>
      have hno : ¬ (InA col u ∧ w ∈ nbrSet F u) := fun h =>
        hp (by simpa [Oriented] using And.intro h.1 (inB_of_mem_nbrSet_of_inA hcol h.1 h.2))
      simp [catalyst_some_some, hno]

/-- **The transduction for the register walk**: `−U_reg (|s⟩ + v) = (−1)^{n+1} |t⟩ + v` with the
catalyst `v` of UB4. -/
theorem neg_regWalk_mulVec_srcVec_add_catalyst {F : Label n → Color → Label n}
    {col : Label n → Option ℕ} {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    (-regWalk (adjOf F)) *ᵥ (srcVec n + catalyst F col) =
      ((-1 : ℂ) ^ (n + 1)) • tgtVec e + catalyst F col := by
  rw [Matrix.neg_mulVec, regWalk_mulVec_of_oriented hn hinv hcol _ (fun p hp => by
      simp [srcVec_eq_zero_of_not_oriented hcol p hp, catalyst_eq_zero_of_not_oriented hcol p hp]),
    ← Matrix.neg_mulVec, neg_walkU_mulVec_srcVec_add_catalyst hn hinv hcol]

/-- **`−U_reg` transduces `|s⟩` into `(−1)^{n+1} |t⟩`** with the catalyst of UB4, in the sense of
the library's `Transduces`, with privacy `walkPriv`. -/
theorem regWalk_transduces {F : Label n → Color → Label n} {col : Label n → Option ℕ}
    {e : Label n} (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l) (hcol : IsColumnFn n F 0 e col) :
    Transduces walkPriv (-regWalk (adjOf F)) (srcVec n) (((-1 : ℂ) ^ (n + 1)) • tgtVec e)
      (catalyst F col) := by
  refine ⟨?_, ?_, ?_, neg_regWalk_mulVec_srcVec_add_catalyst hn hinv hcol⟩
  · rintro ⟨a, b⟩ ⟨_, hb⟩
    simp [srcVec, hb]
  · rintro ⟨a, b⟩ ⟨ha, _⟩
    simp [tgtVec, ha]
  · rintro ⟨a, b⟩ h
    apply catalyst_eq_zero_of_none
    by_contra! hf
    exact h hf

/-- **A catalyst of squared norm at most `5 (n + 1)`** for `−U_reg`, on every valid instance of
positive height. -/
theorem exists_regWalk_transduces {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) :
    ∃ v : WalkReg n → ℂ,
      Transduces walkPriv (-regWalk (adjOf F)) (srcVec n) (((-1 : ℂ) ^ (n + 1)) • tgtVec e) v ∧
        qNormSq v ≤ 5 * (n + 1) := by
  obtain ⟨hinv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  exact ⟨_, regWalk_transduces hn hinv hcol, qNormSq_catalyst_le hn hinv hcol⟩

/-- **The sign test** `⟨s|U_reg|s⟩ = 1/3`, as for Belovs's walk (`qInner_srcVec_walkU_srcVec`). -/
theorem qInner_srcVec_regWalk_srcVec {F : Label n → Color → Label n} {e : Label n} (hn : 1 ≤ n)
    (hF : IsWeldedTrees n F 0 e) :
    qInner (srcVec n) (regWalk (adjOf F) *ᵥ srcVec n) = 1 / 3 := by
  obtain ⟨hinv, col, hcol⟩ := isWeldedTrees_iff.mp hF
  rw [regWalk_mulVec_of_oriented hn hinv hcol _ (srcVec_eq_zero_of_not_oriented hcol),
    qInner_srcVec_walkU_srcVec hn hinv hcol]

/-! ### The routines -/

/-- **The diffusion with `6` queries**: one routine, fixed before the input, that acts as `D` on
the parked sector for every input (the library's read gadget: read the three ports, reflect,
read them again). -/
theorem exists_diffRoutine (n : ℕ) :
    ∃ R : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n), R.len = 6 ∧
      ∀ (x : Label n × Fin 3 → Option (Label n)) (Φ : WalkReg n → ℂ),
        R.run x *ᵥ readPark Φ = readPark (diffMat x *ᵥ Φ) :=
  exists_readGadget (portAddr n) (diffBlocks n) diffBlocks_mem_unitaryGroup

/-- **One step `−U_reg` of the walk with `12` queries**: one routine, fixed before the input, that
acts as `−U_reg` on the parked sector for every input. -/
theorem exists_walkRoutine (n : ℕ) :
    ∃ R : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n), R.len = 12 ∧
      ∀ (x : Label n × Fin 3 → Option (Label n)) (Φ : WalkReg n → ℂ),
        R.run x *ᵥ readPark Φ = readPark ((-regWalk x) *ᵥ Φ) := by
  obtain ⟨R, hr, hR⟩ := exists_diffRoutine n
  let S : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n) :=
    QRoutine.ofUnitary (readLift (swapMat n))
      (readLift_mem_unitaryGroup (swapMat_mem_unitaryGroup n))
  let N : QRoutine (Label n × Fin 3) (Option (Label n)) (WalkWork n) :=
    QRoutine.ofUnitary (readLift (-swapMat n))
      (readLift_mem_unitaryGroup (neg_mem_unitaryGroup_of_mem (swapMat_mem_unitaryGroup n)))
  refine ⟨((R.comp S).comp R).comp N, by simp [S, N, hr], ?_⟩
  intro x ψ
  simp only [QRoutine.comp_run, S, N, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec, hR,
    readLift_mulVec_readPark, regWalk, Matrix.neg_mulVec]

end QuantumQueryProblems.WeldedTrees.Upper
