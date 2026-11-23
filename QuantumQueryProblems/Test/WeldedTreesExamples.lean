import QuantumQueryProblems.WeldedTrees
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Welded trees: definition checks on small instances

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/WeldedTreesExamples.lean

Small cases that the definitions of [WT26, Sections 2–3] and of the upper bounds must get right, as
the formalization plans ask (`FORMALIZATION_PLAN.md` §7, `UPPER_BOUND_PLAN.md` §5 UB8). Most checks
are at height `n = 2`: labels `0, …, 16` (`M = 2^{2n} = 16`), words of `2n + 1 = 5` bits, structural
vertices `0, …, 13` (the tree `T₁` is `0, …, 6` with root `0`, the tree `T₂` is `7, …, 13` with root
`7`, and both have leaves at heap indices `3, …, 6`), and `ℓ = 0`: the permuted classes are then the
three weld classes and the three classes of parent edges of the leaves of `T₁` (column `n`), and the
fixtures use the identity on the tree classes. Most finite graph, walk and verifier checks are
evaluated by the kernel (`decide +kernel`), so they test the definitions themselves; the mass and
validity examples apply `Dsing_mass` and `isWeldedTrees_of_mass_pos` to the checked fixtures, the
database checks use the database lemmas, and the completion state of `{0 ↦ 1}` is computed
coordinate by coordinate.

* Addresses: a missing color, a label that is not a vertex, and an address above `M` are three
  different cases of the oracle.
* Roots: the entrance is label `0` for every input, the roots have two neighbors, and relabeling
  moves the exit.
* The weld: the identity edge permutation joins each leaf of `T₁` to one leaf of `T₂` by two
  parallel edges, so its weld is not a single cycle and `D_sing` gives it mass `0`; a weld that is
  a single cycle gets positive mass, and its graph is a valid welded trees instance.
* Outputs: colored and label-only walks differ (a wrong color, a parallel edge), and a step must
  move.
* Algorithm 3.9: both branches of the verifier (short and long outputs), accepting and rejecting,
  and loop erasure.
* Databases ([WT26, Section 2]): the update `I[x → y]` evicts a conflicting preimage, the inverse,
  the erasure, the number of completions to a permutation, and normalized completion states.
* Belovs's transduction (upper bound, milestone UB4): the ratios `C_k`, the amplitudes and the
  layer-level identity at small heights, computed exactly; on `cycleInput` (height `2`) and a
  height-`3` instance with proved column functions, catalyst coordinates, the transduction with
  its sign, the catalyst norms `47/16` and `7/2`, and `⟨s|U|s⟩ = 1/3`.
* The walk with adjacency-list queries and exit finding (upper bound, milestone UB5): the sign of
  the reflection block; on the same two instances, the port reads of the diffusion, the vector
  `φ_u`, the verification (accepting the exit, rejecting the entrance), the transduction for the
  register walk with its sign test, and the budgets.
* Pathfinding (upper bound, milestone UB6): the parameters and budgets, the bit words; on the same
  two instances, the left walks and their leaves, the right walks, the marked bits and their count,
  and the splice (a shortest walk for a marked string, the first adjacent stored walk in storage
  order when two are, the empty list otherwise).
* The value oracle (upper bound, milestone UB7): the port decoding `valuePort` from the three
  colored values, on `cycleInput` at the entrance, an inner vertex and a label that is not a vertex,
  and on two explicit rows testing the exclusion of the label itself, deduplication and sorting.
* Valid instances as layered graphs (upper bound, milestone UB3; checks added in UB8): on the same
  two instances, the column and layer sizes and the exit test over all labels; the four
  nonbacktracking walks from each root at height `2`, and a walk that is not shortest.
-/

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees QuantumOracle

namespace WeldedTreesExamples

/-- The input of height `2` with identity label and edge permutations. -/
def idInput : WTInput 2 0 := (⟨1, rfl⟩, fun _ => 1)

/-- The transposition of two leaves of `T₁` in the weld class of color `α` (the identity if one of
them is not in the class). -/
def weldSwap (α : Color) (u v : SVert 2) : Equiv.Perm (Edges 2 0 (.inr α)) :=
  if h : u ∈ edgeSet 2 0 (.inr α) ∧ v ∈ edgeSet 2 0 (.inr α) then
    Equiv.swap ⟨u, h.1⟩ ⟨v, h.2⟩
  else 1

/-- An edge permutation of height `2` whose weld is a single cycle: color `1` permutes the leaves
`3 → 5 → 4 → 3` of its class, color `2` swaps `4` and `6`. -/
def cyclePerm : EdgePerm 2 0
  | .inl _ => 1
  | .inr α =>
      if α = 1 then
        weldSwap α ⟨3, by decide⟩ ⟨4, by decide⟩ * weldSwap α ⟨3, by decide⟩ ⟨5, by decide⟩
      else if α = 2 then weldSwap α ⟨4, by decide⟩ ⟨6, by decide⟩
      else 1

/-- The input with identity label permutation and the single-cycle weld `cyclePerm`. -/
def cycleInput : WTInput 2 0 := (⟨1, rfl⟩, cyclePerm)

/-- The identity edge permutation, with the labels `7` (the root of `T₂`) and `16` exchanged. -/
def relabeled : WTInput 2 0 := (⟨Equiv.swap 7 16, by decide⟩, fun _ => 1)

/-- At `ℓ = 0` there is still a permuted tree class: the parent edges of color `0` in column `n`,
with tails `4` and `5`. -/
example : edgeSet 2 0 (.inl (0, 0)) = {⟨4, by decide⟩, ⟨5, by decide⟩} := by
  decide +kernel

/-! ## Addresses: missing colors, labels that are not vertices, addresses above `M` -/

/-- A label is addressed by its word, and the word with all five bits set has value
`31 > M = 16`: it addresses no label. -/
example : wordLabel? (labelWord (5 : Label 2)) = some 5 ∧
    wordVal (fun _ => true : Word 2) = 31 ∧ wordLabel? (fun _ => true : Word 2) = none :=
  ⟨wordLabel?_labelWord _, by decide +kernel, by decide +kernel⟩

/-- A missing color: color `0` is missing at both roots, an absent edge is a fixed point, and the
oracle answers the word of the root itself. At the exit this is not the zero word. -/
example : nbLabel idInput 0 0 = 0 ∧ nbLabel idInput 7 0 = 7 ∧
    oracleInput idInput (labelWord 7, 0) = labelWord 7 ∧ labelWord (7 : Label 2) ≠ hotZero := by
  decide +kernel

/-- A label that is not a vertex (`14, 15, 16`; there are `14` vertices) is its own neighbor in
every color, so the oracle answers its own word. -/
example : ∀ α : Color, nbLabel idInput 16 α = 16 ∧
    oracleInput idInput (labelWord 16, α) = labelWord 16 := by
  decide +kernel

/-- An address above `M`: the oracle answers the zero word (it acts as the identity there), for
every color. -/
example (w : Word 2) (hw : labelMax 2 < wordVal w) (α : Color) :
    oracleInput idInput (w, α) = hotZero := by
  have h : ¬ wordVal w < labelMax 2 + 1 := by omega
  simp [oracleInput, oracleOf, wordLabel?, h]

/-! ## Roots and labels -/

/-- The entrance has label `0` for every input: label permutations fix `0`. -/
example {n ℓ : ℕ} (σ : WTInput n ℓ) : σ.1.1 0 = 0 := σ.1.2

/-- The exit is the root of `T₂` (label `7` here), and it is never the entrance. -/
example : exitLabel idInput = 7 ∧ ∀ σ : WTInput 2 0, exitLabel σ ≠ 0 :=
  ⟨by decide +kernel, exitLabel_ne_zero (by norm_num)⟩

/-- The roots have two neighbors and an internal vertex three: the neighbor sets of the entrance,
the exit and vertex `1`. -/
example : nbrSet (nbLabel idInput) 0 = {1, 2} ∧ nbrSet (nbLabel idInput) 7 = {8, 9} ∧
    nbrSet (nbLabel idInput) 1 = {0, 3, 4} := by
  decide +kernel

/-- Relabeling by the transposition of `7` and `16` moves the exit to `16`; label `7` is then not
a vertex, and the exit's neighbors are those of the root of `T₂`. -/
example : exitLabel relabeled = 16 ∧ nbLabel relabeled 7 1 = 7 ∧ nbLabel relabeled 16 1 = 8 ∧
    nbLabel relabeled 16 2 = 9 := by
  decide +kernel

/-! ## The weld: parallel edges and conditioning on a single cycle -/

/-- The identity edge permutation joins the leaf `3` of `T₁` to the leaf `10` of `T₂` by two
parallel weld edges (colors `0` and `1`); color `2` is its parent edge. So `3` has only two
neighbors. -/
example : nbLabel idInput 3 0 = 10 ∧ nbLabel idInput 3 1 = 10 ∧ nbLabel idInput 3 2 = 1 ∧
    nbrSet (nbLabel idInput) 3 = {1, 10} := by
  decide +kernel

/-- A weld with parallel edges is not a single cycle. -/
theorem not_isSingleCycle_idInput : ¬ IsSingleCycle idInput.2 := by
  decide +kernel

/-- The weld of `cyclePerm` is a single cycle. -/
theorem isSingleCycle_cycleInput : IsSingleCycle cycleInput.2 := by
  decide +kernel

/-- Conditioning on a single cycle: `D_sing` gives mass `0` to the input with parallel weld
edges. -/
example : (Dsing 2 0).mass idInput = 0 := by
  rw [Dsing_mass le_rfl, ite_eq_right not_isSingleCycle_idInput]

/-- `D_sing` gives positive mass to an input whose weld is a single cycle. -/
theorem mass_cycleInput_pos : 0 < (Dsing 2 0).mass cycleInput := by
  rw [Dsing_mass le_rfl, ite_eq_left isSingleCycle_cycleInput]
  have : 0 < (Finset.univ.filter fun τ : WTInput 2 0 => IsSingleCycle τ.2).card :=
    Finset.card_pos.mpr ⟨cycleInput, by simp [isSingleCycle_cycleInput]⟩
  positivity

/-- So its graph is a valid labelled welded trees graph, with entrance `0` and exit `7`. -/
example : IsWeldedTrees 2 (nbLabel cycleInput) 0 (exitLabel cycleInput) :=
  isWeldedTrees_of_mass_pos le_rfl _ mass_cycleInput_pos

/-! ## Outputs: colored and label-only walks -/

/-- An entrance–exit walk through the parallel edge `3 — 10`: as labels, and with colors. -/
example : IsWalk (nbLabel idInput) 0 [1, 3, 10, 8, 7] 7 ∧
    IsColoredWalk (nbLabel idInput) 0 [(1, 1), (2, 3), (0, 10), (2, 8), (1, 7)] 7 := by
  decide +kernel

/-- Either parallel color works for the step `3 → 10`, but a wrong color elsewhere breaks the
colored walk, while the same labels still form a walk. -/
example : IsColoredWalk (nbLabel idInput) 0 [(1, 1), (2, 3), (1, 10), (2, 8), (1, 7)] 7 ∧
    ¬ IsColoredWalk (nbLabel idInput) 0 [(2, 1), (2, 3), (0, 10), (2, 8), (1, 7)] 7 := by
  decide +kernel

/-- A step must move: following the missing color `0` at the entrance is not a step, and an
output that does not end at the exit is not a walk to it. -/
example : ¬ IsWalk (nbLabel idInput) 0 [0, 1, 3, 10, 8, 7] 7 ∧
    ¬ IsColoredWalk (nbLabel idInput) 0 [(0, 0), (1, 1), (2, 3), (0, 10), (2, 8), (1, 7)] 7 ∧
    ¬ IsWalk (nbLabel idInput) 0 [1, 3, 10] 7 := by
  decide +kernel

/-! ## Algorithm 3.9: both branches of the verifier, and loop erasure -/

/-- Short outputs (`m ≤ 2q + 1`), accepted: every step is answered by the oracle, and the last
label has exactly two neighbors (here `q = 2`, `m = 5`). -/
example : VerAccept (nbLabel idInput) 2 [(1, 1), (2, 3), (0, 10), (2, 8), (1, 7)] := by
  decide +kernel

/-- Short outputs, rejected: at the last label `10` all three colors lead elsewhere (to the two
neighbors `3` and `8`; the test counts colors, not neighbors) (`q = 1`, `m = 3`); and a step that
the oracle does not answer, `0 → 7` with color `1` (which leads to `1`), although the output ends at
the exit, where exactly two colors lead elsewhere (`q = 0`, `m = 1`). -/
example : ¬ VerAccept (nbLabel idInput) 1 [(1, 1), (2, 3), (0, 10)] ∧
    ¬ VerAccept (nbLabel idInput) 0 [(1, 7)] := by
  decide +kernel

/-- Long outputs (`m > 2q + 1`), accepted: no step is checked and only the first `2q + 1` labels
are tested for having a neighbor, so the one-sided test accepts these outputs although they do not
reach the exit; the second has a wrong first step and ends at `16`, which is not a vertex
(`q = 0`, `m = 2`). -/
example : VerAccept (nbLabel idInput) 0 [(1, 1), (2, 3)] ∧
    VerAccept (nbLabel idInput) 0 [(2, 1), (0, 16)] := by
  decide +kernel

/-- Long outputs, rejected: the first label `16` is not a vertex. And outputs that are not
candidates are rejected: a repeated label, or a return to the entrance. -/
example : ¬ VerAccept (nbLabel idInput) 0 [(0, 16), (0, 15)] ∧
    ¬ VerAccept (nbLabel idInput) 5 [(1, 1), (0, 1)] ∧
    ¬ VerAccept (nbLabel idInput) 5 [(1, 1), (1, 0)] := by
  decide +kernel

/-- Loop erasure of label walks from the entrance: a revisited label cuts the loop, and the
entrance clears the path. -/
example : loopEraseL ([1, 3, 1, 4] : List (Label 2)) = [1, 4] ∧
    loopEraseL ([1, 0, 2] : List (Label 2)) = [2] := by
  decide +kernel

/-! ## Databases: partial injections, updates, inverses and completion states -/

/-- The database `{0 ↦ 1}` on `3` points. -/
def db₁ : Database 3 := Database.empty.set 0 1

/-- `{0 ↦ 1}[2 → 1]`: setting `2 ↦ 1` evicts the preimage `0` of `1`. -/
def db₂ : Database 3 := db₁.set 2 1

/-- `db₁` has size `1`. -/
example : db₁.size = 1 := by decide

/-- The update `I[x → y]` keeps the database injective: `2 ↦ 1`, and `0` becomes undefined. -/
example : db₂.lookup 2 = some 1 ∧ db₂.lookup 0 = none := by
  simp [db₂, db₁, PermOracle.lookup_set]

/-- The inverse database: `db₂⁻¹(1) = 2`. -/
example : db₂.inverse.lookup 1 = some 2 := by
  rw [PermOracle.lookup_inverse]
  simp [db₂, db₁, PermOracle.lookup_set]

/-- The erasure `I[x → ⊥]`. -/
example : (db₂.erase 2).lookup 2 = none := by
  simp [PermOracle.lookup_erase]

open scoped Classical in
/-- The empty database on `3` points has `3! = 6` completions to a permutation. -/
example : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
    PermutationExtensions.Extends (Database.empty : Database 3) π).card = 6 := by
  rw [PermOracle.card_completions]
  simp [Nat.factorial]

/-- The completion state of `{0 ↦ 1}`: the two permutations sending `0` to `1` have amplitude
`1/√2 = 1/√((3 − 1)!)`, the other four amplitude `0`. -/
example (π : Equiv.Perm (Fin 3)) :
    ConsistentState.vector db₁ π = if π 0 = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  have he : PermutationExtensions.Extends db₁ π ↔ π 0 = 1 := by
    simp [PermutationExtensions.Extends, db₁, Database.set, Database.empty]
  have hs : db₁.size = 1 := by decide
  rw [ConsistentState.vector_apply, he]
  simp [ConsistentState.amplitude, hs]

/-- Two permutations of `Fin 3` send `0` to `1`. -/
example : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => π 0 = 1).card = 2 := by
  decide +kernel

/-- Completion states `|T_I⟩` are unit vectors: the amplitude `1/√((s − |I|)!)` normalizes the
uniform superposition over the completions. -/
example (I : Database 3) : ‖ConsistentState.vector I‖ = 1 ∧
    ((3 - I.size).factorial : ℝ) * ConsistentState.amplitude I ^ 2 = 1 :=
  ⟨ConsistentState.vector_norm I, ConsistentState.factorial_mul_amplitude_sq I⟩

/-! ## Upper bound: Belovs's transduction (milestone UB4)

The layer coefficients of `Upper/Transduction.lean` at heights `1`, `2` and `3`, and the
transduction on valid instances of heights `2` (`cycleInput`, with the column function
`cycleCol`) and `3` (`h3F`, with `h3Col`). Height `1` has no valid instance (`Label 1` has `5`
elements, the columns need `6`), so it checks only the layer-level identity. The amplitudes per
unit weight are all `±2^{−j}`, so the checks are exact rational arithmetic. -/

section Transduction

open Upper Matrix

/-- The ratios `C_0, …, C_{2n+2}` at heights `1`, `2`, `3` (the table of plan §3.2, and
`C_{2n+2} = 1`). -/
example : (List.range 5).map (ratioC 1) = [1, 2, 1, 1 / 2, 1] ∧
    (List.range 7).map (ratioC 2) = [1, 2, 1, 2, 4, 2, 1] ∧
    (List.range 9).map (ratioC 3) = [1, 2, 1, 2, 1, 1 / 2, 1, 1 / 2, 1] := by
  norm_num [List.range_succ, ratioC, layerWeight, exitWeight]

/-- The amplitudes per unit weight on layers `0, …, 2n + 2` at heights `1` and `2`. The first is
the coefficient `1` of `|s⟩`, the last the coefficient `(−1)^{n+1}` of `|t⟩` over
`√W_{2n+2}` (`W_4 = 1` at height `1`, `W_6 = 4` at height `2`). -/
example : (List.range 5).map (amp2 1) = [1, 1, -1 / 2, -1 / 2, 1] ∧
    (List.range 5).map (amp3 1) = [1, -1 / 2, -1 / 2, 1, 1] ∧
    (List.range 7).map (amp2 2) = [1, 1, -1 / 2, -1 / 2, 1, 1, -1 / 2] ∧
    (List.range 7).map (amp3 2) = [1, -1 / 2, -1 / 2, 1 / 4, 1 / 4, -1 / 2, -1 / 2] := by
  norm_num [List.range_succ, amp2, amp3, ratioC, layerWeight, exitWeight]

/-- The layer-level identity at height `1`, on every column: at even columns (part `A`) the
amplitudes of `v₂` on the two layers agree and `v₃` sums to zero, at odd columns (part `B`) the
reverse. -/
example : ∀ c ≤ 3,
    (c % 2 = 0 → amp2 1 c = amp2 1 (c + 1) ∧
      extDown 1 c * edgeWeight 1 c * amp3 1 c +
        extUp 1 c * edgeWeight 1 (c + 1) * amp3 1 (c + 1) = 0) ∧
    (c % 2 = 1 → extDown 1 c * edgeWeight 1 c * amp2 1 c +
        extUp 1 c * edgeWeight 1 (c + 1) * amp2 1 (c + 1) = 0 ∧
      amp3 1 c = amp3 1 (c + 1)) := by
  intro c hc
  interval_cases c <;>
    norm_num [extDown, extUp, edgeWeight, upDeg, downDeg, amp2, amp3, ratioC, layerWeight,
      exitWeight]

/-- The layer-level identity at height `2`, on every column. -/
example : ∀ c ≤ 5,
    (c % 2 = 0 → amp2 2 c = amp2 2 (c + 1) ∧
      extDown 2 c * edgeWeight 2 c * amp3 2 c +
        extUp 2 c * edgeWeight 2 (c + 1) * amp3 2 (c + 1) = 0) ∧
    (c % 2 = 1 → extDown 2 c * edgeWeight 2 c * amp2 2 c +
        extUp 2 c * edgeWeight 2 (c + 1) * amp2 2 (c + 1) = 0 ∧
      amp3 2 c = amp3 2 (c + 1)) := by
  intro c hc
  interval_cases c <;>
    norm_num [extDown, extUp, edgeWeight, upDeg, downDeg, amp2, amp3, ratioC, layerWeight,
      exitWeight]

theorem layerSum_one :
    (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 3, layerWeight 1 k * (amp2 1 k + amp3 1 k) ^ 2 = 5 / 4 := by
  norm_num [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, amp2, amp3, ratioC,
    layerWeight, exitWeight]

theorem layerSum_two :
    (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 5, layerWeight 2 k * (amp2 2 k + amp3 2 k) ^ 2 = 47 / 16 := by
  norm_num [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide, amp2, amp3, ratioC,
    layerWeight, exitWeight]

theorem layerSum_three :
    (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 7, layerWeight 3 k * (amp2 3 k + amp3 3 k) ^ 2 = 7 / 2 := by
  norm_num [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide, amp2, amp3,
    ratioC, layerWeight, exitWeight]

/-- The catalyst norms `‖v‖²` at heights `1`, `2`, `3` from the layer formula of
`qNormSq_catalyst`: `5/4`, `47/16` and `7/2` (the values `1.25`, `2.94`, `3.50` of plan §3.2),
below `5(n + 1)`. -/
example : (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 3, layerWeight 1 k * (amp2 1 k + amp3 1 k) ^ 2 = 5 / 4 ∧
    (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 5, layerWeight 2 k * (amp2 2 k + amp3 2 k) ^ 2 = 47 / 16 ∧
    (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 7, layerWeight 3 k * (amp2 3 k + amp3 3 k) ^ 2 = 7 / 2 :=
  ⟨layerSum_one, layerSum_two, layerSum_three⟩

/-- Statements about every column of a column function with values in `Fin m`, by cases on the
label (the kernel decides the cases). -/
theorem forall_col_map_val {L : Type} {m : ℕ} {a : L → Option (Fin m)} {P : L → ℕ → Prop}
    (h : ∀ u (d : Fin m), a u = some d → P u d.val) :
    ∀ u c, (a u).map Fin.val = some c → P u c := by
  intro u c hc
  cases hd : a u with
  | none => simp [hd] at hc
  | some d =>
    have he : d.val = c := by simpa [hd] using hc
    subst he
    exact h u d hd

/-! ### Height `2`: `cycleInput` -/

/-- The columns of `cycleInput` (entrance `0`, exit `7`): `0`; `1, 2`; `3, …, 6`; `10, …, 13`;
`8, 9`; `7`. The labels `14, 15, 16` are not vertices. -/
def cycleAddr (u : Label 2) : Option (Fin 6) :=
  if u = 0 then some 0 else if u ≤ 2 then some 1 else if u ≤ 6 then some 2
  else if u = 7 then some 5 else if u ≤ 9 then some 4 else if u ≤ 13 then some 3 else none

/-- The column function of `cycleInput`. -/
def cycleCol (u : Label 2) : Option ℕ := (cycleAddr u).map Fin.val

/-- The weld of `cycleInput` between columns `2` and `3`, in cycle order. -/
def cycleWeldSeq (i : Fin 8) : Label 2 := ![3, 10, 4, 13, 6, 11, 5, 12] i

/-- `cycleCol` is a column function of `cycleInput`. -/
theorem isColumnFn_cycleCol : IsColumnFn 2 (nbLabel cycleInput) 0 7 cycleCol := by
  refine ⟨by decide +kernel, by decide +kernel,
    forall_col_map_val (P := fun _ c => c ≤ 2 * 2 + 1) (by decide +kernel),
    by decide +kernel, ?_,
    forall_col_map_val (P := fun u c =>
      (Finset.univ.filter fun α => nbLabel cycleInput u α ≠ u ∧
        cycleCol (nbLabel cycleInput u α) = some (c + 1)).card = upDeg 2 c ∧
      (Finset.univ.filter fun α => nbLabel cycleInput u α ≠ u ∧
        ∃ c', cycleCol (nbLabel cycleInput u α) = some c' ∧ c' + 1 = c).card = downDeg 2 c)
      (by decide +kernel), ?_⟩
  · intro u c α hu
    exact forall_col_map_val (P := fun u c => ∀ α : Color, nbLabel cycleInput u α ≠ u →
      cycleCol (nbLabel cycleInput u α) = some (c + 1) ∨
        ∃ c', cycleCol (nbLabel cycleInput u α) = some c' ∧ c' + 1 = c)
      (by decide +kernel) u c hu α
  · let G : SimpleGraph (Label 2) := SimpleGraph.fromRel fun a b =>
      cycleCol a = some 2 ∧ cycleCol b = some (2 + 1) ∧ ∃ α, nbLabel cycleInput a α = b
    have adj : ∀ i : Fin 7, G.Adj (cycleWeldSeq i.castSucc) (cycleWeldSeq i.succ) := by
      simp only [G, SimpleGraph.fromRel_adj]
      decide +kernel
    have reach (k : Fin 8) : G.Reachable (cycleWeldSeq 0) (cycleWeldSeq k) := by
      induction k using Fin.induction with
      | zero => exact .rfl
      | succ i ih => exact ih.trans (adj i).reachable
    have covers : ∀ u : Label 2, (cycleCol u = some 2 ∨ cycleCol u = some (2 + 1)) →
        ∃ k, cycleWeldSeq k = u := by
      decide +kernel
    intro u v hu hv
    obtain ⟨i, rfl⟩ := covers u hu
    obtain ⟨j, rfl⟩ := covers v hv
    exact (reach i).symm.trans (reach j)

/-- The involutions of `cycleInput`. -/
theorem cycleInput_inv : ∀ l α, nbLabel cycleInput (nbLabel cycleInput l α) α = l :=
  (isWeldedTrees_of_mass_pos le_rfl _ mass_cycleInput_pos).1

/-- The catalyst on seven register states of `cycleInput`. The edges `0 — 1` (layer `1`),
`3 — 10` (layer `3`) and `8 — 7` (layer `5`), from a lower to a higher column, and `3 — 1`
(layer `2`, from column `2` down to column `1`), each oriented from its even column, carry
`(amp2 + amp3)/2 = 1/4, −1/8, 1/4, −1/2`. The reversed pairs `(1, 0)` and `(1, 3)` start in an odd
column, and `(3, 2)` joins columns `2` and `1` but is not an edge: all three are `0`. -/
example : catalyst (nbLabel cycleInput) cycleCol (some 0, some 1) = 1 / 4 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 3, some 10) = -1 / 8 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 8, some 7) = 1 / 4 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 3, some 1) = -1 / 2 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 1, some 0) = 0 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 1, some 3) = 0 ∧
    catalyst (nbLabel cycleInput) cycleCol (some 3, some 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [catalyst_some_some, ite_eq_left (by decide +kernel),
      show edgeLayer cycleCol 0 1 = 1 by decide +kernel]
    norm_num [amp2, amp3, ratioC, layerWeight, exitWeight]
  · rw [catalyst_some_some, ite_eq_left (by decide +kernel),
      show edgeLayer cycleCol 3 10 = 3 by decide +kernel]
    norm_num [amp2, amp3, ratioC, layerWeight, exitWeight]
  · rw [catalyst_some_some, ite_eq_left (by decide +kernel),
      show edgeLayer cycleCol 8 7 = 5 by decide +kernel]
    norm_num [amp2, amp3, ratioC, layerWeight, exitWeight]
  · rw [catalyst_some_some, ite_eq_left (by decide +kernel),
      show edgeLayer cycleCol 3 1 = 2 by decide +kernel]
    norm_num [amp2, amp3, ratioC, layerWeight, exitWeight]
  · rw [catalyst_some_some, ite_eq_right (by decide +kernel)]
  · rw [catalyst_some_some, ite_eq_right (by decide +kernel)]
  · rw [catalyst_some_some, ite_eq_right (by decide +kernel)]

/-- The transduction at height `2` (even, so the sign is `(−1)^3 = −1`):
`−U (|s⟩ + v) = −|t⟩ + v`. -/
example : (-walkU (nbLabel cycleInput) cycleCol 7) *ᵥ
      (srcVec 2 + catalyst (nbLabel cycleInput) cycleCol) =
    -tgtVec 7 + catalyst (nbLabel cycleInput) cycleCol := by
  rw [neg_walkU_mulVec_srcVec_add_catalyst (by norm_num) cycleInput_inv isColumnFn_cycleCol]
  norm_num

/-- The catalyst norm at height `2`, `‖v‖² = 47/16`, and the sign test `⟨s|U|s⟩ = 1/3`. -/
example : qNormSq (catalyst (nbLabel cycleInput) cycleCol) = 47 / 16 ∧
    qInner (srcVec 2) (walkU (nbLabel cycleInput) cycleCol 7 *ᵥ srcVec 2) = 1 / 3 :=
  ⟨(qNormSq_catalyst (by norm_num) cycleInput_inv isColumnFn_cycleCol).trans layerSum_two,
    qInner_srcVec_walkU_srcVec (by norm_num) cycleInput_inv isColumnFn_cycleCol⟩

/-! ### Height `3`

A valid instance of height `3`, from the probes of the UB3 statement review: two heaps of `15`
structural vertices (`0, …, 14` and `15, …, 29`) whose leaves are joined by one alternating cycle,
relabelled by `i ↦ 17 i mod 65` (so the entrance is `0` and the exit `17 · 15 mod 65 = 60`). -/

/-- The label of structural vertex `i`. -/
def h3Label (i : ℕ) : Label 3 := ⟨17 * i % 65, Nat.mod_lt _ (by decide)⟩

/-- The structural vertex of a label (`23 = 17⁻¹ mod 65`). -/
def h3Raw (v : Label 3) : ℕ := 23 * v.val % 65

/-- The colored neighbors of the structural vertices `0, …, 29`. -/
def h3Rows : Array (Array ℕ) := #[
  #[1, 0, 2], #[0, 3, 4], #[6, 5, 0], #[7, 1, 8], #[9, 10, 1], #[11, 2, 12], #[2, 13, 14],
  #[3, 23, 22], #[23, 24, 3], #[4, 25, 24], #[25, 4, 26], #[5, 26, 27], #[27, 28, 5],
  #[29, 6, 28], #[22, 29, 6], #[17, 15, 16], #[18, 19, 15], #[15, 21, 20], #[16, 22, 23],
  #[24, 16, 25], #[26, 27, 17], #[28, 17, 29], #[14, 18, 7], #[8, 7, 18], #[19, 8, 9],
  #[10, 9, 19], #[20, 11, 10], #[12, 20, 11], #[21, 12, 13], #[13, 14, 21]]

/-- The neighbor function of the height-`3` instance (a label that is not a vertex is fixed). -/
def h3F (u : Label 3) (a : Color) : Label 3 :=
  h3Label (((h3Rows[h3Raw u]?).getD #[])[a.val]?.getD (h3Raw u))

/-- The columns of the height-`3` instance, by structural vertex. -/
def h3Addr (u : Label 3) : Option (Fin 8) :=
  let v := h3Raw u
  if v < 1 then some 0 else if v < 3 then some 1 else if v < 7 then some 2
  else if v < 15 then some 3 else if v < 16 then some 7 else if v < 18 then some 6
  else if v < 22 then some 5 else if v < 30 then some 4 else none

/-- The column function of the height-`3` instance. -/
def h3Col (u : Label 3) : Option ℕ := (h3Addr u).map Fin.val

/-- The weld of the height-`3` instance between columns `3` and `4`, in cycle order. -/
def h3WeldSeq (i : Fin 16) : Label 3 :=
  h3Label (if i.val % 2 = 0 then 7 + i.val / 2 else 22 + (i.val / 2 + 1) % 8)

/-- The involutions of the height-`3` instance. -/
theorem h3F_inv : ∀ l α, h3F (h3F l α) α = l := by
  decide +kernel

/-- `h3Col` is a column function of the height-`3` instance, with exit `60`. -/
theorem isColumnFn_h3Col : IsColumnFn 3 h3F 0 60 h3Col := by
  refine ⟨by decide +kernel, by decide +kernel,
    forall_col_map_val (P := fun _ c => c ≤ 2 * 3 + 1) (by decide +kernel),
    by decide +kernel, ?_,
    forall_col_map_val (P := fun u c =>
      (Finset.univ.filter fun α => h3F u α ≠ u ∧ h3Col (h3F u α) = some (c + 1)).card =
        upDeg 3 c ∧
      (Finset.univ.filter fun α => h3F u α ≠ u ∧
        ∃ c', h3Col (h3F u α) = some c' ∧ c' + 1 = c).card = downDeg 3 c)
      (by decide +kernel), ?_⟩
  · intro u c α hu
    exact forall_col_map_val (P := fun u c => ∀ α : Color, h3F u α ≠ u →
      h3Col (h3F u α) = some (c + 1) ∨ ∃ c', h3Col (h3F u α) = some c' ∧ c' + 1 = c)
      (by decide +kernel) u c hu α
  · let G : SimpleGraph (Label 3) := SimpleGraph.fromRel fun a b =>
      h3Col a = some 3 ∧ h3Col b = some (3 + 1) ∧ ∃ α, h3F a α = b
    have adj : ∀ i : Fin 15, G.Adj (h3WeldSeq i.castSucc) (h3WeldSeq i.succ) := by
      simp only [G, SimpleGraph.fromRel_adj]
      decide +kernel
    have reach (k : Fin 16) : G.Reachable (h3WeldSeq 0) (h3WeldSeq k) := by
      induction k using Fin.induction with
      | zero => exact .rfl
      | succ i ih => exact ih.trans (adj i).reachable
    have covers : ∀ u : Label 3, (h3Col u = some 3 ∨ h3Col u = some (3 + 1)) →
        ∃ k, h3WeldSeq k = u := by
      decide +kernel
    intro u v hu hv
    obtain ⟨i, rfl⟩ := covers u hu
    obtain ⟨j, rfl⟩ := covers v hv
    exact (reach i).symm.trans (reach j)

/-- So the height-`3` instance is valid. -/
example : IsWeldedTrees 3 h3F 0 60 := ⟨h3F_inv, h3Col, isColumnFn_h3Col⟩

/-- The transduction at height `3` (odd, so the sign is `(−1)^4 = 1`): `−U (|s⟩ + v) = |t⟩ + v`;
the catalyst norm `‖v‖² = 7/2`; and the sign test `⟨s|U|s⟩ = 1/3`. -/
example : (-walkU h3F h3Col 60) *ᵥ (srcVec 3 + catalyst h3F h3Col) =
      tgtVec 60 + catalyst h3F h3Col ∧
    qNormSq (catalyst h3F h3Col) = 7 / 2 ∧
    qInner (srcVec 3) (walkU h3F h3Col 60 *ᵥ srcVec 3) = 1 / 3 := by
  refine ⟨?_, (qNormSq_catalyst (by norm_num) h3F_inv isColumnFn_h3Col).trans layerSum_three,
    qInner_srcVec_walkU_srcVec (by norm_num) h3F_inv isColumnFn_h3Col⟩
  rw [neg_walkU_mulVec_srcVec_add_catalyst (by norm_num) h3F_inv isColumnFn_h3Col]
  norm_num

end Transduction

/-! ## Upper bound: the walk with adjacency-list queries, and exit finding (milestone UB5)

The register walk `U_reg = Sw D Sw D` of `Upper/Walk.lean` on the two valid instances of the UB4
section, built from the adjacency list `adjOf F`: the reflection block and its sign, the port
reads of the diffusion, the vector `φ_u` they give, the verification of exit finding, the
transduction for `−U_reg` with its sign test, and the budgets of `Upper/Exit.lean`. -/

section Walk

open Upper Matrix

/-- The reflection block negates `φ` and fixes its orthogonal complement: for `φ = |0⟩ + |1⟩` on
two states it is `[[0, −1], [−1, 0]]` (Mathlib's `2P − I` would be its negative), and for `φ = 0`
it is the identity. -/
example : diffBlock (fun _ : Fin 2 => (1 : ℂ)) = !![0, -1; -1, 0] ∧
    diffBlock (0 : Fin 2 → ℂ) = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diffBlock, qNormSq, Fin.sum_univ_two, Matrix.one_apply, vecMulVec_apply]
  · simp [diffBlock]

/-- The neighbor sets at the labels of the tests below. The kernel evaluates them; the ports then
follow by sorting (`adjOf` sorts the neighbor set, which the kernel does not evaluate). -/
theorem walk_nbrSets : nbrSet (nbLabel cycleInput) 0 = {1, 2} ∧
    nbrSet (nbLabel cycleInput) 7 = {8, 9} ∧ nbrSet (nbLabel cycleInput) 3 = {1, 10, 12} ∧
    nbrSet (nbLabel cycleInput) 16 = ∅ ∧ nbrSet h3F 60 = {12, 29} ∧ nbrSet h3F 0 = {17, 34} := by
  decide +kernel

/-- The port reads of the diffusion on `cycleInput`: the entrance `0` (neighbors `1`, `2`), the
exit `7` (neighbors `8`, `9`), the column-`2` vertex `3` (neighbors `1`, `10`, `12`), the label
`16`, which is not a vertex (three empty ports), and the register `⊥`, which reads nothing. -/
example : readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 0) =
      ![some (some 1), some (some 2), some none] ∧
    readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7) =
      ![some (some 8), some (some 9), some none] ∧
    readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 3) =
      ![some (some 1), some (some 10), some (some 12)] ∧
    readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 16) =
      ![some none, some none, some none] ∧
    readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) none = blankScratch := by
  obtain ⟨h0, h7, h3, h16, -, -⟩ := walk_nbrSets
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [readAnswers, portAddr, adjOf, blankScratch, h0, h7, h3, h16, Finset.sort_insert,
      Finset.sort_singleton]

/-- The vector `φ_u` from these reads: at the exit `7` its neighbor `8` has weight `1`, the
non-neighbor `1` weight `0`, and `|⊥⟩` weight `√W_6 = 2` (height `2` is even); at the entrance
`0`, `|⊥⟩` has weight `1`; at the inner vertex `3` its neighbor `12` has weight `1` and `|⊥⟩`
weight `0`. -/
example : portVec 2 7 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7)) (some 8) =
      1 ∧
    portVec 2 7 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7)) (some 1) = 0 ∧
    portVec 2 7 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7)) none = 2 ∧
    portVec 2 0 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 0)) none = 1 ∧
    portVec 2 3 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 3)) (some 12) = 1 ∧
    portVec 2 3 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 3)) none = 0 := by
  obtain ⟨_, h7, h3, _, _, _⟩ := walk_nbrSets
  have a7 : readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7) =
      ![some (some 8), some (some 9), some none] := by
    funext j
    fin_cases j <;> simp [readAnswers, portAddr, adjOf, h7, Finset.sort_insert]
  have a3 : readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 3) =
      ![some (some 1), some (some 10), some (some 12)] := by
    funext j
    fin_cases j <;> simp [readAnswers, portAddr, adjOf, h3, Finset.sort_insert]
  rw [a7, a3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [portVec, Nat.cast_eq_one]
    decide +kernel
  · simp only [portVec, Nat.cast_eq_zero]
    decide +kernel
  · norm_num [portVec, ExitPorts, exitWeight, labelMax]
  · simp [portVec]
  · simp only [portVec, Nat.cast_eq_one]
    decide +kernel
  · norm_num [portVec, ExitPorts, labelMax]

/-- The verification of exit finding accepts the exit and rejects the entrance (which also has
two neighbors), an inner vertex and a label that is not a vertex: on `cycleInput` (exit `7`) and
on the height-`3` instance (exit `60`, entrance neighbors `17`, `34`). -/
example : exitCheck 7 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 7)) = some 7 ∧
    exitCheck 0 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 0)) = none ∧
    exitCheck 3 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 3)) = none ∧
    exitCheck 16 (readAnswers (portAddr 2) (adjOf (nbLabel cycleInput)) (some 16)) = none ∧
    exitCheck 60 (readAnswers (portAddr 3) (adjOf h3F) (some 60)) = some 60 ∧
    exitCheck 0 (readAnswers (portAddr 3) (adjOf h3F) (some 0)) = none := by
  obtain ⟨h0, h7, h3, h16, h60, h0'⟩ := walk_nbrSets
  simp [exitCheck, ExitPorts, readAnswers, portAddr, adjOf, h0, h7, h3, h16, h60, h0',
    Finset.sort_insert, Finset.sort_singleton]

/-- The transduction for the register walk at height `2` (sign `−1`), `−U_reg (|s⟩ + v) =
−|t⟩ + v`, and the sign test `⟨s|U_reg|s⟩ = 1/3`. -/
example : (-regWalk (adjOf (nbLabel cycleInput))) *ᵥ
      (srcVec 2 + catalyst (nbLabel cycleInput) cycleCol) =
      -tgtVec 7 + catalyst (nbLabel cycleInput) cycleCol ∧
    qInner (srcVec 2) (regWalk (adjOf (nbLabel cycleInput)) *ᵥ srcVec 2) = 1 / 3 := by
  refine ⟨?_, qInner_srcVec_regWalk_srcVec (by norm_num)
    ⟨cycleInput_inv, cycleCol, isColumnFn_cycleCol⟩⟩
  rw [neg_regWalk_mulVec_srcVec_add_catalyst (by norm_num) cycleInput_inv isColumnFn_cycleCol]
  norm_num

/-- The transduction for the register walk at height `3` (sign `+1`), `−U_reg (|s⟩ + v) =
|t⟩ + v`, and the sign test `⟨s|U_reg|s⟩ = 1/3`. -/
example : (-regWalk (adjOf h3F)) *ᵥ (srcVec 3 + catalyst h3F h3Col) =
      tgtVec 60 + catalyst h3F h3Col ∧
    qInner (srcVec 3) (regWalk (adjOf h3F) *ᵥ srcVec 3) = 1 / 3 := by
  refine ⟨?_, qInner_srcVec_regWalk_srcVec (by norm_num) ⟨h3F_inv, h3Col, isColumnFn_h3Col⟩⟩
  rw [neg_regWalk_mulVec_srcVec_add_catalyst (by norm_num) h3F_inv isColumnFn_h3Col]
  norm_num

/-- The budgets of exit finding at heights `2` and `3`: clocks of `960` and `1280` values,
`23 046` and `30 726` queries, below the headline counts `30 000` and `40 000`. -/
example : clockSize 2 = 960 ∧ exitBudget 2 = 23046 ∧ exitBudget 2 ≤ 10 ^ 4 * (2 + 1) ∧
    clockSize 3 = 1280 ∧ exitBudget 3 = 30726 ∧ exitBudget 3 ≤ 10 ^ 4 * (3 + 1) := by
  decide

end Walk

/-! ## Upper bound: pathfinding (milestone UB6)

The stages of `Upper/Collision.lean` on the two valid instances: the parameters and budgets, the
bit words, the left walks and their leaves, the right leaves, the marked bits and their count, and
the splice, which outputs a shortest walk for a marked string and the empty list otherwise. -/

section Pathfinding

open Upper

/-- **Parameters and budgets**: `a = ⌈n/3⌉` and `b = ⌈(n − a)/2⌉` at heights `0, 2, 3, 16`, and the
pathfinding budgets `7785`, `23 643` (the plan's value) and `31 524` at heights `0, 2, 3`. -/
example : leftBits 0 = 0 ∧ searchBits 0 = 0 ∧ pathBudget 0 = 7785 ∧
    leftBits 2 = 1 ∧ searchBits 2 = 1 ∧ pathBudget 2 = 23643 ∧
    leftBits 3 = 1 ∧ searchBits 3 = 1 ∧ pathBudget 3 = 31524 ∧
    leftBits 16 = 6 ∧ searchBits 16 = 5 := by
  decide

/-- **Bit words**, least significant bit first: `6 = 0·1 + 1·2 + 1·4`, and the left words are the
`a` bits of `b` followed by zeros. -/
example : bitsOf 3 6 = [false, true, true] ∧ leftWord 2 ⟨0, by decide⟩ = [false, false] ∧
    leftWord 2 ⟨1, by decide⟩ = [true, false] ∧
    leftWord 3 ⟨1, by decide⟩ = [true, false, false] := by
  decide

/-- The candidates of the nonbacktracking steps on `cycleInput` used below (a neighbor set with the
previous label erased). The kernel evaluates them; the steps then follow by sorting. -/
theorem path_erases : (nbrSet (nbLabel cycleInput) 0).erase 0 = {1, 2} ∧
    (nbrSet (nbLabel cycleInput) 1).erase 0 = {3, 4} ∧
    (nbrSet (nbLabel cycleInput) 2).erase 0 = {5, 6} ∧
    (nbrSet (nbLabel cycleInput) 7).erase 7 = {8, 9} ∧
    (nbrSet (nbLabel cycleInput) 8).erase 7 = {10, 11} ∧
    (nbrSet (nbLabel cycleInput) 9).erase 7 = {12, 13} := by
  decide +kernel

/-- **Stage 1 at height `2`** (`a = 1`): the left words `[false, false]` and `[true, false]` give
the walks `0 → 1 → 3` and `0 → 2 → 5` (the smallest and second smallest neighbor at the entrance,
then the smallest new neighbor). -/
theorem cycle_leftWalks : (leftWalks (nbLabel cycleInput) ⟨0, by decide⟩).toList = [1, 3] ∧
    (leftWalks (nbLabel cycleInput) ⟨1, by decide⟩).toList = [2, 5] := by
  obtain ⟨h0, h1, h2, -, -, -⟩ := path_erases
  have w0 : leftWord 2 ⟨0, by decide⟩ = [false, false] := by decide
  have w1 : leftWord 2 ⟨1, by decide⟩ = [true, false] := by decide
  refine ⟨?_, ?_⟩
  · change nbWalk _ 0 (leftWord 2 ⟨0, by decide⟩) = _
    rw [w0]
    simp [nbWalk, nbWalkFrom, nbStep, h0, h1, Finset.sort_insert, Finset.sort_singleton]
  · change nbWalk _ 0 (leftWord 2 ⟨1, by decide⟩) = _
    rw [w1]
    simp [nbWalk, nbWalkFrom, nbStep, h0, h2, Finset.sort_insert, Finset.sort_singleton]

/-- The stored leaves at height `2` are `3` and `5`, two labels of column `2`. -/
theorem cycle_walkLeaves : walkLeaves (leftWalks (nbLabel cycleInput)) = ![3, 5] := by
  obtain ⟨h0, h1⟩ := cycle_leftWalks
  funext b
  fin_cases b
  · simp only [walkLeaves]; rw [h0]; rfl
  · simp only [walkLeaves]; rw [h1]; rfl

/-- The ends of the right walks from the exit `7` along the `2` bits of `r = 0, 1, 2, 3` (least
significant first): the four leaves `10, 12, 11, 13` of column `3`. -/
theorem cycle_rightEnds : nbEnd (nbLabel cycleInput) 7 (bitsOf 2 0) = 10 ∧
    nbEnd (nbLabel cycleInput) 7 (bitsOf 2 1) = 12 ∧
    nbEnd (nbLabel cycleInput) 7 (bitsOf 2 2) = 11 ∧
    nbEnd (nbLabel cycleInput) 7 (bitsOf 2 3) = 13 := by
  obtain ⟨-, -, -, h7, h8, h9⟩ := path_erases
  have b0 : bitsOf 2 0 = [false, false] := by decide
  have b1 : bitsOf 2 1 = [true, false] := by decide
  have b2 : bitsOf 2 2 = [false, true] := by decide
  have b3 : bitsOf 2 3 = [true, true] := by decide
  rw [b0, b1, b2, b3]
  simp [nbEnd, nbPair, nbStep, h7, h8, h9, Finset.sort_insert, Finset.sort_singleton]

/-- **The marked bits at height `2`**: the right leaves `10` (neighbors `3, 4, 8`), `12` (`3, 5, 9`)
and `11` (`5, 6, 8`) are joined to a stored leaf, `13` (`4, 6, 9`) is not. -/
theorem cycle_marked :
    markedBit (nbLabel cycleInput) 7 (walkLeaves (leftWalks (nbLabel cycleInput))) =
      ![true, true, true, false] := by
  obtain ⟨e0, e1, e2, e3⟩ := cycle_rightEnds
  have key (r : Fin (2 ^ 2)) :
      markedBit (nbLabel cycleInput) 7 (walkLeaves (leftWalks (nbLabel cycleInput))) r =
        decide (∃ b : Fin 2, (![3, 5] : Fin 2 → Label 2) b ∈
          nbrSet (nbLabel cycleInput) (nbEnd (nbLabel cycleInput) 7 (bitsOf 2 r))) := by
    unfold markedBit
    rw [cycle_walkLeaves]
    exact rfl
  funext r
  fin_cases r
  · rw [key]; erw [e0]; decide +kernel
  · rw [key]; erw [e1]; decide +kernel
  · rw [key]; erw [e2]; decide +kernel
  · rw [key]; erw [e3]; decide +kernel

/-- Three strings are marked at height `2`, at least `2^a = 2` (`le_markedCount`). -/
example : markedCount (markedBit (nbLabel cycleInput) 7
    (walkLeaves (leftWalks (nbLabel cycleInput)))) = 3 := by
  rw [cycle_marked]
  decide

/-- The right walks from `7` along the bits of `0` and `1`. -/
theorem cycle_rightWalks : nbWalk (nbLabel cycleInput) 7 (bitsOf 2 0) = [8, 10] ∧
    nbWalk (nbLabel cycleInput) 7 (bitsOf 2 1) = [9, 12] := by
  obtain ⟨-, -, -, h7, h8, h9⟩ := path_erases
  have b0 : bitsOf 2 0 = [false, false] := by decide
  have b1 : bitsOf 2 1 = [true, false] := by decide
  rw [b0, b1]
  simp [nbWalk, nbWalkFrom, nbStep, h7, h8, h9, Finset.sort_insert, Finset.sort_singleton]

/-- **Stage 3 at height `2`.** For `r = 0` the leaf `10` is joined to the stored leaf `3`: the
output is the left walk `1, 3`, then `10, 8` and the exit, a shortest walk (`2n + 1 = 5` labels).
For `r = 1` the leaf `12` is joined to both stored leaves, and the first stored walk is used. The
unmarked `r = 3` and the outcome `none` give the empty list. -/
example : spliceOut (nbLabel cycleInput) 7 (leftWalks (nbLabel cycleInput)) (some ⟨0, by decide⟩) =
      [1, 3, 10, 8, 7] ∧
    spliceOut (nbLabel cycleInput) 7 (leftWalks (nbLabel cycleInput)) (some ⟨1, by decide⟩) =
      [1, 3, 12, 9, 7] ∧
    spliceOut (nbLabel cycleInput) 7 (leftWalks (nbLabel cycleInput)) (some ⟨3, by decide⟩) = [] ∧
    spliceOut (nbLabel cycleInput) 7 (leftWalks (nbLabel cycleInput)) none = [] ∧
    IsShortestWalk (nbLabel cycleInput) 0 [1, 3, 10, 8, 7] 7 ∧
    IsShortestWalk (nbLabel cycleInput) 0 [1, 3, 12, 9, 7] 7 := by
  have hF : IsWeldedTrees 2 (nbLabel cycleInput) 0 7 :=
    ⟨cycleInput_inv, cycleCol, isColumnFn_cycleCol⟩
  obtain ⟨e0, e1, -, e3⟩ := cycle_rightEnds
  obtain ⟨w0, w1⟩ := cycle_rightWalks
  have find0 : (List.finRange (2 ^ leftBits 2)).find? (fun b =>
      decide (walkLeaves (leftWalks (nbLabel cycleInput)) b ∈
        nbrSet (nbLabel cycleInput) (nbEnd (nbLabel cycleInput) 7 (bitsOf 2 0)))) =
      some ⟨0, by decide⟩ := by
    rw [cycle_walkLeaves, e0]
    decide +kernel
  have find1 : (List.finRange (2 ^ leftBits 2)).find? (fun b =>
      decide (walkLeaves (leftWalks (nbLabel cycleInput)) b ∈
        nbrSet (nbLabel cycleInput) (nbEnd (nbLabel cycleInput) 7 (bitsOf 2 1)))) =
      some ⟨0, by decide⟩ := by
    rw [cycle_walkLeaves, e1]
    decide +kernel
  have find3 : (List.finRange (2 ^ leftBits 2)).find? (fun b =>
      decide (walkLeaves (leftWalks (nbLabel cycleInput)) b ∈
        nbrSet (nbLabel cycleInput) (nbEnd (nbLabel cycleInput) 7 (bitsOf 2 3)))) = none := by
    rw [cycle_walkLeaves, e3]
    decide +kernel
  refine ⟨?_, ?_, ?_, rfl, isShortestWalk_of_length hF (by decide +kernel) rfl,
    isShortestWalk_of_length hF (by decide +kernel) rfl⟩
  · simp only [spliceOut]
    erw [find0]
    simp only
    rw [cycle_leftWalks.1]
    erw [w0]
    rfl
  · simp only [spliceOut]
    erw [find1]
    simp only
    rw [cycle_leftWalks.1]
    erw [w1]
    rfl
  · simp only [spliceOut]
    erw [find3]

/-- The stored walks of `cycleInput` in the reverse order: leaves `5`, then `3`. -/
def cycleSwapped (b : Fin 2) : List.Vector (Label 2) 2 :=
  leftWalks (nbLabel cycleInput) (if b = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩)

/-- **The first stored walk, in storage order**: with the stored walks reversed (leaves `5`, `3`),
the right leaf `12`, joined to both, is spliced with the walk to `5`, the first stored one, not
with the walk to the smaller label `3`. -/
example : spliceOut (nbLabel cycleInput) 7 cycleSwapped (some ⟨1, by decide⟩) =
    [2, 5, 12, 9, 7] := by
  have hleaves : walkLeaves cycleSwapped = ![5, 3] := by
    funext b
    fin_cases b
    · change (leftWalks (nbLabel cycleInput) ⟨1, by decide⟩).toList.getLastD 0 = 5
      rw [cycle_leftWalks.2]
      rfl
    · change (leftWalks (nbLabel cycleInput) ⟨0, by decide⟩).toList.getLastD 0 = 3
      rw [cycle_leftWalks.1]
      rfl
  have hfind : (List.finRange 2).find? (fun b => decide (walkLeaves cycleSwapped b ∈
      nbrSet (nbLabel cycleInput) (nbEnd (nbLabel cycleInput) 7 (bitsOf 2 1)))) = some 0 := by
    rw [hleaves, cycle_rightEnds.2.1]
    decide +kernel
  simp only [spliceOut]
  erw [hfind]
  change (leftWalks (nbLabel cycleInput) ⟨1, by decide⟩).toList ++
    (7 :: nbWalk (nbLabel cycleInput) 7 (bitsOf 2 1)).reverse = _
  rw [cycle_leftWalks.2, cycle_rightWalks.2]
  rfl

/-- The candidates of the nonbacktracking steps on the height-`3` instance used below. -/
theorem h3_erases : (nbrSet h3F 0).erase 0 = {17, 34} ∧ (nbrSet h3F 17).erase 0 = {3, 51} ∧
    (nbrSet h3F 34).erase 0 = {20, 37} ∧ (nbrSet h3F 3).erase 17 = {23, 40} ∧
    (nbrSet h3F 20).erase 34 = {9, 57} ∧ (nbrSet h3F 60).erase 60 = {12, 29} ∧
    (nbrSet h3F 12).erase 60 = {46, 63} ∧ (nbrSet h3F 29).erase 60 = {15, 32} ∧
    (nbrSet h3F 46).erase 12 = {1, 49} ∧ (nbrSet h3F 63).erase 12 = {18, 35} ∧
    (nbrSet h3F 15).erase 29 = {4, 52} ∧ (nbrSet h3F 32).erase 29 = {21, 38} := by
  decide +kernel

/-- **Stage 1 at height `3`** (`a = 1`): the walks `0 → 17 → 3 → 23` and `0 → 34 → 20 → 9`. -/
theorem h3_leftWalks : (leftWalks h3F ⟨0, by decide⟩).toList = [17, 3, 23] ∧
    (leftWalks h3F ⟨1, by decide⟩).toList = [34, 20, 9] := by
  obtain ⟨h0, h17, h34, h3, h20, -⟩ := h3_erases
  have w0 : leftWord 3 ⟨0, by decide⟩ = [false, false, false] := by decide
  have w1 : leftWord 3 ⟨1, by decide⟩ = [true, false, false] := by decide
  refine ⟨?_, ?_⟩
  · change nbWalk _ 0 (leftWord 3 ⟨0, by decide⟩) = _
    rw [w0]
    simp [nbWalk, nbWalkFrom, nbStep, h0, h17, h3, Finset.sort_insert, Finset.sort_singleton]
  · change nbWalk _ 0 (leftWord 3 ⟨1, by decide⟩) = _
    rw [w1]
    simp [nbWalk, nbWalkFrom, nbStep, h0, h34, h20, Finset.sort_insert, Finset.sort_singleton]

/-- The stored leaves at height `3` are `23` and `9`, two labels of column `3`. -/
theorem h3_walkLeaves : walkLeaves (leftWalks h3F) = ![23, 9] := by
  obtain ⟨h0, h1⟩ := h3_leftWalks
  funext b
  fin_cases b
  · simp only [walkLeaves]; rw [h0]; rfl
  · simp only [walkLeaves]; rw [h1]; rfl

/-- The eight right walks from the exit `60`, along the `3` bits of `r = 0, …, 7`. Their ends are
the eight labels of column `4`. -/
theorem h3_rightWalks : nbWalk h3F 60 (bitsOf 3 0) = [12, 46, 1] ∧
    nbWalk h3F 60 (bitsOf 3 1) = [29, 15, 4] ∧ nbWalk h3F 60 (bitsOf 3 2) = [12, 63, 18] ∧
    nbWalk h3F 60 (bitsOf 3 3) = [29, 32, 21] ∧ nbWalk h3F 60 (bitsOf 3 4) = [12, 46, 49] ∧
    nbWalk h3F 60 (bitsOf 3 5) = [29, 15, 52] ∧ nbWalk h3F 60 (bitsOf 3 6) = [12, 63, 35] ∧
    nbWalk h3F 60 (bitsOf 3 7) = [29, 32, 38] := by
  obtain ⟨-, -, -, -, -, h60, h12, h29, h46, h63, h15, h32⟩ := h3_erases
  have b : bitsOf 3 0 = [false, false, false] ∧ bitsOf 3 1 = [true, false, false] ∧
      bitsOf 3 2 = [false, true, false] ∧ bitsOf 3 3 = [true, true, false] ∧
      bitsOf 3 4 = [false, false, true] ∧ bitsOf 3 5 = [true, false, true] ∧
      bitsOf 3 6 = [false, true, true] ∧ bitsOf 3 7 = [true, true, true] := by decide
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  simp [nbWalk, nbWalkFrom, nbStep, h60, h12, h29, h46, h63, h15, h32, Finset.sort_insert,
    Finset.sort_singleton]

/-- **The marked bits at height `3`**: the strings `1, 2, 3, 6`, whose right leaves `4, 18, 21, 35`
are joined to a stored leaf. -/
theorem h3_marked : markedBit h3F 60 (walkLeaves (leftWalks h3F)) =
      ![false, true, true, true, false, false, true, false] := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := h3_rightWalks
  have key (r : Fin (2 ^ 3)) :
      markedBit h3F 60 (walkLeaves (leftWalks h3F)) r =
        decide (∃ b : Fin 2, (![23, 9] : Fin 2 → Label 3) b ∈
          nbrSet h3F ((nbWalk h3F 60 (bitsOf 3 r)).getLastD 60)) := by
    unfold markedBit
    rw [h3_walkLeaves, getLastD_nbWalk]
    exact rfl
  funext r
  fin_cases r
  · rw [key]; erw [r0]; decide +kernel
  · rw [key]; erw [r1]; decide +kernel
  · rw [key]; erw [r2]; decide +kernel
  · rw [key]; erw [r3]; decide +kernel
  · rw [key]; erw [r4]; decide +kernel
  · rw [key]; erw [r5]; decide +kernel
  · rw [key]; erw [r6]; decide +kernel
  · rw [key]; erw [r7]; decide +kernel

/-- Four strings are marked at height `3`, at least `2^a = 2`. -/
example : markedCount (markedBit h3F 60 (walkLeaves (leftWalks h3F))) = 4 := by
  rw [h3_marked]
  decide

/-- **Stage 3 at height `3`**: for `r = 1` the right leaf `4` is joined to the stored leaf `9`, and
the output `34, 20, 9, 4, 15, 29, 60` is a shortest walk (`2n + 1 = 7` labels). -/
example : spliceOut h3F 60 (leftWalks h3F) (some ⟨1, by decide⟩) =
      [34, 20, 9, 4, 15, 29, 60] ∧
    IsShortestWalk h3F 0 [34, 20, 9, 4, 15, 29, 60] 60 := by
  refine ⟨?_, isShortestWalk_of_length ⟨h3F_inv, h3Col, isColumnFn_h3Col⟩
    (by decide +kernel) rfl⟩
  have hfind : (List.finRange (2 ^ leftBits 3)).find? (fun b =>
      decide (walkLeaves (leftWalks h3F) b ∈ nbrSet h3F (nbEnd h3F 60 (bitsOf 3 1)))) =
      some ⟨1, by decide⟩ := by
    rw [h3_walkLeaves, ← getLastD_nbWalk, h3_rightWalks.2.1]
    decide +kernel
  simp only [spliceOut]
  erw [hfind]
  simp only
  rw [h3_leftWalks.2]
  erw [h3_rightWalks.2.1]
  rfl

end Pathfinding

/-! ### The value oracle

The port decoding `valuePort` of the value-oracle simulation (milestone UB7): port `j` of `v` is
the `j`-th (from `0`) of the distinct values other than `v`, in increasing order, and `none` past
the last. -/

section ValueOracle

open Upper

/-- The labels other than `v` among the three values at the labels of the tests below. The
kernel evaluates them; the ports then follow by sorting. -/
theorem value_erases :
    (Finset.univ.image (nbLabel cycleInput 0)).erase 0 = {1, 2} ∧
    (Finset.univ.image (nbLabel cycleInput 3)).erase 3 = {1, 10, 12} ∧
    (Finset.univ.image (nbLabel cycleInput 16)).erase 16 = ∅ ∧
    (Finset.univ.image (![5, 9, 9] : Color → Label 2)).erase 5 = {9} ∧
    (Finset.univ.image (![12, 3, 7] : Color → Label 2)).erase 5 = {3, 7, 12} := by
  decide +kernel

/-- On the values of `cycleInput`: the entrance `0` (neighbors `1`, `2`, third port empty), the
column-`2` vertex `3` (neighbors `1`, `10`, `12`), and the label `16`, which is not a vertex
(every color a fixed point, three empty ports). These agree with the port reads of the walk
tests above. -/
example : (fun j => valuePort 0 j (nbLabel cycleInput 0)) = ![some 1, some 2, none] ∧
    (fun j => valuePort 3 j (nbLabel cycleInput 3)) = ![some 1, some 10, some 12] ∧
    (fun j => valuePort 16 j (nbLabel cycleInput 16)) = ![none, none, none] := by
  obtain ⟨h0, h3, h16, -, -⟩ := value_erases
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [valuePort, h0, h3, h16, Finset.sort_insert, Finset.sort_singleton]

/-- Two explicit rows at the label `5` of height `2`. The value `5` itself is no neighbor and a
repeated value counts once (`![5, 9, 9]`, which no valid graph produces: one port), and the ports
are sorted whatever the order of the colors (`![12, 3, 7]`: `3`, `7`, `12`). -/
example : (fun j => valuePort 5 j (![5, 9, 9] : Color → Label 2)) = ![some 9, none, none] ∧
    (fun j => valuePort 5 j (![12, 3, 7] : Color → Label 2)) = ![some 3, some 7, some 12] := by
  obtain ⟨-, -, -, h1, h2⟩ := value_erases
  refine ⟨?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [valuePort, h1, h2, Finset.sort_insert, Finset.sort_singleton]

end ValueOracle

/-! ## Upper bound: valid instances as layered graphs (milestone UB3)

The layered structure of `Upper/Layers.lean` on the two valid instances of the transduction
section, `cycleInput` (height `2`, column function `cycleCol`, exit `7`) and `h3F` (height `3`,
`h3Col`, exit `60`), computed from the definitions: the column and layer sizes, the exit test over
all labels, the four nonbacktracking walks from each root at height `2`, and a walk that is not
shortest. -/

section Layers

open Upper

/-- **Column sizes** (`card_column`): column `c ≤ 2n + 1` has `2^{min(c, 2n+1−c)}` labels, that is
`1, 2, 4, 4, 2, 1` at height `2` and `1, 2, 4, 8, 8, 4, 2, 1` at height `3`. -/
example : (∀ c : Fin 6, (Finset.univ.filter fun l => cycleCol l = some (c : ℕ)).card =
      2 ^ min (c : ℕ) (2 * 2 + 1 - c)) ∧
    ∀ c : Fin 8, (Finset.univ.filter fun l => h3Col l = some (c : ℕ)).card =
      2 ^ min (c : ℕ) (2 * 3 + 1 - c) := by
  decide +kernel

/-- **Layer sizes** (`card_layer`): the layer between columns `c` and `c + 1` (`c ≤ 2n`) has
`2^{min(c+1, 2n+1−c)}` edges, counted as pairs `(u, w)` with `u` in column `c`: `2, 4, 8, 4, 2` at
height `2` and `2, 4, 8, 16, 8, 4, 2` at height `3`, the weld (`c = n`) having `8` and `16`. -/
example : (∀ c : Fin 5, (Finset.univ.filter fun p : Label 2 × Label 2 =>
      cycleCol p.1 = some (c : ℕ) ∧ cycleCol p.2 = some ((c : ℕ) + 1) ∧
        p.2 ∈ nbrSet (nbLabel cycleInput) p.1).card =
      2 ^ min ((c : ℕ) + 1) (2 * 2 + 1 - c)) ∧
    ∀ c : Fin 7, (Finset.univ.filter fun p : Label 3 × Label 3 =>
      h3Col p.1 = some (c : ℕ) ∧ h3Col p.2 = some ((c : ℕ) + 1) ∧ p.2 ∈ nbrSet h3F p.1).card =
      2 ^ min ((c : ℕ) + 1) (2 * 3 + 1 - c) := by
  decide +kernel

/-- Ports `1` and `2` of the adjacency list say that a label has exactly two neighbors: port `1`
holds a label and port `2` is empty. -/
theorem ports_two_iff {n : ℕ} (F : Label n → Color → Label n) (u : Label n) :
    (adjOf F (u, 1) ≠ none ∧ adjOf F (u, 2) = none) ↔ (nbrSet F u).card = 2 := by
  change (((nbrSet F u).sort (· ≤ ·))[1]? ≠ none ∧ ((nbrSet F u).sort (· ≤ ·))[2]? = none) ↔ _
  simp only [ne_eq, List.getElem?_eq_none_iff, Finset.length_sort]
  omega

/-- **The exit test** (`exitTest_iff`) over all labels: the entrance `0` passes the port test
(port `1` holds a label, port `2` is empty), which is why the test excludes it, and among the other
labels only the exit passes: `7` at height `2`, `60` at height `3`. -/
example : (adjOf (nbLabel cycleInput) (0, 1) ≠ none ∧ adjOf (nbLabel cycleInput) (0, 2) = none) ∧
    (∀ u : Label 2, (u ≠ 0 ∧ adjOf (nbLabel cycleInput) (u, 1) ≠ none ∧
      adjOf (nbLabel cycleInput) (u, 2) = none) ↔ u = 7) ∧
    (adjOf h3F (0, 1) ≠ none ∧ adjOf h3F (0, 2) = none) ∧
    ∀ u : Label 3, (u ≠ 0 ∧ adjOf h3F (u, 1) ≠ none ∧ adjOf h3F (u, 2) = none) ↔ u = 60 := by
  simp only [ports_two_iff]
  decide +kernel

/-- **Nonbacktracking walks** (`nbWalk`; bit `false` takes the smaller candidate): at height `2`
the four bit lists of length `2` lead from the entrance to the four labels `3, 4, 5, 6` of column
`2`, and from the exit to the four labels `10, 11, 12, 13` of column `3`, so the end of the walk
is a bijection onto the column (`nbEnd_entrance_injOn`, `exists_nbEnd_entrance` and their exit
versions). -/
example : nbWalk (nbLabel cycleInput) 0 [false, false] = [1, 3] ∧
    nbWalk (nbLabel cycleInput) 0 [false, true] = [1, 4] ∧
    nbWalk (nbLabel cycleInput) 0 [true, false] = [2, 5] ∧
    nbWalk (nbLabel cycleInput) 0 [true, true] = [2, 6] ∧
    nbWalk (nbLabel cycleInput) 7 [false, false] = [8, 10] ∧
    nbWalk (nbLabel cycleInput) 7 [false, true] = [8, 11] ∧
    nbWalk (nbLabel cycleInput) 7 [true, false] = [9, 12] ∧
    nbWalk (nbLabel cycleInput) 7 [true, true] = [9, 13] := by
  obtain ⟨h0, h1, h2, h7, h8, h9⟩ := path_erases
  simp [nbWalk, nbWalkFrom, nbStep, h0, h1, h2, h7, h8, h9, Finset.sort_insert,
    Finset.sort_singleton]

/-- **Shortest walks** (`IsShortestWalk`): on `cycleInput` the walk `0 → 1 → 0 → 1 → 3 → 10 → 8 →
7` reaches the exit but is not shortest, since `0 → 1 → 3 → 10 → 8 → 7` has `2n + 1 = 5` labels
and is shortest (`isShortestWalk_of_length`). A shortest walk visits no label twice
(`IsShortestWalk.nodup`); the first walk revisits `0` and `1`. -/
example : IsWalk (nbLabel cycleInput) 0 [1, 0, 1, 3, 10, 8, 7] 7 ∧
    ¬ IsShortestWalk (nbLabel cycleInput) 0 [1, 0, 1, 3, 10, 8, 7] 7 ∧
    IsShortestWalk (nbLabel cycleInput) 0 [1, 3, 10, 8, 7] 7 := by
  have hw : IsWalk (nbLabel cycleInput) 0 [1, 3, 10, 8, 7] 7 := by decide +kernel
  refine ⟨by decide +kernel, fun h => absurd (h.2 _ hw) (by decide), ?_⟩
  exact isShortestWalk_of_length ⟨cycleInput_inv, cycleCol, isColumnFn_cycleCol⟩ hw rfl

end Layers

end WeldedTreesExamples
