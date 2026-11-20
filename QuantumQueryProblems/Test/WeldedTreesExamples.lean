import QuantumQueryProblems.WeldedTrees

/-!
# Welded trees: definition checks on small instances

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/WeldedTreesExamples.lean

Small cases that the definitions of [WT26, Sections 2–3] must get right, as the formalization plan
(§7) asks. Most checks are at height `n = 2`: labels `0, …, 16` (`M = 2^{2n} = 16`), words of
`2n + 1 = 5` bits, structural vertices `0, …, 13` (the tree `T₁` is `0, …, 6` with root `0`, the
tree `T₂` is `7, …, 13` with root `7`, and both have leaves at heap indices `3, …, 6`), and `ℓ = 0`:
the permuted classes are then the three weld classes and the three classes of parent edges of the
leaves of `T₁` (column `n`), and the fixtures use the identity on the tree classes. Most finite
graph, walk and verifier checks are evaluated by the kernel (`decide +kernel`), so they test the
definitions themselves; the mass and validity examples apply `Dsing_mass` and
`isWeldedTrees_of_mass_pos` to the checked fixtures, the database checks use the database lemmas,
and the completion state of `{0 ↦ 1}` is computed coordinate by coordinate.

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

end WeldedTreesExamples
