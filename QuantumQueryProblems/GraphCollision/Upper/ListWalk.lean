import QuantumQueryComplexity.Quantum.Walk.Approx
import QuantumQueryComplexity.Quantum.Amplitude.CoherentPrep
import QuantumQueryProblems.GraphCollision.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The list walk of the bipartite collision test

[CGKLPZ26, Lemma 2.8 and Algorithm 12]. The graph `G` on the labels `V` has every edge between
the known sets `A` and `B`. Of the `r` marked labels of `B`, the walk keeps a list of `s`, with
repetition, and checks whether some entry has a marked neighbour in `A`.

**Configurations** (`ListConf V s`) are all triples `(y, j, z)`: a list `y : Fin s → Option V`, a
position `j : Fin s` and a scratch label `z : Option V`. The walk contract `ApproxWalkOK` is a
statement about **every** configuration, so lists with blank or unmarked entries, and dirty
scratch, are configurations like any other.

**The chain** (`listP`). From `(y, j, z)`, choose a new position `j'` uniformly, refresh the entry
at `c = j + j'` (in `Fin s`) with a uniform marked label `w` of `B`, and clear the scratch:

    P((y, j, z), (y[c ↦ w], j', none)) = 1/(s r)      for each j' and each marked w ∈ B.

This differs from the paper's chain, which refreshes a uniform position without recording it.
Recording the new position makes the update cleanly invertible on every list: `j'` stays in the
new configuration and `w` is the new entry at `c`, so nothing is left to erase. The paper's
erasure of the refresh index fails on lists with unmarked entries (§7.5 of the U1 review).
Because `c = j + j'` is symmetric in the two positions, the chain is reversible on the
configurations it reaches.
* `listπ` is uniform on the **good** configurations (`ListGood`: scratch blank, every entry a
  marked label of `B`), `1/(s r^s)` each, and zero elsewhere.
* On the good configurations the list part is the paper's chain: uniform stationary
  distribution on `(M ∩ B)^s`, absolute gap `1/s`. Every other configuration with blank scratch
  lies in a block, indexed by its entries outside `M ∩ B`, of norm at most `1 − 1/s`. A
  configuration with dirty scratch has no ideal transitions into it. So the gap `1/s` holds on
  all of `ListConf V s`, as `ApproxWalkOK` requires.

**Marked configurations** (`listMarked`). For a label `a ∈ A`, the partner `listPartner G B y a`
is the entry at the first position of `y` holding a label of `B` adjacent to `a`. A
configuration is marked when some marked `a ∈ A` has a marked partner. Hence:
* every marked configuration certifies a collision, on every configuration and every input
  (`hasCollision_of_listMarked`), so on a negative input nothing is marked;
* on good configurations, whose entries are all marked, it is the paper's check: some entry
  has a marked neighbour in `A` (`listMarked_iff_of_good`);
* the check needs, for each candidate `a`, the two marks `x a` and `x (partner)`, which the
  oracle's blank-answer swap combines into their conjunction in the query registers alone.

**The walk** (`exists_listWalk`). The routines are chosen before the input, from `A`, `B`, `s`,
the estimate `r̂` and the precision `η`. They run on a copied input `x ∘ Prod.fst` over labels
`V × E`. The extra component `E` gives the check clean scratch inside the query index register,
which `ApproxWalkOK` guarantees blank; `Realizes.reindex` charges copied labels one query each.
* setup: a uniform position and `s` clean coherent preparations of a uniform marked label of
  `B` (`exists_coherentPrep_blank`), at most `s · prepBudget b r̂ (η/s)` queries;
* update: one clean coherent preparation, at most `prepBudget b r̂ η` queries; the `B` side is
  the `A` side followed by a free swap;
* check: Grover search over the labels of `A` adjacent to the list, with a clock-randomized
  base of success at least `1/4` whenever a candidate is good, raised by Grover's π/3
  recursion to precision `η`, at most `checkLen a η` queries.

For every input with `r ≤ 2r̂` and `r̂ ≤ 2r`, the routines satisfy `ApproxWalkOK` with the chain
above, the marked set above, gap `1/s` and error `η`. If the input has a collision, the marked
configurations have stationary mass at least `s/(3r̂)` whenever `s ≤ r̂` (`listπ_marked_ge`).
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Configurations of the list walk**: a list of `s` optional labels, a position, and a scratch
label. -/
abbrev ListConf (V : Type) (s : ℕ) : Type := (Fin s → Option V) × Fin s × Option V

/-- **The refresh chain** on all configurations: from `(y, j, z)`, a uniform new position `j'`
and a uniform marked label `w` of `B` written at `j + j'`, scratch cleared. -/
noncomputable def listP (B : Finset V) (x : V → Bool) {s : ℕ} (u v : ListConf V s) : ℝ :=
  if v.2.2 = none ∧ ∃ w ∈ markedIn B x, v.1 = Function.update u.1 (u.2.1 + v.2.1) (some w)
  then 1 / ((s : ℝ) * (markedIn B x).card) else 0

/-- **The good configurations** on `x`: blank scratch and every entry a marked label of `B`. -/
def ListGood (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) : Prop :=
  u.2.2 = none ∧ ∀ i, ∃ w ∈ markedIn B x, u.1 i = some w

instance (B : Finset V) (x : V → Bool) (s : ℕ) : DecidablePred (ListGood (s := s) B x) :=
  fun u => by unfold ListGood; infer_instance

/-- **The stationary distribution**: uniform on the good configurations, `1/(s r^s)` each. -/
noncomputable def listπ (B : Finset V) (x : V → Bool) {s : ℕ} (u : ListConf V s) : ℝ :=
  if ListGood B x u then 1 / ((s : ℝ) * (markedIn B x).card ^ s) else 0

/-- **The partner of `a`** in the list `y`: the entry at the first position holding a label of
`B` adjacent to `a`, if any. -/
def listPartner (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {s : ℕ}
    (y : Fin s → Option V) (a : V) : Option V :=
  if h : ∃ i, ∃ b ∈ B, y i = some b ∧ G.Adj b a then
    y (Fin.find (fun i => ∃ b ∈ B, y i = some b ∧ G.Adj b a) h)
  else none

/-- **Marked configurations**: some marked label of `A` has a marked partner in the list. -/
def listMarked (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x : V → Bool) {s : ℕ}
    (u : ListConf V s) : Prop :=
  ∃ a ∈ A, x a = true ∧ ∃ b, listPartner G B u.1 a = some b ∧ x b = true

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x : V → Bool) (s : ℕ) :
    DecidablePred (listMarked (s := s) G A B x) :=
  fun u => by unfold listMarked; infer_instance

/-- Levels of the π/3 recursion in the check, for precision `ε`:
`⌈log₃ ⌈2 ln(2/ε)/ln(4/3)⌉⌉`, so that `2 (3/4)^{3^M/2} ≤ ε`. -/
noncomputable def checkLevels (ε : ℝ) : ℕ :=
  Nat.clog 3 ⌈2 * Real.log (2 / ε) / Real.log (4 / 3)⌉₊

/-- **The check budget** on `a` candidate labels: a clock-randomized base of `⌈√a⌉ − 1`
controlled iterations of four queries, `M = checkLevels ε` levels of the π/3 recursion (each
`3·len + 4`), and the final reflection `U† S U` (`2·len + 4`). -/
noncomputable def checkLen (a : ℕ) (ε : ℝ) : ℕ :=
  2 * (3 ^ checkLevels ε * (4 * (⌈Real.sqrt a⌉₊ - 1)) + 2 * (3 ^ checkLevels ε - 1)) + 4

/-- **Every marked configuration certifies a collision**, on every configuration and input. -/
theorem hasCollision_of_listMarked (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (h : listMarked G A B x u) : HasCollision G x := by
  sorry

/-- **On good configurations the check is the paper's**: some entry has a marked neighbour in
`A`. -/
theorem listMarked_iff_of_good (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (x : V → Bool) {s : ℕ} (u : ListConf V s) (hu : ListGood B x u) :
    listMarked G A B x u ↔ ∃ a ∈ A, x a = true ∧ ∃ i b, u.1 i = some b ∧ G.Adj b a := by
  sorry

/-- **The marked mass** [CGKLPZ26, proof of Lemma 2.8]: if `x` has a collision, `s ≤ r̂` and
`r ≤ 2r̂`, the marked configurations have stationary mass at least
`1 − (1 − 1/r)^s ≥ s/(r + s) ≥ s/(3r̂)`. -/
theorem listπ_marked_ge (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {s rh : ℕ} (hs : 0 < s)
    (hsr : s ≤ rh) (x : V → Bool) (hx : HasCollision G x)
    (hr : (markedIn B x).card ≤ 2 * rh) :
    (s : ℝ) / (3 * rh) ≤ ∑ u : ListConf V s, if listMarked G A B x u then listπ B x u else 0 := by
  sorry

/-- **The list walk** [CGKLPZ26, Lemma 2.8 and Algorithm 12]: routines chosen before the input,
over the copied labels `V × E`, with the stated lengths, such that on every input with
`r ≤ 2r̂` and `r̂ ≤ 2r` they satisfy the approximate walk contract for the refresh chain on **all**
configurations, the collision-certifying marked set, gap `1/s` and error `η`. -/
theorem exists_listWalk (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) {s rh : ℕ}
    (hs : 0 < s) (hr : 0 < rh) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (S : WalkSetup (V × E) Bool (ListConf V s)),
      S.T = ⌈2 * Real.sqrt s⌉₊ ∧
      S.prepV.len ≤ s * prepBudget B.card rh (η / s) ∧
      S.updA.len ≤ prepBudget B.card rh η ∧ S.updB.len ≤ prepBudget B.card rh η ∧
      S.markV.len ≤ checkLen A.card η ∧
      ∀ x : V → Bool, (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        ∃ (Q : WalkChain (ListConf V s)) (c c₀ : ℂ), Q.P = listP B x ∧ Q.π = listπ B x ∧
          ApproxWalkOK S (fun p => x p.1) Q (listMarked G A B x) c c₀ (1 / (s : ℝ)) η := by
  sorry

end QuantumQueryProblems.GraphCollision.Upper
