import QuantumQueryProblems.WeldedTrees.Upper.Main

/-! # Welded trees pathfinding: checking the headline theorem statements

Each `check_…` theorem below restates a theorem shown in `README.md` in this folder, word for
word, and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After every theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry` and no extra assumption. Compiling fails if any of these checks fails.

The other theorems prove the small facts the page relies on: unfolded forms of the definitions of
the model, the oracle and the walks; that the hypotheses of the theorems can be met (and that no
instance of height `1` exists); that a color-annotated walk gives a walk; the ranges of `n` in which
the explicit lower bounds say nothing, and those in which the upper bounds' budgets cover every
port; and the size of the gap between the upper and lower bounds. The `example`s are the page's
examples.

Run from the root of the repository, after building the imports (see `README.md` in this
folder):

    lake env lean papers/welded-trees/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace WeldedTreesHeadlineVerification

/-! ## The model: word queries and the standard queries, unfolded -/

section Model

open Matrix QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

variable {ι κ O W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]

/-- The state after `t` word queries: `U_t O_x ⋯ O_x U_0 |init⟩`. -/
theorem wordState_unfold (A : QAlg ι (Hot κ) O W) (x : ι → Hot κ) (t : ℕ) :
    wordState A x 0 = A.step 0 *ᵥ A.init ∧
      wordState A x (t + 1) = A.step (t + 1) *ᵥ (wordOracleMat x *ᵥ wordState A x t) :=
  ⟨rfl, rfl⟩

/-- info: 'WeldedTreesHeadlineVerification.wordState_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.wordState_unfold

/-- A word query is the permutation matrix of `wordOracleMap`. -/
theorem wordOracleMat_unfold (x : ι → Hot κ) :
    wordOracleMat (W := W) x = qPerm (wordOraclePerm x) :=
  rfl

/-- info: 'WeldedTreesHeadlineVerification.wordOracleMat_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.wordOracleMat_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] in
/-- One word query XORs the whole answer word into the answer register; the idle index and the
blank answer are fixed. -/
theorem wordOracleMap_unfold (x : ι → Hot κ) (i : ι) (a : Hot κ) (w : W) :
    wordOracleMap x ((some i, some a, w) : QBasis ι (Hot κ) W) =
        (some i, some (hotXor a (x i)), w) ∧
      wordOracleMap x ((some i, none, w) : QBasis ι (Hot κ) W) = (some i, none, w) ∧
      ∀ t : Option (Hot κ), wordOracleMap x ((none, t, w) : QBasis ι (Hot κ) W) = (none, t, w) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- info: 'WeldedTreesHeadlineVerification.wordOracleMap_unfold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.wordOracleMap_unfold

/-- The success probability: the squared mass of the final state on the basis states whose
readout satisfies the relation. -/
theorem wordSuccessProb_unfold (A : QAlg ι (Hot κ) O W) (q : ℕ) (x : ι → Hot κ)
    (G : O → Prop) [DecidablePred G] :
    wordSuccessProb A q x G
      = ∑ h, if G (A.readout h) then Complex.normSq (wordState A x q h) else 0 :=
  goodProb_eq_sum_ite _ _ _

/-- info: 'WeldedTreesHeadlineVerification.wordSuccessProb_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.wordSuccessProb_unfold

/-- The average success probability is the `ρ`-average of the success probabilities. -/
theorem avgWordSuccessProb_unfold {Ω : Type} [Fintype Ω] (ρ : FinDist Ω)
    (A : QAlg ι (Hot κ) O W) (q : ℕ) (read : Ω → ι → Hot κ) (G : Ω → O → Prop)
    [∀ ω, DecidablePred (G ω)] :
    avgWordSuccessProb ρ A q read G = ∑ ω, ρ.mass ω * wordSuccessProb A q (read ω) (G ω) :=
  rfl

/-- info: 'WeldedTreesHeadlineVerification.avgWordSuccessProb_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.avgWordSuccessProb_unfold

/-- Changing the readout does not change the state before the readout. -/
theorem wordState_postcomp {O' : Type} (A : QAlg ι (Hot κ) O W) (f : O → O') (x : ι → Hot κ)
    (t : ℕ) : wordState (A.postcomp f) x t = wordState A x t := by
  induction t with
  | zero => rfl
  | succ k ih => simp only [wordState, QAlg.postcomp_step, ih]

/-- info: 'WeldedTreesHeadlineVerification.wordState_postcomp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.wordState_postcomp

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The state after `t + 1` standard queries: a query, then the next unitary. -/
theorem state_succ_unfold (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) :
    A.state a (t + 1) = A.step (t + 1) *ᵥ (oracleMat a *ᵥ A.state a t) :=
  rfl

/-- info: 'WeldedTreesHeadlineVerification.state_succ_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.state_succ_unfold

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype W] [DecidableEq W] in
/-- A standard query on index `i` swaps the blank answer with the answer `a i`; with no query
index it does nothing. -/
theorem oracleMap_unfold (a : ι → σ) (i : ι) (t : Option σ) (w : W) :
    oracleMap a (some i, t, w) = (some i, Equiv.swap none (some (a i)) t, w) ∧
      oracleMap a ((none : Option ι), t, w) = (none, t, w) :=
  ⟨rfl, rfl⟩

/-- info: 'WeldedTreesHeadlineVerification.oracleMap_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.oracleMap_unfold

omit [DecidableEq W] in
/-- Success with a weaker relation is at least as likely (any decidability instances). -/
theorem goodProb_mono {H : Type} [Fintype H] [DecidableEq H] (rd : H → O) {G G' : O → Prop}
    [DecidablePred G] [DecidablePred G'] (h : ∀ o, G o → G' o) (ψ : H → ℂ) :
    goodProb rd G ψ ≤ goodProb rd G' ψ := by
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hg : G (rd x)
  · simp [hg, h _ hg]
  · simp only [hg, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- info: 'WeldedTreesHeadlineVerification.goodProb_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.goodProb_mono

end Model

/-! ## The input, the walks and the distributions -/

section Inputs

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

/-- The word input of `F`: the word of `F l α` at the address of the label `l`, the zero word at
every address whose value exceeds `M = 2^{2n}`; the input of `σ` is that of its neighbor function.
-/
theorem oracleOf_unfold {n ℓ : ℕ} (F : Label n → Color → Label n) (l : Label n) (α : Color)
    (w : Word n) (σ : WTInput n ℓ) :
    oracleOf F (labelWord l, α) = labelWord (F l α) ∧
      (labelMax n < wordVal w → oracleOf F (w, α) = hotZero) ∧
      oracleInput σ = oracleOf (nbLabel σ) := by
  refine ⟨by simp [oracleOf, wordLabel?_labelWord], fun h => ?_, rfl⟩
  have h' : ¬ wordVal w < labelMax n + 1 := by omega
  simp [oracleOf, wordLabel?, h']

/-- info: 'WeldedTreesHeadlineVerification.oracleOf_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.oracleOf_unfold

/-- Forgetting the colors of a color-annotated walk gives a walk. -/
theorem isWalk_of_isColoredWalk {n : ℕ} {F : Label n → Color → Label n} :
    ∀ {z e : Label n} {p : List (Color × Label n)},
      IsColoredWalk F z p e → IsWalk F z (p.map Prod.snd) e
  | _, _, [], h => h
  | _, _, _ :: _, ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, h2, isWalk_of_isColoredWalk h3⟩

/-- info: 'WeldedTreesHeadlineVerification.isWalk_of_isColoredWalk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.isWalk_of_isColoredWalk

/-- **Label-only success covers colored success, on each instance.** An algorithm that outputs
color-annotated walks succeeds at most as often as the same algorithm with the colors dropped from
its output, judged by `IsWalk`. -/
theorem colored_le_labels {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ) (x : Query n → Word n)
    (F : Label n → Color → Label n) (z e : Label n) :
    wordSuccessProb A q x (fun p => IsColoredWalk F z p e) ≤
      wordSuccessProb (A.postcomp (List.map Prod.snd)) q x (fun p => IsWalk F z p e) := by
  simp only [wordSuccessProb, wordState_postcomp, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hc : IsColoredWalk F z (A.readout h) e
  · have hw : IsWalk F z ((A.postcomp (List.map Prod.snd)).readout h) e :=
      isWalk_of_isColoredWalk hc
    simp only [hc, hw, ite_true, le_refl]
  · simp only [hc, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- info: 'WeldedTreesHeadlineVerification.colored_le_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.colored_le_labels

/-- **The same on average**, over any distribution of inputs. So a bound for label-only outputs
gives the same bound for color-annotated outputs. -/
theorem avg_colored_le_labels {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (ρ : FinDist (WTInput n ℓ)) (A : QAlg (Query n) (Word n) (List (Color × Label n)) W)
    (q : ℕ) :
    avgWordSuccessProb ρ A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      avgWordSuccessProb ρ (A.postcomp (List.map Prod.snd)) q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (colored_le_labels A q _ _ _ _) (ρ.mass_nonneg σ)

/-- info: 'WeldedTreesHeadlineVerification.avg_colored_le_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.avg_colored_le_labels

/-- Walks, unfolded: a walk lists the labels after the start, each joined to the previous one by
an edge of some color and different from it. A color-annotated walk also names each color. -/
theorem walk_unfold {n : ℕ} (F : Label n → Color → Label n) (z z' e : Label n) (α : Color)
    (p : List (Label n)) (s : List (Color × Label n)) :
    (IsWalk F z [] e ↔ z = e) ∧
      (IsWalk F z (z' :: p) e ↔ (∃ β, F z β = z') ∧ z' ≠ z ∧ IsWalk F z' p e) ∧
      (IsColoredWalk F z [] e ↔ z = e) ∧
      (IsColoredWalk F z ((α, z') :: s) e ↔ F z α = z' ∧ z' ≠ z ∧ IsColoredWalk F z' s e) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- info: 'WeldedTreesHeadlineVerification.walk_unfold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.walk_unfold

/-- The height-0 graph: labels `0` and `1` joined by edges of colors `0` and `1`. -/
example : IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [1] 1 ∧
    IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [1, 0, 1] 1 ∧
    ¬ IsWalk (n := 0) (fun v α => if α = 2 then v else v + 1) 0 [0, 1] 1 := by
  decide

/-- **`D_sing` is uniform on the single-cycle inputs** (for `n ≥ 2`). -/
theorem check_Dsing_mass {n ℓ : ℕ} (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Dsing n ℓ).mass σ =
      if IsSingleCycle σ.2 then
        1 / ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
      else 0 :=
  Dsing_mass hn σ

/-- info: 'WeldedTreesHeadlineVerification.check_Dsing_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.check_Dsing_mass

/-- The single-cycle event has positive probability, so `D_sing` is a conditional distribution,
not the fallback `D_prod`. -/
theorem check_probOf_isSingleCycle_pos {n ℓ : ℕ} (hn : 2 ≤ n) :
    0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) :=
  probOf_isSingleCycle_pos hn

/-- info: 'WeldedTreesHeadlineVerification.check_probOf_isSingleCycle_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_probOf_isSingleCycle_pos

/-- Every input in the support of `D_sing` is a valid labelled welded trees graph with entrance `0`
and exit `exitLabel σ`. -/
theorem check_isWeldedTrees_of_mass_pos {n ℓ : ℕ} (hn : 2 ≤ n) (σ : WTInput n ℓ)
    (h : 0 < (Dsing n ℓ).mass σ) :
    IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ) :=
  isWeldedTrees_of_mass_pos hn σ h

/-- info: 'WeldedTreesHeadlineVerification.check_isWeldedTrees_of_mass_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_isWeldedTrees_of_mass_pos

/-- **`IsWeldedTrees` can be met** at every height `n ≥ 2`. -/
theorem exists_isWeldedTrees {n : ℕ} (hn : 2 ≤ n) :
    ∃ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e := by
  obtain ⟨σ, hσ⟩ : ∃ σ : WTInput n 0, 0 < (Dsing n 0).mass σ := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 : ∑ σ, (Dsing n 0).mass σ = 0 :=
      Finset.sum_eq_zero fun σ _ => le_antisymm (h σ) ((Dsing n 0).mass_nonneg σ)
    have h1 := (Dsing n 0).sum_mass
    linarith
  exact ⟨nbLabel σ, exitLabel σ, isWeldedTrees_of_mass_pos hn σ hσ⟩

/-- info: 'WeldedTreesHeadlineVerification.exists_isWeldedTrees' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.exists_isWeldedTrees

/-- **There is no instance of height `1`:** its six vertices do not fit in the five labels
`[0, 4]`. -/
theorem not_isWeldedTrees_one (F : Label 1 → Color → Label 1) (e : Label 1) :
    ¬ IsWeldedTrees 1 F 0 e := by
  intro hF
  obtain ⟨hinv, col, hcol⟩ := Upper.isWeldedTrees_iff.mp hF
  let S : ℕ → Finset (Label 1) := fun c => Finset.univ.filter fun l => col l = some c
  have hdisj : ((Finset.range 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hcc' (Option.some_injective _ (h1.symm.trans h2))
  have h0 := Upper.card_column hinv hcol (c := 0) (by norm_num)
  have h1 := Upper.card_column hinv hcol (c := 1) (by norm_num)
  have h2 := Upper.card_column hinv hcol (c := 2) (by norm_num)
  have h3 := Upper.card_column hinv hcol (c := 3) (by norm_num)
  have hcard : ((Finset.range 4).biUnion S).card = 6 := by
    rw [Finset.card_biUnion hdisj]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, S]
    rw [h0, h1, h2, h3]
    norm_num
  have hle := Finset.card_le_univ ((Finset.range 4).biUnion S)
  have h5 : Fintype.card (Label 1) = 5 := by simp [Label, labelMax]
  omega

/-- info: 'WeldedTreesHeadlineVerification.not_isWeldedTrees_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.not_isWeldedTrees_one

/-- The neighbor set and the adjacency list, unfolded: the neighbors of `v` are the labels
`F v α ≠ v`; port `j` of `v` is the `j`-th neighbor in increasing order of labels, or `none`. -/
theorem adjOf_unfold {n : ℕ} (F : Label n → Color → Label n) (v u : Label n) (j : Fin 3) :
    (u ∈ nbrSet F v ↔ (∃ α, F v α = u) ∧ u ≠ v) ∧
      adjOf F (v, j) = ((nbrSet F v).sort (· ≤ ·))[(j : ℕ)]? := by
  refine ⟨?_, rfl⟩
  simp [nbrSet, and_comm]

/-- info: 'WeldedTreesHeadlineVerification.adjOf_unfold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.adjOf_unfold

/-- A label `0` whose edges of colors `0` and `1` lead to `3` and `1`, and which has no edge of
color `2`: its adjacency list is `1`, `3`, then nothing. The colors are not reported. -/
example : adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 0) = some 1 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 1) = some 3 ∧
    adjOf (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) (0, 2) = none := by
  have h : nbrSet (n := 1) (fun v α => if v = 0 then ![3, 1, 0] α else v) 0 =
      ({1, 3} : Finset (Label 1)) := by
    decide
  have hs : ({1, 3} : Finset (Label 1)).sort (· ≤ ·) = [1, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by decide) (by decide), Finset.sort_singleton]
  simp only [adjOf, h, hs]
  decide

end Inputs

/-! ## Theorem 1.1, Theorem 4.1 and the query lower bounds -/

section LowerMain

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees

variable {n : ℕ}

/-- **Theorem 1.1** [WT26]. -/
theorem check_theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1

/-- info: 'WeldedTreesHeadlineVerification.check_theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.check_theorem_1_1

/-- **Theorem 1.1 with `C = 6 · 10¹⁵`**, every height `n ≥ 16`. -/
theorem check_theorem_1_1_explicit (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_1_1_explicit hn W A hq

/-- info: 'WeldedTreesHeadlineVerification.check_theorem_1_1_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_theorem_1_1_explicit

/-- **Theorem 1.1 for color-annotated outputs**, with the same constant: drop the colors from the
output and apply `theorem_1_1_explicit`. -/
theorem theorem_1_1_colored_explicit (hn : 16 ≤ n) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) {q : ℕ} (hq : 1 ≤ q) :
    avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
      6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  (avg_colored_le_labels _ A q).trans (theorem_1_1_explicit hn W _ hq)

/-- info: 'WeldedTreesHeadlineVerification.theorem_1_1_colored_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.theorem_1_1_colored_explicit

/-- **Theorem 4.1** [WT26]. -/
theorem check_theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ, Even n → 16 ≤ n → 2 ≤ ℓ → ℓ ≤ n - 4 →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Color × Label n)) W) (q : ℕ), 1 ≤ q →
        avgWordSuccessProb (Dsing n ℓ) A q oracleInput
            (fun σ p => IsColoredWalk (nbLabel σ) 0 p (exitLabel σ)) ≤
          C * ((q : ℝ) / 2 ^ (n - ℓ) + (q : ℝ) ^ 2 / 2 ^ ℓ + n * (q : ℝ) ^ 3 / 2 ^ n) :=
  theorem_4_1

/-- info: 'WeldedTreesHeadlineVerification.check_theorem_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.check_theorem_4_1

/-- **The query lower bound, worst case** [WT26, after Theorem 4.1]. -/
theorem check_query_lower_bound_worstCase :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
          2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase

/-- info: 'WeldedTreesHeadlineVerification.check_query_lower_bound_worstCase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_query_lower_bound_worstCase

/-- **The query lower bound, on average under `D_sing`.** -/
theorem check_query_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ (W : Type) [Fintype W] [DecidableEq W]
        (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q →
        2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
            (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) →
        c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound

/-- info: 'WeldedTreesHeadlineVerification.check_query_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_query_lower_bound

/-- **The worst case with `c = 1/(18 · 10¹⁵)`**, every height `n ≥ 16`. -/
theorem check_query_lower_bound_worstCase_explicit (hn : 16 ≤ n) (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Query n) (Word n) (List (Label n)) W) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  query_lower_bound_worstCase_explicit hn W A hq hA

/-- info: 'WeldedTreesHeadlineVerification.check_query_lower_bound_worstCase_explicit' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_query_lower_bound_worstCase_explicit

/-- A success bound on every valid instance gives the same bound on average under `D_sing`. -/
theorem check_twoThirds_le_avg_of_worstCase {ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hn : 2 ≤ n) {q : ℕ}
    (A : QAlg (Query n) (Word n) (List (Label n)) W)
    (hA : ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
      2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e)) :
    2 / 3 ≤ avgWordSuccessProb (Dsing n ℓ) A q oracleInput
      (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) :=
  twoThirds_le_avg_of_worstCase hn A hA

/-- info: 'WeldedTreesHeadlineVerification.check_twoThirds_le_avg_of_worstCase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_twoThirds_le_avg_of_worstCase

/-! ### When the explicit bounds say something -/

/-- If `2^n ≤ (n + 1) c³`, the query bound `(1/c) (2^n/(n + 1))^{1/3}` is at most `1`. -/
theorem query_bound_le_one {c : ℝ} (hc : 0 < c) (h : (2 : ℝ) ^ n ≤ (n + 1) * c ^ 3) :
    1 / c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ 1 := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 : (2 : ℝ) ^ n / (n + 1) ≤ c ^ 3 := by rw [div_le_iff₀ hn1]; linarith
  have h2 : ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ (c ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : (c ^ 3) ^ ((1 : ℝ) / 3) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  rw [h3] at h2
  calc 1 / c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ 1 / c * c := by gcongr
    _ = 1 := by field_simp

/-- info: 'WeldedTreesHeadlineVerification.query_bound_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.query_bound_le_one

/-- If `(n + 1) c³ < 2^n`, the query bound `(1/c) (2^n/(n + 1))^{1/3}` exceeds `1`. -/
theorem one_lt_query_bound {c : ℝ} (hc : 0 < c) (h : (n + 1) * c ^ 3 < (2 : ℝ) ^ n) :
    1 < 1 / c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 : c ^ 3 < (2 : ℝ) ^ n / (n + 1) := by rw [lt_div_iff₀ hn1]; linarith
  have h2 : (c ^ 3) ^ ((1 : ℝ) / 3) < ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  have h3 : (c ^ 3) ^ ((1 : ℝ) / 3) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  rw [h3] at h2
  calc (1 : ℝ) = 1 / c * c := by field_simp
    _ < 1 / c * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) := by gcongr

/-- info: 'WeldedTreesHeadlineVerification.one_lt_query_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.one_lt_query_bound

/-- **The explicit query bound says nothing for `n ≤ 169`:** there it is at most `1`, and every
algorithm counted makes `q ≥ 1` queries anyway. At `n = 170` it exceeds `1`. -/
theorem query_bound_explicit_range :
    (∀ n : ℕ, n ≤ 169 → 1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ 1) ∧
      1 < 1 / (18 * 10 ^ 15) * ((2 : ℝ) ^ 170 / (170 + 1)) ^ ((1 : ℝ) / 3) := by
  have hle : ∀ m : ℕ, m ≤ 169 → 2 ^ m ≤ (m + 1) * (18 * 10 ^ 15) ^ 3 := by decide +kernel
  refine ⟨fun m hm => query_bound_le_one (by norm_num) ?_, ?_⟩
  · exact_mod_cast hle m hm
  · have h := one_lt_query_bound (n := 170) (c := 18 * 10 ^ 15) (by norm_num) (by norm_num)
    exact_mod_cast h

/-- info: 'WeldedTreesHeadlineVerification.query_bound_explicit_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.query_bound_explicit_range

/-- **The adjacency-list query bound says nothing for `n ≤ 177`:** there it is at most `1`. At
`n = 178` it exceeds `1`. -/
theorem query_bound_adjacency_range :
    (∀ n : ℕ, n ≤ 177 → 1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ 1) ∧
      1 < 1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ 178 / (178 + 1)) ^ ((1 : ℝ) / 3) := by
  have hle : ∀ m : ℕ, m ≤ 177 → 2 ^ m ≤ (m + 1) * (108 * 10 ^ 15) ^ 3 := by decide +kernel
  refine ⟨fun m hm => query_bound_le_one (by norm_num) ?_, ?_⟩
  · exact_mod_cast hle m hm
  · have h := one_lt_query_bound (n := 178) (c := 108 * 10 ^ 15) (by norm_num) (by norm_num)
    exact_mod_cast h

/-- info: 'WeldedTreesHeadlineVerification.query_bound_adjacency_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.query_bound_adjacency_range

/-- **The explicit success bound of Theorem 1.1 says nothing for `n ≤ 157`:** there it is at least
`1` for every `q ≥ 1`. -/
theorem success_bound_explicit_ge_one (hn : n ≤ 157) {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ 6 * 10 ^ 15 * ((q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) + n * (q : ℝ) ^ 3 / 2 ^ n) := by
  have hr : (2 : ℝ) ^ ((n : ℝ) / 3) ≤ (2 : ℝ) ^ ((157 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (n : ℝ) ≤ 157 := by exact_mod_cast hn
      linarith)
  have h157 : (2 : ℝ) ^ ((157 : ℝ) / 3) ≤ 6 * 10 ^ 15 := by
    have hcube : ((2 : ℝ) ^ ((157 : ℝ) / 3)) ^ 3 = 2 ^ 157 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have : ((2 : ℝ) ^ ((157 : ℝ) / 3)) ^ 3 ≤ (6 * 10 ^ 15) ^ 3 := by
      rw [hcube]; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp this
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 1 / (6 * 10 ^ 15) ≤ (q : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  have h2 : 0 ≤ (n : ℝ) * (q : ℝ) ^ 3 / 2 ^ n := by positivity
  have h3 : (1 : ℝ) = 6 * 10 ^ 15 * (1 / (6 * 10 ^ 15)) := by norm_num
  rw [h3]
  gcongr
  linarith

/-- info: 'WeldedTreesHeadlineVerification.success_bound_explicit_ge_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.success_bound_explicit_ge_one

end LowerMain

/-! ## The upper bound and the tight pairing -/

section UpperMain

open QuantumQueryComplexity QuantumQueryProblems.WeldedTrees
open QuantumQueryProblems.WeldedTrees.Upper

variable {n : ℕ}

/-- A shortest walk, unfolded: a walk no longer than any other walk with the same ends. -/
theorem isShortestWalk_unfold (F : Label n → Color → Label n) (z e : Label n)
    (p : List (Label n)) :
    IsShortestWalk F z p e ↔
      IsWalk F z p e ∧ ∀ p' : List (Label n), IsWalk F z p' e → p.length ≤ p'.length :=
  Iff.rfl

/-- info: 'WeldedTreesHeadlineVerification.isShortestWalk_unfold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.isShortestWalk_unfold

/-- A shortest walk visits no label twice, its start included. -/
theorem check_IsShortestWalk_nodup {F : Label n → Color → Label n} {z e : Label n}
    {p : List (Label n)} (h : IsShortestWalk F z p e) : (z :: p).Nodup :=
  IsShortestWalk.nodup h

/-- info: 'WeldedTreesHeadlineVerification.check_IsShortestWalk_nodup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_IsShortestWalk_nodup

/-- Every entrance–exit walk has at least `2n + 1` steps. -/
theorem check_two_mul_add_one_le_length {F : Label n → Color → Label n} {e : Label n}
    (hF : IsWeldedTrees n F 0 e) {p : List (Label n)}
    (hp : IsWalk F 0 p e) : 2 * n + 1 ≤ p.length :=
  two_mul_add_one_le_length hF hp

/-- info: 'WeldedTreesHeadlineVerification.check_two_mul_add_one_le_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_two_mul_add_one_le_length

open scoped Classical in
/-- **Pathfinding with `⌊10⁴ (n + 1) 2^{n/3}⌋` adjacency-list queries** ([WT26, §1]). -/
theorem check_path_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊) :=
  Upper.path_finding n

/-- info: 'WeldedTreesHeadlineVerification.check_path_finding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.check_path_finding

set_option synthInstance.maxSize 4096 in
/-- **Exit finding with `10⁴ (n + 1)` adjacency-list queries.** -/
theorem check_exit_finding (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (Label n) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun l => l = e) (A.state (adjOf F) (10 ^ 4 * (n + 1))) :=
  Upper.exit_finding n

/-- info: 'WeldedTreesHeadlineVerification.check_exit_finding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.check_exit_finding

open scoped Classical in
/-- **Pathfinding with word queries**, six per adjacency-list query. -/
theorem check_path_finding_word (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A (6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)
          (oracleOf F) (fun p => IsShortestWalk F 0 p e) :=
  Upper.path_finding_word n

/-- info: 'WeldedTreesHeadlineVerification.check_path_finding_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_path_finding_word

open scoped Classical in
/-- **The tight pairing with the adjacency list.** -/
theorem check_pathfinding_tight_adjacency (hn : 16 ≤ n) :
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W),
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsShortestWalk F 0 p e)
          (A.state (adjOf F) ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) (q : ℕ), 1 ≤ q →
      (∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q)) →
      1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3) ≤ q :=
  Upper.pathfinding_tight_adjacency hn

/-- info: 'WeldedTreesHeadlineVerification.check_pathfinding_tight_adjacency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.check_pathfinding_tight_adjacency

/-- The budget `⌊10⁴ (n + 1) 2^{n/3}⌋` is at least `1`. -/
theorem one_le_pathBudget (n : ℕ) :
    1 ≤ ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ := by
  apply Nat.le_floor
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by positivity)
  have hn : (1 : ℝ) ≤ n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  push_cast
  calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ (10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3) := by gcongr; norm_num

/-- info: 'WeldedTreesHeadlineVerification.one_le_pathBudget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WeldedTreesHeadlineVerification.one_le_pathBudget

/-- **For `n ≤ 9` the pathfinding budget covers every port:** `⌊10⁴ (n + 1) 2^{n/3}⌋` is at least
`3 (M + 1)`, the number of entries of the adjacency list. -/
theorem ports_le_pathBudget (hn : n ≤ 9) :
    3 * (labelMax n + 1) ≤ ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ := by
  apply Nat.le_floor
  have hx : 0 ≤ (10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
  have hcube : ((10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 =
      10 ^ 12 * ((n : ℝ) + 1) ^ 3 * 2 ^ n := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 3)),
      ← Real.rpow_mul (by norm_num)]
    have h3 : (n : ℝ) / 3 * ((3 : ℕ) : ℝ) = n := by push_cast; ring
    rw [h3, Real.rpow_natCast]
    ring
  have hnat : ∀ m : ℕ, m ≤ 9 → (3 * (2 ^ (2 * m) + 1)) ^ 3 ≤ 10 ^ 12 * (m + 1) ^ 3 * 2 ^ m := by
    decide +kernel
  have key : (((3 * (labelMax n + 1) : ℕ) : ℝ)) ^ 3 ≤
      ((10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)) ^ 3 := by
    rw [hcube]
    have := hnat n hn
    simp only [labelMax]
    exact_mod_cast this
  exact (pow_le_pow_iff_left₀ (by positivity) hx (by norm_num)).mp key

/-- info: 'WeldedTreesHeadlineVerification.ports_le_pathBudget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.ports_le_pathBudget

/-- **For `n ≤ 7` the exit-finding budget covers every port:** `10⁴ (n + 1) ≥ 3 (M + 1)`. -/
theorem ports_le_exitBudget (hn : n ≤ 7) : 3 * (labelMax n + 1) ≤ 10 ^ 4 * (n + 1) := by
  have h : ∀ m : ℕ, m ≤ 7 → 3 * (2 ^ (2 * m) + 1) ≤ 10 ^ 4 * (m + 1) := by decide +kernel
  simpa [labelMax] using h n hn

/-- info: 'WeldedTreesHeadlineVerification.ports_le_exitBudget' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.ports_le_exitBudget

/-- **The worst-case hypothesis of the word lower bound can be met**, at every height: some
algorithm outputs an entrance–exit walk with probability at least `2/3` on every valid instance,
from `q ≥ 1` word queries. -/
theorem worstCase_hypothesis_met (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ wordSuccessProb A q (oracleOf F) (fun p => IsWalk F 0 p e) := by
  classical
  obtain ⟨W, hW, hD, A, hA⟩ := Upper.path_finding_word n
  refine ⟨W, hW, hD, A, 6 * ⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊, ?_,
    fun F e hF => (hA F e hF).trans ?_⟩
  · have := one_le_pathBudget n
    omega
  · exact goodProb_mono _ (fun p hp => hp.isWalk) _

/-- info: 'WeldedTreesHeadlineVerification.worstCase_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.worstCase_hypothesis_met

/-- **The average-case hypothesis can be met** at every height `n ≥ 2`. -/
theorem average_hypothesis_met (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Query n) (Word n) (List (Label n)) W) (q : ℕ), 1 ≤ q ∧
      2 / 3 ≤ avgWordSuccessProb (Dsing n (2 * n / 3)) A q oracleInput
        (fun σ p => IsWalk (nbLabel σ) 0 p (exitLabel σ)) := by
  obtain ⟨W, hW, hD, A, q, hq, hA⟩ := worstCase_hypothesis_met n
  exact ⟨W, hW, hD, A, q, hq, twoThirds_le_avg_of_worstCase hn A hA⟩

/-- info: 'WeldedTreesHeadlineVerification.average_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.average_hypothesis_met

/-- **The hypothesis of the adjacency-list lower bound can be met**, at every height. -/
theorem adjacency_hypothesis_met (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Label n × Fin 3) (Option (Label n)) (List (Label n)) W) (q : ℕ), 1 ≤ q ∧
      ∀ (F : Label n → Color → Label n) (e : Label n), IsWeldedTrees n F 0 e →
        2 / 3 ≤ goodProb A.readout (fun p => IsWalk F 0 p e) (A.state (adjOf F) q) := by
  classical
  obtain ⟨W, hW, hD, A, hA⟩ := Upper.path_finding n
  exact ⟨W, hW, hD, A, _, one_le_pathBudget n,
    fun F e hF => (hA F e hF).trans (goodProb_mono _ (fun p hp => hp.isWalk) _)⟩

/-- info: 'WeldedTreesHeadlineVerification.adjacency_hypothesis_met' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.adjacency_hypothesis_met

/-- **The gap between the two bounds is polynomial in `n`:** the upper bound's budget is at most
`1.08 · 10²¹ (n + 1)^{4/3}` times the adjacency-list lower bound. -/
theorem budget_le_gap_mul_lower (n : ℕ) :
    (⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ : ℝ) ≤
      108 * 10 ^ 19 * ((n : ℝ) + 1) ^ ((4 : ℝ) / 3) *
        (1 / (108 * 10 ^ 15) * ((2 : ℝ) ^ n / (n + 1)) ^ ((1 : ℝ) / 3)) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((n : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h3 : ((n : ℝ) + 1) ^ ((4 : ℝ) / 3) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hn1, Real.rpow_one]
  have h4 : 0 < ((n : ℝ) + 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn1 _
  calc (⌊(10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3)⌋₊ : ℝ)
      ≤ (10 : ℝ) ^ 4 * (n + 1) * (2 : ℝ) ^ ((n : ℝ) / 3) := Nat.floor_le (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hn1.le, h2, h3]
      field_simp

/-- info: 'WeldedTreesHeadlineVerification.budget_le_gap_mul_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms WeldedTreesHeadlineVerification.budget_le_gap_mul_lower

end UpperMain

end WeldedTreesHeadlineVerification
