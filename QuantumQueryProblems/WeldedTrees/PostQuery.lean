import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryComplexity.Quantum.PostQuery

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Classical queries after an algorithm (WT3)

The verifier of [WT26, Algorithm 3.9] runs a pathfinding algorithm, reads its output, and then
makes further queries chosen classically from that output. `exists_postQuery` realizes any such
post-processing as an actual algorithm of the library's model: from an algorithm `A` run with `q`
word-XOR queries, a list `qs o` of at most `K` queries for each output `o`, and an output map
`out`, it gives an algorithm `A'` on a larger finite workspace that makes `q + K` queries and whose
output is distributed as `out o (answers to qs o)` for `o` distributed as the output of `A`.

The algorithm `A'` is built before any input is fixed: it depends on `A`, `q`, `K`, `qs` and
`out` only, and the same `A'` works for every word-XOR input `x`. Its readout and its post-queries
are coherent functions of the final basis state of `A`, whose query registers are parked in the
extra workspace (by deferred measurement this is the classical procedure); unused query slots are
idle. The queries are non-adaptive given the output, which covers Algorithm 3.9, its relaxed
long-output form and the color recovery for label-only outputs (`Verifier.lean`).

The construction reuses the post-query schedule of the library
(`QuantumQueryComplexity.Quantum.PostQuery`: park, select, store, all basis permutations), with
the parked answer register and the answer slots starting at the zero word `some hotZero`, since
the word-XOR oracle acts on nonblank answers only (`wordPostAlg`).

This file is generic: it assumes nothing about welded trees.

## Main statements

* `exists_postQuery`: the algorithm `A'` with `q + K` queries and
  `Pr[G(out A')] = Pr[G(out o (x(qs o)))]` for every input `x` and relation `G`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {ι κ W O O' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]

section WordPost

open scoped Matrix

/-- Decidable equality on the workspace of the post-query wrapper with word answers (the default
instance search exceeds `synthInstance.maxSize` on this nested type); a local instance of this
section, passed explicitly in `exists_postQuery`. -/
local instance instDecidableEqPQWorkHot (K : ℕ) : DecidableEq (PQWork ι (Hot κ) W K) :=
  letI : DecidableEq (Fin K → Option (Hot κ)) := inferInstance
  inferInstance

/-- The `m`-th extra query for the output `o`: the `m`-th entry of `qs o` (`none` past its end,
an idle query). -/
private def wordPostSel (qs : O → List ι) (K : ℕ) (o : O) (m : Fin K) : Option ι :=
  (qs o)[(m : ℕ)]?

/-- The blank environment for word answers: the parked registers hold `(none, some 0)` and every
slot holds `some 0`, so the answer register holds `some 0` at every extra query. -/
private def wordPostBlank (K : ℕ) : Park ι (Hot κ) × (Fin K → Option (Hot κ)) :=
  ((none, some hotZero), fun _ => some hotZero)

/-- The answer to the extra query at the `m`-th entry of `l` (`0` past its end: an idle query
leaves the answer register at `some 0`). -/
private def wordPostAnswer (x : ι → Hot κ) (l : List ι) (m : ℕ) : Hot κ :=
  (l[m]?).elim hotZero x

/-- The slots after `j` extra queries. -/
private def wordPostSlots (x : ι → Hot κ) (l : List ι) (K j : ℕ) : Fin K → Option (Hot κ) :=
  fun m => some (if (m : ℕ) < j then wordPostAnswer x l m else hotZero)

/-- The answers read off the slots: the first `L` of them. -/
private def wordPostAnswers {K : ℕ} (L : ℕ) (sl : Fin K → Option (Hot κ)) : List (Hot κ) :=
  (List.ofFn fun m => (sl m).getD hotZero).take L

/-- **The post-query algorithm with word answers**: `A` for `q` queries, then the `K` extra
queries `qs o` for the output `o` of `A` read off the parked basis state, then `out o` applied to
the answers. -/
noncomputable def wordPostAlg (A : QAlg ι (Hot κ) O W) (q K : ℕ) (qs : O → List ι)
    (out : O → List (Hot κ) → O') : QAlg ι (Hot κ) O' (PQWork ι (Hot κ) W K) where
  init := splitVec (pqEquiv ι (Hot κ) W K) A.init (qBasis (wordPostBlank K))
  init_isQState := by
    change qNormSq _ = 1
    rw [qNormSq_splitVec, show qNormSq A.init = 1 from A.init_isQState, qNormSq_qBasis, one_mul]
  step := postStep A (wordPostSel qs K) q
  step_unitary := postStep_unitary A (wordPostSel qs K) q
  readout := fun p => out (pqOut A p) (wordPostAnswers (qs (pqOut A p)).length p.2.2.2.2)

private lemma pqEquiv_wordOracleMap (K : ℕ) (x : ι → Hot κ)
    (p : QBasis ι (Hot κ) (PQWork ι (Hot κ) W K)) :
    pqEquiv ι (Hot κ) W K (wordOracleMap x p)
      = (wordOracleMap x (pqEquiv ι (Hot κ) W K p).1, (pqEquiv ι (Hot κ) W K p).2) := by
  rcases p with ⟨_ | i, s, w, d⟩ <;> rfl

private lemma wordOracleMat_mulVec_splitVec_pqEquiv (K : ℕ) (x : ι → Hot κ)
    (φ : QBasis ι (Hot κ) W → ℂ) (ξ : Park ι (Hot κ) × (Fin K → Option (Hot κ)) → ℂ) :
    wordOracleMat x *ᵥ splitVec (pqEquiv ι (Hot κ) W K) φ ξ
      = splitVec (pqEquiv ι (Hot κ) W K) (wordOracleMat x *ᵥ φ) ξ := by
  funext p
  rw [wordOracleMat, wordOracleMat, qPerm_mulVec_apply, splitVec_apply, splitVec_apply,
    qPerm_mulVec_apply]
  change φ (pqEquiv ι (Hot κ) W K (wordOracleMap x p)).1
      * ξ (pqEquiv ι (Hot κ) W K (wordOracleMap x p)).2
    = φ (wordOracleMap x (pqEquiv ι (Hot κ) W K p).1) * ξ (pqEquiv ι (Hot κ) W K p).2
  rw [pqEquiv_wordOracleMap]

private lemma postQuery_wordOracleMat_mulVec_qBasis {W' : Type} [Fintype W'] [DecidableEq W']
    (x : ι → Hot κ) (p : QBasis ι (Hot κ) W') :
    wordOracleMat x *ᵥ qBasis p = qBasis (wordOracleMap x p) := by
  rw [wordOracleMat, qPerm_mulVec_qBasis]
  rfl

variable (A : QAlg ι (Hot κ) O W) (q K : ℕ) (qs : O → List ι) (out : O → List (Hot κ) → O')

private theorem wordPostAlg_wordState_of_lt (x : ι → Hot κ) :
    ∀ {t : ℕ}, t < q → wordState (wordPostAlg A q K qs out) x t
      = splitVec (pqEquiv ι (Hot κ) W K) (wordState A x t) (qBasis (wordPostBlank K))
  | 0, h => by
    change postStep A (wordPostSel qs K) q 0
      *ᵥ splitVec (pqEquiv ι (Hot κ) W K) A.init (qBasis (wordPostBlank K)) = _
    rw [postStep_of_lt A (wordPostSel qs K) q h, kronLift_mulVec_splitVec]
    rfl
  | t + 1, h => by
    rw [wordState, wordPostAlg_wordState_of_lt x (by omega)]
    change postStep A (wordPostSel qs K) q (t + 1) *ᵥ _ = _
    rw [postStep_of_lt A (wordPostSel qs K) q h, wordOracleMat_mulVec_splitVec_pqEquiv,
      kronLift_mulVec_splitVec]
    rfl

private theorem wordPostAlg_wordState_self (x : ι → Hot κ) :
    wordState (wordPostAlg A q K qs out) x q
      = qPerm (movePerm A (wordPostSel qs K) 0) *ᵥ (qPerm pqParkPerm *ᵥ
          splitVec (pqEquiv ι (Hot κ) W K) (wordState A x q) (qBasis (wordPostBlank K))) := by
  cases q with
  | zero =>
    change postStep A (wordPostSel qs K) 0 0
      *ᵥ splitVec (pqEquiv ι (Hot κ) W K) A.init (qBasis (wordPostBlank K)) = _
    rw [postStep_self, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronLift_mulVec_splitVec]
    rfl
  | succ q' =>
    rw [wordState, wordPostAlg_wordState_of_lt A (q' + 1) K qs out x (Nat.lt_succ_self _)]
    change postStep A (wordPostSel qs K) (q' + 1) (q' + 1) *ᵥ _ = _
    rw [postStep_self, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      wordOracleMat_mulVec_splitVec_pqEquiv, kronLift_mulVec_splitVec]
    rfl

/-- The image of a basis state `p` of `A` after `j` extra queries: the index register at the next
target, the answer register at `some 0`, `p` parked, the first `j` answers stored. -/
private def wordPostImage (x : ι → Hot κ) (j : ℕ) (p : QBasis ι (Hot κ) W) :
    QBasis ι (Hot κ) (PQWork ι (Hot κ) W K) :=
  (pqTarget (wordPostSel qs K) (A.readout p) j, some hotZero,
    (p.2.2, (p.1, p.2.1), wordPostSlots x (qs (A.readout p)) K j))

private lemma wordPostImage_injective (x : ι → Hot κ) (j : ℕ) :
    Function.Injective (wordPostImage A K qs x j) := by
  intro p p' h
  simp only [wordPostImage, Prod.mk.injEq] at h
  obtain ⟨_, _, hw, ⟨hi, hs⟩, _⟩ := h
  exact Prod.ext hi (Prod.ext hs hw)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma wordPostSlots_zero (x : ι → Hot κ) (l : List ι) :
    wordPostSlots x l K 0 = fun _ => some hotZero := by
  funext m
  simp [wordPostSlots]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma wordPostSlots_self (x : ι → Hot κ) (l : List ι) {j : ℕ} (h : j < K) :
    wordPostSlots x l K j ⟨j, h⟩ = some hotZero := by
  simp [wordPostSlots]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma wordPostSlots_update (x : ι → Hot κ) (l : List ι) {j : ℕ} (h : j < K) :
    Function.update (wordPostSlots x l K j) ⟨j, h⟩ (some (wordPostAnswer x l j))
      = wordPostSlots x l K (j + 1) := by
  funext m
  by_cases hm : m = ⟨j, h⟩
  · subst hm
    simp [wordPostSlots]
  · rw [Function.update_of_ne hm, wordPostSlots, wordPostSlots]
    have : (m : ℕ) ≠ j := fun hc => hm (Fin.ext hc)
    by_cases hlt : (m : ℕ) < j
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma wordPostSlots_of_le (x : ι → Hot κ) (l : List ι) {j : ℕ} (h : K ≤ j) :
    wordPostSlots x l K (j + 1) = wordPostSlots x l K j := by
  funext m
  have := m.isLt
  simp only [wordPostSlots]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- One extra query advances the image. -/
private lemma wordPostImage_step (x : ι → Hot κ) (j : ℕ) (p : QBasis ι (Hot κ) W) :
    movePerm A (wordPostSel qs K) (j + 1) (movePerm A (wordPostSel qs K) j
      (storePerm j (wordOracleMap x (wordPostImage A K qs x j p))))
      = wordPostImage A K qs x (j + 1) p := by
  rcases p with ⟨i₀, s₀, w⟩
  change moveMap A (wordPostSel qs K) (j + 1) (moveMap A (wordPostSel qs K) j
    (storeMap j (wordOracleMap x (wordPostImage A K qs x j (i₀, s₀, w))))) = _
  have hstore : storeMap j (wordOracleMap x (wordPostImage A K qs x j (i₀, s₀, w)))
      = (pqTarget (wordPostSel qs K) (A.readout (i₀, s₀, w)) j, some hotZero,
          (w, (i₀, s₀), wordPostSlots x (qs (A.readout (i₀, s₀, w))) K (j + 1))) := by
    by_cases hj : j < K
    · rw [wordPostImage, pqTarget_of_lt _ hj]
      cases hsel : wordPostSel qs K (A.readout (i₀, s₀, w)) ⟨j, hj⟩ with
      | none =>
        have hans : wordPostAnswer x (qs (A.readout (i₀, s₀, w))) j = hotZero := by
          rw [wordPostAnswer]
          rw [wordPostSel] at hsel
          rw [hsel]
          rfl
        change storeMap j (none, some hotZero,
          (w, (i₀, s₀), wordPostSlots x (qs (A.readout (i₀, s₀, w))) K j)) = _
        rw [storeMap, dite_eq_left hj]
        simp only
        rw [wordPostSlots_self K x _ hj, ← wordPostSlots_update K x _ hj, hans]
      | some i =>
        have hans : wordPostAnswer x (qs (A.readout (i₀, s₀, w))) j = x i := by
          rw [wordPostAnswer]
          rw [wordPostSel] at hsel
          rw [hsel]
          rfl
        change storeMap j (some i, optHotXor (some hotZero) (x i),
          (w, (i₀, s₀), wordPostSlots x (qs (A.readout (i₀, s₀, w))) K j)) = _
        rw [storeMap, dite_eq_left hj]
        simp only [optHotXor_some, hotZero_hotXor]
        rw [wordPostSlots_self K x _ hj, ← wordPostSlots_update K x _ hj, hans]
    · rw [wordPostImage, pqTarget_of_le _ (by omega)]
      change storeMap j (none, some hotZero,
          (w, (i₀, s₀), wordPostSlots x (qs (A.readout (i₀, s₀, w))) K j)) = _
      rw [storeMap, dite_eq_right hj, wordPostSlots_of_le K x _ (by omega)]
  rw [hstore]
  simp only [moveMap, pqOut]
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  rfl

/-- **The invariant of the classical phase**: after `q + j` queries the state is the state of `A`
after `q` queries, transported basis state by basis state along `wordPostImage`. -/
private theorem wordPostAlg_wordState_add (x : ι → Hot κ) :
    ∀ j : ℕ, wordState (wordPostAlg A q K qs out) x (q + j)
      = ∑ p, (wordState A x q) p • qBasis (wordPostImage A K qs x j p)
  | 0 => by
    rw [Nat.add_zero, wordPostAlg_wordState_self, splitVec_qBasis_eq_sum, Matrix.mulVec_sum,
      Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, qPerm_mulVec_qBasis, qPerm_mulVec_qBasis]
    rcases p with ⟨i, s, w⟩
    have hpt : movePerm A (wordPostSel qs K) 0
        (pqParkPerm ((pqEquiv ι (Hot κ) W K).symm ((i, s, w), wordPostBlank K)))
        = wordPostImage A K qs x 0 (i, s, w) := by
      change moveMap A (wordPostSel qs K) 0
        (pqParkMap ((pqEquiv ι (Hot κ) W K).symm ((i, s, w), wordPostBlank K))) = _
      simp only [moveMap, pqParkMap, wordPostImage, wordPostSlots_zero, pqEquiv, wordPostBlank,
        pqOut, Equiv.coe_fn_symm_mk]
      rw [Equiv.swap_apply_left]
    rw [hpt]
  | j + 1 => by
    rw [show q + (j + 1) = q + j + 1 by ring, wordState, wordPostAlg_wordState_add x j]
    change postStep A (wordPostSel qs K) q (q + j + 1) *ᵥ _ = _
    rw [postStep_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, postQuery_wordOracleMat_mulVec_qBasis,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qPerm_mulVec_qBasis, qPerm_mulVec_qBasis,
      qPerm_mulVec_qBasis, wordPostImage_step]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma wordPostAnswers_wordPostSlots (x : ι → Hot κ) (l : List ι) (hl : l.length ≤ K) :
    wordPostAnswers l.length (wordPostSlots x l K K) = l.map x := by
  apply List.ext_getElem
  · simp [wordPostAnswers]
    omega
  · intro n h₁ h₂
    rw [List.length_map] at h₂
    simp [wordPostAnswers, wordPostSlots, wordPostAnswer, List.getElem?_eq_getElem h₂]

private lemma wordPostAlg_readout_wordPostImage (hK : ∀ o, (qs o).length ≤ K) (x : ι → Hot κ)
    (p : QBasis ι (Hot κ) W) :
    (wordPostAlg A q K qs out).readout (wordPostImage A K qs x K p)
      = out (A.readout p) ((qs (A.readout p)).map x) := by
  change out (A.readout p) (wordPostAnswers (qs (A.readout p)).length
    (wordPostSlots x (qs (A.readout p)) K K)) = _
  rw [wordPostAnswers_wordPostSlots K x _ (hK _)]

/-- **The post-query algorithm with word answers succeeds as the post-processed `A`.** -/
theorem wordPostAlg_wordSuccessProb (hK : ∀ o, (qs o).length ≤ K) (x : ι → Hot κ)
    (G : O' → Prop) [DecidablePred G] :
    wordSuccessProb (wordPostAlg A q K qs out) (q + K) x G
      = wordSuccessProb A q x (fun o => G (out o ((qs o).map x))) := by
  rw [wordSuccessProb, wordSuccessProb, goodProb, wordPostAlg_wordState_add,
    qProb_sum_smul_qBasis _ _ (wordPostImage_injective A K qs x K), goodProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wordPostAlg_readout_wordPostImage A q K qs out hK]
  simp only [decide_eq_true_eq]

end WordPost

/-- **Classical queries after an algorithm.** For an algorithm `A` run with `q` word-XOR queries,
a choice of at most `K` further queries `qs o` for each output `o`, and an output map `out` reading
`o` and the answers, there is an algorithm `A'` (on a larger finite workspace, independent of the
input) that makes `q + K` queries and, for every input `x` and every relation `G` on its outputs,
succeeds with the probability that `out o (x (qs o))` satisfies `G` for the output `o` of `A`. -/
theorem exists_postQuery (A : QAlg ι (Hot κ) O W) (q K : ℕ) (qs : O → List ι)
    (hK : ∀ o, (qs o).length ≤ K) (out : O → List (Hot κ) → O') :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (A' : QAlg ι (Hot κ) O' W'),
      ∀ (x : ι → Hot κ) (G : O' → Prop) [DecidablePred G],
        wordSuccessProb A' (q + K) x G =
          wordSuccessProb A q x (fun o => G (out o ((qs o).map x))) := by
  exact ⟨PQWork ι (Hot κ) W K, inferInstance, instDecidableEqPQWorkHot K,
    wordPostAlg A q K qs out, fun x G _ => wordPostAlg_wordSuccessProb A q K qs out hK x G⟩

end QuantumQueryProblems.WeldedTrees
