import QuantumQueryComplexity.PredictionTree
import QuantumQueryComplexity.Promise.HasDual
import QuantumQueryComplexity.Quantum.UniformHasDual
import QuantumQueryComplexity.Quantum.Plurality
import QuantumQueryComplexity.Quantum.Padding
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.ReadAll

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Bounded enumeration [AL, Theorem 11]

Given oracle access to `x : ι → σ`, a marking predicate `mark : ι → σ → Bool` and a cap `t`,
**bounded enumeration** returns the marked positions of `x` together with their letters when
there are at most `t` of them, and reports overflow otherwise (`enumUpTo`). This is the paper's
Theorem 11, with the letters returned along with the positions.

The paper proves it by repeated quantum search with a decreasing schedule. Here it follows from
the library's prediction-tree dual instead (`QuantumQueryComplexity.PredTree`): the classical
scan that reads `x` in a fixed order, predicts every letter to be unmarked and stops at the
`(t + 1)`-st marked letter visits at most `N = |ι|` positions and meets at most `t + 1`
mispredictions, so `enumUpTo` has an adversary dual of cost `8 √(N (t + 1))`
(`hasDual_enumUpTo`). The library's uniform extraction turns the dual into an algorithm with error
`1/16` and `⌊8192 (1 + 8 √(N (t + 1)))⌋` queries, for every finite promise
(`exists_enum_alg`). This is stronger than the paper's `Õ(√(tN))` at success `9/10`: there is no
logarithmic factor, which is what Proposition 14 needs. Plurality amplification gives error
`2^{-s}` with `4s` times the queries (`exists_alg_amplify`, `theorem_11`).

The scan tree is built from reusable pieces (`scanTree` with its exact output, visits and
mispredictions), so that the adjacency-array enumeration of `LearnArray` can run two scans in
sequence, each in its own layer.

## Main definitions and results

* `markedSet`, `enumUpTo`, `enumBudget`.
* `scanTree`, `scanTree_eval`, `scanTree_visits_le`, `scanTree_unpreds_le`.
* `hasDual_enumUpTo`: the adversary dual of cost `8 √(N (t + 1))`.
* `exists_alg_of_hasDualOn`: an algorithm with error `1/16` and `⌊8192 (1 + c)⌋` queries from a
  promise dual of cost `c`.
* `exists_enum_alg`, `theorem_11`: bounded enumeration at error `1/16`, and at error `2^{-s}`.
* `exists_alg_amplify`: plurality amplification from error `1/16` to `2^{-s}`, for any output
  type.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open QuantumQueryComplexity Finset

/-! ## The scan tree -/

section Scan

variable {ι σ J O : Type}

/-- The label of the letter `s` at position `i` in a scan: the letter itself when it is marked,
and `none` otherwise. -/
def scanLab (mark : ι → σ → Bool) (i : ι) (s : σ) : Option σ :=
  if mark i s then some s else none

/-- The marked positions of the list `l`, in order, with their letters in `x`. -/
def markedList (mark : ι → σ → Bool) (x : ι → σ) (l : List ι) : List (ι × σ) :=
  (l.filter fun i => mark i (x i)).map fun i => (i, x i)

/-- **The scan tree** in layer `j`. It reads the positions of `l` in order, labels each letter by
`scanLab` and predicts the label `none` (unmarked). The marked letters read so far are kept in
`acc` (most recent first). At a marked letter beyond the first `t` it stops with `abort`; at the
end of `l` it continues with `k` applied to the marked letters in scan order. -/
def scanTree (j : J) (mark : ι → σ → Bool) (t : ℕ) (abort : O)
    (k : List (ι × σ) → PredTree ι σ (Option σ) J O) :
    List ι → List (ι × σ) → PredTree ι σ (Option σ) J O
  | [], acc => k acc.reverse
  | i :: l, acc => .query i (scanLab mark i) (some none) j fun
      | none => scanTree j mark t abort k l acc
      | some s => if acc.length < t then scanTree j mark t abort k l ((i, s) :: acc)
          else .leaf abort

variable (j : J) (mark : ι → σ → Bool) (t : ℕ) (abort : O)
  (k : List (ι × σ) → PredTree ι σ (Option σ) J O)

/-- **The output of the scan**: `k` of all the marked letters if there are at most `t` of them in
total, and `abort` otherwise. -/
theorem scanTree_eval (x : ι → σ) :
    ∀ (l : List ι) (acc : List (ι × σ)), acc.length ≤ t →
      (scanTree j mark t abort k l acc).eval x =
        if acc.length + (markedList mark x l).length ≤ t then
          (k (acc.reverse ++ markedList mark x l)).eval x else abort
  | [], acc, h => by simp [scanTree, markedList, h]
  | i :: l, acc, h => by
      by_cases hm : mark i (x i) = true
      · have hlab : scanLab mark i (x i) = some (x i) := by simp [scanLab, hm]
        have hml : markedList mark x (i :: l) = (i, x i) :: markedList mark x l := by
          simp [markedList, hm]
        rw [scanTree, PredTree.eval_query, hlab, hml]
        by_cases hlt : acc.length < t
        · simp only [hlt, ↓reduceIte]
          rw [scanTree_eval x l ((i, x i) :: acc) (by simpa using hlt)]
          simp [Nat.add_assoc, Nat.add_comm 1]
        · simp only [hlt, ↓reduceIte, PredTree.eval_leaf, List.length_cons]
          rw [ite_eq_right_iff.mpr]
          intro h'
          omega
      · have hlab : scanLab mark i (x i) = none := by simp [scanLab, hm]
        have hml : markedList mark x (i :: l) = markedList mark x l := by
          simp [markedList, hm]
        rw [scanTree, PredTree.eval_query, hlab, hml]
        exact scanTree_eval x l acc h

/-- **Visits of the scan**: the scan itself visits at most `l.length` nodes, all in layer `j`. -/
theorem scanTree_visits_le [DecidableEq J] (j₀ : J) (x : ι → σ) {B : ℕ}
    (hk : ∀ r, (k r).visits j₀ x ≤ B) :
    ∀ (l : List ι) (acc : List (ι × σ)),
      (scanTree j mark t abort k l acc).visits j₀ x ≤ (if j = j₀ then l.length else 0) + B
  | [], acc => by simpa [scanTree] using hk _
  | i :: l, acc => by
      rw [scanTree, PredTree.visits]
      have ih := scanTree_visits_le j₀ x hk l
      rcases hlab : scanLab mark i (x i) with _ | s
      · dsimp only
        have := ih acc
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte, List.length_cons] at this ⊢
          omega
        · simp only [hj, ↓reduceIte] at this ⊢
          omega
      · dsimp only
        by_cases hlt : acc.length < t
        · have := ih ((i, s) :: acc)
          by_cases hj : j = j₀
          · simp only [hlt, hj, ↓reduceIte, List.length_cons] at this ⊢
            omega
          · simp only [hlt, hj, ↓reduceIte] at this ⊢
            omega
        · by_cases hj : j = j₀
          · simp only [hlt, hj, ↓reduceIte, List.length_cons, PredTree.visits_leaf]
            omega
          · simp only [hlt, hj, ↓reduceIte, PredTree.visits_leaf]
            omega

/-- **Mispredictions of the scan**: the scan itself meets at most `t + 1 - acc.length`
mispredictions, all in layer `j`. -/
theorem scanTree_unpreds_le [DecidableEq J] [DecidableEq σ] (j₀ : J) (x : ι → σ) {B : ℕ}
    (hk : ∀ r, (k r).unpreds j₀ x ≤ B) :
    ∀ (l : List ι) (acc : List (ι × σ)), acc.length ≤ t →
      (scanTree j mark t abort k l acc).unpreds j₀ x
        ≤ (if j = j₀ then t + 1 - acc.length else 0) + B
  | [], acc, _ => by simpa [scanTree] using (hk _).trans (Nat.le_add_left _ _)
  | i :: l, acc, h => by
      rw [scanTree, PredTree.unpreds]
      have ih := scanTree_unpreds_le j₀ x hk l
      rcases hlab : scanLab mark i (x i) with _ | s
      · have := ih acc h
        have hu : PredTree.unpred (some (none : Option σ)) none = false := by
          simp [PredTree.unpred]
        simp only [hu, Bool.false_eq_true, and_false, ↓reduceIte, zero_add]
        exact this
      · have hu : PredTree.unpred (some (none : Option σ)) (some s) = true := by
          simp [PredTree.unpred]
        simp only [hu, and_true]
        by_cases hlt : acc.length < t
        · have := ih ((i, s) :: acc) (by simpa using hlt)
          by_cases hj : j = j₀
          · simp only [hlt, hj, ↓reduceIte, List.length_cons] at this ⊢
            omega
          · simp only [hlt, hj, ↓reduceIte] at this ⊢
            omega
        · by_cases hj : j = j₀
          · simp only [hlt, hj, ↓reduceIte, PredTree.unpreds]
            omega
          · simp only [hlt, hj, ↓reduceIte, PredTree.unpreds]
            omega

end Scan

/-! ## Bounded enumeration -/

section Enum

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The marked positions of `x`. -/
def markedSet (mark : ι → σ → Bool) (x : ι → σ) : Finset ι :=
  univ.filter fun i => mark i (x i)

/-- **Bounded enumeration** [AL, Theorem 11]: the marked positions of `x` with their letters when
there are at most `t` of them, and `none` (overflow) otherwise. -/
def enumUpTo (mark : ι → σ → Bool) (t : ℕ) (x : ι → σ) : Option (Finset (ι × σ)) :=
  if (markedSet mark x).card ≤ t then some ((markedSet mark x).image fun i => (i, x i))
  else none

/-- The query budget of bounded enumeration over `N` positions with cap `t`:
`⌊8192 (1 + 8 √(N (t + 1)))⌋`. -/
noncomputable def enumBudget (N t : ℕ) : ℕ :=
  ⌊8192 * (1 + 8 * Real.sqrt ((N : ℝ) * ((t : ℝ) + 1)))⌋₊

/-- The scan over all positions, as a prediction tree with one layer. -/
noncomputable def enumTree (mark : ι → σ → Bool) (t : ℕ) :
    PredTree ι σ (Option σ) Unit (Option (Finset (ι × σ))) :=
  scanTree () mark t none (fun r => .leaf (some r.toFinset)) (univ : Finset ι).toList []

private lemma markedList_univ (mark : ι → σ → Bool) (x : ι → σ) :
    (markedList mark x (univ : Finset ι).toList).length = (markedSet mark x).card ∧
      (markedList mark x (univ : Finset ι).toList).toFinset
        = (markedSet mark x).image fun i => (i, x i) := by
  have hnd : ((univ : Finset ι).toList.filter fun i => mark i (x i)).Nodup :=
    (Finset.nodup_toList _).filter _
  have htf : ((univ : Finset ι).toList.filter fun i => mark i (x i)).toFinset
      = markedSet mark x := by
    ext i
    simp [markedSet]
  constructor
  · rw [markedList, List.length_map, ← List.toFinset_card_of_nodup hnd, htf]
  · rw [markedList, ← htf]
    ext p
    simp

theorem enumTree_eval (mark : ι → σ → Bool) (t : ℕ) (x : ι → σ) :
    (enumTree mark t).eval x = enumUpTo mark t x := by
  obtain ⟨hlen, hset⟩ := markedList_univ mark x
  rw [enumTree, scanTree_eval _ _ _ _ _ x _ [] (Nat.zero_le _)]
  simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, PredTree.eval_leaf,
    hlen, hset, enumUpTo]

/-- **The adversary dual of bounded enumeration**: cost `8 √(N (t + 1))` with `N = |ι|`, from the
scan tree with at most `N` visits and at most `t + 1` mispredictions. -/
theorem hasDual_enumUpTo (mark : ι → σ → Bool) (t : ℕ) :
    HasDual (enumUpTo mark t)
      (8 * Real.sqrt ((Fintype.card ι : ℝ) * ((t : ℝ) + 1))) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hconst : ∀ x y : ι → σ, enumUpTo mark t x = enumUpTo mark t y := by
      intro x y
      have hx : ∀ z : ι → σ, markedSet mark z = ∅ := fun z => Finset.eq_empty_of_isEmpty _
      simp [enumUpTo, hx]
    refine (hasDual_const hconst).mono ?_
    rw [h0]
    simp
  · have hvis : ∀ x (j : Unit), ((enumTree mark t).visits j x : ℝ) ≤ Fintype.card ι := by
      intro x j
      have h := scanTree_visits_le () mark t none (fun r => .leaf (some r.toFinset)) j x
        (B := 0) (fun r => by simp) (univ : Finset ι).toList []
      simp only [↓reduceIte, add_zero, Finset.length_toList, card_univ] at h
      exact_mod_cast h
    have hunp : ∀ x (j : Unit), ((enumTree mark t).unpreds j x : ℝ) ≤ (t : ℝ) + 1 := by
      intro x j
      have h := scanTree_unpreds_le () mark t none (fun r => .leaf (some r.toFinset)) j x
        (B := 0) (fun r => by simp [PredTree.unpreds]) (univ : Finset ι).toList []
        (Nat.zero_le _)
      simp only [↓reduceIte, add_zero, List.length_nil, Nat.sub_zero] at h
      exact_mod_cast h
    have hd := PredTree.hasDual_eval_layered' (enumTree mark t)
      (T := fun _ => (Fintype.card ι : ℝ)) (G := fun _ => (t : ℝ) + 1)
      (fun _ => by exact_mod_cast hpos) (fun _ => by positivity) hvis hunp
    rw [Fintype.sum_unique] at hd
    exact hd.ofEq (enumTree_eval mark t)

/-! ## From a dual to an algorithm -/

/-- **An algorithm from a promise dual**: a dual of cost `c` gives an algorithm with error `1/16`
and `⌊8192 (1 + c)⌋` queries (the library's uniform extraction, padded to this budget). -/
theorem exists_alg_of_hasDualOn {X O : Type} [Fintype X] [DecidableEq O] [Nonempty O]
    {read : X → ι → σ} {f : X → O} {c : ℝ} (h : HasDualOn read f c) (hc : 0 ≤ c) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A ⌊8192 * (1 + c)⌋₊ read f (1 / 16) := by
  obtain ⟨K, hK, P, hP⟩ := h
  let _ := hK
  let _ := Classical.decEq K
  obtain ⟨q, hq, hqle⟩ := exists_algorithm_of_dualPairOn_uniform P hP hc
  have hle : q ≤ ⌊8192 * (1 + c)⌋₊ := by
    apply Nat.le_floor
    simpa [uniformExtractionConstant] using hqle
  exact queryCounts_upward hq hle

/-- **Bounded enumeration** [AL, Theorem 11] at error `1/16`: one algorithm, for any promise
`X` read through `read`, returns `enumUpTo mark t` of the reading with `enumBudget N t`
queries, `N = |ι|`. -/
theorem exists_enum_alg {X : Type} [Fintype X] (read : X → ι → σ) (mark : ι → σ → Bool)
    (t : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (Finset (ι × σ))) W),
      ComputesWithErrorOn A (enumBudget (Fintype.card ι) t) read
        (fun x => enumUpTo mark t (read x)) (1 / 16) := by
  classical
  exact exists_alg_of_hasDualOn ((hasDual_enumUpTo mark t).restrictToOn read) (by positivity)

/-! ## Amplification -/

private lemma amplify_error_le (s : ℕ) :
    (1 + 1 / 16 : ℝ) ^ (4 * s) / 2 ^ ((4 * s - 1 + 2) / 2) ≤ (1 / 2) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · norm_num
  have hexp : (4 * s - 1 + 2) / 2 = 2 * s := by omega
  rw [hexp, pow_mul, pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) s

/-- **Plurality amplification, for any output type**: an algorithm with error `1/16` and `q`
queries gives one with error `2^{-s}` and `4 s q` queries, `s ≥ 1`. The outputs are first
recoded into the finite range of `f`, where the library's plurality amplification applies. -/
theorem exists_alg_amplify {X O : Type} [Fintype X] [DecidableEq O] [Nonempty O]
    {read : X → ι → σ} {f : X → O} {q : ℕ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A q read f (1 / 16))
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      ComputesWithErrorOn A (4 * s * q) read f ((1 / 2) ^ s) := by
  classical
  obtain ⟨W, hW, hW', A, hA⟩ := h
  set S : Finset O := univ.image f with hS
  let r : O → Option {o // o ∈ S} := fun o => if h : o ∈ S then some ⟨o, h⟩ else none
  let b : Option {o // o ∈ S} → O := fun z => z.elim (Classical.arbitrary O) Subtype.val
  have hbr : ∀ x, b (r (f x)) = f x := by
    intro x
    have hx : f x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    simp [r, b, hx]
  have h1 : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option {o // o ∈ S}) W),
      ComputesWithErrorOn A q read (fun x => r (f x)) (1 / 16) :=
    ⟨W, hW, hW', A.postcomp r, hA.postcomp r⟩
  obtain ⟨W₂, hW₂, hW₂', A₂, hA₂⟩ := amplify_plurality h1 (4 * s - 1)
  have hk : 4 * s - 1 + 1 = 4 * s := by omega
  rw [hk] at hA₂
  have hA₃ := (hA₂.postcomp b).mono (amplify_error_le s)
  refine ⟨W₂, hW₂, hW₂', A₂.postcomp b, ?_⟩
  rw [mul_comm (4 * s) q] at hA₃ ⊢
  simpa only [hbr] using hA₃

/-- **Theorem 11** [AL]: bounded enumeration with error `2^{-s}` for every `s ≥ 1`, with
`4 s · enumBudget N t` queries. -/
theorem theorem_11 {X : Type} [Fintype X] (read : X → ι → σ) (mark : ι → σ → Bool) (t : ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (Finset (ι × σ))) W),
      ComputesWithErrorOn A (4 * s * enumBudget (Fintype.card ι) t) read
        (fun x => enumUpTo mark t (read x)) ((1 / 2) ^ s) :=
  exists_alg_amplify (exists_enum_alg read mark t) hs

end Enum

end QuantumQueryProblems.MinimumCut.Upper
