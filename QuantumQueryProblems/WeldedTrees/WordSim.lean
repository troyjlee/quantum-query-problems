import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryComplexity.Quantum.PostQuery
import QuantumQueryComplexity.Quantum.RunWith

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
-- The simulator's basis is a deep product type; instance search for it needs a larger size limit.
set_option synthInstance.maxSize 512

/-!
# Simulating value queries by word-XOR queries (WT9)

An algorithm of the library's standard model makes value queries `|i, ⊥⟩ ↔ |i, y i⟩` (the swap
oracle `oracleMap`, run by `QAlg.state`) to an input `y : ι' → σ`. Suppose every value `y i` is a
fixed function of `k` word answers of another input `x : ι → Hot κ`: `y i = d i (x (e i 0), …,
x (e i (k − 1)))`. Then each value query can be simulated by `2k` word-XOR queries to `x`: `k`
queries compute the answers `x (e i j)` into zeroed scratch words, a basis permutation swaps
`d i (answers)` into the value answer register, and `k` more queries uncompute the scratch words.

`exists_wordSim` states this for an arbitrary algorithm `A`: one algorithm `B` (on a larger finite
workspace, built from `A`, `e` and `d` before any input is fixed) whose output after `2kq` word
queries to `x` is distributed exactly as the output of `A` after `q` value queries to `y`, for
every `q`, every `x` and every relation on outputs.

The welded trees value oracle (`k = 1`) and adjacency-list oracle (`k = 3`) are instances
(`Lower/OracleModels.lean`). This file is generic: it assumes nothing about welded trees.

## The construction (namespace `WordSim`)

`B` keeps `A`'s whole basis state (index, answer and workspace) in its workspace, together with
`k` scratch words. A vector of `A` is embedded (`embedded`) as a parked state: `B`'s own query
registers idle (`none`) and every scratch word zero.

* `WordSim.call e x j`: one word-XOR query on scratch word `j`, framed by the free basis
  permutation `route e j` that moves `A`'s index (mapped by `e · j`) and scratch word `j` into the
  query registers and back. On a parked state it XORs `x (e i j)` into scratch word `j`
  (`call_parked`).
* `WordSim.block e x d = gather⁻¹ ∘ decode ∘ gather`: `gather` makes `k` calls (fetching all
  answers into zeroed scratch words), `decode` applies `A`'s swap oracle to the table computed from
  the scratch words (a free basis permutation), and `gather⁻¹` makes `k` more calls. On a parked
  state with zeroed scratch words it is exactly `A`'s value query to `table e x d`
  (`block_basis`, `block_vector`); on nonzero scratch words it need not be.
* `WordSim.block_real`: the block is realized by a fixed routine of `2k` word-XOR queries whose
  entry gate is a basis permutation `p` (`Realizes`).
* `WordSim.uniform_simulation`: `B` interleaves the routine with `A`'s unitaries (`clockStep`):
  at a block boundary it applies the routine's last gate, `A`'s next unitary (lifted to the larger
  space), and the routine's entry gate. After `2kq` word queries its state is not itself parked:
  it is the entry gate `p` of the next block (which already loads the query registers) applied to
  the embedding of `A`'s state after `q` value queries (`boundary`). The readout undoes `p` before
  reading `A`'s basis state (`primed_prob`).

`0 < k` is needed: `B` is fixed for every `q`, and with `k = 0` the left side would not depend on
`q`.

## Main statements

* `exists_wordSim`: for `0 < k`, an algorithm `B` with
  `Pr[G(out B after 2kq word queries to x)] = Pr[G(out A after q value queries to y)]`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity Matrix
open scoped Matrix

namespace WordSim

/-! In this section `I` indexes the word input, `J` the value input, `K` the word alphabet, `S` the
value alphabet and `W` the value algorithm's workspace. -/

variable {I J K S W O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W]
variable {k : ℕ}

/-- The simulator's workspace: a basis state of the value algorithm and `k` scratch words. -/
abbrev Work (J S W K : Type) (k : ℕ) :=
  QBasis J S W × (Fin k → Option (Hot K))

/-- The simulator's basis: word-query registers and the workspace `Work`. -/
abbrev Physical (I J K S W : Type) (k : ℕ) := QBasis I (Hot K) (Work J S W K k)

variable (e : J → Fin k → I) (x : I → Hot K) (d : J → (Fin k → Hot K) → S)

/-- Exchange the word-query registers with (the value index mapped by `e · j`, scratch word `j`). -/
def aim (j : Fin k) (p : Physical I J K S W k) : Physical I J K S W k :=
  (Equiv.swap none (p.2.2.1.1.map fun i => e i j) p.1, p.2.2.2 j,
   p.2.2.1, Function.update p.2.2.2 j p.2.1)

/-- `aim e j` as a permutation (it is an involution). -/
def route (j : Fin k) : Equiv.Perm (Physical I J K S W k) :=
  Function.Involutive.toPerm (aim e j) (by
    rintro ⟨i, t, p, ws⟩
    simp [aim, Function.update_idem])

/-- One word-XOR query on scratch word `j`, framed by the free change of registers `route e j`. -/
def call (j : Fin k) : Equiv.Perm (Physical I J K S W k) :=
  ((route e j).trans (wordOraclePerm x)).trans (route e j)

/-- A parked state: idle query registers, value basis state `p`, scratch words `s`. -/
def parked (p : QBasis J S W) (s : Fin k → Hot K) : Physical I J K S W k :=
  (none, none, p, fun j => some (s j))

/-- The word answer for slot `j` at value index `i` (`hotZero` at the idle index). -/
def fetched (i : Option J) (j : Fin k) : Hot K := i.elim hotZero fun a => x (e a j)

lemma xor_zero (s : Hot K) : hotXor s hotZero = s := by
  funext b
  simp

/-- One call XORs the word answer for slot `j` into scratch word `j` of a parked state. -/
theorem call_parked (j : Fin k) (p : QBasis J S W) (s : Fin k → Hot K) :
    call e x j (parked p s) =
      parked p (Function.update s j (hotXor (s j) (fetched e x p.1 j))) := by
  rcases p with ⟨i, t, w⟩
  change aim e j (wordOracleMap x (aim e j (parked (i, t, w) s))) = _
  cases i
  · simp only [aim, wordOracleMap, parked, Option.map_none, Equiv.swap_self, Equiv.refl_apply,
      Function.update_self, Function.update_idem, Function.update_eq_self, fetched,
      Option.elim_none, xor_zero]
  · simp only [aim, wordOracleMap, parked, Option.map_some, Equiv.swap_apply_left, optHotXor_some,
      Equiv.swap_apply_right, Function.update_self, Function.update_idem, fetched,
      Option.elim_some, Prod.mk.injEq, true_and]
    funext m
    by_cases h : m = j <;> simp [h]

/-- Read slots `0, …, m − 1` in order. -/
def gather : ℕ → Equiv.Perm (Physical I J K S W k)
  | 0 => Equiv.refl _
  | m + 1 => if h : m < k then (gather m).trans (call e x ⟨m, h⟩) else gather m

/-- The scratch words after reading the first `m` slots into zeroed words. -/
def slotPrefix (i : Option J) (m : ℕ) (j : Fin k) : Hot K :=
  if j.val < m then fetched e x i j else hotZero

theorem gather_prefix (p : QBasis J S W) (m : ℕ) (h : m ≤ k) :
    gather e x m (parked p (fun _ => hotZero)) = parked p (slotPrefix e x p.1 m) := by
  induction m with
  | zero =>
    change parked p (fun _ => hotZero) = _
    congr 1
  | succ m ih =>
    have hm : m < k := by omega
    simp only [gather, dite_eq_left hm, Equiv.trans_apply, ih (by omega), call_parked]
    congr 1
    funext j
    by_cases hj : j = ⟨m, hm⟩
    · subst j; simp [slotPrefix]
    · rw [Function.update_of_ne hj]
      have : j.val ≠ m := fun he => hj (Fin.ext he)
      simp only [slotPrefix, show (j.val < m + 1) ↔ j.val < m by omega]

theorem gather_all (p : QBasis J S W) :
    gather e x k (parked p (fun _ => hotZero)) = parked p (fetched e x p.1) := by
  rw [gather_prefix e x p k le_rfl]
  congr 1
  funext j; simp [slotPrefix, j.isLt]

/-- Apply the value algorithm's swap oracle for the table decoded from the scratch words. -/
def middle (p : Physical I J K S W k) : Physical I J K S W k :=
  (p.1, p.2.1, oracleMap (fun i => d i fun j => (p.2.2.2 j).getD hotZero) p.2.2.1, p.2.2.2)

/-- `middle d` as a permutation (it is an involution); it makes no query. -/
def decode : Equiv.Perm (Physical I J K S W k) :=
  Function.Involutive.toPerm (middle d) (by
    rintro ⟨i, t, p, s⟩
    simp [middle, oracleMap_involutive _ p])

/-- The value input read from the word input: `i ↦ d i (j ↦ x (e i j))`. -/
def table (i : J) : S := d i (fun j => x (e i j))

theorem middle_gathered (p : QBasis J S W) :
    decode (I := I) d (parked p (fetched e x p.1)) =
      parked (oracleMap (table e x d) p) (fetched e x (oracleMap (table e x d) p).1) := by
  rcases p with ⟨_ | i, t, w⟩ <;> rfl

/-- **One simulated value query**: gather, decode, ungather (`2k` word-XOR queries). -/
def block : Equiv.Perm (Physical I J K S W k) :=
  ((gather e x k).trans (decode d)).trans (gather e x k).symm

/-- On a parked state with zeroed scratch words, the block is the value query to `table e x d`. -/
theorem block_basis (p : QBasis J S W) :
    block e x d (parked p (fun _ => hotZero)) =
      parked (oracleMap (table e x d) p) (fun _ => hotZero) := by
  change (gather e x k).symm _ = _
  apply (gather e x k).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, gather_all, middle_gathered]

/-- A value-algorithm vector, parked with zeroed scratch words. -/
def embedded (ψ : QBasis J S W → ℂ) : Physical I J K S W k → ℂ :=
  ∑ p, ψ p • qBasis (parked p (fun _ => hotZero))

/-- On parked vectors the block acts as the value oracle matrix. -/
theorem block_vector (ψ : QBasis J S W → ℂ) :
    qPerm (block e x d) *ᵥ embedded ψ = embedded (oracleMat (table e x d) *ᵥ ψ) := by
  simp only [embedded, Matrix.mulVec_sum, Matrix.mulVec_smul, qPerm_mulVec_qBasis, block_basis,
    oracleMat_mulVec_apply]
  let u := oraclePerm (W := W) (table e x d)
  have inv (p : QBasis J S W) : u (u p) = p := oracleMap_involutive _ p
  have h := Equiv.sum_comp u (fun p =>
    ψ (u p) • qBasis (parked (I := I) (k := k) p fun _ => hotZero (σ := K)))
  simp only [inv] at h
  have hu (p : QBasis J S W) : u p = oracleMap (table e x d) p := rfl
  simpa only [hu] using h

/-- Routines of the simulator: word-XOR queries on the basis `Physical`. -/
abbrev SimRoutine (I J K S W : Type) (k : ℕ) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] := QRoutine I (Hot K) (Work J S W K k)

/-- A fixed routine of `m` word-XOR queries, whose entry gate is a basis permutation, runs as the
input-dependent permutation `f x` on every word input `x`. -/
def Realizes (m : ℕ) (f : (I → Hot K) → Equiv.Perm (Physical I J K S W k)) : Prop :=
  ∃ (R : SimRoutine I J K S W k) (p : Equiv.Perm (Physical I J K S W k)),
    R.len = m ∧ R.step 0 = qPerm p ∧ ∀ x, R.runWith (wordOracleMat x) R.len = qPerm (f x)

private theorem perm_trans {H : Type} [Fintype H] [DecidableEq H] (p q : Equiv.Perm H) :
    qPerm (p.trans q) = qPerm q * qPerm p := qPerm_mul q p

theorem free (p : Equiv.Perm (Physical I J K S W k)) :
    Realizes 0 (fun _ => p) :=
  ⟨QRoutine.ofUnitary _ (qPerm_mem_unitaryGroup p), p, rfl, rfl, fun _ => rfl⟩

theorem real_comp {m n : ℕ} {f g : (I → Hot K) → Equiv.Perm (Physical I J K S W k)}
    (hf : Realizes m f) (hg : Realizes n g) :
    Realizes (m + n) (fun x => (f x).trans (g x)) := by
  obtain ⟨R, p, hlen, hp, hR⟩ := hf
  obtain ⟨T, q, tlen, hq, hT⟩ := hg
  have h0 : ∃ u, (R.comp T).step 0 = qPerm u := by
    rcases Nat.eq_zero_or_pos R.len with h | h
    · refine ⟨p.trans q, ?_⟩
      simpa only [h, hp, hq, perm_trans] using QRoutine.comp_step_self R T
    · exact ⟨p, (QRoutine.comp_step_of_lt R T h).trans hp⟩
  obtain ⟨u, hu⟩ := h0
  refine ⟨R.comp T, u, by simp [hlen, tlen], hu, fun x => ?_⟩
  rw [QRoutine.comp_len, QRoutine.comp_runWith_full, hR, hT, perm_trans]

theorem one_real (j : Fin k) :
    Realizes 1 (fun x => call (K := K) (S := S) (W := W) e x j) := by
  let R : SimRoutine I J K S W k :=
    ⟨1, fun _ => qPerm (route e j), fun _ => qPerm_mem_unitaryGroup _⟩
  refine ⟨R, route e j, rfl, rfl, fun x => ?_⟩
  change qPerm _ * (qPerm (wordOraclePerm x) * qPerm _) = qPerm (((route e j).trans _).trans _)
  rw [perm_trans, perm_trans]

theorem both_passes (m : ℕ) (hm : m ≤ k) :
    Realizes m (fun x => gather (K := K) (S := S) (W := W) e x m) ∧
      Realizes m (fun x => (gather (K := K) (S := S) (W := W) e x m).symm) := by
  induction m with
  | zero => exact ⟨free (Equiv.refl _), free (Equiv.refl _)⟩
  | succ m ih =>
    have hj : m < k := by omega
    let j : Fin k := ⟨m, hj⟩
    obtain ⟨f, b⟩ := ih (by omega)
    have s := one_real (K := K) (S := S) (W := W) e j
    constructor
    · simpa only [gather, dite_eq_left hj] using real_comp f s
    · have heq : (fun x => (gather (K := K) (S := S) (W := W) e x (m + 1)).symm) =
          (fun x => (call e x j).trans (gather e x m).symm) := by
        funext x
        rw [gather, dite_eq_left hj]
        exact Equiv.ext fun _ => rfl
      rw [heq, Nat.add_comm m 1]
      exact real_comp s b

/-- **The block is a fixed routine of `2k` word-XOR queries.** -/
theorem block_real : Realizes (2 * k) (fun x => block (W := W) e x d) := by
  obtain ⟨f, b⟩ := both_passes (K := K) (S := S) (W := W) e k le_rfl
  simpa only [Nat.add_zero, two_mul, block] using real_comp (real_comp f (free (decode d))) b

/-- The simulator's basis split as (value basis) × (query registers, scratch words). -/
def splitSpace : Physical I J K S W k ≃
    QBasis J S W × (Option I × Option (Hot K) × (Fin k → Option (Hot K))) where
  toFun | (i, t, p, s) => (p, i, t, s)
  invFun | (p, i, t, s) => (i, t, p, s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Idle query registers and zeroed scratch words. -/
def clean : Option I × Option (Hot K) × (Fin k → Option (Hot K)) :=
  (none, none, fun _ => some hotZero)

theorem embedded_split (ψ : QBasis J S W → ℂ) :
    embedded ψ = splitVec (splitSpace (I := I) (K := K) (k := k)) ψ (qBasis clean) := by
  rw [splitVec_qBasis_eq_sum]
  rfl

/-- A value-algorithm unitary, lifted to the simulator's basis, acts on parked vectors. -/
theorem lifted_step (U : Matrix (QBasis J S W) (QBasis J S W) ℂ) (ψ : QBasis J S W → ℂ) :
    kronLift (splitSpace (I := I) (K := K) (k := k)) U *ᵥ embedded ψ = embedded (U *ᵥ ψ) := by
  simp only [embedded_split, kronLift_mulVec_splitVec]

/-- Reading the value basis state after undoing a basis permutation `p` gives the value
algorithm's success probability. -/
theorem primed_prob (p : Equiv.Perm (Physical I J K S W k)) (rd : QBasis J S W → O)
    (G : O → Prop) [DecidablePred G] (ψ : QBasis J S W → ℂ) :
    goodProb (fun s => rd (p.symm s).2.2.1) G (qPerm p *ᵥ embedded ψ) = goodProb rd G ψ := by
  let addRegs := fun s : QBasis J S W => p (parked s (fun _ => hotZero))
  have inj : Function.Injective addRegs := fun _ _ h =>
    congrArg (fun v => v.2.2.1) (p.injective h)
  simp only [embedded, Matrix.mulVec_sum, Matrix.mulVec_smul, qPerm_mulVec_qBasis]
  rw [goodProb, qProb_sum_smul_qBasis _ addRegs inj, goodProb_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro s _
  simp [addRegs, parked]

/-- The simulator's unitaries: the same routine `R` at every simulated query. At a block boundary
apply its last gate, the next value-algorithm unitary `U`, and its entry gate, in that order. -/
noncomputable def clockStep (R : SimRoutine I J K S W k)
    (U : ℕ → Matrix (Physical I J K S W k) (Physical I J K S W k) ℂ) (t : ℕ) :=
  if t = 0 then R.step 0 * U 0 else if t % R.len = 0 then
    R.step 0 * (U (t / R.len) * R.step R.len) else R.step (t % R.len)

theorem clock_unitary (R : SimRoutine I J K S W k) (U) (hU : ∀ t,
    U t ∈ Matrix.unitaryGroup (Physical I J K S W k) ℂ) (t : ℕ) :
    clockStep R U t ∈ Matrix.unitaryGroup _ ℂ := by
  unfold clockStep
  split_ifs
  · exact mul_mem_qUnitary (R.step_unitary _) (hU _)
  · exact mul_mem_qUnitary (R.step_unitary _) (mul_mem_qUnitary (hU _) (R.step_unitary _))
  · exact R.step_unitary _

/-- **The simulation** (the content of `exists_wordSim`). -/
theorem uniform_simulation (hk : 0 < k) (A : QAlg J S O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg I (Hot K) O W'),
      ∀ (q : ℕ) (x : I → Hot K) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * k * q) x G =
          goodProb A.readout G (A.state (fun i => d i fun j => x (e i j)) q) := by
  obtain ⟨R, p, hlen, hp, hR⟩ := block_real (W := W) e d
  have hL : 0 < R.len := by omega
  let U := fun q => kronLift (splitSpace (I := I) (K := K) (k := k)) (A.step q)
  let B : QAlg I (Hot K) O (Work J S W K k) := {
    init := embedded A.init
    init_isQState := by
      change qNormSq _ = 1
      rw [embedded_split, qNormSq_splitVec, qNormSq_qBasis,
        show qNormSq A.init = 1 from A.init_isQState, mul_one]
    step := clockStep R U
    step_unitary := clock_unitary R U (fun t => kronLift_mem_unitaryGroup _ (A.step_unitary t))
    readout := fun s => A.readout (p.symm s).2.2.1 }
  refine ⟨Work J S W K k, inferInstance, inferInstance, B, fun q x G _ => ?_⟩
  let y := table e x d
  have interior (q : ℕ) (ψ : QBasis J S W → ℂ)
      (start : wordState B x (R.len * q) = R.step 0 *ᵥ embedded ψ) :
      ∀ m, m < R.len →
        wordState B x (R.len * q + m) = R.runWith (wordOracleMat x) m *ᵥ embedded ψ := by
    intro m
    induction m with
    | zero => intro _; exact start
    | succ m ih =>
      intro hm
      have hrem : (R.len * q + (m + 1)) % R.len = m + 1 := by
        simp [Nat.mod_eq_of_lt hm]
      have gate : B.step (R.len * q + (m + 1)) = R.step (m + 1) := by
        simp [B, clockStep, hrem]
      change B.step (R.len * q + (m + 1)) *ᵥ (wordOracleMat x *ᵥ wordState B x (R.len * q + m)) = _
      rw [gate, ih (by omega), QRoutine.runWith_succ, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
  have boundary (q : ℕ) :
      wordState B x (R.len * q) = R.step 0 *ᵥ embedded (A.state y q) := by
    induction q with
    | zero =>
      simp only [Nat.mul_zero, wordState, B, clockStep, ite_true, ← Matrix.mulVec_mulVec, U,
        lifted_step, QAlg.state_zero]
    | succ q ih =>
      let m := R.len - 1
      have hm : R.len = m + 1 := by dsimp [m]; omega
      have last := interior q _ ih m (by omega)
      have gate : B.step (R.len * (q + 1)) = R.step 0 * (U (q + 1) * R.step R.len) := by
        simp [B, clockStep, hL.ne', Nat.mul_div_cancel_left _ hL]
      have ht : R.len * (q + 1) = R.len * q + m + 1 := by rw [Nat.mul_succ]; omega
      have finish : R.step R.len * (wordOracleMat x * R.runWith (wordOracleMat x) m) =
          qPerm (block (W := W) e x d) := by
        convert hR x using 1
        conv_rhs => rw [hm, QRoutine.runWith_succ]
        rw [hm]
      have effect (ψ : QBasis J S W → ℂ) :
          R.step R.len *ᵥ (wordOracleMat x *ᵥ (R.runWith (wordOracleMat x) m *ᵥ embedded ψ)) =
            embedded (oracleMat y *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, finish, block_vector]
      rw [ht, wordState, ← ht, gate, last]
      simp only [← Matrix.mulVec_mulVec, effect, U, lifted_step, QAlg.state_succ]
  rw [wordSuccessProb, ← hlen, boundary, hp]
  exact primed_prob p A.readout G _

end WordSim

variable {ι κ W : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype W] [DecidableEq W]
variable {ι' σ O : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]

/-- **Value queries by word-XOR queries.** Let `e i j` (`j < k`) be word addresses and `d i` a
decoding, so that the value input read from a word input `x` is `i ↦ d i (j ↦ x (e i j))`. For
`0 < k`, every algorithm `A` making value queries (the library's swap oracle) has a simulation `B`
on a larger finite workspace, independent of the input, such that for every `q`, every word input
`x` and every relation `G` on outputs, `B` after `2kq` word-XOR queries to `x` succeeds with the
probability that `A` after `q` value queries succeeds. -/
theorem exists_wordSim {k : ℕ} (hk : 0 < k) (e : ι' → Fin k → ι) (d : ι' → (Fin k → Hot κ) → σ)
    (A : QAlg ι' σ O W) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (B : QAlg ι (Hot κ) O W'),
      ∀ (q : ℕ) (x : ι → Hot κ) (G : O → Prop) [DecidablePred G],
        wordSuccessProb B (2 * k * q) x G =
          goodProb A.readout G (A.state (fun i => d i fun j => x (e i j)) q) :=
  WordSim.uniform_simulation e d hk A

end QuantumQueryProblems.WeldedTrees
