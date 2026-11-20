import QuantumQueryProblems.MinimumCut.Upper.Main
import QuantumQueryComplexity.Quantum.AlphabetSimulation
import QuantumQueryComplexity.Quantum.AddSimulation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 19 for the paper's oracles

[AL, Section 2.3] query a weighted graph through oracles that add the answer into the answer
register; both are the library's additive oracle `QuantumQueryComplexity.addOracleMat` over a
finite abelian group `H` (`Lower/PaperOracles.lean`, `Oracle.lean`).

* **The adjacency matrix oracle** `|{u, v}⟩|b⟩ ↦ |{u, v}⟩|b ⊕ w(u, v)⟩` is the additive oracle on
  the reading `matrixRead bin` with `H = Fin M → ZMod 2` (any `H` here). The native bounds hold
  with the alphabet `H` and the code `bin`, and the library's two-query simulation of a native
  query by additive queries (`SolvesWithErrorOn.simTransAddAlg`) gives `theorem_19_matrix_add` and
  `theorem_19_matrix_edges_add` at twice the native budget.
* **The adjacency array oracle** acts on the valid slots `(v, i)`, `i < deg v`, only:
  `slotRead enc G nb d`, answer `enc u (w(v, u))` for the `i`-th neighbour `u`, with
  `H = ZMod n × (Fin M → ZMod 2)` and `enc u w = (ZMod.finEquiv n u, bin w)` in the paper (any `H`
  and any `enc` here, with a decoder `de (enc u w) = (u, w)`). The paper's algorithms read the
  degrees classically first ("our upper bounds are larger than `n`"); here the degrees `d` are
  public, as in the paper's lower bound, and the `n` classical degree queries are not counted. The
  native array reading is recovered position by position from the slot reading
  (`arrayRead_eq_slotLift`): a degree query and an empty slot have known answers, and a filled slot
  `(v, i)` decodes its slot's answer. A native algorithm is therefore simulated on the slots by the
  section lookup with a position-dependent lift (`realizes_posLift`, two queries per query; the
  library's `AlphabetSimulation` has a position-independent lift) and a reindexing of the queries
  (`Realizes.reindex`), then on the additive oracle (two more): `addSolves_slot_of_solves_array`,
  four additive queries per native query. This gives `theorem_19_array_add` and
  `theorem_19_array_edges_add`, and for `m = 0`, where there is no slot, the zero-query answers
  `theorem_19_array_add_zero` and `theorem_19_array_edges_add_zero`.

**The machine-checked model** is the library's additive model: the basis `QBasis ι H W` has an idle
index state and a blank answer state, both fixed by the oracle. In the algorithms built here the
physical index may be idle (the library's simulation keeps the simulated native index in the index
register); the physical answer is a group element (`simTransAddAlg` keeps it at `some 0` between
simulated queries, so the blank answer has amplitude zero throughout); and the simulated native
blank `⊥` is a label in the workspace. [AL]'s registers have no idle index and no blank answer:
every basis state is `|i⟩|h⟩|w⟩` with a valid index `i` and `h ∈ H`, and the query is
`paperQuery`. The same budgets hold there, by the same two queries per native query
(`paperQuery_gadget`, a basis-level identity checked here; the assembly into a model-level theorem
on [AL]'s registers is not formalized): keep the simulated native registers in the workspace, set
the physical index to the simulated index (a fixed valid index `fallback` when it is idle; for the
array, some slot, which exists when `m ≥ 1` and the promise family is nonempty; an empty family is
answered by a constant without queries, as in the endpoints) and the physical answer to `0`;
query, apply the input-independent `paperControl` (negate the physical answer and, unless the
simulated index is idle, transpose `⊥ ↔ c` in the simulated answer register), and query again.
The physical answer returns to `0`, and the simulated registers have undergone one native query.
The edgeless case makes no query.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity
open scoped Matrix
open Matrix

/-! ## The section lookup with a position-dependent lift -/

section PosLift

variable {ι σ τ W : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] [Fintype W] [DecidableEq W]

/-- Controlled on the index register holding `some i` and the `σ`-answer register holding
`some s`, perform the `τ`-transposition `⊥ ↔ some (lift i s)`; other basis states are fixed. -/
private def posSwapMap (lift : ι → σ → τ) :
    QBasis ι σ (Option τ × W) → QBasis ι σ (Option τ × W)
  | (some i, some s, t, w) => (some i, some s, Equiv.swap none (some (lift i s)) t, w)
  | p => p

private lemma posSwapMap_involutive (lift : ι → σ → τ) :
    Function.Involutive (posSwapMap (W := W) lift) := by
  rintro ⟨i, s, t, w⟩
  cases i with
  | none => rfl
  | some i =>
    cases s with
    | none => rfl
    | some s =>
      change (some i, some s, Equiv.swap none (some (lift i s))
        (Equiv.swap none (some (lift i s)) t), w) = _
      rw [Equiv.swap_apply_self]

private lemma posSwapMap_snd (lift : ι → σ → τ) (p : QBasis ι σ (Option τ × W)) :
    (posSwapMap lift p).2.1 = p.2.1 := by
  obtain ⟨i, s, t, w⟩ := p
  cases i <;> cases s <;> rfl

private lemma posSwapMap_fst (lift : ι → σ → τ) (p : QBasis ι σ (Option τ × W)) :
    (posSwapMap lift p).1 = p.1 := by
  obtain ⟨i, s, t, w⟩ := p
  cases i <;> cases s <;> rfl

private noncomputable def posSwapMat (lift : ι → σ → τ) :
    Matrix (QBasis ι σ (Option τ × W)) (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm (posSwapMap_involutive (W := W) lift).toPerm

private lemma posSwapMat_mulVec_apply (lift : ι → σ → τ) (ψ : QBasis ι σ (Option τ × W) → ℂ)
    (p : QBasis ι σ (Option τ × W)) : (posSwapMat lift *ᵥ ψ) p = ψ (posSwapMap lift p) := by
  rw [posSwapMat, qPerm_mulVec_apply]
  rfl

private lemma posSwapMat_mem_unitaryGroup (lift : ι → σ → τ) :
    posSwapMat (W := W) lift ∈ Matrix.unitaryGroup (QBasis ι σ (Option τ × W)) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The `σ`-answer register comes back as it was. -/
private lemma posGadget_snd (lift : ι → σ → τ) (a : ι → σ) (p : QBasis ι σ (Option τ × W)) :
    (oracleMap a (posSwapMap lift (oracleMap a p))).2.1 = p.2.1 := by
  have hfst : (posSwapMap lift (oracleMap a p)).1 = p.1 := by
    rw [posSwapMap_fst, oracleMap_fst]
  have hsnd : (posSwapMap lift (oracleMap a p)).2.1 = (oracleMap a p).2.1 :=
    posSwapMap_snd lift _
  cases hi : p.1 with
  | none =>
    rw [oracleMap_snd_of_fst_none (by rw [hfst, hi]), hsnd, oracleMap_snd_of_fst_none hi]
  | some i =>
    rw [oracleMap_snd_of_fst_some (show (posSwapMap lift (oracleMap a p)).1 = some i from by
        rw [hfst, hi]), hsnd, oracleMap_snd_of_fst_some hi, Equiv.swap_apply_self]

/-- On a blank `σ`-answer register the gadget performs one query to `j ↦ lift j (a j)`. -/
private lemma posGadget_blank (lift : ι → σ → τ) (a : ι → σ) (i : Option ι) (t : Option τ)
    (w : W) :
    oracleMap a (posSwapMap lift
        (oracleMap a ((i, none, t, w) : QBasis ι σ (Option τ × W))))
      = ((oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).1, none,
          (oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).2.1,
          (oracleMap (fun j => lift j (a j)) ((i, t, w) : QBasis ι τ W)).2.2) := by
  cases i with
  | none => rfl
  | some i =>
    rw [oracleMap_some, Equiv.swap_apply_left]
    change oracleMap a ((some i, some (a i), Equiv.swap none (some (lift i (a i))) t, w) :
        QBasis ι σ (Option τ × W)) = _
    rw [oracleMap_some, Equiv.swap_apply_right]
    rfl

/-- **The gadget on embedded states**: two `σ`-queries around the lookup act as one query to
`j ↦ lift j (a j)`. -/
private lemma posGadget_mulVec (lift : ι → σ → τ) (a : ι → σ) (ψ : QBasis ι τ W → ℂ) :
    oracleMat a *ᵥ (posSwapMat lift *ᵥ (oracleMat a *ᵥ embedAnswer (σ := σ) ψ))
      = embedAnswer (σ := σ) (oracleMat (fun j => lift j (a j)) *ᵥ ψ) := by
  funext p
  rw [oracleMat_mulVec_apply, posSwapMat_mulVec_apply, oracleMat_mulVec_apply]
  obtain ⟨i, s, t, w⟩ := p
  cases s with
  | some s =>
    have hs : (oracleMap a (posSwapMap lift
        (oracleMap a ((i, some s, t, w) : QBasis ι σ (Option τ × W))))).2.1 = some s :=
      posGadget_snd lift a _
    rw [embedAnswer_eq, embedAnswer_eq, hs, blankAnswer_some, mul_zero]
    exact (mul_zero _).symm
  | none =>
    rw [posGadget_blank, embedAnswer_apply, embedAnswer_apply, oracleMat_mulVec_apply]

/-- The compiled routine: `R`'s steps carried over by `kronLift`, each query replaced by the
two-query gadget. -/
private noncomputable def posMapAlphabet (lift : ι → σ → τ) (R : QRoutine ι τ W) :
    QRoutine ι σ (Option τ × W) where
  len := 2 * R.len
  step t := if t % 2 = 1 then posSwapMat lift else kronLift basisEquiv (R.step (t / 2))
  step_unitary t := by
    by_cases h : t % 2 = 1
    · rw [ite_eq_left h]
      exact posSwapMat_mem_unitaryGroup lift
    · rw [ite_eq_right h]
      exact kronLift_mem_unitaryGroup _ (R.step_unitary _)

private lemma posMapAlphabet_step_even (lift : ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (posMapAlphabet lift R).step (2 * j) = kronLift basisEquiv (R.step j) := by
  change (if (2 * j) % 2 = 1 then posSwapMat lift
      else kronLift basisEquiv (R.step ((2 * j) / 2))) = _
  rw [ite_eq_right (by omega), show 2 * j / 2 = j from by omega]

private lemma posMapAlphabet_step_odd (lift : ι → σ → τ) (R : QRoutine ι τ W) (j : ℕ) :
    (posMapAlphabet lift R).step (2 * j + 1) = posSwapMat lift := by
  change (if (2 * j + 1) % 2 = 1 then posSwapMat lift
      else kronLift basisEquiv (R.step ((2 * j + 1) / 2))) = _
  rw [ite_eq_left (by omega)]

/-- The compiled routine runs as the original on the lifted input, on embedded states. -/
private lemma posMapAlphabet_runUpto (lift : ι → σ → τ) (R : QRoutine ι τ W) (a : ι → σ)
    (ψ : QBasis ι τ W → ℂ) (t : ℕ) :
    (posMapAlphabet lift R).runUpto a (2 * t) *ᵥ embedAnswer (σ := σ) ψ
      = embedAnswer (σ := σ) (R.runUpto (fun j => lift j (a j)) t *ᵥ ψ) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, QRoutine.runUpto_zero, QRoutine.runUpto_zero,
      show (posMapAlphabet lift R).step 0 = kronLift basisEquiv (R.step 0) from by
        simpa using posMapAlphabet_step_even lift R 0,
      embedAnswer, embedAnswer, kronLift_mulVec_splitVec]
  | succ t ih =>
    have hstep : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [hstep, QRoutine.runUpto_succ, QRoutine.runUpto_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
      posMapAlphabet_step_odd lift R t, posGadget_mulVec,
      show (2 * t + 1) + 1 = 2 * (t + 1) from by omega, posMapAlphabet_step_even lift R (t + 1),
      embedAnswer, embedAnswer, kronLift_mulVec_splitVec, QRoutine.runUpto_succ,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **The section lookup with a position-dependent lift**: an algorithm against the oracle of
`j ↦ lift j (a j)` is simulated against the oracle of `a` with twice as many queries and the same
output distribution, on every input `a`. -/
theorem realizes_posLift {O : Type} [DecidableEq O] (lift : ι → σ → τ) (A : QAlg ι τ O W)
    (q : ℕ) :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (A' : QAlg ι σ O W'),
      ∀ a o, A'.prob a (2 * q) o = A.prob (fun j => lift j (a j)) q o := by
  refine ⟨Option τ × W, inferInstance, inferInstance,
    (posMapAlphabet lift (QRoutine.mk q A.step A.step_unitary)).toAlg
      (embedAnswer (σ := σ) A.init) (isQState_embedAnswer A.init_isQState)
      (fun p => A.readout (basisEquiv p).1), fun a o => ?_⟩
  have hstate := QRoutine.toAlg_state (posMapAlphabet lift (QRoutine.mk q A.step A.step_unitary))
    (embedAnswer (σ := σ) A.init) (isQState_embedAnswer A.init_isQState)
    (fun p => A.readout (basisEquiv p).1) a (2 * q)
  rw [QAlg.prob, hstate, posMapAlphabet_runUpto]
  change qProb (fun p : QBasis ι σ (Option τ × W) => A.readout (basisEquiv p).1)
      (embedAnswer (σ := σ) ((QRoutine.mk q A.step A.step_unitary).runUpto
        (fun j => lift j (a j)) q *ᵥ A.init)) o = _
  rw [qProb_embedAnswer, ← state_eq_runUpto2 A q]
  rfl

end PosLift

/-! ## The slot reading of the paper's array oracle -/

section Slots

variable {n : ℕ} {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- **Native array answers from slot answers**: a degree query answers the public degree, an empty
slot `(v, i)`, `i ≥ d v`, answers `none`, and a filled slot decodes its slot's answer `h` to the
neighbour `(de h).1` with the code `enc v₀ (de h).2` of the weight. -/
def slotLift (d : Fin n → ℕ) (v₀ : Fin n) (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ) :
    ArrayQuery n → H → ArrayAnswer n H
  | .inl v, _ => .inl ⟨min (d v) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  | .inr (v, i), h => if (i : ℕ) < d v then .inr (some ((de h).1, enc v₀ (de h).2)) else .inr none

/-- **The slot read for a native query**: the slot itself for a filled slot, and a fixed slot `s₀`
(whose answer is not used) otherwise. -/
def slotPos (d : Fin n → ℕ) (s₀ : ArraySlot n d) : ArrayQuery n → ArraySlot n d
  | .inl _ => s₀
  | .inr (v, i) => if h : (i : ℕ) < d v then ⟨(v, i), h⟩ else s₀

/-- **The native array reading through the slot reading**: with public degrees `d` and a decoder
of the slot answers, every native array query is answered by its lift of one slot answer. -/
theorem arrayRead_eq_slotLift {G : WGraph (Fin n)} {nb : NbrTable n} (enc : Fin n → ℚ → H)
    (de : H → Fin n × ℚ) (hde : ∀ u a b, de (enc u (G.w a b)) = (u, G.w a b))
    {d : Fin n → ℕ} (hnb : IsNbrTable G nb) (hd : ∀ v, G.deg v = d v) (v₀ : Fin n)
    (s₀ : ArraySlot n d) :
    arrayRead (enc v₀) G nb =
      fun q => slotLift d v₀ enc de q (slotRead enc G nb d (slotPos d s₀ q)) := by
  funext q
  rcases q with v | ⟨v, i⟩
  · refine congrArg Sum.inl (Fin.ext ?_)
    change G.deg v = min (d v) n
    rw [← hd v, min_eq_left (Nat.lt_succ_iff.1 (G.deg_lt_succ v))]
  · by_cases hi : (i : ℕ) < d v
    · have hs : (nb v i).isSome := (hnb.isSome_iff v i).2 (by rw [hd]; exact hi)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
      simp only [arrayRead, slotLift, slotPos, slotRead, hi, ite_true, dite_true, hu,
        Option.map_some, Option.elim, hde]
    · have hn : nb v i = none := by
        rw [← Option.not_isSome_iff_eq_none, hnb.isSome_iff, hd]
        exact hi
      simp only [arrayRead, slotLift, hi, ite_false, hn, Option.map_none]

variable {X : Type} [Fintype X]

/-- Equal output distributions give equal success probabilities, for every relation. -/
private lemma goodProb_eq_of_prob {ι₁ ι₂ σ₁ σ₂ O W₁ W₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype σ₁] [DecidableEq σ₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype σ₂] [DecidableEq σ₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [DecidableEq O]
    (A₁ : QAlg ι₁ σ₁ O W₁) (A₂ : QAlg ι₂ σ₂ O W₂) (a₁ : ι₁ → σ₁) (a₂ : ι₂ → σ₂) (q₁ q₂ : ℕ)
    (h : ∀ o, A₁.prob a₁ q₁ o = A₂.prob a₂ q₂ o) (G : O → Prop) [DecidablePred G] :
    goodProb A₁.readout G (A₁.state a₁ q₁) = goodProb A₂.readout G (A₂.state a₂ q₂) := by
  rw [goodProb_eq_sum_of_mem _ _ _ (univ.image A₁.readout ∪ univ.image A₂.readout)
      fun p => mem_union_left _ (mem_image_of_mem _ (mem_univ p)),
    goodProb_eq_sum_of_mem _ _ _ (univ.image A₁.readout ∪ univ.image A₂.readout)
      fun p => mem_union_right _ (mem_image_of_mem _ (mem_univ p))]
  exact sum_congr rfl fun o _ => by rw [show qProb A₁.readout (A₁.state a₁ q₁) o
    = A₁.prob a₁ q₁ o from rfl, h o]; rfl

/-- **Native array algorithms on the slots**: with public degrees `d`, a decoder of the slot
answers and some slot `s₀`, a native algorithm reading the adjacency array with the code `enc v₀`
gives a native algorithm reading the slots with twice as many queries and the same success. -/
theorem solves_slot_of_solves_array {O : Type} [DecidableEq O] (G : X → WGraph (Fin n))
    (nb : X → NbrTable n) (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v) (v₀ : Fin n)
    (s₀ : ArraySlot n d) {R : X → O → Prop} [∀ x, DecidablePred (R x)] {q : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n H) O W),
      SolvesWithErrorOn A q (fun x => arrayRead (enc v₀) (G x) (nb x)) R ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (ArraySlot n d) H O W),
      SolvesWithErrorOn A (2 * q) (fun x => slotRead enc (G x) (nb x) d) R ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  obtain ⟨W₁, hW₁, hW₁', A₁, hA₁⟩ := realizes_posLift (slotLift d v₀ enc de) A q
  obtain ⟨W₂, hW₂, hW₂', A₂, hA₂⟩ :=
    (realizes_of_alg (id : (ArrayQuery n → H) → ArrayQuery n → H) A₁ (2 * q)).reindex
      (slotPos d s₀)
  refine ⟨W₂, hW₂, hW₂', A₂, fun x => (hA x).trans (le_of_eq ?_)⟩
  unfold successProbOn
  refine goodProb_eq_of_prob A A₂ _ _ q (2 * q) (fun o => ?_) (R x)
  have h2 := hA₂ (slotRead enc (G x) (nb x) d) o
  simp only [id] at h2
  change A.prob (arrayRead (enc v₀) (G x) (nb x)) q o =
    A₂.prob (slotRead enc (G x) (nb x) d) (2 * q) o
  rw [h2, hA₁, arrayRead_eq_slotLift enc de (hde x) (hnb x) (hd x) v₀ s₀]
  rfl

/-- **Native array algorithms on the paper's array oracle**: the slot simulation followed by the
library's simulation of a native query by two additive queries, four additive queries per native
query in all. -/
theorem addSolves_slot_of_solves_array {O : Type} [DecidableEq O] (G : X → WGraph (Fin n))
    (nb : X → NbrTable n) (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v) (v₀ : Fin n)
    (s₀ : ArraySlot n d) {R : X → O → Prop} [∀ x, DecidablePred (R x)] {q : ℕ} {ε : ℝ}
    (h : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n H) O W),
      SolvesWithErrorOn A q (fun x => arrayRead (enc v₀) (G x) (nb x)) R ε) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (ArraySlot n d) H O W),
      AddSolvesWithErrorOn A (4 * q) (fun x => slotRead enc (G x) (nb x) d) R ε := by
  obtain ⟨W, hW, hW', A, hA⟩ := solves_slot_of_solves_array G nb enc de hde d hnb hd v₀ s₀ h
  have h4 := hA.simTransAddAlg
  rw [show 2 * (2 * q) = 4 * q by ring] at h4
  exact ⟨_, inferInstance, inferInstance, _, h4⟩

end Slots

/-! ## Theorem 19 -/

variable {n : ℕ} {H X : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]

/-- **Theorem 19, the paper's matrix oracle** [AL, Section 2.3 and Theorem 19], in the library's
additive model: with the weights added into the answer register through `bin : ℚ → H` (XOR of an
`M`-bit weight for `H = Fin M → ZMod 2`), `λ(G)` and a minimum-cut shore with error at most `1/4`,
with at most twice the native budget `min (mcBudgetMatrix n τ) (n(n − 1)/2)` additive queries. -/
theorem theorem_19_matrix_add (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Pair n) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A (2 * min (mcBudgetMatrix n τ) (n.choose 2))
        (fun x => matrixRead bin (G x)) (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix G bin dec hdec hn hτ hratio
  exact ⟨_, inferInstance, inferInstance, _, hA.simTransAddAlg⟩

/-- **Theorem 19 with the cut edges, the paper's matrix oracle**: at most twice the native budget
`min (mcBudgetMatrix n τ + ⌊57344 n √(nτ)⌋) (n(n − 1)/2)` additive queries, error `1/4`. -/
theorem theorem_19_matrix_edges_add (G : X → WGraph (Fin n)) (bin : ℚ → H) (dec : H → ℚ)
    (hdec : ∀ x u v, dec (bin ((G x).w u v)) = (G x).w u v) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Pair n) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A
        (2 * min (mcBudgetMatrix n τ + ⌊57344 * (n : ℝ) * Real.sqrt (n * τ)⌋₊) (n.choose 2))
        (fun x => matrixRead bin (G x)) (fun x o => IsMinCutAnswerEdges (G x) o) (1 / 4) := by
  obtain ⟨W, hW, hW', A, hA⟩ := theorem_19_matrix_edges G bin dec hdec hn hτ hratio
  exact ⟨_, inferInstance, inferInstance, _, hA.simTransAddAlg⟩

/-- With `m ≥ 1` edges and public degrees, some slot exists. -/
private lemma slot_nonempty {G : WGraph (Fin n)} {d : Fin n → ℕ} (hd : ∀ v, G.deg v = d v)
    {m : ℕ} (hm : G.edges.card = m) (hm0 : m ≠ 0) : Nonempty (ArraySlot n d) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∀ v, d v = 0 := fun v => by
    by_contra hv
    exact h.false ⟨(v, ⟨0, by have := v.2; omega⟩), by simp only; omega⟩
  have hs := G.sum_deg_eq_two_mul
  simp only [hd, h0, sum_const_zero] at hs
  omega

/-- **Theorem 19, the paper's array oracle** [AL, Section 2.3 and Theorem 19], in the library's
additive model: with public degrees `d` (the paper reads them classically first; those `n` queries
are not counted), `m ≥ 1` edges, every valid neighbour order and slot answers `enc u (w(v, u))`
decoded by `de`, `λ(G)` and a minimum-cut shore with error at most `1/4`, with at most four times
the native budget `min (mcBudgetArray n m τ) (n + 2m)` additive slot queries. -/
theorem theorem_19_array_add (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v)
    (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A (4 * min (mcBudgetArray n m τ) (n + 2 * m))
        (fun x => slotRead enc (G x) (nb x) d) (fun x o => IsMinCutAnswer (G x) o) (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨Unit, inferInstance, inferInstance,
      constAlg (ArraySlot n d) H ((0 : ℚ), (∅ : Finset (Fin n))), fun x => isEmptyElim x⟩
  obtain ⟨s₀⟩ := slot_nonempty (hd x₀) (hm x₀) (by omega)
  have v₀ : Fin n := ⟨0, by omega⟩
  exact addSolves_slot_of_solves_array G nb enc de hde d hnb hd v₀ s₀
    (theorem_19_array G nb (enc v₀) (fun h => (de h).2)
      (fun x u v => by rw [hde x v₀ u v]) m hnb hm hn hτ hratio)

/-- **Theorem 19 with the cut edges, the paper's array oracle**: at most four times the native
budget `min (mcBudgetArray n m τ + ⌊286720 √(mnτ)⌋) (n + 2m)` additive slot queries, error `1/4`,
for `m ≥ 1`. -/
theorem theorem_19_array_edges_add (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (de : H → Fin n × ℚ)
    (hde : ∀ x u a b, de (enc u ((G x).w a b)) = (u, (G x).w a b)) (d : Fin n → ℕ) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hd : ∀ x v, (G x).deg v = d v)
    (hm : ∀ x, (G x).edges.card = m) (hm0 : 1 ≤ m) (hn : 2 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    (hratio : ∀ x u v u' v', 0 < (G x).w u v → 0 < (G x).w u' v' →
      ((G x).w u v : ℝ) ≤ τ * (G x).w u' v') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A
        (4 * min (mcBudgetArray n m τ + ⌊286720 * Real.sqrt (m * n * τ)⌋₊) (n + 2 * m))
        (fun x => slotRead enc (G x) (nb x) d) (fun x o => IsMinCutAnswerEdges (G x) o)
        (1 / 4) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨Unit, inferInstance, inferInstance, constAlg (ArraySlot n d) H
      ((0 : ℚ), (∅ : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n)))), fun x => isEmptyElim x⟩
  obtain ⟨s₀⟩ := slot_nonempty (hd x₀) (hm x₀) (by omega)
  have v₀ : Fin n := ⟨0, by omega⟩
  exact addSolves_slot_of_solves_array G nb enc de hde d hnb hd v₀ s₀
    (theorem_19_array_edges G nb (enc v₀) (fun h => (de h).2)
      (fun x u v => by rw [hde x v₀ u v]) m hnb hm hn hτ hratio)

/-- **Theorem 19 with the cut edges, the paper's array oracle without edges** (`m = 0`): the value
`0`, the shore `{0}` and no cut edge, with no query and no error. -/
theorem theorem_19_array_edges_add_zero (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (d : Fin n → ℕ) (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n) × Finset (Sym2 (Fin n))) W),
      AddSolvesWithErrorOn A 0 (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => IsMinCutAnswerEdges (G x) o) 0 := by
  have h := computesWithErrorOn_const (fun x => slotRead enc (G x) (nb x) d)
    ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n))))
    (f := fun _ => ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)), (∅ : Finset (Sym2 (Fin n)))))
    (fun _ => rfl) le_rfl
  have h' := solves_postcomp (solvesWithErrorOn_eq_iff.2 h) id
    (Good' := fun x o => IsMinCutAnswerEdges (G x) o) fun x o ho => by
      rw [id, ho]
      exact isMinCutAnswerEdges_edgeless (hm x) hn
  exact ⟨_, inferInstance, inferInstance, _, h'.simTransAddAlg⟩

/-- **Theorem 19, the paper's array oracle without edges** (`m = 0`): the value `0` and the shore
`{0}`, with no query and no error. -/
theorem theorem_19_array_add_zero (G : X → WGraph (Fin n)) (nb : X → NbrTable n)
    (enc : Fin n → ℚ → H) (d : Fin n → ℕ) (hm : ∀ x, (G x).edges.card = 0) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArraySlot n d) H (ℚ × Finset (Fin n)) W),
      AddSolvesWithErrorOn A 0 (fun x => slotRead enc (G x) (nb x) d)
        (fun x o => IsMinCutAnswer (G x) o) 0 := by
  have h := computesWithErrorOn_const (fun x => slotRead enc (G x) (nb x) d)
    ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)))
    (f := fun _ => ((0 : ℚ), ({⟨0, by omega⟩} : Finset (Fin n)))) (fun _ => rfl) le_rfl
  have h' := solves_postcomp (solvesWithErrorOn_eq_iff.2 h) id
    (Good' := fun x o => IsMinCutAnswer (G x) o) fun x o ho => by
      rw [id, ho]
      have he := isMinCutAnswerEdges_edgeless (hm x) hn
      exact ⟨he.1, he.2.1⟩
  exact ⟨_, inferInstance, inferInstance, _, h'.simTransAddAlg⟩

/-! ## On the paper's registers -/

section PaperRegisters

variable {I W : Type}

/-- **The paper's additive query on its literal registers**: a valid index `i` and an answer
`h ∈ H`, `|i⟩|h⟩|w⟩ ↦ |i⟩|h + aᵢ⟩|w⟩` [AL, Section 2.3]. -/
def paperQuery (a : I → H) (p : I × H × W) : I × H × W :=
  (p.1, p.2.1 + a p.1, p.2.2)

/-- The input-independent step between the two queries of the gadget: negate the physical answer
`c` and, unless the simulated index (in the workspace) is idle, transpose `⊥ ↔ c` in the simulated
answer register. -/
def paperControl : I × H × QBasis I H W → I × H × QBasis I H W
  | (j, c, none, t, w) => (j, -c, none, t, w)
  | (j, c, some i, t, w) => (j, -c, some i, Equiv.swap none (some c) t, w)

private def paperControlInv : I × H × QBasis I H W → I × H × QBasis I H W
  | (j, c, none, t, w) => (j, -c, none, t, w)
  | (j, c, some i, t, w) => (j, -c, some i, Equiv.swap none (some (-c)) t, w)

/-- The step is a permutation of the basis, hence a unitary independent of the input. -/
theorem paperControl_bijective : Function.Bijective (paperControl (I := I) (H := H) (W := W)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨paperControlInv, ?_, ?_⟩ <;>
    rintro ⟨j, c, (_ | i), t, w⟩ <;> simp [paperControl, paperControlInv]

/-- **Two queries on the paper's registers simulate one native query**: with the physical index
set to the simulated index (`fallback` when it is idle) and the physical answer `0`, query,
`paperControl`, query returns the physical answer to `0` and applies the native oracle to the
simulated registers. -/
theorem paperQuery_gadget (a : I → H) (fallback : I) (i : Option I) (t : Option H) (w : W) :
    paperQuery a (paperControl (paperQuery a (i.getD fallback, (0 : H), i, t, w))) =
      (i.getD fallback, (0 : H), oracleMap a (i, t, w)) := by
  cases i <;> simp [paperQuery, paperControl, Option.getD, oracleMap]

end PaperRegisters

end QuantumQueryProblems.MinimumCut.Upper
