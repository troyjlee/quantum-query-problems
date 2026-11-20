import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LearnPacking
import QuantumQueryProblems.MinimumCut.Basic
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cut sparsifier on a table of slots: milestone 6 of the sparsifier plan

The note's Theorem `thm:main` (`quantum-cut-sparsification.tex`, Sections "The sampling algorithm"
and "Putting the rounds together"; `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`, milestone 6) on a
table of `N` slots. The slot `i` holds a letter `a i : σ`; it is an edge with endpoints `en i (a i)`
and weight `wt i (a i)` if that weight is positive, and a blank otherwise. Endpoints and weights may
depend on the slot, so the adjacency matrix (the slot is the pair) and the adjacency array (the slot
is a position of a list) are both instances.

## The output

A record `(i, s, ℓ)` is the slot `i`, its letter `s` and a doubling exponent `ℓ`: an edge with
endpoints `en i s` and weight `2^ℓ · wt i s` (`recCut`). A set of records `H` is a
**`(1 + ε)`-cut sparsifier with at most `M` records** of the table `a` (`IsSlotSparsifier`) if
every record carries the letter of its slot and a positive weight, no slot is recorded twice,
`|H| ≤ M`, and for **every** `S ⊆ V`, including cuts of weight `0`,
`c_a(S) ≤ (1 + ε) c_H(S)` and `c_H(S) ≤ (1 + ε) c_a(S)`, where `c_a(S)` is the weight of the
positive slots crossing `S` (`tableCut`).

## The algorithm

Draw coins `ξ : Fin L × ι → Bool`. All slots start active. In round `ℓ = 0, …, L − 1` the
algorithm learns the canonical packing `B_ℓ` of `k` forests of the active slots
(`learnPacking_lift`, with the inactive slots blanked by their weight), records them with exponent
`ℓ`, and keeps active the other active slots whose coin `ξ (ℓ, ·)` is heads. A slot active in round
`ℓ` stands for its edge with weight `2^ℓ` times its own. The coins are a random seed independent
of the input (`exists_mixture`), and the rounds are an adaptive program (`Prog`).

## The analysis

The potential of round `ℓ` is the cut of the records so far plus the cut of the active slots at
weight `2^ℓ`. One round preserves every active cut within `1 ± η` except with probability `ρ`
(`halfSample_allCuts_packing`, applied to the coins of the round for each fixed history), and the
recorded part is nonnegative, so the potential moves by a factor in `[1 − η, 1 + η]`. After `L`
rounds no positive slot is active except with probability `N 2^{−L}`
(`coinProb_lvl_nonempty_le`), and then the potential is the cut of the records. Each packing call
errs with probability at most `2^{−t}` (`Prog.bad_call_le`). With
`L = ⌊log₂ ⌈4N/δ⌉⌋ + 1`, `η = ε/(2L)`, `ρ = δ/(4L)`, `k = ⌈4η⁻² ln(4nN²/ρ)⌉` and
`t = ⌊log₂ ⌈4L/δ⌉⌋ + 1`, the three failure probabilities are each below `δ/4`, and
`(1 − η)^L ≥ 1 − ε/2 ≥ 1/(1 + ε)` and `(1 + η)^L ≤ 1/(1 − ε/2) ≤ 1 + ε` (Bernoulli).

* `sparsifySlots`: one algorithm, for any promise read through `read`, returns a
  `(1 + ε)`-cut sparsifier with at most `sparsSize N n ε δ = L k (n − 1)` records with error at most
  `δ`, within `sparsBudget N n ε δ = L · packBudget N n k t` queries (`sparsBudget_le`), for
  `0 < ε ≤ 1` and `0 < δ ≤ 1`.
* `IsSparsifierRecs`, `recWeight`: the same notion for a weighted graph `G` and records
  `(e, c, ℓ)` of an edge, the code of its weight and an exponent, used by the matrix and array
  adapters (`Upper/Sparsifier/Matrix.lean`, `Upper/Sparsifier/Array.lean`).
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open QuantumQueryComplexity Finset

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ]

/-! ## Cuts of tables and records -/

section Cuts

variable (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ)

/-- **The cut of a table**: the total weight of the positive slots of `a` crossing the cut of `S`.
-/
noncomputable def tableCut (a : ι → σ) (S : Finset V) : ℝ :=
  ∑ i ∈ univ.filter (fun i => crosses S (en i (a i)) = true ∧ 0 < wt i (a i)), wt i (a i)

/-- **The cut of a set of records**: the record `(i, s, ℓ)` is an edge with endpoints `en i s` and
weight `2^ℓ · wt i s`. -/
noncomputable def recCut (H : Finset (ι × σ × ℕ)) (S : Finset V) : ℝ :=
  ∑ h ∈ H.filter (fun h => crosses S (en h.1 h.2.1) = true), 2 ^ h.2.2 * wt h.1 h.2.1

/-- **A `(1 + ε)`-cut sparsifier of the table `a` with at most `M` records**: every record carries
the letter of its slot and a positive weight, no slot is recorded twice, `|H| ≤ M`, and every cut,
including the cuts of weight `0`, is preserved within the factor `1 + ε` both ways. -/
def IsSlotSparsifier (ε : ℝ) (M : ℕ) (a : ι → σ) (H : Finset (ι × σ × ℕ)) : Prop :=
  (∀ h ∈ H, h.2.1 = a h.1 ∧ 0 < wt h.1 h.2.1) ∧
  (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
  ∀ S : Finset V, tableCut en wt a S ≤ (1 + ε) * recCut en wt H S ∧
    recCut en wt H S ≤ (1 + ε) * tableCut en wt a S

noncomputable instance (ε : ℝ) (M : ℕ) (a : ι → σ) :
    DecidablePred (IsSlotSparsifier en wt ε M a) :=
  Classical.decPred _

end Cuts

/-! ## The parameters -/

/-- **The number of rounds**: `L = ⌊log₂ ⌈4N/δ⌉⌋ + 1`, so that `N 2^{−L} < δ/4`. -/
noncomputable def sparsRounds (N : ℕ) (δ : ℝ) : ℕ := Nat.log 2 ⌈4 * N / δ⌉₊ + 1

/-- **The number of forests per round**: `k = ⌈4 η⁻² ln(4 n N² / ρ)⌉` with `η = ε/(2L)` and
`ρ = δ/(4L)`, the hypothesis of the one-round lemma (`halfSample_allCuts_packing`). -/
noncomputable def sparsForests (N n : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈4 / (ε / (2 * sparsRounds N δ)) ^ 2 *
    Real.log (4 * n * (N : ℝ) ^ 2 / (δ / (4 * sparsRounds N δ)))⌉₊

/-- **The confidence of each packing call**: `t = ⌊log₂ ⌈4L/δ⌉⌋ + 1`, so that `L 2^{−t} < δ/4`. -/
noncomputable def sparsConf (N : ℕ) (δ : ℝ) : ℕ := Nat.log 2 ⌈4 * sparsRounds N δ / δ⌉₊ + 1

/-- **The query budget**: `L` packing calls, each with `packBudget N n k t` queries. -/
noncomputable def sparsBudget (N n : ℕ) (ε δ : ℝ) : ℕ :=
  sparsRounds N δ * packBudget N n (sparsForests N n ε δ) (sparsConf N δ)

/-- **The number of records**: at most `k (n − 1)` per round. -/
noncomputable def sparsSize (N n : ℕ) (ε δ : ℝ) : ℕ :=
  sparsRounds N δ * (sparsForests N n ε δ * (n - 1))

/-- **The budget, explicitly**: `L · 16 t b s · 8192 (1 + 8 √(N (64 b k (n − 1) + 1)))` with
`b = ⌊log₂ 64N⌋ + 1` and `s = ⌊log₂ 64b⌋ + 1` (`packBudget_le`). -/
theorem sparsBudget_le (N n : ℕ) (ε δ : ℝ) :
    (sparsBudget N n ε δ : ℝ) ≤ sparsRounds N δ * (16 * sparsConf N δ * packLevels N *
      packAmp (packLevels N) * (8192 * (1 + 8 * Real.sqrt
        (N * (64 * packLevels N * (sparsForests N n ε δ * (n - 1) : ℕ) + 1))))) := by
  unfold sparsBudget
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (packBudget_le N n _ _) (Nat.cast_nonneg _)

/-! ## Coin tables with rows -/

section Rows

/-- The coin table `ξ` with its row `ℓ` replaced by `c`. -/
private def updRow {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) (c : ι → Bool) : Fin L × ι → Bool :=
  fun p => if p.1 = ℓ then c p.2 else ξ p

/-- The row `ℓ` of the coin table `ξ`. -/
private def getRow {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) : ι → Bool := fun i => ξ (ℓ, i)

private lemma updRow_getRow {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) (c : ι → Bool) :
    updRow (updRow ξ ℓ c) ℓ (getRow ξ ℓ) = ξ := by
  funext ⟨j, i⟩
  unfold updRow getRow
  by_cases h : j = ℓ
  · subst h
    simp
  · simp [h]

private lemma getRow_updRow {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) (c : ι → Bool) :
    getRow (updRow ξ ℓ c) ℓ = c := by
  funext i
  simp [updRow, getRow]

/-- Swapping a row: `(ξ, c) ↦ (ξ with row ℓ := c, row ℓ of ξ)`, an involution. -/
private def rowSwap {L : ℕ} (ℓ : Fin L) :
    (Fin L × ι → Bool) × (ι → Bool) ≃ (Fin L × ι → Bool) × (ι → Bool) where
  toFun p := (updRow p.1 ℓ p.2, getRow p.1 ℓ)
  invFun p := (updRow p.1 ℓ p.2, getRow p.1 ℓ)
  left_inv p := by
    obtain ⟨ξ, c⟩ := p
    simp only [updRow_getRow, getRow_updRow]
  right_inv p := by
    obtain ⟨ξ, c⟩ := p
    simp only [updRow_getRow, getRow_updRow]

open Classical in
/-- **Conditioning on the other rows**: if, for every coin table, re-drawing its row `ℓ` makes an
event happen with probability at most `ρ`, the event has probability at most `ρ`. -/
private lemma coinProb_row_le {L : ℕ} (ℓ : Fin L) (E : (Fin L × ι → Bool) → Prop) {ρ : ℝ}
    (h : ∀ ξ, coinProb (fun c : ι → Bool => E (updRow ξ ℓ c)) ≤ ρ) : coinProb E ≤ ρ := by
  have hcount : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (p : (κ → Bool) → Prop),
      coinProb p = (∑ c, if p c then (1 : ℝ) else 0) / 2 ^ Fintype.card κ := by
    intro κ _ _ p
    unfold coinProb
    rw [card_coins, Finset.sum_boole]
    push_cast
    congr
  have hpow : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hpowL : (0 : ℝ) < 2 ^ Fintype.card (Fin L × ι) := by positivity
  have h' : ∀ ξ, (∑ c : ι → Bool, if E (updRow ξ ℓ c) then (1 : ℝ) else 0) ≤
      ρ * 2 ^ Fintype.card ι := by
    intro ξ
    have := h ξ
    rw [hcount, div_le_iff₀ hpow] at this
    exact this
  have hswap : (∑ p : (Fin L × ι → Bool) × (ι → Bool),
      if E (updRow p.1 ℓ p.2) then (1 : ℝ) else 0) =
      ∑ p : (Fin L × ι → Bool) × (ι → Bool), if E p.1 then (1 : ℝ) else 0 :=
    Equiv.sum_comp (rowSwap ℓ) (fun p => if E p.1 then (1 : ℝ) else 0)
  have hR : (∑ p : (Fin L × ι → Bool) × (ι → Bool), if E p.1 then (1 : ℝ) else 0) =
      (∑ ξ : Fin L × ι → Bool, if E ξ then (1 : ℝ) else 0) * 2 ^ Fintype.card ι := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine sum_congr rfl fun ξ _ => ?_
    have hc : ∀ y : ι → Bool, (if E (ξ, y).1 then (1 : ℝ) else 0) = if E ξ then 1 else 0 :=
      fun _ => rfl
    rw [sum_congr rfl fun y _ => hc y, sum_const, card_univ, card_coins, nsmul_eq_mul]
    push_cast
    ring
  have hL : (∑ p : (Fin L × ι → Bool) × (ι → Bool),
      if E (updRow p.1 ℓ p.2) then (1 : ℝ) else 0) ≤
      2 ^ Fintype.card (Fin L × ι) * (ρ * 2 ^ Fintype.card ι) := by
    rw [Fintype.sum_prod_type]
    calc (∑ ξ : Fin L × ι → Bool, ∑ c : ι → Bool, if E (updRow ξ ℓ c) then (1 : ℝ) else 0)
        ≤ ∑ _ξ : Fin L × ι → Bool, ρ * 2 ^ Fintype.card ι := sum_le_sum fun ξ _ => h' ξ
      _ = _ := by
          rw [sum_const, card_univ, card_coins, nsmul_eq_mul]
          push_cast
          ring
  rw [hcount, div_le_iff₀ hpowL]
  rw [hswap, hR] at hL
  have hle' : (∑ ξ : Fin L × ι → Bool, if E ξ then (1 : ℝ) else 0) * 2 ^ Fintype.card ι ≤
      ρ * 2 ^ Fintype.card (Fin L × ι) * 2 ^ Fintype.card ι := by linarith
  exact le_of_mul_le_mul_right hle' hpow

end Rows


/-! ## The rounds -/

section Rounds

variable [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (k : ℕ)

/-- The letter of slot `i` in a round with active slots `act`: the slot, its letter, and whether
it is active. -/
private def actLift (act : Finset ι) (i : ι) (s : σ) : ι × σ × Bool := (i, s, decide (i ∈ act))

/-- The endpoints of a round letter. -/
private def enA (p : ι × σ × Bool) : Sym2 V := en p.1 p.2.1

/-- The weight of a round letter: an inactive slot is a blank. -/
private def wtA (p : ι × σ × Bool) : ℝ := if p.2.2 then wt p.1 p.2.1 else 0

/-- **The packing of a round**: the canonical packing of the active slots `act`. -/
private noncomputable def roundPack (a : ι → σ) (act : Finset ι) : Finset ι :=
  canon (enA en) (wtA wt) k (fun i => actLift act i (a i)) univ

/-- **The active slots** before round `ℓ`: all slots before round `0`; after a round, the active
slots outside its packing whose coin of that round is heads. -/
private noncomputable def actSet (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) : ℕ → Finset ι
  | 0 => univ
  | ℓ + 1 => (actSet a ξ ℓ \ roundPack en wt k a (actSet a ξ ℓ)).filter
      fun i => coinAt ξ ℓ i = true

/-- The weights of round `ℓ` for the active slots `act`: `2^ℓ` times the weight of an active
positive slot, `0` otherwise. -/
private noncomputable def wOn (a : ι → σ) (act : Finset ι) (ℓ : ℕ) (i : ι) : ℝ :=
  if i ∈ act ∧ 0 < wt i (a i) then 2 ^ ℓ * wt i (a i) else 0

private lemma mem_roundPack {a : ι → σ} {act : Finset ι} {i : ι} (h : i ∈ roundPack en wt k a act) :
    i ∈ act ∧ 0 < wt i (a i) := by
  unfold roundPack at h
  rw [canon_univ] at h
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 h
  have hi := List.mem_toFinset.1 (forest_subset _ _ j hj)
  rw [mem_prio] at hi
  unfold wtA actLift at hi
  by_cases hia : i ∈ act
  · simp only [hia, decide_true, ite_true] at hi
    exact ⟨hia, hi⟩
  · simp [hia] at hi

private lemma card_roundPack_le (a : ι → σ) (act : Finset ι) :
    (roundPack en wt k a act).card ≤ k * (Fintype.card V - 1) := by
  unfold roundPack canon
  exact card_canonOn_le _ _ k _

private lemma actSet_succ_subset (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : ℕ) :
    actSet en wt k a ξ (ℓ + 1) ⊆ actSet en wt k a ξ ℓ := fun i hi => by
  rw [actSet, mem_filter, mem_sdiff] at hi
  exact hi.1.1

private lemma actSet_anti (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) {j j' : ℕ} (h : j ≤ j') :
    actSet en wt k a ξ j' ⊆ actSet en wt k a ξ j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (actSet_succ_subset en wt k a ξ _).trans ih

private lemma notMem_actSet_succ (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) {ℓ : ℕ} {i : ι}
    (h : i ∈ roundPack en wt k a (actSet en wt k a ξ ℓ)) : i ∉ actSet en wt k a ξ (ℓ + 1) := by
  rw [actSet, mem_filter, mem_sdiff]
  exact fun hi => hi.1.2 h

private lemma actSet_subset_lvl (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) :
    ∀ ℓ, actSet en wt k a ξ ℓ ⊆ lvl ξ ℓ
  | 0 => fun i _ => by simp [lvl]
  | ℓ + 1 => fun i hi => by
    rw [actSet, mem_filter, mem_sdiff] at hi
    have h := actSet_subset_lvl a ξ ℓ hi.1.1
    simp only [lvl, mem_filter, mem_univ, true_and] at h ⊢
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact h m hm
    · exact hi.2

private lemma actSet_congr (a : ι → σ) {L : ℕ} {ξ ξ' : Fin L × ι → Bool} :
    ∀ ℓ, (∀ j < ℓ, ∀ i, coinAt ξ j i = coinAt ξ' j i) →
      actSet en wt k a ξ ℓ = actSet en wt k a ξ' ℓ
  | 0, _ => rfl
  | ℓ + 1, h => by
    have ih := actSet_congr a ℓ fun j hj => h j (by omega)
    rw [actSet, actSet, ih]
    refine filter_congr fun i _ => ?_
    rw [h ℓ (by omega) i]

private lemma coinAt_updRow_self {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) (c : ι → Bool) (i : ι) :
    coinAt (updRow ξ ℓ c) ℓ i = c i := by
  simp [coinAt, updRow, ℓ.isLt]

private lemma coinAt_updRow_ne {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : Fin L) (c : ι → Bool) {j : ℕ}
    (hj : j ≠ ℓ) (i : ι) : coinAt (updRow ξ ℓ c) j i = coinAt ξ j i := by
  unfold coinAt updRow
  by_cases h : j < L
  · rw [dite_eq_left h, dite_eq_left h]
    have : (⟨j, h⟩ : Fin L) ≠ ℓ := fun h' => hj (by rw [← h'])
    simp [this]
  · rw [dite_eq_right h, dite_eq_right h]

/-- **A failed round** for the active slots `act` and the round's coins `c`: some cut of the
active slots at weight `2^ℓ` moves by more than the factor `η`. -/
private def RoundBad (a : ι → σ) (η : ℝ) (ℓ : ℕ) (act : Finset ι) (c : ι → Bool) : Prop :=
  ∃ S : Finset V, η * slotCut (fun i => en i (a i)) (wOn wt a act ℓ) S <
    |slotCut (fun i => en i (a i))
        (fun i => roundMult (roundPack en wt k a act) c i * wOn wt a act ℓ i) S -
      slotCut (fun i => en i (a i)) (wOn wt a act ℓ) S|

/-- **One round fails with probability at most `ρ`**, for fixed active slots. -/
private lemma coinProb_roundBad_le (a : ι → σ) (ℓ : ℕ) (act : Finset ι) {η ρ : ℝ} (hη : 0 < η)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hk : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun c : ι → Bool => RoundBad en wt k a η ℓ act c) ≤ ρ := by
  have hw : ∀ i, 0 ≤ wOn wt a act ℓ i := fun i => by
    unfold wOn
    split_ifs with h
    · exact mul_nonneg (by positivity) h.2.le
    · exact le_rfl
  have hmem : ∀ i ∈ prio (wtA wt) (fun i => actLift act i (a i)),
      wOn wt a act ℓ i = 2 ^ ℓ * wtA wt (actLift act i (a i)) := by
    intro i hi
    rw [mem_prio] at hi
    unfold wtA actLift at hi ⊢
    by_cases hia : i ∈ act
    · simp only [hia, decide_true, ite_true] at hi ⊢
      unfold wOn
      rw [ite_eq_left ⟨hia, hi⟩]
    · simp [hia] at hi
  have hsort : (prio (wtA wt) (fun i => actLift act i (a i))).Pairwise
      fun i i' => wOn wt a act ℓ i' ≤ wOn wt a act ℓ i := by
    refine (prio_pairwise (wtA wt) _).imp_of_mem fun {i i'} hi hi' h => ?_
    rw [hmem i hi, hmem i' hi']
    have : wtA wt (actLift act i' (a i')) ≤ wtA wt (actLift act i (a i)) := by
      rcases h with h | ⟨h, -⟩
      · exact h.le
      · exact h.ge
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hl : ∀ i, 0 < wOn wt a act ℓ i → i ∈ prio (wtA wt) (fun i => actLift act i (a i)) := by
    intro i hi
    unfold wOn at hi
    split_ifs at hi with h
    · rw [mem_prio]
      unfold wtA actLift
      simp only [h.1, decide_true, ite_true]
      exact h.2
    · exact absurd hi (lt_irrefl 0)
  have := halfSample_allCuts_packing (fun i => en i (a i)) (wOn wt a act ℓ) hw
    (prio (wtA wt) (fun i => actLift act i (a i))) (prio_nodup _ _) hsort hl hη hρ hρ1 hk
  have hpack : packing (fun i => en i (a i)) (prio (wtA wt) (fun i => actLift act i (a i))) k =
      roundPack en wt k a act := by
    unfold roundPack
    rw [canon_univ]
    rfl
  rw [hpack] at this
  exact this

/-- **Round `ℓ` fails with probability at most `ρ`** over the whole coin table, conditioning on
the earlier rounds. -/
private lemma coinProb_roundBad_actSet_le (a : ι → σ) {L : ℕ} (ℓ : Fin L) {η ρ : ℝ} (hη : 0 < η)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hk : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k) :
    coinProb (fun ξ : Fin L × ι → Bool =>
      RoundBad en wt k a η ℓ (actSet en wt k a ξ ℓ) (fun i => coinAt ξ ℓ i)) ≤ ρ := by
  refine coinProb_row_le ℓ _ fun ξ => ?_
  have hact : ∀ c, actSet en wt k a (updRow ξ ℓ c) ℓ = actSet en wt k a ξ ℓ := fun c =>
    actSet_congr en wt k a ℓ fun j hj i => coinAt_updRow_ne ξ ℓ c (by omega) i
  have hc : ∀ c, (fun i => coinAt (updRow ξ ℓ c) ℓ i) = c := fun c =>
    funext fun i => coinAt_updRow_self ξ ℓ c i
  simp only [hact, hc]
  exact coinProb_roundBad_le en wt k a ℓ _ hη hρ hρ1 hk

end Rounds

/-! ## The potential -/

section Potential

variable [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (k : ℕ)

/-- The weights recorded in round `j`: those of the round's packing. -/
private noncomputable def frozenW (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (j : ℕ) (i : ι) : ℝ :=
  if i ∈ roundPack en wt k a (actSet en wt k a ξ j) then wOn wt a (actSet en wt k a ξ j) j i
  else 0

omit [LinearOrder ι] [Fintype σ] [DecidableEq σ] in
private lemma slotCut_add (ends : ι → Sym2 V) (f g : ι → ℝ) (S : Finset V) :
    slotCut ends (fun i => f i + g i) S = slotCut ends f S + slotCut ends g S := by
  unfold slotCut
  exact sum_add_distrib

omit [LinearOrder ι] [Fintype σ] [DecidableEq σ] in
private lemma slotCut_nonneg (ends : ι → Sym2 V) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (S : Finset V) :
    0 ≤ slotCut ends f S := by
  unfold slotCut
  exact sum_nonneg fun i _ => hf i

omit [LinearOrder ι] [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V] in
private lemma wOn_nonneg (a : ι → σ) (act : Finset ι) (ℓ : ℕ) (i : ι) : 0 ≤ wOn wt a act ℓ i := by
  unfold wOn
  split_ifs with h
  · exact mul_nonneg (by positivity) h.2.le
  · exact le_rfl

private lemma frozenW_nonneg (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (j : ℕ) (i : ι) :
    0 ≤ frozenW en wt k a ξ j i := by
  unfold frozenW
  split_ifs
  · exact wOn_nonneg wt a _ j i
  · exact le_rfl

/-- **The round identity**: the multiplier of a round times the round's weights splits into the
recorded weights and the weights of the next round. -/
private lemma roundMult_split (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (ℓ : ℕ) (i : ι) :
    roundMult (roundPack en wt k a (actSet en wt k a ξ ℓ)) (fun i => coinAt ξ ℓ i) i *
        wOn wt a (actSet en wt k a ξ ℓ) ℓ i =
      frozenW en wt k a ξ ℓ i + wOn wt a (actSet en wt k a ξ (ℓ + 1)) (ℓ + 1) i := by
  have hnext : i ∈ actSet en wt k a ξ (ℓ + 1) ↔ (i ∈ actSet en wt k a ξ ℓ ∧
      i ∉ roundPack en wt k a (actSet en wt k a ξ ℓ)) ∧ coinAt ξ ℓ i = true := by
    rw [actSet, mem_filter, mem_sdiff]
  unfold roundMult frozenW
  by_cases hB : i ∈ roundPack en wt k a (actSet en wt k a ξ ℓ)
  · have h0 : wOn wt a (actSet en wt k a ξ (ℓ + 1)) (ℓ + 1) i = 0 := by
      unfold wOn
      rw [ite_eq_right fun h => absurd (hnext.1 h.1).1.2 (not_not.2 hB)]
    rw [ite_eq_left hB, ite_eq_left hB, h0]
    ring
  · rw [ite_eq_right hB, ite_eq_right hB, zero_add]
    by_cases hc : coinAt ξ ℓ i = true
    · rw [ite_eq_left hc]
      unfold wOn
      by_cases ha : i ∈ actSet en wt k a ξ ℓ ∧ 0 < wt i (a i)
      · rw [ite_eq_left ha, ite_eq_left ⟨hnext.2 ⟨⟨ha.1, hB⟩, hc⟩, ha.2⟩, pow_succ]
        ring
      · rw [ite_eq_right ha, ite_eq_right fun h => ha ⟨(hnext.1 h.1).1.1, h.2⟩]
        ring
    · rw [ite_eq_right hc, zero_mul]
      unfold wOn
      rw [ite_eq_right fun h => hc (hnext.1 h.1).2]

/-- **The potential** after `ℓ` rounds: the cut of the records so far plus the cut of the active
slots at weight `2^ℓ`. While the rounds succeed it stays within `(1 ± η)^ℓ` of the input cut. -/
private lemma potential_bounds (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (S : Finset V) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : ∀ ℓ,
    (∀ j < ℓ, ¬ RoundBad en wt k a η j (actSet en wt k a ξ j) (fun i => coinAt ξ j i)) →
      (1 - η) ^ ℓ * slotCut (fun i => en i (a i)) (wOn wt a univ 0) S ≤
        (∑ j ∈ range ℓ, slotCut (fun i => en i (a i)) (frozenW en wt k a ξ j) S) +
          slotCut (fun i => en i (a i)) (wOn wt a (actSet en wt k a ξ ℓ) ℓ) S ∧
      (∑ j ∈ range ℓ, slotCut (fun i => en i (a i)) (frozenW en wt k a ξ j) S) +
          slotCut (fun i => en i (a i)) (wOn wt a (actSet en wt k a ξ ℓ) ℓ) S ≤
        (1 + η) ^ ℓ * slotCut (fun i => en i (a i)) (wOn wt a univ 0) S
  | 0, _ => by simp [actSet]
  | ℓ + 1, hgood => by
    set ends : ι → Sym2 V := fun i => en i (a i) with hends
    obtain ⟨ih1, ih2⟩ := potential_bounds a ξ S hη0 hη1 ℓ fun j hj => hgood j (by omega)
    set F := ∑ j ∈ range ℓ, slotCut ends (frozenW en wt k a ξ j) S with hF
    set X := slotCut ends (wOn wt a (actSet en wt k a ξ ℓ) ℓ) S with hX
    set X0 := slotCut ends (wOn wt a univ 0) S with hX0
    have hF0 : 0 ≤ F := sum_nonneg fun j _ =>
      slotCut_nonneg ends (fun i => frozenW_nonneg en wt k a ξ j i) S
    have hXn : 0 ≤ X := slotCut_nonneg ends (fun i => wOn_nonneg wt a _ ℓ i) S
    have hX0n : 0 ≤ X0 := slotCut_nonneg ends (fun i => wOn_nonneg wt a _ 0 i) S
    have hsplit : slotCut ends (fun i => roundMult (roundPack en wt k a (actSet en wt k a ξ ℓ))
        (fun i => coinAt ξ ℓ i) i * wOn wt a (actSet en wt k a ξ ℓ) ℓ i) S =
        slotCut ends (frozenW en wt k a ξ ℓ) S +
          slotCut ends (wOn wt a (actSet en wt k a ξ (ℓ + 1)) (ℓ + 1)) S := by
      rw [← slotCut_add]
      unfold slotCut
      exact sum_congr rfl fun i _ => roundMult_split en wt k a ξ ℓ i
    have hround := hgood ℓ (Nat.lt_succ_self ℓ)
    unfold RoundBad at hround
    push Not at hround
    have hS := hround S
    rw [hsplit] at hS
    have habs := abs_le.1 (le_trans hS le_rfl)
    rw [sum_range_succ]
    have hη1' : 0 ≤ 1 - η := by linarith
    constructor
    · calc (1 - η) ^ (ℓ + 1) * X0 = (1 - η) * ((1 - η) ^ ℓ * X0) := by ring
        _ ≤ (1 - η) * (F + X) := mul_le_mul_of_nonneg_left ih1 hη1'
        _ ≤ F + slotCut ends (frozenW en wt k a ξ ℓ) S +
              slotCut ends (wOn wt a (actSet en wt k a ξ (ℓ + 1)) (ℓ + 1)) S := by
            nlinarith [habs.1]
    · calc F + slotCut ends (frozenW en wt k a ξ ℓ) S +
            slotCut ends (wOn wt a (actSet en wt k a ξ (ℓ + 1)) (ℓ + 1)) S
          ≤ (1 + η) * (F + X) := by nlinarith [habs.2]
        _ ≤ (1 + η) * ((1 + η) ^ ℓ * X0) := mul_le_mul_of_nonneg_left ih2 (by linarith)
        _ = (1 + η) ^ (ℓ + 1) * X0 := by ring

end Potential

/-! ## The ideal output -/

section Ideal

variable [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (k : ℕ)

/-- **The records of the rounds** for the coins `ξ` when every packing is computed exactly. -/
private noncomputable def idealRecs (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) :
    Fin L → Finset (ι × σ) :=
  fun j => recs a (roundPack en wt k a (actSet en wt k a ξ j))

omit [LinearOrder ι] [Fintype σ] in
/-- The records of all rounds, each with the exponent of its round. -/
private def flatRecs {L : ℕ} (R : Fin L → Finset (ι × σ)) : Finset (ι × σ × ℕ) :=
  univ.biUnion fun j => (R j).image fun p => (p.1, p.2, (j : ℕ))

omit [LinearOrder ι] [Fintype σ] [Fintype V] [DecidableEq V] in
private lemma mem_flatRecs {L : ℕ} {R : Fin L → Finset (ι × σ)} {h : ι × σ × ℕ} :
    h ∈ flatRecs R ↔ ∃ j : Fin L, (h.1, h.2.1) ∈ R j ∧ h.2.2 = j := by
  unfold flatRecs
  simp only [mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨j, hp, rfl⟩
  · rintro ⟨j, hp, hj⟩
    exact ⟨j, (h.1, h.2.1), hp, by rw [← hj]⟩

omit [LinearOrder ι] in
private lemma mem_recs' {a : ι → σ} {A : Finset ι} {i : ι} {s : σ} :
    (i, s) ∈ recs a A ↔ i ∈ A ∧ s = a i := by
  unfold recs
  simp only [mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl, rfl⟩

/-- The cut of the ideal records, round by round. -/
private lemma recCut_flatRecs (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) (S : Finset V) :
    recCut en wt (flatRecs (idealRecs en wt k a ξ)) S =
      ∑ j ∈ range L, slotCut (fun i => en i (a i)) (frozenW en wt k a ξ j) S := by
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin L))) fun j =>
      (idealRecs en wt k a ξ j).image fun p => (p.1, p.2, (j : ℕ)) := by
    intro j _ j' _ hjj'
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 hh
    obtain ⟨p', -, hp'⟩ := mem_image.1 hh'
    exact hjj' (Fin.ext (Prod.mk.inj (Prod.mk.inj hp').2).2.symm)
  have hinj : ∀ j : Fin L, Set.InjOn (fun p : ι × σ => (p.1, p.2, (j : ℕ)))
      (idealRecs en wt k a ξ j : Set (ι × σ)) := by
    intro j p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hinj' : ∀ A : Finset ι, Set.InjOn (fun i : ι => (i, a i)) (A : Set ι) :=
    fun A i _ i' _ h => (Prod.mk.inj h).1
  unfold recCut flatRecs
  rw [sum_filter, sum_biUnion hdisj, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_image (hinj j)]
  unfold idealRecs recs
  rw [sum_image (hinj' _)]
  unfold slotCut frozenW crossing
  rw [sum_ite_mem, ← sum_filter]
  refine sum_congr ?_ fun i hi => ?_
  · ext i
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    exact and_comm
  · have hB := (mem_inter.1 hi).2
    have h := mem_roundPack en wt k hB
    unfold wOn
    rw [ite_eq_left h]

/-- **The ideal records are a sparsifier** when every round succeeds and no positive slot is still
active after the last round. -/
private lemma idealRecs_isSlotSparsifier (a : ι → σ) {L : ℕ} (ξ : Fin L × ι → Bool) {ε η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hlow : 1 ≤ (1 + ε) * (1 - η) ^ L)
    (hup : (1 + η) ^ L ≤ 1 + ε)
    (hgood : ∀ j < L, ¬ RoundBad en wt k a η j (actSet en wt k a ξ j) (fun i => coinAt ξ j i))
    (hlast : ∀ i ∈ actSet en wt k a ξ L, ¬ 0 < wt i (a i)) :
    IsSlotSparsifier en wt ε (L * (k * (Fintype.card V - 1))) a
      (flatRecs (idealRecs en wt k a ξ)) := by
  refine ⟨fun h hh => ?_, fun h hh h' hh' hhh' => ?_, ?_, fun S => ?_⟩
  · obtain ⟨j, hj, -⟩ := mem_flatRecs.1 hh
    obtain ⟨hB, hs⟩ := mem_recs'.1 hj
    exact ⟨hs, hs ▸ (mem_roundPack en wt k hB).2⟩
  · obtain ⟨j, hj, hj2⟩ := mem_flatRecs.1 hh
    obtain ⟨j', hj', hj2'⟩ := mem_flatRecs.1 hh'
    obtain ⟨hB, hs⟩ := mem_recs'.1 hj
    obtain ⟨hB', hs'⟩ := mem_recs'.1 hj'
    rw [← hhh'] at hB' hs'
    have hjj : (j : ℕ) = j' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact notMem_actSet_succ en wt k a ξ hB
          (actSet_anti en wt k a ξ hlt (mem_roundPack en wt k hB').1)
      · exact notMem_actSet_succ en wt k a ξ hB'
          (actSet_anti en wt k a ξ hlt (mem_roundPack en wt k hB).1)
    obtain ⟨i, s, l⟩ := h
    obtain ⟨i', s', l'⟩ := h'
    simp only at hs hs' hj2 hj2' hhh' ⊢
    rw [hs, hs', hj2, hj2', hjj, hhh']
  · unfold flatRecs
    refine card_biUnion_le.trans ?_
    calc ∑ j : Fin L, ((idealRecs en wt k a ξ j).image fun p => (p.1, p.2, (j : ℕ))).card
        ≤ ∑ _j : Fin L, k * (Fintype.card V - 1) := by
          refine sum_le_sum fun j _ => card_image_le.trans ?_
          unfold idealRecs recs
          exact card_image_le.trans (card_roundPack_le en wt k a _)
      _ = L * (k * (Fintype.card V - 1)) := by simp
  · obtain ⟨h1, h2⟩ := potential_bounds en wt k a ξ S hη0 hη1 L hgood
    have hlast0 : slotCut (fun i => en i (a i)) (wOn wt a (actSet en wt k a ξ L) L) S = 0 := by
      unfold slotCut
      refine sum_eq_zero fun i _ => ?_
      unfold wOn
      rw [ite_eq_right fun h => hlast i h.1 h.2]
    have htab : tableCut en wt a S = slotCut (fun i => en i (a i)) (wOn wt a univ 0) S := by
      unfold tableCut slotCut crossing wOn
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hc : crosses S (en i (a i)) = true <;> by_cases hw : 0 < wt i (a i) <;>
        simp [hc, hw]
    rw [← recCut_flatRecs, hlast0, add_zero] at h1 h2
    rw [htab]
    have hX0 : 0 ≤ slotCut (fun i => en i (a i)) (wOn wt a univ 0) S :=
      slotCut_nonneg _ (fun i => wOn_nonneg wt a _ 0 i) S
    constructor
    · calc slotCut (fun i => en i (a i)) (wOn wt a univ 0) S
          ≤ (1 + ε) * (1 - η) ^ L * slotCut (fun i => en i (a i)) (wOn wt a univ 0) S := by
            nlinarith
        _ = (1 + ε) * ((1 - η) ^ L * slotCut (fun i => en i (a i)) (wOn wt a univ 0) S) := by
            ring
        _ ≤ _ := by
            have hp := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) L
            exact mul_le_mul_of_nonneg_left h1 (by nlinarith)
    · exact h2.trans (mul_le_mul_of_nonneg_right hup hX0)

end Ideal

/-! ## The program -/

section Program

variable [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) (k : ℕ)

/-- **The rounds as an adaptive program**, for the coin table `ξ`: with `r` rounds left, the next
round `ℓ`, the active slots `act` and the records `R` so far, call the packing of `act`
(`P act`), record its outcome `D` as round `ℓ`, and keep active the slots of `act` outside `D`
whose coin of round `ℓ` is heads. -/
private noncomputable def roundProg (Qc : ℕ) (P : Finset ι → (ι → σ) → Finset (ι × σ) → ℝ)
    (hP : ∀ act, Realizes (id : (ι → σ) → ι → σ) Qc (P act)) {L : ℕ} (ξ : Fin L × ι → Bool) :
    ℕ → ℕ → Finset ι → (Fin L → Finset (ι × σ)) → Prog ι σ (Fin L → Finset (ι × σ))
  | 0, _, _, R => .ret R
  | r + 1, ℓ, act, R => .call (Finset (ι × σ)) Qc (P act) (hP act) fun D =>
      roundProg Qc P hP ξ r (ℓ + 1) ((act \ D.image Prod.fst).filter fun i => coinAt ξ ℓ i = true)
        (fun j => if (j : ℕ) = ℓ then D else R j)

private lemma roundProg_budget_le (Qc : ℕ) (P : Finset ι → (ι → σ) → Finset (ι × σ) → ℝ)
    (hP : ∀ act, Realizes (id : (ι → σ) → ι → σ) Qc (P act)) {L : ℕ} (ξ : Fin L × ι → Bool) :
    ∀ r ℓ act R, (roundProg Qc P hP ξ r ℓ act R).budget ≤ r * Qc
  | 0, _, _, _ => by simp [roundProg, Prog.budget]
  | r + 1, ℓ, act, R => by
    have hsup : (univ.sup fun D : Finset (ι × σ) =>
        (roundProg Qc P hP ξ r (ℓ + 1) ((act \ D.image Prod.fst).filter
          fun i => coinAt ξ ℓ i = true) (fun j => if (j : ℕ) = ℓ then D else R j)).budget) ≤
        r * Qc :=
      Finset.sup_le fun D _ => roundProg_budget_le Qc P hP ξ r _ _ _
    have h := Prog.budget_call (Finset (ι × σ)) Qc (P act) (hP act) fun D =>
      roundProg Qc P hP ξ r (ℓ + 1) ((act \ D.image Prod.fst).filter
        fun i => coinAt ξ ℓ i = true) (fun j => if (j : ℕ) = ℓ then D else R j)
    change (Prog.call _ Qc _ _ _).budget ≤ (r + 1) * Qc
    rw [h]
    nlinarith

omit [LinearOrder ι] in
private lemma image_fst_recs' (a : ι → σ) (A : Finset ι) : (recs a A).image Prod.fst = A := by
  unfold recs
  rw [image_image]
  exact image_id

/-- **Correctness of the rounds** for a fixed coin table: if every packing call errs with
probability at most `β`, then from the true state before round `ℓ` the program returns the ideal
records except with probability `r β`. -/
private lemma roundProg_bad_le (a : ι → σ) (Qc : ℕ) (P : Finset ι → (ι → σ) → Finset (ι × σ) → ℝ)
    (hP : ∀ act, Realizes (id : (ι → σ) → ι → σ) Qc (P act)) {β : ℝ} (hβ : 0 ≤ β)
    (herr : ∀ act, ∑ D, (if D = recs a (roundPack en wt k a act) then 0 else P act a D) ≤ β)
    {L : ℕ} (ξ : Fin L × ι → Bool) :
    ∀ r ℓ (R : Fin L → Finset (ι × σ)), ℓ + r = L →
      (∀ j : Fin L, R j = if (j : ℕ) < ℓ then idealRecs en wt k a ξ j else ∅) →
      ∑ o, (if o = idealRecs en wt k a ξ then 0 else
        (roundProg Qc P hP ξ r ℓ (actSet en wt k a ξ ℓ) R).law a o) ≤ r * β
  | 0, ℓ, R, hℓ, hR => by
    have hR' : R = idealRecs en wt k a ξ := funext fun j => by
      rw [hR j, ite_eq_left (by omega)]
    subst hR'
    simp only [roundProg, Prog.law]
    rw [Nat.cast_zero, zero_mul]
    refine le_of_eq (sum_eq_zero fun o _ => ?_)
    by_cases h : o = idealRecs en wt k a ξ <;> simp [h]
  | r + 1, ℓ, R, hℓ, hR => by
    have key := Prog.bad_call_le a
      (fun D => D = recs a (roundPack en wt k a (actSet en wt k a ξ ℓ)))
      (fun o => o = idealRecs en wt k a ξ) (k := fun D =>
        roundProg Qc P hP ξ r (ℓ + 1) ((actSet en wt k a ξ ℓ \ D.image Prod.fst).filter
          fun i => coinAt ξ ℓ i = true) (fun j => if (j : ℕ) = ℓ then D else R j))
      (hP := hP (actSet en wt k a ξ ℓ)) (mul_nonneg (Nat.cast_nonneg r) hβ) (herr _)
      fun D hD => by
        have hact : (actSet en wt k a ξ ℓ \ D.image Prod.fst).filter
            (fun i => coinAt ξ ℓ i = true) = actSet en wt k a ξ (ℓ + 1) := by
          rw [hD, image_fst_recs']
          rfl
        rw [hact]
        refine roundProg_bad_le a Qc P hP hβ herr ξ r (ℓ + 1) _ (by omega) fun j => ?_
        by_cases hj : (j : ℕ) = ℓ
        · rw [ite_eq_left hj, ite_eq_left (by omega), hD]
          unfold idealRecs
          rw [hj]
        · rw [ite_eq_right hj, hR j]
          by_cases hjl : (j : ℕ) < ℓ
          · rw [ite_eq_left hjl, ite_eq_left (by omega)]
          · rw [ite_eq_right hjl, ite_eq_right (by omega)]
    refine key.trans (le_of_eq ?_)
    push_cast
    ring

end Program

/-! ## Assembly -/

omit [DecidableEq ι] in
open Classical in
private lemma coinProb_eq_sum {κ : Type} [Fintype κ] [DecidableEq κ] (p : (κ → Bool) → Prop) :
    coinProb p = (∑ c, if p c then (1 : ℝ) else 0) / Fintype.card (κ → Bool) := by
  unfold coinProb
  rw [Finset.sum_boole]

/-! ## The sparsifier -/

/-- **The cut sparsifier on a table of slots** [the note, Theorem `thm:main`]: for `0 < ε ≤ 1` and
`0 < δ ≤ 1`, one algorithm, for any promise `X` read through `read`, returns a `(1 + ε)`-cut
sparsifier of the table with at most `sparsSize N n ε δ` records, with error at most `δ`, within
`sparsBudget N n ε δ` queries, `N = |ι|`, `n = |V|`. The order on the slots breaks ties between
equal weights. -/
theorem sparsifySlots [LinearOrder ι] (en : ι → σ → Sym2 V) (wt : ι → σ → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Type} [Fintype X]
    (read : X → ι → σ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ × ℕ)) W),
      SolvesWithErrorOn A (sparsBudget (Fintype.card ι) (Fintype.card V) ε δ) read
        (fun x H => IsSlotSparsifier en wt ε
          (sparsSize (Fintype.card ι) (Fintype.card V) ε δ) (read x) H) δ := by
  classical
  set N := Fintype.card ι with hN
  set n := Fintype.card V with hn
  set L := sparsRounds N δ with hL
  set k := sparsForests N n ε δ with hk
  set t := sparsConf N δ with ht
  set Qc := packBudget N n k t with hQc
  set η : ℝ := ε / (2 * L) with hη
  set ρ : ℝ := δ / (4 * L) with hρ
  have hL1 : 1 ≤ L := by simp [hL, sparsRounds]
  have ht1 : 1 ≤ t := by simp [ht, sparsConf]
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  -- the parameters
  have hkρ : 4 / η ^ 2 * Real.log (4 * Fintype.card V * Fintype.card ι ^ 2 / ρ) ≤ k := by
    rw [hk]
    exact Nat.le_ceil _
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    linarith
  have hLρ : (L : ℝ) * ρ = δ / 4 := by
    rw [hρ]
    field_simp
  have hpowL : (4 * N / δ : ℝ) < 2 ^ L := by
    have h0 : ⌈4 * (N : ℝ) / δ⌉₊ < 2 ^ (Nat.log 2 ⌈4 * (N : ℝ) / δ⌉₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hLd : L = Nat.log 2 ⌈4 * (N : ℝ) / δ⌉₊ + 1 := by rw [hL]; rfl
    have h1 : ⌈4 * (N : ℝ) / δ⌉₊ < 2 ^ L := by rw [hLd]; exact h0
    have h2 := Nat.le_ceil (4 * (N : ℝ) / δ)
    have h3 : ((⌈4 * (N : ℝ) / δ⌉₊ : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 h3
    linarith
  have hsurv : (N : ℝ) / 2 ^ L ≤ δ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hpowL
    linarith
  have hpowt : (4 * L / δ : ℝ) < 2 ^ t := by
    have h0 : ⌈4 * (L : ℝ) / δ⌉₊ < 2 ^ (Nat.log 2 ⌈4 * (L : ℝ) / δ⌉₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have htd : t = Nat.log 2 ⌈4 * (L : ℝ) / δ⌉₊ + 1 := by rw [ht]; rfl
    have h1 : ⌈4 * (L : ℝ) / δ⌉₊ < 2 ^ t := by rw [htd]; exact h0
    have h2 := Nat.le_ceil (4 * (L : ℝ) / δ)
    have h3 : ((⌈4 * (L : ℝ) / δ⌉₊ : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 h3
    linarith
  have hβ : (L : ℝ) * (1 / 2) ^ t ≤ δ / 4 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hpowt
    linarith
  have hlowB : 1 - ε / 2 ≤ (1 - η) ^ L := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) L
    rw [← sub_eq_add_neg] at h
    have hLη : (L : ℝ) * η = ε / 2 := by
      rw [hη]
      field_simp
    linarith [show (L : ℝ) * -η = -(ε / 2) by rw [mul_neg, hLη]]
  have hlow : 1 ≤ (1 + ε) * (1 - η) ^ L := by
    nlinarith
  have hup : (1 + η) ^ L ≤ 1 + ε := by
    have h1 : (1 + η) ^ L * (1 - η) ^ L ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h2 : (1 + η) ^ L * (1 - ε / 2) ≤ 1 := by
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + η) L]
    have h3 : 0 < 1 - ε / 2 := by linarith
    have h4 : 1 ≤ (1 + ε) * (1 - ε / 2) := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) h3
  -- the packing calls
  have hpack : ∀ act : Finset ι, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Finset (ι × σ)) W), ComputesWithErrorOn A Qc (id : (ι → σ) → ι → σ)
        (fun a => recs a (roundPack en wt k a act)) ((1 / 2) ^ t) :=
    fun act => learnPacking_lift (enA en) (wtA wt) k (actLift act) (X := ι → σ) id ht1
  choose PW hPW hPW' PA hPA using hpack
  let P : Finset ι → (ι → σ) → Finset (ι × σ) → ℝ := fun act a D => (PA act).prob a Qc D
  have hP : ∀ act, Realizes (id : (ι → σ) → ι → σ) Qc (P act) :=
    fun act => ⟨PW act, hPW act, hPW' act, PA act, fun _ _ => rfl⟩
  have herr : ∀ a act, ∑ D, (if D = recs a (roundPack en wt k a act) then 0 else P act a D) ≤
      (1 / 2) ^ t := by
    intro a act
    have hsum : ∑ D, P act a D = 1 := by
      simp only [P, QAlg.prob]
      exact sum_qProb_eq_one ((PA act).state_isQState _ _) _
    have h1 : 1 - (1 / 2 : ℝ) ^ t ≤ P act a (recs a (roundPack en wt k a act)) := hPA act a
    have hsplit : ∀ D, (if D = recs a (roundPack en wt k a act) then 0 else P act a D) =
        P act a D - (if D = recs a (roundPack en wt k a act) then P act a D else 0) := fun D => by
      split_ifs <;> ring
    rw [sum_congr rfl fun D _ => hsplit D, sum_sub_distrib, hsum, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    linarith
  -- one program for each coin table, and their mixture
  let prog : (Fin L × ι → Bool) → Prog ι σ (Fin L → Finset (ι × σ)) :=
    fun ξ => roundProg Qc P hP ξ L 0 univ (fun _ => ∅)
  have hreal : ∀ ξ, Realizes (id : (ι → σ) → ι → σ) (prog ξ).budget
      (fun a o => (prog ξ).law a o) := fun ξ => (prog ξ).realizes
  choose AW hAW hAW' AA hAA using hreal
  have hAA' : ∀ ξ a o, (AA ξ).prob a ((prog ξ).budget) o = (prog ξ).law a o := fun ξ a o =>
    hAA ξ a o
  have hΩ : (0 : ℝ) < Fintype.card (Fin L × ι → Bool) := by exact_mod_cast Fintype.card_pos
  obtain ⟨W', hW', hW'', B, hB⟩ := exists_mixture (Ω := Fin L × ι → Bool)
    (fun _ => 1 / (Fintype.card (Fin L × ι → Bool) : ℝ)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun ξ => (prog ξ).budget) (L * Qc)
    (fun ξ => roundProg_budget_le Qc P hP ξ L 0 univ _) AA
  have hbud : sparsBudget N n ε δ = L * Qc := rfl
  have hsize : sparsSize N n ε δ = L * (k * (n - 1)) := rfl
  clear_value Qc η ρ k t L
  -- the error for one table
  have hmain : ∀ a : ι → σ, 1 - δ ≤ ∑ o, (if IsSlotSparsifier en wt ε (L * (k * (n - 1))) a
      (flatRecs o) then B.prob a (L * Qc) o else 0) := by
    intro a
    set G : (Fin L → Finset (ι × σ)) → Prop :=
      fun o => IsSlotSparsifier en wt ε (L * (k * (n - 1))) a (flatRecs o) with hG
    set bad : (Fin L × ι → Bool) → ℝ :=
      fun ξ => ∑ o, (if G o then 0 else (prog ξ).law a o) with hbad
    set good : (Fin L × ι → Bool) → Prop := fun ξ =>
      (∀ j < L, ¬ RoundBad en wt k a η j (actSet en wt k a ξ j) (fun i => coinAt ξ j i)) ∧
        ∀ i ∈ actSet en wt k a ξ L, ¬ 0 < wt i (a i) with hgood
    have hsumlaw : ∀ ξ, ∑ o, (prog ξ).law a o = 1 := fun ξ => Prog.sum_law a (prog ξ)
    have hgoodsum : ∀ ξ, ∑ o, (if G o then (prog ξ).law a o else 0) = 1 - bad ξ := by
      intro ξ
      rw [← hsumlaw ξ, hbad, ← sum_sub_distrib]
      refine sum_congr rfl fun o _ => ?_
      split_ifs <;> ring
    have hbad1 : ∀ ξ, bad ξ ≤ 1 := fun ξ => by
      rw [← hsumlaw ξ]
      refine sum_le_sum fun o _ => ?_
      split_ifs
      · exact Prog.law_nonneg a _ o
      · exact le_rfl
    have hbadgood : ∀ ξ, good ξ → bad ξ ≤ L * (1 / 2) ^ t := by
      rintro ξ ⟨hr, hl⟩
      have hideal : G (idealRecs en wt k a ξ) :=
        idealRecs_isSlotSparsifier en wt k a ξ hη0.le hη1 hlow hup hr hl
      have h := roundProg_bad_le en wt k a Qc P hP (by positivity) (herr a) ξ L 0 (fun _ => ∅)
        (by omega) fun j => by simp
      refine le_trans (sum_le_sum fun o _ => ?_) h
      by_cases hGo : G o
      · rw [ite_eq_left hGo]
        split_ifs
        · exact le_rfl
        · exact Prog.law_nonneg a _ o
      · have hne : o ≠ idealRecs en wt k a ξ := fun h' => hGo (h' ▸ hideal)
        rw [ite_eq_right hGo, ite_eq_right hne]
        exact le_rfl
    have hnotgood : coinProb (fun ξ => ¬ good ξ) ≤ L * ρ + N / 2 ^ L := by
      refine (coinProb_le_add (p := fun ξ : Fin L × ι → Bool =>
        ∃ j ∈ range L, RoundBad en wt k a η j (actSet en wt k a ξ j) (fun i => coinAt ξ j i))
        (q := fun ξ => (lvl ξ L).Nonempty) fun ξ hξ => ?_).trans ?_
      · by_cases hr : ∀ j < L, ¬ RoundBad en wt k a η j (actSet en wt k a ξ j)
            (fun i => coinAt ξ j i)
        · right
          have hl : ¬ ∀ i ∈ actSet en wt k a ξ L, ¬ 0 < wt i (a i) := fun hl => hξ ⟨hr, hl⟩
          push Not at hl
          obtain ⟨i, hi, -⟩ := hl
          exact ⟨i, actSet_subset_lvl en wt k a ξ L hi⟩
        · left
          push Not at hr
          obtain ⟨j, hj, hb⟩ := hr
          exact ⟨j, mem_range.2 hj, hb⟩
      · refine add_le_add ?_ (coinProb_lvl_nonempty_le L)
        refine (coinProb_le_sum (range L) _ fun ξ hξ => hξ).trans ?_
        calc ∑ j ∈ range L, coinProb (fun ξ : Fin L × ι → Bool =>
              RoundBad en wt k a η j (actSet en wt k a ξ j) (fun i => coinAt ξ j i))
            ≤ ∑ _j ∈ range L, ρ := sum_le_sum fun j hj =>
              coinProb_roundBad_actSet_le en wt k a ⟨j, mem_range.1 hj⟩ hη0 hρ0 hρ1 hkρ
          _ = L * ρ := by rw [sum_const, card_range, nsmul_eq_mul]
    have hbadle : ∀ ξ, bad ξ ≤ L * (1 / 2) ^ t + (if good ξ then 0 else 1) := by
      intro ξ
      by_cases hg : good ξ
      · rw [ite_eq_left hg]
        linarith [hbadgood ξ hg]
      · rw [ite_eq_right hg]
        have h0 : 0 ≤ (L : ℝ) * (1 / 2) ^ t := by positivity
        linarith [hbad1 ξ]
    have hcount : (∑ ξ : Fin L × ι → Bool, (if good ξ then (0 : ℝ) else 1)) =
        Fintype.card (Fin L × ι → Bool) * coinProb (fun ξ => ¬ good ξ) := by
      rw [coinProb_eq_sum]
      have hne : ∀ ξ : Fin L × ι → Bool,
          (if good ξ then (0 : ℝ) else 1) = if ¬ good ξ then 1 else 0 := fun ξ => by
        by_cases hg : good ξ <;> simp [hg]
      rw [sum_congr rfl fun ξ _ => hne ξ]
      field_simp
      congr 1
      funext ξ
      congr
    have htotal : ∑ ξ, bad ξ ≤ Fintype.card (Fin L × ι → Bool) * ((L : ℝ) * (1 / 2) ^ t) +
        Fintype.card (Fin L × ι → Bool) * coinProb (fun ξ => ¬ good ξ) := by
      calc ∑ ξ, bad ξ ≤ ∑ ξ : Fin L × ι → Bool,
            ((L : ℝ) * (1 / 2) ^ t + if good ξ then (0 : ℝ) else 1) :=
            sum_le_sum fun ξ _ => hbadle ξ
        _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcount]
    have hexp : ∑ o, (if G o then B.prob a (L * Qc) o else 0) =
        1 - 1 / (Fintype.card (Fin L × ι → Bool) : ℝ) * ∑ ξ, bad ξ := by
      calc ∑ o, (if G o then B.prob a (L * Qc) o else 0)
          = ∑ o, ∑ ξ : Fin L × ι → Bool, 1 / (Fintype.card (Fin L × ι → Bool) : ℝ) *
              (if G o then (prog ξ).law a o else 0) := by
            refine sum_congr rfl fun o _ => ?_
            rw [hB a o]
            split_ifs
            · exact sum_congr rfl fun ξ _ => by rw [hAA' ξ a o]
            · simp
        _ = ∑ ξ : Fin L × ι → Bool, 1 / (Fintype.card (Fin L × ι → Bool) : ℝ) *
              ∑ o, (if G o then (prog ξ).law a o else 0) := by
            rw [sum_comm]
            exact sum_congr rfl fun ξ _ => (mul_sum _ _ _).symm
        _ = _ := by
            simp_rw [hgoodsum]
            rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
              mul_sub, one_div_mul_cancel hΩ.ne']
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_left hnotgood hΩ.le
    have h3 : 1 / (Fintype.card (Fin L × ι → Bool) : ℝ) * ∑ ξ, bad ξ ≤ δ := by
      rw [one_div_mul_eq_div, div_le_iff₀ hΩ]
      nlinarith
    linarith
  refine ⟨W', hW', hW'', B.postcomp flatRecs, fun x => ?_⟩
  unfold successProbOn
  rw [QAlg.postcomp_state, hbud, hsize]
  refine (hmain (read x)).trans (le_of_eq ?_)
  rw [QAlg.postcomp_readout]
  exact (goodProb_eq_sum B.readout (fun o => IsSlotSparsifier en wt ε (L * (k * (n - 1)))
    (read x) (flatRecs o)) _).symm

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier

namespace QuantumQueryProblems.MinimumCut

open Finset

variable {V C : Type} [Fintype V] [DecidableEq V]

/-! ## Sparsifiers of weighted graphs -/

/-- **The cut of a set of records** `(e, c, ℓ)`: an edge `e` with weight `2^ℓ · dec c`. -/
def recWeight (dec : C → ℚ) (H : Finset (Sym2 V × C × ℕ)) (S : Finset V) : ℚ :=
  ∑ h ∈ H.filter (fun h => Upper.Sparsifier.crosses S h.1 = true), 2 ^ h.2.2 * dec h.2.1

/-- **A `(1 + ε)`-cut sparsifier of `G` with at most `M` records**: every record `(e, c, ℓ)` is an
edge of `G` whose weight is decoded from `c` (so the sparsifier gives it weight `2^ℓ w(e)`), no
edge is recorded twice, `|H| ≤ M`, and every cut, including the cuts of weight `0`, is preserved
within the factor `1 + ε` both ways. -/
def IsSparsifierRecs (G : WGraph V) (dec : C → ℚ) (ε : ℝ) (M : ℕ)
    (H : Finset (Sym2 V × C × ℕ)) : Prop :=
  (∀ h ∈ H, 0 < G.wPair h.1 ∧ dec h.2.1 = G.wPair h.1) ∧
  (∀ h ∈ H, ∀ h' ∈ H, h.1 = h'.1 → h = h') ∧ H.card ≤ M ∧
  ∀ S : Finset V, (cutWeight G S : ℝ) ≤ (1 + ε) * (recWeight dec H S : ℝ) ∧
    (recWeight dec H S : ℝ) ≤ (1 + ε) * (cutWeight G S : ℝ)

noncomputable instance (G : WGraph V) (dec : C → ℚ) (ε : ℝ) (M : ℕ) :
    DecidablePred (IsSparsifierRecs G dec ε M) :=
  Classical.decPred _

end QuantumQueryProblems.MinimumCut
