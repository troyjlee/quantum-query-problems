import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main
import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryComplexity.Quantum.IndexCopy
import QuantumQueryComplexity.Quantum.AdaptiveRun
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cut sparsifier in the adjacency array model

[the note, Theorem `thm:main` and Section "Putting the rounds together"; U3 of
`docs/minimum-cut/FORMALIZATION_PLAN.md`]. The input is any finite family `X` of weighted graphs
`G x` on `Fin n` with valid neighbour tables `nb x` (`IsNbrTable`, any order) and a public number
`m` of edges, read through the adjacency array (`arrayRead code`), with a decoder `dec` of the
weights (`dec (code w) = w` for every weight of every input graph).

The algorithm runs in two stages.

1. **The degrees.** Bounded enumeration over the `n` degree queries (`Upper.theorem_11`, moved to
   the degree positions by `Realizes.reindex`) lists the vertices of nonzero degree with their
   degrees; there are at most `2m` of them. Error at most `δ/2`, `4 s · enumBudget n (2m)` queries
   with `2^{−s} < δ/2` (`degConf`).
2. **The slots.** If the degrees `d` sum to `2m`, the `2m` positions `(v, i)`, `i < d v`, are
   numbered by a fixed bijection with `Fin (2m)`, and the slot sparsifier (`sparsifySlots`) runs
   on these `2m` slots (moved to the positions by `Realizes.reindex`) with error `δ/2`. The
   position `(v, i)` holding the neighbour `u` with code `c` is the edge `{v, u}` of weight
   `dec c` when `v < u`, and a blank otherwise, so every edge is one slot. Otherwise the output is
   empty.

* `sparsify_array`: one algorithm returns a `(1 + ε)`-cut sparsifier of `G x` as records
  (`IsSparsifierRecs`) with at most `sparsSize (2m) n ε (δ/2)` records, with error at most `δ`,
  within `sparsArrayBudget n m ε δ` array queries, for every valid neighbour order.
* `sparsify_array_u3`: the constant accuracy `ε = 1/100` of U3, at error `1/16`.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity Sparsifier

variable {n : ℕ} {C X : Type} [Fintype C] [DecidableEq C] [Fintype X]

/-- **The confidence of the degree stage**: `s = ⌊log₂ ⌈2/δ⌉⌋ + 1`, so that `2^{−s} < δ/2`. -/
noncomputable def degConf (δ : ℝ) : ℕ := Nat.log 2 ⌈2 / δ⌉₊ + 1

/-- **The query budget in the adjacency array**: the degrees with error `δ/2`, then the slot
sparsifier on `2m` slots with error `δ/2`. -/
noncomputable def sparsArrayBudget (n m : ℕ) (ε δ : ℝ) : ℕ :=
  4 * degConf δ * enumBudget n (2 * m) + sparsBudget (2 * m) n ε (δ / 2)

/-! ## Measurements: the valid mass through a finite set of outcomes -/

/-- The valid outcomes of a finite set `R`, weighted by their probabilities, are the basis states
that read into `R` with a valid output. -/
private lemma sum_ite_qProb {H O O' : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (f : O → O') (G : O' → Prop) [DecidablePred G] (ψ : H → ℂ) (R : Finset O) :
    ∑ o ∈ R, (if G (f o) then qProb rd ψ o else 0) =
      ∑ h, if rd h ∈ R then (if G (f (rd h)) then Complex.normSq (ψ h) else 0) else 0 := by
  simp only [qProb]
  rw [show (∑ o ∈ R, if G (f o) then ∑ h, (if rd h = o then Complex.normSq (ψ h) else 0) else 0)
      = ∑ o ∈ R, ∑ h, if rd h = o then (if G (f o) then Complex.normSq (ψ h) else 0) else 0 from
    Finset.sum_congr rfl fun o _ => by by_cases hg : G (f o) <;> simp [hg]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq]

/-- Any finite set of outcomes carries at most the valid mass. -/
private lemma sum_ite_qProb_le {H O O' : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (f : O → O') (G : O' → Prop) [DecidablePred G] (ψ : H → ℂ) (R : Finset O) :
    ∑ o ∈ R, (if G (f o) then qProb rd ψ o else 0) ≤ goodProb (fun h => f (rd h)) G ψ := by
  classical
  rw [sum_ite_qProb, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  split_ifs <;> simp [Complex.normSq_nonneg]

/-- The set of outcomes the readout can announce carries all of the valid mass. -/
private lemma goodProb_eq_sum_image {H O : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) :
    goodProb rd G ψ = ∑ o ∈ univ.image rd, (if G o then qProb rd ψ o else 0) := by
  classical
  have h := sum_ite_qProb rd id G ψ (univ.image rd)
  simp only [id] at h
  rw [h, goodProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ite_eq_left (Finset.mem_image_of_mem rd (Finset.mem_univ h))]

/-- A weaker relation has at least the valid mass. -/
private lemma goodProb_mono {H O : Type} [Fintype H] (rd : H → O) {G₁ G₂ : O → Prop}
    [DecidablePred G₁] [DecidablePred G₂] (hG : ∀ o, G₁ o → G₂ o) (ψ : H → ℂ) :
    goodProb rd G₁ ψ ≤ goodProb rd G₂ ψ := by
  classical
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases h1 : G₁ (rd h)
  · simp [h1, hG _ h1]
  · by_cases h2 : G₂ (rd h) <;> simp [h1, h2, Complex.normSq_nonneg]

/-- A common factor of the valid terms. -/
private lemma sum_ite_mul_left {α : Type} (R : Finset α) (p : α → Prop) [DecidablePred p]
    (a : ℝ) (f : α → ℝ) :
    ∑ y ∈ R, (if p y then a * f y else 0) = a * ∑ y ∈ R, (if p y then f y else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- An algorithm realizes its own outcome law. -/
private lemma realizes_of_alg {ι σ O W Y : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq O] (read : Y → ι → σ)
    (A : QAlg ι σ O W) (q : ℕ) : Realizes read q (fun y o => A.prob (read y) q o) :=
  ⟨W, inferInstance, inferInstance, A, fun _ _ => rfl⟩

/-- `2^{−s} ≤ δ/2` for the confidence `s = degConf δ`. -/
private lemma half_pow_degConf_le {δ : ℝ} (hδ : 0 < δ) : (1 / 2 : ℝ) ^ degConf δ ≤ δ / 2 := by
  have h1 : (⌈2 / δ⌉₊ : ℝ) < 2 ^ degConf δ := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌈2 / δ⌉₊
    exact_mod_cast this
  have h2 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (0 : ℝ) < 2 ^ degConf δ := by positivity
  have h4 : 2 / δ < 2 ^ degConf δ := lt_of_le_of_lt h2 h1
  rw [div_lt_iff₀ hδ] at h4
  rw [div_pow, one_pow, div_le_iff₀ h3]
  linarith

/-! ## The degree stage -/

/-- The degree queries mark the vertices of nonzero degree. -/
private def degMark : Fin n → ArrayAnswer n C → Bool := fun _ a => decide (a ≠ Sum.inl 0)

/-- The degree recorded in a degree answer (`0` for a slot answer). -/
private def ansDeg : ArrayAnswer n C → ℕ
  | .inl k => k
  | .inr _ => 0

/-- The degrees decoded from the outcome of the degree stage (all `0` on an overflow). -/
private def decDeg : Option (Finset (Fin n × ArrayAnswer n C)) → Fin n → ℕ
  | none => fun _ => 0
  | some R => fun v => ∑ p ∈ R, if p.1 = v then ansDeg p.2 else 0

/-- The handshake lemma for a weighted graph (a copy of `sum_deg_eq_two_mul'` of
`Upper/LearnArray.lean`). -/
private lemma arr_sum_deg_eq_two_mul {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) :
    ∑ v, G.deg v = 2 * G.edges.card := by
  let H : SimpleGraph V :=
    { Adj := fun u v => 0 < G.w u v
      symm := ⟨fun u v h => by simpa only [G.symm u v] using h⟩
      loopless := ⟨fun v h => by simp [G.loopless v] at h⟩ }
  let _ : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (0 < G.w u v))
  have hdeg : ∀ v, H.degree v = G.deg v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  have hE : H.edgeFinset = G.edges := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [H, WGraph.edges]
  rw [← hE, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [hdeg]

/-- A degree is at most `n`. -/
private lemma deg_le (G : WGraph (Fin n)) (v : Fin n) : G.deg v ≤ n :=
  Nat.lt_succ_iff.1 (G.deg_lt_succ v)

/-- **The degree stage is correct when it does not overflow**: on the degree answers of `G`,
bounded enumeration with cap `t ≥ 2 |E|` decodes to the degrees. -/
private lemma decDeg_enum (G : WGraph (Fin n)) (nb : NbrTable n) (code : ℚ → C) {t : ℕ}
    (ht : 2 * G.edges.card ≤ t) :
    decDeg (enumUpTo degMark t (arrayRead code G nb ∘ Sum.inl)) = G.deg := by
  have hx : (arrayRead code G nb ∘ Sum.inl : Fin n → ArrayAnswer n C)
      = fun v => Sum.inl (degAnswer G v) := rfl
  have hmk : ∀ v, degMark v (Sum.inl (degAnswer G v) : ArrayAnswer n C)
      = decide (G.deg v ≠ 0) := by
    intro v
    simp [degMark, degAnswer, Fin.ext_iff]
  have hM : markedSet degMark (fun v => (Sum.inl (degAnswer G v) : ArrayAnswer n C))
      = univ.filter fun v => G.deg v ≠ 0 := by
    ext v
    simp [markedSet, hmk]
  have hcard : (markedSet degMark
      (fun v => (Sum.inl (degAnswer G v) : ArrayAnswer n C))).card ≤ t := by
    rw [hM]
    refine le_trans ?_ ht
    rw [← arr_sum_deg_eq_two_mul, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with h0
    · exact Nat.one_le_iff_ne_zero.2 h0
    · exact Nat.zero_le _
  rw [hx]
  unfold enumUpTo
  rw [ite_eq_left hcard]
  funext v
  simp only [decDeg]
  rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).1)]
  rw [Finset.sum_ite_eq']
  rw [hM]
  by_cases h0 : G.deg v = 0
  · simp [h0]
  · simp [h0, ansDeg, degAnswer]

/-! ## The slot table -/

/-- The slots `(v, i)`, `i < d v`, of the degrees `d`. -/
private def slotsOf (d : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => (p.2 : ℕ) < d p.1

/-- There are `∑ v, d v` slots when every `d v ≤ n`. -/
private lemma card_slotsOf {d : Fin n → ℕ} (hd : ∀ v, d v ≤ n) :
    (slotsOf d).card = ∑ v, d v := by
  unfold slotsOf
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  dsimp only
  rw [Fin.card_filter_val_lt, min_eq_right (hd v)]

/-- The endpoints of a position of the list of `v` holding the answer `a`. -/
private def arrEn (v : Fin n) : ArrayAnswer n C → Sym2 (Fin n)
  | .inr (some (u, _)) => s(v, u)
  | _ => s(v, v)

/-- The weight of a position of the list of `v` holding the answer `a`: the decoded weight of
the neighbour `u` if `v < u`, and a blank otherwise. -/
private def arrWt (dec : C → ℚ) (v : Fin n) : ArrayAnswer n C → ℝ
  | .inr (some (u, c)) => if v < u then (dec c : ℝ) else 0
  | _ => 0

/-- The weight code held by an answer (`c₀` if none). -/
private def arrCode (c₀ : C) : ArrayAnswer n C → C
  | .inr (some (_, c)) => c
  | _ => c₀

/-- A position of positive weight weighs the decoded code it holds. -/
private lemma arrWt_eq_of_pos {dec : C → ℚ} {v : Fin n} {a : ArrayAnswer n C} (c₀ : C)
    (h : 0 < arrWt dec v a) : arrWt dec v a = (dec (arrCode c₀ a) : ℝ) := by
  rcases a with k | _ | ⟨u, c⟩
  · simp [arrWt] at h
  · simp [arrWt] at h
  · by_cases hvu : v < u
    · simp [arrWt, arrCode, hvu]
    · simp [arrWt, hvu] at h

section Slots

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The endpoints of the slots numbered by `s`. -/
private def slotEn (s : ι → Fin n × Fin n) : ι → ArrayAnswer n C → Sym2 (Fin n) :=
  fun j a => arrEn (s j).1 a

/-- The weights of the slots numbered by `s`. -/
private def slotWt (dec : C → ℚ) (s : ι → Fin n × Fin n) : ι → ArrayAnswer n C → ℝ :=
  fun j a => arrWt dec (s j).1 a

/-- The table of the slots numbered by `s`: the array read at the positions `s j`. -/
private def slotTab (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n)
    (s : ι → Fin n × Fin n) : ι → ArrayAnswer n C :=
  fun j => arrayRead code G nb (Sum.inr (s j))

/-- A slot record `(j, a, ℓ)` as an edge record `(e, c, ℓ)`. -/
private def recMap (c₀ : C) (s : ι → Fin n × Fin n) :
    ι × ArrayAnswer n C × ℕ → Sym2 (Fin n) × C × ℕ :=
  fun h => (arrEn (s h.1).1 h.2.1, arrCode c₀ h.2.1, h.2.2)

variable (G : WGraph (Fin n)) (nb : NbrTable n) (code : ℚ → C) (dec : C → ℚ)

/-- A position of positive weight holds a larger neighbour, with the code of its weight. -/
private lemma slot_desc (hnb : IsNbrTable G nb) (p : Fin n × Fin n)
    (hpos : 0 < arrWt dec p.1 (arrayRead code G nb (Sum.inr p))) :
    ∃ u, nb p.1 p.2 = some u ∧ p.1 < u ∧ 0 < G.w p.1 u ∧
      arrayRead code G nb (Sum.inr p) = Sum.inr (some (u, code (G.w p.1 u))) := by
  obtain ⟨v, i⟩ := p
  cases hnbi : nb v i with
  | none => simp [arrayRead, hnbi, arrWt] at hpos
  | some u =>
    have hval : arrayRead code G nb (Sum.inr (v, i)) = Sum.inr (some (u, code (G.w v u))) := by
      simp [arrayRead, hnbi]
    rw [hval] at hpos
    have hvu : v < u := by
      by_contra hc
      simp [arrWt, hc] at hpos
    have hw : 0 < G.w v u := by
      have := hnb.mem_nbrs v i u hnbi
      simpa [WGraph.nbrs] using this
    exact ⟨u, rfl, hvu, hw, hval⟩

variable {G nb code dec}

/-- **Every positive slot is its own edge**: two positive slots with the same endpoints are the
same slot. -/
private lemma slot_inj (hnb : IsNbrTable G nb) {s : ι → Fin n × Fin n}
    (hs : Function.Injective s) {j₁ j₂ : ι}
    (h₁ : 0 < slotWt dec s j₁ (slotTab code G nb s j₁))
    (h₂ : 0 < slotWt dec s j₂ (slotTab code G nb s j₂))
    (he : slotEn s j₁ (slotTab code G nb s j₁) = slotEn s j₂ (slotTab code G nb s j₂)) :
    j₁ = j₂ := by
  simp only [slotWt, slotEn, slotTab] at h₁ h₂ he
  obtain ⟨u₁, hn₁, hlt₁, -, hv₁⟩ := slot_desc G nb code dec hnb (s j₁) h₁
  obtain ⟨u₂, hn₂, hlt₂, -, hv₂⟩ := slot_desc G nb code dec hnb (s j₂) h₂
  rw [hv₁, hv₂] at he
  simp only [arrEn] at he
  rcases Sym2.eq_iff.1 he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst hb
    rw [ha] at hn₁
    have hi := hnb.injective _ _ _ _ hn₁ hn₂
    exact hs (Prod.ext ha hi)
  · exact absurd ((hlt₁.trans_eq hb).trans (hlt₂.trans_eq ha.symm)) (lt_irrefl _)

/-- **Every edge is a positive slot**: the edge `{a, b}`, `a < b`, is the slot of the position
of `b` in the list of `a`. -/
private lemma slot_surj (hnb : IsNbrTable G nb) (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v)
    {d : Fin n → ℕ} (hd : ∀ v, d v = G.deg v) {s : ι → Fin n × Fin n}
    (hsurj : ∀ p ∈ slotsOf d, ∃ j, s j = p) {a b : Fin n} (hab : a < b) (hw : 0 < G.w a b) :
    ∃ j, 0 < slotWt dec s j (slotTab code G nb s j) ∧
      slotEn s j (slotTab code G nb s j) = s(a, b) := by
  have hb : b ∈ G.nbrs a := by simp [WGraph.nbrs, hw]
  obtain ⟨i, hi⟩ := hnb.surjective a b hb
  have hlt : (i : ℕ) < G.deg a := (hnb.isSome_iff a i).1 (by rw [hi]; rfl)
  obtain ⟨j, hj⟩ := hsurj (a, i) (by simp [slotsOf, hd, hlt])
  have hval : slotTab code G nb s j = Sum.inr (some (b, code (G.w a b))) := by
    simp [slotTab, hj, arrayRead, hi]
  refine ⟨j, ?_, ?_⟩
  · rw [hval]
    simp only [slotWt, hj, arrWt, hab, ite_true, hdec]
    exact_mod_cast hw
  · rw [hval]
    simp [slotEn, hj, arrEn]

/-- A positive slot weighs its edge. -/
private lemma slot_val (hnb : IsNbrTable G nb) (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v)
    {s : ι → Fin n × Fin n} {j : ι} (hpos : 0 < slotWt dec s j (slotTab code G nb s j)) :
    slotWt dec s j (slotTab code G nb s j) =
      (G.wPair (slotEn s j (slotTab code G nb s j)) : ℝ) := by
  simp only [slotWt, slotEn, slotTab] at hpos ⊢
  obtain ⟨u, -, hlt, -, hv⟩ := slot_desc G nb code dec hnb (s j) hpos
  rw [hv]
  simp [arrWt, arrEn, hlt, hdec]

/-- An edge of the cut of `S`: an edge of `G` that `S` separates. -/
private lemma mem_cutEdges_iff' {V : Type} [Fintype V] [DecidableEq V] (H : WGraph V)
    (S : Finset V) (e : Sym2 V) : e ∈ cutEdges H S ↔ e ∈ H.edges ∧ crosses S e = true := by
  unfold cutEdges
  rw [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    change _ ↔ xor (decide (a ∈ S)) (decide (b ∈ S)) = true
    constructor
    · rintro ⟨u, hu, v, hv, he⟩
      rw [Finset.mem_compl] at hv
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu, hv]
    · intro h
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] at h
      · exact ⟨a, ha, b, Finset.mem_compl.2 hb, rfl⟩
      · exact ⟨b, hb, a, Finset.mem_compl.2 ha, Sym2.eq_swap⟩

/-- **The cut of the slot table is the cut of `G`.** -/
private lemma tableCut_slotTab (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) {d : Fin n → ℕ} (hd : ∀ v, d v = G.deg v)
    {s : ι → Fin n × Fin n} (hs : Function.Injective s) (hsurj : ∀ p ∈ slotsOf d, ∃ j, s j = p)
    (S : Finset (Fin n)) :
    tableCut (slotEn s) (slotWt dec s) (slotTab code G nb s) S = (cutWeight G S : ℝ) := by
  rw [cutWeight_eq_sum_cutEdges, Rat.cast_sum]
  unfold tableCut
  refine Finset.sum_nbij (fun j => slotEn s j (slotTab code G nb s j)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [mem_cutEdges_iff']
    refine ⟨?_, hj.2.1⟩
    have hp := hj.2.2
    rw [slot_val hnb hdec hj.2.2] at hp
    simp only [WGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact_mod_cast hp
  · intro j₁ hj₁ j₂ hj₂ he
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    exact slot_inj hnb hs hj₁.2.2 hj₂.2.2 he
  · intro e he
    rw [Finset.mem_coe, mem_cutEdges_iff'] at he
    obtain ⟨he, hc⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [WGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and,
        WGraph.wPair_mk] at he
      have hab : a ≠ b := by
        rintro rfl
        rw [G.loopless] at he
        exact lt_irrefl _ he
      rcases lt_or_gt_of_ne hab with h | h
      · obtain ⟨j, hp, hj⟩ := slot_surj hnb hdec hd hsurj h he
        exact ⟨j, by simp [hp, hj, hc], hj⟩
      · obtain ⟨j, hp, hj⟩ := slot_surj hnb hdec hd hsurj h (by rwa [G.symm])
        rw [Sym2.eq_swap] at hj
        exact ⟨j, by simp [hp, hj, hc], hj⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact slot_val hnb hdec hj.2.2

/-- **Slot sparsifiers are edge sparsifiers**: the records of a slot sparsifier of the slot table,
read as edge records, form a sparsifier of `G`. -/
private lemma isSparsifierRecs_image (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, dec (code (G.w u v)) = G.w u v) {d : Fin n → ℕ} (hd : ∀ v, d v = G.deg v)
    {s : ι → Fin n × Fin n} (hs : Function.Injective s) (hsurj : ∀ p ∈ slotsOf d, ∃ j, s j = p)
    (c₀ : C) {ε : ℝ} {M : ℕ} {H : Finset (ι × ArrayAnswer n C × ℕ)}
    (hH : IsSlotSparsifier (slotEn s) (slotWt dec s) ε M (slotTab code G nb s) H) :
    IsSparsifierRecs G dec ε M (H.image (recMap c₀ s)) := by
  obtain ⟨hrec, huniq, hcard, hcut⟩ := hH
  have hinj : ∀ h₁ ∈ H, ∀ h₂ ∈ H, (recMap c₀ s h₁).1 = (recMap c₀ s h₂).1 → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ he
    obtain ⟨ha₁, hp₁⟩ := hrec h₁ hh₁
    obtain ⟨ha₂, hp₂⟩ := hrec h₂ hh₂
    apply huniq h₁ hh₁ h₂ hh₂
    change slotEn s h₁.1 h₁.2.1 = slotEn s h₂.1 h₂.2.1 at he
    rw [ha₁] at hp₁ he
    rw [ha₂] at hp₂ he
    exact slot_inj hnb hs hp₁ hp₂ he
  refine ⟨?_, ?_, (Finset.card_image_le).trans hcard, fun S => ?_⟩
  · intro h' hh'
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    obtain ⟨ha, hp⟩ := hrec h hh
    rw [ha] at hp
    have hp' := hp
    simp only [slotWt, slotTab] at hp'
    obtain ⟨u, -, hlt, hw, hv⟩ := slot_desc G nb code dec hnb (s h.1) hp'
    have hv' : h.2.1 = Sum.inr (some (u, code (G.w (s h.1).1 u))) := ha.trans hv
    simp only [recMap, hv', arrEn, arrCode, WGraph.wPair_mk]
    exact ⟨hw, hdec _ _⟩
  · intro h₁' hh₁' h₂' hh₂' he
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.1 hh₁'
    obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.1 hh₂'
    rw [hinj h₁ hh₁ h₂ hh₂ he]
  · have hrw : (recWeight dec (H.image (recMap c₀ s)) S : ℝ)
        = recCut (slotEn s) (slotWt dec s) H S := by
      unfold recWeight recCut
      rw [Finset.filter_image, Finset.sum_image (fun h₁ hh₁ h₂ hh₂ he =>
        hinj h₁ (Finset.mem_filter.1 hh₁).1 h₂ (Finset.mem_filter.1 hh₂).1
          (congrArg Prod.fst he))]
      push_cast
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_filter] at hh
      have hp := (hrec h hh.1).2
      simp only [slotWt] at hp
      simp only [recMap, slotWt]
      rw [arrWt_eq_of_pos c₀ hp]
    rw [hrw, ← tableCut_slotTab hnb hdec hd hs hsurj S]
    exact hcut S

end Slots

/-- The decoded degrees as degree answers (capped at `n`). -/
private def decVec (o : Option (Finset (Fin n × ArrayAnswer n C))) : Fin n → Fin (n + 1) :=
  fun v => ⟨min (decDeg o v) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

set_option synthInstance.maxSize 1024 in
/-- **The degree stage**: an outcome law with `4 s · enumBudget n (2m)` array queries,
`s = degConf δ`, which puts mass at least `1 − δ/2` on the degrees of the input graph. -/
private lemma degree_stage (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (m : ℕ) (hm : ∀ x, (G x).edges.card = m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : (ArrayQuery n → ArrayAnswer n C) → (Fin n → Fin (n + 1)) → ℝ,
      Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C)
        (4 * degConf δ * enumBudget n (2 * m)) P ∧
      ∀ x, 1 - δ / 2 ≤ P (arrayRead code (G x) (nb x)) (fun v => degAnswer (G x) v) := by
  obtain ⟨W₁, hW₁, hW₁', A₁, hA₁⟩ := theorem_11 (ι := Fin n) (σ := ArrayAnswer n C)
    (X := Fin n → ArrayAnswer n C) id degMark (2 * m) (s := degConf δ) (Nat.le_add_left 1 _)
  rw [Fintype.card_fin] at hA₁
  have hA := hA₁.postcomp decVec
  refine ⟨fun z o => (A₁.postcomp decVec).prob (z ∘ Sum.inl)
    (4 * degConf δ * enumBudget n (2 * m)) o, (realizes_of_alg id _ _).reindex Sum.inl,
    fun x => ?_⟩
  have h := hA (arrayRead code (G x) (nb x) ∘ Sum.inl)
  have hdeg := decDeg_enum (G x) (nb x) code (t := 2 * m) (by rw [hm x])
  have hv : decVec (enumUpTo degMark (2 * m) (arrayRead code (G x) (nb x) ∘ Sum.inl))
      = fun v => degAnswer (G x) v := by
    funext v
    apply Fin.ext
    simp only [decVec, hdeg]
    exact min_eq_left (deg_le (G x) v)
  simp only [id, hv] at h
  exact le_trans (by linarith [half_pow_degConf_le hδ]) h

/-! ## The slot stage -/

/-- **The slot stage for the degrees `d`**: an outcome law with `sparsBudget (2m) n ε δ` array
queries which, on every input whose degrees are `d`, puts mass at least `1 − δ` on sparsifiers
of the input graph. If the slots of `d` number `2m`, it is the slot sparsifier on these slots;
otherwise it is constant (and the degrees `d` are no input's). -/
private lemma slot_stage (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Fin n → ℕ) :
    ∃ P : (ArrayQuery n → ArrayAnswer n C) → Finset (Sym2 (Fin n) × C × ℕ) → ℝ,
      Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C)
        (sparsBudget (2 * m) n ε δ) P ∧
      ∀ x, (∀ v, d v = (G x).deg v) → ∃ R : Finset (Finset (Sym2 (Fin n) × C × ℕ)),
        1 - δ ≤ ∑ H ∈ R, if IsSparsifierRecs (G x) dec ε (sparsSize (2 * m) n ε δ) H
          then P (arrayRead code (G x) (nb x)) H else 0 := by
  by_cases h : (slotsOf d).card = 2 * m
  · let e : Fin (2 * m) ≃ {p // p ∈ slotsOf d} :=
      (finCongr h.symm).trans (slotsOf d).equivFin.symm
    let s : Fin (2 * m) → Fin n × Fin n := fun j => (e j).1
    have hs : Function.Injective s := Subtype.val_injective.comp e.injective
    have hsurj : ∀ p ∈ slotsOf d, ∃ j, s j = p :=
      fun p hp => ⟨e.symm ⟨p, hp⟩, by simp [s]⟩
    obtain ⟨W, hW, hW', A, hA⟩ := sparsifySlots (V := Fin n) (slotEn (C := C) s)
      (slotWt dec s) hε hε1 hδ hδ1 (X := Fin (2 * m) → ArrayAnswer n C) id
    simp only [Fintype.card_fin] at hA
    let g : Finset (Fin (2 * m) × ArrayAnswer n C × ℕ) → Finset (Sym2 (Fin n) × C × ℕ) :=
      fun H => H.image (recMap (code 0) s)
    refine ⟨fun z H => (A.postcomp g).prob (z ∘ (Sum.inr ∘ s)) (sparsBudget (2 * m) n ε δ) H,
      (realizes_of_alg id (A.postcomp g) _).reindex (Sum.inr ∘ s), ?_⟩
    intro x hd
    refine ⟨univ.image fun p => g (A.readout p), ?_⟩
    have ht : arrayRead code (G x) (nb x) ∘ (Sum.inr ∘ s) = slotTab code (G x) (nb x) s := rfl
    have hprob : ∀ H', (A.postcomp g).prob (slotTab code (G x) (nb x) s)
        (sparsBudget (2 * m) n ε δ) H' = qProb (fun p => g (A.readout p))
          (A.state (slotTab code (G x) (nb x) s) (sparsBudget (2 * m) n ε δ)) H' := fun H' => by
      rw [QAlg.prob, QAlg.postcomp_state, QAlg.postcomp_readout]
    simp only [ht, hprob]
    rw [← goodProb_eq_sum_image]
    refine (hA (slotTab code (G x) (nb x) s)).trans ?_
    exact goodProb_mono _ (fun H hH => isSparsifierRecs_image (hnb x) (hdec x) hd hs hsurj
      (code 0) hH) _
  · refine ⟨fun z H => (constAlg (ArrayQuery n) (ArrayAnswer n C)
      (∅ : Finset (Sym2 (Fin n) × C × ℕ))).prob z (sparsBudget (2 * m) n ε δ) H,
      realizes_of_alg id _ _, ?_⟩
    intro x hd
    exfalso
    apply h
    rw [card_slotsOf (fun v => (hd v).trans_le (deg_le (G x) v))]
    simp only [hd]
    rw [arr_sum_deg_eq_two_mul, hm x]

/-! ## The sparsifier -/

/-- **The cut sparsifier, adjacency array** [the note, Theorem `thm:main`]: for `0 < ε ≤ 1` and
`0 < δ ≤ 1`, one algorithm returns a `(1 + ε)`-cut sparsifier of every input graph with `m` edges,
for every valid neighbour order, with at most `sparsSize (2m) n ε (δ/2)` records, with error at
most `δ`, within `sparsArrayBudget n m ε δ` array queries. -/
theorem sparsify_array (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m ε δ) (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec ε (sparsSize (2 * m) n ε (δ / 2)) H) δ := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ21 : δ / 2 ≤ 1 := by linarith
  obtain ⟨P₁, hP₁, hP₁good⟩ := degree_stage G nb code m hm hδ
  choose P₂ hP₂ hP₂good using fun o : Fin n → Fin (n + 1) =>
    slot_stage G nb code dec hdec m hnb hm hε hε1 hδ2 hδ21 (fun v => (o v : ℕ))
  obtain ⟨W, hW, hW', B, hB⟩ := Realizes.bind hP₁ hP₂
  refine ⟨W, hW, hW', B.postcomp Prod.snd, fun x => ?_⟩
  obtain ⟨R, hR⟩ := hP₂good (fun v => degAnswer (G x) v) x (fun v => rfl)
  have h1 := hP₁good x
  unfold successProbOn
  rw [QAlg.postcomp_state, QAlg.postcomp_readout]
  refine le_trans ?_ (sum_ite_qProb_le B.readout Prod.snd _ _
    ({fun v => degAnswer (G x) v} ×ˢ R))
  rw [Finset.sum_product, Finset.sum_singleton]
  have hB' : ∀ H, qProb B.readout (B.state (arrayRead code (G x) (nb x))
      (sparsArrayBudget n m ε δ)) ((fun v => degAnswer (G x) v), H) =
        P₁ (arrayRead code (G x) (nb x)) (fun v => degAnswer (G x) v) *
          P₂ (fun v => degAnswer (G x) v) (arrayRead code (G x) (nb x)) H := fun H => hB _ _
  simp only [hB']
  rw [sum_ite_mul_left]
  have h0 : 0 ≤ 1 - δ / 2 := by linarith
  have := mul_le_mul h1 hR h0 (h0.trans h1)
  nlinarith [sq_nonneg δ]

/-- **U3, adjacency array**: a `(1 + 1/100)`-cut sparsifier with error at most `1/16`. -/
theorem sparsify_array_u3 (G : X → WGraph (Fin n)) (nb : X → NbrTable n) (code : ℚ → C)
    (dec : C → ℚ) (hdec : ∀ x u v, dec (code ((G x).w u v)) = (G x).w u v) (m : ℕ)
    (hnb : ∀ x, IsNbrTable (G x) (nb x)) (hm : ∀ x, (G x).edges.card = m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Sym2 (Fin n) × C × ℕ)) W),
      SolvesWithErrorOn A (sparsArrayBudget n m (1 / 100) (1 / 16))
        (fun x => arrayRead code (G x) (nb x))
        (fun x H => IsSparsifierRecs (G x) dec (1 / 100)
          (sparsSize (2 * m) n (1 / 100) (1 / 16 / 2)) H) (1 / 16) := by
  exact sparsify_array G nb code dec hdec m hnb hm (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end QuantumQueryProblems.MinimumCut.Upper
