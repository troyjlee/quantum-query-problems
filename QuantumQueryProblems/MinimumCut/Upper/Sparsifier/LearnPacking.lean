import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Filter
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Sampling
import QuantumQueryProblems.MinimumCut.Upper.Enumeration
import QuantumQueryComplexity.Quantum.Program
import QuantumQueryComplexity.Quantum.Mixture

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Learning the canonical packing: milestone 5 of the sparsifier plan

The note's Lemma `lem:packing` (`quantum-cut-sparsification.tex`, Section "Finding all the forests
together"; `docs/minimum-cut/CUT_SPARSIFIER_PLAN.md`, milestone 5): the canonical packing `B` of `k`
forests of a table of `N` slots, with its records, is learned with error `2^{−t}` in `Õ(t √(N r))`
queries for `N, r ≥ 1`, `r = k (n − 1)` (`learnPacking`, `packBudget_le`). For `N = 0` or `r = 0`
the numerical bound of `packBudget_le` is the statement; the budget stays positive there, e.g.
`packBudget 0 n k t = 917504 t`.

## The input

A slot holds a letter `a i : σ` with endpoints `en (a i)` and weight `wt (a i)`; a slot of
nonpositive weight is a blank. `prio wt a` lists the positive slots by decreasing weight, ties by
increasing index (`mem_prio`, `prio_nodup`, `prio_pairwise`), and `canon en wt k a A` is the
canonical packing of the slots `A` in that order (on all slots, milestone 3's `packing` of the
priority list, `canon_univ`). It depends only on the letters of `A` (`canon_congr`).

## One attempt

Draw a table of coins `c : Fin b × ι → Bool`. The level-`ℓ` sample `lvl c ℓ` keeps the slots
whose first `ℓ` coins are heads. Starting from `B(lvl c b) = ∅`, the attempt computes
`B(lvl c ℓ)` for `ℓ = b − 1, …, 0`: it enumerates the marks of level `ℓ` (`marks`: the slots `e` of
`lvl c ℓ \ lvl c (ℓ + 1)` with `e ∈ B(B(lvl c (ℓ + 1)) ∪ {e})`, tested against the known records)
by bounded enumeration (`Upper.theorem_11`) with cap `q`, and recomputes the packing from the
records (exact recovery, `canonOn_recover`). The attempt is an adaptive program of the library
(`Prog`), and the coin table is a random seed (`exists_mixture`). It fails only if

* a slot survives all `b` halvings: probability at most `N / 2^b` (`coinProb_lvl_nonempty_le`);
* a level has more than `q` marks: by toggling one coin, the expected number of marks is at most
  `r` (the note's (`eq:marks`)), so probability at most `r / (q + 1)` per level
  (`coinProb_marks_gt_le`);
* an enumeration errs: probability at most `2^{−s}` per call.

With `b = ⌊log₂ 64N⌋ + 1`, `q = min(N, 64 b r)` and `s = ⌊log₂ 64b⌋ + 1`, each of the three
contributes at most `1/64`, so an attempt errs with probability at most `3/64 < 1/16`; `4t`
attempts and a plurality vote (the library's `exists_alg_amplify`) reach `2^{−t}`.

## Change of proof

The note halves by a uniformly random subset of `⌊M/2⌋` slots; following the plan, the
formalization halves by independent coins, for which the expectation bound is a toggling identity
on coin tables. The note's levels, caps and per-call errors (`⌈log₂ 2N⌉`, `min(M, 8br)`, `1/(8b)`,
success `3/4`) are replaced by the constants above (success at least `61/64`).
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open QuantumQueryComplexity Finset

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]

/-! ## The priority order of a table -/

section Priority

variable (wt : σ → ℝ)

/-- The priority key of slot `i` in the table `a`: heavier slots first, ties by smaller index. -/
def prioKey (a : ι → σ) (i : ι) : ℝᵒᵈ ×ₗ ι := toLex (OrderDual.toDual (wt (a i)), i)

/-- **The priority list** of a table `a`: its slots of positive weight, by decreasing weight, ties
broken by increasing index. -/
noncomputable def prio (a : ι → σ) : List ι :=
  (((univ.filter fun i => 0 < wt (a i)).image (prioKey wt a)).sort (· ≤ ·)).map
    fun p => (ofLex p).2

private lemma prioKey_snd (a : ι → σ) (i : ι) : (ofLex (prioKey wt a i)).2 = i := rfl

private lemma map_prioKey_prio (a : ι → σ) :
    (prio wt a).map (prioKey wt a) =
      ((univ.filter fun i => 0 < wt (a i)).image (prioKey wt a)).sort (· ≤ ·) := by
  unfold prio
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (Finset.sort _ (· ≤ ·))]
  refine List.map_congr_left fun p hp => ?_
  rw [Finset.mem_sort, Finset.mem_image] at hp
  obtain ⟨j, -, rfl⟩ := hp
  rfl

private lemma prioKey_injective (a : ι → σ) : Function.Injective (prioKey wt a) :=
  fun i j h => by rw [← prioKey_snd wt a i, ← prioKey_snd wt a j, h]

private lemma pairwise_map_prioKey (a : ι → σ) :
    ((prio wt a).map (prioKey wt a)).Pairwise (· < ·) := by
  rw [map_prioKey_prio]
  exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2

/-- The priority list holds exactly the slots of positive weight. -/
theorem mem_prio (a : ι → σ) (i : ι) : i ∈ prio wt a ↔ 0 < wt (a i) := by
  unfold prio
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨p, ⟨j, hj, rfl⟩, rfl⟩
    exact hj
  · intro h
    exact ⟨prioKey wt a i, ⟨i, h, rfl⟩, rfl⟩

/-- The priority list has no repetition. -/
theorem prio_nodup (a : ι → σ) : (prio wt a).Nodup := by
  have h := pairwise_map_prioKey wt a
  exact List.Nodup.of_map (prioKey wt a) (h.imp ne_of_lt)

/-- The priority list is sorted by decreasing weight, ties by increasing index. -/
theorem prio_pairwise (a : ι → σ) :
    (prio wt a).Pairwise fun i j => wt (a j) < wt (a i) ∨ (wt (a i) = wt (a j) ∧ i < j) := by
  have h := List.pairwise_map.1 (pairwise_map_prioKey wt a)
  refine h.imp fun {i j} hij => ?_
  unfold prioKey at hij
  rw [Prod.Lex.toLex_lt_toLex] at hij
  rcases hij with h1 | ⟨h1, h2⟩
  · exact Or.inl (OrderDual.toDual_lt_toDual.1 h1)
  · exact Or.inr ⟨(OrderDual.toDual_inj.1 h1), h2⟩

/-- The order of the slots of `A` in the priority list depends only on the letters of `A`. -/
theorem prio_filter_congr {a y : ι → σ} {A : Finset ι} (h : ∀ i ∈ A, a i = y i) :
    (prio wt a).filter (· ∈ A) = (prio wt y).filter (· ∈ A) := by
  have hkey : ∀ i ∈ A, prioKey wt a i = prioKey wt y i := fun i hi => by
    simp only [prioKey, h i hi]
  apply (List.map_injective_iff.2 (prioKey_injective wt a))
  have h₁ : (((prio wt a).filter (· ∈ A)).map (prioKey wt a)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_map.1 (pairwise_map_prioKey wt a)).filter _
  have hmap : ((prio wt y).filter (· ∈ A)).map (prioKey wt a) =
      ((prio wt y).filter (· ∈ A)).map (prioKey wt y) :=
    List.map_congr_left fun i hi => hkey i (by simpa using (List.mem_filter.1 hi).2)
  have h₂ : (((prio wt y).filter (· ∈ A)).map (prioKey wt a)).Pairwise (· < ·) := by
    rw [hmap, List.pairwise_map]
    exact (List.pairwise_map.1 (pairwise_map_prioKey wt y)).filter _
  refine h₁.eq_of_mem_iff h₂ fun p => ?_
  simp only [List.mem_map, List.mem_filter, mem_prio, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, hiA⟩, rfl⟩
    exact ⟨i, ⟨h i hiA ▸ hi, hiA⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hiA⟩, rfl⟩
    exact ⟨i, ⟨(h i hiA).symm ▸ hi, hiA⟩, rfl⟩

end Priority

/-! ## The canonical packing of a table -/

variable (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)

/-- **The canonical packing** `B(A)` of the slots `A` of the table `a`: `k` Kruskal forests of the
positive slots of `A` in priority order, with endpoints `en` and weights `wt` of the letters. -/
noncomputable def canon (a : ι → σ) (A : Finset ι) : Finset ι :=
  canonOn (fun i => en (a i)) (prio wt a) k A

/-- The records `(i, a i)` of the slots `A` of the table `a`. -/
def recs (a : ι → σ) (A : Finset ι) : Finset (ι × σ) :=
  A.image fun i => (i, a i)

/-- The canonical packing of all slots is the packing of the priority list. -/
theorem canon_univ (a : ι → σ) :
    canon en wt k a univ = packing (fun i => en (a i)) (prio wt a) k := by
  unfold canon canonOn
  congr 1
  exact List.filter_eq_self.2 fun i _ => by simp

/-- `B(A)` depends only on the letters of the slots of `A`. -/
theorem canon_congr {a y : ι → σ} {A : Finset ι} (h : ∀ i ∈ A, a i = y i) :
    canon en wt k a A = canon en wt k y A := by
  exact canonOn_congr _ k (fun i hi => by rw [h i hi]) (prio_filter_congr wt h)

/-! ## The recursive half-sample filter -/

/-- The coin of level `ℓ` at slot `i` in a table of `b` levels of coins (`false` beyond `b`). -/
def coinAt {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) (i : ι) : Bool :=
  if h : ℓ < b then c (⟨ℓ, h⟩, i) else false

/-- **The level-`ℓ` sample**: the slots whose first `ℓ` coins are all heads. -/
def lvl {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) : Finset ι :=
  univ.filter fun i => ∀ m < ℓ, coinAt c m i = true

/-- **The marks of level `ℓ`**: the slots of the level-`ℓ` sample outside the level-`ℓ + 1`
sample that enter the packing of `B(level ℓ + 1)` together with themselves. -/
noncomputable def marks (a : ι → σ) {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) : Finset ι :=
  (lvl c ℓ).filter fun e =>
    coinAt c ℓ e = false ∧ e ∈ canon en wt k a (insert e (canon en wt k a (lvl c (ℓ + 1))))

omit [LinearOrder ι] in
private lemma coinProb_eq' {κ : Type} [Fintype κ] [DecidableEq κ] (p : (κ → Bool) → Prop)
    [DecidablePred p] : coinProb p = ((univ.filter p).card : ℝ) / 2 ^ Fintype.card κ := by
  unfold coinProb
  rw [card_coins]
  push_cast
  congr

private lemma canon_insert (a : ι → σ) {T : Finset ι} {e : ι} :
    canon en wt k a (insert e (canon en wt k a T)) = canon en wt k a (insert e T) :=
  canonOn_insert _ (prio_nodup wt a) k

private lemma coinAt_update {b : ℕ} (c : Fin b × ι → Bool) {ℓ : ℕ} (hℓ : ℓ < b) (e : ι)
    (v : Bool) (m : ℕ) (i : ι) :
    coinAt (Function.update c (⟨ℓ, hℓ⟩, e) v) m i =
      if m = ℓ ∧ i = e then v else coinAt c m i := by
  unfold coinAt
  by_cases hm : m < b
  · simp only [hm, ↓reduceDIte, Function.update_apply, Prod.mk.injEq, Fin.mk.injEq]
  · have hne : ¬ (m = ℓ ∧ i = e) := fun h => hm (h.1 ▸ hℓ)
    simp only [hm, ↓reduceDIte, hne, ↓reduceIte]

private lemma mem_lvl {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) (i : ι) :
    i ∈ lvl c ℓ ↔ ∀ m < ℓ, coinAt c m i = true := by
  simp [lvl]

private lemma mem_lvl_succ {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) (i : ι) :
    i ∈ lvl c (ℓ + 1) ↔ i ∈ lvl c ℓ ∧ coinAt c ℓ i = true := by
  simp only [mem_lvl]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h ℓ (by omega)⟩
  · rintro ⟨h, h'⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact h m hm
    · exact h'

private lemma lvl_update {b : ℕ} (c : Fin b × ι → Bool) {ℓ : ℕ} (hℓ : ℓ < b) (e : ι) (v : Bool) :
    lvl (Function.update c (⟨ℓ, hℓ⟩, e) v) ℓ = lvl c ℓ := by
  ext i
  simp only [mem_lvl, coinAt_update c hℓ]
  refine forall₂_congr fun m hm => ?_
  simp [show m ≠ ℓ by omega]

private lemma lvl_succ_update {b : ℕ} (c : Fin b × ι → Bool) {ℓ : ℕ} (hℓ : ℓ < b) {e : ι}
    (he : e ∈ lvl c ℓ) :
    lvl (Function.update c (⟨ℓ, hℓ⟩, e) true) (ℓ + 1) = insert e (lvl c (ℓ + 1)) := by
  ext i
  rw [mem_lvl_succ, lvl_update c hℓ, coinAt_update c hℓ, mem_insert, mem_lvl_succ]
  by_cases hi : i = e
  · subst hi
    simp [he]
  · simp [hi]

private lemma card_eq_sum_ite (A : Finset ι) :
    A.card = ∑ e : ι, if e ∈ A then 1 else 0 := by
  rw [sum_boole]
  simp

/-- Toggling one coin: the marks of level `ℓ` number at most `r` on average. -/
private lemma sum_card_marks_le (a : ι → σ) {b : ℕ} {ℓ : ℕ} (hℓ : ℓ < b) :
    (∑ c : Fin b × ι → Bool, (marks en wt k a c ℓ).card) ≤
      Fintype.card (Fin b × ι → Bool) * (k * (Fintype.card V - 1)) := by
  classical
  have hslot : ∀ e : ι,
      (∑ c : Fin b × ι → Bool, if e ∈ marks en wt k a c ℓ then 1 else 0) ≤
        ∑ c : Fin b × ι → Bool, if e ∈ canon en wt k a (lvl c (ℓ + 1)) then 1 else 0 := by
    intro e
    set x : Fin b × ι := (⟨ℓ, hℓ⟩, e) with hx
    have hcx : ∀ c : Fin b × ι → Bool, coinAt c ℓ e = c x := fun c => by
      simp [coinAt, hℓ, x]
    calc (∑ c : Fin b × ι → Bool, if e ∈ marks en wt k a c ℓ then 1 else 0)
        = ∑ c ∈ univ.filter (fun c : Fin b × ι → Bool => c x = false),
            if e ∈ lvl c ℓ ∧ e ∈ canon en wt k a (insert e (lvl c (ℓ + 1))) then 1 else 0 := by
          rw [sum_filter]
          refine sum_congr rfl fun c _ => ?_
          by_cases hc : c x = false
          · simp only [marks, mem_filter, hcx, hc, true_and,
              canon_insert en wt k a (T := lvl c (ℓ + 1)) (e := e), ↓reduceIte]
          · simp [marks, mem_filter, hcx, hc]
      _ = ∑ c ∈ univ.filter (fun c : Fin b × ι → Bool => c x = true),
            if e ∈ lvl c ℓ ∧ e ∈ canon en wt k a (lvl c (ℓ + 1)) then 1 else 0 := by
          refine sum_nbij' (fun c => Function.update c x true) (fun c => Function.update c x false)
            ?_ ?_ ?_ ?_ ?_
          · intro c _
            simp
          · intro c _
            simp
          · intro c hc
            have hc' : c x = false := (mem_filter.1 hc).2
            rw [Function.update_idem, ← hc', Function.update_eq_self]
          · intro c hc
            have hc' : c x = true := (mem_filter.1 hc).2
            rw [Function.update_idem, ← hc', Function.update_eq_self]
          · intro c _
            rw [hx, lvl_update c hℓ]
            by_cases he : e ∈ lvl c ℓ
            · rw [lvl_succ_update c hℓ he]
            · simp [he]
      _ ≤ ∑ c : Fin b × ι → Bool, if e ∈ canon en wt k a (lvl c (ℓ + 1)) then 1 else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun c _ => ?_
          split_ifs <;> simp_all
  calc (∑ c : Fin b × ι → Bool, (marks en wt k a c ℓ).card)
      = ∑ e : ι, ∑ c : Fin b × ι → Bool, if e ∈ marks en wt k a c ℓ then 1 else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => card_eq_sum_ite _
    _ ≤ ∑ e : ι, ∑ c : Fin b × ι → Bool,
          if e ∈ canon en wt k a (lvl c (ℓ + 1)) then 1 else 0 := sum_le_sum fun e _ => hslot e
    _ = ∑ c : Fin b × ι → Bool, (canon en wt k a (lvl c (ℓ + 1))).card := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => (card_eq_sum_ite _).symm
    _ ≤ ∑ _c : Fin b × ι → Bool, k * (Fintype.card V - 1) :=
        sum_le_sum fun c _ => card_canonOn_le _ _ k _
    _ = Fintype.card (Fin b × ι → Bool) * (k * (Fintype.card V - 1)) := by
        rw [sum_const, card_univ, smul_eq_mul]

/-- **Few marks** [the note, (`eq:marks`)]: at every level the expected number of marks is at
most `r = k (n − 1)`, so by Markov's inequality more than `q` marks occur with probability at most
`r / (q + 1)`. -/
theorem coinProb_marks_gt_le (a : ι → σ) {b : ℕ} (ℓ : ℕ) (hℓ : ℓ < b) (q : ℕ) :
    coinProb (fun c : Fin b × ι → Bool => q < (marks en wt k a c ℓ).card) ≤
      (k * (Fintype.card V - 1) : ℕ) / ((q : ℝ) + 1) := by
  rw [coinProb_eq', ← Nat.cast_ofNat, ← Nat.cast_pow, ← card_coins]
  have hpos : (0 : ℝ) < Fintype.card (Fin b × ι → Bool) := by exact_mod_cast Fintype.card_pos
  set F := univ.filter fun c : Fin b × ι → Bool => q < (marks en wt k a c ℓ).card
  have hF : F.card * (q + 1) ≤ Fintype.card (Fin b × ι → Bool) * (k * (Fintype.card V - 1)) := by
    calc F.card * (q + 1) = ∑ _c ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ F, (marks en wt k a c ℓ).card := sum_le_sum fun c hc => (mem_filter.1 hc).2
      _ ≤ ∑ c : Fin b × ι → Bool, (marks en wt k a c ℓ).card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ _ := sum_card_marks_le en wt k a hℓ
  rw [div_le_div_iff₀ hpos (by positivity)]
  have hF' : (F.card : ℝ) * ((q : ℝ) + 1) ≤
      Fintype.card (Fin b × ι → Bool) * ((k * (Fintype.card V - 1) : ℕ) : ℝ) := by
    exact_mod_cast hF
  linarith

/-- All coins of a set `K` are heads with probability `2^{−|K|}`. -/
private lemma coinProb_all_true {κ : Type} [Fintype κ] [DecidableEq κ] (K : Finset κ) :
    coinProb (fun c : κ → Bool => ∀ x ∈ K, c x = true) = 1 / 2 ^ K.card := by
  have hprod : ∀ c : κ → Bool, (if ∀ x ∈ K, c x = true then (1 : ℝ) else 0) =
      ∏ x, (if x ∈ K then (if c x = true then (1 : ℝ) else 0) else 1) := by
    intro c
    by_cases h : ∀ x ∈ K, c x = true
    · rw [ite_eq_left h]
      refine (prod_eq_one fun x _ => ?_).symm
      by_cases hx : x ∈ K
      · simp [hx, h x hx]
      · simp [hx]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨x, hx, hcx⟩ := h
      refine (prod_eq_zero (mem_univ x) ?_).symm
      simp [hx, hcx]
  have hcount : ((univ.filter fun c : κ → Bool => ∀ x ∈ K, c x = true).card : ℝ) =
      2 ^ (Fintype.card κ - K.card) := by
    rw [card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hprod]
    rw [← Fintype.prod_sum (fun x v => if x ∈ K then (if v = true then (1 : ℝ) else 0) else 1)]
    have hfac : ∀ x, ∑ v : Bool, (if x ∈ K then (if v = true then (1 : ℝ) else 0) else 1) =
        if x ∈ K then 1 else 2 := by
      intro x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx]
    rw [prod_congr rfl fun x _ => hfac x, prod_ite, prod_const_one, one_mul, prod_const,
      filter_not, card_sdiff, card_univ]
    simp
  rw [coinProb_eq', hcount]
  have hK : K.card ≤ Fintype.card κ := card_le_univ K
  have h2 : (2 : ℝ) ^ Fintype.card κ = 2 ^ (Fintype.card κ - K.card) * 2 ^ K.card := by
    rw [← pow_add, Nat.sub_add_cancel hK]
  rw [h2]
  field_simp

/-- **The bottom is empty**: some slot survives all `b` halvings with probability at most
`N / 2^b`. -/
theorem coinProb_lvl_nonempty_le (b : ℕ) :
    coinProb (fun c : Fin b × ι → Bool => (lvl c b).Nonempty) ≤
      (Fintype.card ι : ℝ) / 2 ^ b := by
  classical
  have hone : ∀ i : ι, coinProb (fun c : Fin b × ι → Bool =>
      ∀ x ∈ univ.image (fun m : Fin b => (m, i)), c x = true) = 1 / 2 ^ b := by
    intro i
    rw [coinProb_all_true, card_image_of_injective _ (fun m m' h => (Prod.mk.inj h).1),
      card_univ, Fintype.card_fin]
  calc coinProb (fun c : Fin b × ι → Bool => (lvl c b).Nonempty)
      ≤ ∑ i : ι, coinProb (fun c : Fin b × ι → Bool =>
          ∀ x ∈ univ.image (fun m : Fin b => (m, i)), c x = true) := by
        refine coinProb_le_sum univ _ fun c hc => ?_
        obtain ⟨i, hi⟩ := hc
        refine ⟨i, mem_univ _, fun x hx => ?_⟩
        obtain ⟨m, -, rfl⟩ := mem_image.1 hx
        have := (mem_lvl c b i).1 hi m.val m.isLt
        simpa [coinAt, m.isLt] using this
    _ = (Fintype.card ι : ℝ) / 2 ^ b := by
        rw [sum_congr rfl fun i _ => hone i, sum_const, card_univ, nsmul_eq_mul]
        ring

/-! ## The query budget -/

/-- The number of levels: `b = ⌊log₂ (64 N)⌋ + 1`, so that `64 N < 2^b`. -/
def packLevels (N : ℕ) : ℕ := Nat.log 2 (64 * N) + 1

/-- The amplification of each enumeration: `s = ⌊log₂ (64 b)⌋ + 1`, so that `64 b < 2^s`. -/
def packAmp (b : ℕ) : ℕ := Nat.log 2 (64 * b) + 1

/-- The enumeration cap: `q = min(N, 64 b r)`. -/
def packCap (N b r : ℕ) : ℕ := min N (64 * b * r)

/-- The budget of one attempt: `b` enumerations of cap `q`, each amplified `4 s` times. -/
noncomputable def attemptBudget (N n k : ℕ) : ℕ :=
  packLevels N *
    (4 * packAmp (packLevels N) * enumBudget N (packCap N (packLevels N) (k * (n - 1))))

/-- The budget of `learnPacking` at error `2^{−t}`: `4 t` attempts. -/
noncomputable def packBudget (N n k t : ℕ) : ℕ := 4 * t * attemptBudget N n k

/-- **The budget is `Õ(t √(N r))` for `N, r ≥ 1`**: with `b = ⌊log₂ (64 N)⌋ + 1`,
`s = ⌊log₂ (64 b)⌋ + 1` and `r = k (n − 1)`, at most `16 t b s · 8192 (1 + 8 √(N (64 b r + 1)))`.
At `N = 0` or `r = 0` the bound stays positive (`packBudget 0 n k t = 917504 t`). -/
theorem packBudget_le (N n k t : ℕ) :
    (packBudget N n k t : ℝ) ≤ 16 * t * packLevels N * packAmp (packLevels N) *
      (8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1)))) := by
  have hq : (packCap N (packLevels N) (k * (n - 1)) : ℝ) ≤
      64 * packLevels N * (k * (n - 1) : ℕ) := by
    have := min_le_right N (64 * packLevels N * (k * (n - 1)))
    exact_mod_cast this
  have henum : (enumBudget N (packCap N (packLevels N) (k * (n - 1))) : ℝ) ≤
      8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1))) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    gcongr
  unfold packBudget attemptBudget
  push_cast
  calc (4 * t * (packLevels N * (4 * packAmp (packLevels N) *
        enumBudget N (packCap N (packLevels N) (k * (n - 1))))) : ℝ)
      ≤ 4 * t * (packLevels N * (4 * packAmp (packLevels N) *
        (8192 * (1 + 8 * Real.sqrt (N * (64 * packLevels N * (k * (n - 1) : ℕ) + 1)))))) := by
        gcongr
    _ = _ := by push_cast; ring

/-! ## One attempt -/

section Attempt

/- The attempt reads the oracle table `a : ι → σ` but packs the recoded table
`fun i => lift i (a i)` of letters in `τ`, with endpoints `en'` and weights `wt'`. -/
variable {τ : Type} [Fintype τ] [DecidableEq τ] (en' : τ → Sym2 V) (wt' : τ → ℝ)
  (lift : ι → σ → τ) (s₀ : σ)

/-- The table of the records `D`, with the letter `s₀` at the other slots. -/
private noncomputable def tabOf (D : Finset (ι × σ)) (i : ι) : σ :=
  if h : ∃ s, (i, s) ∈ D then h.choose else s₀

omit [LinearOrder ι] in
private lemma mem_recs {a : ι → σ} {A : Finset ι} {i : ι} {s : σ} :
    (i, s) ∈ recs a A ↔ i ∈ A ∧ s = a i := by
  unfold recs
  simp only [mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨hj, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl, rfl⟩

omit [LinearOrder ι] in
private lemma tabOf_recs {a : ι → σ} {A : Finset ι} {i : ι} (hi : i ∈ A) :
    tabOf s₀ (recs a A) i = a i := by
  have h : ∃ s, (i, s) ∈ recs a A := ⟨a i, mem_recs.2 ⟨hi, rfl⟩⟩
  unfold tabOf
  rw [dite_eq_left h]
  exact (mem_recs.1 h.choose_spec).2

omit [LinearOrder ι] in
private lemma image_fst_recs (a : ι → σ) (A : Finset ι) : (recs a A).image Prod.fst = A := by
  unfold recs
  rw [image_image]
  exact image_id

omit [LinearOrder ι] in
private lemma recs_congr {a y : ι → σ} {A : Finset ι} (h : ∀ i ∈ A, a i = y i) :
    recs a A = recs y A := by
  unfold recs
  exact image_congr fun i hi => by rw [h i hi]

/-- The marking predicate of level `ℓ` given the records `D` of the packing of level `ℓ + 1`: a
slot of the level-`ℓ` sample, outside the level-`ℓ + 1` sample, that enters the packing of the
known records (recoded) together with itself. -/
private noncomputable def markOf {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) (D : Finset (ι × σ)) :
    ι → σ → Bool := fun e x =>
  decide (e ∈ lvl c ℓ ∧ coinAt c ℓ e = false ∧
    e ∈ canon en' wt' k (Function.update (fun i => lift i (tabOf s₀ D i)) e (lift e x))
      (insert e (D.image Prod.fst)))

/-- The records of the packing of the known records `D ∪ M` (recoded). -/
private noncomputable def nextOf (D M : Finset (ι × σ)) : Finset (ι × σ) :=
  recs (tabOf s₀ (D ∪ M))
    (canon en' wt' k (fun i => lift i (tabOf s₀ (D ∪ M) i)) ((D ∪ M).image Prod.fst))

/-- **One attempt** with the coin table `c`, as an adaptive program: `attemptProg c ℓ D` starts
from the records `D` of the packing of level `ℓ` and at levels `ℓ − 1, …, 0` enumerates the marks
(the call `P (markOf …)`), returning `∅` on overflow. -/
private noncomputable def attemptProg (Qc : ℕ)
    (P : (ι → σ → Bool) → (ι → σ) → Option (Finset (ι × σ)) → ℝ)
    (hP : ∀ mk, Realizes (id : (ι → σ) → ι → σ) Qc (P mk)) {b : ℕ} (c : Fin b × ι → Bool) :
    ℕ → Finset (ι × σ) → Prog ι σ (Finset (ι × σ))
  | 0, D => .ret D
  | ℓ + 1, D =>
    .call (Option (Finset (ι × σ))) Qc (P (markOf k en' wt' lift s₀ c ℓ D)) (hP _)
      fun o => o.elim (.ret ∅) fun M =>
        attemptProg Qc P hP c ℓ (nextOf k en' wt' lift s₀ D M)

private lemma attemptProg_budget_le (Qc : ℕ) (P) (hP) {b : ℕ} (c : Fin b × ι → Bool) :
    ∀ ℓ D, (attemptProg k en' wt' lift s₀ Qc P hP c ℓ D).budget ≤ ℓ * Qc
  | 0, D => by simp [attemptProg, Prog.budget]
  | ℓ + 1, D => by
    have hsup : (univ.sup fun o : Option (Finset (ι × σ)) =>
        (o.elim (.ret ∅) fun M =>
          attemptProg k en' wt' lift s₀ Qc P hP c ℓ
            (nextOf k en' wt' lift s₀ D M)).budget) ≤ ℓ * Qc := by
      refine Finset.sup_le fun o _ => ?_
      cases o with
      | none => simp [Prog.budget]
      | some M => exact attemptProg_budget_le Qc P hP c ℓ _
    have h := Prog.budget_call (Option (Finset (ι × σ))) Qc
      (P (markOf k en' wt' lift s₀ c ℓ D)) (hP _)
      fun o => o.elim (.ret ∅) fun M =>
        attemptProg k en' wt' lift s₀ Qc P hP c ℓ (nextOf k en' wt' lift s₀ D M)
    change (Prog.call _ Qc _ _ _).budget ≤ (ℓ + 1) * Qc
    rw [h]
    nlinarith

/-- With the true records of level `ℓ + 1`, the marking predicate marks exactly the marks of the
recoded table. -/
private lemma markedSet_markOf (a : ι → σ) {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) :
    markedSet (markOf k en' wt' lift s₀ c ℓ
        (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))))) a =
      marks en' wt' k (fun i => lift i (a i)) c ℓ := by
  set B₁ := canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))
  ext e
  simp only [markedSet, marks, mem_filter, mem_univ, true_and, markOf, decide_eq_true_eq,
    image_fst_recs]
  have hcongr : canon en' wt' k (Function.update (fun i => lift i (tabOf s₀ (recs a B₁) i)) e
      (lift e (a e))) (insert e B₁) = canon en' wt' k (fun i => lift i (a i)) (insert e B₁) := by
    refine canon_congr en' wt' k fun i hi => ?_
    rcases eq_or_ne i e with rfl | hie
    · simp
    · simp only [Function.update_of_ne hie,
        tabOf_recs s₀ ((mem_insert.1 hi).resolve_left hie)]
  rw [hcongr]

/-- With the true records of level `ℓ + 1` and the marks, the next records are those of level
`ℓ` (exact recovery). -/
private lemma nextOf_eq (a : ι → σ) {b : ℕ} (c : Fin b × ι → Bool) (ℓ : ℕ) :
    nextOf k en' wt' lift s₀
        (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))))
        (recs a (marks en' wt' k (fun i => lift i (a i)) c ℓ)) =
      recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c ℓ)) := by
  set L : ι → τ := fun i => lift i (a i) with hL
  have hunion : recs a (canon en' wt' k L (lvl c (ℓ + 1))) ∪ recs a (marks en' wt' k L c ℓ) =
      recs a (canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ) := by
    unfold recs
    rw [image_union]
  have hagree : ∀ i ∈ canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ,
      tabOf s₀ (recs a (canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ)) i = a i :=
    fun i hi => tabOf_recs s₀ hi
  have hagree' : ∀ i ∈ canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ,
      lift i (tabOf s₀ (recs a (canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ)) i) =
        L i :=
    fun i hi => by rw [hagree i hi]
  have hMk : marks en' wt' k L c ℓ = (lvl c ℓ \ lvl c (ℓ + 1)).filter fun e =>
      e ∈ canon en' wt' k L (insert e (canon en' wt' k L (lvl c (ℓ + 1)))) := by
    ext e
    rw [marks, mem_filter, mem_filter, mem_sdiff, mem_lvl_succ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun h => by simp [h2] at h⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, by simpa [h1] using h2, h3⟩
  have hsub : lvl c (ℓ + 1) ⊆ lvl c ℓ := fun i hi => ((mem_lvl_succ c ℓ i).1 hi).1
  have hrec : canon en' wt' k L (canon en' wt' k L (lvl c (ℓ + 1)) ∪ marks en' wt' k L c ℓ) =
      canon en' wt' k L (lvl c ℓ) := by
    rw [hMk]
    exact canonOn_recover _ (prio_nodup wt' L) k hsub
  unfold nextOf
  rw [hunion, image_fst_recs, canon_congr en' wt' k hagree', hrec]
  refine recs_congr fun i hi => hagree i ?_
  rw [← hrec] at hi
  exact canonOn_subset _ _ k _ hi

/-- **Correctness of one attempt** for a fixed coin table: if every enumeration call errs with
probability at most `β` and every level has at most `q` marks, then from the true records of
level `ℓ` the attempt returns the records of `B(all slots)` of the recoded table except with
probability `ℓ β`. -/
private lemma attempt_bad_le (a : ι → σ) (q Qc : ℕ) (P) (hP) {β : ℝ} (hβ : 0 ≤ β)
    (herr : ∀ mk, ∑ o, (if o = enumUpTo mk q a then 0 else P mk a o) ≤ β)
    {b : ℕ} (c : Fin b × ι → Bool) :
    ∀ ℓ, (∀ m < ℓ, (marks en' wt' k (fun i => lift i (a i)) c m).card ≤ q) →
      ∑ o, (if o = recs a (canon en' wt' k (fun i => lift i (a i)) univ) then 0 else
        (attemptProg k en' wt' lift s₀ Qc P hP c ℓ
          (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c ℓ)))).law a o) ≤
          ℓ * β
  | 0, _ => by
    have h0 : lvl c 0 = univ := by
      ext i
      simp [lvl]
    rw [h0]
    simp only [attemptProg, Prog.law]
    rw [Nat.cast_zero, zero_mul]
    refine le_of_eq (sum_eq_zero fun o _ => ?_)
    by_cases h : o = recs a (canon en' wt' k (fun i => lift i (a i)) univ) <;> simp [h]
  | ℓ + 1, hgood => by
    have hcard := hgood ℓ (Nat.lt_succ_self ℓ)
    have henum : enumUpTo (markOf k en' wt' lift s₀ c ℓ
        (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))))) q a =
        some (recs a (marks en' wt' k (fun i => lift i (a i)) c ℓ)) := by
      unfold enumUpTo
      rw [markedSet_markOf]
      rw [ite_eq_left hcard]
      rfl
    have ih := attempt_bad_le a q Qc P hP hβ herr c ℓ fun m hm => hgood m (by omega)
    have key : ∑ o, (if o = recs a (canon en' wt' k (fun i => lift i (a i)) univ) then 0 else
        (attemptProg k en' wt' lift s₀ Qc P hP c (ℓ + 1)
          (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))))).law a o) ≤
          β + ℓ * β := by
      refine Prog.bad_call_le a
        (fun o' => o' = enumUpTo (markOf k en' wt' lift s₀ c ℓ
          (recs a (canon en' wt' k (fun i => lift i (a i)) (lvl c (ℓ + 1))))) q a)
        (fun o => o = recs a (canon en' wt' k (fun i => lift i (a i)) univ))
        (mul_nonneg (Nat.cast_nonneg _) hβ) (herr _) fun o' ho' => ?_
      rw [ho', henum]
      simp only [Option.elim]
      rw [nextOf_eq]
      exact ih
    calc _ ≤ β + ℓ * β := key
      _ = ((ℓ + 1 : ℕ) : ℝ) * β := by push_cast; ring

end Attempt

/-! ## Learning the packing -/

/-- **Learning the canonical packing of a recoded table**: the slot `i` holding the letter `s` is
read as the letter `lift i s` of `τ`, with endpoints `en` and weights `wt` on `τ` (for instance
`τ = ι × σ`, when endpoints and weights depend on the slot as well). One algorithm, for any promise
`X` read through `read`, returns the records `(i, read x i)` of the canonical packing of the
recoded table with error at most `2^{−t}` within `packBudget N n k t` queries, `N = |ι|`,
`n = |V|`. -/
theorem learnPacking_lift {τ : Type} [Fintype τ] [DecidableEq τ] (en : τ → Sym2 V) (wt : τ → ℝ)
    (k : ℕ) (lift : ι → σ → τ) {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (fun i => lift i (read x i)) univ))
        ((1 / 2) ^ t) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · -- no letters: no slots either, and the packing is empty
    refine queryCounts_upward (mem_queryCounts (computesWithErrorOn_const read ∅ (fun x => ?_)
      (by positivity))) (Nat.zero_le _)
    have : IsEmpty ι := ⟨fun i => hσ.false (read x i)⟩
    have h0 : canon en wt k (fun i => lift i (read x i)) ∅ = ∅ :=
      subset_empty.1 (canonOn_subset _ _ k ∅)
    simp [recs, univ_eq_empty, h0]
  set N := Fintype.card ι with hN
  set r := k * (Fintype.card V - 1) with hr
  set b := packLevels N with hb
  set s := packAmp b with hs
  set q := packCap N b r with hq
  set Qc := 4 * s * enumBudget N q with hQc
  have hs1 : 1 ≤ s := by simp [hs, packAmp]
  have hb1 : 1 ≤ b := by simp [hb, packLevels]
  -- the enumeration calls
  have henum : ∀ mk : ι → σ → Bool, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι σ (Option (Finset (ι × σ))) W),
      ComputesWithErrorOn A Qc (id : (ι → σ) → ι → σ) (fun a => enumUpTo mk q (id a))
        ((1 / 2) ^ s) :=
    fun mk => theorem_11 (X := ι → σ) id mk q hs1
  choose EW hEW hEW' EA hEA using henum
  let P : (ι → σ → Bool) → (ι → σ) → Option (Finset (ι × σ)) → ℝ :=
    fun mk a o => (EA mk).prob a Qc o
  have hP : ∀ mk, Realizes (id : (ι → σ) → ι → σ) Qc (P mk) :=
    fun mk => ⟨EW mk, hEW mk, hEW' mk, EA mk, fun _ _ => rfl⟩
  have herr : ∀ a mk, ∑ o, (if o = enumUpTo mk q a then 0 else P mk a o) ≤ (1 / 2) ^ s := by
    intro a mk
    have hsum : ∑ o, P mk a o = 1 := by
      simp only [P, QAlg.prob]
      exact sum_qProb_eq_one ((EA mk).state_isQState _ _) _
    have h1 : 1 - (1 / 2 : ℝ) ^ s ≤ P mk a (enumUpTo mk q a) := hEA mk a
    have hsplit : ∀ o, (if o = enumUpTo mk q a then 0 else P mk a o) =
        P mk a o - (if o = enumUpTo mk q a then P mk a o else 0) := fun o => by
      split_ifs <;> ring
    rw [sum_congr rfl fun o _ => hsplit o, sum_sub_distrib, hsum, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    linarith
  -- one attempt for each coin table, and their mixture
  let prog : (Fin b × ι → Bool) → Prog ι σ (Finset (ι × σ)) :=
    fun c => attemptProg k en wt lift s₀ Qc P hP c b ∅
  have hreal : ∀ c, Realizes (id : (ι → σ) → ι → σ) (prog c).budget
      (fun a o => (prog c).law a o) := fun c => (prog c).realizes
  choose AW hAW hAW' AA hAA using hreal
  have hAA' : ∀ c x o, (AA c).prob x ((prog c).budget) o = (prog c).law x o := fun c x o =>
    hAA c x o
  have hΩ : (0 : ℝ) < Fintype.card (Fin b × ι → Bool) := by exact_mod_cast Fintype.card_pos
  obtain ⟨W', hW', hW'', B, hB⟩ := exists_mixture (Ω := Fin b × ι → Bool)
    (fun _ => 1 / (Fintype.card (Fin b × ι → Bool) : ℝ)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun c => (prog c).budget) (b * Qc)
    (fun c => attemptProg_budget_le k en wt lift s₀ Qc P hP c b ∅) AA
  -- the parameters
  have hpowN : (64 * N : ℝ) < 2 ^ b := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (64 * N)
    exact_mod_cast this
  have hpowb : (64 * b : ℝ) < 2 ^ s := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (64 * b)
    exact_mod_cast this
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb1
  have hβ : (b : ℝ) * (1 / 2) ^ s ≤ 1 / 64 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsurv : coinProb (fun c : Fin b × ι → Bool => (lvl c b).Nonempty) ≤ 1 / 64 := by
    refine (coinProb_lvl_nonempty_le b).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  clear_value Qc q s b
  have hmain : ComputesWithErrorOn B (b * Qc) (id : (ι → σ) → ι → σ)
      (fun a => recs a (canon en wt k (fun i => lift i (a i)) univ)) (1 / 16) := by
    intro a
    simp only [id]
    set T := recs a (canon en wt k (fun i => lift i (a i)) univ) with hT
    have hmarks : ∀ m < b, coinProb (fun c : Fin b × ι → Bool =>
        q < (marks en wt k (fun i => lift i (a i)) c m).card) ≤ 1 / (64 * b) := by
      intro m hm
      by_cases hcap : 64 * b * r ≤ N
      · have hq' : q = 64 * b * r := by rw [hq]; exact min_eq_right hcap
        refine (coinProb_marks_gt_le en wt k (fun i => lift i (a i)) m hm q).trans ?_
        rw [← hr, hq', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      · have hq' : q = N := by rw [hq]; exact min_eq_left (le_of_lt (not_le.1 hcap))
        rw [coinProb_eq_zero fun c h => absurd h (not_lt.2 (by rw [hq']; exact card_le_univ _))]
        positivity
    have hsumlaw : ∀ c, ∑ o, (prog c).law a o = 1 := fun c => Prog.sum_law a (prog c)
    set bad : (Fin b × ι → Bool) → ℝ :=
      fun c => ∑ o, (if o = T then 0 else (prog c).law a o) with hbad
    have hlawT : ∀ c, (prog c).law a T = 1 - bad c := by
      intro c
      have hsplit : ∀ o, (if o = T then 0 else (prog c).law a o) =
          (prog c).law a o - (if o = T then (prog c).law a o else 0) := fun o => by
        split_ifs <;> ring
      simp only [hbad]
      rw [sum_congr rfl fun o _ => hsplit o, sum_sub_distrib, hsumlaw, sum_ite_eq']
      simp
    have hbad1 : ∀ c, bad c ≤ 1 := fun c => by
      rw [← hsumlaw c]
      refine sum_le_sum fun o _ => ?_
      split_ifs
      · exact Prog.law_nonneg a _ o
      · exact le_rfl
    set good : (Fin b × ι → Bool) → Prop :=
      fun c => lvl c b = ∅ ∧ ∀ m < b, (marks en wt k (fun i => lift i (a i)) c m).card ≤ q
      with hgood
    have hbadgood : ∀ c, good c → bad c ≤ b * (1 / 2) ^ s := by
      rintro c ⟨hempty, hgd⟩
      have h := attempt_bad_le k en wt lift s₀ a q Qc P hP (by positivity) (herr a) c b hgd
      have hD : recs a (canon en wt k (fun i => lift i (a i)) (lvl c b)) = ∅ := by
        rw [hempty, show canon en wt k (fun i => lift i (a i)) ∅ = ∅ from
          subset_empty.1 (canonOn_subset _ _ k ∅)]
        simp [recs]
      rw [hD] at h
      exact h
    have hnotgood : coinProb (fun c => ¬ good c) ≤ 1 / 64 + 1 / 64 := by
      refine (coinProb_le_add (p := fun c : Fin b × ι → Bool => (lvl c b).Nonempty)
        (q := fun c => ∃ m ∈ range b, q < (marks en wt k (fun i => lift i (a i)) c m).card)
        fun c hc => ?_).trans ?_
      · by_cases hne : (lvl c b).Nonempty
        · exact Or.inl hne
        · right
          have hempty : lvl c b = ∅ := not_nonempty_iff_eq_empty.1 hne
          have hng : ¬ ∀ m < b, (marks en wt k (fun i => lift i (a i)) c m).card ≤ q :=
            fun h => hc ⟨hempty, h⟩
          push Not at hng
          obtain ⟨m, hm, hlt⟩ := hng
          exact ⟨m, mem_range.2 hm, hlt⟩
      · refine add_le_add hsurv ?_
        refine (coinProb_le_sum (range b) _ fun c hc => hc).trans ?_
        calc ∑ m ∈ range b, coinProb (fun c : Fin b × ι → Bool =>
              q < (marks en wt k (fun i => lift i (a i)) c m).card)
            ≤ ∑ _m ∈ range b, 1 / (64 * (b : ℝ)) :=
              sum_le_sum fun m hm => hmarks m (mem_range.1 hm)
          _ = 1 / 64 := by
              rw [sum_const, card_range, nsmul_eq_mul]
              field_simp
    have hbadle : ∀ c, bad c ≤ b * (1 / 2) ^ s + (if good c then 0 else 1) := by
      intro c
      by_cases hg : good c
      · rw [ite_eq_left hg]
        linarith [hbadgood c hg]
      · rw [ite_eq_right hg]
        have h0 : 0 ≤ (b : ℝ) * (1 / 2) ^ s := by positivity
        linarith [hbad1 c]
    have hcount : (∑ c : Fin b × ι → Bool, (if good c then (0 : ℝ) else 1)) =
        Fintype.card (Fin b × ι → Bool) * coinProb (fun c => ¬ good c) := by
      rw [coinProb_eq', card_coins]
      have hne : ∀ c : Fin b × ι → Bool,
          (if good c then (0 : ℝ) else 1) = if ¬ good c then 1 else 0 := fun c => by
        by_cases hg : good c <;> simp [hg]
      rw [sum_congr rfl fun c _ => hne c, sum_boole]
      push_cast
      field_simp
    have htotal : ∑ c, bad c ≤ Fintype.card (Fin b × ι → Bool) * ((b : ℝ) * (1 / 2) ^ s) +
        Fintype.card (Fin b × ι → Bool) * coinProb (fun c => ¬ good c) := by
      calc ∑ c, bad c ≤ ∑ c : Fin b × ι → Bool,
            ((b : ℝ) * (1 / 2) ^ s + if good c then (0 : ℝ) else 1) :=
            sum_le_sum fun c _ => hbadle c
        _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcount]
    rw [hB a T, sum_congr rfl fun c _ => by rw [hAA' c a T, hlawT c], ← mul_sum,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub,
      one_div_mul_cancel hΩ.ne']
    have h1 := mul_le_mul_of_nonneg_left hβ hΩ.le
    have h2 := mul_le_mul_of_nonneg_left hnotgood hΩ.le
    have h3 : 1 / (Fintype.card (Fin b × ι → Bool) : ℝ) * ∑ c, bad c ≤ 3 / 64 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hΩ]
      linarith
    linarith
  have hread : ComputesWithErrorOn B (b * Qc) read
      (fun x => recs (read x) (canon en wt k (fun i => lift i (read x i)) univ)) (1 / 16) :=
    fun x => hmain (read x)
  have hbud : packBudget N (Fintype.card V) k t = 4 * t * (b * Qc) := by
    rw [hQc, hq, hs, hb, hr]
    rfl
  rw [hbud]
  exact exists_alg_amplify ⟨W', hW', hW'', B, hread⟩ ht

/-- **Learning the canonical packing** [the note, Lemma `lem:packing`]: one algorithm, for any
promise `X` read through `read`, returns the records of the canonical packing `B` of all slots
(`k` forests, endpoints `en`, weights `wt`) with error at most `2^{−t}` within
`packBudget N n k t` queries, `N = |ι|`, `n = |V|`: `Õ(t √(N k n))` for `N, k ≥ 1` and `n ≥ 2`
(`packBudget_le`). -/
theorem learnPacking {X : Type} [Fintype X] (read : X → ι → σ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (Finset (ι × σ)) W),
      ComputesWithErrorOn A (packBudget (Fintype.card ι) (Fintype.card V) k t) read
        (fun x => recs (read x) (canon en wt k (read x) univ)) ((1 / 2) ^ t) :=
  learnPacking_lift en wt k (fun _ s => s) read ht

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
