import QuantumQueryProblems.KDistinctness.Upper.Counting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: chains of equal values and the matched elements

The stage-I cost of a matched element is the larger one, so the matched elements are over-counted
([Bel12], "this only reduces the complexity"). An element at level `s` shows only through a chain
`t_1, …, t_s` of equal values with `t_i` at level `i` (`exists_chain_of_mem_shown`); a matched
element at level `s` ends such a chain of length `s` (`exists_chain_of_matched`). So
(`sum_card_matched_mul_le`), for an input in which every value occurs at most `k` times, the
matched elements at a label `ℓ` of level `s`, summed over `R ∈ V_1` and multiplied by `(n)_s`,
are at most `n k^{s−1} · Λ^s · #V_1 · r_1 ⋯ r_s`, where `Λ` is the number of labels: there are at
most `n k^{s−1}` tuples of `s` equal values (plan (C4), `card_eqTuples_le`), and each with each
choice of labels is counted by `card_v1_labels_mul`. A label at level `1` reads from nothing, so
nothing is matched there (`not_matched_of_level_one`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- Nothing is matched at level `1`. -/
theorem not_matched_of_level_one {z : Fin n → σ} {S : LSet n k} {ℓ : Label k} (h1 : ℓ.level = 1)
    (v : σ) : ¬ Matched z S ℓ v := by
  rintro ⟨t', -, ℓ', -, hr, -⟩
  have := hr.1
  have := ℓ'.one_le_level
  omega

/-- **Chains**: a shown element at level `i + 1` ends a chain of equal values through the levels
`1, …, i + 1`. -/
theorem exists_chain_of_mem_shown {z : Fin n → σ} {S : LSet n k} :
    ∀ (i : ℕ) (t : Fin n) (ℓ : Label k), S t = some ℓ → ℓ.level = i + 1 → t ∈ shown z S →
      ∃ τ : Fin (i + 1) → Fin n, τ (Fin.last i) = t ∧ (∀ m, S.levelOf (τ m) = m.val + 1) ∧
        ∀ m, z (τ m) = z t := by
  intro i
  induction i with
  | zero =>
    intro t ℓ ht hl _
    refine ⟨fun _ => t, rfl, fun m => ?_, fun _ => rfl⟩
    rw [LSet.levelOf_of_eq_some ht, hl, Fin.val_eq_zero m]
  | succ i ih =>
    intro t ℓ ht hl hsh
    obtain ⟨t', ht', ℓ', hS', hr, hz⟩ :=
      (mem_shown_iff_of_level_ne_one ht (by omega)).mp hsh
    have hl' : ℓ'.level = i + 1 := by have := hr.1; omega
    obtain ⟨τ', hlast, hlev, hval⟩ := ih t' ℓ' hS' hl' ht'
    refine ⟨Fin.snoc (α := fun _ => Fin n) τ' t, by simp, fun m => ?_, fun m => ?_⟩
    · induction m using Fin.lastCases with
      | last => simp [LSet.levelOf_of_eq_some ht, hl]
      | cast m => simp [hlev m]
    · induction m using Fin.lastCases with
      | last => simp
      | cast m => simp [hval m, hz]

/-- **A matched element** at level `s + 2` ends a chain of equal values through the levels
`1, …, s + 2` of `R`. -/
theorem exists_chain_of_matched {z : Fin n → σ} {R : LSet n k} {j : Fin n} {ℓ : Label k}
    {s : ℕ} (hj : R j = some ℓ) (hl : ℓ.level = s + 2) (hm : Matched z (R.before j) ℓ (z j)) :
    ∃ τ : Fin (s + 2) → Fin n, τ (Fin.last (s + 1)) = j ∧ (∀ m, R.levelOf (τ m) = m.val + 1) ∧
      ∀ m, z (τ m) = z j := by
  obtain ⟨t', ht', ℓ', hS', hr, hz⟩ := hm
  have hR' : R t' = some ℓ' := R.before_sub j t' ℓ' hS'
  have hl' : ℓ'.level = s + 1 := by have := hr.1; omega
  obtain ⟨τ', hlast, hlev, hval⟩ :=
    exists_chain_of_mem_shown s t' ℓ' hR' hl' (shown_mono z (R.before_sub j) ht')
  refine ⟨Fin.snoc (α := fun _ => Fin n) τ' j, by simp, fun m => ?_, fun m => ?_⟩
  · induction m using Fin.lastCases with
    | last => simp [LSet.levelOf_of_eq_some hj, hl]
    | cast m => simp [hlev m]
  · induction m using Fin.lastCases with
    | last => simp
    | cast m => simp [hval m, hz]

/-- The tuples of equal values (equal to the last entry). -/
def eqTuples (z : Fin n → σ) (m : ℕ) : Finset (Fin (m + 1) → Fin n) :=
  univ.filter fun τ => ∀ i, z (τ i) = z (τ (Fin.last m))

/-- Tuples whose other entries lie in a set of at most `k` indices determined by the last entry:
at most `n k^m` (fix the last entry, then choose the `m` others). -/
theorem card_le_of_last {m : ℕ} (A : Finset (Fin (m + 1) → Fin n)) (F : Fin n → Finset (Fin n))
    (hF : ∀ t, (F t).card ≤ k) (hA : ∀ τ ∈ A, ∀ i : Fin m, τ i.castSucc ∈ F (τ (Fin.last m))) :
    A.card ≤ n * k ^ m := by
  classical
  let pre (t : Fin n) := Fintype.piFinset fun _ : Fin m => F t
  have hsub : A ⊆ univ.biUnion fun t : Fin n =>
      (pre t).image fun a : Fin m → Fin n => (Fin.snoc a t : Fin (m + 1) → Fin n) := by
    intro τ hτ
    exact mem_biUnion.mpr ⟨τ (Fin.last m), mem_univ _, mem_image.mpr
      ⟨Fin.init τ, Fintype.mem_piFinset.mpr (hA τ hτ), Fin.snoc_init_self τ⟩⟩
  calc A.card ≤ ∑ t : Fin n, ((pre t).image fun a : Fin m → Fin n =>
          (Fin.snoc a t : Fin (m + 1) → Fin n)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _t : Fin n, k ^ m := by
        refine sum_le_sum fun t _ => card_image_le.trans ?_
        simp only [pre]
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (hF t) m
    _ = n * k ^ m := by simp

/-- **Equal-value tuples** [plan (C4)]: if every value occurs at most `k` times, there are at most
`n k^m` tuples of `m + 1` equal values (`n` choices of the last entry, at most `k` for each other
one). -/
theorem card_eqTuples_le {z : Fin n → σ} (hz : KBounded k z) (m : ℕ) :
    (eqTuples z m).card ≤ n * k ^ m :=
  card_le_of_last _ (fun t => univ.filter fun u => z u = z t) hz
    fun _ hτ i => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2 i.castSucc⟩

/-- **The chains of length `m + 1`** of a labelled set: the tuples whose `i`-th entry lies in a part
of level `i + 1` and whose values all equal the value of the last entry. The last entry may lie in
any part of level `m + 1`, so `card_matched_le_card_chains` over-counts the matched elements of one
part by the chains ending in all parts of that level. -/
def chains (z : Fin n → σ) (R : LSet n k) (m : ℕ) : Finset (Fin (m + 1) → Fin n) :=
  univ.filter fun τ => (∀ i, R.levelOf (τ i) = i.val + 1) ∧
    ∀ i, z (τ i) = z (τ (Fin.last m))

/-- The matched elements at `ℓ` (level `s + 2`) are at most the chains of length `s + 2`. -/
theorem card_matched_le_card_chains (z : Fin n → σ) (R : LSet n k) {ℓ : Label k} {s : ℕ}
    (hl : ℓ.level = s + 2) :
    (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card
      ≤ (chains z R (s + 1)).card := by
  classical
  refine (card_le_card fun j hj => ?_).trans (card_image_le (f := fun τ => τ (Fin.last (s + 1))))
  obtain ⟨hj, hm⟩ := (mem_filter.mp hj).2
  obtain ⟨τ, hlast, hlev, hval⟩ := exists_chain_of_matched hj hl hm
  refine mem_image.mpr ⟨τ, mem_filter.mpr ⟨mem_univ _, hlev, fun i => ?_⟩, hlast⟩
  rw [hval i, hlast]

/-- A chain is injective: its entries are at different levels. -/
theorem chains_injective {z : Fin n → σ} {R : LSet n k} {m : ℕ} {τ : Fin (m + 1) → Fin n}
    (hτ : τ ∈ chains z R m) : Function.Injective τ := by
  intro a b hab
  have h := (mem_filter.mp hτ).2.1
  have ha := h a
  have hb := h b
  rw [hab] at ha
  exact Fin.ext (by omega)

/-- For a fixed tuple, the `R ∈ V_1` in which it is a chain, times `(n)_{m+1}`, are at most
`Λ^{m+1} · #V_1 · r_1 ⋯ r_{m+1}`. -/
theorem card_v1_chain_mul_le (r : ℕ → ℕ) (z : Fin n → σ) {m : ℕ} (τ : Fin (m + 1) → Fin n) :
    (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R m).card * n.descFactorial (m + 1)
      ≤ Fintype.card (Label k) ^ (m + 1) * ((univ.filter (IsV1 (n := n) (k := k) r)).card
          * ∏ i : Fin (m + 1), r (i.val + 1)) := by
  classical
  by_cases hinj : Function.Injective τ
  · let L : Finset (Fin (m + 1) → Label k) := univ.filter fun ℓ => ∀ i, (ℓ i).level = i.val + 1
    have hsub : (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R m)
        ⊆ L.biUnion fun ℓ => univ.filter fun R : LSet n k =>
          IsV1 r R ∧ ∀ i, R (τ i) = some (ℓ i) := by
      intro R hR
      obtain ⟨hV, hc⟩ := (mem_filter.mp hR).2
      have hlev := (mem_filter.mp hc).2.1
      have hsome : ∀ i, (R (τ i)).isSome := by
        intro i
        have := hlev i
        cases h : R (τ i) with
        | none => rw [LSet.levelOf_of_eq_none h] at this; omega
        | some _ => rfl
      refine mem_biUnion.mpr ⟨fun i => (R (τ i)).get (hsome i), mem_filter.mpr ⟨mem_univ _,
        fun i => ?_⟩, mem_filter.mpr ⟨mem_univ _, hV, fun i => by simp⟩⟩
      rw [← hlev i, LSet.levelOf_of_eq_some (Option.some_get (hsome i)).symm]
    calc (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R m).card
          * n.descFactorial (m + 1)
        ≤ (∑ ℓ ∈ L, (univ.filter fun R : LSet n k =>
            IsV1 r R ∧ ∀ i, R (τ i) = some (ℓ i)).card) * n.descFactorial (m + 1) :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ ℓ ∈ L, (univ.filter (IsV1 (n := n) (k := k) r)).card
            * ∏ i : Fin (m + 1), r (i.val + 1) := by
          rw [sum_mul]
          refine sum_congr rfl fun ℓ hℓ => ?_
          have hlev := (mem_filter.mp hℓ).2
          have hℓinj : Function.Injective ℓ := fun a b hab => by
            have ha := hlev a; have hb := hlev b; rw [hab] at ha; exact Fin.ext (by omega)
          have h := card_v1_labels_mul r ⟨τ, hinj⟩ ℓ hℓinj
          simp only [Function.Embedding.coeFn_mk] at h
          rw [h]
          congr 1
          exact prod_congr rfl fun i _ => by rw [hlev i]
      _ ≤ Fintype.card (Label k) ^ (m + 1) * ((univ.filter (IsV1 (n := n) (k := k) r)).card
            * ∏ i : Fin (m + 1), r (i.val + 1)) := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
          simp
  · have hempty : (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R m) = ∅ := by
      rw [filter_eq_empty_iff]
      exact fun R _ h => hinj (chains_injective h.2)
    simp [hempty]

/-- **The matched elements** at a label `ℓ` of level `s + 2`, summed over `R ∈ V_1`, times
`(n)_{s+2}`: at most `n k^{s+1} Λ^{s+2} #V_1 r_1 ⋯ r_{s+2}`. -/
theorem sum_card_matched_mul_le (r : ℕ → ℕ) {z : Fin n → σ} (hz : KBounded k z) {ℓ : Label k}
    {s : ℕ} (hl : ℓ.level = s + 2) :
    (∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r),
        (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card)
        * n.descFactorial (s + 2)
      ≤ n * k ^ (s + 1) * (Fintype.card (Label k) ^ (s + 2)
          * ((univ.filter (IsV1 (n := n) (k := k) r)).card
            * ∏ i : Fin (s + 2), r (i.val + 1))) := by
  classical
  have h1 : ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r),
        (univ.filter fun j => R j = some ℓ ∧ Matched z (R.before j) ℓ (z j)).card
      ≤ ∑ τ ∈ eqTuples z (s + 1),
          (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R (s + 1)).card := by
    calc _ ≤ ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r), (chains z R (s + 1)).card :=
          sum_le_sum fun R _ => card_matched_le_card_chains z R hl
      _ = ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r), ∑ τ ∈ eqTuples z (s + 1),
          (if τ ∈ chains z R (s + 1) then 1 else 0) := by
        refine sum_congr rfl fun R _ => ?_
        have hch : chains z R (s + 1) = (eqTuples z (s + 1)).filter (· ∈ chains z R (s + 1)) := by
          ext τ
          simp only [mem_filter, chains, eqTuples, mem_univ, true_and]
          tauto
        rw [← card_filter, ← hch]
      _ = ∑ τ ∈ eqTuples z (s + 1), ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r),
          (if τ ∈ chains z R (s + 1) then 1 else 0) := sum_comm
      _ = ∑ τ ∈ eqTuples z (s + 1),
          (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R (s + 1)).card := by
        refine sum_congr rfl fun τ _ => ?_
        rw [card_filter, sum_filter]
        simp only [ite_and]
  calc _ ≤ (∑ τ ∈ eqTuples z (s + 1),
          (univ.filter fun R : LSet n k => IsV1 r R ∧ τ ∈ chains z R (s + 1)).card)
          * n.descFactorial (s + 2) := Nat.mul_le_mul_right _ h1
    _ ≤ ∑ _τ ∈ eqTuples z (s + 1), Fintype.card (Label k) ^ (s + 2)
          * ((univ.filter (IsV1 (n := n) (k := k) r)).card * ∏ i : Fin (s + 2), r (i.val + 1)) := by
        rw [sum_mul]
        exact sum_le_sum fun τ _ => card_v1_chain_mul_le r z τ
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_eqTuples_le hz (s + 1))

end QuantumQueryProblems.KDistinctness.Upper
