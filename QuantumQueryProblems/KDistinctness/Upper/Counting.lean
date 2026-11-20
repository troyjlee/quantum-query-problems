import QuantumQueryProblems.KDistinctness.Upper.Normalization
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: counting labelled sets

The counting identities behind the cost of the dual (plan (C1)–(C3)), done exactly by symmetry.

* `tupleCount S p` is the number of injective tuples `b : Fin m ↪ Fin n` on which the labelled set
  `S` takes the values `p` (`S (b i) = p i`). Peeling off the first entry (`tupleCount_cons`) gives
  `fibre S v · …` minus the repetitions of `v` later in `p`; hence `tupleCount_none` (all entries
  unloaded: a falling factorial of the number of unloaded indices) and `tupleCount_of_injective`
  (pairwise distinct values: the product of the fibre sizes).
* **Symmetry** (`card_v1_tuple_mul`): for one injective tuple `b`, the number of `R ∈ V_1` with
  `R ∘ b = p`, times `(n)_m`, is `∑_{R ∈ V_1} tupleCount R p`. A permutation of the indices taking
  `b` to any other injective tuple `b'` preserves `V_1`, so every `b'` gives the same count, and
  both sides count the pairs `(R, b')`.
* The consequences: the avoid set (`card_avoid_mul`, the normalization `q`), prescribed labels on
  an injective tuple (`card_v1_labels_mul`), and the stage-II count (`sum_vs_fibre_none_mul`: the
  pairs `(S, j)` with `S ∈ V_s(D_1, …, D_{s−1})` and `j` unloaded, times `∏_{i<s} (r_i + 1)`, are
  exactly `#V_1 (n − r)_s`, by unloading and reloading a tuple through the key parts).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open Finset

variable {n k : ℕ}

/-- The size of the fibre of `v` in `S`: the part `v = some ℓ`, or the unloaded indices. -/
def fibre (S : LSet n k) (v : Option (Label k)) : ℕ := (univ.filter fun t => S t = v).card

/-- The number of injective `m`-tuples of indices on which `S` takes the values `p`. -/
noncomputable def tupleCount (S : LSet n k) {m : ℕ} (p : Fin m → Option (Label k)) : ℕ :=
  (univ.filter fun b : Fin m ↪ Fin n => ∀ i, S (b i) = p i).card

/-- The indices outside the range of a tuple `e` with `S ∘ e = p` that lie in the fibre of `v`. -/
theorem card_fibre_compl_range (S : LSet n k) {m : ℕ} (v : Option (Label k))
    (p : Fin m → Option (Label k)) (e : Fin m ↪ Fin n) (he : ∀ i, S (e i) = p i) :
    (univ.filter fun t => t ∉ Set.range e ∧ S t = v).card
      = fibre S v - (univ.filter fun i => p i = v).card := by
  classical
  have hsplit : (univ.filter fun t => S t = v)
      = (univ.filter fun t => t ∈ Set.range e ∧ S t = v)
        ∪ (univ.filter fun t => t ∉ Set.range e ∧ S t = v) := by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  have hdisj : Disjoint (univ.filter fun t => t ∈ Set.range e ∧ S t = v)
      (univ.filter fun t => t ∉ Set.range e ∧ S t = v) := by
    rw [disjoint_filter]; intro t _ h1 h2; exact h2.1 h1.1
  have hrange : (univ.filter fun t => t ∈ Set.range e ∧ S t = v)
      = (univ.filter fun i => p i = v).map e := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_map, Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, by rw [← he i]; exact h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, by rw [he i]; exact h⟩
  have h := congrArg Finset.card hsplit
  rw [card_union_of_disjoint hdisj, hrange, card_map] at h
  unfold fibre
  omega

/-- **Peeling off the first entry** of the tuple. -/
theorem tupleCount_cons (S : LSet n k) {m : ℕ} (v : Option (Label k))
    (p : Fin m → Option (Label k)) :
    tupleCount S (Fin.cons v p : Fin (m + 1) → Option (Label k))
      = (fibre S v - (univ.filter fun i => p i = v).card) * tupleCount S p := by
  classical
  unfold tupleCount
  rw [card_filter (fun b : Fin m ↪ Fin n => ∀ i, S (b i) = p i), mul_sum,
    card_filter, ← (Equiv.embeddingFinSucc m (Fin n)).symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  have hcons : ∀ t : {t // t ∉ Set.range e},
      (∀ i, S ((Equiv.embeddingFinSucc m (Fin n)).symm ⟨e, t⟩ i)
        = (Fin.cons v p : Fin (m + 1) → Option (Label k)) i)
        ↔ S t.1 = v ∧ ∀ i, S (e i) = p i := by
    intro t
    rw [Fin.forall_fin_succ]
    simp [Equiv.coe_embeddingFinSucc_symm]
  simp only [hcons]
  by_cases he : ∀ i, S (e i) = p i
  · have hiff : ∀ t : {t // t ∉ Set.range e}, (S t.1 = v ∧ ∀ i, S (e i) = p i) ↔ S t.1 = v :=
      fun _ => and_iff_left he
    simp only [hiff]
    rw [ite_eq_left he, mul_one, ← card_fibre_compl_range S v p e he, ← card_filter, ← card_map
      (Function.Embedding.subtype _)]
    congr 1
    ext t
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨t, h1⟩, h2, rfl⟩
  · simp [he]

theorem tupleCount_zero (S : LSet n k) (p : Fin 0 → Option (Label k)) : tupleCount S p = 1 := by
  simp [tupleCount]

/-- **All entries unloaded**: a falling factorial of the number of unloaded indices. -/
theorem tupleCount_none (S : LSet n k) (m : ℕ) :
    tupleCount S (fun _ : Fin m => (none : Option (Label k))) = (fibre S none).descFactorial m := by
  induction m with
  | zero => exact tupleCount_zero S _
  | succ m ih =>
    have h : (fun _ : Fin (m + 1) => (none : Option (Label k)))
        = Fin.cons none (fun _ : Fin m => (none : Option (Label k))) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [h, tupleCount_cons, ih, Nat.descFactorial_succ]
    simp

/-- **Pairwise distinct values**: the product of the fibre sizes. -/
theorem tupleCount_of_injective (S : LSet n k) {m : ℕ} (p : Fin m → Option (Label k))
    (hp : Function.Injective p) : tupleCount S p = ∏ i, fibre S (p i) := by
  induction m with
  | zero => simp [tupleCount_zero]
  | succ m ih =>
    have hempty : (univ.filter fun i => Fin.tail p i = p 0) = ∅ := by
      rw [filter_eq_empty_iff]
      exact fun i _ h => Fin.succ_ne_zero i (hp h)
    conv_lhs => rw [← Fin.cons_self_tail p]
    rw [tupleCount_cons, ih (Fin.tail p) (hp.comp (Fin.succ_injective _)), Fin.prod_univ_succ,
      hempty, card_empty, Nat.sub_zero]
    rfl

/-- A permutation of the indices taking one injective tuple to another. -/
theorem exists_perm_comp {m : ℕ} (b b' : Fin m ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, π (b i) = b' i := by
  classical
  let e : Set.range b ≃ Set.range b' :=
    (Equiv.ofInjective b b.injective).symm.trans (Equiv.ofInjective b' b'.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (b i) ⟨i, rfl⟩]
  simp [e]

/-- **Symmetry**: the number of `R ∈ V_1` with prescribed values on an injective tuple does not
depend on the tuple. -/
theorem card_v1_tuple_eq (r : ℕ → ℕ) {m : ℕ} (b b' : Fin m ↪ Fin n)
    (p : Fin m → Option (Label k)) :
    (univ.filter fun R : LSet n k => IsV1 r R ∧ ∀ i, R (b i) = p i).card
      = (univ.filter fun R : LSet n k => IsV1 r R ∧ ∀ i, R (b' i) = p i).card := by
  obtain ⟨π, hπ⟩ := exists_perm_comp b b'
  refine card_bij (fun R _ => fun t => R (π.symm t)) (fun R hR => ?_)
    (fun R₁ _ R₂ _ h => ?_) (fun R' hR' => ?_)
  · obtain ⟨hV, hb⟩ := (mem_filter.mp hR).2
    refine mem_filter.mpr ⟨mem_univ _, fun ℓ => by rw [partSize_comp]; exact hV ℓ, fun i => ?_⟩
    simp only
    rw [← hπ i, Equiv.symm_apply_apply]
    exact hb i
  · funext t
    have := congrFun h (π t)
    simpa using this
  · obtain ⟨hV, hb⟩ := (mem_filter.mp hR').2
    refine ⟨fun u => R' (π u), mem_filter.mpr ⟨mem_univ _, fun ℓ => ?_, fun i => ?_⟩, ?_⟩
    · have := partSize_comp (fun u => R' (π u)) π ℓ
      simp only [Equiv.apply_symm_apply] at this
      rw [← this]
      exact hV ℓ
    · simp only
      rw [hπ i]
      exact hb i
    · funext t
      simp

/-- **Prescribed values on an injective tuple** (the symmetric count): the number of `R ∈ V_1`
with `R ∘ b = p`, times `(n)_m`, is the number of pairs `(R, b')` with `R ∈ V_1` and
`R ∘ b' = p`. -/
theorem card_v1_tuple_mul (r : ℕ → ℕ) {m : ℕ} (b : Fin m ↪ Fin n)
    (p : Fin m → Option (Label k)) :
    (univ.filter fun R : LSet n k => IsV1 r R ∧ ∀ i, R (b i) = p i).card * n.descFactorial m
      = ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r), tupleCount R p := by
  classical
  have hcard : Fintype.card (Fin m ↪ Fin n) = n.descFactorial m := by
    rw [Fintype.card_embedding_eq]; simp
  have h1 : ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r), tupleCount R p
      = ∑ b' : Fin m ↪ Fin n,
          (univ.filter fun R : LSet n k => IsV1 r R ∧ ∀ i, R (b' i) = p i).card := by
    simp only [tupleCount, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    rw [sum_filter]
    simp only [ite_and]
  rw [h1, sum_congr rfl (fun b' _ => card_v1_tuple_eq r b' b p), sum_const, card_univ, hcard,
    smul_eq_mul, mul_comm]

/-- The fibres of a labelled set partition the indices. -/
theorem fibre_none_add_sum (R : LSet n k) : fibre R none + ∑ ℓ, R.partSize ℓ = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
    (f := fun t => R t) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin, Fintype.sum_option] at h
  exact h.symm

theorem fibre_none_of_isV1 {r : ℕ → ℕ} {R : LSet n k} (hR : IsV1 r R) :
    fibre R none = n - totalSize k r := by
  have h := fibre_none_add_sum R
  rw [sum_congr rfl fun ℓ _ => hR ℓ] at h
  unfold totalSize
  omega

/-- **The avoid set** (the normalization `q`): `#avoid · (n)_k = #V_1 · (n − r)_k`. -/
theorem card_avoid_mul (r : ℕ → ℕ) (hk : k ≤ n) :
    (avoidSet n k r).card * n.descFactorial k
      = (univ.filter (IsV1 (n := n) (k := k) r)).card * (n - totalSize k r).descFactorial k := by
  have h := card_v1_tuple_mul r (Fin.castLEEmb hk) (fun _ => (none : Option (Label k)))
  have hset : (univ.filter fun R : LSet n k =>
      IsV1 r R ∧ ∀ i : Fin k, R (Fin.castLEEmb hk i) = none) = avoidSet n k r := by
    ext R
    simp only [avoidSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hV, h⟩
      refine ⟨hV, fun t ht => ?_⟩
      have := h ⟨t.val, ht⟩
      rwa [show (Fin.castLEEmb hk ⟨t.val, ht⟩ : Fin n) = t from Fin.ext rfl] at this
    · rintro ⟨hV, h⟩
      exact ⟨hV, fun i => h _ (by simp)⟩
  rw [hset] at h
  rw [h, sum_congr rfl (fun R hR => by
    rw [tupleCount_none, fibre_none_of_isV1 (mem_filter.mp hR).2]), sum_const, smul_eq_mul]

/-- **Prescribed labels on an injective tuple**: `#{R ∈ V_1 : R ∘ τ = ℓ} · (n)_m = #V_1 ∏ r`. -/
theorem card_v1_labels_mul (r : ℕ → ℕ) {m : ℕ} (τ : Fin m ↪ Fin n) (ℓ : Fin m → Label k)
    (hℓ : Function.Injective ℓ) :
    (univ.filter fun R : LSet n k => IsV1 r R ∧ ∀ i, R (τ i) = some (ℓ i)).card
        * n.descFactorial m
      = (univ.filter (IsV1 (n := n) (k := k) r)).card * ∏ i, r (ℓ i).level := by
  rw [card_v1_tuple_mul r τ (fun i => some (ℓ i)), sum_congr rfl (fun R hR => by
    have hV : IsV1 r R := (mem_filter.mp hR).2
    exact (tupleCount_of_injective R (fun i => some (ℓ i))
      ((Option.some_injective _).comp hℓ)).trans
      (prod_congr rfl fun i _ => hV (ℓ i))), sum_const, smul_eq_mul]

/-! ## The stage-II count -/

/-- The pattern of the stage-II count for `s = m + 1`: an unloaded index, then the key labels of
levels `1, …, m`. -/
def keyPattern (Dt : Fin k → Finset (Fin k)) (m : ℕ) : Fin (m + 1) → Option (Label k) :=
  Fin.cons none fun i : Fin m => keyLabel Dt (i.val + 1)

theorem keyPattern_succ_isSome {m : ℕ} (hm : m + 1 ≤ k) {Dt : Fin k → Finset (Fin k)}
    (hD : IsDTuple k (m + 1) Dt) (i : Fin m) :
    ∃ κ, keyLabel Dt (i.val + 1) = some κ ∧ κ.level = i.val + 1 := by
  have hv : PrefixValid k m Dt := hD.prefixValid
  have hi := i.isLt
  obtain ⟨κ, hκ, -⟩ := keyLabel_of_prefixValid (i := i.val + 1) hv (by omega) (by omega) (by omega)
  exact ⟨κ, hκ, keyLabel_level hκ⟩

theorem keyPattern_injective {m : ℕ} (hm : m + 1 ≤ k) {Dt : Fin k → Finset (Fin k)}
    (hD : IsDTuple k (m + 1) Dt) : Function.Injective (keyPattern Dt m) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j =>
      obtain ⟨κ, hκ, -⟩ := keyPattern_succ_isSome hm hD j
      simp [keyPattern, hκ] at hab
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      obtain ⟨κ, hκ, -⟩ := keyPattern_succ_isSome hm hD i
      simp [keyPattern, hκ] at hab
    | succ j =>
      obtain ⟨κ, hκ, hl⟩ := keyPattern_succ_isSome hm hD i
      obtain ⟨κ', hκ', hl'⟩ := keyPattern_succ_isSome hm hD j
      simp only [keyPattern, Fin.cons_succ, hκ, hκ', Option.some.injEq] at hab
      subst hab
      congr 1
      exact Fin.ext (by omega)

theorem exists_keyPattern_iff {m : ℕ} {Dt : Fin k → Finset (Fin k)} (ℓ : Label k) :
    (∃ i, keyPattern Dt m i = some ℓ) ↔ IsKeyLabel (m + 1) Dt ℓ := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => simp [keyPattern] at hi
    | succ j =>
      simp only [keyPattern, Fin.cons_succ] at hi
      exact ⟨j.val + 1, by omega, by omega, hi⟩
  · rintro ⟨i, h1, h2, hi⟩
    refine ⟨Fin.succ ⟨i - 1, by omega⟩, ?_⟩
    simp only [keyPattern, Fin.cons_succ]
    rw [show i - 1 + 1 = i by omega]
    exact hi

/-- For an injective pattern, the number of entries equal to `v` is `0` or `1`. -/
theorem card_filter_eq_of_injective {m : ℕ} {p : Fin m → Option (Label k)}
    (hp : Function.Injective p) (v : Option (Label k)) :
    (univ.filter fun i => p i = v).card = if ∃ i, p i = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    rw [card_eq_one]
    refine ⟨i₀, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hi => hp (hi.trans hi₀.symm), fun hi => hi ▸ hi₀⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i _ hi => h ⟨i, hi⟩

/-- **Reloading**: a vertex `R ∈ V_1` unloaded on an injective tuple `b` comes from the vertex
`S ∈ V_s(D_1, …, D_m)` that loads `b` with the stage-II pattern (an unloaded index, then one
element in each key part); unloading `b` from `S` gives `R` back. -/
theorem exists_reload {r : ℕ → ℕ} {m : ℕ} (hm : m + 1 ≤ k) {Dt : Fin k → Finset (Fin k)}
    (hD : IsDTuple k (m + 1) Dt) {R : LSet n k} (hR : IsV1 r R) (b : Fin (m + 1) ↪ Fin n)
    (hN : ∀ i, R (b i) = none) :
    ∃ S : LSet n k, IsVs r (m + 1) Dt S ∧ (∀ i, S (b i) = keyPattern Dt m i) ∧
      (fun t => if t ∈ Set.range b then none else S t) = R := by
  classical
  let p := keyPattern Dt m
  let S : LSet n k := fun t => if h : t ∈ Set.range b then p h.choose else R t
  have onTuple : ∀ i, S (b i) = p i := by
    intro i
    have hi : b i ∈ Set.range b := ⟨i, rfl⟩
    simp only [S, dite_eq_left hi]
    exact congrArg p (b.injective hi.choose_spec)
  have offTuple : ∀ t, t ∉ Set.range b → S t = R t := fun t ht => by
    simp only [S, dite_eq_right ht]
  refine ⟨S, fun ℓ => ?_, onTuple, ?_⟩
  · have hparts : (univ.filter fun t => S t = some ℓ)
        = (univ.filter fun t => R t = some ℓ) ∪ (univ.filter fun i => p i = some ℓ).map b := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
      by_cases ht : t ∈ Set.range b
      · obtain ⟨i, rfl⟩ := ht
        rw [onTuple, hN]
        constructor
        · exact fun h => Or.inr ⟨i, h, rfl⟩
        · rintro (h | ⟨j, hj, he⟩)
          · cases h
          · simpa only [b.injective he] using hj
      · rw [offTuple t ht]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨j, _, hj⟩ => (ht ⟨j, hj⟩).elim⟩
    have hdis : Disjoint (univ.filter fun t => R t = some ℓ)
        ((univ.filter fun i => p i = some ℓ).map b) := by
      refine disjoint_left.mpr fun t hold he => ?_
      obtain ⟨i, _, rfl⟩ := mem_map.mp he
      have heq := (mem_filter.mp hold).2
      rw [hN i] at heq
      cases heq
    change (univ.filter fun t => S t = some ℓ).card = _
    rw [hparts, card_union_of_disjoint hdis, card_map,
      card_filter_eq_of_injective (keyPattern_injective hm hD)]
    simp only [exists_keyPattern_iff]
    rw [← hR ℓ]
    rfl
  · funext t
    by_cases ht : t ∈ Set.range b
    · obtain ⟨i, rfl⟩ := ht
      rw [ite_eq_left (show b i ∈ Set.range b from ⟨i, rfl⟩), hN]
    · rw [ite_eq_right ht, offTuple t ht]

/-- **The stage-II count** [plan (C3)]: for a `D`-tuple of stage `s = m + 1 ≤ k`, the pairs
`(S, j)` with `S ∈ V_s(D_1, …, D_m)` and `j` unloaded, times `∏_{i ≤ m} (r_i + 1)`, are exactly
`#V_1 · (n − r)_s`. Each such `S` with a choice of one element in each key part is unloaded there
into a vertex of `V_1` unloaded on an injective tuple; this is a bijection (`exists_reload`). -/
theorem sum_vs_fibre_none_mul (r : ℕ → ℕ) {m : ℕ} (hm : m + 1 ≤ k) {Dt : Fin k → Finset (Fin k)}
    (hD : IsDTuple k (m + 1) Dt) :
    (∑ S ∈ univ.filter (IsVs (n := n) (k := k) r (m + 1) Dt), fibre S none)
        * ∏ i : Fin m, (r (i.val + 1) + 1)
      = (univ.filter (IsV1 (n := n) (k := k) r)).card
        * (n - totalSize k r).descFactorial (m + 1) := by
  classical
  set pat := keyPattern Dt m with hpat
  have hinj := keyPattern_injective hm hD
  -- Left side: pairs `(S, e)` with `S ∈ V_s` and `S ∘ e = pat`.
  have hL : (∑ S ∈ univ.filter (IsVs (n := n) (k := k) r (m + 1) Dt), fibre S none)
        * ∏ i : Fin m, (r (i.val + 1) + 1)
      = ∑ S ∈ univ.filter (IsVs (n := n) (k := k) r (m + 1) Dt), tupleCount S pat := by
    rw [sum_mul]
    refine sum_congr rfl fun S hS => ?_
    have hV := (mem_filter.mp hS).2
    rw [tupleCount_of_injective S pat hinj, Fin.prod_univ_succ]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨κ, hκ, hl⟩ := keyPattern_succ_isSome hm hD i
    have hkey : IsKeyLabel (m + 1) Dt κ := ⟨i.val + 1, by omega, by omega, hκ⟩
    simp only [pat, keyPattern, Fin.cons_succ, hκ]
    change r (i.val + 1) + 1 = S.partSize κ
    rw [hV κ, ite_eq_left hkey, hl]
  -- Right side: pairs `(R, e)` with `R ∈ V_1` and `R ∘ e` unloaded.
  have hR : (univ.filter (IsV1 (n := n) (k := k) r)).card
        * (n - totalSize k r).descFactorial (m + 1)
      = ∑ R ∈ univ.filter (IsV1 (n := n) (k := k) r),
          tupleCount R (fun _ : Fin (m + 1) => (none : Option (Label k))) := by
    rw [sum_congr rfl (fun R hR => by
      rw [tupleCount_none, fibre_none_of_isV1 (mem_filter.mp hR).2]), sum_const, smul_eq_mul]
  have hsum : ∀ (A : Finset (LSet n k)) (p : Fin (m + 1) → Option (Label k)),
      ∑ S ∈ A, tupleCount S p
        = ((A ×ˢ (univ : Finset (Fin (m + 1) ↪ Fin n))).filter
            fun x => ∀ i, x.1 (x.2 i) = p i).card := by
    intro A p
    rw [card_filter, sum_product]
    simp only [tupleCount, card_filter]
  rw [hL, hR, hsum, hsum]
  -- Unload the tuple.
  let unload : LSet n k × (Fin (m + 1) ↪ Fin n) → LSet n k × (Fin (m + 1) ↪ Fin n) :=
    fun x => (fun t => if t ∈ Set.range x.2 then none else x.1 t, x.2)
  refine card_bij (fun x _ => unload x) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun y hy => ?_)
  · obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    have hVs := (mem_filter.mp (mem_product.mp hx1).1).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun ℓ => ?_⟩,
      mem_univ _⟩, fun i => ?_⟩
    · change (univ.filter fun t => (if t ∈ Set.range x.2 then none else x.1 t) = some ℓ).card
        = r ℓ.level
      have hfilt : (univ.filter fun t =>
          (if t ∈ Set.range x.2 then none else x.1 t) = some ℓ)
          = univ.filter fun t => t ∉ Set.range x.2 ∧ x.1 t = some ℓ := by
        ext t
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with ht <;> simp [ht]
      rw [hfilt, card_fibre_compl_range x.1 (some ℓ) pat x.2 hx2, card_filter_eq_of_injective hinj]
      simp only [exists_keyPattern_iff]
      change x.1.partSize ℓ - _ = _
      rw [hVs ℓ]
      split_ifs <;> omega
    · simp [unload]
  · have h2 : x.2 = y.2 := by have := congrArg Prod.snd hxy; exact this
    have h1 := congrArg Prod.fst hxy
    have hx2 := (mem_filter.mp hx).2
    have hy2 := (mem_filter.mp hy).2
    refine Prod.ext (funext fun t => ?_) h2
    by_cases ht : t ∈ Set.range x.2
    · obtain ⟨i, rfl⟩ := ht
      rw [hx2 i]
      have := hy2 i
      rw [← h2] at this
      exact this.symm
    · have := congrFun h1 t
      have ht' : t ∉ Set.range y.2 := h2 ▸ ht
      simp only [unload, ht, ht', ite_false] at this
      exact this
  · obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    have hV := (mem_filter.mp (mem_product.mp hy1).1).2
    obtain ⟨S, hS, hSb, hSR⟩ := exists_reload hm hD hV y.2 hy2
    refine ⟨(S, y.2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hS⟩,
      mem_univ _⟩, hSb⟩, ?_⟩
    exact Prod.ext hSR rfl

end QuantumQueryProblems.KDistinctness.Upper
