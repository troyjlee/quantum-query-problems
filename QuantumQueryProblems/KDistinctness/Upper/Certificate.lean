import QuantumQueryProblems.KDistinctness.Upper.Construction
import QuantumQueryProblems.KDistinctness.Upper.Shown

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the certificate, key labels and inserted vertices

Facts about the data of `Construction.lean` used in the feasibility proof.

* `exists_certSeq`: for a positive `KBounded k` input, `M(x) = cert k x` is the set of all copies
  of one value `v`, of size `k`, enumerated without repetition by `a 1, …, a k`
  (`certElem k x i = some (a i)`).
* `PrefixValid k m Dt`: the first `m` sets of a `D`-tuple are valid. The key labels
  `keyLabel Dt i`, `1 ≤ i ≤ m`, are then labels (`keyLabel_of_prefixValid`); consecutive key labels
  read from each other (`keyLabel_readsFrom`), and `readsFrom_keyLabel_iff` describes the labels
  reading from a key label.
* `insertCert_apply_of_ne`, `insertCert_apply_a`: `R[D_1←a_1, …, D_m←a_m]` is `R` away from
  `a_1, …, a_m` and the key label `keyLabel Dt i` at `a_i`.
* `isVs_insertCert`: for `R` consistent with `x` and a `D`-tuple for stage `s`, the vertex
  `R[D_1←a_1, …, D_{s−1}←a_{s−1}]` is in `V_s(D_1, …, D_{s−1})` and does not load `a_s`.
* `a_mem_shown`: if an input has the same value at `a_1, …, a_m`, these elements all show on
  `R[D_1←a_1, …, D_m←a_m]` (each reads the previous one).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-! ## The certificate -/

/-- **The certificate sequence** of a positive `KBounded k` input (`k ≥ 1`): the certificate is
the set of all copies of a value `v`; it has `k` elements `a 1, …, a k`, without repetition. -/
theorem exists_certSeq (hk : 1 ≤ k) {x : Fin n → σ} (hx : KBounded k x)
    (hxp : kdFun k x = true) :
    ∃ (v : σ) (a : ℕ → Fin n),
      (∀ t, t ∈ cert k x ↔ x t = v) ∧
      (∀ i t, certElem k x i = some t ↔ 1 ≤ i ∧ i ≤ k ∧ a i = t) ∧
      (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i = a j → i = j) ∧
      (∀ t, x t = v ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = t) := by
  obtain ⟨i0, hi0⟩ := (kdFun_eq_true_iff_of_kBounded hk hx).mp hxp
  set P := univ.filter (fun i => (univ.filter (fun j => x j = x i)).card = k) with hP
  have hPne : P.Nonempty := ⟨i0, by simp [P, hi0]⟩
  have hcert : cert k x = univ.filter (fun j => x j = x (P.min' hPne)) := by
    simp only [cert]
    rw [dite_eq_left hPne]
  set v := x (P.min' hPne)
  have hmemc : ∀ t, t ∈ cert k x ↔ x t = v := by intro t; rw [hcert]; simp
  have hcard : (cert k x).card = k := by
    rw [hcert]
    have := P.min'_mem hPne
    simp only [P, mem_filter] at this
    exact this.2
  set L := (cert k x).sort (· ≤ ·) with hLdef
  have hlen : L.length = k := by rw [hLdef, Finset.length_sort]; exact hcard
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hmemL : ∀ t, t ∈ L ↔ t ∈ cert k x := fun t => Finset.mem_sort _
  have hL0 : 0 < L.length := by omega
  let a : ℕ → Fin n := fun i => L.getD (i - 1) (L[0]'hL0)
  have ha : ∀ i (h : i - 1 < L.length), a i = L[i - 1] := fun i h => by
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have hce : ∀ i, certElem k x (i + 1) = L[i]? := fun i => rfl
  refine ⟨v, a, hmemc, ?_, ?_, ?_⟩
  · intro i t
    cases i with
    | zero => simp [certElem]
    | succ i =>
      rw [hce, List.getElem?_eq_some_iff]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨by omega, by omega, ha (i + 1) (by simpa using h)⟩
      · rintro ⟨-, h2, rfl⟩
        exact ⟨by omega, (ha (i + 1) (by simp; omega)).symm⟩
  · intro i j hi1 hik hj1 hjk hij
    rw [ha i (by omega), ha j (by omega)] at hij
    have := (hnd.getElem_inj_iff).mp hij
    omega
  · intro t
    rw [← hmemc, ← hmemL, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i + 1, by omega, by omega, by rw [ha (i + 1) (by simpa using hi)]; rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      exact ⟨i - 1, by omega, (ha i (by omega)).symm⟩

/-! ## Key labels -/

/-- The first `m` sets of a `D`-tuple are valid: `D_{i+1}` (stored at `i`) is nonempty and inside
`[k − i − 1]`, for `i < m`. -/
def PrefixValid (k m : ℕ) (Dt : Fin k → Finset (Fin k)) : Prop :=
  ∀ i : Fin k, i.val < m → (Dt i).Nonempty ∧ ∀ d ∈ Dt i, d.val + i.val + 1 < k

theorem IsDTuple.prefixValid {s : ℕ} {Dt : Fin k → Finset (Fin k)} (h : IsDTuple k s Dt) :
    PrefixValid k (s - 1) Dt := fun i hi => (h i).1 (by omega)

theorem PrefixValid.mono {m m' : ℕ} {Dt : Fin k → Finset (Fin k)} (h : PrefixValid k m Dt)
    (hm : m' ≤ m) : PrefixValid k m' Dt := fun i hi => h i (by omega)

theorem muF_mem {D : Finset (Fin k)} (h : D.Nonempty) (d₀ : Fin k) : muF D d₀ ∈ D := by
  unfold muF
  rw [dite_eq_left h]
  exact min'_mem _ _

/-- The raw data of the key label `(i; μ(D_1), …, μ(D_{i−1}); D_i)`. -/
def rawKey (Dt : Fin k → Finset (Fin k)) (i : ℕ) (h : i < k) : RawLabel k :=
  { level := ⟨i, h⟩
    pre := fun j => if j.val + 1 < i then muF (Dt j) j else ⟨0, by omega⟩
    D := Dt ⟨i - 1, by omega⟩ }

theorem keyLabel_eq_some_iff {Dt : Fin k → Finset (Fin k)} {i : ℕ} {ℓ : Label k} :
    keyLabel Dt i = some ℓ ↔ ∃ h : i < k, ℓ.1 = rawKey Dt i h := by
  unfold keyLabel
  by_cases h : i < k
  · rw [dite_eq_left h]
    change (if hv : (rawKey Dt i h).IsLabel then some ⟨rawKey Dt i h, hv⟩ else none) = some ℓ ↔ _
    constructor
    · intro he
      split_ifs at he with hv
      exact ⟨h, by rw [← Option.some.inj he]⟩
    · rintro ⟨_, hℓ⟩
      have hv : (rawKey Dt i h).IsLabel := hℓ ▸ ℓ.2
      rw [dite_eq_left hv]
      exact congrArg some (Subtype.ext hℓ.symm)
  · rw [dite_eq_right h]
    simp [h]

theorem keyLabel_level {Dt : Fin k → Finset (Fin k)} {i : ℕ} {ℓ : Label k}
    (h : keyLabel Dt i = some ℓ) : ℓ.level = i := by
  obtain ⟨hi, hℓ⟩ := keyLabel_eq_some_iff.mp h
  simp only [Label.level, hℓ, rawKey]

/-- The key label at level `i` depends only on `D_1, …, D_i`. -/
theorem keyLabel_congr {Dt Dt' : Fin k → Finset (Fin k)} {i : ℕ} (hi : 1 ≤ i)
    (h : ∀ j : Fin k, j.val < i → Dt j = Dt' j) : keyLabel Dt i = keyLabel Dt' i := by
  have hraw : ∀ hik : i < k, rawKey Dt i hik = rawKey Dt' i hik := fun hik => by
    simp only [rawKey, RawLabel.mk.injEq, true_and]
    refine ⟨funext fun j => ?_, h _ (by simp; omega)⟩
    split_ifs with hj
    · rw [h j (by omega)]
    · rfl
  apply Option.ext
  intro ℓ
  rw [keyLabel_eq_some_iff, keyLabel_eq_some_iff]
  constructor
  · rintro ⟨hik, hℓ⟩; exact ⟨hik, hℓ.trans (hraw hik)⟩
  · rintro ⟨hik, hℓ⟩; exact ⟨hik, hℓ.trans (hraw hik).symm⟩

theorem rawKey_isLabel {Dt : Fin k → Finset (Fin k)} {i : ℕ} (h : i < k) (h1 : 1 ≤ i)
    (hv : PrefixValid k i Dt) : (rawKey Dt i h).IsLabel := by
  have hlast := hv ⟨i - 1, by omega⟩ (by simp only; omega)
  refine ⟨h1, fun j hj => ?_, fun j hj => ?_, hlast.1, fun d hd => ?_⟩
  · have hj' : j.val + 1 < i := hj
    simp only [rawKey, ite_eq_left hj']
    have := (hv j (by omega)).2 _ (muF_mem (hv j (by omega)).1 j)
    omega
  · have hj' : ¬ (j.val + 1 < i) := by have : i ≤ j.val + 1 := hj; omega
    simp only [rawKey, ite_eq_right hj']
  · have := hlast.2 d hd
    have hdl : (rawKey Dt i h).level.val = i := rfl
    rw [hdl]
    simp only at this
    omega

/-- Under `PrefixValid`, the key labels of levels `1, …, m` exist. -/
theorem keyLabel_of_prefixValid {Dt : Fin k → Finset (Fin k)} {m i : ℕ} (hv : PrefixValid k m Dt)
    (h1 : 1 ≤ i) (him : i ≤ m) (hik : i < k) :
    ∃ ℓ, keyLabel Dt i = some ℓ ∧ ℓ.1 = rawKey Dt i hik :=
  ⟨⟨rawKey Dt i hik, rawKey_isLabel hik h1 (hv.mono him)⟩,
    keyLabel_eq_some_iff.mpr ⟨hik, rfl⟩, rfl⟩

/-- The key label of level `i + 1` reads from the key label of level `i`. -/
theorem keyLabel_readsFrom {Dt : Fin k → Finset (Fin k)} {i : ℕ} (h1 : 1 ≤ i)
    (hv : PrefixValid k (i + 1) Dt) {κ κ' : Label k} (hκ : keyLabel Dt (i + 1) = some κ)
    (hκ' : keyLabel Dt i = some κ') : κ.ReadsFrom κ' := by
  obtain ⟨hik, hr⟩ := keyLabel_eq_some_iff.mp hκ
  obtain ⟨hik', hr'⟩ := keyLabel_eq_some_iff.mp hκ'
  have hl : κ.level = i + 1 := keyLabel_level hκ
  have hl' : κ'.level = i := keyLabel_level hκ'
  refine ⟨by omega, fun j hj => ?_, ⟨by omega, ?_⟩⟩
  · rw [hl'] at hj
    rw [hr, hr']
    simp only [rawKey, ite_eq_left hj, ite_eq_left (show j.val + 1 < i + 1 by omega)]
  · have hne := (hv ⟨i - 1, by omega⟩ (by simp only; omega)).1
    simp only [hl', hr, hr', rawKey]
    rw [ite_eq_left (show i - 1 + 1 < i + 1 by omega)]
    exact muF_mem hne _

/-- The labels reading from the key label of level `ℓ + 1`: level `ℓ + 2`, prefix
`μ(D_1), …, μ(D_ℓ)`, and next entry in `D_{ℓ+1}`. -/
theorem readsFrom_keyLabel_iff {Dt : Fin k → Finset (Fin k)} {l : ℕ} {κ : Label k}
    (hκ : keyLabel Dt (l + 1) = some κ) (lam : Label k) :
    lam.ReadsFrom κ ↔ lam.level = l + 2 ∧ (∀ j : Fin k, j.val < l → lam.1.pre j = muF (Dt j) j) ∧
      ∃ h : l < k, lam.1.pre ⟨l, h⟩ ∈ Dt ⟨l, h⟩ := by
  obtain ⟨hik, hr⟩ := keyLabel_eq_some_iff.mp hκ
  have hl : κ.level = l + 1 := keyLabel_level hκ
  unfold Label.ReadsFrom
  rw [hl, hr]
  simp only [rawKey, Nat.add_sub_cancel]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, fun j hj => ?_, h3, h4⟩
    have := h2 j (by omega)
    rw [ite_eq_left (show j.val + 1 < l + 1 by omega)] at this
    exact this.symm
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, fun j hj => ?_, h3, h4⟩
    rw [ite_eq_left hj]
    exact (h2 j (by omega)).symm

/-! ## Inserted vertices -/

section Insert

variable {x : Fin n → σ} {a : ℕ → Fin n}
  (ha : ∀ i t, certElem k x i = some t ↔ 1 ≤ i ∧ i ≤ k ∧ a i = t)
  (hinj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i = a j → i = j)
  {Dt : Fin k → Finset (Fin k)} {R : LSet n k}

include ha in
theorem insertCert_succ {m : ℕ} (hm : m + 1 ≤ k) :
    insertCert k x Dt (m + 1) R
      = Function.update (insertCert k x Dt m R) (a (m + 1)) (keyLabel Dt (m + 1)) := by
  have : certElem k x (m + 1) = some (a (m + 1)) := (ha _ _).mpr ⟨by omega, hm, rfl⟩
  simp only [insertCert, this]

include ha in
theorem insertCert_apply_of_ne {m : ℕ} (hm : m ≤ k) {t : Fin n}
    (ht : ∀ i, 1 ≤ i → i ≤ m → a i ≠ t) : insertCert k x Dt m R t = R t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [insertCert_succ ha hm, Function.update_of_ne (Ne.symm (ht (m + 1) (by omega) le_rfl)),
      ih (by omega) (fun i h1 h2 => ht i h1 (by omega))]

include ha hinj in
theorem insertCert_apply_a {m : ℕ} (hm : m ≤ k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    insertCert k x Dt m R (a i) = keyLabel Dt i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [insertCert_succ ha hm]
    by_cases hi : i = m + 1
    · subst hi; exact Function.update_self _ _ _
    · rw [Function.update_of_ne (fun h => hi (hinj _ _ h1 (by omega) (by omega) hm h)),
        ih (by omega) (by omega)]

include ha hinj in
/-- `a_i` with `i > m` is not loaded by the insertions up to `m`. -/
theorem insertCert_apply_a_of_lt {m : ℕ} (hm : m ≤ k) {i : ℕ} (h1 : m < i) (h2 : i ≤ k) :
    insertCert k x Dt m R (a i) = R (a i) :=
  insertCert_apply_of_ne ha hm fun j hj1 hj2 he => by
    have := hinj j i hj1 (by omega) (by omega) h2 he
    omega

include ha in
theorem sub_insertCert (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none) {m : ℕ} (hm : m ≤ k) :
    R.Sub (insertCert k x Dt m R) := by
  intro t ℓ ht
  rw [insertCert_apply_of_ne ha hm fun i h1 h2 he => by
    rw [← he, hR i h1 (by omega)] at ht; exact absurd ht (by simp)]
  exact ht

include ha hinj in
theorem insertCert_sub_succ (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none) {m : ℕ}
    (hm : m + 1 ≤ k) : (insertCert k x Dt m R).Sub (insertCert k x Dt (m + 1) R) := by
  rw [insertCert_succ ha hm]
  apply sub_update
  rw [insertCert_apply_a_of_lt ha hinj (by omega) (by omega) hm, hR _ (by omega) hm]

include ha in
/-- The inserted vertex depends only on the first `m` sets of the `D`-tuple. -/
theorem insertCert_congr {Dt' : Fin k → Finset (Fin k)} {m : ℕ} (hm : m ≤ k)
    (h : ∀ j : Fin k, j.val < m → Dt j = Dt' j) :
    insertCert k x Dt m R = insertCert k x Dt' m R := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [insertCert_succ ha hm, insertCert_succ ha hm, ih (by omega) fun j hj => h j (by omega),
      keyLabel_congr (by omega) fun j hj => h j hj]

include ha hinj in
/-- **The stage-II vertex of a consistent `R`**: `R[D_1←a_1, …, D_{s−1}←a_{s−1}]` is in
`V_s(D_1, …, D_{s−1})`. -/
theorem isVs_insertCert {r : ℕ → ℕ} (hR1 : IsV1 r R)
    (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    IsVs r s Dt (insertCert k x Dt (s - 1) R) := by
  intro ℓ
  have hmem : ∀ t, insertCert k x Dt (s - 1) R t = some ℓ ↔
      R t = some ℓ ∨ (IsKeyLabel s Dt ℓ ∧ t = a ℓ.level) := by
    intro t
    by_cases hA : ∃ i, 1 ≤ i ∧ i ≤ s - 1 ∧ a i = t
    · obtain ⟨i, h1, h2, rfl⟩ := hA
      rw [insertCert_apply_a ha hinj (by omega) h1 h2, hR i h1 (by omega)]
      constructor
      · intro hk
        exact Or.inr ⟨⟨i, h1, by omega, hk⟩, by rw [keyLabel_level hk]⟩
      · rintro (h | ⟨⟨j, hj1, hj2, hk⟩, he⟩)
        · exact absurd h (by simp)
        · rw [keyLabel_level hk] at he
          rw [hinj i j h1 (by omega) hj1 (by omega) he]
          exact hk
    · push Not at hA
      rw [insertCert_apply_of_ne ha (by omega) hA]
      constructor
      · exact Or.inl
      · rintro (h | ⟨⟨j, hj1, hj2, hk⟩, he⟩)
        · exact h
        · rw [keyLabel_level hk] at he
          exact absurd he.symm (hA j hj1 (by omega))
  unfold LSet.partSize
  rw [show univ.filter (fun t => insertCert k x Dt (s - 1) R t = some ℓ)
      = univ.filter (fun t => R t = some ℓ) ∪
        univ.filter (fun t => IsKeyLabel s Dt ℓ ∧ t = a ℓ.level) from by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_union, hmem]]
  rw [card_union_of_disjoint]
  · have h1 := hR1 ℓ
    unfold LSet.partSize at h1
    rw [h1]
    congr 1
    split_ifs with hK
    · obtain ⟨i, h1, h2, hk⟩ := hK
      rw [card_eq_one]
      have hK : IsKeyLabel s Dt ℓ := ⟨i, h1, h2, hk⟩
      exact ⟨a ℓ.level, by ext t; simp [hK]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro t _ h
      exact hK h.1
  · rw [disjoint_filter]
    rintro t - h ⟨⟨i, h1, h2, hk⟩, rfl⟩
    rw [keyLabel_level hk, hR i h1 (by omega)] at h
    exact absurd h (by simp)

include ha hinj in
/-- `a_s` is not loaded in `R[D_1←a_1, …, D_{s−1}←a_{s−1}]`. -/
theorem insertCert_a_eq_none (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none) {s : ℕ} (hs1 : 1 ≤ s)
    (hsk : s ≤ k) : insertCert k x Dt (s - 1) R (a s) = none := by
  rw [insertCert_apply_a_of_lt ha hinj (by omega) (by omega) hsk, hR s hs1 hsk]

include ha hinj in
/-- **The certificate shows**: if `z` has the same value at `a_1, …, a_m`, all of them show on
`R[D_1←a_1, …, D_m←a_m]`. -/
theorem a_mem_shown {m : ℕ} (hmk : m < k) (hv : PrefixValid k m Dt) {z : Fin n → σ}
    (hz : ∀ i, 1 ≤ i → i ≤ m → z (a i) = z (a 1)) :
    ∀ i, 1 ≤ i → i ≤ m → a i ∈ shown z (insertCert k x Dt m R) := by
  intro i h1
  induction i, h1 using Nat.le_induction with
  | base =>
    intro h2
    obtain ⟨κ, hκ, -⟩ := keyLabel_of_prefixValid hv le_rfl h2 (by omega)
    exact mem_shown_of_level_one
      (by rw [insertCert_apply_a ha hinj (by omega) le_rfl h2]; exact hκ) (keyLabel_level hκ)
  | succ i h1 ih =>
    intro h2
    obtain ⟨κ, hκ, -⟩ := keyLabel_of_prefixValid hv (by omega) h2 (by omega)
    obtain ⟨κ', hκ', -⟩ := keyLabel_of_prefixValid hv h1 (by omega) (by omega)
    have hS : insertCert k x Dt m R (a (i + 1)) = some κ := by
      rw [insertCert_apply_a ha hinj (by omega) (by omega) h2]; exact hκ
    have hS' : insertCert k x Dt m R (a i) = some κ' := by
      rw [insertCert_apply_a ha hinj (by omega) h1 (by omega)]; exact hκ'
    rw [mem_shown_iff]
    refine ⟨κ, hS, Or.inr ⟨a i, ih (by omega), κ', hS',
      keyLabel_readsFrom h1 (hv.mono h2) hκ hκ', ?_⟩⟩
    rw [hz i h1 (by omega), hz (i + 1) (by omega) h2]

end Insert

end QuantumQueryProblems.KDistinctness.Upper
