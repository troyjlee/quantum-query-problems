import QuantumQueryProblems.KDistinctness.Upper.Certificate
import Mathlib.Data.Nat.Choose.Sum

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the fault lemma and Lemma 9

[Bel12, Section 6, Lemma 9]; formalization plan, (F6) and (F7).

Fix a positive `KBounded k` input `x` with certificate value `v` and certificate sequence
`a 1, …, a k`, a negative input `y`, a vertex `R ∈ V_1` consistent with `x`, and a stage `s` with
`y (a i) = x (a i) = v` for `i < s`. Write `R_l = R[D_1←a_1, …, D_l←a_l]`.

* `agree_succ_iff` (**the fault lemma**): if `x` and `y` agree on `R_l` with `l + 1 < s`, they
  agree on `R_{l+1}` iff no element `b` of a part reading from the key label of level `l + 1` is a
  **fault**, `y b = v`. Loading `a_{l+1}` exposes a fault at once; otherwise nothing changes,
  because the only new shown value is `v` and `x` has no copy of `v` in `R` (the certificate is
  all copies of `v`), so no cascade needs a separate case.
* `exists_fault_iff`, `goodIdx`: in terms of the next set `D_{l+1}`, there is a fault iff
  `D_{l+1} ⊄ I`, where `I = goodIdx` is the set of entries `i` such that no level-`(l + 2)` part
  with prefix `μ(D_1), …, μ(D_l), i` contains a fault. `I` depends only on `D_1, …, D_l`. When
  `l + 2 > k − 1` there are no such parts and `I = [k − l − 1]`.
* `goodIdx_nonempty`: `I ≠ ∅`, because `y` has fewer than `k` copies of `v`, of which
  `a_1, …, a_{s−1}` are not in `R`, so there are at most `k − s < k − l − 1` faults.
* `block_sum` (**Lemma 9**, by downward induction on `l`): the signed sum over the `D`-tuples for
  stage `s` extending `D_1, …, D_l` of `[x, y agree on R_{s−1}]·(−1)^{s+1+Σ|D_i|}` is
  `(−1)^{l+Σ_{i≤l}|D_i|}` if `x` and `y` agree on `R_l`, and `0` otherwise. The step uses
  `∑_{∅≠D⊆I} (−1)^{|D|} = −1` for `I ≠ ∅` (`sum_validSets_subset`).
* `stageII_block`: at `l = 0`, if `x` and `y` agree on `R`, the stage-II.`s` blocks sum to `1`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- The entries `i` of `[k − l − 1]` (`0`-based: `i + l + 1 < k`), the range of `D_{l+1}`. -/
def rangeIdx (k l : ℕ) : Finset (Fin k) := univ.filter fun i => i.val + l + 1 < k

/-- The valid sets `D_{l+1}`: nonempty subsets of `rangeIdx k l`. -/
def validSets (k l : ℕ) : Finset (Finset (Fin k)) := (rangeIdx k l).powerset.filter Finset.Nonempty

/-- The entries `i` such that some element `b` of `S` in a level-`(l + 2)` part with prefix
`μ(D_1), …, μ(D_l), i` is a fault (`y b = v`). -/
def faultIdx (y : Fin n → σ) (v : σ) (S : LSet n k) (Dt : Fin k → Finset (Fin k)) (l : ℕ) :
    Finset (Fin k) :=
  univ.filter fun i => ∃ b lam, S b = some lam ∧ lam.level = l + 2 ∧
    (∀ j : Fin k, j.val < l → lam.1.pre j = muF (Dt j) j) ∧
    (∃ j : Fin k, j.val = l ∧ lam.1.pre j = i) ∧ y b = v

/-- The set `I` of the fault lemma: the entries of `[k − l − 1]` without faults. -/
def goodIdx (y : Fin n → σ) (v : σ) (S : LSet n k) (Dt : Fin k → Finset (Fin k)) (l : ℕ) :
    Finset (Fin k) :=
  rangeIdx k l \ faultIdx y v S Dt l

/-- The `D`-tuples for stage `s` whose first `l` sets are those of `Dt`. -/
def extSet (k s l : ℕ) (Dt : Fin k → Finset (Fin k)) : Finset (Fin k → Finset (Fin k)) :=
  univ.filter fun Dt' => IsDTuple k s Dt' ∧ ∀ i : Fin k, i.val < l → Dt' i = Dt i

theorem card_rangeIdx (k l : ℕ) : (rangeIdx k l).card = k - l - 1 := by
  have : (rangeIdx k l).map Fin.valEmbedding = range (k - l - 1) := by
    ext m
    simp only [rangeIdx, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hm; exact ⟨⟨m, by omega⟩, by simp only; omega, rfl⟩
  rw [← card_map, this, card_range]

/-- `∑_{∅ ≠ D ⊆ I} (−1)^{|D|} = −1` for a nonempty `I ⊆ [k − l − 1]`. -/
theorem sum_validSets_subset {l : ℕ} {I : Finset (Fin k)} (hI : I ⊆ rangeIdx k l)
    (hne : I.Nonempty) :
    (∑ D ∈ validSets k l, if D ⊆ I then (-1 : ℝ) ^ D.card else 0) = -1 := by
  rw [← sum_filter]
  have hset : (validSets k l).filter (· ⊆ I) = I.powerset.filter Finset.Nonempty := by
    ext D
    simp only [validSets, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h2.trans hI, h1⟩, h2⟩
  rw [hset]
  have hall : (∑ D ∈ I.powerset, (-1 : ℝ) ^ D.card) = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
    exact_mod_cast this
  have hsplit := sum_filter_add_sum_filter_not I.powerset Finset.Nonempty
    (fun D => (-1 : ℝ) ^ D.card)
  have hempty : I.powerset.filter (fun D => ¬ D.Nonempty) = {∅} := by
    ext D
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [hempty, sum_singleton, card_empty, pow_zero, hall] at hsplit
  linarith

section Fault

variable {x y : Fin n → σ} {v : σ} {a : ℕ → Fin n}
  (ha : ∀ i t, certElem k x i = some t ↔ 1 ≤ i ∧ i ≤ k ∧ a i = t)
  (hinj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i = a j → i = j)
  (hxv : ∀ t, x t = v ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = t)
  {R : LSet n k} (hR : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none)
  {s : ℕ} (hys : ∀ i, 1 ≤ i → i < s → y (a i) = v)

include ha hinj hxv hR hys in
/-- **The fault lemma** [Bel12, proof of Lemma 9]: if `x` and `y` agree on `R_l`, `l + 1 < s`,
they agree on `R_{l+1}` iff no element of a part reading from the new key label is a fault. -/
theorem agree_succ_iff {Dt : Fin k → Finset (Fin k)} {l : ℕ} (hls : l + 1 < s) (hsk : s ≤ k)
    (hv : PrefixValid k (l + 1) Dt)
    (hagree : assign x (insertCert k x Dt l R) = assign y (insertCert k x Dt l R))
    {κ : Label k} (hκ : keyLabel Dt (l + 1) = some κ) :
    assign x (insertCert k x Dt (l + 1) R) = assign y (insertCert k x Dt (l + 1) R) ↔
      ¬ ∃ b lam, insertCert k x Dt l R b = some lam ∧ lam.ReadsFrom κ ∧ y b = v := by
  set S := insertCert k x Dt l R with hSdef
  have hS' : insertCert k x Dt (l + 1) R = Function.update S (a (l + 1)) (some κ) := by
    rw [insertCert_succ ha (by omega), hκ]
  have hS0 : S (a (l + 1)) = none := by
    rw [hSdef, insertCert_apply_a_of_lt ha hinj (by omega) (by omega) (by omega),
      hR _ (by omega) (by omega)]
  have hxa : ∀ i, 1 ≤ i → i ≤ k → x (a i) = v := fun i h1 h2 => (hxv _).mpr ⟨i, h1, h2, rfl⟩
  have hsh : ∀ z : Fin n → σ, (∀ i, 1 ≤ i → i ≤ l + 1 → z (a i) = v) →
      a (l + 1) ∈ shown z (Function.update S (a (l + 1)) (some κ)) := by
    intro z hz
    rw [← hS']
    exact a_mem_shown ha hinj (by omega) hv
      (fun i h1 h2 => by rw [hz i h1 h2, hz 1 le_rfl (by omega)]) _ (by omega) le_rfl
  have hshx := hsh x fun i h1 h2 => hxa i h1 (by omega)
  have hshy := hsh y fun i h1 h2 => hys i h1 (by omega)
  have hnox : ∀ b lam, S b = some lam → lam.ReadsFrom κ → x b ≠ x (a (l + 1)) := by
    intro b lam hb hr hxb
    rw [hxa _ (by omega) (by omega)] at hxb
    obtain ⟨i, h1, h2, rfl⟩ := (hxv b).mp hxb
    have hl2 : lam.level = l + 2 := by have := hr.1; rw [keyLabel_level hκ] at this; omega
    by_cases hil : i ≤ l
    · rw [hSdef, insertCert_apply_a ha hinj (by omega) h1 hil] at hb
      rw [keyLabel_level hb] at hl2; omega
    · rw [hSdef, insertCert_apply_a_of_lt ha hinj (by omega) (by omega) h2, hR i h1 h2] at hb
      exact absurd hb (by simp)
  have hx' := shown_update hS0 hshx hnox
  have hassign : ∀ z : Fin n → σ, ∀ t, t ≠ a (l + 1) →
      shown z (Function.update S (a (l + 1)) (some κ)) = insert (a (l + 1)) (shown z S) →
      assign z (Function.update S (a (l + 1)) (some κ)) t = assign z S t := by
    intro z t ht hz
    have hSt : Function.update S (a (l + 1)) (some κ) t = S t := Function.update_of_ne ht _ _
    simp only [assign, hSt, hz, mem_insert, ht, false_or]
  rw [hS']
  constructor
  · rintro heq ⟨b, lam, hb, hr, hyb⟩
    have hba : b ≠ a (l + 1) := by rintro rfl; rw [hS0] at hb; exact absurd hb (by simp)
    have hb' : Function.update S (a (l + 1)) (some κ) b = some lam := by
      rw [Function.update_of_ne hba]; exact hb
    have hyb' : b ∈ shown y (Function.update S (a (l + 1)) (some κ)) := by
      rw [mem_shown_iff]
      exact ⟨lam, hb', Or.inr ⟨a (l + 1), hshy, κ, Function.update_self _ _ _, hr,
        by rw [hys _ (by omega) (by omega), hyb]⟩⟩
    have hxb' : b ∉ shown x (Function.update S (a (l + 1)) (some κ)) := by
      rw [hx', mem_insert]
      rintro (h | h)
      · exact hba h
      · have hxy := ((assign_eq_iff hb).mp (congrFun hagree b)).2 h
        exact hnox b lam hb hr (by rw [hxy, hyb, hxa _ (by omega) (by omega)])
    have := congrFun heq b
    rw [assign_of_eq_some hb', assign_of_eq_some hb', ite_eq_right hxb', ite_eq_left hyb'] at this
    exact absurd this (by simp)
  · intro hno
    push Not at hno
    have hnoy : ∀ b lam, S b = some lam → lam.ReadsFrom κ → y b ≠ y (a (l + 1)) := by
      intro b lam hb hr hyb
      rw [hys _ (by omega) (by omega)] at hyb
      exact hno b lam hb hr hyb
    have hy' := shown_update hS0 hshy hnoy
    funext t
    by_cases ht : t = a (l + 1)
    · subst ht
      rw [assign_of_mem_shown hshx, assign_of_mem_shown hshy, hxa _ (by omega) (by omega),
        hys _ (by omega) (by omega)]
    · rw [hassign x t ht hx', hassign y t ht hy']
      exact congrFun hagree t

include ha hinj hR hys in
/-- **`I ≠ ∅`**: a negative input has fewer than `k` copies of `v`, and `a_1, …, a_{s−1}` are
copies outside `R`, so there are at most `k − s` faults, fewer than the `k − l − 1` entries. -/
theorem goodIdx_nonempty (hyneg : ∀ w, (univ.filter fun t => y t = w).card < k)
    {Dt : Fin k → Finset (Fin k)} {l : ℕ} (hls : l + 1 < s) (hsk : s ≤ k) :
    (goodIdx y v (insertCert k x Dt l R) Dt l).Nonempty := by
  set S := insertCert k x Dt l R with hSdef
  by_contra hcon
  rw [not_nonempty_iff_eq_empty, goodIdx, sdiff_eq_empty_iff_subset] at hcon
  set F := univ.filter (fun b => ∃ lam, S b = some lam ∧ lam.level = l + 2 ∧ y b = v)
  let g : Fin n → Fin k := fun b => (S b).elim (⟨0, by omega⟩ : Fin k)
    (fun lam => lam.1.pre ⟨l, by omega⟩)
  have hfg : faultIdx y v S Dt l ⊆ F.image g := by
    intro i hi
    obtain ⟨b, lam, hb, hl2, -, ⟨j, hj, hpj⟩, hyb⟩ := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, lam, hb, hl2, hyb⟩, ?_⟩
    have : j = ⟨l, by omega⟩ := Fin.ext hj
    rw [this] at hpj
    change (S b).elim _ _ = i
    rw [hb]
    exact hpj
  set A := (Icc 1 (s - 1)).image a
  have hA : A.card = s - 1 := by
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj he
      simp only [coe_Icc, Set.mem_Icc] at hi hj
      exact hinj i j hi.1 (by omega) hj.1 (by omega) he
  have hdisj : Disjoint F A := by
    rw [disjoint_left]
    intro b hbF hbA
    obtain ⟨lam, hb, hl2, -⟩ := (mem_filter.mp hbF).2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hbA
    rw [mem_Icc] at hi
    by_cases hil : i ≤ l
    · rw [hSdef, insertCert_apply_a ha hinj (by omega) hi.1 hil] at hb
      rw [keyLabel_level hb] at hl2; omega
    · rw [hSdef, insertCert_apply_a_of_lt ha hinj (by omega) (by omega) (by omega),
        hR i hi.1 (by omega)] at hb
      exact absurd hb (by simp)
  have hsub : F ∪ A ⊆ univ.filter fun t => y t = v := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨-, -, -, hyb⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, hyb⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      rw [mem_Icc] at hi
      exact mem_filter.mpr ⟨mem_univ _, hys i hi.1 (by omega)⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hA] at h1
  have h2 := hyneg v
  have h3 := (card_le_card hcon).trans ((card_le_card hfg).trans card_image_le)
  rw [card_rangeIdx] at h3
  omega

/-- In terms of `D_{l+1}`: a fault in a part reading from the key label of level `l + 1` exists
iff `D_{l+1} ⊄ I`. -/
theorem exists_fault_iff {Dt Dt' : Fin k → Finset (Fin k)} {l : ℕ} (hl : l < k)
    (hpre : ∀ j : Fin k, j.val < l → Dt' j = Dt j) (hv : PrefixValid k (l + 1) Dt')
    {κ : Label k} (hκ : keyLabel Dt' (l + 1) = some κ) (S : LSet n k) (y : Fin n → σ) (v : σ) :
    (∃ b lam, S b = some lam ∧ lam.ReadsFrom κ ∧ y b = v) ↔
      ¬ Dt' ⟨l, hl⟩ ⊆ goodIdx y v S Dt l := by
  simp only [readsFrom_keyLabel_iff hκ]
  constructor
  · rintro ⟨b, lam, hb, ⟨hl2, hpre', h, hmem⟩, hyb⟩ hsub
    have := hsub hmem
    rw [goodIdx, mem_sdiff] at this
    apply this.2
    refine mem_filter.mpr ⟨mem_univ _, b, lam, hb, hl2, fun j hj => ?_, ⟨⟨l, h⟩, rfl, rfl⟩, hyb⟩
    rw [hpre' j hj, hpre j hj]
  · intro hns
    obtain ⟨i, hi, hiI⟩ := not_subset.mp hns
    have hir : i ∈ rangeIdx k l := by
      have := (hv ⟨l, hl⟩ (by simp only; omega)).2 i hi
      exact mem_filter.mpr ⟨mem_univ _, by simpa using this⟩
    have hif : i ∈ faultIdx y v S Dt l := by
      by_contra hc
      exact hiI (mem_sdiff.mpr ⟨hir, hc⟩)
    obtain ⟨b, lam, hb, hl2, hpre', ⟨j, hj, hpj⟩, hyb⟩ := (mem_filter.mp hif).2
    have : j = ⟨l, hl⟩ := Fin.ext hj
    subst this
    exact ⟨b, lam, hb, ⟨hl2, fun j hj => by rw [hpre' j hj, hpre j hj], hl, by rw [hpj]; exact hi⟩,
      hyb⟩

include ha hinj hxv hR hys in
/-- **Lemma 9** [Bel12], by downward induction on `l`: the signed stage-II.`s` blocks extending
`D_1, …, D_l` sum to `(−1)^{l+Σ_{i≤l}|D_i|}` if `x` and `y` agree on `R_l`, and to `0`
otherwise. -/
theorem block_sum (hyneg : ∀ w, (univ.filter fun t => y t = w).card < k) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) :
    ∀ d l, l + d = s - 1 → ∀ Dt : Fin k → Finset (Fin k), PrefixValid k l Dt →
      (∑ Dt' ∈ extSet k s l Dt,
        if assign x (insertCert k x Dt' (s - 1) R) = assign y (insertCert k x Dt' (s - 1) R)
        then (-1 : ℝ) ^ (s + 1 + ∑ i, (Dt' i).card) else 0)
      = if assign x (insertCert k x Dt l R) = assign y (insertCert k x Dt l R)
        then (-1 : ℝ) ^ (l + ∑ i ∈ univ.filter (fun i : Fin k => i.val < l), (Dt i).card)
        else 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl Dt hv
    have hl' : l = s - 1 := by omega
    subst hl'
    set Dt₀ : Fin k → Finset (Fin k) := fun i => if i.val < s - 1 then Dt i else ∅ with hDt₀
    have hext : extSet k s (s - 1) Dt = {Dt₀} := by
      ext Dt'
      simp only [extSet, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hD, hpre⟩
        funext i
        by_cases hi : i.val < s - 1
        · simp only [Dt₀, ite_eq_left hi]; exact hpre i hi
        · simp only [Dt₀, ite_eq_right hi]; exact (hD i).2 (by omega)
      · rintro rfl
        refine ⟨fun i => ⟨fun hi => ?_, fun hi => ?_⟩, fun i hi => by
          simp only [Dt₀, ite_eq_left hi]⟩
        · simp only [Dt₀, ite_eq_left (show i.val < s - 1 by omega)]; exact hv i (by omega)
        · simp only [Dt₀, ite_eq_right (show ¬ i.val < s - 1 by omega)]
    rw [hext, sum_singleton, insertCert_congr (Dt := Dt₀) (Dt' := Dt) ha (by omega)
      (fun j hj => by simp only [Dt₀, ite_eq_left hj])]
    have hcard : ∑ i, (Dt₀ i).card
        = ∑ i ∈ univ.filter (fun i : Fin k => i.val < s - 1), (Dt i).card := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [Dt₀]
      split_ifs <;> simp
    rw [hcard]
    split_ifs
    · rw [show s + 1 + ∑ i ∈ univ.filter (fun i : Fin k => i.val < s - 1), (Dt i).card
          = (s - 1 + ∑ i ∈ univ.filter (fun i : Fin k => i.val < s - 1), (Dt i).card) + 2 by
          omega, pow_add]
      norm_num
    · rfl
  | succ d ih =>
    intro l hl Dt hv
    have hls : l + 1 < s := by omega
    have hlk : l < k := by omega
    have hmaps : ∀ Dt' ∈ extSet k s l Dt, Dt' ⟨l, hlk⟩ ∈ validSets k l := by
      intro Dt' h
      have hD := (mem_filter.mp h).2.1
      have := (hD ⟨l, hlk⟩).1 (by simp only; omega)
      simp only [validSets, mem_filter, mem_powerset]
      refine ⟨fun d hd => ?_, this.1⟩
      have := this.2 d hd
      exact mem_filter.mpr ⟨mem_univ _, by simpa using this⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ D, (extSet k s l Dt).filter (fun Dt' => Dt' ⟨l, hlk⟩ = D)
        = extSet k s (l + 1) (Function.update Dt ⟨l, hlk⟩ D) := by
      intro D
      ext Dt'
      simp only [extSet, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hD, hpre⟩, hl'⟩
        refine ⟨hD, fun i hi => ?_⟩
        by_cases hil : i = ⟨l, hlk⟩
        · subst hil; rw [Function.update_self]; exact hl'
        · rw [Function.update_of_ne hil]
          exact hpre i (by have : i.val ≠ l := fun h => hil (Fin.ext h); omega)
      · rintro ⟨hD, hpre⟩
        refine ⟨⟨hD, fun i hi => ?_⟩, ?_⟩
        · have := hpre i (by omega)
          rwa [Function.update_of_ne (fun h => by subst h; simp at hi)] at this
        · have := hpre ⟨l, hlk⟩ (by simp)
          rwa [Function.update_self] at this
    have hupd : ∀ D, ∀ j : Fin k, j.val < l → Function.update Dt ⟨l, hlk⟩ D j = Dt j :=
      fun D j hj => Function.update_of_ne (fun h => by subst h; simp at hj) _ _
    have hvD : ∀ D ∈ validSets k l, PrefixValid k (l + 1) (Function.update Dt ⟨l, hlk⟩ D) := by
      intro D hD i hi
      by_cases hil : i = ⟨l, hlk⟩
      · subst hil
        rw [Function.update_self]
        simp only [validSets, mem_filter, mem_powerset] at hD
        refine ⟨hD.2, fun d hd => ?_⟩
        have := hD.1 hd
        simp only [rangeIdx, mem_filter, mem_univ, true_and] at this
        simp only; omega
      · have hil' : i.val < l := by have : i.val ≠ l := fun h => hil (Fin.ext h); omega
        rw [hupd D i hil']
        exact hv i hil'
    rw [sum_congr rfl fun D hD => by rw [hfib D, ih (l + 1) (by omega) _ (hvD D hD)]]
    have hS : ∀ D, insertCert k x (Function.update Dt ⟨l, hlk⟩ D) l R = insertCert k x Dt l R :=
      fun D => insertCert_congr ha (by omega) (hupd D)
    have hsum : ∀ D, ∑ i ∈ univ.filter (fun i : Fin k => i.val < l + 1),
        (Function.update Dt ⟨l, hlk⟩ D i).card
        = (∑ i ∈ univ.filter (fun i : Fin k => i.val < l), (Dt i).card) + D.card := by
      intro D
      have hsplit : univ.filter (fun i : Fin k => i.val < l + 1)
          = insert ⟨l, hlk⟩ (univ.filter (fun i : Fin k => i.val < l)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, sum_insert (by simp), Function.update_self, add_comm]
      congr 1
      exact sum_congr rfl fun i hi => by rw [hupd D i (by simpa using hi)]
    split_ifs with hag
    · -- `x` and `y` agree on `R_l`: the fault lemma and the alternating sum.
      have hterm : ∀ D ∈ validSets k l,
          (if assign x (insertCert k x (Function.update Dt ⟨l, hlk⟩ D) (l + 1) R)
              = assign y (insertCert k x (Function.update Dt ⟨l, hlk⟩ D) (l + 1) R)
            then (-1 : ℝ) ^ (l + 1 + ∑ i ∈ univ.filter (fun i : Fin k => i.val < l + 1),
              (Function.update Dt ⟨l, hlk⟩ D i).card) else 0)
          = (-1 : ℝ) ^ (l + 1 + ∑ i ∈ univ.filter (fun i : Fin k => i.val < l), (Dt i).card) *
            (if D ⊆ goodIdx y v (insertCert k x Dt l R) Dt l then (-1 : ℝ) ^ D.card else 0) := by
        intro D hD
        obtain ⟨κ, hκ, -⟩ := keyLabel_of_prefixValid (hvD D hD) (by omega) le_rfl (by omega)
        have hiff := agree_succ_iff ha hinj hxv hR hys hls hsk (hvD D hD)
          (by rw [hS D]; exact hag) hκ
        rw [hS D, exists_fault_iff hlk (hupd D) (hvD D hD) hκ, Function.update_self,
          not_not] at hiff
        rw [hsum D]
        by_cases hDI : D ⊆ goodIdx y v (insertCert k x Dt l R) Dt l
        · rw [ite_eq_left (hiff.mpr hDI), ite_eq_left hDI, ← pow_add]
          congr 1
          omega
        · rw [ite_eq_right (fun h => hDI (hiff.mp h)), ite_eq_right hDI, mul_zero]
      rw [sum_congr rfl hterm, ← mul_sum]
      have hG := goodIdx_nonempty (x := x) ha hinj hR hys hyneg (Dt := Dt) hls hsk
      have hGI : goodIdx y v (insertCert k x Dt l R) Dt l ⊆ rangeIdx k l := sdiff_subset
      rw [sum_validSets_subset hGI hG,
        show l + 1 + ∑ i ∈ univ.filter (fun i : Fin k => i.val < l), (Dt i).card
          = (l + ∑ i ∈ univ.filter (fun i : Fin k => i.val < l), (Dt i).card) + 1 by omega,
        pow_succ]
      ring
    · -- disagreement on `R_l` persists on every `R_{l+1}`.
      refine sum_eq_zero fun D _ => ?_
      rw [ite_eq_right]
      intro hag'
      apply hag
      by_contra hdis
      exact disagree_mono (insertCert_sub_succ ha hinj hR (by omega)) (by rw [hS D]; exact hdis)
        hag'

include ha hinj hxv hR hys in
/-- **Stage II.`s` when `x` and `y` agree on `R`**: the signed blocks over all `D`-tuples for
stage `s` sum to `1`. -/
theorem stageII_block (hyneg : ∀ w, (univ.filter fun t => y t = w).card < k) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) (hagree : assign x R = assign y R) :
    (∑ Dt ∈ univ.filter (IsDTuple k s),
      if assign x (insertCert k x Dt (s - 1) R) = assign y (insertCert k x Dt (s - 1) R)
      then (-1 : ℝ) ^ (s + 1 + ∑ i, (Dt i).card) else 0) = 1 := by
  have h := block_sum ha hinj hxv hR hys hyneg hs1 hsk (s - 1) 0 (by omega) (fun _ => ∅)
    (fun i hi => absurd hi (by omega))
  have hext : extSet k s 0 (fun _ => ∅) = univ.filter (IsDTuple k s) := by
    ext Dt
    simp only [extSet, mem_filter, mem_univ, true_and, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, and_true]
  rw [hext] at h
  rw [h]
  simp [insertCert, hagree]

end Fault

end QuantumQueryProblems.KDistinctness.Upper
