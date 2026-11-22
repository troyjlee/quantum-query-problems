import QuantumQueryProblems.KDistinctness.Upper.Main
import QuantumQueryComplexity.Quantum.Program
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the search program

Finding `k` equal elements with the promise decision algorithm (formalization plan, "Search on
the promise"), as a library `Prog`.

**Restrictions.** `enum J` is the increasing enumeration `Fin |J| → Fin n` of an index set `J`;
the restriction of `x` to `J` is `x ∘ enum J`. It is positive iff `J` contains `k` indices with
equal values (`kdFun_enum_eq_true_iff`, `PosOn`), and it is `KBounded k` when `x` is.

**Parts.** For `|I| ≥ k + 1`, `part k I j` (`j ≤ k`) is the set of elements of `I` whose rank is
`≡ j (mod k + 1)`; the `k + 1` parts are disjoint and each has at least `⌊|I|/(k+1)⌋ ≥ 1`
elements. `restSet k I j = I ∖ part k I j`. If `I` contains `k` equal elements, they miss some part,
so some `restSet k I j` still contains them (`exists_posOn_restSet`). Each deletion leaves at most
`|I| − 1` and at most `(1 − 1/(2(k+1)))|I|` elements (`card_restSet_le`).

**The program.** In round `t` the deletions `restSet k I j`, `j = 0, …, k`, are tested in order
(`tryParts`): each test is the promise decision algorithm of `theorem_8_kBounded` on the
restriction, amplified to error `2^{−s_t}` with `s_t = 2k + 2t + 4` (`testLaw`), and moved to the
full input by `Realizes.reindex`. The first accepted deletion is the next `I`; if all are rejected
the program returns `∅`. When `|I| ≤ k` it returns `I`. `searchProg hk f t I` runs at most `f`
rounds.

**Errors** (`searchProg_bad`). On an input with every value at most `k` times and `k` equal
elements inside `I`, given enough fuel, `|I| ≤ f + k`, the outputs of `searchProg hk f t I` that
are not sets of `k` equal elements have probability at most `1/(3(t+1))`: round `t` adds at most
`(k+1) 2^{−s_t} ≤ 1/(3(t+1)(t+2))` (`bad_call_le`; every call's guarantee holds conditionally on
the earlier outcomes). The fuel suffices because each round removes at least one element; at
`f = 0` it forces `|I| ≤ k`. `search_kBounded` runs `searchProg hk n 0 univ`, so `f = n`.

**Cost** (`searchProg_budget`). Every path costs at most `c g_t |I|^β` with
`c = 4(k+1) · 16384 C_k` and `g_t = 40(k+1)² + 8(k+1)t`: a round costs at most `c s_t |I|^β`
(each test at most `4 s_t · 16384 C_k |I|^β`, `promiseBudget_le`), and leaves at most
`α|I|` elements, `α^β ≤ 1 − 1/(4(k+1))`, while `s_t + (1 − 1/(4(k+1))) g_{t+1} = g_t`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-! ## Restrictions -/

/-- The increasing enumeration of an index set. -/
def enum (J : Finset (Fin n)) : Fin J.card → Fin n := fun l => J.orderEmbOfFin rfl l

theorem enum_injective (J : Finset (Fin n)) : Function.Injective (enum J) :=
  (J.orderEmbOfFin rfl).injective

theorem enum_mem (J : Finset (Fin n)) (l : Fin J.card) : enum J l ∈ J :=
  J.orderEmbOfFin_mem rfl l

theorem exists_enum_eq {J : Finset (Fin n)} {t : Fin n} (ht : t ∈ J) : ∃ l, enum J l = t := by
  have : t ∈ Set.range (J.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact ht
  exact this

/-- `J` contains `k` indices on which `x` is constant. -/
def PosOn (k : ℕ) (x : Fin n → σ) (J : Finset (Fin n)) : Prop := ∃ M ⊆ J, KEqualSet k x M

/-- **The restriction to `J` is positive** iff `J` contains `k` equal elements. -/
theorem kdFun_enum_eq_true_iff {x : Fin n → σ} {J : Finset (Fin n)} :
    kdFun k (x ∘ enum J) = true ↔ PosOn k x J := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, hc⟩ := kdFun_eq_true_iff.mp h
    refine ⟨univ.image (enum J ∘ a), fun t ht => ?_, ?_, fun i hi j hj => ?_⟩
    · obtain ⟨l, -, rfl⟩ := mem_image.mp ht
      exact enum_mem J _
    · rw [card_image_of_injective _ ((enum_injective J).comp ha), card_univ, Fintype.card_fin]
    · obtain ⟨l, -, rfl⟩ := mem_image.mp hi
      obtain ⟨l', -, rfl⟩ := mem_image.mp hj
      exact hc l l'
  · rintro ⟨M, hMJ, hcard, hc⟩
    let M' : Finset (Fin J.card) := univ.filter fun l => enum J l ∈ M
    have hmap : M'.map ⟨enum J, enum_injective J⟩ = M := by
      ext t
      simp only [M', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨l, hl, rfl⟩; exact hl
      · intro ht
        obtain ⟨l, rfl⟩ := exists_enum_eq (hMJ ht)
        exact ⟨l, ht, rfl⟩
    refine kdFun_eq_true_of_card (s := M') ?_ fun i hi j hj => ?_
    · rw [← hcard, ← hmap, card_map]
    · exact hc _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2

theorem PosOn.mono {x : Fin n → σ} {J J' : Finset (Fin n)} (h : PosOn k x J) (hJ : J ⊆ J') :
    PosOn k x J' := by
  obtain ⟨M, hM, hk⟩ := h
  exact ⟨M, hM.trans hJ, hk⟩

/-- A set of at most `k` indices containing `k` equal elements is itself such a set. -/
theorem keqSet_of_posOn {x : Fin n → σ} {I : Finset (Fin n)} (h : PosOn k x I) (hI : I.card ≤ k) :
    KEqualSet k x I := by
  obtain ⟨M, hM, hcard, hc⟩ := h
  have hMI : M = I := eq_of_subset_of_card_le hM (by omega)
  subst hMI
  exact ⟨hcard, hc⟩

/-! ## Parts -/

/-- **The part `P_j` of `I`**: the elements whose rank is `≡ j (mod k + 1)`. -/
def part (k : ℕ) (I : Finset (Fin n)) (j : ℕ) : Finset (Fin n) :=
  (univ.filter fun l : Fin I.card => l.val % (k + 1) = j).map ⟨enum I, enum_injective I⟩

/-- **The deletion** `I ∖ P_j`. -/
def restSet (k : ℕ) (I : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := I \ part k I j

theorem part_subset (k : ℕ) (I : Finset (Fin n)) (j : ℕ) : part k I j ⊆ I := by
  intro t ht
  obtain ⟨l, -, rfl⟩ := mem_map.mp ht
  exact enum_mem I l

theorem restSet_subset (k : ℕ) (I : Finset (Fin n)) (j : ℕ) : restSet k I j ⊆ I :=
  sdiff_subset

/-- At least `⌊m/(k+1)⌋` numbers below `m` are `≡ j (mod k + 1)`, for `j ≤ k`. -/
theorem le_card_filter_mod (m : ℕ) {j : ℕ} (hj : j < k + 1) :
    m / (k + 1) ≤ (univ.filter fun l : Fin m => l.val % (k + 1) = j).card := by
  classical
  have h1 : (univ.filter fun l : Fin m => l.val % (k + 1) = j).card
      = ((range m).filter fun l => l % (k + 1) = j).card := by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext l
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨l', h, rfl⟩; exact ⟨l'.2, h⟩
    · rintro ⟨hl, h⟩; exact ⟨⟨l, hl⟩, h, rfl⟩
  rw [h1]
  calc m / (k + 1) = (range (m / (k + 1))).card := (card_range _).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun i => i * (k + 1) + j) (fun i hi => ?_)
        (fun a _ b _ hab => ?_)
      · have hi' := mem_range.mp hi
        have hq : m / (k + 1) * (k + 1) ≤ m := Nat.div_mul_le_self m (k + 1)
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
        · have : (i + 1) * (k + 1) ≤ m / (k + 1) * (k + 1) := Nat.mul_le_mul_right _ hi'
          nlinarith
        · simp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      · simp only at hab
        have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by omega : a * (k + 1) = b * (k + 1))
        exact this

theorem le_card_part (I : Finset (Fin n)) {j : ℕ} (hj : j < k + 1) :
    I.card / (k + 1) ≤ (part k I j).card := by
  rw [part, card_map]
  exact le_card_filter_mod I.card hj

/-- **Each deletion shrinks `I`**: by at least one element, and to at most
`(1 − 1/(2(k+1)))|I|`, when `|I| ≥ k + 1`. -/
theorem card_restSet_le (I : Finset (Fin n)) {j : ℕ} (hj : j < k + 1) (hI : k + 1 ≤ I.card) :
    (restSet k I j).card + 1 ≤ I.card ∧
      2 * (k + 1) * (restSet k I j).card ≤ (2 * k + 1) * I.card := by
  have hcard : (restSet k I j).card = I.card - (part k I j).card :=
    card_sdiff_of_subset (part_subset k I j)
  have hp := le_card_part (k := k) I hj
  have hpI := card_le_card (part_subset k I j)
  set m := I.card
  set q := m / (k + 1)
  have hdm : (k + 1) * q + m % (k + 1) = m := Nat.div_add_mod m (k + 1)
  have hr : m % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  have hq1 : 1 ≤ q := Nat.div_pos hI (Nat.succ_pos k)
  have hrest : (restSet k I j).card ≤ m - q := by omega
  refine ⟨by omega, ?_⟩
  have hq' : (k + 1) * 1 ≤ (k + 1) * q := Nat.mul_le_mul_left _ hq1
  have h2 : 2 * (k + 1) * (m - q) ≤ (2 * k + 1) * m := by
    have hmq : m - q + q = m := Nat.sub_add_cancel (by nlinarith)
    nlinarith
  calc 2 * (k + 1) * (restSet k I j).card ≤ 2 * (k + 1) * (m - q) := Nat.mul_le_mul_left _ hrest
    _ ≤ _ := h2

/-- **The parts are disjoint.** -/
theorem disjoint_part (I : Finset (Fin n)) {j j' : ℕ} (hjj : j ≠ j') :
    Disjoint (part k I j) (part k I j') := by
  refine disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨l, hl, rfl⟩ := mem_map.mp ht
  obtain ⟨l', hl', he⟩ := mem_map.mp ht'
  have : l' = l := enum_injective I he
  subst this
  exact hjj ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hl').2)

/-- **Pigeonhole**: `k` equal elements inside `I` miss one of the `k + 1` parts, so some deletion
still contains them. -/
theorem exists_posOn_restSet {x : Fin n → σ} {I : Finset (Fin n)} (h : PosOn k x I) :
    ∃ j < k + 1, PosOn k x (restSet k I j) := by
  classical
  obtain ⟨M, hMI, hcard, hc⟩ := h
  by_contra hno
  push Not at hno
  have hne : ∀ j < k + 1, (M ∩ part k I j).Nonempty := by
    intro j hj
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    refine hno j hj ⟨M, fun t ht => mem_sdiff.mpr ⟨hMI ht, fun htp => ?_⟩, hcard, hc⟩
    have : t ∈ M ∩ part k I j := mem_inter.mpr ⟨ht, htp⟩
    rw [he] at this
    exact notMem_empty t this
  have hsum : ∑ j ∈ range (k + 1), (M ∩ part k I j).card
      = ((range (k + 1)).biUnion fun j => M ∩ part k I j).card := by
    rw [card_biUnion]
    intro j _ j' _ hjj
    exact (disjoint_part I hjj).mono inter_subset_right inter_subset_right
  have hle : ((range (k + 1)).biUnion fun j => M ∩ part k I j).card ≤ M.card :=
    card_le_card (biUnion_subset.mpr fun j _ => inter_subset_left)
  have hge : k + 1 ≤ ∑ j ∈ range (k + 1), (M ∩ part k I j).card := by
    calc k + 1 = ∑ _j ∈ range (k + 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun j hj => (hne j (mem_range.mp hj)).card_pos
  omega

/-! ## The tests -/

variable [Fintype σ]

/-- The amplification level of round `t`: `s_t = 2k + 2t + 4`. -/
def sRound (k t : ℕ) : ℕ := 2 * k + 2 * t + 4

/-- `(k + 1) 2^{−s_t} ≤ 1/(3(t+1)(t+2))`. -/
theorem round_error_le (k t : ℕ) :
    (k + 1 : ℝ) * (1 / 2) ^ sRound k t ≤ 1 / (3 * (t + 1) * (t + 2)) := by
  have h4 : ∀ a : ℕ, 3 * (a + 1) ≤ 4 ^ (a + 1) := by
    intro a
    induction a with
    | zero => norm_num
    | succ a ih => rw [pow_succ]; omega
  have h4' : ∀ b : ℕ, (b + 1) * (b + 2) ≤ 4 ^ (b + 1) := by
    intro b
    induction b with
    | zero => norm_num
    | succ b ih => rw [pow_succ]; nlinarith
  have hN : 3 * (k + 1) * ((t + 1) * (t + 2)) ≤ 2 ^ sRound k t := by
    have : 2 ^ sRound k t = 4 ^ (k + 1) * 4 ^ (t + 1) := by
      rw [sRound, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [this]
    exact Nat.mul_le_mul (h4 k) (h4' t)
  have hNR : (3 * (k + 1) * ((t + 1) * (t + 2)) : ℝ) ≤ 2 ^ sRound k t := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 3 * (t + 1) * (t + 2) := by positivity
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- **The amplified promise decision algorithm** on inputs of length `m`, at level `s`: its law
is realized with `4 s ⌊8192(1 + C_k m^β)⌋` queries, sums to one, and gives the right answer with
probability at least `1 − 2^{−s}` on every `KBounded k` input. -/
theorem exists_testLaw (hk : 2 ≤ k) (m s : ℕ) (hs : 1 ≤ s) :
    ∃ P : (Fin m → σ) → Bool → ℝ,
      Realizes (id : (Fin m → σ) → Fin m → σ) (4 * s * promiseBudget k m) P ∧
      (∀ y : Fin m → σ, ∑ b, P y b = 1) ∧
      ∀ y : Fin m → σ, KBounded k y → 1 - (1 / 2) ^ s ≤ P y (kdFun k y) := by
  obtain ⟨W, hW, hW', A, hA⟩ := exists_alg_amplify (theorem_8_kBounded hk m σ) hs
  exact ⟨fun y o => A.prob y (4 * s * promiseBudget k m) o, ⟨W, hW, hW', A, fun _ _ => rfl⟩,
    fun y => A.sum_prob y _, fun y hy => hA ⟨y, hy⟩⟩

/-- The law of the test of round `t` on inputs of length `m`. -/
noncomputable def testLaw (hk : 2 ≤ k) (m t : ℕ) : (Fin m → σ) → Bool → ℝ :=
  (exists_testLaw (σ := σ) hk m (sRound k t) (by unfold sRound; omega)).choose

theorem testLaw_spec (hk : 2 ≤ k) (m t : ℕ) :
    Realizes (id : (Fin m → σ) → Fin m → σ) (4 * sRound k t * promiseBudget k m)
        (testLaw hk m t) ∧
      (∀ y : Fin m → σ, ∑ b, testLaw hk m t y b = 1) ∧
      ∀ y : Fin m → σ, KBounded k y → 1 - (1 / 2) ^ sRound k t ≤ testLaw hk m t y (kdFun k y) :=
  (exists_testLaw (σ := σ) hk m (sRound k t) (by unfold sRound; omega)).choose_spec

/-- **The test of the deletion `J` in round `t`**, on the full input, with continuation `cont`. -/
noncomputable def testCall (hk : 2 ≤ k) (t : ℕ) (J : Finset (Fin n))
    (cont : Bool → Prog (Fin n) σ (Finset (Fin n))) : Prog (Fin n) σ (Finset (Fin n)) :=
  Prog.call Bool (4 * sRound k t * promiseBudget k J.card)
    (fun x o => testLaw hk J.card t (x ∘ enum J) o)
    ((testLaw_spec hk J.card t).1.reindex (enum J)) cont

/-- **One round**: test the deletions `restSet k I j` for `j` in the list, in order; continue
with `cont` on the first accepted one; return `∅` if all are rejected. -/
noncomputable def tryParts (hk : 2 ≤ k) (t : ℕ) (I : Finset (Fin n))
    (cont : Finset (Fin n) → Prog (Fin n) σ (Finset (Fin n))) (l : List ℕ) :
    Prog (Fin n) σ (Finset (Fin n)) :=
  l.foldr (fun j rest => testCall hk t (restSet k I j)
    fun b => if b then cont (restSet k I j) else rest) (Prog.ret ∅)

/-- **The search program**: at most `f` rounds, numbered from `t`, starting from `I`. -/
noncomputable def searchProg (hk : 2 ≤ k) : ℕ → ℕ → Finset (Fin n) →
    Prog (Fin n) σ (Finset (Fin n))
  | 0, _, I => if I.card ≤ k then Prog.ret I else Prog.ret ∅
  | f + 1, t, I => if I.card ≤ k then Prog.ret I else
      tryParts hk t I (searchProg hk f (t + 1)) (List.range (k + 1))

/-! ## Errors -/

/-- The probability of an output that is not a set of `k` equal elements. -/
noncomputable def badMass (k : ℕ) (x : Fin n → σ) (p : Prog (Fin n) σ (Finset (Fin n))) : ℝ :=
  ∑ o, if KEqualSet k x o then 0 else p.law x o

theorem badMass_ret_of (x : Fin n → σ) {o : Finset (Fin n)} (h : KEqualSet k x o) :
    badMass k x (Prog.ret o) = 0 := by
  unfold badMass
  refine sum_eq_zero fun o' _ => ?_
  by_cases ho : o' = o
  · subst ho; simp [h]
  · simp [Prog.law, ho]

/-- **The error of one round**: if some deletion in the list contains `k` equal elements, and the
continuation on every such deletion errs with probability at most `e'`, the round errs with
probability at most `(length) 2^{−s_t} + e'`. -/
theorem tryParts_bad (hk : 2 ≤ k) {x : Fin n → σ} (hx : KBounded k x) (t : ℕ)
    (I : Finset (Fin n)) (cont : Finset (Fin n) → Prog (Fin n) σ (Finset (Fin n))) {e' : ℝ}
    (he' : 0 ≤ e') :
    ∀ l : List ℕ, (∃ j ∈ l, PosOn k x (restSet k I j)) →
      (∀ j ∈ l, PosOn k x (restSet k I j) → badMass k x (cont (restSet k I j)) ≤ e') →
      badMass k x (tryParts hk t I cont l) ≤ l.length * (1 / 2) ^ sRound k t + e'
  | [], ⟨_, hj, _⟩, _ => absurd hj (List.not_mem_nil)
  | j :: l, hl, hcont => by
    set J := restSet k I j
    set y := x ∘ enum J
    have hy : KBounded k y := hx.comp (enum J) (enum_injective J)
    have hδ : (0 : ℝ) ≤ (1 / 2) ^ sRound k t := by positivity
    have hspec := testLaw_spec (σ := σ) hk J.card t
    change ∑ o, (if KEqualSet k x o then 0 else (testCall hk t J
      fun b => if b then cont J else tryParts hk t I cont l).law x o) ≤ _
    unfold testCall
    have hG : ∑ b, (if b = kdFun k y then 0 else testLaw hk J.card t y b)
        ≤ (1 / 2) ^ sRound k t := by
      have hsum := hspec.2.1 y
      have hgood := hspec.2.2 y hy
      have : ∑ b, (if b = kdFun k y then 0 else testLaw hk J.card t y b)
          = ∑ b, testLaw hk J.card t y b - testLaw hk J.card t y (kdFun k y) := by
        rw [Fintype.sum_bool, Fintype.sum_bool]
        cases h : kdFun k y <;> simp
      rw [this, hsum]
      linarith
    have key := Prog.bad_call_le (O := Finset (Fin n)) x
      (P := fun x o => testLaw hk J.card t (x ∘ enum J) o)
      (hP := (testLaw_spec hk J.card t).1.reindex (enum J))
      (k := fun b => if b then cont J else tryParts hk t I cont l)
      (fun b => b = kdFun k y) (KEqualSet k x)
      (ε := (1 / 2) ^ sRound k t) (ε' := l.length * (1 / 2) ^ sRound k t + e')
      (by positivity) hG ?_
    · refine key.trans (le_of_eq ?_)
      simp only [List.length_cons]
      push_cast
      ring
    · intro b hb
      by_cases hpos : PosOn k x J
      · have hb' : b = true := by rw [hb]; exact kdFun_enum_eq_true_iff.mpr hpos
        subst hb'
        simp only [ite_true]
        have := hcont j List.mem_cons_self hpos
        unfold badMass at this
        linarith [mul_nonneg (Nat.cast_nonneg l.length) hδ]
      · have hb' : b = false := by
          rw [hb]
          cases h : kdFun k y
          · rfl
          · exact absurd (kdFun_enum_eq_true_iff.mp h) hpos
        subst hb'
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨j', hj', hpj'⟩ := hl
        have hj'l : j' ∈ l := by
          rcases List.mem_cons.mp hj' with rfl | h
          · exact absurd hpj' hpos
          · exact h
        exact tryParts_bad hk hx t I cont he' l ⟨j', hj'l, hpj'⟩
          fun j'' hj'' => hcont j'' (List.mem_cons_of_mem _ hj'')

/-- **The error of the search program**: at most `1/(3(t+1))`, if `I` contains `k` equal elements
and there is enough fuel, `|I| ≤ f + k`. -/
theorem searchProg_bad (hk : 2 ≤ k) {x : Fin n → σ} (hx : KBounded k x) :
    ∀ (f t : ℕ) (I : Finset (Fin n)), PosOn k x I → I.card ≤ f + k →
      badMass k x (searchProg hk f t I) ≤ 1 / (3 * (t + 1)) := by
  intro f
  induction f with
  | zero =>
    intro t I hI hcard
    have hsmall : I.card ≤ k := by omega
    simp only [searchProg, hsmall, ite_true]
    rw [badMass_ret_of x (keqSet_of_posOn hI hsmall)]
    positivity
  | succ f ih =>
    intro t I hI hcard
    by_cases hsmall : I.card ≤ k
    · simp only [searchProg, hsmall, ite_true]
      rw [badMass_ret_of x (keqSet_of_posOn hI hsmall)]
      positivity
    · simp only [searchProg, hsmall, ite_false]
      have hbig : k + 1 ≤ I.card := by omega
      have he' : (0 : ℝ) ≤ 1 / (3 * ((t + 1 : ℕ) + 1)) := by positivity
      obtain ⟨j₀, hj₀, hp₀⟩ := exists_posOn_restSet hI
      have h := tryParts_bad hk hx t I (searchProg hk f (t + 1)) he' (List.range (k + 1))
        ⟨j₀, List.mem_range.mpr hj₀, hp₀⟩ fun j hj hpj => by
          have hj' := List.mem_range.mp hj
          have := (card_restSet_le I hj' hbig).1
          exact ih (t + 1) _ hpj (by omega)
      refine h.trans ?_
      rw [List.length_range]
      have hr := round_error_le k t
      have hid : 1 / (3 * ((t : ℝ) + 1) * (t + 2)) + 1 / (3 * (((t + 1 : ℕ) : ℝ) + 1))
          = 1 / (3 * ((t : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      push_cast at hr hid ⊢
      linarith

/-! ## Cost -/

/-- `⌊8192(1 + C_k m'^β)⌋ ≤ 16384 C_k m^β` for `m' ≤ m` and `m ≥ 1`. -/
theorem promiseBudget_le (hk : 1 ≤ k) {m' m : ℕ} (hm : m' ≤ m) (hm1 : 1 ≤ m) :
    (promiseBudget k m' : ℝ) ≤ 16384 * dualConst k * (m : ℝ) ^ beta k := by
  have hβ : 0 ≤ beta k := by
    have := betaExp_pos (k := k)
    by_cases h2 : 2 ≤ k
    · exact (betaExp_pos h2).le
    · have : k = 1 := by omega
      subst this
      unfold beta
      norm_num
  have hC : 1 ≤ dualConst k := by
    unfold dualConst
    exact one_le_pow₀ (by nlinarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk])
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hp1 : 1 ≤ (m : ℝ) ^ beta k := Real.one_le_rpow hm1R hβ
  have hmono : (m' : ℝ) ^ beta k ≤ (m : ℝ) ^ beta k :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) hβ
  have h0 : 0 ≤ 8192 * (1 + dualConst k * (m' : ℝ) ^ beta k) := by positivity
  calc (promiseBudget k m' : ℝ) ≤ 8192 * (1 + dualConst k * (m' : ℝ) ^ beta k) :=
        Nat.floor_le h0
    _ ≤ 8192 * (dualConst k * (m : ℝ) ^ beta k + dualConst k * (m : ℝ) ^ beta k) := by
        gcongr
        nlinarith
    _ = 16384 * dualConst k * (m : ℝ) ^ beta k := by ring

/-- The cost factor `c = 4(k+1) · 16384 C_k`. -/
noncomputable def costFactor (k : ℕ) : ℝ := 4 * (k + 1) * (16384 * dualConst k)

/-- The potential `g_t = 40(k+1)² + 8(k+1)t`. -/
def gPot (k t : ℕ) : ℕ := 40 * (k + 1) ^ 2 + 8 * (k + 1) * t

/-- `s_t + (1 − 1/(4(k+1))) g_{t+1} = g_t`. -/
theorem gPot_step (k t : ℕ) :
    (sRound k t : ℝ) + (1 - 1 / (4 * (k + 1))) * gPot k (t + 1) = gPot k t := by
  unfold sRound gPot
  push_cast
  field_simp
  ring

/-- `β ≥ 1/2`. -/
theorem half_le_betaExp (hk : 2 ≤ k) : 1 / 2 ≤ betaExp k := by
  rw [betaExp_eq hk]
  have hpos := two_pow_sub_one_pos (k := k) (by omega)
  have h1 : cExp k 1 ≤ 1 / 2 := by
    unfold cExp
    rw [div_le_iff₀ hpos]
    have h2 : (2 : ℝ) ^ k = 2 * (2 * 2 ^ (k - 1 - 1)) := by
      rw [← pow_succ', ← pow_succ']; congr 1; omega
    have h3 : (1 : ℝ) ≤ 2 ^ (k - 1 - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

/-- `α^β ≤ 1 − 1/(4(k+1))` for `α = 1 − 1/(2(k+1))`. -/
theorem shrink_rpow_le (hk : 2 ≤ k) :
    ((2 * k + 1 : ℝ) / (2 * (k + 1))) ^ beta k ≤ 1 - 1 / (4 * (k + 1)) := by
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have ha0 : 0 < (2 * k + 1 : ℝ) / (2 * (k + 1)) := by positivity
  have ha1 : (2 * k + 1 : ℝ) / (2 * (k + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc ((2 * k + 1 : ℝ) / (2 * (k + 1))) ^ beta k
      ≤ ((2 * k + 1 : ℝ) / (2 * (k + 1))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (half_le_betaExp hk)
    _ = Real.sqrt ((2 * k + 1 : ℝ) / (2 * (k + 1))) := (Real.sqrt_eq_rpow _).symm
    _ ≤ 1 - 1 / (4 * (k + 1)) := by
        have hy : (0 : ℝ) ≤ 1 - 1 / (4 * (k + 1)) := by
          have : 1 / (4 * ((k : ℝ) + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        rw [Real.sqrt_le_left hy, div_le_iff₀ (by positivity)]
        have hsq : (1 - 1 / (4 * ((k : ℝ) + 1))) ^ 2 * (2 * (k + 1))
            = 2 * (k + 1) - 1 + 1 / (8 * (k + 1)) := by
          field_simp
          ring
        rw [hsq]
        have : (0 : ℝ) ≤ 1 / (8 * (k + 1)) := by positivity
        linarith

/-- The budget of a `Bool`-indexed supremum, as a real bound. -/
theorem sup_bool_le {f : Bool → ℕ} {X : ℝ} (h : ∀ b, (f b : ℝ) ≤ X) :
    ((univ.sup f : ℕ) : ℝ) ≤ X := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup univ univ_nonempty f
  rw [hb]
  exact h b

/-- **The cost of one round**: at most `length · Q + G`, if every test costs at most `Q` and every
continuation at most `G`. -/
theorem tryParts_budget (hk : 2 ≤ k) (t : ℕ) (I : Finset (Fin n))
    (cont : Finset (Fin n) → Prog (Fin n) σ (Finset (Fin n))) {Q G : ℝ} (hQ : 0 ≤ Q)
    (hG : 0 ≤ G) :
    ∀ l : List ℕ, (∀ j ∈ l, ((4 * sRound k t * promiseBudget k (restSet k I j).card : ℕ) : ℝ) ≤ Q) →
      (∀ j ∈ l, ((cont (restSet k I j)).budget : ℝ) ≤ G) →
      ((tryParts hk t I cont l).budget : ℝ) ≤ l.length * Q + G
  | [], _, _ => by
    simp only [tryParts, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    simpa [Prog.budget] using hG
  | j :: l, hq, hc => by
    have ih := tryParts_budget hk t I cont hQ hG l
      (fun j' hj' => hq j' (List.mem_cons_of_mem _ hj'))
      fun j' hj' => hc j' (List.mem_cons_of_mem _ hj')
    change ((testCall hk t (restSet k I j)
      fun b => if b then cont (restSet k I j) else tryParts hk t I cont l).budget : ℝ) ≤ _
    unfold testCall
    rw [Prog.budget_call]
    push_cast
    have hs := sup_bool_le (f := fun b => (if b then cont (restSet k I j)
      else tryParts hk t I cont l).budget) (X := l.length * Q + G) fun b => by
        cases b
        · simpa using ih
        · simp only [ite_true]
          have := hc j List.mem_cons_self
          nlinarith [mul_nonneg (Nat.cast_nonneg l.length) hQ]
    have hq0 := hq j List.mem_cons_self
    push_cast at hq0
    simp only [List.length_cons]
    push_cast
    linarith

/-- **The cost of the search program**: every path costs at most `c g_t |I|^β`. -/
theorem searchProg_budget (hk : 2 ≤ k) :
    ∀ (f t : ℕ) (I : Finset (Fin n)),
      ((searchProg (σ := σ) hk f t I).budget : ℝ)
        ≤ costFactor k * gPot k t * (I.card : ℝ) ^ beta k := by
  have hc : 0 ≤ costFactor k := by unfold costFactor dualConst; positivity
  have hβ0 : 0 ≤ beta k := (betaExp_pos hk).le
  intro f
  induction f with
  | zero =>
    intro t I
    have h0 : 0 ≤ costFactor k * gPot k t * (I.card : ℝ) ^ beta k := by positivity
    simp only [searchProg]
    split_ifs <;> simpa only [Prog.budget, Nat.cast_zero] using h0
  | succ f ih =>
    intro t I
    by_cases hsmall : I.card ≤ k
    · simp only [searchProg, hsmall, ite_true, Prog.budget, Nat.cast_zero]
      positivity
    · simp only [searchProg, hsmall, ite_false]
      have hbig : k + 1 ≤ I.card := by omega
      set m := I.card with hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hmβ : 0 ≤ (m : ℝ) ^ beta k := by positivity
      set α : ℝ := (2 * k + 1) / (2 * (k + 1))
      have hQ0 : 0 ≤ 4 * (sRound k t : ℝ) * (16384 * dualConst k * (m : ℝ) ^ beta k) := by
        unfold dualConst; positivity
      have hG0 : 0 ≤ costFactor k * gPot k (t + 1) * (α * m) ^ beta k := by
        have : 0 ≤ α * m := by positivity
        positivity
      have h := tryParts_budget hk t I (searchProg hk f (t + 1)) hQ0 hG0 (List.range (k + 1))
        (fun j hj => by
          have hj' := List.mem_range.mp hj
          have hle : (restSet k I j).card ≤ m := card_le_card (restSet_subset k I j)
          push_cast
          exact mul_le_mul_of_nonneg_left (promiseBudget_le (by omega) hle (by omega))
            (by positivity))
        (fun j hj => by
          have hj' := List.mem_range.mp hj
          have hcard := (card_restSet_le I hj' hbig).2
          refine (ih (t + 1) _).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hβ0)
            (by unfold costFactor dualConst; positivity)
          have hcR : (2 * (k + 1) : ℝ) * (restSet k I j).card ≤ (2 * k + 1) * m := by
            exact_mod_cast hcard
          rw [show α * m = (2 * k + 1) * m / (2 * (k + 1)) by ring, le_div_iff₀ (by positivity)]
          linarith)
      refine h.trans ?_
      rw [List.length_range, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      have hr := shrink_rpow_le hk
      have hstep := gPot_step k t
      have hα0 : 0 ≤ α ^ beta k := by positivity
      have hg1 : (0 : ℝ) ≤ gPot k (t + 1) := Nat.cast_nonneg _
      calc ((k + 1 : ℕ) : ℝ) * (4 * sRound k t * (16384 * dualConst k * (m : ℝ) ^ beta k))
            + costFactor k * gPot k (t + 1) * (α ^ beta k * (m : ℝ) ^ beta k)
          = costFactor k * (m : ℝ) ^ beta k * (sRound k t + α ^ beta k * gPot k (t + 1)) := by
            unfold costFactor; push_cast; ring
        _ ≤ costFactor k * (m : ℝ) ^ beta k
            * (sRound k t + (1 - 1 / (4 * (k + 1))) * gPot k (t + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hmβ)
            nlinarith
        _ = costFactor k * gPot k t * (m : ℝ) ^ beta k := by rw [hstep]; ring

end QuantumQueryProblems.KDistinctness.Upper
