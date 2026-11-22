import QuantumQueryProblems.KDistinctness.Upper.SearchProg

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: independent sampling

The probability estimates behind the random restriction of the total-function algorithm
(formalization plan, "The total function (random restriction)").

**Binomial expectations.** `bexp p c G` is `E[G(Bin(c, p))]`, defined by conditioning on the last
trial: `bexp p (c+1) G = (1 − p) bexp p c G + p bexp p c (G ∘ succ)`. It is linear and monotone
in `G`, `bexp p c (choose · m) = C(c, m) p^m` (`bexp_choose`), and
`bexp p c [· = m] = C(c, m) p^m (1 − p)^{c−m}` (`bexp_indicator`).

**Independent sampling.** `selP n p T = p^{|T|} (1 − p)^{n−|T|}` is the probability of
`T ⊆ Fin n` when every index is kept independently with probability `p`. For a labelling
`x : Fin n → τ` and per-label functions `G v` of the number `cnt x T v` of kept indices with label
`v`, the expectation of the product factorizes over the labels (`sum_selP_prod`):

    ∑_T selP n p T ∏_v G v (cnt x T v) = ∏_v E[G v (Bin(c_v, p))],    c_v = cnt x univ v.

This is the independence of the classes of equal values. It gives the total mass `1`
(`sum_selP`) and the mean size `n p` (`sum_selP_card`).

**The good scale.** `GoodSet k x T`: every value is kept at most `k` times and some value at least
`k` times; then the restriction of `x` to `T` is a positive `KBounded k` input
(`kBounded_restrict`, `kdFun_restrict`). Let `μ(p) = ∑_v C(c_v, k) p^k`.
* For `p = 2^{−i}`, `i ≥ 1`, and `μ(p) ≤ 1/2`, the good event has probability at least
  `½ 4^{−k} μ(p)` (`goodProb_ge`): the disjoint events "value `v` kept exactly `k` times, every
  other value fewer than `k` times" have probabilities `a_v ∏_{w≠v} u_w` by the product formula;
  `u_w ≥ 1 − C(c_w, k) p^k` (union bound) gives `∏_{w≠v} u_w ≥ 1 − μ ≥ ½`, and
  `a_v = C(c_v, k) p^k (1 − p)^{c_v−k} ≥ 4^{−k} C(c_v, k) p^k` because `C(c_v, k) p^k ≤ 1` forces
  `c_v − k ≤ k 2^i` and `(1 − 2^{−i})^{2^i} ≥ 1/4` (`quarter_pow_le`).
* On a positive input some scale `1 ≤ i ≤ n` has `μ ∈ (2^{−k−1}, 1/2]` (`exists_good_scale`):
  `μ(1) ≥ 1`, `μ(2^{−n}) ≤ n 2^{−n} ≤ 1/2`, and halving `p` multiplies `μ` by `2^{−k}`.
* Markov: the size cap `|T| 2^i ≤ M n` fails with probability at most `1/M` (`markov_cap`).

With `M = 8^{k+1}` the good event and the cap hold together with probability at least
`2^{−3k−2} − 2^{−3k−3} = 2^{−3k−3}` (`exists_scale_goodCap`).
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-! ## Binomial expectations -/

/-- **The binomial expectation** `E[G(Bin(c, p))]`, by conditioning on the last trial. -/
noncomputable def bexp (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, G => G 0
  | c + 1, G => (1 - p) * bexp p c G + p * bexp p c (fun j => G (j + 1))

theorem bexp_zero (p : ℝ) (G : ℕ → ℝ) : bexp p 0 G = G 0 := rfl

theorem bexp_succ (p : ℝ) (c : ℕ) (G : ℕ → ℝ) :
    bexp p (c + 1) G = (1 - p) * bexp p c G + p * bexp p c (fun j => G (j + 1)) := rfl

theorem bexp_add (p : ℝ) (c : ℕ) :
    ∀ G H : ℕ → ℝ, bexp p c (fun j => G j + H j) = bexp p c G + bexp p c H := by
  induction c with
  | zero => intro G H; rfl
  | succ c ih =>
    intro G H
    rw [bexp_succ, bexp_succ, bexp_succ, ih G H, ih (fun j => G (j + 1)) (fun j => H (j + 1))]
    ring

theorem bexp_const (p : ℝ) (c : ℕ) (a : ℝ) : bexp p c (fun _ => a) = a := by
  induction c with
  | zero => rfl
  | succ c ih => rw [bexp_succ, ih]; ring

theorem bexp_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℕ) :
    ∀ G H : ℕ → ℝ, (∀ j, G j ≤ H j) → bexp p c G ≤ bexp p c H := by
  induction c with
  | zero => intro G H h; exact h 0
  | succ c ih =>
    intro G H h
    rw [bexp_succ, bexp_succ]
    have h1 := ih G H h
    have h2 := ih (fun j => G (j + 1)) (fun j => H (j + 1)) fun j => h (j + 1)
    have hq : 0 ≤ 1 - p := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hp0]

theorem bexp_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℕ) {G : ℕ → ℝ}
    (hG : ∀ j, 0 ≤ G j) : 0 ≤ bexp p c G := by
  have := bexp_mono hp0 hp1 c (fun _ => 0) G hG
  rwa [bexp_const] at this

/-- `E[C(Bin(c, p), m)] = C(c, m) p^m`. -/
theorem bexp_choose (p : ℝ) (c : ℕ) :
    ∀ m : ℕ, bexp p c (fun j => (j.choose m : ℝ)) = (c.choose m : ℝ) * p ^ m := by
  induction c with
  | zero =>
    intro m
    rcases m with _ | m <;> simp [bexp_zero]
  | succ c ih =>
    intro m
    rw [bexp_succ, ih m]
    rcases m with _ | m
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      rw [bexp_const]
      ring
    · have h : (fun j => ((j + 1).choose (m + 1) : ℝ))
          = fun j => (j.choose m : ℝ) + (j.choose (m + 1) : ℝ) := by
        funext j
        rw [Nat.choose_succ_succ', Nat.cast_add]
      rw [h, bexp_add, ih m, ih (m + 1), Nat.choose_succ_succ', Nat.cast_add]
      ring

/-- `P(Bin(c, p) = m) = C(c, m) p^m (1 − p)^{c−m}`. -/
theorem bexp_indicator (p : ℝ) (c : ℕ) :
    ∀ m : ℕ, bexp p c (fun j => if j = m then 1 else 0)
      = (c.choose m : ℝ) * p ^ m * (1 - p) ^ (c - m) := by
  induction c with
  | zero =>
    intro m
    rcases m with _ | m <;> simp [bexp_zero]
  | succ c ih =>
    intro m
    rw [bexp_succ, ih m]
    rcases m with _ | m
    · have h : (fun j : ℕ => if j + 1 = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
        funext j; simp
      rw [h, bexp_const]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_succ]
      ring
    · have h : (fun j : ℕ => if j + 1 = m + 1 then (1 : ℝ) else 0)
          = fun j => if j = m then 1 else 0 := by
        funext j; simp
      rw [h, ih m, Nat.choose_succ_succ', Nat.cast_add]
      rcases Nat.lt_or_ge m c with hmc | hmc
      · rw [show c + 1 - (m + 1) = c - m by omega,
          show c - m = (c - (m + 1)) + 1 by omega, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : c < m + 1),
          show c + 1 - (m + 1) = c - m by omega]
        simp only [Nat.cast_zero]
        ring

/-- `P(Bin(c, p) ≥ m) ≤ C(c, m) p^m` (union bound). -/
theorem bexp_ge_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c m : ℕ) :
    bexp p c (fun j => if m ≤ j then 1 else 0) ≤ (c.choose m : ℝ) * p ^ m := by
  rw [← bexp_choose]
  refine bexp_mono hp0 hp1 c _ _ fun j => ?_
  split_ifs with h
  · exact_mod_cast Nat.choose_pos h
  · exact Nat.cast_nonneg _

/-- `P(Bin(c, p) < m) ≥ 1 − C(c, m) p^m`, and it is a probability. -/
theorem bexp_lt_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c m : ℕ) :
    0 ≤ bexp p c (fun j => if j < m then 1 else 0) ∧
      bexp p c (fun j => if j < m then 1 else 0) ≤ 1 ∧
      1 - (c.choose m : ℝ) * p ^ m ≤ bexp p c (fun j => if j < m then 1 else 0) := by
  have hsum : bexp p c (fun j => if j < m then 1 else 0)
      + bexp p c (fun j => if m ≤ j then 1 else 0) = 1 := by
    rw [← bexp_add]
    have h : (fun j => (if j < m then (1 : ℝ) else 0) + if m ≤ j then 1 else 0)
        = fun _ => 1 := by
      funext j
      by_cases hj : j < m
      · simp [hj, not_le.mpr hj]
      · simp [hj, not_lt.mp hj]
    rw [h, bexp_const]
  have hge0 : 0 ≤ bexp p c (fun j => if m ≤ j then 1 else 0) :=
    bexp_nonneg hp0 hp1 c fun j => by split_ifs <;> norm_num
  have hlt0 : 0 ≤ bexp p c (fun j => if j < m then 1 else 0) :=
    bexp_nonneg hp0 hp1 c fun j => by split_ifs <;> norm_num
  have hle := bexp_ge_le hp0 hp1 c m
  exact ⟨hlt0, by linarith, by linarith⟩

/-! ## Independent sampling -/

section Sampling

variable {n : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The number of indices of `T` with label `v`. -/
def cnt (x : Fin n → τ) (T : Finset (Fin n)) (v : τ) : ℕ := (T.filter (fun i => x i = v)).card

theorem cnt_insert (x : Fin n → τ) {a : Fin n} {T : Finset (Fin n)} (ha : a ∉ T) (v : τ) :
    cnt x (insert a T) v = cnt x T v + if x a = v then 1 else 0 := by
  unfold cnt
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h' => ha (mem_filter.mp h').1]
  · rw [add_zero]

/-- **The product formula** on the subsets of `s`. -/
theorem sum_powerset_prod (x : Fin n → τ) (p : ℝ) (s : Finset (Fin n)) :
    ∀ G : τ → ℕ → ℝ, ∑ T ∈ s.powerset,
        p ^ T.card * (1 - p) ^ (s.card - T.card) * ∏ v, G v (cnt x T v)
      = ∏ v, bexp p (cnt x s v) (G v) := by
  induction s using Finset.induction_on with
  | empty =>
    intro G
    simp [cnt, bexp_zero]
  | insert a s ha ih =>
    intro G
    rw [sum_powerset_insert ha]
    let G' : τ → ℕ → ℝ := fun v j => G v (j + if x a = v then 1 else 0)
    have h1 : ∀ T ∈ s.powerset,
        p ^ T.card * (1 - p) ^ ((insert a s).card - T.card) * ∏ v, G v (cnt x T v)
          = (1 - p) * (p ^ T.card * (1 - p) ^ (s.card - T.card) * ∏ v, G v (cnt x T v)) := by
      intro T hT
      have hc := card_le_card (mem_powerset.mp hT)
      rw [card_insert_of_notMem ha, show s.card + 1 - T.card = (s.card - T.card) + 1 by omega,
        pow_succ]
      ring
    have h2 : ∀ T ∈ s.powerset,
        p ^ (insert a T).card * (1 - p) ^ ((insert a s).card - (insert a T).card)
            * ∏ v, G v (cnt x (insert a T) v)
          = p * (p ^ T.card * (1 - p) ^ (s.card - T.card) * ∏ v, G' v (cnt x T v)) := by
      intro T hT
      have hTs := mem_powerset.mp hT
      have haT : a ∉ T := fun h => ha (hTs h)
      rw [card_insert_of_notMem haT, card_insert_of_notMem ha,
        show s.card + 1 - (T.card + 1) = s.card - T.card by omega, pow_succ]
      simp only [cnt_insert x haT, G']
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum, ih G, ih G']
    have hca : ∀ v, cnt x (insert a s) v = cnt x s v + if x a = v then 1 else 0 :=
      cnt_insert x ha
    have hrest : ∀ v ∈ univ.erase (x a),
        bexp p (cnt x (insert a s) v) (G v) = bexp p (cnt x s v) (G v) := by
      intro v hv
      have hne : x a ≠ v := fun h => (mem_erase.mp hv).1 h.symm
      simp only [hca v, hne, ↓reduceIte, add_zero]
    have hrest' : ∀ v ∈ univ.erase (x a),
        bexp p (cnt x s v) (G' v) = bexp p (cnt x s v) (G v) := by
      intro v hv
      have hne : x a ≠ v := fun h => (mem_erase.mp hv).1 h.symm
      simp only [G', hne, ↓reduceIte, add_zero]
    rw [← mul_prod_erase univ _ (mem_univ (x a)), ← mul_prod_erase univ _ (mem_univ (x a)),
      ← mul_prod_erase univ _ (mem_univ (x a)), prod_congr rfl hrest, prod_congr rfl hrest',
      hca (x a)]
    simp only [G', ↓reduceIte, bexp_succ]
    ring

/-- **Independent sampling**: the probability of `T` when every index is kept independently with
probability `p`. -/
noncomputable def selP (n : ℕ) (p : ℝ) (T : Finset (Fin n)) : ℝ :=
  p ^ T.card * (1 - p) ^ (n - T.card)

theorem selP_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (Fin n)) :
    0 ≤ selP n p T := by
  unfold selP
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- **The product formula**: the classes of equal labels are independent. -/
theorem sum_selP_prod (x : Fin n → τ) (p : ℝ) (G : τ → ℕ → ℝ) :
    ∑ T, selP n p T * ∏ v, G v (cnt x T v) = ∏ v, bexp p (cnt x univ v) (G v) := by
  have h := sum_powerset_prod x p univ G
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  exact h

end Sampling

variable {n : ℕ}

/-- The size of `T` as the count of the constant labelling. -/
theorem cnt_unit (T : Finset (Fin n)) (u : Unit) : cnt (fun _ : Fin n => ()) T u = T.card := by
  unfold cnt
  congr 1
  exact filter_true_of_mem fun _ _ => rfl

/-- Independent sampling has total mass one. -/
theorem sum_selP (p : ℝ) : ∑ T : Finset (Fin n), selP n p T = 1 := by
  have h := sum_selP_prod (fun _ : Fin n => ()) p fun _ _ => 1
  simp only [prod_const_one, mul_one] at h
  rw [h, Fintype.prod_unique, bexp_const]

/-- The mean size of an independent sample is `n p`. -/
theorem sum_selP_card (p : ℝ) : ∑ T : Finset (Fin n), selP n p T * T.card = n * p := by
  have h := sum_selP_prod (fun _ : Fin n => ()) p fun _ j => (j : ℝ)
  simp only [Fintype.prod_unique, cnt_unit] at h
  rw [h]
  have h1 := bexp_choose p n 1
  simp only [Nat.choose_one_right, pow_one] at h1
  rw [card_univ, Fintype.card_fin, h1]

/-- **Markov**: the size cap `|T| 2^i ≤ M n` fails with probability at most `1/M`. -/
theorem markov_cap (i M : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    ∑ T : Finset (Fin n), selP n ((1 / 2) ^ i) T * (if T.card * 2 ^ i ≤ M * n then 0 else 1)
      ≤ 1 / M := by
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hMn : (0 : ℝ) < M * n := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have hpt : ∀ T : Finset (Fin n), selP n ((1 / 2) ^ i) T
      * (if T.card * 2 ^ i ≤ M * n then 0 else 1)
      ≤ selP n ((1 / 2) ^ i) T * T.card * (2 ^ i / (M * n)) := by
    intro T
    have hs := selP_nonneg hp0 hp1 T
    split_ifs with hT
    · rw [mul_zero]; positivity
    · push Not at hT
      have : (M * n : ℝ) < T.card * 2 ^ i := by exact_mod_cast hT
      have h1 : 1 ≤ (T.card : ℝ) * (2 ^ i / (M * n)) := by
        rw [← mul_div_assoc, le_div_iff₀ hMn]; linarith
      nlinarith
  calc _ ≤ ∑ T : Finset (Fin n), selP n ((1 / 2) ^ i) T * T.card * (2 ^ i / (M * n)) :=
        sum_le_sum fun T _ => hpt T
    _ = (n * (1 / 2) ^ i) * (2 ^ i / (M * n)) := by rw [← sum_mul, sum_selP_card]
    _ = 1 / M := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
        rw [← mul_pow]; norm_num

/-! ## The good scale -/

variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The good event**: every value is kept at most `k` times and some value at least `k` times. -/
def GoodSet (k : ℕ) (x : Fin n → σ) (T : Finset (Fin n)) : Prop :=
  (∀ v, cnt x T v ≤ k) ∧ ∃ v, k ≤ cnt x T v

instance (k : ℕ) (x : Fin n → σ) : DecidablePred (GoodSet k x) := fun T => by
  unfold GoodSet; infer_instance

/-- The counts of a restriction are the counts of the index set. -/
theorem card_filter_restrict (x : Fin n → σ) (T : Finset (Fin n)) (v : σ) :
    (univ.filter (fun j : Fin T.card => (x ∘ enum T) j = v)).card = cnt x T v := by
  unfold cnt
  rw [← card_map ⟨enum T, enum_injective T⟩]
  congr 1
  ext t
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.comp_apply,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨enum_mem T l, hl⟩
  · rintro ⟨ht, hv⟩
    obtain ⟨l, rfl⟩ := exists_enum_eq ht
    exact ⟨l, hv, rfl⟩

/-- On the good event the restriction is `KBounded k`. -/
theorem kBounded_restrict {x : Fin n → σ} {T : Finset (Fin n)} (h : GoodSet k x T) :
    KBounded k (x ∘ enum T) := by
  intro i
  rw [card_filter_restrict]
  exact h.1 _

/-- On the good event the restriction is positive. -/
theorem kdFun_restrict {x : Fin n → σ} {T : Finset (Fin n)} (h : GoodSet k x T) :
    kdFun k (x ∘ enum T) = true := by
  obtain ⟨v, hv⟩ := h.2
  exact kdFun_eq_true_of_le_card (v := v) (by rw [card_filter_restrict]; exact hv)

/-- The good event needs a nonempty sample (`k ≥ 1`). -/
theorem GoodSet.nonempty (hk : 1 ≤ k) {x : Fin n → σ} {T : Finset (Fin n)} (h : GoodSet k x T) :
    T.Nonempty := by
  obtain ⟨v, hv⟩ := h.2
  rw [← card_pos]
  exact lt_of_lt_of_le (by omega) (hv.trans (card_filter_le _ _))

/-- `μ(p) = ∑_v C(c_v, k) p^k`, the expected number of kept `k`-subsets of equal values. -/
noncomputable def muK (k : ℕ) (x : Fin n → σ) (p : ℝ) : ℝ :=
  ∑ v, ((cnt x univ v).choose k : ℝ) * p ^ k

theorem muK_nonneg (x : Fin n → σ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ muK k x p :=
  sum_nonneg fun v _ => by positivity

/-- `(1 − 2^{−i})^{c−k} ≥ 4^{−k}` when `C(c, k) 2^{−ik} ≤ 1`, `i ≥ 1`. -/
theorem quarter_pow_le (hk : 1 ≤ k) {c i : ℕ} (hi : 1 ≤ i)
    (h : (c.choose k : ℝ) * ((1 / 2) ^ i) ^ k ≤ 1) :
    (1 / 4 : ℝ) ^ k ≤ (1 - (1 / 2) ^ i) ^ (c - k) := by
  set p : ℝ := (1 / 2) ^ i with hp
  have hp0 : 0 < p := by positivity
  have hp2 : 0 < (2 : ℝ) ^ i := by positivity
  have hpinv : p * 2 ^ i = 1 := by rw [hp, ← mul_pow]; norm_num
  have hp1 : p ≤ 1 / 2 := by
    rw [hp]
    calc ((1 : ℝ) / 2) ^ i ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
      _ = 1 / 2 := pow_one _
  -- `(c + 1 − k) p ≤ k`.
  have hchoose := Nat.pow_le_choose (α := ℝ) k c
  have hfact : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hlin : ((c + 1 - k : ℕ) : ℝ) * p ≤ k := by
    have h1 : (((c + 1 - k : ℕ) : ℝ) * p) ^ k ≤ (k : ℝ) ^ k := by
      rw [mul_pow]
      have h2 : ((c + 1 - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (c.choose k : ℝ) := by
        rw [div_le_iff₀ hfpos] at hchoose; linarith
      calc ((c + 1 - k : ℕ) : ℝ) ^ k * p ^ k ≤ (k.factorial : ℝ) * (c.choose k : ℝ) * p ^ k :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (k.factorial : ℝ) * ((c.choose k : ℝ) * p ^ k) := by ring
        _ ≤ (k.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left h hfpos.le
        _ ≤ (k : ℝ) ^ k := by rw [mul_one]; exact hfact
    exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by omega)).mp h1
  -- `c − k ≤ k 2^i`.
  have hck : c - k ≤ k * 2 ^ i := by
    have h1 : ((c + 1 - k : ℕ) : ℝ) ≤ k * 2 ^ i := by
      have := mul_le_mul_of_nonneg_right hlin hp2.le
      rwa [mul_assoc, hpinv, mul_one] at this
    have h2 : c + 1 - k ≤ k * 2 ^ i := by exact_mod_cast h1
    omega
  -- `(1 − p)^{2^i} ≥ 1/4`.
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ (1 - p) ^ 2 ^ (i - 1) := by
    have hb := one_add_mul_le_pow (a := -p) (by linarith) (2 ^ (i - 1))
    have he : ((2 ^ (i - 1) : ℕ) : ℝ) * p = 1 / 2 := by
      have : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      push_cast
      have : (2 : ℝ) ^ (i - 1) * p * 2 = 1 := by rw [← hpinv, this]; ring
      linarith
    rw [show 1 + -p = 1 - p by ring] at hb
    have : 1 + ((2 ^ (i - 1) : ℕ) : ℝ) * -p = 1 / 2 := by rw [mul_neg, he]; norm_num
    linarith
  have hquarter : (1 / 4 : ℝ) ≤ (1 - p) ^ 2 ^ i := by
    have : (2 : ℕ) ^ i = 2 ^ (i - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [this, pow_mul]
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ ((1 - p) ^ 2 ^ (i - 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
  calc (1 / 4 : ℝ) ^ k ≤ ((1 - p) ^ 2 ^ i) ^ k := pow_le_pow_left₀ (by norm_num) hquarter k
    _ = (1 - p) ^ (k * 2 ^ i) := by rw [← pow_mul, mul_comm]
    _ ≤ (1 - p) ^ (c - k) := pow_le_pow_of_le_one hq0 hq1 hck

/-- `∏ u_w ≥ 1 − ∑ m_w` for `0 ≤ u_w ≤ 1`, `u_w ≥ 1 − m_w`, `m_w ≥ 0`. -/
theorem one_sub_sum_le_prod {α : Type} (s : Finset α) (u m : α → ℝ) (hu0 : ∀ a ∈ s, 0 ≤ u a)
    (hu1 : ∀ a ∈ s, u a ≤ 1) (hum : ∀ a ∈ s, 1 - m a ≤ u a) (hm : ∀ a ∈ s, 0 ≤ m a) :
    1 - ∑ a ∈ s, m a ≤ ∏ a ∈ s, u a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have ih' := ih (fun a ha => hu0 a (mem_insert_of_mem ha))
      (fun a ha => hu1 a (mem_insert_of_mem ha)) (fun a ha => hum a (mem_insert_of_mem ha))
      fun a ha => hm a (mem_insert_of_mem ha)
    have hS : 0 ≤ ∑ a ∈ s, m a := sum_nonneg fun a ha => hm a (mem_insert_of_mem ha)
    have hb0 := hu0 b (mem_insert_self b s)
    have hb1 := hu1 b (mem_insert_self b s)
    have hbm := hum b (mem_insert_self b s)
    nlinarith [mul_le_mul_of_nonneg_left ih' hb0]

/-- **The good event has probability at least `½ 4^{−k} μ(p)`** at `p = 2^{−i}`, `i ≥ 1`, when
`μ(p) ≤ 1/2`. -/
theorem goodProb_ge (hk : 1 ≤ k) (x : Fin n → σ) {i : ℕ} (hi : 1 ≤ i)
    (hμ : muK k x ((1 / 2) ^ i) ≤ 1 / 2) :
    1 / 2 * (1 / 4) ^ k * muK k x ((1 / 2) ^ i)
      ≤ ∑ T, selP n ((1 / 2) ^ i) T * (if GoodSet k x T then 1 else 0) := by
  set p : ℝ := (1 / 2) ^ i with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set c : σ → ℕ := fun v => cnt x univ v with hc
  -- The event "value `v` kept exactly `k` times, every other value fewer than `k` times".
  let E : σ → σ → ℕ → Prop := fun v w j => (w = v ∧ j = k) ∨ (w ≠ v ∧ j < k)
  have hpt : ∀ T : Finset (Fin n),
      ∑ v, ∏ w, (if E v w (cnt x T w) then (1 : ℝ) else 0) ≤ if GoodSet k x T then 1 else 0 := by
    intro T
    simp only [prod_boole, mem_univ, true_implies]
    rw [sum_boole]
    have hle1 : (univ.filter fun v => ∀ w, E v w (cnt x T w)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      by_contra hab
      rcases ha b with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hab h1.symm
      · rcases hb b with ⟨-, h3⟩ | ⟨h4, -⟩
        · omega
        · exact h4 rfl
    split_ifs with hg
    · exact_mod_cast hle1
    · have h0 : (univ.filter fun v => ∀ w, E v w (cnt x T w)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro v _ hv
        apply hg
        refine ⟨fun w => ?_, v, ?_⟩
        · rcases hv w with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
        · rcases hv v with ⟨-, h⟩ | ⟨h, -⟩
          · omega
          · exact absurd rfl h
      rw [h0, card_empty, Nat.cast_zero]
  -- Lower bound by the sum over `v` of the product formula.
  have hsum : ∑ v, ∏ w, bexp p (c w) (fun j => if E v w j then 1 else 0)
      ≤ ∑ T, selP n p T * (if GoodSet k x T then 1 else 0) := by
    have : ∀ v, ∏ w, bexp p (c w) (fun j => if E v w j then 1 else 0)
        = ∑ T, selP n p T * ∏ w, (if E v w (cnt x T w) then (1 : ℝ) else 0) := fun v =>
      (sum_selP_prod x p fun w j => if E v w j then 1 else 0).symm
    simp only [this]
    rw [sum_comm]
    refine sum_le_sum fun T _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hpt T) (selP_nonneg hp0 hp1 T)
  -- Each product: `a_v ∏_{w ≠ v} u_w ≥ a_v (1 − μ) ≥ a_v / 2`.
  set μv : σ → ℝ := fun w => ((c w).choose k : ℝ) * p ^ k with hμv
  have hμv0 : ∀ w, 0 ≤ μv w := fun w => by positivity
  have hμsum : ∑ w, μv w = muK k x p := rfl
  have hfactor : ∀ v, ∏ w, bexp p (c w) (fun j => if E v w j then 1 else 0)
      = bexp p (c v) (fun j => if j = k then 1 else 0)
        * ∏ w ∈ univ.erase v, bexp p (c w) (fun j => if j < k then 1 else 0) := by
    intro v
    rw [← mul_prod_erase univ _ (mem_univ v)]
    congr 1
    · congr 1
      funext j
      simp only [E, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    · refine prod_congr rfl fun w hw => ?_
      have hwv : w ≠ v := (mem_erase.mp hw).1
      congr 1
      funext j
      simp only [E, hwv, false_and, ne_eq, not_false_eq_true, true_and, false_or]
  have hav : ∀ v, (1 / 4 : ℝ) ^ k * μv v ≤ bexp p (c v) (fun j => if j = k then 1 else 0) := by
    intro v
    rw [bexp_indicator]
    by_cases hkc : k ≤ c v
    · have hμ1 : μv v ≤ 1 := by
        have := single_le_sum (fun w _ => hμv0 w) (mem_univ v)
        rw [hμsum] at this
        linarith
      have hq := quarter_pow_le hk hi hμ1
      have : 0 ≤ ((c v).choose k : ℝ) * p ^ k := hμv0 v
      calc (1 / 4 : ℝ) ^ k * μv v = μv v * (1 / 4) ^ k := mul_comm _ _
        _ ≤ ((c v).choose k : ℝ) * p ^ k * (1 - p) ^ (c v - k) :=
            mul_le_mul_of_nonneg_left hq this
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [μv, Nat.choose_eq_zero_of_lt (by omega : c v < k)]
  have hprod : ∀ v, 1 / 2 ≤ ∏ w ∈ univ.erase v, bexp p (c w) (fun j => if j < k then 1 else 0) := by
    intro v
    have h := one_sub_sum_le_prod (univ.erase v)
      (fun w => bexp p (c w) (fun j => if j < k then 1 else 0)) μv
      (fun w _ => (bexp_lt_bounds hp0 hp1 (c w) k).1)
      (fun w _ => (bexp_lt_bounds hp0 hp1 (c w) k).2.1)
      (fun w _ => (bexp_lt_bounds hp0 hp1 (c w) k).2.2) fun w _ => hμv0 w
    have hle : ∑ w ∈ univ.erase v, μv w ≤ muK k x p := by
      rw [← hμsum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun w _ _ => hμv0 w
    linarith
  calc 1 / 2 * (1 / 4) ^ k * muK k x p = ∑ v, 1 / 2 * ((1 / 4) ^ k * μv v) := by
        rw [← hμsum, mul_sum]; exact sum_congr rfl fun v _ => by ring
    _ ≤ ∑ v, ∏ w, bexp p (c w) (fun j => if E v w j then 1 else 0) := by
        refine sum_le_sum fun v _ => ?_
        rw [hfactor v]
        have ha0 : 0 ≤ bexp p (c v) (fun j => if j = k then 1 else 0) :=
          bexp_nonneg hp0 hp1 _ fun j => by split_ifs <;> norm_num
        nlinarith [hav v, hprod v]
    _ ≤ _ := hsum

/-- `μ(2^{−(i+1)}) = 2^{−k} μ(2^{−i})`. -/
theorem muK_succ (x : Fin n → σ) (i : ℕ) :
    muK k x ((1 / 2) ^ (i + 1)) = (1 / 2) ^ k * muK k x ((1 / 2) ^ i) := by
  unfold muK
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pow_succ, mul_pow]
  ring

/-- **The good scale**: on a positive input (`k ≥ 1`) some scale `1 ≤ i ≤ n` has
`μ(2^{−i}) ∈ (2^{−k−1}, 1/2]`. -/
theorem exists_good_scale (hk : 1 ≤ k) (x : Fin n → σ) (hx : kdFun k x = true) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ (1 / 2 : ℝ) ^ (k + 1) < muK k x ((1 / 2) ^ i) ∧
      muK k x ((1 / 2) ^ i) ≤ 1 / 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_le_card_of_kdFun_eq_true hk hx
  have hn : 1 ≤ n := by have := i₀.isLt; omega
  -- `μ(1) ≥ 1`.
  have h0 : 1 ≤ muK k x ((1 / 2) ^ 0) := by
    unfold muK
    have h1 : (1 : ℝ) ≤ ((cnt x univ (x i₀)).choose k : ℝ) * ((1 / 2) ^ 0) ^ k := by
      simp only [pow_zero, one_pow, mul_one]
      exact_mod_cast Nat.choose_pos hi₀
    exact h1.trans (single_le_sum (f := fun v => ((cnt x univ v).choose k : ℝ) * ((1 / 2) ^ 0) ^ k)
      (fun v _ => by positivity) (mem_univ (x i₀)))
  -- `μ(2^{−n}) ≤ n 2^{−n} ≤ 1/2`.
  have hN : muK k x ((1 / 2) ^ n) ≤ 1 / 2 := by
    set p : ℝ := (1 / 2) ^ n with hp
    have hp0 : 0 ≤ p := by positivity
    have hnp : (n : ℝ) * p ≤ 1 / 2 := by
      have h2 : 2 * n ≤ 2 ^ n := by
        have := Nat.lt_two_pow_self (n := n - 1)
        have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        omega
      have h2R : (2 * n : ℝ) ≤ 2 ^ n := by exact_mod_cast h2
      have hpinv : p * 2 ^ n = 1 := by rw [hp, ← mul_pow]; norm_num
      nlinarith
    have hcn : ∀ v, cnt x univ v ≤ n := fun v => by
      unfold cnt
      calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
        _ = n := by rw [card_univ, Fintype.card_fin]
    have hsumc : ∑ v, (cnt x univ v : ℝ) = n := by
      have := card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ)
        (fun _ _ => mem_coe.mpr (mem_univ _))
      rw [card_univ, Fintype.card_fin] at this
      unfold cnt
      exact_mod_cast this.symm
    calc muK k x p ≤ ∑ v, (cnt x univ v : ℝ) * ((n : ℝ) ^ (k - 1) * p ^ k) := by
          refine sum_le_sum fun v _ => ?_
          have h1 : ((cnt x univ v).choose k : ℝ) ≤ (cnt x univ v : ℝ) ^ k := by
            exact_mod_cast Nat.choose_le_pow _ _
          have h2 : (cnt x univ v : ℝ) ^ k ≤ (cnt x univ v : ℝ) * (n : ℝ) ^ (k - 1) := by
            have : (cnt x univ v : ℝ) ^ k = (cnt x univ v : ℝ) * (cnt x univ v : ℝ) ^ (k - 1) := by
              rw [← pow_succ']; congr 1; omega
            rw [this]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcn v) _)
              (Nat.cast_nonneg _)
          calc ((cnt x univ v).choose k : ℝ) * p ^ k ≤ (cnt x univ v : ℝ) ^ k * p ^ k :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (cnt x univ v : ℝ) * (n : ℝ) ^ (k - 1) * p ^ k :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = _ := by ring
      _ = (n : ℝ) * ((n : ℝ) ^ (k - 1) * p ^ k) := by rw [← sum_mul, hsumc]
      _ = ((n : ℝ) * p) ^ k := by
          rw [mul_pow, ← mul_assoc, ← pow_succ']; congr 2; omega
      _ ≤ (n : ℝ) * p := pow_le_of_le_one (by positivity) (by linarith) (by omega)
      _ ≤ 1 / 2 := hnp
  -- The first scale with `μ ≤ 1/2`.
  have hex : ∃ i, muK k x ((1 / 2) ^ i) ≤ 1 / 2 := ⟨n, hN⟩
  classical
  set i := Nat.find hex with hi
  have hi_spec : muK k x ((1 / 2) ^ i) ≤ 1 / 2 := Nat.find_spec hex
  have hin : i ≤ n := Nat.find_min' hex hN
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [this] at hi_spec
    linarith
  have hprev : 1 / 2 < muK k x ((1 / 2) ^ (i - 1)) := by
    have := Nat.find_min hex (show i - 1 < i by omega)
    push Not at this
    exact this
  refine ⟨i, hi1, hin, ?_, hi_spec⟩
  have hs := muK_succ (k := k) x (i - 1)
  rw [show i - 1 + 1 = i by omega] at hs
  rw [hs, pow_succ]
  have : (0 : ℝ) < (1 / 2) ^ k := by positivity
  nlinarith

/-- **The good event and the size cap together**: on a positive input some scale `i ≤ n` has
probability at least `2^{−3k−3}` that the sample is good and `|T| 2^i ≤ 8^{k+1} n`. -/
theorem exists_scale_goodCap (hk : 1 ≤ k) (x : Fin n → σ) (hx : kdFun k x = true) :
    ∃ i, i ≤ n ∧ (1 / 2 : ℝ) ^ (3 * k + 3) ≤ ∑ T, selP n ((1 / 2) ^ i) T *
      (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0) := by
  obtain ⟨i, hi1, hin, hlow, hup⟩ := exists_good_scale hk x hx
  refine ⟨i, hin, ?_⟩
  have hn : 1 ≤ n := by omega
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hg := goodProb_ge hk x hi1 hup
  have hm := markov_cap (n := n) i (8 ^ (k + 1)) (Nat.one_le_pow _ _ (by norm_num)) hn
  have hpt : ∀ T : Finset (Fin n),
      selP n ((1 / 2) ^ i) T * (if GoodSet k x T then 1 else 0)
        - selP n ((1 / 2) ^ i) T * (if T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 0 else 1)
      ≤ selP n ((1 / 2) ^ i) T *
        (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0) := by
    intro T
    have hs := selP_nonneg hp0 hp1 T
    by_cases h1 : GoodSet k x T <;> by_cases h2 : T.card * 2 ^ i ≤ 8 ^ (k + 1) * n <;>
      simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero, sub_zero,
        zero_sub, sub_self, le_refl]
    linarith
  have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
  rw [sum_sub_distrib] at hsum
  have hM : ((8 ^ (k + 1) : ℕ) : ℝ) = 8 ^ (k + 1) := by push_cast; ring
  rw [hM] at hm
  have hconst : (1 / 2 : ℝ) ^ (3 * k + 3) ≤ 1 / 2 * (1 / 4) ^ k * (1 / 2) ^ (k + 1)
      - 1 / 8 ^ (k + 1) := by
    have h8 : (1 : ℝ) / 8 ^ (k + 1) = (1 / 2) ^ (3 * k + 3) := by
      rw [one_div, ← inv_pow, show (3 * k + 3) = 3 * (k + 1) by ring, pow_mul]; norm_num
    have h4 : (1 / 2 : ℝ) * (1 / 4) ^ k * (1 / 2) ^ (k + 1) = 2 * (1 / 2) ^ (3 * k + 3) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul,
        show 3 * k + 3 = 1 + (2 * k + (k + 1)) + 1 by ring, pow_add, pow_add, pow_add]
      ring
    rw [h8, h4]; linarith
  have hlow' : 1 / 2 * (1 / 4) ^ k * (1 / 2) ^ (k + 1)
      ≤ 1 / 2 * (1 / 4 : ℝ) ^ k * muK k x ((1 / 2) ^ i) := by
    have : (0 : ℝ) ≤ 1 / 2 * (1 / 4) ^ k := by positivity
    exact mul_le_mul_of_nonneg_left hlow.le this
  linarith

end QuantumQueryProblems.KDistinctness.Upper
