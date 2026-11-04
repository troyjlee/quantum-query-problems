import QuantumQueryProblems.Triangle.Lower.Distributions

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Stars, sampled degrees and the degree tail

Notation of Cornelissen–Gilani–Zhou [CGZ, Section 5.2].  The **star** `st(w)` of a vertex is the
set of host edges at `w` (`star G w`), so `|st(w)| = deg_G(w) ≤ Δ`.  In an input `x`,
`d_w(x) = ∑_{i ∈ st(w)} xᵢ` counts the present edges at `w` (`degIn G x w`).  The maximum of these
counts is `d*(x)` (`maxDegIn G x`), and the threshold is `d₀ = ⌈8Δp⌉` (`d0 G q`).

* **(5.16)**: if `Δp ≥ 1`, then `d₀ ≤ 9Δp`, and with `100Δp² ≤ 1` also `pd₀ ≤ 9/100`.
* **Exponential moment**: under the product distribution,
  `ν(d_w ≥ 8Δp) ≤ exp(−(8 log 8 − 7)Δp)`.  This is Markov's inequality for `8^{d_w}`, with
  `E 8^{d_w} = (1 + 7p)^{deg w} ≤ e^{7pΔ}`.
* **(5.17)**: by domination (the library's `CondBern.probOf_le_prior`, the consequence of Lemma
  5.2) and a union bound over the at most `2m` nonisolated vertices,
  `μ₋(d* > d₀) ≤ b := min{1, 2m exp(−c_tail Δp)}` with `c_tail = 8 log 8 − 7`.
  Here `m = |E(G)|`.

## Main definitions

* `star G w`, `degIn G x w`, `maxDegIn G x`, `d0 G q`, `cTail`, `bExc G q`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density)

/-- **The star** `st(w)`: the host edges at the vertex `w`. -/
def star (w : V) : Finset (Coord G) := Finset.univ.filter fun i => w ∈ (i.1 : Sym2 V)

/-- `|st(w)| = deg_G(w)`. -/
theorem card_star (w : V) : (star G w).card = G.degree w := by
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp only [star, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, hi⟩
  · rintro ⟨he, hw⟩
    exact ⟨⟨e, he⟩, hw, rfl⟩

/-- **The sampled degree** `d_w(x)`: the number of present edges at `w` in the input `x`. -/
def degIn (x : Coord G → Bool) (w : V) : ℕ := ((star G w).filter fun i => x i = true).card

/-- **The maximum sampled degree** `d*(x) = max_w d_w(x)`. -/
def maxDegIn (x : Coord G → Bool) : ℕ := Finset.univ.sup fun w => degIn G x w

/-- **The degree threshold** `d₀ = ⌈8Δp⌉`. -/
noncomputable def d0 : ℕ := ⌈8 * (G.maxDegree : ℝ) * q.p⌉₊

/-- The tail exponent `c_tail = 8 log 8 − 7`. -/
noncomputable def cTail : ℝ := 8 * Real.log 8 - 7

/-- **The exceptional probability** `b = min{1, 2m exp(−c_tail Δp)}`, where `m = |E(G)|`. -/
noncomputable def bExc : ℝ :=
  min 1 (2 * (G.edgeFinset.card : ℝ) * Real.exp (-(cTail * G.maxDegree * q.p)))

theorem cTail_pos : 0 < cTail := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h2
  unfold cTail
  rw [h8]
  linarith

theorem bExc_nonneg : 0 ≤ bExc G q :=
  le_min zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)

/-- **(5.16)**, first part: `d₀ ≤ 9Δp` when `Δp ≥ 1`. -/
theorem d0_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p) : (d0 G q : ℝ) ≤ 9 * G.maxDegree * q.p := by
  have h0 : 0 ≤ 8 * (G.maxDegree : ℝ) * q.p := by
    have := q.pos
    positivity
  have := Nat.ceil_lt_add_one h0
  unfold d0
  linarith

/-- **(5.16)**, second part: `p d₀ ≤ 9/100` when `Δp ≥ 1` and `100Δp² ≤ 1`. -/
theorem p_mul_d0_le (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) : q.p * d0 G q ≤ 9 / 100 := by
  have := mul_le_mul_of_nonneg_left (d0_le G q h1) q.pos.le
  nlinarith

/-! ## Helpers for the degree tail -/

/-- The prior mass is the product Bernoulli mass. -/
private lemma prior_mass_eq (x : Coord G → Bool) : (prior G q).mass x = bernMass q.p x := rfl

/-- `8^{d_w(x)}` as a product over the coordinates. -/
private lemma eight_pow_degIn (x : Coord G → Bool) (w : V) :
    (8 : ℝ) ^ degIn G x w = ∏ i, if i ∈ star G w ∧ x i = true then 8 else 1 := by
  rw [← Finset.prod_filter, Finset.prod_const, degIn]
  congr 2
  ext i
  simp

/-- **The exponential moment** `E_ν 8^{d_w} = (1 + 7p)^{deg w}`. -/
private lemma sum_bernMass_mul_eight_pow (w : V) :
    ∑ x : Coord G → Bool, bernMass q.p x * (8 : ℝ) ^ degIn G x w
      = (1 + 7 * q.p) ^ G.degree w := by
  have h : ∀ x : Coord G → Bool, bernMass q.p x * (8 : ℝ) ^ degIn G x w
      = ∏ i, (if x i then q.p else 1 - q.p) * (if i ∈ star G w ∧ x i = true then 8 else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, bernMass, eight_pow_degIn]
  have h2 : ∀ i, (∑ b : Bool, (if b then q.p else 1 - q.p) *
      (if i ∈ star G w ∧ b = true then 8 else 1)) = if i ∈ star G w then 1 + 7 * q.p else 1 := by
    intro i
    by_cases hi : i ∈ star G w
    · simp [hi]
      ring
    · simp [hi]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Fintype.prod_sum
    (fun i (b : Bool) => (if b then q.p else 1 - q.p) *
      (if i ∈ star G w ∧ b = true then 8 else 1)),
    Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, card_star]

/-- The union bound. -/
private lemma probOf_le_sum' {Ω J : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (N : Finset J) (E : J → Ω → Prop) [∀ j, DecidablePred (E j)] {s : Ω → Prop}
    [DecidablePred s] (hs : ∀ ω, s ω → ∃ j ∈ N, E j ω) :
    ρ.probOf s ≤ ∑ j ∈ N, ρ.probOf (E j) := by
  unfold FinDist.probOf
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn : ∀ j ∈ N, 0 ≤ if E j ω then ρ.mass ω else 0 := fun j _ => by
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]
  split_ifs with h
  · obtain ⟨j, hj, hE⟩ := hs ω h
    calc ρ.mass ω = if E j ω then ρ.mass ω else 0 := (ite_eq_left hE).symm
      _ ≤ _ := Finset.single_le_sum hnn hj
  · exact Finset.sum_nonneg hnn

/-- An edge has at most two endpoints. -/
private lemma card_filter_mem_sym2_le (e : Sym2 V) :
    (Finset.univ.filter fun w => w ∈ e).card ≤ 2 := by
  induction e using Sym2.ind with
  | h a b =>
    calc _ ≤ ({a, b} : Finset V).card := Finset.card_le_card fun w hw => by simpa using hw
      _ ≤ 2 := Finset.card_le_two

/-- At most `2m` vertices are nonisolated. -/
private lemma card_nonisolated_le :
    ((Finset.univ.filter fun w => 0 < G.degree w).card : ℝ) ≤ 2 * G.edgeFinset.card := by
  have h1 : (Finset.univ.filter fun w => 0 < G.degree w).card ≤ ∑ w, (star G w).card := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [card_star]
    split_ifs with hw
    · exact hw
    · exact Nat.zero_le _
  have h2 : ∑ w, (star G w).card ≤ 2 * G.edgeFinset.card := by
    simp only [star, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ i : Coord G, ∑ w : V, (if w ∈ (i.1 : Sym2 V) then 1 else 0)
        ≤ ∑ _i : Coord G, 2 := Finset.sum_le_sum fun i _ => by
          rw [← Finset.card_filter]
          exact card_filter_mem_sym2_le i.1
      _ = 2 * G.edgeFinset.card := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Fintype.card_coe]
  exact_mod_cast h1.trans h2

/-- **The exponential-moment bound**: under the product distribution,
`ν(d_w ≥ 8Δp) ≤ exp(−c_tail Δp)`. -/
theorem prior_probOf_degIn_ge (w : V) :
    (prior G q).probOf (fun x => 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w)
      ≤ Real.exp (-(cTail * G.maxDegree * q.p)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 8)
  have hpt : ∀ x : Coord G → Bool,
      (if 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w then (prior G q).mass x else 0)
        ≤ bernMass q.p x * (8 : ℝ) ^ degIn G x w *
          Real.exp (-(Real.log 8 * (8 * G.maxDegree * q.p))) := by
    intro x
    have hb := bernMass_nonneg q.pos.le (by linarith [q.le_half]) x
    split_ifs with hx
    · rw [prior_mass_eq, mul_assoc]
      refine le_mul_of_one_le_right hb ?_
      have h8 : (8 : ℝ) ^ degIn G x w = Real.exp (degIn G x w * Real.log 8) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h8, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hdeg : (G.degree w : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree w
  calc (prior G q).probOf (fun x => 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w)
      ≤ ∑ x : Coord G → Bool, bernMass q.p x * (8 : ℝ) ^ degIn G x w *
          Real.exp (-(Real.log 8 * (8 * G.maxDegree * q.p))) := Finset.sum_le_sum fun x _ => hpt x
    _ = (1 + 7 * q.p) ^ G.degree w * Real.exp (-(Real.log 8 * (8 * G.maxDegree * q.p))) := by
      rw [← Finset.sum_mul, sum_bernMass_mul_eight_pow]
    _ ≤ Real.exp (7 * q.p) ^ G.degree w * Real.exp (-(Real.log 8 * (8 * G.maxDegree * q.p))) := by
      gcongr
      · have := q.pos
        positivity
      · linarith [Real.add_one_le_exp (7 * q.p)]
    _ ≤ Real.exp (G.maxDegree * (7 * q.p)) *
          Real.exp (-(Real.log 8 * (8 * G.maxDegree * q.p))) := by
      rw [← Real.exp_nat_mul]
      gcongr
      have := q.pos
      nlinarith
    _ = Real.exp (-(cTail * G.maxDegree * q.p)) := by
      rw [← Real.exp_add, cTail]
      ring_nf

/-- **The degree tail (5.17)**: `μ₋(d* > d₀) ≤ b`. -/
theorem negDist_probOf_maxDegIn_gt :
    (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ bExc G q := by
  refine le_min (FinDist.probOf_le_one _ _) ?_
  set W := Finset.univ.filter fun w => 0 < G.degree w
  have hs : ∀ x, d0 G q < maxDegIn G x →
      ∃ w ∈ W, 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w := by
    intro x hx
    obtain ⟨w, -, hw⟩ := Finset.lt_sup_iff.mp hx
    have hle : degIn G x w ≤ G.degree w := by
      rw [← card_star]
      exact Finset.card_filter_le _ _
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    calc 8 * (G.maxDegree : ℝ) * q.p ≤ d0 G q := Nat.le_ceil _
      _ ≤ degIn G x w := by exact_mod_cast hw.le
  have hup : ∀ w, IsUpperSet {x : Coord G → Bool | 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w} := by
    intro w a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans ha ?_
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have := hab i
    rw [hi.2] at this
    exact top_le_iff.mp this
  calc (negDist G q).probOf (fun x => d0 G q < maxDegIn G x)
      ≤ ∑ w ∈ W, (negDist G q).probOf (fun x => 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w) :=
        probOf_le_sum' _ W (fun w x => 8 * (G.maxDegree : ℝ) * q.p ≤ degIn G x w) hs
    _ ≤ ∑ w ∈ W, Real.exp (-(cTail * G.maxDegree * q.p)) := by
      refine Finset.sum_le_sum fun w _ => ?_
      exact ((negCB G q).probOf_le_prior _ (hup w)).trans (prior_probOf_degIn_ge G q w)
    _ = W.card * Real.exp (-(cTail * G.maxDegree * q.p)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (G.edgeFinset.card : ℝ) * Real.exp (-(cTail * G.maxDegree * q.p)) := by
      gcongr
      exact card_nonisolated_le G

end QuantumQueryProblems.Triangle.Lower
