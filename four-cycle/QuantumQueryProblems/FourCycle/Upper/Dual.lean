import QuantumQueryProblems.FourCycle.Upper.Histories
import QuantumQueryComplexity.Promise.HasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The dual adversary solution for four-cycle detection

*A Superlinear Quantum Query Lower Bound and a Log-Free Upper Bound for Four-Cycle Detection*,
Section 8 ("Weights and vectors", Lemma 29), and the vector form of the dual adversary bound
(the paper's Theorem 10, from Carette–Laurière–Magniez, Definition 2.1).

Each query node `q` gets two positive weights `w₀(q), w₁(q)` (`weight t`), with a parameter
`t > 0` (the paper's `λ`):

* a row node whose recorded answers contain `k` ones: `w₀ = h(k) = (t + k)(t + k + 1)/t` (`hW`),
  `w₁ = N`;
* a continuation node with completed neighborhood `S`: `w₀ = 1`, `w₁ = max(1, |S|)`.

A negative graph `G` puts `√(w_{G_e}(q))` in coordinate `q` of its vector at the queried edge `e`
of each visited node; a positive graph `H` along the path of its pair `(v, u)` puts
`1/√(w_{1−H_e}(q))`. All other coordinates are zero. For **any** positive node weights `w` these
are `negCoefW w` and `posCoefW w`, and by the first disagreement lemma their filtered inner
product is exactly `1` (`filtered_negCoefW_posCoefW`); the construction uses the weights above
(`negCoef t`, `posCoef t`, `filtered_negCoef_posCoef`).

The library's promise dual (`DualPairOn`) needs vectors in both orders. As in the library's
`hasDual_of_oriented`, every input carries one vector (`ownVec`: the negative coefficients divided
by `s`, or the positive ones of the chosen pair multiplied by `s`), placed in the copy tagged by its
own answer for the first family and by the opposite answer for the second (`upperDual`). Equal
answers then give `0` and opposite answers give `1` in either order. With witness sizes at most
`A` on negative and `B` on positive inputs and `s = √(√A/√B)`, both costs are at most `√A·√B`
(`hasDualOn_upper`).
-/

namespace QuantumQueryProblems.FourCycle.Upper

open QuantumQueryComplexity Finset Lower

variable {N : ℕ}

/-! ## Weights and coefficients -/

/-- **The row weight** `h(k) = (t + k)(t + k + 1)/t` after `k` ones. -/
noncomputable def hW (t : ℝ) (k : ℕ) : ℝ := (t + k) * (t + k + 1) / t

/-- The number of ones recorded in an answer prefix. -/
noncomputable def onesIn (p : Fin N → Option Bool) : ℕ := #(univ.filter fun w => p w = some true)

/-- **The node weights** `w_b(q)`: `w₀ = h(k)`, `w₁ = N` on a row node with `k` recorded ones;
`w₀ = 1`, `w₁ = max(1, |S|)` on a continuation node with completed neighborhood `S`. -/
noncomputable def weight (t : ℝ) (b : Bool) : Node N → ℝ
  | .inl ⟨_, _, p⟩ => if b then (N : ℝ) else hW t (onesIn p)
  | .inr ⟨_, S, _, _, _⟩ => if b then max 1 (#S : ℝ) else 1

theorem weight_pos {t : ℝ} (ht : 0 < t) (b : Bool) (q : Node N) : 0 < weight t b q := by
  rcases q with ⟨v, w, p⟩ | ⟨v, S, u, w, p⟩
  · have hN : (0 : ℝ) < N := by exact_mod_cast v.pos
    cases b
    · simp only [weight, Bool.false_eq_true, ite_false, hW]
      positivity
    · simpa [weight] using hN
  · cases b <;> simp [weight]

/-- **The negative coefficients for node weights `w`**: `√(w_{G_e}(q))` at a node `q` visited by
`G` with queried edge `e`, and `0` otherwise. -/
noncomputable def negCoefW (w : Bool → Node N → ℝ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N))
    (q : Node N) : ℝ := by
  classical exact
    if NegVisits G q ∧ q.edge = e then Real.sqrt (w (adjRead G e) q) else 0

/-- **The positive coefficients for node weights `w`** along the path of `(v, u)`:
`1/√(w_{1−H_e}(q))` at a visited node `q` with queried edge `e`, and `0` otherwise. -/
noncomputable def posCoefW (w : Bool → Node N → ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N)
    (e : Sym2 (Fin N)) (q : Node N) : ℝ := by
  classical exact
    if PosVisits H v u q ∧ q.edge = e then 1 / Real.sqrt (w (!adjRead H e) q) else 0

/-- **The negative coefficients** of the construction: `negCoefW` at the weights `weight t`. -/
noncomputable def negCoef (t : ℝ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (q : Node N) :
    ℝ :=
  negCoefW (weight t) G e q

/-- **The positive coefficients** of the construction: `posCoefW` at the weights `weight t`. -/
noncomputable def posCoef (t : ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N) (e : Sym2 (Fin N))
    (q : Node N) : ℝ :=
  posCoefW (weight t) H v u e q

/-- What a negative graph pays at a node: the weight of its answer if it visits the node. -/
noncomputable def negPay (t : ℝ) (G : SimpleGraph (Fin N)) (q : Node N) : ℝ := by
  classical exact if NegVisits G q then weight t (adjRead G q.edge) q else 0

/-- What a positive graph pays at a node of its path: the reciprocal weight of the opposite
answer. -/
noncomputable def posPay (t : ℝ) (H : SimpleGraph (Fin N)) (v u : Fin N) (q : Node N) : ℝ := by
  classical exact if PosVisits H v u q then 1 / weight t (!adjRead H q.edge) q else 0

/-- The squared norm of the negative witness is the total weight of the visited nodes. -/
theorem sum_negCoef_sq {t : ℝ} (ht : 0 < t) (G : SimpleGraph (Fin N)) :
    ∑ e, ∑ q, negCoef t G e q * negCoef t G e q = ∑ q, negPay t G q := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : NegVisits G q
  · have hw := (weight_pos ht (adjRead G q.edge) q).le
    simp [negCoef, negCoefW, negPay, hq, ite_mul, mul_ite, Real.mul_self_sqrt hw]
  · simp [negCoef, negCoefW, negPay, hq]

/-- The squared norm of the positive witness is the total reciprocal weight along its path. -/
theorem sum_posCoef_sq {t : ℝ} (ht : 0 < t) (H : SimpleGraph (Fin N)) (v u : Fin N) :
    ∑ e, ∑ q, posCoef t H v u e q * posCoef t H v u e q = ∑ q, posPay t H v u q := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : PosVisits H v u q
  · have hw := (weight_pos ht (!adjRead H q.edge) q).le
    simp only [posCoef, posCoefW, posPay, hq, true_and, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hw, one_div]
  · simp [posCoef, posCoefW, posPay, hq]

/-- **The filtered inner product is one, for any positive node weights** (the paper's
Lemma 29, the constraint of its Theorem 10): for `G` without a four-cycle, a pair `(v, u)` of
opposite vertices of a
four-cycle of `H` and weights `w` with `w_b(q) > 0`,
`∑_{e : G_e ≠ H_e} ⟨negCoefW w G e, posCoefW w H e⟩ = 1`. -/
theorem filtered_negCoefW_posCoefW {w : Bool → Node N → ℝ} (hw : ∀ b q, 0 < w b q)
    {G H : SimpleGraph (Fin N)}
    (hG : ¬ HasFourCycle G) {v u : Fin N} (hp : IsPosPair H v u) :
    ∑ e, (if adjRead G e = adjRead H e then 0
      else ∑ q, negCoefW w G e q * posCoefW w H v u e q) = 1 := by
  classical
  have hnode : ∀ q : Node N, ∑ e, (if adjRead G e = adjRead H e then 0
      else negCoefW w G e q * posCoefW w H v u e q)
      = if NegVisits G q ∧ PosVisits H v u q ∧ adjRead G q.edge ≠ adjRead H q.edge
        then 1 else 0 := by
    intro q
    rw [Finset.sum_eq_single q.edge]
    · by_cases hn : NegVisits G q
      · by_cases hpv : PosVisits H v u q
        · by_cases hd : adjRead G q.edge = adjRead H q.edge
          · simp [hd]
          · have hb : (!adjRead H q.edge) = adjRead G q.edge := by
              revert hd
              cases adjRead G q.edge <;> cases adjRead H q.edge <;> simp
            have hw := hw (adjRead G q.edge) q
            simp [hd, hn, hpv, negCoefW, posCoefW, hb, (Real.sqrt_pos.2 hw).ne']
        · simp [hpv, posCoefW]
      · simp [hn, negCoefW]
    · intro e _ he
      simp [negCoefW, Ne.symm he]
    · simp
  calc _ = ∑ e, ∑ q, (if adjRead G e = adjRead H e then 0
        else negCoefW w G e q * posCoefW w H v u e q) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    _ = ∑ q, (if NegVisits G q ∧ PosVisits H v u q ∧ adjRead G q.edge ≠ adjRead H q.edge
          then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => hnode q
    _ = 1 := by
        obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_firstDisagreement hG hp
        rw [Finset.sum_eq_single q₀]
        · simp only [hq₀, ne_eq, not_false_eq_true, and_self, ite_true]
        · intro q _ hq
          simp only [ite_eq_right_iff]
          exact fun h => absurd (huniq q h) hq
        · simp

/-- **The filtered inner product is one** for the weights of the construction: for `G` without a
four-cycle and a pair `(v, u)` of opposite vertices of a four-cycle of `H`,
`∑_{e : G_e ≠ H_e} ⟨negCoef G e, posCoef H e⟩ = 1`. -/
theorem filtered_negCoef_posCoef {t : ℝ} (ht : 0 < t) {G H : SimpleGraph (Fin N)}
    (hG : ¬ HasFourCycle G) {v u : Fin N} (hp : IsPosPair H v u) :
    ∑ e, (if adjRead G e = adjRead H e then 0
      else ∑ q, negCoef t G e q * posCoef t H v u e q) = 1 :=
  filtered_negCoefW_posCoefW (weight_pos ht) hG hp

/-! ## The promise dual -/

/-- **The vector of an input**: `s` times the positive coefficients of the chosen pair on a graph
with a four-cycle, the negative coefficients divided by `s` otherwise. -/
noncomputable def ownVec (t s : ℝ) (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (q : Node N) :
    ℝ := by
  classical exact
    if h : HasFourCycle G then s * posCoef t G (posPair h).1 (posPair h).2 e q
    else negCoef t G e q / s

/-- Only the copy carrying both tags survives in an inner product over `Bool × Node N`. -/
private lemma sum_tag_mul_tag (a b : Bool) (f h : Node N → ℝ) :
    ∑ k : Bool × Node N, (if k.1 = a then f k.2 else 0) * (if k.1 = b then h k.2 else 0)
      = if a = b then ∑ q, f q * h q else 0 := by
  rw [Fintype.sum_prod_type]
  cases a <;> cases b <;> simp

/-- The filtered inner product of the own vectors of a negative and a positive graph is one. -/
private lemma filtered_ownVec {t s : ℝ} (ht : 0 < t) (hs : s ≠ 0) {G H : SimpleGraph (Fin N)}
    (hG : ¬ HasFourCycle G) (hH : HasFourCycle H) :
    ∑ e, (if adjRead G e = adjRead H e then 0
      else ∑ q, ownVec t s G e q * ownVec t s H e q) = 1 := by
  rw [← filtered_negCoef_posCoef ht hG (isPosPair_posPair hH)]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ownVec, hG, hH, dite_true, dite_false]
    field_simp

/-- The same in the other order. -/
private lemma filtered_ownVec' {t s : ℝ} (ht : 0 < t) (hs : s ≠ 0) {G H : SimpleGraph (Fin N)}
    (hG : ¬ HasFourCycle G) (hH : HasFourCycle H) :
    ∑ e, (if adjRead H e = adjRead G e then 0
      else ∑ q, ownVec t s H e q * ownVec t s G e q) = 1 := by
  rw [← filtered_ownVec ht hs hG hH]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : adjRead H e = adjRead G e
  · simp [h]
  · simp [h, Ne.symm h, mul_comm]

/-- The squared norm of an own vector: `s²` times the positive witness size, or the negative one
divided by `s²`. -/
private lemma sum_ownVec_sq_le {t s A B c : ℝ} {G : SimpleGraph (Fin N)}
    (hA : ¬ HasFourCycle G → ∑ e, ∑ q, negCoef t G e q * negCoef t G e q ≤ A)
    (hB : ∀ h : HasFourCycle G,
      ∑ e, ∑ q, posCoef t G (posPair h).1 (posPair h).2 e q
        * posCoef t G (posPair h).1 (posPair h).2 e q ≤ B)
    (hAc : A / (s * s) ≤ c) (hBc : s * s * B ≤ c) :
    ∑ e, ∑ q, ownVec t s G e q * ownVec t s G e q ≤ c := by
  by_cases h : HasFourCycle G
  · have hrw : ∀ e q, ownVec t s G e q * ownVec t s G e q
        = s * s * (posCoef t G (posPair h).1 (posPair h).2 e q
          * posCoef t G (posPair h).1 (posPair h).2 e q) := by
      intro e q
      simp only [ownVec, h, dite_true]
      ring
    simp only [hrw, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hB h) (mul_self_nonneg s)).trans hBc
  · have hrw : ∀ e q, ownVec t s G e q * ownVec t s G e q
        = negCoef t G e q * negCoef t G e q / (s * s) := by
      intro e q
      simp only [ownVec, h, dite_false]
      ring
    simp only [hrw, ← Finset.sum_div]
    exact (div_le_div_of_nonneg_right (hA h) (mul_self_nonneg s)).trans hAc

/-- **The promise dual** for a family of graphs `g : X → SimpleGraph (Fin N)`, read through
`Lower.adjRead`, deciding `Lower.fourCycleAnswer`: the own vector of `x` sits in the copy tagged
`fourCycleAnswer (g x)` of the first family and in the copy tagged by the opposite answer of the
second. -/
noncomputable def upperDual {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t s : ℝ}
    (ht : 0 < t) (hs : s ≠ 0) :
    DualPairOn (fun x => adjRead (g x)) (Bool × Node N) (fun x => fourCycleAnswer (g x)) where
  u x e k := if k.1 = fourCycleAnswer (g x) then ownVec t s (g x) e k.2 else 0
  v x e k := if k.1 = !fourCycleAnswer (g x) then ownVec t s (g x) e k.2 else 0
  constraint := by
    intro x y
    simp only [sum_tag_mul_tag]
    cases hx : fourCycleAnswer (g x) <;> cases hy : fourCycleAnswer (g y)
    · simp
    · have hGx : ¬ HasFourCycle (g x) := by rw [← fourCycleAnswer_eq_true_iff, hx]; simp
      have hGy : HasFourCycle (g y) := (fourCycleAnswer_eq_true_iff _).1 hy
      simpa using filtered_ownVec ht hs hGx hGy
    · have hGx : HasFourCycle (g x) := (fourCycleAnswer_eq_true_iff _).1 hx
      have hGy : ¬ HasFourCycle (g y) := by rw [← fourCycleAnswer_eq_true_iff, hy]; simp
      simpa using filtered_ownVec' ht hs hGy hGx
    · simp

/-- **The dual certificate.** If every graph of the family without a four-cycle has negative
witness size at most `A > 0` and every graph with a four-cycle has positive witness size at most
`B > 0` (for its chosen pair), the family has a promise dual of cost at most `√A·√B`. -/
theorem hasDualOn_upper {X : Type} [Fintype X] (g : X → SimpleGraph (Fin N)) {t A B : ℝ}
    (ht : 0 < t) (hA0 : 0 < A) (hB0 : 0 < B)
    (hA : ∀ x, ¬ HasFourCycle (g x) →
      ∑ e, ∑ q, negCoef t (g x) e q * negCoef t (g x) e q ≤ A)
    (hB : ∀ x (h : HasFourCycle (g x)),
      ∑ e, ∑ q, posCoef t (g x) (posPair h).1 (posPair h).2 e q
        * posCoef t (g x) (posPair h).1 (posPair h).2 e q ≤ B) :
    HasDualOn (fun x => adjRead (g x)) (fun x => fourCycleAnswer (g x))
      (Real.sqrt A * Real.sqrt B) := by
  classical
  set s : ℝ := Real.sqrt (Real.sqrt A / Real.sqrt B)
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB0
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hsA hsB)
  have hss : s * s = Real.sqrt A / Real.sqrt B := Real.mul_self_sqrt (div_pos hsA hsB).le
  have hloadB : s * s * B ≤ Real.sqrt A * Real.sqrt B := by
    rw [hss, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have hloadA : A / (s * s) ≤ Real.sqrt A * Real.sqrt B := by
    rw [hss, div_div_eq_mul_div, mul_comm A, mul_div_assoc, Real.div_sqrt, mul_comm]
  refine hasDualOn_of_dualPairOn (upperDual g ht hs0.ne') ⟨fun x => ?_, fun x => ?_⟩
  · change ∑ i, ∑ k : Bool × Node N,
      (if k.1 = fourCycleAnswer (g x) then ownVec t s (g x) i k.2 else 0)
        * (if k.1 = fourCycleAnswer (g x) then ownVec t s (g x) i k.2 else 0) ≤ _
    simp only [sum_tag_mul_tag, ↓reduceIte]
    exact sum_ownVec_sq_le (hA x) (hB x) hloadA hloadB
  · change ∑ i, ∑ k : Bool × Node N,
      (if k.1 = !fourCycleAnswer (g x) then ownVec t s (g x) i k.2 else 0)
        * (if k.1 = !fourCycleAnswer (g x) then ownVec t s (g x) i k.2 else 0) ≤ _
    simp only [sum_tag_mul_tag, ↓reduceIte]
    exact sum_ownVec_sq_le (hA x) (hB x) hloadA hloadB

end QuantumQueryProblems.FourCycle.Upper
