import QuantumQueryProblems.KDistinctness.Upper.Construction
import QuantumQueryProblems.KDistinctness.Upper.PerVertex
import QuantumQueryProblems.KDistinctness.Upper.Normalization

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: feasibility of the Section 6 dual

[Bel12, Section 6, "Feasibility" and Lemma 9]. For every positive `KBounded k` input `x` and every
negative input `y`, the arcs that query a position where `x` and `y` differ, and on whose loaded
set the two inputs agree, contribute exactly `1`:

    ∑_e [x_{load e} ≠ y_{load e}] [state x e = state y e] ⟨amp x e, amp y e⟩ = 1.

This holds for all part sizes with `r + k ≤ n` (otherwise no `R ∈ V_1` is consistent with `x`)
and all positive weights; the cost bound fixes them later (`Main.lean`). Through the generic
arc-system dual (KU1: one block per arc, indexed by the side bit, the arc, the state and the
component), the identity is the constraint of a `DualPairOn` on the pairs with different outputs;
pairs with equal outputs vanish by the side bit.

Proof outline (formalization plan, (F1)–(F7)): only arcs taken by `x` contribute, each for one
consistent `R` (F1); prefix stability (F2) and monotonicity of disagreement (F3); the first
disagreement on `R` contributes `q` and nothing else does (F4); if `x` and `y` agree on `R`, the
least `s` with `x_{a_s} ≠ y_{a_s}` selects stage `II.s` (F5), whose blocks contribute `q` by the
fault lemma (F6) and the inclusion–exclusion of Lemma 9 (F7).

The proof here assembles them: `Shown.lean` ((F2), (F3)), `Certificate.lean` (the certificate
sequence and the inserted vertices), `Lemma9.lean` ((F6), (F7)), `PerVertex.lean` ((F4), (F5):
each consistent `R` contributes `q`), `Normalization.lean` (there are `1/q` consistent `R`). Below,
`sum_arc` splits the arc sum by constructor, `Owns R e` groups the arcs by base vertex (`e` starts
at `R`, or at `R` with certificate elements inserted), and `stI_prod`, `stII_prod` evaluate the
products of amplitudes. (F1) is used as: no arc lies in the groups of two consistent `R`, and an
arc in no such group has zero amplitude for `x`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

variable {n k : ℕ} {σ : Type} [DecidableEq σ]

/-- `√(q/w) · √(q w) = q`. -/
theorem sqrt_div_mul_sqrt_mul {q w : ℝ} (hq : 0 ≤ q) (hw : 0 < w) :
    Real.sqrt (q / w) * Real.sqrt (q * w) = q := by
  rw [← Real.sqrt_mul (div_nonneg hq hw.le), show q / w * (q * w) = q * q by field_simp,
    Real.sqrt_mul_self hq]

theorem qNorm_nonneg (n k : ℕ) (r : ℕ → ℕ) : 0 ≤ qNorm n k r := by
  unfold qNorm; positivity

/-- An element at level `≥ 2` is matched, in the part preceding it, iff it shows. -/
theorem matched_before_iff (z : Fin n → σ) {R : LSet n k} {j : Fin n} {ℓ : Label k}
    (hj : R j = some ℓ) (h1 : ℓ.level ≠ 1) :
    Matched z (R.before j) ℓ (z j) ↔ j ∈ shown z R := by
  rw [mem_shown_iff_of_level_ne_one hj h1]
  unfold Matched
  constructor
  · rintro ⟨t', ht', ℓ', hS', hr, hz⟩
    by_cases hp : R.Precedes t' j
    · rw [LSet.before_apply, ite_eq_left hp] at hS'
      exact ⟨t', (mem_shown_before_iff z R hp).mp ht', ℓ', hS', hr, hz⟩
    · rw [LSet.before_apply, ite_eq_right hp] at hS'
      exact absurd hS' (by simp)
  · rintro ⟨t', ht', ℓ', hS', hr, hz⟩
    have hp : R.Precedes t' j := LSet.precedes_of_levelOf_lt (by
      rw [LSet.levelOf_of_eq_some hS', LSet.levelOf_of_eq_some hj]; have := hr.1; omega)
    exact ⟨t', (mem_shown_before_iff z R hp).mpr ht', ℓ',
      by rw [LSet.before_apply, ite_eq_left hp, hS'], hr, hz⟩

/-- **Stage-I products**: on an arc of a consistent `R` loading `j`, the products of the
amplitudes of `x` and `y` sum to `q` if `j` shows for `x` or `y`, and to `0` otherwise. -/
theorem stI_prod {r : ℕ → ℕ} {w : Weights} (hw : w.Pos) {x y : Fin n → σ}
    (hxp : kdFun k x = true) (hy : kdFun k y = false) {R : LSet n k} (hR : Consistent k r x R)
    {j : Fin n} {ℓ : Label k} (hj : R j = some ℓ) :
    (∑ c : Fin 2, amp k r w x (.stI R j) c * amp k r w y (.stI R j) c)
      = if j ∈ shown x R ∨ j ∈ shown y R then qNorm n k r else 0 := by
  have hq := qNorm_nonneg n k r
  rw [Fin.sum_univ_two]
  simp only [amp, hj, hxp, hy, hR, hR.1, ite_true, Bool.false_eq_true, ite_false]
  by_cases hl1 : ℓ.level = 1
  · have hsx : j ∈ shown x R := mem_shown_of_level_one hj hl1
    simp [hl1, hsx, sqrt_div_mul_sqrt_mul hq (hw 1).1]
  · simp only [hl1, ite_false, matched_before_iff x hj hl1, matched_before_iff y hj hl1]
    by_cases hsx : j ∈ shown x R
    · simp [hsx, sqrt_div_mul_sqrt_mul hq (hw ℓ.level).1]
    · by_cases hsy : j ∈ shown y R
      · simp [hsx, hsy, sqrt_div_mul_sqrt_mul hq (hw ℓ.level).2.1]
      · simp [hsx, hsy]

/-- **Stage-II products**: on the arc of stage `II.s` from `R[D_1←a_1, …, D_{s−1}←a_{s−1}]`
(`R` consistent) loading `j`, the products sum to `(−1)^{s+1+Σ|D_i|} q` if the arc is taken
(`1 ≤ s`, a `D`-tuple, `j = a_s`), and to `0` otherwise. -/
theorem stII_prod {r : ℕ → ℕ} {w : Weights} (hw : w.Pos) {x y : Fin n → σ}
    (hxp : kdFun k x = true) (hy : kdFun k y = false) {a : ℕ → Fin n}
    (ha : ∀ i t, certElem k x i = some t ↔ 1 ≤ i ∧ i ≤ k ∧ a i = t)
    (hinj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → a i = a j → i = j)
    {R : LSet n k} (hR : Consistent k r x R) (hRa : ∀ i, 1 ≤ i → i ≤ k → R (a i) = none)
    (s : Fin (k + 1)) (Dt : Fin k → Finset (Fin k)) (j : Fin n) :
    (∑ c : Fin 2, amp k r w x (.stII s Dt (insertCert k x Dt (s.val - 1) R) j) c *
        amp k r w y (.stII s Dt (insertCert k x Dt (s.val - 1) R) j) c)
      = if 1 ≤ s.val ∧ IsDTuple k s.val Dt ∧ a s.val = j
        then (-1 : ℝ) ^ (s.val + 1 + ∑ i, (Dt i).card) * qNorm n k r else 0 := by
  have hq := qNorm_nonneg n k r
  have hsk : s.val ≤ k := by omega
  rw [Fin.sum_univ_two]
  simp only [amp, Fin.isValue, one_ne_zero, false_and, ite_false, mul_zero, add_zero, true_and,
    hxp, hy, ite_true, Bool.false_eq_true]
  by_cases hc : 1 ≤ s.val ∧ IsDTuple k s.val Dt
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hex : (∃ R', Consistent k r x R' ∧ insertCert k x Dt (s.val - 1) R
        = insertCert k x Dt (s.val - 1) R' ∧ certElem k x s.val = some j) ↔ a s.val = j := by
      rw [ha]
      constructor
      · rintro ⟨-, -, -, -, -, h⟩; exact h
      · intro h; exact ⟨R, hR, rfl, hc.1, hsk, h⟩
    by_cases hj : a s.val = j
    · rw [ite_eq_left (hex.mpr hj),
        ite_eq_left (show 1 ≤ s.val ∧ IsDTuple k s.val Dt ∧ a s.val = j from ⟨hc.1, hc.2, hj⟩)]
      subst hj
      rw [ite_eq_left (show IsVs r s.val Dt (insertCert k x Dt (s.val - 1) R) ∧
          insertCert k x Dt (s.val - 1) R (a s.val) = none from
        ⟨isVs_insertCert ha hinj hR.1 hRa hc.1 hsk, insertCert_a_eq_none ha hinj hRa hc.1 hsk⟩)]
      rw [mul_left_comm, sqrt_div_mul_sqrt_mul hq (hw s.val).2.2]
    · rw [ite_eq_right (fun h => hj (hex.mp h)), zero_mul,
        ite_eq_right (fun h : _ ∧ _ ∧ _ => hj h.2.2)]
  · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, ite_eq_right (fun h : _ ∧ _ ∧ _ =>
      hc ⟨h.1, h.2.1⟩)]

/-- The arcs as a sum type: stage I `(R, j)` and stage II `(s, D, S, j)`. -/
def arcEquiv (n k : ℕ) :
    Arc n k ≃ (LSet n k × Fin n) ⊕ (Fin (k + 1) × (Fin k → Finset (Fin k)) × LSet n k × Fin n) where
  toFun
    | .stI R j => .inl (R, j)
    | .stII s Dt S j => .inr (s, Dt, S, j)
  invFun
    | .inl (R, j) => .stI R j
    | .inr (s, Dt, S, j) => .stII s Dt S j
  left_inv e := by cases e <;> rfl
  right_inv p := by rcases p with ⟨R, j⟩ | ⟨s, Dt, S, j⟩ <;> rfl

/-- A sum over arcs, split by constructor. -/
theorem sum_arc (g : Arc n k → ℝ) :
    ∑ e, g e = (∑ R, ∑ j, g (.stI R j)) + ∑ s, ∑ Dt, ∑ S, ∑ j, g (.stII s Dt S j) := by
  rw [← (arcEquiv n k).symm.sum_comp, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- `e` is in the group of `R`: a stage-I arc starting at `R`, or a stage-II arc starting at
`R[D_1←a_1, …, D_{s−1}←a_{s−1}]` (the `a_i` from the certificate of `x`). This groups arcs by
their base vertex only; it does not say that `x` gives `e` a nonzero amplitude, which also
depends on the loaded element (and, in stage II, on the D-tuple). -/
def Owns (k : ℕ) (x : Fin n → σ) (R : LSet n k) : Arc n k → Prop
  | .stI R' _ => R' = R
  | .stII s Dt S _ => S = insertCert k x Dt (s.val - 1) R

instance (x : Fin n → σ) (R : LSet n k) : DecidablePred (Owns k x R)
  | .stI R' _ => inferInstanceAs (Decidable (R' = R))
  | .stII s Dt S _ => inferInstanceAs (Decidable (S = insertCert k x Dt (s.val - 1) R))

/-- The summand of the dual constraint. -/
noncomputable def term (k : ℕ) (r : ℕ → ℕ) (w : Weights) (x y : Fin n → σ) (e : Arc n k) : ℝ :=
  if x e.load = y e.load then 0 else
    if state x e = state y e then ∑ c : Fin 2, amp k r w x e c * amp k r w y e c else 0

/-- **Feasibility of the Section 6 dual** [Bel12, Section 6 and Lemma 9]: for `k ≥ 2`, part sizes
with `r + k ≤ n` and positive weights, every positive `KBounded k` input `x` and every negative
input `y` satisfy the dual constraint with value `1`. -/
theorem feasible (hk : 2 ≤ k) (r : ℕ → ℕ) (hr : totalSize k r + k ≤ n) (w : Weights)
    (hw : w.Pos) {x y : Fin n → σ} (hx : KBounded k x) (hxp : kdFun k x = true)
    (hy : kdFun k y = false) :
    (∑ e : Arc n k, if x e.load = y e.load then 0 else
      if state x e = state y e then ∑ c : Fin 2, amp k r w x e c * amp k r w y e c else 0) = 1 := by
  change ∑ e, term k r w x y e = 1
  have hk1 : 1 ≤ k := by omega
  obtain ⟨v, a, hcx, ha, hinj, hxv⟩ := exists_certSeq hk1 hx hxp
  have hyneg := card_filter_lt_of_kdFun_eq_false hy
  have hq := qNorm_nonneg n k r
  set C := univ.filter (Consistent k r x) with hC
  have hRa : ∀ R, Consistent k r x R → ∀ i, 1 ≤ i → i ≤ k → R (a i) = none :=
    fun R hR i h1 h2 => hR.2 _ ((hcx _).mpr ((hxv _).mpr ⟨i, h1, h2, rfl⟩))
  -- (F1) Each arc is in the group of at most one consistent `R` …
  have huniq : ∀ e, ∀ R₁ ∈ C, ∀ R₂ ∈ C, Owns k x R₁ e → Owns k x R₂ e → R₁ = R₂ := by
    intro e R₁ h₁ R₂ h₂ o₁ o₂
    cases e with
    | stI R' j => exact o₁.symm.trans o₂
    | stII s Dt S j =>
      have hR₁ := (mem_filter.mp h₁).2
      have hR₂ := (mem_filter.mp h₂).2
      funext t
      by_cases hA : ∃ i, 1 ≤ i ∧ i ≤ k ∧ a i = t
      · obtain ⟨i, h1, h2, rfl⟩ := hA
        rw [hRa R₁ hR₁ i h1 h2, hRa R₂ hR₂ i h1 h2]
      · push Not at hA
        have hm : s.val - 1 ≤ k := by omega
        have := congrFun ((o₁ : S = _).symm.trans (o₂ : S = _)) t
        rwa [insertCert_apply_of_ne ha hm (fun i h1 h2 => hA i h1 (by omega)),
          insertCert_apply_of_ne ha hm (fun i h1 h2 => hA i h1 (by omega))] at this
  -- … and an arc in no such group has zero amplitude for `x`.
  have hzero : ∀ e, (¬ ∃ R ∈ C, Owns k x R e) → term k r w x y e = 0 := by
    intro e hno
    have hamp : ∀ c, amp k r w x e c = 0 := by
      intro c
      cases e with
      | stI R j =>
        have hRC : ¬ Consistent k r x R := fun h => hno ⟨R, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
        simp only [amp]
        cases R j <;> simp [hxp, hRC]
      | stII s Dt S j =>
        have hS : ¬ ∃ R, Consistent k r x R ∧ S = insertCert k x Dt (s.val - 1) R ∧
            certElem k x s.val = some j := by
          rintro ⟨R, hR, hS, -⟩; exact hno ⟨R, mem_filter.mpr ⟨mem_univ _, hR⟩, hS⟩
        simp only [amp, hxp, ite_true, hS, ite_false]
        split_ifs <;> rfl
    simp only [term, hamp, zero_mul, sum_const_zero]
    split_ifs <;> rfl
  have hA : ∑ e, term k r w x y e = ∑ R ∈ C, ∑ e, if Owns k x R e then term k r w x y e else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases hex : ∃ R ∈ C, Owns k x R e
    · obtain ⟨R₀, hR₀, ho⟩ := hex
      rw [sum_eq_single R₀
        (fun R hR hne => ite_eq_right fun ho' => hne (huniq e R hR R₀ hR₀ ho' ho))
        (fun h => absurd hR₀ h), ite_eq_left ho]
    · rw [hzero e hex]
      exact (sum_eq_zero fun R _ => by split_ifs <;> rfl).symm
  -- The arcs in the group of one consistent `R` contribute `q (stageI + stageII) = q`.
  have hB : ∀ R ∈ C, (∑ e, if Owns k x R e then term k r w x y e else 0)
      = qNorm n k r * (stageI x y R + stageII x y a R) := by
    intro R hRC
    have hR := (mem_filter.mp hRC).2
    rw [sum_arc]
    have h1 : (∑ R', ∑ j, if Owns k x R (.stI R' j) then term k r w x y (.stI R' j) else 0)
        = qNorm n k r * stageI x y R := by
      rw [Fintype.sum_eq_single R]
      swap
      · intro R' hR'
        exact sum_eq_zero fun j _ => ite_eq_right (fun h => hR' h)
      rw [stageI, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_eq_left (show Owns k x R (.stI R j) from rfl)]
      simp only [term, Arc.load, state, Arc.loaded]
      cases hRj : R j with
      | none =>
        have : ∀ c, amp k r w x (.stI R j) c = 0 := fun c => by simp [amp, hRj]
        simp [this]
      | some ℓ =>
        rw [stI_prod hw hxp hy hR hRj]
        simp only [reduceCtorEq, ite_false]
        by_cases hxy : x j = y j <;>
          by_cases hag : assign x (R.before j) = assign y (R.before j) <;>
          by_cases hs : (j ∈ shown x R ∨ j ∈ shown y R) <;> simp [hxy, hag, hs]
    have h2 : (∑ s, ∑ Dt, ∑ S, ∑ j, if Owns k x R (.stII s Dt S j)
          then term k r w x y (.stII s Dt S j) else 0)
        = qNorm n k r * stageII x y a R := by
      rw [stageII, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hsk : s.val ≤ k := by omega
      have hper : ∀ Dt, (∑ S, ∑ j, if Owns k x R (.stII s Dt S j)
            then term k r w x y (.stII s Dt S j) else 0)
          = if 1 ≤ s.val ∧ IsDTuple k s.val Dt then qNorm n k r *
            (if x (a s.val) = y (a s.val) then 0 else
              if assign x (insertCert k x Dt (s.val - 1) R)
                = assign y (insertCert k x Dt (s.val - 1) R)
              then (-1 : ℝ) ^ (s.val + 1 + ∑ i, (Dt i).card) else 0) else 0 := by
        intro Dt
        rw [Fintype.sum_eq_single (insertCert k x Dt (s.val - 1) R)]
        swap
        · intro S hS
          exact sum_eq_zero fun j _ => ite_eq_right (fun h => hS h)
        simp only [show ∀ j, Owns k x R (.stII s Dt (insertCert k x Dt (s.val - 1) R) j) from
          fun j => rfl, ite_true]
        simp only [term, Arc.load, state, Arc.loaded, stII_prod hw hxp hy ha hinj hR (hRa R hR)]
        by_cases hc : 1 ≤ s.val ∧ IsDTuple k s.val Dt
        · rw [ite_eq_left hc, Fintype.sum_eq_single (a s.val)]
          · simp only [hc, and_self, ite_true]
            split_ifs <;> ring
          · intro j hj
            simp only [show ¬ a s.val = j from fun h => hj h.symm, and_false, ite_false]
            split_ifs <;> rfl
        · rw [ite_eq_right hc]
          refine sum_eq_zero fun j _ => ?_
          rw [ite_eq_right (fun h : _ ∧ _ ∧ _ => hc ⟨h.1, h.2.1⟩)]
          split_ifs <;> rfl
      simp only [hper]
      by_cases hs1 : 1 ≤ s.val
      · rw [ite_eq_left hs1, mul_sum, sum_filter]
        refine sum_congr rfl fun Dt _ => ?_
        by_cases hD : IsDTuple k s.val Dt
        · rw [ite_eq_left ⟨hs1, hD⟩, ite_eq_left hD]
        · rw [ite_eq_right (fun h => hD h.2), ite_eq_right hD]
      · rw [ite_eq_right hs1, mul_zero]
        exact sum_eq_zero fun Dt _ => ite_eq_right fun h => hs1 h.1
    rw [h1, h2, mul_add]
  rw [hA, sum_congr rfl hB]
  have hone : ∀ R ∈ C, qNorm n k r * (stageI x y R + stageII x y a R) = qNorm n k r := by
    intro R hRC
    rw [stageI_add_stageII ha hinj hxv hyneg (hRa R (mem_filter.mp hRC).2) hk, mul_one]
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul]
  exact card_consistent_mul_qNorm hk1 hx hxp r hr

end QuantumQueryProblems.KDistinctness.Upper
