import QuantumQueryProblems.GraphCollision.Lower.QueryProjections
import QuantumQueryComplexity.Quantum.LowerBound.Rect
import Mathlib.LinearAlgebra.Matrix.Hadamard

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The denominator, reduced to counting (Lemma 6.6, (6.5)–(6.6))

[CGKLPZ26, Section 6.2]. For a vertex `v`, the denominator of the adversary bound is
`‖Γ ∘ Δ_v‖`, where `Δ_v(y, x) = 1[y_v ≠ x_v]` (`queryMask`).

**(6.5).** Multiplying column `x` by `1 − 2x_v` turns `(y_v − x_v) Γ_{y,x}` into `(Γ ∘ Δ_v)_{y,x}`
and preserves the norm; changing to the bases then gives
`‖Γ ∘ Δ_v‖ = ‖Π⁺_v Γ̃ − Γ̃ Π⁻_v‖` (`norm_hadamard_queryMask`).

**Two contributions.** With `E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` (`queryErr`),
`Π⁺_v Γ̃ − Γ̃ Π⁻_v = E_v D + (B + C)(Π⁻_v D − D Π⁻_v)` (`posProj_mul_tildeGamma_sub`).

**The weight identity.** Let `N` be diagonal with entries `|S| + |T|` (`indexCount`). Since
`D⁻¹ = I + N/k`, every matrix `P` satisfies `P D − D P = −(1/k) D (P N − N P) D`
(`commutator_weightD`).

**(6.6).** Since `(B + C) D = Γ̃` and `‖Γ̃‖ = ‖Γ‖`, `‖D‖ ≤ 1`:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ ‖Π⁻_v N − N Π⁻_v‖ / k` (`norm_hadamard_queryMask_le`). The paper divides
by `‖Γ‖ > 0`; no bound on `‖B + C‖` is needed.

**Lemma 6.6.** `‖Π⁻_v N − N Π⁻_v‖ ≤ 2 √p (1 + q r)` when `r ≤ p` (`norm_negProj_commutator_le`).
On a point block, shifting `N` by `|S| + |T| + 1` leaves the commutator unchanged and gives the
vector `(N − c) m` of squared norm `p E[(j − 1)²]`, `j ∼ Bin(|F|, r)`, where
`E[(j − 1)²] = 1 − |F| r + |F|(|F| − 1) r² ≤ (1 + q r)²` (`sum_zF_sq_mul_card_sub_one_sq`); the
commutator of `m mᵀ` with a diagonal matrix has norm at most twice that vector's norm. On a line
block the commutator has norm `√(r r̄) ≤ √p`. The balance identity gives `r ≤ p`
(`le_of_balance`).

Together (`norm_hadamard_queryMask_le_count`):
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ · 2 √p (1 + q r) / k`. The remaining term `‖E_v D‖` is bounded by
counting in the next milestone (Lemmas 6.7–6.9).

Norms are `L²` operator norms.
-/

namespace QuantumQueryProblems.GraphCollision.Lower

open Finset Matrix QuantumQueryProblems.GraphCollision
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The number of indices -/

variable (F) in
/-- **The number of indices** `N(S, T) = |S| + |T|` [CGKLPZ26, Section 6.2], as a diagonal
matrix. -/
def indexCount : Matrix (NegIdx F) (NegIdx F) ℝ :=
  diagonal fun i => (i.1.1.card + i.1.2.card : ℝ)

/-! ## The binomial moments -/

/-- The binomial weight `r^{|J|} r̄^{|L| − |J|}` of `J ⊆ L`. -/
private def cq_wt (r : ℝ) (L J : Finset (F × F)) : ℝ := r ^ J.card * (1 - r) ^ (L.card - J.card)

/-- `z_L(J)² = r^{|J|} r̄^{|L| − |J|}`. -/
private lemma cq_zF_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L J : Finset (F × F)) :
    zF r L J ^ 2 = cq_wt r L J := by
  rw [zF, cq_wt, mul_pow, ← pow_mul, ← pow_mul, mul_comm J.card, mul_comm (L.card - J.card),
    pow_mul, pow_mul, neg_sq, Real.sq_sqrt hr0, Real.sq_sqrt (by linarith)]

/-- The weight of `J ⊆ L` in `insert a L`, for `a ∉ L`. -/
private lemma cq_wt_insert_left (r : ℝ) {L J : Finset (F × F)} {a : F × F} (ha : a ∉ L)
    (hJ : J ∈ L.powerset) : cq_wt r (insert a L) J = (1 - r) * cq_wt r L J := by
  have hle := card_le_card (mem_powerset.1 hJ)
  rw [cq_wt, cq_wt, card_insert_of_notMem ha, show L.card + 1 - J.card = L.card - J.card + 1 by
    omega, pow_succ]
  ring

/-- The weight of `insert a J` in `insert a L`, for `J ⊆ L` and `a ∉ L`. -/
private lemma cq_wt_insert_right (r : ℝ) {L J : Finset (F × F)} {a : F × F} (ha : a ∉ L)
    (hJ : J ∈ L.powerset) : cq_wt r (insert a L) (insert a J) = r * cq_wt r L J := by
  have haJ : a ∉ J := fun h => ha (mem_powerset.1 hJ h)
  rw [cq_wt, cq_wt, card_insert_of_notMem ha, card_insert_of_notMem haJ,
    Nat.add_sub_add_right, pow_succ]
  ring

/-- The first three binomial moments, by induction on `L`. -/
private lemma cq_moments (r : ℝ) (L : Finset (F × F)) :
    ∑ J ∈ L.powerset, cq_wt r L J = 1 ∧
      ∑ J ∈ L.powerset, cq_wt r L J * J.card = L.card * r ∧
      ∑ J ∈ L.powerset, cq_wt r L J * (J.card * ((J.card : ℝ) - 1)) =
        L.card * (L.card - 1) * r ^ 2 := by
  induction L using Finset.induction_on with
  | empty => simp [cq_wt]
  | insert a L ha ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have key : ∀ f : ℕ → ℝ, ∑ J ∈ (insert a L).powerset, cq_wt r (insert a L) J * f J.card =
        ∑ J ∈ L.powerset, cq_wt r L J * ((1 - r) * f J.card + r * f (J.card + 1)) := by
      intro f
      rw [sum_powerset_insert ha, ← sum_add_distrib]
      refine sum_congr rfl fun J hJ => ?_
      rw [cq_wt_insert_left r ha hJ, cq_wt_insert_right r ha hJ,
        card_insert_of_notMem fun h => ha (mem_powerset.1 hJ h)]
      ring
    have k0 := key fun _ => 1
    have k1 := key fun k => (k : ℝ)
    have k2 := key fun k => (k : ℝ) * ((k : ℝ) - 1)
    simp only [mul_one] at k0 k1 k2
    rw [card_insert_of_notMem ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [k0, sub_add_cancel]
      simpa only [mul_one] using h0
    · rw [k1]
      calc _ = ∑ J ∈ L.powerset, (cq_wt r L J * J.card + r * cq_wt r L J) :=
            sum_congr rfl fun J _ => by push_cast; ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, h0, h1]; push_cast; ring
    · rw [k2]
      calc _ = ∑ J ∈ L.powerset, (cq_wt r L J * (J.card * ((J.card : ℝ) - 1)) +
              2 * r * (cq_wt r L J * J.card)) :=
            sum_congr rfl fun J _ => by push_cast; ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, h1, h2]; push_cast; ring

/-- **The binomial second moment** [CGKLPZ26, proof of Lemma 6.6]: the squared coefficients of
`z_L` are the probabilities of selecting `J ⊆ L`, each line independently with probability `r`,
and `E[(|J| − 1)²] = 1 − |L| r + |L|(|L| − 1) r²`. -/
theorem sum_zF_sq_mul_card_sub_one_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L : Finset (F × F)) :
    ∑ J ∈ L.powerset, zF r L J ^ 2 * ((J.card : ℝ) - 1) ^ 2 =
      1 - L.card * r + L.card * (L.card - 1) * r ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := cq_moments r L
  have : ∑ J ∈ L.powerset, zF r L J ^ 2 * ((J.card : ℝ) - 1) ^ 2 =
      ∑ J ∈ L.powerset, cq_wt r L J * (J.card * ((J.card : ℝ) - 1)) -
        ∑ J ∈ L.powerset, cq_wt r L J * J.card + ∑ J ∈ L.powerset, cq_wt r L J := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun J _ => by rw [cq_zF_sq hr0 hr1]; ring
  rw [this, h0, h1, h2]
  ring

/-- The balance identity `p r̄^n = r` gives `r ≤ p`. -/
theorem le_of_balance {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) {n : ℕ}
    (hbal : p * (1 - r) ^ n = r) : r ≤ p :=
  calc r = p * (1 - r) ^ n := hbal.symm
    _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) hp0
    _ = p := mul_one p

/-! ## A block-commutator norm bound -/

/-- The Euclidean norm is `√(x ⬝ᵥ x)`. -/
private lemma cq_norm_toLp {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- The `L²` operator norm is at most any bound on the bilinear form. -/
private lemma cq_opNorm_le_of_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, |x ⬝ᵥ A *ᵥ y| ≤ c * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)) : ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  obtain ⟨y, rfl⟩ : ∃ y, v = WithLp.toLp 2 y := ⟨WithLp.ofLp v, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp, cq_norm_toLp, cq_norm_toLp]
  have key := h (A *ᵥ y) y
  have hw0 : 0 ≤ (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := sum_nonneg fun i _ => mul_self_nonneg _
  rw [abs_of_nonneg hw0] at key
  have hs := Real.mul_self_sqrt hw0
  rcases (Real.sqrt_nonneg ((A *ᵥ y) ⬝ᵥ (A *ᵥ y))).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left (by nlinarith) h0

/-- **Cauchy–Schwarz for a block rank-one form**: if `∑_{block} a² ≤ A²` and
`∑_{block} c² ≤ C²` on every block, then `|∑_{β i = β j} x_i a_i c_j y_j| ≤ A C ‖x‖ ‖y‖`. -/
private lemma cq_abs_bilin_le {ι B : Type*} [Fintype ι] [DecidableEq B] (β : ι → B)
    (a c : ι → ℝ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ b, ∑ i ∈ univ.filter (fun i => β i = b), a i ^ 2 ≤ A ^ 2)
    (hc : ∀ b, ∑ i ∈ univ.filter (fun i => β i = b), c i ^ 2 ≤ C ^ 2) (x y : ι → ℝ) :
    |∑ i, ∑ j, x i * (if β i = β j then a i * c j else 0) * y j| ≤
      A * C * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  set s : ι → ℝ := fun i => ∑ j ∈ univ.filter (fun j => β j = β i), c j * y j with hs
  have h1 : ∑ i, ∑ j, x i * (if β i = β j then a i * c j else 0) * y j =
      ∑ i, x i * (a i * s i) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [hs, sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : β i = β j
    · simp only [hij, ↓reduceIte]
      ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      ring
  have h2 : ∀ i, s i ^ 2 ≤ C ^ 2 * ∑ j ∈ univ.filter (fun j => β j = β i), y j ^ 2 :=
    fun i => (sum_mul_sq_le_sq_mul_sq _ c y).trans
      (mul_le_mul_of_nonneg_right (hc (β i)) (sum_nonneg fun j _ => sq_nonneg _))
  have hx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have hy : y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
  have h3 : ∑ i, (a i * s i) ^ 2 ≤ A ^ 2 * C ^ 2 * (y ⬝ᵥ y) := by
    calc ∑ i, (a i * s i) ^ 2
        ≤ ∑ i, a i ^ 2 * (C ^ 2 * ∑ j ∈ univ.filter (fun j => β j = β i), y j ^ 2) :=
          sum_le_sum fun i _ => by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)
      _ = C ^ 2 * ∑ j, y j ^ 2 * ∑ i ∈ univ.filter (fun i => β i = β j), a i ^ 2 := by
          simp only [sum_filter, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
          by_cases hij : β i = β j
          · simp only [hij, ↓reduceIte]
            ring
          · simp only [hij, Ne.symm hij, ↓reduceIte]
            ring
      _ ≤ C ^ 2 * ∑ j, y j ^ 2 * A ^ 2 := by
          gcongr with j
          exact ha (β j)
      _ = A ^ 2 * C ^ 2 * (y ⬝ᵥ y) := by
          rw [hy, mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by ring
  rw [h1]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (∑ i, x i * (a i * s i)) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, (a i * s i) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (x ⬝ᵥ x) * (A ^ 2 * C ^ 2 * (y ⬝ᵥ y)) := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left h3 (sum_nonneg fun i _ => sq_nonneg _)
    _ = (A * C * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by rw [hx]; positivity),
          Real.sq_sqrt (by rw [hy]; positivity)]
        ring

/-- **A block-commutator bound**: if `K i j = [β i = β j] (m_i w_j − w_i m_j)`, with
`∑_{block} m² ≤ 1` and `∑_{block} w² ≤ W²` on every block, then `‖K‖ ≤ 2W`. -/
private lemma cq_norm_le_of_block {ι B : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]
    (K : Matrix ι ι ℝ) (β : ι → B) (m w : ι → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hK : ∀ i j, K i j = if β i = β j then m i * w j - w i * m j else 0)
    (hm : ∀ b, ∑ i ∈ univ.filter (fun i => β i = b), m i ^ 2 ≤ 1)
    (hw : ∀ b, ∑ i ∈ univ.filter (fun i => β i = b), w i ^ 2 ≤ W ^ 2) :
    ‖K‖ ≤ 2 * W := by
  have hm' : ∀ b, ∑ i ∈ univ.filter (fun i => β i = b), m i ^ 2 ≤ 1 ^ 2 := by
    simpa only [one_pow] using hm
  refine cq_opNorm_le_of_dotProduct K (by linarith) fun x y => ?_
  have hsplit : x ⬝ᵥ K *ᵥ y = ∑ i, ∑ j, x i * (if β i = β j then m i * w j else 0) * y j -
      ∑ i, ∑ j, x i * (if β i = β j then w i * m j else 0) * y j := by
    simp only [dotProduct, mulVec, mul_sum, ← sum_sub_distrib, hK]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have e1 := cq_abs_bilin_le β m w zero_le_one hW hm' hw x y
  have e2 := cq_abs_bilin_le β w m hW zero_le_one hw hm' x y
  refine (abs_sub _ _).trans ?_
  linarith

/-- A sum is at most a sum of nonnegative terms over an injective image. -/
private lemma cq_sum_le_of_injOn {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    (g : ι → κ) (a : ι → ℝ) (f : κ → ℝ) (hg : ∀ i ∈ s, g i ∈ t) (hinj : Set.InjOn g s)
    (hf : ∀ k ∈ t, 0 ≤ f k) (ha : ∀ i ∈ s, a i ≤ f (g i)) : ∑ i ∈ s, a i ≤ ∑ k ∈ t, f k :=
  calc ∑ i ∈ s, a i ≤ ∑ i ∈ s, f (g i) := sum_le_sum ha
    _ = ∑ k ∈ s.image g, f k := (sum_image hinj).symm
    _ ≤ ∑ k ∈ t, f k :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hg) fun k hk _ => hf k hk

/-! ## Point queries -/

/-- The point-query vector `m` of Lemma 6.5 at an index. -/
private def cq_pm (r p : ℝ) (u : F × F) (i : NegIdx F) : ℝ := pointCoef r p ∅ u i.1.1 i.1.2

/-- The shifted point-query vector `w = (N − |S \ {u}| − |T \ N(u)| − 1) m`. -/
private def cq_pw (r p : ℝ) (u : F × F) (i : NegIdx F) : ℝ :=
  ((i.1.1.card + i.1.2.card : ℝ) -
    ((i.1.1.erase u).card + (i.1.2 \ linesThrough u).card + 1)) * cq_pm r p u i

/-- The coordinate of an index inside its point-query block: `none` for the point coordinate
(`u ∈ S`), and `T ∩ N(u)` otherwise. -/
private def cq_pg (u : F × F) (i : NegIdx F) : Option (Finset (F × F)) :=
  if u ∈ i.1.1 then none else some (i.1.2 ∩ linesThrough u)

/-- If `u ∈ S`, then `T` avoids `N(u)`. -/
private lemma cq_disjoint_of_mem {u : F × F} {i : NegIdx F} (hu : u ∈ i.1.1) :
    Disjoint i.1.2 (linesThrough u) :=
  i.2.mono_right fun _ hh => mem_lineNbhd.2 ⟨u, hu, mem_linesThrough.1 hh⟩

/-- `T ∩ N(u) ⊆ N(u) \ N(S)`. -/
private lemma cq_inter_subset (u : F × F) (i : NegIdx F) :
    i.1.2 ∩ linesThrough u ⊆ linesThrough u \ lineNbhd i.1.1 := fun _ hh =>
  mem_sdiff.2 ⟨(mem_inter.1 hh).2, disjoint_left.1 i.2 (mem_inter.1 hh).1⟩

/-- At the point coordinate, `m = √p̄`. -/
private lemma cq_pm_of_mem {r p : ℝ} {u : F × F} {i : NegIdx F} (hu : u ∈ i.1.1) :
    cq_pm r p u i = √(1 - p) := by
  simp [cq_pm, pointCoef, hu]

/-- Away from the point coordinate, `m = √p z_F(T ∩ N(u))`. -/
private lemma cq_pm_of_notMem {r p : ℝ} {u : F × F} {i : NegIdx F} (hu : u ∉ i.1.1) :
    cq_pm r p u i = √p * zF r (linesThrough u \ lineNbhd i.1.1) (i.1.2 ∩ linesThrough u) := by
  simp [cq_pm, pointCoef, hu]

/-- At the point coordinate, `w = 0`. -/
private lemma cq_pw_of_mem {r p : ℝ} {u : F × F} {i : NegIdx F} (hu : u ∈ i.1.1) :
    cq_pw r p u i = 0 := by
  have h1 : ((i.1.1.erase u).card : ℝ) + 1 = i.1.1.card := by
    exact_mod_cast card_erase_add_one hu
  rw [cq_pw, sdiff_eq_self_of_disjoint (cq_disjoint_of_mem hu)]
  rw [show ((i.1.1.card + i.1.2.card : ℝ) - ((i.1.1.erase u).card + i.1.2.card + 1)) = 0 by
    linarith, zero_mul]

/-- Away from the point coordinate, `w = (|T ∩ N(u)| − 1) m`. -/
private lemma cq_pw_of_notMem {r p : ℝ} {u : F × F} {i : NegIdx F} (hu : u ∉ i.1.1) :
    cq_pw r p u i = (((i.1.2 ∩ linesThrough u).card : ℝ) - 1) * cq_pm r p u i := by
  have h1 : ((i.1.2 \ linesThrough u).card : ℝ) + (i.1.2 ∩ linesThrough u).card = i.1.2.card := by
    exact_mod_cast card_sdiff_add_card_inter _ _
  rw [cq_pw, erase_eq_of_notMem hu]
  congr 1
  linarith

/-- The block coordinates lie in `{none} ∪ (N(u) \ N(S'))`, `S'` the base point set. -/
private lemma cq_point_mapsTo (u : F × F) (b : Finset (F × F) × Finset (F × F)) :
    ∀ i ∈ (univ.filter fun i : NegIdx F => (i.1.1.erase u, i.1.2 \ linesThrough u) = b),
      cq_pg u i ∈ insertNone (linesThrough u \ lineNbhd b.1).powerset := by
  intro i hi
  rw [mem_filter] at hi
  rw [mem_insertNone]
  intro J hJ
  by_cases hu : u ∈ i.1.1
  · simp [cq_pg, hu] at hJ
  · simp only [cq_pg, hu, ↓reduceIte, Option.mem_def, Option.some.injEq] at hJ
    have hb1 : b.1 = i.1.1 := by
      rw [← hi.2]
      exact erase_eq_of_notMem hu
    rw [mem_powerset, ← hJ, hb1]
    exact cq_inter_subset u i

/-- An index of a point-query block is determined by its block coordinate. -/
private lemma cq_point_injOn (u : F × F) (b : Finset (F × F) × Finset (F × F)) :
    Set.InjOn (cq_pg u)
      ↑(univ.filter fun i : NegIdx F => (i.1.1.erase u, i.1.2 \ linesThrough u) = b) := by
  intro i hi i' hi' heq
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi hi'
  rw [← hi'] at hi
  obtain ⟨hS, hT⟩ := Prod.mk.inj hi
  by_cases hu : u ∈ i.1.1 <;> by_cases hu' : u ∈ i'.1.1
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← insert_erase hu, ← insert_erase hu', hS]
    · rw [← sdiff_eq_self_of_disjoint (cq_disjoint_of_mem hu),
        ← sdiff_eq_self_of_disjoint (cq_disjoint_of_mem hu'), hT]
  · simp [cq_pg, hu, hu'] at heq
  · simp [cq_pg, hu, hu'] at heq
  · simp only [cq_pg, hu, hu', ↓reduceIte, Option.some.injEq] at heq
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← erase_eq_of_notMem hu, ← erase_eq_of_notMem hu', hS]
    · rw [← sdiff_union_inter i.1.2 (linesThrough u), ← sdiff_union_inter i'.1.2 (linesThrough u),
        hT, heq]

/-- **Lemma 6.5 for a point query, as a block commutator**: shifting `N` by
`|S \ {u}| + |T \ N(u)| + 1` within a block. -/
private lemma cq_point_K {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (u : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inl u) i j *
        ((j.1.1.card + j.1.2.card : ℝ) - (i.1.1.card + i.1.2.card)) =
      if (i.1.1.erase u, i.1.2 \ linesThrough u) = (j.1.1.erase u, j.1.2 \ linesThrough u) then
        cq_pm r p u i * cq_pw r p u j - cq_pw r p u i * cq_pm r p u j else 0 := by
  rw [negProj_point_apply hr0 hr1 hp0 hp1]
  simp only [Prod.mk.injEq]
  split_ifs with hb
  · obtain ⟨h1, h2⟩ := hb
    simp only [cq_pw, cq_pm, h1, h2]
    ring
  · ring

/-- On a point-query block, `∑ m² ≤ 1`. -/
private lemma cq_point_sum_m {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : F × F) (b : Finset (F × F) × Finset (F × F)) :
    ∑ i ∈ univ.filter (fun i : NegIdx F => (i.1.1.erase u, i.1.2 \ linesThrough u) = b),
      cq_pm r p u i ^ 2 ≤ 1 := by
  calc _ ≤ ∑ o ∈ insertNone (linesThrough u \ lineNbhd b.1).powerset,
        Option.elim o (1 - p) fun J => p * zF r (linesThrough u \ lineNbhd b.1) J ^ 2 := by
        refine cq_sum_le_of_injOn (cq_pg u) _ _ (cq_point_mapsTo u b) (cq_point_injOn u b)
          (fun o _ => ?_) fun i hi => ?_
        · cases o with
          | none => simpa using hp1
          | some J => exact mul_nonneg hp0 (sq_nonneg _)
        · rw [mem_filter] at hi
          by_cases hu : u ∈ i.1.1
          · simp only [cq_pg, hu, ↓reduceIte, Option.elim_none, cq_pm_of_mem hu]
            rw [Real.sq_sqrt (by linarith)]
          · have hb1 : b.1 = i.1.1 := by
              rw [← hi.2]
              exact erase_eq_of_notMem hu
            simp only [cq_pg, hu, ↓reduceIte, Option.elim_some, cq_pm_of_notMem hu, hb1]
            rw [mul_pow, Real.sq_sqrt hp0]
    _ = 1 := by
        rw [sum_insertNone, Option.elim_none]
        simp only [Option.elim_some]
        rw [← mul_sum, sum_zF_sq hr0 hr1]
        ring

/-- On a point-query block, `∑ w² = p E[(j − 1)²] ≤ p (1 + q r)²`. -/
private lemma cq_point_sum_w {r p : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p)
    (u : F × F) (b : Finset (F × F) × Finset (F × F)) :
    ∑ i ∈ univ.filter (fun i : NegIdx F => (i.1.1.erase u, i.1.2 \ linesThrough u) = b),
      cq_pw r p u i ^ 2 ≤ p * (1 + Fintype.card F * r) ^ 2 := by
  have hL : ((linesThrough u \ lineNbhd b.1).card : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (card_le_card sdiff_subset).trans (card_linesThrough F u).le
  calc _ ≤ ∑ o ∈ insertNone (linesThrough u \ lineNbhd b.1).powerset,
        Option.elim o 0 fun J =>
          p * (zF r (linesThrough u \ lineNbhd b.1) J ^ 2 * ((J.card : ℝ) - 1) ^ 2) := by
        refine cq_sum_le_of_injOn (cq_pg u) _ _ (cq_point_mapsTo u b) (cq_point_injOn u b)
          (fun o _ => ?_) fun i hi => ?_
        · cases o with
          | none => simp
          | some J => exact mul_nonneg hp0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        · rw [mem_filter] at hi
          by_cases hu : u ∈ i.1.1
          · simp [cq_pg, hu, cq_pw_of_mem hu]
          · have hb1 : b.1 = i.1.1 := by
              rw [← hi.2]
              exact erase_eq_of_notMem hu
            simp only [cq_pg, hu, ↓reduceIte, Option.elim_some, cq_pw_of_notMem hu,
              cq_pm_of_notMem hu, hb1]
            rw [mul_pow, mul_pow, Real.sq_sqrt hp0]
            exact le_of_eq (by ring)
    _ = p * (1 - (linesThrough u \ lineNbhd b.1).card * r +
          (linesThrough u \ lineNbhd b.1).card *
            ((linesThrough u \ lineNbhd b.1).card - 1) * r ^ 2) := by
        rw [sum_insertNone, Option.elim_none, zero_add]
        simp only [Option.elim_some]
        rw [← mul_sum, sum_zF_sq_mul_card_sub_one_sq hr0 hr1]
    _ ≤ p * (1 + Fintype.card F * r) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hp0
        have hl0 : (0 : ℝ) ≤ (linesThrough u \ lineNbhd b.1).card := Nat.cast_nonneg _
        have hsq : ((linesThrough u \ lineNbhd b.1).card * r) ^ 2 ≤ (Fintype.card F * r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hL hr0) 2
        nlinarith [mul_nonneg hl0 hr0, mul_nonneg (mul_nonneg hl0 hr0) hr0,
          mul_nonneg (le_trans hl0 hL) hr0]

/-! ## Line queries -/

/-- The line-query vector `z` of Lemma 6.5 at an index, or `0` if `h ∈ N(S)`. -/
private def cq_lm (r : ℝ) (h : F × F) (i : NegIdx F) : ℝ :=
  if h ∈ lineNbhd i.1.1 then 0 else lineCoef r i.1.2 h

/-- The shifted line-query vector `w = (|T \ {h}| − |T|) m`. -/
private def cq_lw (r : ℝ) (h : F × F) (i : NegIdx F) : ℝ :=
  (((i.1.2.erase h).card : ℝ) - i.1.2.card) * cq_lm r h i

/-- An index of a line-query block is determined by whether its line set contains `h`. -/
private lemma cq_line_injOn (h : F × F) (b : Finset (F × F) × Finset (F × F)) :
    Set.InjOn (fun i : NegIdx F => decide (h ∈ i.1.2))
      ↑(univ.filter fun i : NegIdx F => (i.1.1, i.1.2.erase h) = b) := by
  intro i hi i' hi' heq
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi hi'
  rw [← hi'] at hi
  obtain ⟨h1, h2⟩ := Prod.mk.inj hi
  simp only [decide_eq_decide] at heq
  refine Subtype.ext (Prod.ext h1 ?_)
  by_cases hT : h ∈ i.1.2
  · rw [← insert_erase hT, ← insert_erase (heq.1 hT), h2]
  · rw [← erase_eq_of_notMem hT, ← erase_eq_of_notMem (mt heq.2 hT), h2]

/-- **Lemma 6.5 for a line query, as a block commutator.** -/
private lemma cq_line_K {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (h : F × F) (i j : NegIdx F) :
    negProj F r p (Sum.inr h) i j *
        ((j.1.1.card + j.1.2.card : ℝ) - (i.1.1.card + i.1.2.card)) =
      if (i.1.1, i.1.2.erase h) = (j.1.1, j.1.2.erase h) then
        cq_lm r h i * cq_lw r h j - cq_lw r h i * cq_lm r h j else 0 := by
  rw [negProj_line_apply hr0 hr1 hp0 hp1]
  by_cases hb : (i.1.1, i.1.2.erase h) = (j.1.1, j.1.2.erase h)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hb
    by_cases hN : h ∈ lineNbhd j.1.1
    · simp [hN, cq_lw, cq_lm, h1]
    · simp only [hN, h1, h2, not_false_eq_true, true_and, ↓reduceIte, cq_lw, cq_lm]
      by_cases hij : i = j
      · subst hij
        ring
      · simp only [hij, ↓reduceIte]
        ring
  · have hc : ¬ (h ∉ lineNbhd j.1.1 ∧ i.1.1 = j.1.1 ∧ i.1.2.erase h = j.1.2.erase h) :=
      fun hc => hb (Prod.ext hc.2.1 hc.2.2)
    simp only [hb, hc, ↓reduceIte, zero_mul]

/-- On a line-query block, `∑ m² ≤ r + r̄ = 1`. -/
private lemma cq_line_sum_m {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : F × F)
    (b : Finset (F × F) × Finset (F × F)) :
    ∑ i ∈ univ.filter (fun i : NegIdx F => (i.1.1, i.1.2.erase h) = b), cq_lm r h i ^ 2 ≤ 1 := by
  calc _ ≤ ∑ c : Bool, cond c r (1 - r) := by
        refine cq_sum_le_of_injOn (fun i : NegIdx F => decide (h ∈ i.1.2)) _ _
          (fun _ _ => mem_univ _) (cq_line_injOn h b) (fun c _ => ?_) fun i _ => ?_
        · cases c with
          | false => simpa using hr1
          | true => simpa using hr0
        · by_cases hN : h ∈ lineNbhd i.1.1
          · simp only [cq_lm, hN, ↓reduceIte]
            by_cases hT : h ∈ i.1.2
            · simpa [hT] using hr0
            · simpa [hT] using hr1
          · by_cases hT : h ∈ i.1.2
            · simp [cq_lm, lineCoef, hN, hT, Real.sq_sqrt hr0]
            · simp [cq_lm, lineCoef, hN, hT, Real.sq_sqrt (sub_nonneg.2 hr1)]
    _ = 1 := by simp

/-- On a line-query block, `∑ w² ≤ r`. -/
private lemma cq_line_sum_w {r : ℝ} (hr0 : 0 ≤ r) (h : F × F)
    (b : Finset (F × F) × Finset (F × F)) :
    ∑ i ∈ univ.filter (fun i : NegIdx F => (i.1.1, i.1.2.erase h) = b), cq_lw r h i ^ 2 ≤ r := by
  calc _ ≤ ∑ c : Bool, cond c r 0 := by
        refine cq_sum_le_of_injOn (fun i : NegIdx F => decide (h ∈ i.1.2)) _ _
          (fun _ _ => mem_univ _) (cq_line_injOn h b) (fun c _ => ?_) fun i _ => ?_
        · cases c with
          | false => simp
          | true => simpa using hr0
        · by_cases hT : h ∈ i.1.2
          · have h1 : ((i.1.2.erase h).card : ℝ) + 1 = i.1.2.card := by
              exact_mod_cast card_erase_add_one hT
            rw [cq_lw, show ((i.1.2.erase h).card : ℝ) - i.1.2.card = -1 by linarith]
            by_cases hN : h ∈ lineNbhd i.1.1
            · simpa [cq_lm, hN, hT] using hr0
            · simp [cq_lm, lineCoef, hN, hT, Real.sq_sqrt hr0]
          · simp [cq_lw, hT]
    _ = r := by simp

/-! ## Lemma 6.6 -/

/-- **Lemma 6.6, with an explicit constant** [CGKLPZ26]: a query changes the number of indices by
`‖Π⁻_v N − N Π⁻_v‖ ≤ 2 √p (1 + q r)`, when `r ≤ p`. -/
theorem norm_negProj_commutator_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hrp : r ≤ p) (v : IncVertex F) :
    ‖negProj F r p v * indexCount F - indexCount F * negProj F r p v‖ ≤
      2 * √p * (1 + Fintype.card F * r) := by
  have hK : ∀ i j, (negProj F r p v * indexCount F - indexCount F * negProj F r p v) i j =
      negProj F r p v i j * ((j.1.1.card + j.1.2.card : ℝ) - (i.1.1.card + i.1.2.card)) := by
    intro i j
    simp only [indexCount, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  have hW : 0 ≤ √p * (1 + Fintype.card F * r) := by positivity
  have hW2 : p * (1 + Fintype.card F * r) ^ 2 = (√p * (1 + Fintype.card F * r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp0.le]
  refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
  rcases v with u | h
  · refine cq_norm_le_of_block _ (fun i : NegIdx F => (i.1.1.erase u, i.1.2 \ linesThrough u))
      (cq_pm r p u) (cq_pw r p u) hW
      (fun i j => (hK i j).trans (cq_point_K hr0 hr1 hp0 hp1 u i j))
      (cq_point_sum_m hr0.le hr1.le hp0.le hp1.le u) fun b => ?_
    rw [← hW2]
    exact cq_point_sum_w hr0.le hr1.le hp0.le u b
  · refine cq_norm_le_of_block _ (fun i : NegIdx F => (i.1.1, i.1.2.erase h))
      (cq_lm r h) (cq_lw r h) hW
      (fun i j => (hK i j).trans (cq_line_K hr0 hr1 hp0 hp1 h i j))
      (cq_line_sum_m hr0.le hr1.le h) fun b => ?_
    rw [← hW2]
    refine (cq_line_sum_w hr0.le h b).trans ?_
    have h1 : 1 ≤ (1 + Fintype.card F * r) ^ 2 := one_le_pow₀ (by
      have : (0 : ℝ) ≤ Fintype.card F * r := by positivity
      linarith)
    nlinarith

/-! ## The weight identity -/

/-- **The weight identity** [CGKLPZ26, Section 6.2]: since `D⁻¹ = I + N/k`,
`P D − D P = −(1/k) D (P N − N P) D` for every matrix `P`. -/
theorem commutator_weightD {k : ℕ} (hk : 0 < k) (P : Matrix (NegIdx F) (NegIdx F) ℝ) :
    P * weightD F k - weightD F k * P =
      -(1 / (k : ℝ)) • (weightD F k * (P * indexCount F - indexCount F * P) * weightD F k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  ext i j
  simp only [weightD, indexCount, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul,
    smul_eq_mul]
  have hi : (0 : ℝ) < k + i.1.1.card + i.1.2.card := by positivity
  have hj : (0 : ℝ) < k + j.1.1.card + j.1.2.card := by positivity
  field_simp
  ring

/-! ## (6.5) and (6.6) -/

variable (F) in
/-- **The query mask** `Δ_v(y, x) = 1[y_v ≠ x_v]` [CGKLPZ26, Lemma 2.10] on the rows and columns of
`Γ`. It is the library's `rectDOn posRead negRead v` (`queryMask_eq_rectDOn`). -/
def queryMask (v : IncVertex F) : Matrix (Σ e : IncEdge F, PosSupp e) (NegSupp F) ℝ :=
  Matrix.of fun y x => if posRead y v = negRead x v then 0 else 1

variable (F) in
/-- **The query mask is the mask of the rectangular adversary bound** [CGKLPZ26, Lemma 2.10]:
`queryMask F v` is the library's `rectDOn posRead negRead v`, by definition. -/
theorem queryMask_eq_rectDOn (v : IncVertex F) :
    queryMask F v = QuantumQueryComplexity.rectDOn posRead negRead v :=
  rfl

variable (F) in
/-- **The query error** `E_v = Π⁺_v (B + C) − (B + C) Π⁻_v` [CGKLPZ26, Section 6.2]. -/
def queryErr (r p : ℝ) (v : IncVertex F) : Matrix (Σ e : IncEdge F, PosIdx e) (NegIdx F) ℝ :=
  posProj F r p v * (stackRows (plantB r p) + stackRows corrC) -
    (stackRows (plantB r p) + stackRows corrC) * negProj F r p v

/-- **`Π⁺_v = (U⁺)ᵀ Y U⁺`**, with `Y = diag(y_v)` on the positive inputs. -/
private lemma mq_posProj_eq (r p : ℝ) (v : IncVertex F) :
    posProj F r p v = (Upos F r p)ᵀ *
      diagonal (fun y : Σ e : IncEdge F, PosSupp e => if y.2.1 v = true then (1 : ℝ) else 0) *
        Upos F r p := by
  have hd : (diagonal fun y : Σ e : IncEdge F, PosSupp e =>
      if y.2.1 v = true then (1 : ℝ) else 0) =
      blockDiagonal' fun e => diagonal fun y : PosSupp e => if y.1 v = true then (1 : ℝ) else 0 :=
    (blockDiagonal'_diagonal fun e (y : PosSupp e) => if y.1 v = true then (1 : ℝ) else 0).symm
  rw [hd, posProj, Upos, blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  rfl

/-- The entry identity behind (6.5): `(y_v − x_v) g = g · 1[y_v ≠ x_v] · (1 − 2 x_v)`. -/
private lemma mq_mask_entry (b c : Bool) (g : ℝ) :
    (if b = true then (1 : ℝ) else 0) * g - g * (if c = true then (1 : ℝ) else 0) =
      g * (if b = c then (0 : ℝ) else 1) * (if c = true then (-1 : ℝ) else 1) := by
  cases b <;> cases c <;> simp

/-- **(6.5)** [CGKLPZ26]: `‖Γ ∘ Δ_v‖ = ‖Π⁺_v Γ̃ − Γ̃ Π⁻_v‖`. -/
theorem norm_hadamard_queryMask {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ =
      ‖posProj F r p v * tildeGamma F r p k - tildeGamma F r p k * negProj F r p v‖ := by
  set Y := diagonal (fun y : Σ e : IncEdge F, PosSupp e => if y.2.1 v = true then (1 : ℝ) else 0)
    with hY
  set X := diagonal (fun x : NegSupp F => if x.1 v = true then (1 : ℝ) else 0) with hX
  set S := diagonal (fun x : NegSupp F => if x.1 v = true then (-1 : ℝ) else 1) with hS
  have hU1 := Upos_transpose_mul hr0 hr1 hp0 hp1 (F := F)
  have hU2 := Upos_mul_transpose hr0 hr1 hp0 hp1 (F := F)
  have hV1 := Uneg_transpose_mul hr0 hr1 hp0 hp1 (F := F)
  have hV2 := Uneg_mul_transpose hr0 hr1 hp0 hp1 (F := F)
  have hpos (M : Matrix (Σ e : IncEdge F, PosIdx e) (NegSupp F) ℝ) :
      Upos F r p * (posProj F r p v * M) = Y * (Upos F r p * M) := by
    rw [mq_posProj_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul, Matrix.mul_assoc]
  have hneg : negProj F r p v * (Uneg F r p)ᵀ = (Uneg F r p)ᵀ * X := by
    rw [negProj, Matrix.mul_assoc, Matrix.mul_assoc, hV2, Matrix.mul_one]
  have hconj : Upos F r p * (posProj F r p v * tildeGamma F r p k -
      tildeGamma F r p k * negProj F r p v) * (Uneg F r p)ᵀ =
      Y * adversaryGamma F r p k - adversaryGamma F r p k * X := by
    simp only [adversaryGamma, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hpos, hneg]
  have hmask : Y * adversaryGamma F r p k - adversaryGamma F r p k * X =
      (1 : Matrix (Σ e : IncEdge F, PosSupp e) (Σ e : IncEdge F, PosSupp e) ℝ) *
        (adversaryGamma F r p k ⊙ queryMask F v) * Sᵀ := by
    rw [Matrix.one_mul]
    ext y x
    rw [hS, diagonal_transpose, mul_diagonal, hadamard_apply, Matrix.sub_apply,
      hY, hX, diagonal_mul, mul_diagonal]
    exact mq_mask_entry _ _ _
  have hS1 : Sᵀ * S = 1 := by
    rw [hS, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext x
    split_ifs <;> norm_num
  have hS2 : S * Sᵀ = 1 := by
    rw [hS, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext x
    split_ifs <;> norm_num
  rw [← norm_mul_mul_transpose_eq hU1 hU2 hV1 hV2 (posProj F r p v * tildeGamma F r p k -
      tildeGamma F r p k * negProj F r p v), hconj, hmask,
    norm_mul_mul_transpose_eq (by simp) (by simp) hS1 hS2]

/-- **The two contributions** [CGKLPZ26, Section 6.2]:
`Π⁺_v Γ̃ − Γ̃ Π⁻_v = E_v D + (B + C)(Π⁻_v D − D Π⁻_v)`. -/
theorem posProj_mul_tildeGamma_sub (r p : ℝ) (k : ℕ) (v : IncVertex F) :
    posProj F r p v * tildeGamma F r p k - tildeGamma F r p k * negProj F r p v =
      queryErr F r p v * weightD F k +
        (stackRows (plantB r p) + stackRows corrC) *
          (negProj F r p v * weightD F k - weightD F k * negProj F r p v) := by
  simp only [tildeGamma, queryErr, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **(6.6)** [CGKLPZ26], multiplied by `‖Γ‖`:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ ‖Π⁻_v N − N Π⁻_v‖ / k`. -/
theorem norm_hadamard_queryMask_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) {k : ℕ} (hk : 0 < k) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ ≤
      ‖queryErr F r p v * weightD F k‖ +
        ‖adversaryGamma F r p k‖ *
          ‖negProj F r p v * indexCount F - indexCount F * negProj F r p v‖ / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set K := negProj F r p v * indexCount F - indexCount F * negProj F r p v
  have h2 : (stackRows (plantB r p) + stackRows corrC) *
      (-(1 / (k : ℝ)) • (weightD F k * K * weightD F k)) =
      -(1 / (k : ℝ)) • (tildeGamma F r p k * K * weightD F k) := by
    rw [Matrix.mul_smul, tildeGamma]
    simp only [Matrix.mul_assoc]
  have h3 : ‖tildeGamma F r p k * K * weightD F k‖ ≤ ‖adversaryGamma F r p k‖ * ‖K‖ := by
    rw [norm_adversaryGamma hr0 hr1 hp0 hp1]
    calc ‖tildeGamma F r p k * K * weightD F k‖
        ≤ ‖tildeGamma F r p k * K‖ * ‖weightD F k‖ := l2_opNorm_mul _ _
      _ ≤ ‖tildeGamma F r p k‖ * ‖K‖ * 1 := by
          gcongr
          · exact l2_opNorm_mul _ _
          · exact norm_weightD_le_one k
      _ = ‖tildeGamma F r p k‖ * ‖K‖ := mul_one _
  rw [norm_hadamard_queryMask hr0 hr1 hp0 hp1 k v, posProj_mul_tildeGamma_sub,
    commutator_weightD hk, h2]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, norm_neg, norm_div, norm_one, RCLike.norm_natCast, one_div, inv_mul_eq_div]
  gcongr

/-- **The denominator, reduced to counting** [CGKLPZ26, (6.6) and Lemma 6.6]:
`‖Γ ∘ Δ_v‖ ≤ ‖E_v D‖ + ‖Γ‖ · 2 √p (1 + q r) / k`, when `r ≤ p`. -/
theorem norm_hadamard_queryMask_le_count {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hrp : r ≤ p) {k : ℕ} (hk : 0 < k) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ ≤
      ‖queryErr F r p v * weightD F k‖ +
        ‖adversaryGamma F r p k‖ * (2 * √p * (1 + Fintype.card F * r)) / k := by
  refine (norm_hadamard_queryMask_le hr0 hr1 hp0 hp1 hk v).trans ?_
  gcongr
  exact norm_negProj_commutator_le hr0 hr1 hp0 hp1 hrp v

end

end QuantumQueryProblems.GraphCollision.Lower
