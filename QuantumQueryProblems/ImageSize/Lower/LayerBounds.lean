import QuantumQueryProblems.ImageSize.Lower.Laws
import QuantumQueryProblems.ImageSize.Lower.Simplex
import QuantumQueryProblems.ImageSize.Square

set_option linter.style.header false

/-! # Bounds for the frozen layers and mixture polynomials

Fixing the zero positions allows averaging the signed sites over exactly
the remaining coordinates. Combine the corresponding orthogonality with the
uniform extrapolation estimate and the constructed count laws.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Real QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
  QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {m j h d b K L : ℕ} {t z : ℝ} {μ B : NL} {w : ℕ → ℝ}
  {F : (Fin m → ℕ) → ℝ} {G : ℕ → ℝ}

private theorem abs_common_pairing_le (hp : Positive μ) (he : μ 1 = 1)
    (hw : μ w = 0) (U : Finset (Fin m)) (hj : j ≤ U.card) {A C r : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hF : iid μ m (fun x => F x ^ 2) ≤ A ^ 2)
    (hw₂ : μ (fun x => w x ^ 2) ≤ C ^ 2)
    (hr : ∀ S ∈ powersetCard j U, iid μ m (fun x => F x * siteDensity w S x) = r) :
    |r| ≤ A * C ^ j / √(U.card.choose j : ℝ) := by
  let V := powersetCard j U
  let W := fun x => ∑ S ∈ V, siteDensity w S x
  let n : ℝ := U.card.choose j
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.choose_pos hj
  have hcross : iid μ m (fun x => F x * W x) = n * r := by
    unfold W
    simp_rw [mul_sum]
    rw [esum _ V (fun S x => F x * siteDensity w S x), sum_congr rfl hr, sum_const,
      nsmul_eq_mul, card_powersetCard]
  have hsq : iid μ m (fun x => W x ^ 2) = n * (μ (fun x => w x ^ 2)) ^ j := by
    unfold W
    simp_rw [sq (∑ _ ∈ _, _), sum_mul_sum]
    rw [esum _ V (fun S x => ∑ T ∈ V, siteDensity w S x * siteDensity w T x)]
    calc
      _ = ∑ _S ∈ V, (μ (fun x => w x ^ 2)) ^ j := by
        refine sum_congr rfl fun S hS => ?_
        rw [esum _ V (fun T x => siteDensity w S x * siteDensity w T x)]
        simp_rw [iid_siteDensity_mul he hw S]
        rw [sum_ite_eq_of_mem _ _ _ hS, (mem_powersetCard.mp hS).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]
  have cs := law_cauchy_schwarz (iid_pos hp m) F W
  rw [hcross, hsq] at cs
  have hnn := hp (fun x => w x ^ 2) (fun _ => sq_nonneg _)
  have hle := cs.trans (mul_le_mul hF
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hw₂ j) hn.le)
    (by positivity) (sq_nonneg _))
  change |r| ≤ A * C ^ j / √n
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, div_pow, Real.sq_sqrt hn.le, mul_pow, pow_right_comm C, le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ hn
  linarith

/-- Replacing the law by an atom at zero on `T` is equivalent to freezing
these coordinates before evaluating the test. -/
theorem frozen_productLaw (hF : Low coord d F) (he : μ 1 = 1)
    (hw : ∀ f, B f = μ (fun a => f a * w a)) {S T : Finset (Fin m)} (hst : Disjoint S T) :
    productLaw m (markedLaws μ B (atom 0) S T) F =
      iid μ m (fun x => F (fun i => if i ∈ T then 0 else x i) * siteDensity w S x) := by
  refine onMonomials coord (fun _ f =>
    productLaw m (markedLaws μ B (atom 0) S T) f =
      iid μ m (fun x => f (fun i => if i ∈ T then 0 else x i) * siteDensity w S x)) ?_ ?_ hF
  · intro a f g hf hg
    simp only [eadd, add_mul, hf, hg]
  · intro a c j _
    simp only [coord, siteDensity, mul_assoc, ← prod_mul_distrib, escale]
    rw [productLaw_prod _ (fun i x => (x : ℝ) ^ j i),
      iid_prod μ (fun i x => ((if i ∈ T then 0 else x : ℕ) : ℝ) ^ j i *
        (if i ∈ S then w x else 1))]
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases hs : i ∈ S
    · simp [markedLaws, hs, disjoint_left.mp hst hs, hw]
    by_cases ht : i ∈ T
    · simp [markedLaws, hs, ht, econst, he]
    simp [markedLaws, hs, ht]

/-- Frozen layer estimate including the main term when `j = 0`. The denominator
counts all choices of `j` sites among the `m - h + j` unfrozen positions. -/
theorem abs_layerPairing_sub_le (hF : Low coord d F) (hsym : CountSymmetric F)
    (hp : Positive μ) (he : μ 1 = 1) (hB : B 1 = 0)
    (hw : ∀ f, B f = μ (fun a => f a * w a)) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hw₂ : μ (fun x => w x ^ 2) ≤ C ^ 2)
    (herr : ∀ T : Finset (Fin m),
      iid μ m (fun x => (F (fun i => if i ∈ T then 0 else x i) - G T.card) ^ 2) ≤ A ^ 2)
    (hj : j ≤ h) (hh : h ≤ m) :
    |layerPairing μ B (atom 0) F h j - (if j = 0 then G h else 0)| ≤
      A * C ^ j / √((m - h + j).choose j : ℝ) := by
  let T := initialSites m (h - j)
  have ht : T.card = h - j := card_initialSites (by omega)
  have hu : Tᶜ.card = m - h + j := by rw [card_compl, Fintype.card_fin, ht]; omega
  have hw₀ : μ w = 0 := by
    rw [hw] at hB
    simpa using hB
  rw [← hu]
  refine abs_common_pairing_le hp he hw₀ Tᶜ (by omega) hA hC (herr T) hw₂ ?_
  intro S hs
  obtain ⟨hst, hcard⟩ := mem_powersetCard.mp hs
  have hdis := subset_compl_iff_disjoint_right.mp hst
  have hmass : iid μ m (siteDensity w S) = if j = 0 then 1 else 0 := by
    have hs₀ : (S = ∅) ↔ j = 0 := by rw [← hcard, card_eq_zero]
    have hx (x : Fin m → ℕ) : siteDensity w ∅ x = 1 := by simp [siteDensity]
    have hh' := iid_siteDensity_mul he hw₀ S ∅
    simp only [hx, mul_one, hs₀, hcard] at hh'
    rw [hh']
    by_cases h₀ : j = 0 <;> simp [h₀]
  simp only [sub_mul, esub, escale]
  rw [← frozen_productLaw hF he hw hdis,
    markedLaws_eq_layerPairing hF hsym μ B (atom 0) hdis, hcard, ht,
    Nat.add_sub_of_le hj, hmass]
  by_cases hj₀ : j = 0 <;> simp [hj₀]


namespace SignedLaws

/-- Uniform bound on the mixture polynomials over the positive parameter interval. -/
theorem mixture_bound (laws : SignedLaws b t μ B)
    (hF : Low coord d F) (hsym : CountSymmetric F) (hG : ∀ a, |G a| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - G (zeros x)| ≤ 1 / 10000)
    (hd : d * K ≤ L) (hK : 0 < K) (ht : 0 ≤ t) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40)
    (hj : j ≤ m) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 64)) :
    |(mixturePolynomial μ B (atom 0) F j).eval z| ≤
      2 * 66 ^ j / √(m.choose j : ℝ) := by
  have hp := laws.pos z hz
  have hm := laws.mass z
  obtain ⟨w, hw, hw₂⟩ := (laws.dominates z hz).exists_density_sq hp hm (by norm_num)
  have hsq := iid_approximant_sq hF hG ha hd hK ht htK hp hm (laws.iid_exp_bound ht hz hc)
  rw [eval_mixturePolynomial hF hsym μ B (atom 0) hj]
  exact abs_averagedPairing_le hp hm laws.signedMass hw hj (by norm_num) (by norm_num) hsq hw₂

/-- The same laws control every signed layer pairing. The error is measured
relative to the value at `h` for the term with no signed coordinates, and
relative to zero for every positive order. -/
theorem layer_bound (laws : SignedLaws b t μ B)
    (hF : Low coord d F) (hsym : CountSymmetric F) (hG : ∀ a, |G a| ≤ 1)
    (ha : ∀ x, size x ≤ L → |F x - G (zeros x)| ≤ 1 / 10000)
    (hd : d * K ≤ L) (hK : 0 < K) (ht : 0 ≤ t) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40) (hj : j ≤ h) (hh : h ≤ m) :
    |layerPairing μ B (atom 0) F h j - (if j = 0 then G h else 0)| ≤
      (1 / 5000) * 66 ^ j / √((m - h + j).choose j : ℝ) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 64) := by norm_num
  have he : mix μ (atom 0 + B) 0 = μ := by simp [mix]
  have hp : Positive μ := by simpa only [he] using laws.pos 0 h₀
  have hdom : Dominated 66 B μ := by simpa only [he] using laws.dominates 0 h₀
  obtain ⟨w, hw, hw₂⟩ := hdom.exists_density_sq hp laws.baseMass (by norm_num)
  have hexp := laws.iid_exp_bound ht h₀ hc
  rw [he] at hexp
  have hsq := iid_frozen_error_sq hF hG ha hd hK ht htK hp laws.baseMass hexp laws.basePresent
  exact abs_layerPairing_sub_le hF hsym hp laws.baseMass laws.signedMass hw
    (by norm_num) (by norm_num) hw₂ hsq hj hh

end SignedLaws


/-- Numerical bound on the signed layer of order `j`. -/
def layerBudget (m h j : ℕ) : ℝ :=
  (1 / 5000) * 66 ^ j / √((m - h + j).choose j : ℝ)

/-- Cost of the low signed orders and the discarded correction terms. -/
def correctionBudget (m k J h : ℕ) : ℝ :=
  layerBudget m h 0 +
    (∑ j ∈ Ico 1 (J + 1), |Ring.choose ((h : ℝ) - k) j| * layerBudget m h j) +
    2 ^ (k + h) * ∑ j ∈ Ico (J + 1) (h + 1), layerBudget m h j

private theorem layerBudget_nonneg (m h j : ℕ) : 0 ≤ layerBudget m h j := by
  unfold layerBudget
  positivity

/-- The dual inequality requires only numerical signed-order estimates once
the mixture polynomials have been constructed. -/
theorem layer_dual_obstruction (μ B D : NL) (F : (Fin m → ℕ) → ℝ)
    {k J q : ℕ} (nodes : Finset ℕ) (G : ℕ → ℝ) (hk : J ≤ k)
    (hcard : q + 1 ≤ nodes.card) (hq : 0 < q) (hqm : q ≤ m - J + 1)
    (hnode : ∀ h ∈ nodes, J ≤ h ∧ h ≤ m)
    (hb : ∀ h ∈ nodes, ∀ j ≤ h,
      |layerPairing μ B D F h j - (if j = 0 then G h else 0)| ≤ layerBudget m h j) :
    |∑ h ∈ nodes, dualWeight nodes k h * G h| ≤
      ∑ h ∈ nodes, |dualWeight nodes k h| *
        (correctionBudget m k J h + taylorRemainder m k J q h (mixturePolynomial μ B D F)) := by
  let δ := fun h => ∑ j ∈ Ico (J + 1) (h + 1), layerBudget m h j
  have hn (h : ℕ) (_ : h ∈ nodes) : 0 ≤ δ h :=
    sum_nonneg fun _ _ => layerBudget_nonneg ..
  have hu (h : ℕ) (hh : h ∈ nodes) (j : ℕ) (hj : 0 < j) (hjh : j ≤ h) :
      |layerPairing μ B D F h j| ≤ layerBudget m h j := by
    simpa only [ite_eq_right hj.ne', sub_zero] using hb h hh j hjh
  have ht (h : ℕ) (hh : h ∈ nodes) (j : ℕ) (hj : J < j) (hjh : j ≤ h) :
      |layerPairing μ B D F h j| ≤ δ h := by
    refine (hu h hh j (by omega) hjh).trans ?_
    exact single_le_sum (f := layerBudget m h) (fun _ _ => layerBudget_nonneg ..)
      (show j ∈ Ico (J + 1) (h + 1) by simp only [mem_Ico]; omega)
  refine (mixture_dual_obstruction μ B D F nodes G δ hk hcard hq hqm hnode hn ht).trans ?_
  apply sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold correctionBudget pairingError
  refine add_le_add_left ?_ _
  refine add_le_add_left ?_ _
  apply add_le_add
  · simpa using hb h hh 0 (Nat.zero_le _)
  · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    have hJ := (hnode h hh).1
    exact hu h hh j hj₁ (by omega)

/-- A necessary finite condition on the list approximate degree. A sufficiently
small degree forces a family of bounded low-degree polynomials satisfying
the dual inequality for every admissible set of integer nodes. The signed
measures, count test, and frozen coordinates are all eliminated. -/
theorem list_dual_obstruction {N R l a : ℕ} (g : ℕ → Bool)
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hd : approxDegree N R g (1 / 10000) * K ≤ L) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40) :
    ∃ P : ℕ → Polynomial ℝ,
      (∀ i ≤ m, (P i).natDegree ≤ approxDegree N R g (1 / 10000) / (b + 1) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |(P i).eval z| ≤ 2 * 66 ^ i / √(m.choose i : ℝ)) ∧
      ∀ (k J q : ℕ) (nodes : Finset ℕ), J ≤ k → q + 1 ≤ nodes.card →
        0 < q → q ≤ m - J + 1 → (∀ h ∈ nodes, J ≤ h ∧ h ≤ m) →
        |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))| ≤
          ∑ h ∈ nodes, |dualWeight nodes k h| *
            (correctionBudget m k J h + taylorRemainder m k J q h P) := by
  let G := fun h => QuantumQueryComplexity.bit (g (a + h))
  have hG (h : ℕ) : |G h| ≤ 1 := by
    unfold G QuantumQueryComplexity.bit
    split <;> norm_num
  obtain ⟨F, hF, hs, ha⟩ := symmetric_simplex N m l a hR
    (by norm_num : (0 : ℝ) ≤ 1 / 10000) g
  have hae (x : Fin m → ℕ) (hx : size x ≤ L) : |F x - G (zeros x)| ≤ 1 / 10000 :=
    ha x (by omega)
  obtain ⟨μ, B, laws⟩ := exists_signed_laws hb ht hbt
  refine ⟨mixturePolynomial μ B (atom 0) F, ?_, ?_⟩
  · intro i hi
    exact ⟨natDegree_mixturePolynomial_le hF hs laws.matchesThrough hi,
      fun _ hz => laws.mixture_bound hF hs hG hae hd hK ht.le htK hc hi hz⟩
  · intro k J q nodes hk hcard hq hqm hnode
    apply layer_dual_obstruction μ B (atom 0) F nodes G hk hcard hq hqm hnode
    intro u hu j hj
    exact laws.layer_bound hF hs hG hae hd hK ht.le htK hc hj (hnode u hu).2

end
end QuantumQueryProblems.ImageSize.Lower
