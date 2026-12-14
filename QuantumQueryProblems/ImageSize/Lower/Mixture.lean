import QuantumQueryProblems.ImageSize.Lower.Orthogonality
import QuantumQueryProblems.Surjectivity.Lower.Mixture

set_option linter.style.header false

/-! # Mixture polynomials with signed coordinates

Insert the same signed law at a uniformly chosen set of sites. The mixture
outside that set compresses the degree of every polynomial test by `b+1`.
The signed law may have a different density at each mixture parameter.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Polynomial QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
  QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {m j d b : ℕ} {μ ν B E : NL}

/-- Product of a possibly different signed count law at each position. -/
def productLaw : (m : ℕ) → (Fin m → NL) → Law (Fin m → ℕ)
  | 0, _ => LinearMap.proj (fun _ => 0)
  | m + 1, L =>
    { toFun := fun F => L 0 fun a =>
        productLaw m (fun i => L i.succ) fun x => F (Fin.cons a x)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, eadd]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, escale] }

/-- Product expectations factor on separable tests. -/
theorem productLaw_prod (L : Fin m → NL) (f : Fin m → ℕ → ℝ) :
    productLaw m L (fun x => ∏ i, f i (x i)) = ∏ i, L i (f i) := by
  induction m with
  | zero => simp [productLaw]
  | succ m ih =>
    simp only [productLaw, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, escale, ih (fun i => L i.succ) (fun i => f i.succ)]
    simp_rw [mul_comm _ (∏ i : Fin m, L i.succ (f i.succ)), escale]

/-- Product change of density, requiring no symmetry or polynomial assumption. -/
theorem productLaw_density (L : Fin m → NL) (W : Fin m → ℕ → ℝ)
    (hw : ∀ i f, L i f = E (fun a => f a * W i a)) (F : (Fin m → ℕ) → ℝ) :
    productLaw m L F = iid E m (fun x => F x * ∏ i, W i (x i)) := by
  induction m with
  | zero => simp [productLaw, iid]
  | succ m ih =>
    simp only [productLaw, iid, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [hw 0]
    apply congrArg E
    funext a
    rw [ih (fun i => L i.succ) (fun i => W i.succ) (fun i => hw i.succ)]
    rw [mul_comm _ (W 0 a), ← escale]
    congr 1
    funext x
    ring

/-- Evaluate the product with law `B` on `S` and law `E` elsewhere. -/
def sitePairing (E B : NL) (S : Finset (Fin m)) : Law (Fin m → ℕ) :=
  productLaw m fun i => if i ∈ S then B else E

/-- Average of the product pairings over all sets of the given size. -/
def averagedPairing (E B : NL) (j : ℕ) (F : (Fin m → ℕ) → ℝ) : ℝ :=
  (∑ S ∈ powersetCard j univ, sitePairing E B S F) / (m.choose j : ℝ)

/-- A density representation relates the signed product pairing to the
orthogonal density estimate. -/
theorem averagedPairing_eq_signedAverage {w : ℕ → ℝ}
    (hw : ∀ f, B f = E (fun a => f a * w a)) (j : ℕ) (F : (Fin m → ℕ) → ℝ) :
    averagedPairing E B j F = signedAverage E w j F := by
  unfold averagedPairing signedAverage densitySum
  simp_rw [mul_sum]
  rw [esum _ (powersetCard j univ) (fun S x => F x * siteDensity w S x)]
  congr 1
  apply sum_congr rfl
  intro S _
  apply productLaw_density _ (fun i a => if i ∈ S then w a else 1)
  intro i f
  by_cases hi : i ∈ S
  · simp [hi, hw]
  · simp [hi]

/-- The bound in (7) for the actual product pairing, with a density
representing the signed law at this parameter. -/
theorem abs_averagedPairing_le {w : ℕ → ℝ} (hp : Positive E) (hE : E 1 = 1)
    (hB : B 1 = 0) (hw : ∀ f, B f = E (fun a => f a * w a))
    (hj : j ≤ m) {F : (Fin m → ℕ) → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hF : iid E m (fun x => F x ^ 2) ≤ A ^ 2) (hw₂ : E (fun x => w x ^ 2) ≤ C ^ 2) :
    |averagedPairing E B j F| ≤ A * C ^ j / Real.sqrt (m.choose j : ℝ) := by
  have hzero : E w = 0 := by
    rw [hw] at hB
    simpa using hB
  rw [averagedPairing_eq_signedAverage hw]
  exact abs_signedAverage_le hp hE hzero hj hA hC hF hw₂

/-- Moment matching compresses the degree even with a fixed signed law on
a prescribed set of coordinates. -/
theorem sitePairing_poly (h : Matches b μ ν) (B : NL) (S : Finset (Fin m))
    {F : (Fin m → ℕ) → ℝ} (hF : Low coord d F) :
    Poly (d / (b + 1)) (fun z => sitePairing (mix μ ν z) B S F) := by
  refine onMonomials coord
    (fun e f => Poly (e / (b + 1)) (fun z => sitePairing (mix μ ν z) B S f)) ?_ ?_ hF
  · intro e f g hf hg
    simp only [eadd]
    exact hf.add hg
  · intro e c a ha
    have hh (i : Fin m) : Poly (a i / (b + 1))
        (fun z => (if i ∈ S then B else mix μ ν z) (fun x => (x : ℝ) ^ a i)) := by
      by_cases hi : i ∈ S
      · simp only [ite_eq_left hi]
        exact Poly.const ..
      · simp only [ite_eq_right hi]
        exact mix_moment h _
    choose p hp he using hh
    refine ⟨C c * ∏ i, p i, ?_, ?_⟩
    · refine (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans ?_)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mpr
      rw [Finset.sum_mul]
      refine (sum_le_sum fun i _ => ?_).trans ha
      exact (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mp (hp i)
    · intro z
      simp only [coord, eval_mul, eval_C, eval_prod, escale, sitePairing]
      rw [productLaw_prod _ (fun i x => (x : ℝ) ^ a i)]
      simp_rw [he]

/-- The compressed polynomial `p_j` of Section 3, valid for every real
parameter irrespective of positivity of the mixture. -/
theorem averagedPairing_poly (h : Matches b μ ν) (B : NL) (j : ℕ)
    {F : (Fin m → ℕ) → ℝ} (hF : Low coord d F) :
    Poly (d / (b + 1)) (fun z => averagedPairing (mix μ ν z) B j F) := by
  have hsum := Poly.sum (powersetCard j univ)
    (fun S z => sitePairing (mix μ ν z) B S F) (fun S _ => sitePairing_poly h B S hF)
  simpa only [averagedPairing, div_eq_inv_mul] using hsum.scale (m.choose j : ℝ)⁻¹

end
end QuantumQueryProblems.ImageSize.Lower
