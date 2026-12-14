import QuantumQueryProblems.ImageSize.Lower.Mixture
import QuantumQueryProblems.ImageSize.Lower.Obstruction
import Mathlib.Tactic.FinCases

set_option linter.style.header false

/-! # Symmetric product pairings and the Bernstein expansion

A symmetric polynomial test sees only the numbers of sites with each law.
Expand the mixture over subsets and then expand its signed endpoint over
subsets once more. The result supplies the coefficient identity in the
dual obstruction directly from the independent count experiment.
-/

namespace QuantumQueryProblems.ImageSize.Lower

open Finset Polynomial QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
  QuantumQueryProblems.Surjectivity.Lower

noncomputable section

variable {m d b : ℕ} {F : (Fin m → ℕ) → ℝ} {μ ν B D : NL}

/-- Invariance under relabeling the experimental coordinates. -/
def CountSymmetric (F : (Fin m → ℕ) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin m)) (x : Fin m → ℕ), F (x ∘ e) = F x

/-- Permuting laws agrees with permuting the arguments of a polynomial test. -/
theorem productLaw_perm (hF : Low coord d F) (L : Fin m → NL) (e : Equiv.Perm (Fin m)) :
    productLaw m (L ∘ e) F = productLaw m L (fun x => F (x ∘ e)) := by
  refine onMonomials coord (fun _ f =>
    productLaw m (L ∘ e) f = productLaw m L (fun x => f (x ∘ e))) ?_ ?_ hF
  · intro a f g hf hg
    simp only [eadd, hf, hg]
  · intro a c j _
    have hr (x : Fin m → ℕ) :
        ∏ i, (x (e i) : ℝ) ^ j i = ∏ i, (x i : ℝ) ^ j (e.symm i) := by
      apply Fintype.prod_equiv e
      intro i
      simp
    simp only [coord, Function.comp_apply, hr, escale]
    rw [productLaw_prod _ (fun i x => (x : ℝ) ^ j i),
      productLaw_prod _ (fun i x => (x : ℝ) ^ j (e.symm i))]
    congr 1
    apply Fintype.prod_equiv e
    intro i
    simp

private theorem perm_of_fiber_card (f g : Fin m → Fin 3)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, f i = g (e i) := by
  let t (a : Fin 3) : {i // f i = a} ≃ {i // g i = a} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using h a)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun i => ?_⟩
  change f i = g (t (f i) ⟨i, rfl⟩).val
  exact (t (f i) ⟨i, rfl⟩).property.symm

private def color (S T : Finset (Fin m)) (i : Fin m) : Fin 3 :=
  if i ∈ S then 0 else if i ∈ T then 1 else 2

private theorem color_card {S T : Finset (Fin m)} (h : Disjoint S T) (a : Fin 3) :
    #{i | color S T i = a} =
      if a = 0 then S.card else if a = 1 then T.card else m - (S.card + T.card) := by
  fin_cases a
  · have he : ({i | color S T i = 0} : Finset (Fin m)) = S := by
      ext i
      rw [mem_filter]
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [color, hs, ht]
    simp [he]
  · have he : ({i | color S T i = 1} : Finset (Fin m)) = T := by
      ext i
      rw [mem_filter]
      by_cases hs : i ∈ S
      · simp [color, hs, disjoint_left.mp h hs]
      · by_cases ht : i ∈ T <;> simp [color, hs, ht]
    simp [he]
  · have he : ({i | color S T i = 2} : Finset (Fin m)) = (S ∪ T)ᶜ := by
      ext i
      rw [mem_filter]
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [color, hs, ht]
    have hh := congrArg Finset.card he
    rw [card_compl, card_union_of_disjoint h] at hh
    simpa using hh

/-- Product law with two disjoint marked sets, the remainder having law `μ`. -/
def markedLaws (μ B D : NL) (S T : Finset (Fin m)) (i : Fin m) : NL :=
  if i ∈ S then B else if i ∈ T then D else μ

/-- The value of a symmetric polynomial on three groups of independent laws
is determined by the sizes of the marked sets. -/
theorem markedLaws_congr (hF : Low coord d F) (hsym : CountSymmetric F) (μ B D : NL)
    {S T U V : Finset (Fin m)} (hst : Disjoint S T) (huv : Disjoint U V)
    (hs : S.card = U.card) (ht : T.card = V.card) :
    productLaw m (markedLaws μ B D S T) F = productLaw m (markedLaws μ B D U V) F := by
  obtain ⟨e, he⟩ := perm_of_fiber_card (color S T) (color U V)
    (fun a => by rw [color_card hst a, color_card huv a, hs, ht])
  have hL : markedLaws μ B D S T = markedLaws μ B D U V ∘ e := by
    funext i
    have hi := he i
    simp only [color] at hi
    simp only [markedLaws, Function.comp_apply]
    split_ifs at * <;> first | rfl | norm_num at hi
  rw [hL, productLaw_perm hF]
  simp_rw [hsym e]

/-- The first `j` coordinates. -/
def initialSites (m j : ℕ) : Finset (Fin m) := {i | i.val < j}

theorem card_initialSites {j : ℕ} (hj : j ≤ m) : (initialSites m j).card = j := by
  conv_rhs => rw [← card_range j]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ t _ ht
    exact Fin.ext ht
  · intro i hi
    have hh := mem_range.mp hi
    exact ⟨⟨i, hh.trans_le hj⟩, by simp [initialSites, hh], rfl⟩

/-- The pairing with `j` signed factors, `h-j` point masses and `m-h` base laws. -/
def layerPairing (μ B D : NL) (F : (Fin m → ℕ) → ℝ) (h j : ℕ) : ℝ :=
  productLaw m (markedLaws μ B D (initialSites m j)
    (initialSites m h \ initialSites m j)) F

/-- The positions chosen to evaluate a layer pairing are immaterial. -/
theorem markedLaws_eq_layerPairing (hF : Low coord d F) (hsym : CountSymmetric F)
    (μ B D : NL) {S T : Finset (Fin m)} (hst : Disjoint S T) :
    productLaw m (markedLaws μ B D S T) F =
      layerPairing μ B D F (S.card + T.card) S.card := by
  have htotal : S.card + T.card ≤ m := by
    rw [← card_union_of_disjoint hst]
    simpa using card_le_univ (S ∪ T)
  have hsub : initialSites m S.card ⊆ initialSites m (S.card + T.card) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (Nat.le_add_right ..)⟩
  unfold layerPairing
  apply markedLaws_congr hF hsym μ B D hst disjoint_sdiff
  · exact (card_initialSites (by omega)).symm
  · rw [card_sdiff_of_subset hsub, card_initialSites htotal, card_initialSites (by omega)]
    omega


private theorem productLaw_expand_monomial (S : Finset (Fin m)) (A B : NL)
    (U : Fin m → NL) (x y : ℝ) (f : Fin m → ℕ → ℝ) :
    (∏ i, (if i ∈ S then x • A + y • B else U i) (f i)) =
      ∑ T ∈ S.powerset, x ^ T.card * y ^ (S.card - T.card) *
        ∏ i, (if i ∈ T then A else if i ∈ S then B else U i) (f i) := by
  have hleft :
      (∏ i, (if i ∈ S then x • A + y • B else U i) (f i)) =
      (∏ i ∈ S, (x * A (f i) + y * B (f i))) * ∏ i ∈ Sᶜ, U i (f i) := by
    rw [← prod_mul_prod_compl S]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_left hi]
      rfl
    · refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (mem_compl.mp hi)]
  rw [hleft, prod_add, sum_mul]
  apply sum_congr rfl
  intro T hT
  have ht := mem_powerset.mp hT
  let H := fun i => (if i ∈ T then A else if i ∈ S then B else U i) (f i)
  have h₁ : ∏ i ∈ T, H i = ∏ i ∈ T, A (f i) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [H, ite_eq_left hi]
  have h₂ : ∏ i ∈ S \ T, H i = ∏ i ∈ S \ T, B (f i) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [H, ite_eq_right (mem_sdiff.mp hi).2, ite_eq_left (mem_sdiff.mp hi).1]
  have h₃ : ∏ i ∈ Sᶜ, H i = ∏ i ∈ Sᶜ, U i (f i) := by
    refine prod_congr rfl fun i hi => ?_
    have hs := mem_compl.mp hi
    simp only [H, ite_eq_right hs, ite_eq_right (show i ∉ T from fun h => hs (ht h))]
  rw [← prod_mul_prod_compl S H, ← prod_sdiff (f := H) ht, h₁, h₂, h₃,
    prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset ht]
  ring

/-- Expand affine laws on selected coordinates by distributing the product.
The remaining positions keep their original individual laws. -/
theorem productLaw_expand (hF : Low coord d F) (S : Finset (Fin m)) (A B : NL)
    (U : Fin m → NL) (x y : ℝ) :
    productLaw m (fun i => if i ∈ S then x • A + y • B else U i) F =
      ∑ T ∈ S.powerset, x ^ T.card * y ^ (S.card - T.card) *
        productLaw m (fun i => if i ∈ T then A else if i ∈ S then B else U i) F := by
  refine onMonomials coord (fun _ f =>
    productLaw m (fun i => if i ∈ S then x • A + y • B else U i) f =
      ∑ T ∈ S.powerset, x ^ T.card * y ^ (S.card - T.card) *
        productLaw m (fun i => if i ∈ T then A else if i ∈ S then B else U i) f)
    ?_ ?_ hF
  · intro a f g hf hg
    simp only [eadd, hf, hg, mul_add, sum_add_distrib]
  · intro a c j _
    simp only [coord, escale, productLaw_prod _ (fun i x => (x : ℝ) ^ j i)]
    rw [productLaw_expand_monomial S A B U x y (fun i x => (x : ℝ) ^ j i), mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..


/-- Expand the endpoint `D+B` on the second marked set. This computes the
right hand side of (9) for a fixed number of initial signed sites. -/
theorem productLaw_add_eq_expandedLayer (hF : Low coord d F) (hsym : CountSymmetric F)
    (μ B D : NL) {S T : Finset (Fin m)} (hst : Disjoint S T) :
    productLaw m (markedLaws μ B (D + B) S T) F =
      expandedLayer (S.card + T.card) S.card (layerPairing μ B D F (S.card + T.card)) := by
  let U := fun i => if i ∈ S then B else μ
  have hL : markedLaws μ B (D + B) S T =
      (fun i => if i ∈ T then (1 : ℝ) • B + (1 : ℝ) • D else U i) := by
    funext i
    by_cases hs : i ∈ S
    · simp [markedLaws, U, hs, disjoint_left.mp hst hs]
    · simp [markedLaws, U, hs, add_comm]
  rw [hL, productLaw_expand hF, sum_powerset, expandedLayer, Nat.add_sub_cancel_left]
  apply sum_congr rfl
  intro a _
  rw [← nsmul_eq_mul, ← sum_powersetCard a T
    (fun n => layerPairing μ B D F (S.card + T.card) (S.card + n))]
  refine sum_congr rfl ?_
  intro V hV
  have hvt := (mem_powersetCard.mp hV).1
  have hsv : Disjoint S V := hst.mono_right hvt
  have hdis : Disjoint (S ∪ V) (T \ V) := by
    rw [disjoint_union_left]
    exact ⟨hst.mono_right sdiff_subset, disjoint_sdiff⟩
  have hL' : (fun i => if i ∈ V then B else if i ∈ T then D else U i) =
      markedLaws μ B D (S ∪ V) (T \ V) := by
    funext i
    by_cases hi : i ∈ V
    · simp [hi, markedLaws]
    by_cases hs : i ∈ S
    · simp [U, hi, hs, disjoint_left.mp hst hs, markedLaws]
    simp [U, hi, hs, markedLaws]
  rw [one_pow, one_pow, mul_one, one_mul, hL', markedLaws_eq_layerPairing hF hsym μ B D hdis,
    card_union_of_disjoint hsv, card_sdiff_of_subset hvt, add_assoc,
    Nat.add_sub_of_le (card_le_card hvt)]


/-- Explicit Bernstein expansion of the count experiment with `i` signed sites. -/
def mixturePolynomial (μ B D : NL) (F : (Fin m → ℕ) → ℝ) (i : ℕ) : ℝ[X] :=
  ∑ a ∈ range (m - i + 1),
    expandedLayer (i + a) i (layerPairing μ B D F (i + a)) •
      bernsteinPolynomial ℝ (m - i) a

/-- The Bernstein expansion evaluates to the product experiment on every
real parameter, including those outside the probability interval. -/
theorem eval_mixturePolynomial_sites (hF : Low coord d F) (hsym : CountSymmetric F)
    (μ B D : NL) (S : Finset (Fin m)) (z : ℝ) :
    (mixturePolynomial μ B D F S.card).eval z =
      sitePairing (mix μ (D + B) z) B S F := by
  have hL : (fun i => if i ∈ S then B else mix μ (D + B) z) =
      (fun i => if i ∈ Sᶜ then z • (D + B) + (1 - z) • μ else B) := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix, hi, add_comm]
  rw [sitePairing, hL, productLaw_expand hF Sᶜ (D + B) μ (fun _ => B),
    sum_powerset, card_compl, Fintype.card_fin, mixturePolynomial, eval_finsetSum]
  apply sum_congr rfl
  intro a _
  let value := expandedLayer (S.card + a) S.card (layerPairing μ B D F (S.card + a))
  calc
    _ = ∑ _T ∈ powersetCard a Sᶜ, z ^ a * (1 - z) ^ (m - S.card - a) * value := by
      rw [sum_const, card_powersetCard, card_compl, Fintype.card_fin, nsmul_eq_mul,
        eval_smul, smul_eq_mul, bernsteinPolynomial, eval_mul, eval_mul, eval_natCast,
        eval_pow, eval_X, eval_pow, eval_sub, eval_one, eval_X]
      dsimp only [value]
      ring
    _ = _ := by
      refine sum_congr rfl ?_
      intro T ht
      obtain ⟨hts, hcard⟩ := mem_powersetCard.mp ht
      have hdis := (subset_compl_iff_disjoint_right.mp hts).symm
      have hL' : (fun i => if i ∈ T then D + B else if i ∈ Sᶜ then μ else B) =
          markedLaws μ B (D + B) S T := by
        funext i
        by_cases hs : i ∈ S
        · simp [hs, disjoint_left.mp hdis hs, markedLaws]
        simp [hs, markedLaws]
      rw [hL', productLaw_add_eq_expandedLayer hF hsym μ B D hdis, hcard]

/-- Averaging the choice of the signed sites therefore gives the same polynomial. -/
theorem eval_mixturePolynomial (hF : Low coord d F) (hsym : CountSymmetric F)
    (μ B D : NL) {i : ℕ} (hi : i ≤ m) (z : ℝ) :
    (mixturePolynomial μ B D F i).eval z =
      averagedPairing (mix μ (D + B) z) B i F := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold averagedPairing
  simp_rw [← eval_mixturePolynomial_sites hF hsym μ B D]
  rw [sum_powersetCard i univ (fun a => (mixturePolynomial μ B D F a).eval z),
    card_fin, nsmul_eq_mul]
  field_simp

/-- Moment matching supplies the compressed degree of the explicit expansion. -/
theorem natDegree_mixturePolynomial_le (hF : Low coord d F) (hsym : CountSymmetric F)
    (hmatch : Matches b μ (D + B)) {i : ℕ} (hi : i ≤ m) :
    (mixturePolynomial μ B D F i).natDegree ≤ d / (b + 1) := by
  obtain ⟨p, hp, he⟩ := averagedPairing_poly hmatch B i hF
  have heq : mixturePolynomial μ B D F i = p := by
    apply Polynomial.funext
    intro z
    rw [he, eval_mixturePolynomial hF hsym μ B D hi]
  rw [heq]
  exact hp

/-- Equation (9) follows by extracting the coefficient of the mixture polynomial. -/
theorem bernsteinCoeff_mixturePolynomial (μ B D : NL) (F : (Fin m → ℕ) → ℝ)
    {h i : ℕ} (hi : i ≤ h) (hh : h ≤ m) :
    bernsteinCoeff (m - i) (h - i) (mixturePolynomial μ B D F i) =
      expandedLayer h i (layerPairing μ B D F h) := by
  rw [mixturePolynomial, bernsteinCoeff_sum (by omega), Nat.add_sub_of_le hi]

/-- Direct dual inequality for count laws. There is no coefficient matching
hypothesis. The Taylor term comes from the polynomial of compressed degree
when the moment matching hypothesis of `natDegree_mixturePolynomial_le` holds. -/
theorem mixture_dual_obstruction (μ B D : NL) (F : (Fin m → ℕ) → ℝ)
    {k J q : ℕ} (nodes : Finset ℕ) (G δ : ℕ → ℝ) (hk : J ≤ k)
    (hcard : q + 1 ≤ nodes.card) (hq : 0 < q) (hqm : q ≤ m - J + 1)
    (hnode : ∀ h ∈ nodes, J ≤ h ∧ h ≤ m)
    (hδ : ∀ h ∈ nodes, 0 ≤ δ h)
    (htail : ∀ h ∈ nodes, ∀ j, J < j → j ≤ h → |layerPairing μ B D F h j| ≤ δ h) :
    |∑ h ∈ nodes, dualWeight nodes k h * G h| ≤
      ∑ h ∈ nodes, |dualWeight nodes k h| *
        (pairingError k J h (G h) (layerPairing μ B D F h) + 2 ^ (k + h) * δ h +
          taylorRemainder m k J q h (mixturePolynomial μ B D F)) := by
  apply dual_obstruction nodes G δ (layerPairing μ B D F) hk hcard hq hqm hnode _ hδ htail
  intro h hh i hi
  exact bernsteinCoeff_mixturePolynomial μ B D F (hi.trans (hnode h hh).1) (hnode h hh).2

end
end QuantumQueryProblems.ImageSize.Lower
