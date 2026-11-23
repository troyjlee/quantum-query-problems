import QuantumQueryProblems.Collision.Defs
import QuantumQueryProblems.Collision.Counting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Kutin's symmetrization

S. Kutin, *Quantum lower bound for the collision problem with small range*, Theory of Computing 1
(2005) 29–36, Lemma 2.2, for polynomials in the one-hot variables `δ_{i,j}(x) = [x i = j]`.

* `symAvg p x`: the average of `p` at the one-hot points of the relabellings `τ ∘ x ∘ π` of `x`,
  over all permutations `π` of the positions and `τ` of the values.
* `kutinFun h hσ`, for `q₁ a + q₂ b = n` and `q₁ + q₂ ≤ |σ|`: an input that is `a`-to-one on
  `m = q₁ a` positions, taking `q₁` values there, and `b`-to-one on the other `q₂ b` positions,
  taking `q₂` other values, when `a, b ≥ 1`. Kutin writes it for the valid triples `(m, a, b)`:
  `a, b ≥ 1`, `a ∣ m` and `b ∣ n - m`. The parameters also allow a block size `0`; those blocks
  are then empty and their labels are not taken (the fibre over them is empty,
  `card_kutinFun_fibre`).
* `exists_symm_polynomial` (Kutin, Lemma 2.2): there is a real polynomial `R` in three variables,
  of total degree at most that of `p`, with `R(q₁ a, a, b) = symAvg p (kutinFun h hσ)` at every
  such parameter.
* `kutinFun_injective`, `kutinFun_isTwoToOne`: the input is one-to-one when `a = b = 1` and
  two-to-one when `a = b = 2`.

**Proof of Lemma 2.2, by monomials.** At a one-hot point a monomial is the indicator that the
input satisfies the constraints `x i = j` for the pairs `(i, j)` of its support `T`. If two
pairs of `T` share a position the indicator vanishes. Otherwise `T` is the graph of a map
`c : D → J` from a set of `|T|` positions onto a set of `t` values, with fibres of sizes
`s_l ≥ 1`. Averaging over `π` and `τ` is averaging over the embeddings `φ` of the positions and
`ψ` of the values (`card_embedding_mul_sum_perm`), so the average is
`#{(φ, ψ) | F ∘ φ = ψ ∘ c} / (n^{(|T|)} N^{(t)})` for the input `F`, with `N = |σ|`. For each `ψ`
the embeddings `φ` send each fibre of `c` into the fibre of `F` over its value, and these are
disjoint; so they number `∏_l |F⁻¹(ψ l)|^{(s_l)}` (`card_embedding_mem_disjoint`). The fibres of
`F = kutinFun` have size `a` over `q₁` values, `b` over `q₂` other values, and `0` elsewhere.
Expanding the product over which values `ψ` sends to the first kind gives (the paper asserts
this formula; here it is counted)
`∑_{U ⊆ J} q₁^{(|U|)} q₂^{(t - |U|)} ∏_{l ∈ U} a^{(s_l)} ∏_{l ∉ U} b^{(s_l)}`.
Pairing each factor `q₁ - r` with one factor `a` of an `a^{(s_l)}` gives `m - r a`, and
likewise `n - m - r b`, so each term is a polynomial in `(m, a, b)` of degree `∑_l s_l = |T|`.
-/

namespace QuantumQueryProblems.Collision

open Finset QuantumQueryComplexity

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- **The symmetrized value** of `p` at `x`: the average of `p` at the one-hot points of
`τ ∘ x ∘ π`, over all permutations `π` of the positions and `τ` of the values. -/
noncomputable def symAvg (p : MvPolynomial (ι × σ) ℝ) (x : ι → σ) : ℝ :=
  (∑ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, evalBool p (oneHot (τ ∘ x ∘ π))) /
    ((Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ))

/-- The number of relabellings is positive. -/
private lemma card_perm_mul_pos :
    (0 : ℝ) < (Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ) := by
  have h1 := Fintype.card_pos (α := Equiv.Perm ι)
  have h2 := Fintype.card_pos (α := Equiv.Perm σ)
  positivity

/-- An upper bound at every relabelling bounds the symmetrized value. -/
theorem symAvg_le {p : MvPolynomial (ι × σ) ℝ} {x : ι → σ} {c : ℝ}
    (h : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ), evalBool p (oneHot (τ ∘ x ∘ π)) ≤ c) :
    symAvg p x ≤ c := by
  rw [symAvg, div_le_iff₀ card_perm_mul_pos]
  calc _ ≤ ∑ _π : Equiv.Perm ι, ∑ _τ : Equiv.Perm σ, c :=
        sum_le_sum fun π _ => sum_le_sum fun τ _ => h π τ
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- A lower bound at every relabelling bounds the symmetrized value. -/
theorem le_symAvg {p : MvPolynomial (ι × σ) ℝ} {x : ι → σ} {c : ℝ}
    (h : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ), c ≤ evalBool p (oneHot (τ ∘ x ∘ π))) :
    c ≤ symAvg p x := by
  rw [symAvg, le_div_iff₀ card_perm_mul_pos]
  calc _ = ∑ _π : Equiv.Perm ι, ∑ _τ : Equiv.Perm σ, c := by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun π _ => sum_le_sum fun τ _ => h π τ

/-- The positions of a Kutin input: `q₁` blocks of size `a` and `q₂` blocks of size `b`. -/
noncomputable def kutinEquiv {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι) :
    ι ≃ (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b) :=
  Fintype.equivOfCardEq (by simp [h])

/-- The values of a Kutin input: one value per block. -/
noncomputable def kutinValues {q₁ q₂ : ℕ} (hσ : q₁ + q₂ ≤ Fintype.card σ) :
    Fin q₁ ⊕ Fin q₂ ↪ σ :=
  (Function.Embedding.nonempty_of_card_le (by simpa using hσ)).some

/-- **Kutin's input** for `q₁ a + q₂ b = n`: constant on each of `q₁` blocks of `a` positions and
`q₂` blocks of `b` positions, with distinct labels (values) on distinct blocks. For `a, b ≥ 1` it is
`a`-to-one on `m = q₁ a` positions and `b`-to-one on the other `n - m`; a block size `0` gives
empty blocks, whose labels are not taken. -/
noncomputable def kutinFun {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : ι → σ :=
  fun i => kutinValues hσ (Sum.map Prod.fst Prod.fst (kutinEquiv h i))

/-- With blocks of size one, Kutin's input is one-to-one. -/
theorem kutinFun_injective {q₁ q₂ : ℕ} (h : q₁ * 1 + q₂ * 1 = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : Function.Injective (kutinFun h hσ) := by
  exact (kutinValues hσ).injective.comp
    ((Sum.map_injective.mpr ⟨Prod.fst_injective, Prod.fst_injective⟩).comp
      (kutinEquiv h).injective)

/-- The fibre of Kutin's input over the value of a block has the block's size. -/
theorem card_kutinFun_fibre {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) (w : Fin q₁ ⊕ Fin q₂) :
    #{i | kutinFun h hσ i = kutinValues hσ w} = Sum.elim (fun _ => a) (fun _ => b) w := by
  have h1 : #{i | kutinFun h hσ i = kutinValues hσ w} =
      #{y : (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b) | Sum.map Prod.fst Prod.fst y = w} :=
    card_equiv (kutinEquiv h) (by simp [kutinFun])
  rw [h1]
  rcases w with u | u
  · have : (univ.filter fun y : (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b) =>
        Sum.map Prod.fst Prod.fst y = Sum.inl u) =
        univ.map ((Function.Embedding.sectR u (Fin a)).trans Function.Embedding.inl) := by
      ext y
      rcases y with ⟨v, r⟩ | ⟨v, r⟩ <;> simp [eq_comm]
    simp [this]
  · have : (univ.filter fun y : (Fin q₁ × Fin a) ⊕ (Fin q₂ × Fin b) =>
        Sum.map Prod.fst Prod.fst y = Sum.inr u) =
        univ.map ((Function.Embedding.sectR u (Fin b)).trans Function.Embedding.inr) := by
      ext y
      rcases y with ⟨v, r⟩ | ⟨v, r⟩ <;> simp [eq_comm]
    simp [this]

/-- With blocks of size two, Kutin's input is two-to-one. -/
theorem kutinFun_isTwoToOne {q₁ q₂ : ℕ} (h : q₁ * 2 + q₂ * 2 = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) : IsTwoToOne (kutinFun h hσ) := by
  intro i
  conv_lhs => enter [1, 1, j, 2]; rw [kutinFun]
  rw [card_kutinFun_fibre]
  rcases Sum.map Prod.fst Prod.fst (kutinEquiv h i) with u | u <;> rfl

/-! ### Monomials at one-hot points -/

/-- The indicator that `y i = j` for every pair `(i, j)` of `T`. -/
private noncomputable def ind (T : Finset (ι × σ)) (y : ι → σ) : ℝ :=
  if ∀ q ∈ T, y q.1 = q.2 then 1 else 0

/-- At a one-hot point a polynomial is the sum of its coefficients times the indicators of the
supports of its monomials. -/
private lemma evalBool_oneHot (p : MvPolynomial (ι × σ) ℝ) (y : ι → σ) :
    evalBool p (oneHot y) = ∑ s ∈ p.support, p.coeff s * ind s.support y := by
  rw [evalBool, MvPolynomial.eval_eq]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [ind]
  calc ∏ q ∈ s.support, bit (oneHot y q) ^ s q
      = ∏ q ∈ s.support, (if y q.1 = q.2 then (1 : ℝ) else 0) := by
        refine prod_congr rfl fun q hq => ?_
        have : s q ≠ 0 := Finsupp.mem_support_iff.mp hq
        simp only [oneHot, bit, decide_eq_true_eq]
        split_ifs <;> simp [this]
    _ = _ := by rw [prod_boole]; congr 1

/-- The symmetrized value of the monomial with support `T`. -/
private noncomputable def avgT (T : Finset (ι × σ)) (x : ι → σ) : ℝ :=
  (∑ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, ind T (τ ∘ x ∘ π)) /
    ((Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ))

/-- The symmetrized value is linear in the monomials. -/
private lemma symAvg_eq_sum (p : MvPolynomial (ι × σ) ℝ) (x : ι → σ) :
    symAvg p x = ∑ s ∈ p.support, p.coeff s * avgT s.support x := by
  simp only [symAvg, avgT, evalBool_oneHot, mul_div_assoc', sum_div, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-! ### Averaging a monomial: counting embeddings -/

/-- The positions of the pairs of `T`: an embedding when no two pairs share a position. -/
private def posEmb (T : Finset (ι × σ)) (hT : ∀ q ∈ T, ∀ q' ∈ T, q.1 = q'.1 → q = q') :
    T ↪ ι :=
  ⟨fun q => q.1.1, fun q q' h => Subtype.ext (hT _ q.2 _ q'.2 h)⟩

/-- `posEmb` sends a pair to its position. -/
private lemma posEmb_apply (T : Finset (ι × σ)) (hT : ∀ q ∈ T, ∀ q' ∈ T, q.1 = q'.1 → q = q')
    (q : T) : posEmb T hT q = q.1.1 := rfl

/-- The value of a pair of `T`, among the values of `T`. -/
private def valT (T : Finset (ι × σ)) (q : T) : T.image Prod.snd :=
  ⟨q.1.2, mem_image_of_mem _ q.2⟩

/-- The number of pairs of `T` with value `l`. -/
private def szT (T : Finset (ι × σ)) (l : T.image Prod.snd) : ℕ := #{q | valT T q = l}

/-- Every value of `T` is the value of some pair of `T`. -/
private lemma one_le_szT (T : Finset (ι × σ)) (l : T.image Prod.snd) : 1 ≤ szT T l := by
  obtain ⟨v, hv⟩ := l
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  exact card_pos.mpr ⟨⟨q, hq⟩, by simp [valT]⟩

/-- The numbers of pairs per value add up to `|T|`. -/
private lemma sum_szT (T : Finset (ι × σ)) : ∑ l, szT T l = #T := by
  have := card_eq_sum_card_fiberwise (f := valT T) (s := univ) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ, Fintype.card_coe] at this
  exact this.symm

/-- **Expanding over the sides.** If the falling factorials of the fibre sizes `g v` split as
`∑_β [v ∈ A β] (y β)^{(k)}` over pairwise disjoint sets `A β`, then summing `∏_l g(ψ l)^{(s_l)}`
over the embeddings `ψ` gives a sum over the colourings `w : κ → B`. -/
private lemma sum_emb_prod_descFactorial {κ B : Type} [Fintype κ] [DecidableEq κ] [Fintype B]
    [DecidableEq B] (s : κ → ℕ) (hs : ∀ l, 1 ≤ s l) (A : B → Finset σ)
    (hA : Pairwise fun β β' => Disjoint (A β) (A β')) (y : B → ℕ) (g : σ → ℕ)
    (hg : ∀ v k, 1 ≤ k → (((g v).descFactorial k : ℕ) : ℝ) =
      ∑ β, if v ∈ A β then ((y β).descFactorial k : ℝ) else 0) :
    ∑ ψ : κ ↪ σ, ∏ l, (((g (ψ l)).descFactorial (s l) : ℕ) : ℝ) =
      ∑ w : κ → B, (∏ β, ((#(A β)).descFactorial #{l | w l = β} : ℝ)) *
        ∏ l, ((y (w l)).descFactorial (s l) : ℝ) := by
  calc ∑ ψ : κ ↪ σ, ∏ l, (((g (ψ l)).descFactorial (s l) : ℕ) : ℝ)
      = ∑ ψ : κ ↪ σ, ∑ w : κ → B, ∏ l,
          (if ψ l ∈ A (w l) then ((y (w l)).descFactorial (s l) : ℝ) else 0) := by
        refine sum_congr rfl fun ψ _ => ?_
        rw [prod_congr rfl fun l _ => hg (ψ l) (s l) (hs l)]
        exact Fintype.prod_sum _
    _ = ∑ ψ : κ ↪ σ, ∑ w : κ → B, (if ∀ l, ψ l ∈ A (w l) then (1 : ℝ) else 0) *
          ∏ l, ((y (w l)).descFactorial (s l) : ℝ) := by
        refine sum_congr rfl fun ψ _ => sum_congr rfl fun w _ => ?_
        rw [prod_ite_zero]
        simp
    _ = ∑ w : κ → B, ∑ ψ : κ ↪ σ, (if ∀ l, ψ l ∈ A (w l) then (1 : ℝ) else 0) *
          ∏ l, ((y (w l)).descFactorial (s l) : ℝ) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul, sum_boole, card_embedding_mem_disjoint w A hA]
        push_cast
        rfl

/-- **Averaging a monomial over the relabellings is counting embeddings.** If no two pairs of
`T` share a position, the average of its indicator is
`∑_ψ ∏_l |F⁻¹(ψ l)|^{(s_l)} / (|T ↪ ι| |J ↪ σ|)`, over the embeddings `ψ` of the values `J`
of `T`. -/
private lemma avgT_eq (F : ι → σ) (T : Finset (ι × σ))
    (hT : ∀ q ∈ T, ∀ q' ∈ T, q.1 = q'.1 → q = q') :
    avgT T F = (∑ ψ : T.image Prod.snd ↪ σ,
        ∏ l, (((#{i | F i = ψ l}).descFactorial (szT T l) : ℕ) : ℝ)) /
      ((Fintype.card (T ↪ ι) : ℝ) * Fintype.card (T.image Prod.snd ↪ σ)) := by
  set pos := posEmb T hT
  set incl : T.image Prod.snd ↪ σ := Function.Embedding.subtype _
  let H : (T ↪ ι) → (T.image Prod.snd ↪ σ) → ℝ := fun φ ψ =>
    if ∀ q, F (φ q) = ψ (valT T q) then 1 else 0
  have h1 : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ),
      ind T (τ ∘ F ∘ π) = H (π • pos) (τ⁻¹ • incl) := by
    intro π τ
    simp only [ind, H]
    refine if_congr ?_ rfl rfl
    simp [pos, incl, posEmb_apply, valT, Function.Embedding.smul_apply, Equiv.Perm.smul_def,
      Equiv.eq_symm_apply]
  have h2 : ∀ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, H (π • pos) (τ⁻¹ • incl) =
      ∑ τ : Equiv.Perm σ, H (π • pos) (τ • incl) :=
    fun π => Equiv.sum_comp (Equiv.inv (Equiv.Perm σ)) (fun τ => H (π • pos) (τ • incl))
  have h3 : (Fintype.card (T ↪ ι) : ℝ) * Fintype.card (T.image Prod.snd ↪ σ) *
      ∑ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ, H (π • pos) (τ • incl) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * Fintype.card (Equiv.Perm σ) * ∑ φ, ∑ ψ, H φ ψ := by
    calc _ = (Fintype.card (T ↪ ι) : ℝ) * ∑ π : Equiv.Perm ι,
          (Fintype.card (T.image Prod.snd ↪ σ) : ℝ) *
            ∑ τ : Equiv.Perm σ, H (π • pos) (τ • incl) := by
          rw [mul_assoc, mul_sum]
      _ = (Fintype.card (T ↪ ι) : ℝ) * ∑ π : Equiv.Perm ι,
          (Fintype.card (Equiv.Perm σ) : ℝ) * ∑ ψ, H (π • pos) ψ := by
          simp_rw [card_embedding_mul_sum_perm incl]
      _ = (Fintype.card (Equiv.Perm σ) : ℝ) *
          ((Fintype.card (T ↪ ι) : ℝ) * ∑ π : Equiv.Perm ι, ∑ ψ, H (π • pos) ψ) := by
          rw [← mul_sum]; ring
      _ = _ := by
          rw [card_embedding_mul_sum_perm pos (fun φ => ∑ ψ, H φ ψ)]; ring
  have h4 : ∑ φ, ∑ ψ, H φ ψ = ∑ ψ : T.image Prod.snd ↪ σ,
      ∏ l, (((#{i | F i = ψ l}).descFactorial (szT T l) : ℕ) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    have hA : Pairwise fun l l' =>
        Disjoint (univ.filter fun i => F i = ψ l) (univ.filter fun i => F i = ψ l') := by
      intro l l' hll'
      rw [disjoint_filter]
      intro i _ h1 h2
      exact hll' (ψ.injective (h1.symm.trans h2))
    have := card_embedding_mem_disjoint (valT T) (fun l => univ.filter fun i => F i = ψ l) hA
    simp only [mem_filter, mem_univ, true_and] at this
    simp only [H]
    rw [sum_boole, this]
    push_cast
    rfl
  have hD := card_perm_mul_pos (ι := ι) (σ := σ)
  have hc : (0 : ℝ) < (Fintype.card (T ↪ ι) : ℝ) * Fintype.card (T.image Prod.snd ↪ σ) := by
    have : 0 < Fintype.card (T ↪ ι) := Fintype.card_pos_iff.mpr ⟨pos⟩
    have : 0 < Fintype.card (T.image Prod.snd ↪ σ) := Fintype.card_pos_iff.mpr ⟨incl⟩
    positivity
  rw [avgT, div_eq_div_iff hD.ne' hc.ne', ← h4]
  simp_rw [h1, h2]
  linear_combination h3

/-! ### The polynomial of a monomial's average -/

section Poly
open MvPolynomial

/-- A product of polynomials of degrees at most `d i` has degree at most `∑ d i`. -/
private lemma totalDegree_prod_le {α : Type} (t : Finset α) (f : α → MvPolynomial (Fin 3) ℝ)
    (d : α → ℕ) (h : ∀ i ∈ t, (f i).totalDegree ≤ d i) :
    (∏ i ∈ t, f i).totalDegree ≤ ∑ i ∈ t, d i :=
  (totalDegree_finsetProd t f).trans (sum_le_sum h)

/-- The falling factorial polynomial `∏_{r < k} (Y - r)`. -/
private noncomputable def fallP (Y : MvPolynomial (Fin 3) ℝ) (k : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ r ∈ range k, (Y - C (r : ℝ))

/-- `∏_{r < k} (Y - r)` has degree at most `k` when `Y` has degree at most one. -/
private lemma totalDegree_fallP {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.totalDegree ≤ 1) (k : ℕ) :
    (fallP Y k).totalDegree ≤ k := by
  have := totalDegree_prod_le (range k) (fun r : ℕ => Y - C (r : ℝ)) (fun _ => 1)
    (fun r _ => (totalDegree_sub _ _).trans (max_le hY (by rw [totalDegree_C]; omega)))
  simpa [fallP] using this

/-- `x^{(k+1)} = x (x - 1)^{(k)}` for real falling factorials. -/
private lemma prod_range_succ_sub (y : ℝ) (k : ℕ) :
    ∏ r ∈ range (k + 1), (y - r) = y * ∏ r ∈ range k, (y - 1 - r) := by
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun r _ => ?_
    push_cast
    ring

/-- The block variable: `X 0 = m` on the `a`-side, `n - X 0 = n - m` on the `b`-side. -/
private noncomputable def massP (n : ℕ) (β : Bool) : MvPolynomial (Fin 3) ℝ :=
  if β then X 0 else C (n : ℝ) - X 0

/-- The block size variable: `X 1 = a` on the `a`-side, `X 2 = b` on the `b`-side. -/
private noncomputable def sizeP (β : Bool) : MvPolynomial (Fin 3) ℝ :=
  if β then X 1 else X 2

/-- The block variable is linear. -/
private lemma totalDegree_massP (n : ℕ) (β : Bool) : (massP n β).totalDegree ≤ 1 := by
  cases β
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) (by simp))
  · simp [massP]

/-- The block size variable is linear. -/
private lemma totalDegree_sizeP (β : Bool) : (sizeP β).totalDegree ≤ 1 := by
  cases β <;> simp [sizeP]

/-- The contribution of the values `L` sent to blocks of one side:
`∏_{r < |L|} (M - r Y) · ∏_{l ∈ L} (Y - 1)^{(s_l - 1)}`. -/
private noncomputable def blockP {κ : Type} (n : ℕ) (β : Bool) (L : Finset κ) (s : κ → ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  (∏ r ∈ range #L, (massP n β - C (r : ℝ) * sizeP β)) *
    ∏ l ∈ L, fallP (sizeP β - 1) (s l - 1)

/-- A block has degree at most `|L| + ∑_{l ∈ L} (s_l - 1) = ∑_{l ∈ L} s_l`. -/
private lemma totalDegree_blockP {κ : Type} (n : ℕ) (β : Bool) (L : Finset κ) (s : κ → ℕ)
    (hs : ∀ l, 1 ≤ s l) : (blockP n β L s).totalDegree ≤ ∑ l ∈ L, s l := by
  have h1 := totalDegree_prod_le (range #L) (fun r : ℕ => massP n β - C (r : ℝ) * sizeP β)
    (fun _ => 1) (fun r _ => (totalDegree_sub _ _).trans (max_le (totalDegree_massP n β)
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_sizeP β))))
  have h2 := totalDegree_prod_le L (fun l => fallP (sizeP β - 1) (s l - 1)) (fun l => s l - 1)
    (fun l _ => totalDegree_fallP ((totalDegree_sub _ _).trans
      (max_le (totalDegree_sizeP β) (by simp))) _)
  have h3 : #L + ∑ l ∈ L, (s l - 1) = ∑ l ∈ L, s l := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by have := hs l; omega
  refine (totalDegree_mul _ _).trans ?_
  rw [← h3]
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1
  exact add_le_add h1 h2

/-- **Evaluating a block.** If `M = q y` and `Y = y`, the block is
`q^{(|L|)} ∏_{l ∈ L} y^{(s_l)}`: each factor `M - r Y = y (q - r)` gives one factor `y` to a
falling factorial `y^{(s_l)} = y (y - 1)^{(s_l - 1)}`. -/
private lemma eval_blockP {κ : Type} (x : Fin 3 → ℝ) (n : ℕ) (β : Bool) (L : Finset κ)
    (s : κ → ℕ) (hs : ∀ l, 1 ≤ s l) (q y : ℕ) (hm : eval x (massP n β) = q * y)
    (hy : eval x (sizeP β) = y) :
    eval x (blockP n β L s) = (q.descFactorial #L : ℝ) * ∏ l ∈ L, (y.descFactorial (s l) : ℝ) := by
  have h1 : ∏ r ∈ range #L, ((q : ℝ) * y - r * y) = (y : ℝ) ^ #L * q.descFactorial #L := by
    rw [cast_descFactorial_eq_prod, ← card_range #L, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by ring
  have h2 : ∀ l ∈ L, (y : ℝ) * ∏ r ∈ range (s l - 1), ((y : ℝ) - 1 - r) =
      (y.descFactorial (s l) : ℝ) := by
    intro l _
    rw [cast_descFactorial_eq_prod, ← prod_range_succ_sub, Nat.sub_add_cancel (hs l)]
  simp only [blockP, fallP, map_mul, map_prod, map_sub, map_natCast, hm, hy, map_one]
  rw [h1, ← prod_congr rfl h2, prod_mul_distrib, prod_const]
  ring

/-- The term of a colouring `w` of the values: the blocks of both sides. -/
private noncomputable def termP {κ : Type} [Fintype κ] (n : ℕ) (s : κ → ℕ) (w : κ → Bool) :
    MvPolynomial (Fin 3) ℝ :=
  ∏ β : Bool, blockP n β {l | w l = β} s

/-- A term has degree at most `∑_l s_l`. -/
private lemma totalDegree_termP {κ : Type} [Fintype κ] (n : ℕ) (s : κ → ℕ) (hs : ∀ l, 1 ≤ s l)
    (w : κ → Bool) : (termP n s w).totalDegree ≤ ∑ l, s l := by
  refine (totalDegree_prod_le univ _ (fun β => ∑ l ∈ {l | w l = β}, s l)
    fun β _ => totalDegree_blockP n β _ s hs).trans ?_
  rw [sum_fiberwise]

/-- **Evaluating a term**: `∏_β q_β^{(|w⁻¹ β|)} · ∏_l y_{w l}^{(s_l)}`. -/
private lemma eval_termP {κ : Type} [Fintype κ] (x : Fin 3 → ℝ) (n : ℕ) (s : κ → ℕ)
    (hs : ∀ l, 1 ≤ s l) (w : κ → Bool) (q y : Bool → ℕ)
    (hm : ∀ β, eval x (massP n β) = q β * y β) (hy : ∀ β, eval x (sizeP β) = y β) :
    eval x (termP n s w) = (∏ β, ((q β).descFactorial #{l | w l = β} : ℝ)) *
      ∏ l, ((y (w l)).descFactorial (s l) : ℝ) := by
  rw [termP, map_prod,
    prod_congr rfl fun β _ => eval_blockP x n β _ s hs (q β) (y β) (hm β) (hy β),
    prod_mul_distrib, ← prod_fiberwise univ w]
  congr 1
  refine prod_congr rfl fun β _ => prod_congr rfl fun l hl => ?_
  rw [(mem_filter.mp hl).2]

end Poly

/-! ### Kutin's input: sides and fibres -/

/-- The values of the `a`-blocks (`β = true`) and of the `b`-blocks (`β = false`). -/
private noncomputable def kutinSide {q₁ q₂ : ℕ} (hσ : q₁ + q₂ ≤ Fintype.card σ) (β : Bool) :
    Finset σ :=
  if β then univ.map (Function.Embedding.inl.trans (kutinValues hσ))
  else univ.map (Function.Embedding.inr.trans (kutinValues hσ))

/-- The sides have `q₁` and `q₂` values. -/
private lemma card_kutinSide {q₁ q₂ : ℕ} (hσ : q₁ + q₂ ≤ Fintype.card σ) (β : Bool) :
    #(kutinSide hσ β) = if β then q₁ else q₂ := by
  cases β <;> simp [kutinSide]

/-- The two sides are disjoint. -/
private lemma kutinSide_disjoint {q₁ q₂ : ℕ} (hσ : q₁ + q₂ ≤ Fintype.card σ) :
    Pairwise fun β β' => Disjoint (kutinSide hσ β) (kutinSide hσ β') := by
  intro β β' hne
  cases β <;> cases β' <;> simp_all [kutinSide, disjoint_left]

/-- The falling factorials of the fibre sizes of Kutin's input split over the two sides. -/
private lemma kutinFun_descFactorial {q₁ a q₂ b : ℕ} (h : q₁ * a + q₂ * b = Fintype.card ι)
    (hσ : q₁ + q₂ ≤ Fintype.card σ) (v : σ) (k : ℕ) (hk : 1 ≤ k) :
    (((#{i | kutinFun h hσ i = v}).descFactorial k : ℕ) : ℝ) =
      ∑ β : Bool, if v ∈ kutinSide hσ β then
        (((if β then a else b).descFactorial k : ℕ) : ℝ) else 0 := by
  rw [Fintype.sum_bool]
  by_cases hv : ∃ w, kutinValues hσ w = v
  · obtain ⟨w, rfl⟩ := hv
    rw [card_kutinFun_fibre]
    rcases w with u | u <;> simp [kutinSide]
  · have h0 : #{i | kutinFun h hσ i = v} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun i _ hi => hv ⟨_, hi⟩
    simp only [not_exists] at hv
    simp [kutinSide, h0, hv, Nat.descFactorial_of_lt hk]

/-! ### The symmetrized value is a polynomial -/

open MvPolynomial in
/-- **The core.** The symmetrized value of a monomial with support `T` at Kutin's input is a
polynomial of degree at most `|T|` in `(q₁ a, a, b)`. -/
private lemma exists_poly_avgT (T : Finset (ι × σ)) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ #T ∧
      ∀ (q₁ a q₂ b : ℕ) (h : q₁ * a + q₂ * b = Fintype.card ι)
        (hσ : q₁ + q₂ ≤ Fintype.card σ),
        eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] P = avgT T (kutinFun h hσ) := by
  by_cases hT : ∀ q ∈ T, ∀ q' ∈ T, q.1 = q'.1 → q = q'
  · refine ⟨C (1 / ((Fintype.card (T ↪ ι) : ℝ) * Fintype.card (T.image Prod.snd ↪ σ))) *
        ∑ w : T.image Prod.snd → Bool, termP (Fintype.card ι) (szT T) w, ?_, ?_⟩
    · refine (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le _ _ fun w _ => ?_)
      rw [← sum_szT T]
      exact totalDegree_termP _ _ (one_le_szT T) w
    · intro q₁ a q₂ b h hσ
      have hreal : (q₁ : ℝ) * a + q₂ * b = Fintype.card ι := by exact_mod_cast h
      rw [avgT_eq _ T hT, sum_emb_prod_descFactorial (szT T) (one_le_szT T) (kutinSide hσ)
        (kutinSide_disjoint hσ) (fun β => if β then a else b) _ (kutinFun_descFactorial h hσ),
        map_mul, eval_C, map_sum, one_div_mul_eq_div]
      congr 1
      refine sum_congr rfl fun w _ => ?_
      have hm : ∀ β, eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] (massP (Fintype.card ι) β) =
          (#(kutinSide hσ β) : ℕ) * ((if β then a else b : ℕ) : ℝ) := by
        intro β
        cases β
        · simp [massP, card_kutinSide]
          linarith
        · simp [massP, card_kutinSide]
      have hy : ∀ β, eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] (sizeP β) =
          ((if β then a else b : ℕ) : ℝ) := by
        intro β
        cases β <;> simp [sizeP]
      exact eval_termP ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] (Fintype.card ι) (szT T) (one_le_szT T) w
        (fun β => #(kutinSide hσ β)) (fun β => if β then a else b) hm hy
  · refine ⟨0, by simp, fun q₁ a q₂ b h hσ => ?_⟩
    push Not at hT
    obtain ⟨q, hq, q', hq', h1, hne⟩ := hT
    have : ∀ y : ι → σ, ind T y = 0 := by
      intro y
      rw [ind, ite_eq_right_iff]
      intro hy
      exact absurd (Prod.ext h1 ((hy q hq).symm.trans ((congrArg y h1).trans (hy q' hq')))) hne
    simp [avgT, this]

/-- **Kutin's symmetrization** (Lemma 2.2). For every real polynomial `p` in the one-hot
variables there is a real polynomial `R` in three variables, of total degree at most that of
`p`, such that `R(q₁ a, a, b)` is the symmetrized value of `p` at Kutin's input, for all
`q₁ a + q₂ b = n` with `q₁ + q₂ ≤ |σ|`. -/
theorem exists_symm_polynomial (p : MvPolynomial (ι × σ) ℝ) :
    ∃ R : MvPolynomial (Fin 3) ℝ, R.totalDegree ≤ p.totalDegree ∧
      ∀ (q₁ a q₂ b : ℕ) (h : q₁ * a + q₂ * b = Fintype.card ι)
        (hσ : q₁ + q₂ ≤ Fintype.card σ),
        MvPolynomial.eval ![(q₁ : ℝ) * a, (a : ℝ), (b : ℝ)] R = symAvg p (kutinFun h hσ) := by
  choose P hPdeg hPeval using fun T : Finset (ι × σ) => exists_poly_avgT T
  refine ⟨∑ s ∈ p.support, MvPolynomial.C (p.coeff s) * P s.support, ?_, ?_⟩
  · refine totalDegree_finsetSum_le _ _ fun s hs =>
      (totalDegree_C_mul_le _ _).trans ((hPdeg _).trans ?_)
    refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
    rw [Finsupp.sum, card_eq_sum_ones]
    exact sum_le_sum fun q hq => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  · intro q₁ a q₂ b h hσ
    rw [symAvg_eq_sum, map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, MvPolynomial.eval_C, hPeval]

end QuantumQueryProblems.Collision
