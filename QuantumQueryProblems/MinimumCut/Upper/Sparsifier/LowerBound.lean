import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.LearnPacking
import QuantumQueryProblems.MinimumCut.Lower.Counting

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A lower bound for learning the canonical packing

Learning the canonical packing of `k` forests of a table of `N` slots on `n` vertices
(`learnPacking`) costs `Õ(√(N k n))` queries. This file proves that this is optimal up to the
logarithmic factors on tables, which may hold parallel edges, when `k (n − 1) > 0` and
`2 k (n − 1) ≤ N`: every algorithm that outputs the canonical packing of every table, with its
records (`learnPacking_lower`) or only its slots (`learnPacking_lower_slots`), with error at most
`1/3`, makes at least `√(N k (n − 1))/341` queries. The alphabet need only have a blank (a letter
of nonpositive weight) and, for any two distinct vertices, a letter of positive weight with those
endpoints. When `k (n − 1) = 0` (for instance `n = 1`) the packing is empty and is output without
queries; the bound is then `0`, and there is nothing to match.

## The hard tables

Fix a vertex `c` and let `R = k (n − 1)`. The **blocks** are the pairs `(j, v)` with `j < k` and
`v ≠ c` (`Blk`); there are `R` of them. Split `R M` of the slots into the `R` blocks of `M = ⌊N/R⌋`
slots each (an embedding `emb`; `M ≥ 2` since `2R ≤ N`). An input `x` chooses one slot `x b` in each
block `b = (j, v)`; the table `hardTab x` holds the edge `{c, v}` there and blanks everywhere else.
So the table is a star at `c` with exactly `k` parallel copies of each edge `{c, v}`.

**Every present slot is in the packing** (`canon_hardTab`). A slot `i` outside the packing is
spanned by each of the `k` forests (`spans_forest_of_notMem_packing`). In a star, a set of slots
joins `c` to `v` only through a slot with endpoints `{c, v}` (`exists_of_spans_star`), so the `k`
disjoint forests hold `k` copies of the edge of `i` other than `i`: `k + 1` copies in all, more
than the table has (`mem_packing_of_star`). So the packing is the set of the chosen slots, and
outputting it solves `R` independent searches for one marked item among `M`.

## The adversary bound

The adversary matrix (`hamGamma`) has entry `1` at `(x, y)` when `x` and `y` differ in exactly one
block: it is `R (M − 1)`-regular, so `‖Γ‖ ≥ R (M − 1)` (`hamGamma_norm_ge`). A query to the slot
`m` of block `b` tells `x` from `y` exactly when one of `x b`, `y b` is `m` and the other is not
(`hamMask`); the masked matrix joins each input with `x b = m` to the `M − 1` inputs obtained by
moving the choice in block `b` elsewhere, and each other input to one, so its norm is at most
`√(M − 1)` by the weighted Schur test (`hamGamma_mask_le`). Slots outside the blocks are always
blank. The general adversary bound gives `‖Γ‖/√(M − 1) ≥ R √(M − 1)`, and the library's
general-output lower bound (`7/1376`) gives `(7/1376) R √(M − 1)` queries
(`learnPacking_lower_core`). With `M = ⌊N/R⌋ ≥ 2`, `N ≤ 3 R (M − 1)`, which yields the constant
`341`.

This is the block embedding with `R` independent search problems; the formalization proves the
direct-sum bound it needs from an explicit adversary matrix, rather than citing a direct product
theorem.
-/

namespace QuantumQueryProblems.MinimumCut.Upper.Sparsifier

open QuantumQueryComplexity Finset
open scoped Matrix Matrix.Norms.L2Operator

/-! ## The packing of a star with at most `k` copies of each edge -/

section Star

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- **In a star at `c`**, slots `F` that join `c` to `v ≠ c` include a slot with endpoints
`{c, v}`. -/
theorem exists_of_spans_star {ends : ι → Sym2 V} {c v : V} {F : Finset ι}
    (hstar : ∀ i ∈ F, ∃ w, w ≠ c ∧ ends i = s(c, w)) (hv : v ≠ c)
    (h : Spans ends F s(c, v)) : ∃ i ∈ F, ends i = s(c, v) := by
  by_contra hno
  obtain ⟨p⟩ := (h c v rfl).symm
  cases p with
  | nil => exact hv rfl
  | cons hadj _ =>
    rw [slotGraph, SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨i, hi, he⟩, -⟩ := hadj
    obtain ⟨w, -, hw⟩ := hstar i hi
    rw [hw] at he
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hv h1.symm
    · exact hno ⟨i, hi, by rw [hw, h2]⟩

/-- **A star with at most `k` copies of each edge lies in its packing**: if every slot of `l` has
endpoints `{c, w}` with `w ≠ c`, and no edge has more than `k` slots in `l`, then every slot of
`l` is in the packing of `k` forests. -/
theorem mem_packing_of_star {ends : ι → Sym2 V} {c : V} {l : List ι} {k : ℕ}
    (hstar : ∀ i ∈ l, ∃ w, w ≠ c ∧ ends i = s(c, w))
    (hmult : ∀ i ∈ l, (l.toFinset.filter fun j => ends j = ends i).card ≤ k)
    {i : ι} (hi : i ∈ l) : i ∈ packing ends l k := by
  classical
  by_contra hiP
  obtain ⟨w, hw, hiw⟩ := hstar i hi
  have hex : ∀ j : Fin k, ∃ s ∈ forest ends l j, ends s = ends i := by
    intro j
    have hsp := spans_forest_of_notMem_packing ends l hi hiP j.2
    rw [hiw] at hsp ⊢
    exact exists_of_spans_star
      (fun s hs => hstar s (List.mem_toFinset.1 (forest_subset ends l j hs))) hw hsp
  choose g hg hge using hex
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
    exact Finset.disjoint_left.1 (disjoint_forest ends l hne') (hg a) (hab ▸ hg b)
  have hgi : ∀ j, g j ≠ i := by
    intro j hj
    apply hiP
    rw [packing, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.2 j.2, hj ▸ hg j⟩
  have hsub : insert i (univ.image g) ⊆ l.toFinset.filter fun j => ends j = ends i := by
    intro s hs
    rw [Finset.mem_insert, Finset.mem_image] at hs
    rw [Finset.mem_filter, List.mem_toFinset]
    rcases hs with rfl | ⟨j, -, rfl⟩
    · exact ⟨hi, rfl⟩
    · exact ⟨List.mem_toFinset.1 (forest_subset ends l j (hg j)), hge j⟩
  have hcard : (insert i (univ.image g)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hginj, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.mem_image]
    rintro ⟨j, -, hj⟩
    exact hgi j hj
  have := (Finset.card_le_card hsub).trans (hmult i hi)
  omega

/-- **The packing of such a star is all of it.** -/
theorem packing_eq_of_star {ends : ι → Sym2 V} {c : V} {l : List ι} {k : ℕ}
    (hstar : ∀ i ∈ l, ∃ w, w ≠ c ∧ ends i = s(c, w))
    (hmult : ∀ i ∈ l, (l.toFinset.filter fun j => ends j = ends i).card ≤ k) :
    packing ends l k = l.toFinset :=
  Subset.antisymm (fun i hi => by
      rw [packing, Finset.mem_biUnion] at hi
      obtain ⟨j, -, hj⟩ := hi
      exact forest_subset ends l j hj)
    fun _ hi => mem_packing_of_star hstar hmult (List.mem_toFinset.1 hi)

end Star

/-! ## The Hamming adversary matrix -/

section Hamming

variable {B : Type} [Fintype B] [DecidableEq B] {M : ℕ}

/-- **The Hamming adversary matrix** on the choices `x : B → Fin M`: entry `1` when `x` and `y`
differ in exactly one block. -/
def hamGamma (B : Type) [Fintype B] [DecidableEq B] (M : ℕ) :
    Matrix (B → Fin M) (B → Fin M) ℝ :=
  Matrix.of fun x y => if (univ.filter fun b => x b ≠ y b).card = 1 then 1 else 0

/-- **The mask of the slot `m` of block `b`**: entry `1` when exactly one of `x b`, `y b` is `m`. -/
def hamMask (b : B) (m : Fin M) : Matrix (B → Fin M) (B → Fin M) ℝ :=
  Matrix.of fun x y => if (x b = m ↔ y b = m) then 0 else 1

private lemma filter_ne_comm (x y : B → Fin M) :
    (univ.filter fun b => x b ≠ y b) = univ.filter fun b => y b ≠ x b := by
  ext b
  simp [ne_comm]

/-- Choices that differ in exactly one block, and in block `b`, differ only there. -/
private lemma eq_update_of_card_one {x y : B → Fin M} {b : B}
    (h : (univ.filter fun b' => x b' ≠ y b').card = 1) (hb : x b ≠ y b) :
    y = Function.update x b (y b) := by
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.1 h
  have hbb : b = b₀ := by
    have : b ∈ univ.filter fun b' => x b' ≠ y b' := by simp [hb]
    rw [hb₀] at this
    exact Finset.mem_singleton.1 this
  funext b'
  by_cases hb' : b' = b
  · subst hb'
    simp
  · rw [Function.update_of_ne hb']
    by_contra hne
    have : b' ∈ univ.filter fun b'' => x b'' ≠ y b'' := by simp [Ne.symm hne]
    rw [hb₀, Finset.mem_singleton] at this
    exact hb' (this.trans hbb.symm)

private lemma card_filter_update {x : B → Fin M} {b : B} {m' : Fin M} (hm' : m' ≠ x b) :
    (univ.filter fun b' => x b' ≠ Function.update x b m' b').card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨b, ?_⟩
  ext b'
  by_cases hb' : b' = b
  · subst hb'
    simp [Ne.symm hm']
  · simp [hb']

/-- The Hamming matrix is an adversary matrix for any `f` that tells the choices apart. -/
theorem isAdvMatrixOn_hamGamma {O : Type} {f : (B → Fin M) → O}
    (hf : ∀ x y, f x = f y → x = y) : IsAdvMatrixOn f (hamGamma B M) := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y h => ?_⟩
  · simp only [hamGamma, Matrix.of_apply, star_trivial]
    rw [filter_ne_comm]
  · have hxy := hf x y h
    subst hxy
    simp [hamGamma]

/-- **The norm of the Hamming matrix**: `‖Γ‖ ≥ |B| (M − 1)`. -/
theorem hamGamma_norm_ge (hM : 1 ≤ M) :
    (Fintype.card B : ℝ) * (M - 1) ≤ ‖hamGamma B M‖ := by
  set Γ := hamGamma B M with hΓ
  set R : ℝ := (Fintype.card (B → Fin M) : ℝ) with hR
  have hRpos : 0 < R := by
    rw [hR]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨fun _ : B => (⟨0, hM⟩ : Fin M)⟩
  have hdeg : ∀ x : B → Fin M, (Fintype.card B : ℝ) * (M - 1) ≤ ∑ y, Γ x y := by
    intro x
    have h1 : ∑ y, Γ x y
        = ((univ.filter fun y : B → Fin M =>
            (univ.filter fun b => x b ≠ y b).card = 1).card : ℝ) := by
      simp only [hΓ, hamGamma, Matrix.of_apply]
      rw [Finset.sum_boole]
    have h2 : (Fintype.card B : ℝ) * (M - 1)
        = (((univ : Finset B).sigma fun b => (univ : Finset (Fin M)).erase (x b)).card : ℝ) := by
      rw [Finset.card_sigma]
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, smul_eq_mul]
      push_cast [Nat.cast_sub hM]
      ring
    rw [h1, h2]
    refine Nat.cast_le.mpr (card_le_card_of_injOn
      (fun p : (Σ _ : B, Fin M) => Function.update x p.1 p.2) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_))
    · rw [mem_coe, Finset.mem_sigma, Finset.mem_erase] at hp
      rw [mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, card_filter_update hp.2.1⟩
    · rw [mem_coe, Finset.mem_sigma, Finset.mem_erase] at hp hp'
      obtain ⟨b, m⟩ := p
      obtain ⟨b', m'⟩ := p'
      simp only at h hp hp'
      have hbb : b = b' := by
        by_contra hne
        have := congrFun h b
        rw [Function.update_self, Function.update_of_ne hne] at this
        exact hp.2.1 this
      subst hbb
      have := congrFun h b
      rw [Function.update_self, Function.update_self] at this
      rw [this]
  have hbil := abs_dotProduct_mulVec_le Γ (fun _ => (1 : ℝ)) (fun _ => 1)
  rw [dotProduct_mulVec_eq_sum] at hbil
  simp only [one_mul, mul_one] at hbil
  have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ (fun _ : B → Fin M => (1 : ℝ)) = R := by
    simp [dotProduct, hR]
  rw [h1, mul_assoc, Real.mul_self_sqrt hRpos.le] at hbil
  have hsum : R * ((Fintype.card B : ℝ) * (M - 1)) ≤ ∑ x, ∑ y, Γ x y := by
    calc R * ((Fintype.card B : ℝ) * (M - 1))
        = ∑ _x : B → Fin M, (Fintype.card B : ℝ) * (M - 1) := by
          simp [Finset.sum_const, card_univ, hR]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hdeg x
  refine le_of_mul_le_mul_left ?_ hRpos
  rw [mul_comm R ‖Γ‖]
  exact hsum.trans ((le_abs_self _).trans hbil)

private lemma sum_boole_le_card (P : (B → Fin M) → Prop) [DecidablePred P]
    (T : Finset (B → Fin M)) (hT : ∀ y, P y → y ∈ T) :
    ∑ y, (if P y then (1 : ℝ) else 0) ≤ T.card := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card fun y hy => hT y (Finset.mem_filter.1 hy).2

/-- **The masked Hamming matrix**: `‖Γ ∘ Δ_{b,m}‖ ≤ √(M − 1)`. -/
theorem hamGamma_mask_le (hM : 2 ≤ M) (b : B) (m : Fin M) :
    ‖hamGamma B M ⊙ hamMask b m‖ ≤ √((M : ℝ) - 1) := by
  classical
  set D := hamGamma B M ⊙ hamMask b m with hDdef
  set d : ℝ := (M : ℝ) - 1 with hd
  have hd1 : 1 ≤ d := by
    rw [hd]
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hD : ∀ x y, D x y =
      if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m) then 1 else 0 := by
    intro x y
    simp only [hDdef, Matrix.hadamard_apply, hamGamma, hamMask, Matrix.of_apply]
    split_ifs <;> simp_all
  have hD0 : ∀ x y, 0 ≤ D x y := fun x y => by rw [hD x y]; split_ifs <;> norm_num
  set F : Matrix (B → Fin M) (B → Fin M) ℝ :=
    Matrix.of fun x y => D x y * (if x b = m then 1 else d) with hF
  set G : Matrix (B → Fin M) (B → Fin M) ℝ :=
    Matrix.of fun x y => D x y * (if x b = m then 1 else 1 / d) with hG
  have hF0 : ∀ x y, 0 ≤ F x y := fun x y => by
    simp only [hF, Matrix.of_apply]
    refine mul_nonneg (hD0 x y) ?_
    split_ifs <;> linarith
  have hG0 : ∀ x y, 0 ≤ G x y := fun x y => by
    simp only [hG, Matrix.of_apply]
    refine mul_nonneg (hD0 x y) ?_
    split_ifs
    · norm_num
    · exact div_nonneg zero_le_one (by linarith)
  have hFG : ∀ x y, D x y ^ 2 ≤ F x y * G x y := fun x y => by
    simp only [hF, hG, Matrix.of_apply]
    rw [hD x y]
    split_ifs with h1 h2
    · norm_num
    · field_simp
      norm_num
    · norm_num
    · norm_num
  -- the inputs joined to `x` in the mask
  have hrow_in : ∀ x : B → Fin M, x b = m → ∀ y,
      ((univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)) →
        y ∈ ((univ : Finset (Fin M)).erase m).image (Function.update x b) := by
    intro x hx y ⟨h1, h2⟩
    have hyb : y b ≠ m := fun h => h2 ⟨fun _ => h, fun _ => hx⟩
    rw [Finset.mem_image]
    exact ⟨y b, Finset.mem_erase.2 ⟨hyb, Finset.mem_univ _⟩,
      (eq_update_of_card_one h1 (by rw [hx]; exact Ne.symm hyb)).symm⟩
  have hrow_out : ∀ x : B → Fin M, x b ≠ m → ∀ y,
      ((univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)) →
        y ∈ ({Function.update x b m} : Finset (B → Fin M)) := by
    intro x hx y ⟨h1, h2⟩
    have hyb : y b = m := by
      by_contra h
      exact h2 ⟨fun h' => absurd h' hx, fun h' => absurd h' h⟩
    rw [Finset.mem_singleton]
    have := eq_update_of_card_one h1 (by rw [hyb]; exact hx)
    rw [this, hyb]
  -- the inputs joined to `y`, by symmetry
  have hsym : ∀ x y : B → Fin M,
      ((univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)) ↔
        ((univ.filter fun b' => y b' ≠ x b').card = 1 ∧ ¬(y b = m ↔ x b = m)) := by
    intro x y
    rw [filter_ne_comm, iff_comm (a := x b = m)]
  refine (Lower.schur_test D F G hF0 hG0 hFG (α := d) (β := 1) (fun x => ?_)
    (fun y => ?_)).trans_eq (by rw [mul_one])
  · by_cases hx : x b = m
    · have h : ∀ y, F x y = if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧
          ¬(x b = m ↔ y b = m) then 1 else 0 := by
        intro y
        rw [hF, Matrix.of_apply, hD x y, ite_eq_left hx, mul_one]
      rw [Finset.sum_congr rfl fun y _ => h y]
      refine (sum_boole_le_card _ _ (hrow_in x hx)).trans ?_
      have : ((((univ : Finset (Fin M)).erase m).image (Function.update x b)).card : ℝ) ≤
          M - 1 := by
        have h' : (((univ : Finset (Fin M)).erase m).image (Function.update x b)).card ≤ M - 1 :=
          (Finset.card_image_le).trans (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        calc _ ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h'
          _ = M - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hd]
      exact this
    · have h : ∀ y, F x y = (if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧
          ¬(x b = m ↔ y b = m) then 1 else 0) * d := by
        intro y
        rw [hF, Matrix.of_apply, hD x y, ite_eq_right hx]
      rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.sum_mul]
      have hc := sum_boole_le_card _ _ (hrow_out x hx)
      rw [Finset.card_singleton, Nat.cast_one] at hc
      calc _ ≤ 1 * d := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = d := one_mul d
  · by_cases hy : y b = m
    · have h : ∀ x, G x y = (if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧
          ¬(x b = m ↔ y b = m) then 1 else 0) * (1 / d) := by
        intro x
        rw [hG, Matrix.of_apply, hD x y]
        by_cases h1 : (univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)
        · have hx : ¬x b = m := fun hx => h1.2 ⟨fun _ => hy, fun _ => hx⟩
          rw [ite_eq_left h1, ite_eq_right hx]
        · rw [ite_eq_right h1, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_mul]
      have hc := sum_boole_le_card (fun x : B → Fin M =>
          (univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)) _
        (fun x hx => hrow_in y hy x ((hsym x y).1 hx))
      have h' : (((univ : Finset (Fin M)).erase m).image (Function.update y b)).card ≤ M - 1 :=
        (Finset.card_image_le).trans (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      have hc' : ∑ x : B → Fin M, (if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧
          ¬(x b = m ↔ y b = m) then (1 : ℝ) else 0) ≤ d := by
        refine hc.trans ?_
        calc _ ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h'
          _ = d := by rw [Nat.cast_sub (by omega), hd]; norm_num
      calc _ ≤ d * (1 / d) := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = 1 := by field_simp
    · have h : ∀ x, G x y = if (univ.filter fun b' => x b' ≠ y b').card = 1 ∧
          ¬(x b = m ↔ y b = m) then 1 else 0 := by
        intro x
        rw [hG, Matrix.of_apply, hD x y]
        by_cases h1 : (univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)
        · have hx : x b = m := by
            by_contra hx
            exact h1.2 ⟨fun h => absurd h hx, fun h => absurd h hy⟩
          rw [ite_eq_left h1, ite_eq_left hx, mul_one]
        · rw [ite_eq_right h1, zero_mul]
      rw [Finset.sum_congr rfl fun x _ => h x]
      have hc := sum_boole_le_card (fun x : B → Fin M =>
          (univ.filter fun b' => x b' ≠ y b').card = 1 ∧ ¬(x b = m ↔ y b = m)) _
        (fun x hx => hrow_out y hy x ((hsym x y).1 hx))
      rwa [Finset.card_singleton, Nat.cast_one] at hc

end Hamming

/-! ## The hard tables -/

section Hard

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]
variable (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)

/-- **The blocks** of the hard tables: `k` copies of each edge `{c, v}` of the star at `c`. -/
abbrev Blk (V : Type) (c : V) (k : ℕ) := Fin k × {v : V // v ≠ c}

variable {c : V} {M : ℕ} (e : {v : V // v ≠ c} → σ) (blank : σ) (emb : Blk V c k × Fin M ↪ ι)

/-- **The hard table** of the choices `x`: the slot `emb (b, x b)` of block `b = (j, v)` holds the
edge `{c, v}` (the letter `e v`); every other slot is `blank`. -/
noncomputable def hardTab (x : Blk V c k → Fin M) : ι → σ :=
  Function.extend emb (fun p => if x p.1 = p.2 then e p.1.2 else blank) fun _ => blank

/-- The chosen slots of `x`. -/
def chosen (x : Blk V c k → Fin M) : Finset ι :=
  univ.image fun b => emb (b, x b)

variable {k e blank emb}

theorem hardTab_emb (x : Blk V c k → Fin M) (b : Blk V c k) (m : Fin M) :
    hardTab k e blank emb x (emb (b, m)) = if x b = m then e b.2 else blank :=
  emb.injective.extend_apply _ _ (b, m)

theorem hardTab_of_notMem (x : Blk V c k → Fin M) {i : ι} (hi : ¬∃ p, emb p = i) :
    hardTab k e blank emb x i = blank :=
  Function.extend_apply' _ _ _ hi

theorem mem_chosen_emb {x : Blk V c k → Fin M} {b : Blk V c k} {m : Fin M} :
    emb (b, m) ∈ chosen k emb x ↔ x b = m := by
  rw [chosen, Finset.mem_image]
  constructor
  · rintro ⟨b', -, h⟩
    have := emb.injective h
    simp only [Prod.mk.injEq] at this
    rw [← this.1, this.2]
  · intro h
    exact ⟨b, Finset.mem_univ _, by rw [h]⟩

theorem chosen_injective : Function.Injective (chosen k emb : (Blk V c k → Fin M) → Finset ι) := by
  intro x y h
  funext b
  have hx : emb (b, x b) ∈ chosen k emb x := mem_chosen_emb.2 rfl
  rw [h, mem_chosen_emb] at hx
  exact hx.symm

variable (he : ∀ v, en (e v) = s(c, v.1) ∧ 0 < wt (e v)) (hb : wt blank ≤ 0)
include he hb

theorem wt_hardTab_pos_iff (x : Blk V c k → Fin M) (i : ι) :
    0 < wt (hardTab k e blank emb x i) ↔ i ∈ chosen k emb x := by
  by_cases hi : ∃ p, emb p = i
  · obtain ⟨⟨b, m⟩, rfl⟩ := hi
    rw [hardTab_emb, mem_chosen_emb]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => (he b.2).2⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 hb), fun h' => absurd h' h⟩
  · rw [hardTab_of_notMem x hi]
    refine ⟨fun h' => absurd h' (not_lt.2 hb), fun h' => ?_⟩
    rw [chosen, Finset.mem_image] at h'
    obtain ⟨b, -, h''⟩ := h'
    exact absurd ⟨_, h''⟩ hi

/-- **The packing of a hard table is the set of chosen slots.** -/
theorem canon_hardTab (x : Blk V c k → Fin M) :
    canon en wt k (hardTab k e blank emb x) univ = chosen k emb x := by
  classical
  rw [canon_univ]
  set a := hardTab k e blank emb x with ha
  have hl : ∀ i, i ∈ prio wt a ↔ i ∈ chosen k emb x := fun i => by
    rw [mem_prio, ha, wt_hardTab_pos_iff en wt he hb]
  have htf : (prio wt a).toFinset = chosen k emb x := by
    ext i
    rw [List.mem_toFinset, hl]
  have hends : ∀ b : Blk V c k, en (a (emb (b, x b))) = s(c, b.2.1) := fun b => by
    rw [ha, hardTab_emb, ite_eq_left rfl, (he b.2).1]
  rw [packing_eq_of_star (c := c) (fun i hi => ?_) (fun i hi => ?_), htf]
  · rw [hl, chosen, Finset.mem_image] at hi
    obtain ⟨b, -, rfl⟩ := hi
    exact ⟨b.2.1, b.2.2, hends b⟩
  · rw [hl, chosen, Finset.mem_image] at hi
    obtain ⟨b, -, rfl⟩ := hi
    rw [htf]
    refine (Finset.card_le_card (t := (univ : Finset (Fin k)).image
      fun j => emb ((j, b.2), x (j, b.2))) fun i hi => ?_).trans ?_
    · rw [Finset.mem_filter, chosen, Finset.mem_image] at hi
      obtain ⟨⟨b', -, rfl⟩, hi⟩ := hi
      rw [hends, hends, Sym2.congr_right] at hi
      rw [Finset.mem_image]
      refine ⟨b'.1, Finset.mem_univ _, ?_⟩
      have : b' = (b'.1, b.2) := Prod.ext rfl (Subtype.ext hi)
      rw [← this]
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

omit he hb in
/-- A query to a slot of a block tells two hard tables apart exactly as the mask says. -/
theorem advDOn_hardTab_emb (hne : ∀ v, e v ≠ blank) (b : Blk V c k) (m : Fin M) :
    advDOn (hardTab k e blank emb) (emb (b, m)) = hamMask b m := by
  ext x y
  rw [advDOn_apply, hamMask, Matrix.of_apply, hardTab_emb, hardTab_emb]
  by_cases hx : x b = m <;> by_cases hy : y b = m <;> simp [hx, hy, hne b.2, (hne b.2).symm]

omit he hb in
/-- A slot outside the blocks is blank in every hard table. -/
theorem advDOn_hardTab_of_notMem {i : ι} (hi : ¬∃ p, emb p = i) :
    advDOn (hardTab k e blank emb : (Blk V c k → Fin M) → ι → σ) i = 0 := by
  ext x y
  rw [advDOn_apply, hardTab_of_notMem x hi, hardTab_of_notMem y hi, ite_eq_left rfl,
    Matrix.zero_apply]

omit he hb

/-- **The core lower bound**: an algorithm that outputs, on the hard tables, anything `g` that
determines the canonical packing, with error at most `1/3` in `q` queries, has
`(7/1376) |Blk| √(M − 1) ≤ q`. -/
theorem learnPacking_lower_core (he : ∀ v, en (e v) = s(c, v.1) ∧ 0 < wt (e v))
    (hb : wt blank ≤ 0) (hM : 2 ≤ M) {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    (g : (ι → σ) → O) (hg : ∀ a a', g a = g a' → canon en wt k a univ = canon en wt k a' univ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (hardTab k e blank emb) (fun x => g (hardTab k e blank emb x))
      (1 / 3)) :
    7 / 1376 * ((Fintype.card (Blk V c k) : ℝ) * √((M : ℝ) - 1)) ≤ q := by
  set read := (hardTab k e blank emb : (Blk V c k → Fin M) → ι → σ) with hread
  set f := fun x => g (read x) with hf
  have hdet : ∀ x y, read x = read y → f x = f y := fun x y h => by rw [hf]; simp only [h]
  have hfinj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := hg _ _ h
    rw [canon_hardTab en wt he hb, canon_hardTab en wt he hb] at this
    exact chosen_injective this
  have hne : ∀ v, e v ≠ blank := fun v h => by
    have := (he v).2
    rw [h] at this
    linarith
  set d : ℝ := (M : ℝ) - 1 with hd
  have hd1 : 1 ≤ d := by
    rw [hd]
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hc : 0 < √d := Real.sqrt_pos.2 (by linarith)
  have hmask : ∀ i, ‖hamGamma (Blk V c k) M ⊙ advDOn read i‖ ≤ √d := by
    intro i
    by_cases hi : ∃ p, emb p = i
    · obtain ⟨⟨b, m⟩, rfl⟩ := hi
      rw [hread, advDOn_hardTab_emb hne b m]
      exact hamGamma_mask_le hM b m
    · rw [hread, advDOn_hardTab_of_notMem hi, Matrix.hadamard_zero, norm_zero]
      exact hc.le
  have hadv := norm_div_le_advPMOn hdet (isAdvMatrixOn_hamGamma hfinj) hmask hc
  have hQ := mul_advPMOn_le_qQueryOn_third_finiteOutput hdet
  have hle : (qQueryOn read f (1 / 3) : ℝ) ≤ q := by exact_mod_cast qQueryOn_le hA
  have hnorm := hamGamma_norm_ge (B := Blk V c k) (by omega : 1 ≤ M)
  have hsq : (Fintype.card (Blk V c k) : ℝ) * √d ≤ ‖hamGamma (Blk V c k) M‖ / √d := by
    rw [le_div_iff₀ hc, mul_assoc, Real.mul_self_sqrt (by linarith)]
    exact hnorm
  calc 7 / 1376 * ((Fintype.card (Blk V c k) : ℝ) * √d)
      ≤ 7 / 1376 * (‖hamGamma (Blk V c k) M‖ / √d) := by gcongr
    _ ≤ 7 / 1376 * advPMOn read f := by gcongr
    _ ≤ q := hQ.trans hle

end Hard

/-! ## The lower bounds -/

section Main

variable {V ι σ : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype σ] [DecidableEq σ]

/-- The records of `A` determine `A`. -/
theorem image_fst_recs (a : ι → σ) (A : Finset ι) : (recs a A).image Prod.fst = A := by
  rw [recs, Finset.image_image]
  exact Finset.image_id

/-- From the core bound to `√(N k (n − 1))/341`: the general form, for any output that determines
the canonical packing. -/
private theorem lower_of_determines (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {O : Type} [Fintype O] [DecidableEq O] [Nonempty O] (g : (ι → σ) → O)
    (hg : ∀ a a', g a = g a' → canon en wt k a univ = canon en wt k a' univ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun a : ι → σ => a) g (1 / 3)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q := by
  classical
  set R := k * (Fintype.card V - 1) with hR
  rcases Nat.eq_zero_or_pos R with h0 | hRpos
  · rw [h0]
    simp
  have hV : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h] at hR
      simp [hR] at hRpos
    · exact h
  obtain ⟨c⟩ : Nonempty V := Fintype.card_pos_iff.1 hV
  obtain ⟨blank, hb⟩ := hblank
  choose e he using fun v : {v : V // v ≠ c} => hedge c v.1 (Ne.symm v.2)
  have hcardB : Fintype.card (Blk V c k) = R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  set N := Fintype.card ι with hNdef
  set M := N / R with hMdef
  have hM : 2 ≤ M := (Nat.le_div_iff_mul_le hRpos).2 (by linarith)
  have hRM : Fintype.card (Blk V c k × Fin M) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin, hcardB]
    exact Nat.mul_div_le N R
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hRM
  have hcore := learnPacking_lower_core en wt (k := k) (e := e) (blank := blank) (emb := emb) he hb
    hM g hg A q (fun x => hA _)
  rw [hcardB] at hcore
  -- `N < R (M + 1) ≤ 3 R (M − 1)`
  have hNlt : N < R * (M + 1) := by
    have h1 := Nat.div_add_mod N R
    have h2 := Nat.mod_lt N hRpos
    rw [← hMdef] at h1
    nlinarith
  have hN3 : (N : ℝ) ≤ 3 * R * ((M : ℝ) - 1) := by
    have h3 : N ≤ 3 * R * (M - 1) := by
      have : R * (M + 1) ≤ 3 * R * (M - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, M = t + 2 := ⟨M - 2, by omega⟩
        rw [ht, show t + 2 - 1 = t + 1 by omega]
        nlinarith
      omega
    have : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← this]
    exact_mod_cast h3
  set s := √((M : ℝ) - 1) with hs
  have hs2 : s ^ 2 = (M : ℝ) - 1 := Real.sq_sqrt (by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hkey : √((N : ℝ) * R) ≤ 2387 / 1376 * (R * s) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (N : ℝ) * R ≤ 3 * R * ((M : ℝ) - 1) * R := by gcongr
      _ = 3 * (R * s) ^ 2 := by rw [mul_pow, hs2]; ring
      _ ≤ (2387 / 1376) ^ 2 * (R * s) ^ 2 := by gcongr; norm_num
      _ = (2387 / 1376 * (R * s)) ^ 2 := by ring
  calc √((N : ℝ) * R) / 341 ≤ 2387 / 1376 * (R * s) / 341 := by gcongr
    _ = 7 / 1376 * (R * s) := by ring
    _ ≤ q := hcore

/-- **A lower bound for learning the canonical packing on tables**: for `2 k (n − 1) ≤ N`, every
algorithm, on every finite workspace, that outputs the records of the canonical packing of `k`
forests of every table of `N` slots on `n` vertices with error at most `1/3` in `q` queries has
`√(N k (n − 1))/341 ≤ q`. For `k (n − 1) > 0` this matches `learnPacking` up to its logarithmic
factors; for `k (n − 1) = 0` the packing is empty and the bound is `0`. The alphabet need only
have a letter of nonpositive weight (a blank) and, for any two distinct vertices, a letter of
positive weight with those endpoints; the hard tables are stars with `k` parallel copies of each
edge, all of weight `> 0`. -/
theorem learnPacking_lower (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset (ι × σ)) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun a : ι → σ => a) (fun a => recs a (canon en wt k a univ))
      (1 / 3)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q :=
  lower_of_determines en wt k hN hblank hedge _ (fun a a' h => by
    rw [← image_fst_recs a (canon en wt k a univ), ← image_fst_recs a' (canon en wt k a' univ), h])
    A q hA

/-- **The same lower bound for the slots alone**: outputting only the slots of the canonical
packing, without their letters, needs `√(N k (n − 1))/341` queries as well. -/
theorem learnPacking_lower_slots (en : σ → Sym2 V) (wt : σ → ℝ) (k : ℕ)
    (hN : 2 * (k * (Fintype.card V - 1)) ≤ Fintype.card ι)
    (hblank : ∃ s, wt s ≤ 0) (hedge : ∀ u v : V, u ≠ v → ∃ s, en s = s(u, v) ∧ 0 < wt s)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ (Finset ι) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun a : ι → σ => a) (fun a => canon en wt k a univ) (1 / 3)) :
    √((Fintype.card ι : ℝ) * (k * (Fintype.card V - 1) : ℕ)) / 341 ≤ q :=
  lower_of_determines en wt k hN hblank hedge _ (fun _ _ h => h) A q hA

end Main

end QuantumQueryProblems.MinimumCut.Upper.Sparsifier
