import QuantumQueryProblems.MinimumCut.Lower.CutClassification
import QuantumQueryProblems.MinimumCut.Lower.OrderedArray
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 29 and Corollary 31: the minimum-cut lower bounds

[AL, Theorem 29 and Corollary 31]. All bounds are for every finite workspace, every algorithm and
every query count `q` meeting the correctness hypothesis, with error at most `1/3`, in the
library's native value oracle; every weight is read in one query through an arbitrary code
`code : ℚ → C` to a finite alphabet.

**The reductions** (block size `b` with `4 ∣ b`, `1 ≤ τ < b`, `N = b²` entries of `M`). Every
query to `G_M`, in the ordered adjacency array or in the adjacency matrix, reads at most one entry
of `M` (`isLocal_orderedRead`, `isLocal_matrixRead`), so the adversary matrices of
`Counting.lean` apply to `G_M` with the same masked norms (`Transfer.lean`):

* **value** (`value_lower_of_isLocal`): on the promise `|M| = k ± 1`, `k = bτ/4`
  (`CountPromise`), `λ(G_M) = bτ/2` decides `|M| = k + 1` (`minCut_of_hw_succ`,
  `minCut_of_hw_pred`); with the counting matrix, `(1/36)·√((k+1)(N−k+1))/2 ≥ b√(bτ)/250`;
* **shore** (`shore_lower_of_isLocal`): on the same promise, a minimum-cut shore is `K` or its
  complement exactly when `|M| = k + 1` (`isMinShore_iff_of_hw_succ`,
  `isMinShore_iff_of_hw_pred`), which classical postprocessing tests;
* **edges** (`edges_lower_of_isLocal`): on the promise `|M| = k' = ⌊bτ/(4α)⌋ − 1`
  (`ApproxPromise`), with `α ≥ 1` and `bτ ≥ 16α`, the only `α`-approximate minimum cut is that of
  `L ∪ X ∪ Y` (`isApproxMinShore_iff_of_hw`), whose edges determine `M`
  (`edgeDecode_cutEdges_shoreLXY`); with the Johnson matrix, `k' ≥ bτ/(8α)` and
  `N − k' ≥ 3N/4`, `(7/1376)·√(k'(N−k')) ≥ b√(bτ/(α))/1000`.

**The paper's parameter** `n` with `1 ≤ τ < n`: the block size is `b = blockSize n`, the least
multiple of `4` that is at least `n`, so `n ≤ b < n + 4`; the graphs have `7b` vertices
(between `7n` and `7n + 21`) and at least `6n²` edges, with weights `1` and `τ`
(`theorem_29_family`).

**Endpoints.**

* Theorem 29 (ordered adjacency arrays): `n√(nτ)/250` queries for the value (`theorem_29_value`)
  and for a minimum-cut shore (`theorem_29_shore`), and `n√(nτ/α)/1000` queries for the edges of
  an `α`-approximate minimum cut, for `α ≥ 1` and `nτ ≥ 16α` (`theorem_29_edges`).
* Corollary 31, adjacency arrays (`corollary_31_array_*`): the same bounds for algorithms correct
  for every valid neighbour table, since the sorted table is one of them.
* The adjacency matrix: the same bounds directly (`matrix_*_lower`), a strengthening of the
  paper's matrix bounds, which lose a factor `log n` to binary search; the paper's form follows,
  with `L(n) = 1 + ln(n + 1)` (`corollary_31_matrix_*`).
* Query complexity of the value function in both models (`theorem_29_value_qQuery`,
  `matrix_value_qQuery`).

## Main definitions

* `blockSize n`, `CountPromise b τ`, `ApproxPromise b τ α`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset QuantumQueryComplexity

/-- **The block size** for the paper's size parameter `n`: the least multiple of `4` that is at
least `n`. -/
def blockSize (n : ℕ) : ℕ := 4 * ((n + 3) / 4)

theorem blockSize_spec (n : ℕ) : n ≤ blockSize n ∧ blockSize n < n + 4 ∧ 4 ∣ blockSize n := by
  unfold blockSize
  refine ⟨by omega, by omega, dvd_mul_right _ _⟩

/-- **The promise of Theorem 29, parts 1 and 2**: `|M| = bτ/4 + 1` or `|M| = bτ/4 − 1`. -/
abbrev CountPromise (b τ : ℕ) :=
  {M : Fin b × Fin b → Bool // hw M = b * τ / 4 + 1 ∨ hw M = b * τ / 4 - 1}

/-- **The promise of Theorem 29, part 3**: `|M| = ⌊bτ/(4α)⌋ − 1`. -/
abbrev ApproxPromise (b τ : ℕ) (α : ℝ) :=
  {M : Fin b × Fin b → Bool // hw M = ⌊(b * τ : ℝ) / (4 * α)⌋₊ - 1}

variable {C : Type} [Fintype C] [DecidableEq C]
variable {W : Type} [Fintype W] [DecidableEq W]

private lemma value_arith {b τ K J : ℝ} (hb : 0 < b) (hτ : 1 ≤ τ) (hτb : τ < b)
    (hK : 4 * K = b * τ) (hJ : J = b * b - K) :
    b * √(b * τ) / 250 ≤ (1 / 36) * (√((K + 1) * K / 2 * ((J + 1) * J / 2)) / √(K * J)) := by
  have hKpos : 0 < K := by nlinarith
  have hbτ : b * τ ≤ b * b := by nlinarith
  have hJ3 : 3 * (b * b) ≤ 4 * J := by nlinarith
  have hJ0 : 0 < J := by nlinarith
  have hKJ : 0 < K * J := mul_pos hKpos hJ0
  have hsplit : (K + 1) * K / 2 * ((J + 1) * J / 2) = ((K + 1) * (J + 1) / 4) * (K * J) := by
    ring
  rw [hsplit, Real.sqrt_mul (x := (K + 1) * (J + 1) / 4) (by positivity) (K * J),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hKJ).ne']
  rw [show b * √(b * τ) / 250 = (1 / 36) * (36 * b * √(b * τ) / 250) by ring]
  gcongr
  rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : K * (3 * (b * b)) ≤ K * (4 * J) := mul_le_mul_of_nonneg_left hJ3 hKpos.le
  nlinarith

private lemma edges_arith {b y K J : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (hK : y / 8 ≤ K)
    (hJ : 3 * (b * b) ≤ 4 * J) :
    b * √y / 1000 ≤ (7 / 1376) * (K * J / √(K * J)) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hJ0 : 0 ≤ J := by nlinarith
  rw [Real.div_sqrt]
  rw [show b * √y / 1000 = (7 / 1376) * (1376 * b * √y / 7000) by ring]
  gcongr
  rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, Real.sq_sqrt hy]
  have h1 : y / 8 * (3 * (b * b)) ≤ K * (4 * J) := mul_le_mul hK hJ (by positivity) hK0
  nlinarith

private lemma ones_ind {U : Type} [Fintype U] [DecidableEq U] (S : Finset U) :
    ones (ind S) = S := by
  ext u
  simp [ones, ind]

private lemma hw_ind {U : Type} [Fintype U] [DecidableEq U] (S : Finset U) :
    hw (ind S) = S.card := by
  rw [hw, ones_ind]

private lemma card_grid (b : ℕ) : Fintype.card (Fin b × Fin b) = b * b := by
  simp

/-! ## The reductions, for every local reading of `G_M` -/

section Reductions

variable {b τ : ℕ} {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {enc : (Fin b × Fin b → Bool) → ι → σ}

/-- Exact counting through a local reading, for `4k = bτ`. -/
private lemma count_lower_aux {k : ℕ} (hk : 4 * k = b * τ) (hτ : 1 ≤ τ) (hτb : τ < b)
    (henc : IsLocal enc) (A : QAlg ι σ Bool W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : {M : Fin b × Fin b → Bool // hw M = k + 1 ∨ hw M = k - 1} => enc M.1)
      (fun M => decide (hw M.1 = k + 1)) (1 / 3)) :
    (b : ℝ) * √(b * τ) / 250 ≤ q := by
  have hb0 : 0 < b := by omega
  have hbτ : b * τ < b * b := Nat.mul_lt_mul_of_pos_left hτb hb0
  have hpos : 0 < b * τ := Nat.mul_pos hb0 (by omega)
  have hk1 : 1 ≤ k := by omega
  have hkN : k + 1 ≤ Fintype.card (Fin b × Fin b) := by rw [card_grid]; omega
  have hkle : k ≤ b * b := by omega
  have hA' : ComputesWithErrorOn A q
      (Sum.elim (fun y => enc (subRead (k + 1) y)) (fun x => enc (subRead (k - 1) x)))
      (Sum.elim (fun _ => true) (fun _ => false)) (1 / 3) := by
    rintro (y | x)
    · have h : 1 - 1 / 3 ≤ A.prob (enc (ind y.1)) q (decide (hw (ind y.1) = k + 1)) :=
        hA ⟨ind y.1, Or.inl (by rw [hw_ind, y.2])⟩
      have e : decide (hw (ind y.1) = k + 1) = true := by simp [hw_ind, y.2]
      rw [e] at h
      exact h
    · have h : 1 - 1 / 3 ≤ A.prob (enc (ind x.1)) q (decide (hw (ind x.1) = k + 1)) :=
        hA ⟨ind x.1, Or.inr (by rw [hw_ind, x.2])⟩
      have e : decide (hw (ind x.1) = k + 1) = false := by
        rw [hw_ind, x.2]
        exact decide_eq_false (by omega)
      rw [e] at h
      exact h
  set K : ℝ := (k : ℝ) with hK
  set J : ℝ := (b : ℝ) * b - K with hJ
  have hK4 : 4 * K = b * τ := by rw [hK]; exact_mod_cast hk
  have hJ0 : 0 < J := by
    have : (b : ℝ) * τ < b * b := by exact_mod_cast hbτ
    rw [hJ]; linarith
  have hc0 : 0 < √(K * J) := Real.sqrt_pos.2 (mul_pos (by rw [hK]; exact_mod_cast hk1) hJ0)
  have hcard : ((Fintype.card (Fin b × Fin b) : ℕ) : ℝ) = (b : ℝ) * b := by
    rw [card_grid]; push_cast; ring
  have hcEq : √((k : ℝ) * (Fintype.card (Fin b × Fin b) - k)) = √(K * J) := by
    rw [hcard]
  have key := le_of_computes_rect_local henc (subRead (k + 1)) (subRead (k - 1))
    (countGamma (Fin b × Fin b) k) (hcEq ▸ hc0)
    (fun u => countGamma_mask_le hk1 u) A q hA'
  rw [hcEq] at key
  have hnorm := countGamma_norm_ge (U := Fin b × Fin b) hk1 hkN
  have hP : (((k + 1).choose 2 : ℕ) : ℝ) *
      (((Fintype.card (Fin b × Fin b) - k + 1).choose 2 : ℕ) : ℝ) =
      (K + 1) * K / 2 * ((J + 1) * J / 2) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, card_grid]
    push_cast [Nat.cast_sub hkle]
    rw [hJ, hK]
    ring
  rw [hP] at hnorm
  refine (value_arith (by exact_mod_cast hb0) (by exact_mod_cast hτ) (by exact_mod_cast hτb)
    hK4 hJ).trans (le_trans ?_ key)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hc0.le) (by norm_num)

/-- Support recovery through a local reading, for `1 ≤ k < b²`. -/
private lemma support_lower_aux {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < b * b) (henc : IsLocal enc)
    (A : QAlg ι σ (Finset (Fin b × Fin b)) W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun M : {M : Fin b × Fin b → Bool // hw M = k} => enc M.1)
      (fun M => ones M.1) (1 / 3)) :
    (7 / 1376 : ℝ) * ((k : ℝ) * (b * b - k) / √((k : ℝ) * (b * b - k))) ≤ q := by
  have hA' : ComputesWithErrorOn A q (fun S : Sub (Fin b × Fin b) k => enc (subRead k S))
      (fun S => S.1) (1 / 3) := by
    intro S
    have h : 1 - 1 / 3 ≤ A.prob (enc (ind S.1)) q (ones (ind S.1)) :=
      hA ⟨ind S.1, by rw [hw_ind, S.2]⟩
    rw [ones_ind] at h
    exact h
  have hcard : ((Fintype.card (Fin b × Fin b) : ℕ) : ℝ) = (b : ℝ) * b := by
    rw [card_grid]; push_cast; ring
  have hkN' : (k : ℝ) < b * b := by exact_mod_cast hkN
  have hc0 : 0 < √((k : ℝ) * (b * b - k)) :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hk1) (by linarith))
  have hmask := fun u => johnsonGamma_mask_le (U := Fin b × Fin b) k u
  simp only [hcard] at hmask
  have key := le_of_computes_local henc (subRead k) (fun S : Sub (Fin b × Fin b) k => S.1)
    (johnsonGamma (Fin b × Fin b) k) (isAdvMatrixOn_johnsonGamma k) hc0 hmask A q hA'
  have hnorm := johnsonGamma_norm_ge (U := Fin b × Fin b) k
  rw [hcard] at hnorm
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hc0.le) (by norm_num)).trans
    key

private lemma shoreLXY_ne (hb : 0 < b) :
    (shoreLXY b ≠ shoreK b ∧ shoreLXY b ≠ (shoreK b)ᶜ) ∧
      ((shoreLXY b)ᶜ ≠ shoreK b ∧ (shoreLXY b)ᶜ ≠ (shoreK b)ᶜ) := by
  have hL := blk_vtx (b := b) .L ⟨0, hb⟩
  have hA := blk_vtx (b := b) .A ⟨0, hb⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg (vtx b .L ⟨0, hb⟩ ∈ ·) h
    simp [shoreLXY, shoreK, hL] at this
  · have := congrArg (vtx b .A ⟨0, hb⟩ ∈ ·) h
    simp [shoreLXY, shoreK, hA] at this
  · have := congrArg (vtx b .A ⟨0, hb⟩ ∈ ·) h
    simp [shoreLXY, shoreK, hA] at this
  · have := congrArg (vtx b .L ⟨0, hb⟩ ∈ ·) h
    simp [shoreLXY, shoreK, hL] at this

/-- **The value reduction** [AL, proof of Theorem 29]: for a reading `enc` of `G_M` that queries
one entry of `M` at a time, computing `λ(G_M)` on `|M| = bτ/4 ± 1` takes `b√(bτ)/250` queries. -/
theorem value_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) (henc : IsLocal enc)
    (A : QAlg ι σ ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q (fun M : CountPromise b τ => enc M.1)
      (fun M => minCut (hardGraph b τ M.1)) (1 / 3)) :
    (b : ℝ) * √(b * τ) / 250 ≤ q := by
  have hk : 4 * (b * τ / 4) = b * τ := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hb τ)
  have h1 := hA.postcomp (fun o : ℚ => decide (o = (b : ℚ) * τ / 2))
  have h2 : ComputesWithErrorOn (A.postcomp fun o : ℚ => decide (o = (b : ℚ) * τ / 2)) q
      (fun M : CountPromise b τ => enc M.1) (fun M => decide (hw M.1 = b * τ / 4 + 1))
      (1 / 3) := by
    intro M
    refine (h1 M).trans_eq ?_
    rcases M.2 with h | h
    · simp [minCut_of_hw_succ hb hτ hτb h, h]
    · have hne : ¬ (b * τ / 4 - 1 = b * τ / 4 + 1) := by omega
      simp [minCut_of_hw_pred hb hτ hτb h, h, hne]
  exact count_lower_aux hk hτ hτb henc _ q h2

/-- **The shore reduction** [AL, proof of Theorem 29]: for a local reading `enc` of `G_M`,
returning a minimum-cut shore of `G_M` on `|M| = bτ/4 ± 1` takes `b√(bτ)/250` queries. -/
theorem shore_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) (henc : IsLocal enc)
    (A : QAlg ι σ (Finset (Fin (7 * b))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun M : CountPromise b τ => enc M.1)
      (fun M S => IsMinShore (hardGraph b τ M.1) S) (1 / 3)) :
    (b : ℝ) * √(b * τ) / 250 ≤ q := by
  have hk : 4 * (b * τ / 4) = b * τ := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hb τ)
  have hb0 : 0 < b := by omega
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := shoreLXY_ne hb0
  refine count_lower_aux hk hτ hτb henc
    (A.postcomp fun S => decide (S = shoreK b ∨ S = (shoreK b)ᶜ)) q
    (computesWithErrorOn_postcomp_of_solves hA _ fun M S hS => ?_)
  rcases M.2 with h | h
  · rw [decide_eq_true ((isMinShore_iff_of_hw_succ hb hτ hτb h S).1 hS), decide_eq_true h]
  · have hne : ¬ hw M.1 = b * τ / 4 + 1 := by omega
    rw [decide_eq_false hne]
    refine decide_eq_false ?_
    rcases (isMinShore_iff_of_hw_pred hb hτ hτb h S).1 hS with rfl | rfl
    · rintro (h' | h')
      · exact h₁ h'
      · exact h₂ h'
    · rintro (h' | h')
      · exact h₃ h'
      · exact h₄ h'

/-- **The edge reduction** [AL, proof of Theorem 29]: for `α ≥ 1`, `bτ ≥ 16α` and a local reading
`enc` of `G_M`, listing the edges of an `α`-approximate minimum cut of `G_M` on
`|M| = ⌊bτ/(4α)⌋ − 1` takes `b√(bτ/α)/1000` queries. -/
theorem edges_lower_of_isLocal (hb : 4 ∣ b) (hτ : 1 ≤ τ) (hτb : τ < b) {α : ℝ} (hα : 1 ≤ α)
    (hαb : 16 * α ≤ b * τ) (henc : IsLocal enc)
    (A : QAlg ι σ (Finset (Sym2 (Fin (7 * b)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun M : ApproxPromise b τ α => enc M.1)
      (fun M E => IsApproxCutEdges (hardGraph b τ M.1) α E) (1 / 3)) :
    (b : ℝ) * √(b * τ / α) / 1000 ≤ q := by
  have hb0 : 0 < b := by omega
  have hb2 : 2 ∣ b := dvd_trans (by norm_num) hb
  have hα0 : 0 < α := by linarith
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hτb' : (τ : ℝ) < b := by exact_mod_cast hτb
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (b * τ : ℝ) / (4 * α) := ⟨_, rfl⟩
  have h4x : 4 * α * x = b * τ := by rw [hx]; field_simp
  have hx4 : 4 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have hfl4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx4)
  have hflle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfllt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hkR : ((⌊x⌋₊ - 1 : ℕ) : ℝ) = ⌊x⌋₊ - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hK0 : (0 : ℝ) ≤ ((⌊x⌋₊ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : 4 * α * ((⌊x⌋₊ - 1 : ℕ) : ℝ) < b * τ := by rw [hkR]; nlinarith
  have h4K : 4 * ((⌊x⌋₊ - 1 : ℕ) : ℝ) < b * b := by nlinarith
  have hkN : ⌊x⌋₊ - 1 < b * b := by
    have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) < b * b := by nlinarith
    exact_mod_cast this
  have hdec : ∀ (M : ApproxPromise b τ α) (E : Finset (Sym2 (Fin (7 * b)))),
      IsApproxCutEdges (hardGraph b τ M.1) α E → edgeDecode b E = ones M.1 := by
    rintro M E ⟨S, hS, rfl⟩
    have hM' : 4 * α * (hw M.1 : ℝ) < b * τ := by rw [M.2, ← hx]; exact hM
    rcases (isApproxMinShore_iff_of_hw hb2 (by omega) hα hM' S).1 hS with rfl | rfl
    · exact edgeDecode_cutEdges_shoreLXY M.1
    · rw [cutEdges_compl]; exact edgeDecode_cutEdges_shoreLXY M.1
  have hy : (b : ℝ) * τ / α = 4 * x := by rw [hx]; field_simp
  have hK8 : (b : ℝ) * τ / α / 8 ≤ ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by rw [hy, hkR]; linarith
  subst hx
  have key := support_lower_aux (k := ⌊(b * τ : ℝ) / (4 * α)⌋₊ - 1) (by omega) hkN henc
    (A.postcomp (edgeDecode b)) q (computesWithErrorOn_postcomp_of_solves hA (edgeDecode b) hdec)
  exact (edges_arith hbR (by positivity) hK8 (by linarith)).trans key

end Reductions

/-! ## Monotonicity in the block size and injectivity of the readings -/

private lemma value_mono {n b τ : ℕ} (h : n ≤ b) :
    (n : ℝ) * √(n * τ) / 250 ≤ (b : ℝ) * √(b * τ) / 250 := by
  have h' : (n : ℝ) ≤ b := by exact_mod_cast h
  gcongr

private lemma edges_mono {n b τ : ℕ} {α : ℝ} (hα : 0 < α) (h : n ≤ b) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ (b : ℝ) * √(b * τ / α) / 1000 := by
  have h' : (n : ℝ) ≤ b := by exact_mod_cast h
  gcongr

private lemma sortedTable_eq_of_orderedRead {m : ℕ} {code : ℚ → C} {G G' : WGraph (Fin m)}
    (h : orderedRead code G = orderedRead code G') : sortedTable G = sortedTable G' := by
  funext v i
  have h1 := congrFun h (.inr (v, i))
  simp only [orderedRead, arrayRead, Sum.inr.injEq] at h1
  have h2 := congrArg (Option.map Prod.fst) h1
  simpa [Option.map_map, Function.comp_def] using h2

private lemma nbrs_eq_of_sortedTable {m : ℕ} {G G' : WGraph (Fin m)}
    (h : sortedTable G = sortedTable G') (v : Fin m) : G.nbrs v = G'.nbrs v := by
  have hG := (isSortedTable_sortedTable G).1
  have hG' := (isSortedTable_sortedTable G').1
  ext u
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := hG.surjective v u hu
    exact hG'.mem_nbrs v i u (by rw [← h]; exact hi)
  · intro hu
    obtain ⟨i, hi⟩ := hG'.surjective v u hu
    exact hG.mem_nbrs v i u (by rw [h]; exact hi)

private lemma vtx_X_ne {b : ℕ} (P : Block) (hP : P = .Y ∨ P = .A) (i j : Fin b) :
    vtx b .X i ≠ vtx b P j := by
  intro h
  have := congrArg Fin.val h
  rcases hP with rfl | rfl <;> simp [vtx] at this <;> omega

private lemma hardW_XA (b τ : ℕ) (M : Fin b × Fin b → Bool) (i j : Fin b) :
    hardW b τ M (vtx b .X i) (vtx b .A j) = if M (i, j) then 1 else 0 := by
  simp only [hardW, vtx_X_ne .A (Or.inr rfl) i j, ↓reduceIte, blk_vtx, idx_vtx]
  rfl

private lemma hardW_XY (b τ : ℕ) (M : Fin b × Fin b → Bool) (i j : Fin b) :
    hardW b τ M (vtx b .X i) (vtx b .Y j) = if M (i, j) then 0 else (τ : ℚ) := by
  simp only [hardW, vtx_X_ne .Y (Or.inl rfl) i j, ↓reduceIte, blk_vtx, idx_vtx]
  rfl

private lemma mem_nbrs_XA {b τ : ℕ} (M : Fin b × Fin b → Bool) (i j : Fin b) :
    vtx b .A j ∈ (hardGraph b τ M).nbrs (vtx b .X i) ↔ M (i, j) = true := by
  simp only [WGraph.nbrs, mem_filter, mem_univ, true_and]
  change 0 < hardW b τ M _ _ ↔ _
  rw [hardW_XA]
  cases M (i, j) <;> simp

/-- **The ordered adjacency array reading determines `M`**: `M (i, j)` is whether `A_j` is a
neighbour of `X_i`, which the sorted table records. -/
theorem eq_of_orderedRead {b τ : ℕ} {code : ℚ → C} {M M' : Fin b × Fin b → Bool}
    (h : orderedRead code (hardGraph b τ M) = orderedRead code (hardGraph b τ M')) : M = M' := by
  have hs := sortedTable_eq_of_orderedRead h
  funext ⟨i, j⟩
  have h1 := mem_nbrs_XA (τ := τ) M i j
  have h2 := mem_nbrs_XA (τ := τ) M' i j
  rw [nbrs_eq_of_sortedTable hs] at h1
  exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

private lemma eq_of_matrixRead {b τ : ℕ} {code : ℚ → C} (hcode : code 0 ≠ code τ)
    {M M' : Fin b × Fin b → Bool}
    (h : matrixRead code (hardGraph b τ M) = matrixRead code (hardGraph b τ M')) : M = M' := by
  funext ⟨i, j⟩
  have hne : ¬ (s(vtx b .X i, vtx b .Y j)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact vtx_X_ne .Y (Or.inl rfl) i j
  have h1 := congrFun h ⟨_, hne⟩
  simp only [matrixRead, WGraph.wPair_mk] at h1
  change code (hardW b τ M _ _) = code (hardW b τ M' _ _) at h1
  rw [hardW_XY, hardW_XY] at h1
  cases hM : M (i, j) <;> cases hM' : M' (i, j) <;> simp only [hM, hM'] at h1 ⊢
  · exact absurd h1.symm hcode
  · exact absurd h1 hcode

/-! ## Theorem 29: ordered adjacency arrays -/

variable {n τ : ℕ}

/-- **The hard family of Theorem 29** [AL]: for `1 ≤ τ < n`, the graphs `G_M` with block size
`b = blockSize n` have `7b` vertices, between `7n` and `7n + 21`, at least `6n²` edges, and every
weight is `0`, `1` or `τ`. -/
theorem theorem_29_family (hτ : 1 ≤ τ) (hτn : τ < n) :
    7 * n ≤ 7 * blockSize n ∧ 7 * blockSize n < 7 * n + 28 ∧
      (∀ M, 6 * n ^ 2 ≤ (hardGraph (blockSize n) τ M).edges.card) ∧
      ∀ M u v, hardW (blockSize n) τ M u v = 0 ∨ hardW (blockSize n) τ M u v = 1 ∨
        hardW (blockSize n) τ M u v = τ := by
  obtain ⟨h1, h2, h3⟩ := blockSize_spec n
  refine ⟨by omega, by omega, fun M => ?_, fun M u v => hardW_mem _ _ M u v⟩
  rw [card_edges_hardGraph hτ (dvd_trans (by norm_num) h3) M]
  set b := blockSize n
  have hc : 2 * (3 * b).choose 2 = 3 * b * (3 * b - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have h4 : 3 * b * (2 * b) ≤ 3 * b * (3 * b - 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : n ^ 2 ≤ b * b := by rw [sq]; exact Nat.mul_le_mul h1 h1
  calc 6 * n ^ 2 ≤ 6 * (b * b) := by omega
    _ = 3 * b * (2 * b) := by ring
    _ ≤ 3 * b * (3 * b - 1) := h4
    _ = 2 * (3 * b).choose 2 := hc.symm
    _ ≤ _ := by omega

/-- **Theorem 29, part 1** [AL]: for `1 ≤ τ < n`, computing the minimum cut value of the hard
graphs `G_M` (`|M| = bτ/4 ± 1`) with error at most `1/3` in the ordered adjacency array model
takes `n√(nτ)/250` queries. -/
theorem theorem_29_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (value_lower_of_isLocal
    (enc := fun M => orderedRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega)
    (isLocal_orderedRead (by omega) hτ code) A q hA)

/-- **Theorem 29, part 2** [AL]: for `1 ≤ τ < n`, returning a minimum-cut shore (either
orientation) of the hard graphs with error at most `1/3` in the ordered adjacency array model
takes `n√(nτ)/250` queries. -/
theorem theorem_29_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (shore_lower_of_isLocal
    (enc := fun M => orderedRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega)
    (isLocal_orderedRead (by omega) hτ code) A q hA)

/-- **Theorem 29, part 3** [AL]: for `1 ≤ τ < n`, `α ≥ 1` and `nτ ≥ 16α`, listing the edges of
an `α`-approximate minimum cut of the hard graphs (`|M| = ⌊bτ/(4α)⌋ − 1`) with error at most
`1/3` in the ordered adjacency array model takes `n√(nτ/α)/1000` queries. -/
theorem theorem_29_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α) (hαn : 16 * α ≤ n * τ)
    (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => orderedRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  have hnb : (n : ℝ) * τ ≤ blockSize n * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg τ)
  exact (edges_mono (by linarith) h1).trans (edges_lower_of_isLocal
    (enc := fun M => orderedRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega) hα
    (hαn.trans hnb) (isLocal_orderedRead (by omega) hτ code) A q hA)

/-- **Theorem 29, part 1, query complexity**: `Q_{1/3} ≥ n√(nτ)/250` for the minimum cut value of
the hard graphs in the ordered adjacency array model. -/
theorem theorem_29_value_qQuery (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C) :
    (n : ℝ) * √(n * τ) / 250 ≤
      boundedErrorQQueryOn
        (fun M : CountPromise (blockSize n) τ => orderedRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) := by
  refine le_qQueryOn_real (queryCounts_nonempty (fun M M' h => ?_) (by norm_num))
    fun q W _ _ A hA => theorem_29_value hτ hτn code A q hA
  rw [Subtype.ext (eq_of_orderedRead h)]

/-! ## Corollary 31: adjacency arrays -/

/-- **Corollary 31, part 1, adjacency arrays** [AL]: computing the minimum cut value of the hard
graphs for every valid neighbour table takes `n√(nτ)/250` queries. -/
theorem corollary_31_array_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C) ℚ W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      ComputesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  exact theorem_29_value hτ hτn code A q (hA _ fun M => (isSortedTable_sortedTable _).1)

/-- **Corollary 31, part 2, adjacency arrays** [AL]: returning a minimum-cut shore of the hard
graphs for every valid neighbour table takes `n√(nτ)/250` queries. -/
theorem corollary_31_array_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : ∀ nb : CountPromise (blockSize n) τ → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  exact theorem_29_shore hτ hτn code A q (hA _ fun M => (isSortedTable_sortedTable _).1)

/-- **Corollary 31, part 3, adjacency arrays** [AL]: for `α ≥ 1` and `nτ ≥ 16α`, listing the
edges of an `α`-approximate minimum cut of the hard graphs for every valid neighbour table takes
`n√(nτ/α)/1000` queries. -/
theorem corollary_31_array_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (ArrayQuery (7 * blockSize n)) (ArrayAnswer (7 * blockSize n) C)
      (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : ∀ nb : ApproxPromise (blockSize n) τ α → NbrTable (7 * blockSize n),
      (∀ M, IsNbrTable (hardGraph (blockSize n) τ M.1) (nb M)) →
      SolvesWithErrorOn A q (fun M => arrayRead code (hardGraph (blockSize n) τ M.1) (nb M))
        (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  exact theorem_29_edges hτ hτn hα hαn code A q (hA _ fun M => (isSortedTable_sortedTable _).1)

/-! ## The adjacency matrix -/

/-- **The value in the adjacency matrix model**: computing the minimum cut value of the hard
graphs takes `n√(nτ)/250` queries, without the `log n` of Corollary 31 (the paper's Theorem 3
states this log-free order for the value). -/
theorem matrix_value_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (value_lower_of_isLocal
    (enc := fun M => matrixRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega)
    (isLocal_matrixRead (by omega) code) A q hA)

/-- **A shore in the adjacency matrix model**: returning a minimum-cut shore of the hard graphs
takes `n√(nτ)/250` queries. -/
theorem matrix_shore_lower (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / 250 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  exact (value_mono h1).trans (shore_lower_of_isLocal
    (enc := fun M => matrixRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega)
    (isLocal_matrixRead (by omega) code) A q hA)

/-- **Approximate cut edges in the adjacency matrix model**: for `α ≥ 1` and `nτ ≥ 16α`, listing
the edges of an `α`-approximate minimum cut of the hard graphs takes `n√(nτ/α)/1000` queries. -/
theorem matrix_edges_lower (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / 1000 ≤ q := by
  obtain ⟨h1, -, h3⟩ := blockSize_spec n
  have hnb : (n : ℝ) * τ ≤ blockSize n * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg τ)
  exact (edges_mono (by linarith) h1).trans (edges_lower_of_isLocal
    (enc := fun M => matrixRead code (hardGraph (blockSize n) τ M)) h3 hτ (by omega) hα
    (hαn.trans hnb) (isLocal_matrixRead (by omega) code) A q hA)

/-- **The value in the adjacency matrix model, query complexity**: `Q_{1/3} ≥ n√(nτ)/250` when
the code tells weight `0` from weight `τ`. -/
theorem matrix_value_qQuery (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (hcode : code 0 ≠ code τ) :
    (n : ℝ) * √(n * τ) / 250 ≤
      boundedErrorQQueryOn
        (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
        (fun M => minCut (hardGraph (blockSize n) τ M.1)) := by
  refine le_qQueryOn_real (queryCounts_nonempty (fun M M' h => ?_) (by norm_num))
    fun q W _ _ A hA => matrix_value_lower hτ hτn code A q hA
  rw [Subtype.ext (eq_of_matrixRead hcode h)]

/-- **Corollary 31, part 1, adjacency matrix, explicit** [AL]: `n√(nτ)/(250 L(n))` queries, with
`L(n) = 1 + ln(n + 1)`, which gives the paper's `Ω(n^{3/2}√τ / log n)` (the constant and `L` are
this formalization's); implied by `matrix_value_lower`. -/
theorem corollary_31_matrix_value (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C ℚ W) (q : ℕ)
    (hA : ComputesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M => minCut (hardGraph (blockSize n) τ M.1)) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q := by
  refine le_trans ?_ (matrix_value_lower hτ hτn code A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

/-- **Corollary 31, part 2, adjacency matrix, explicit** [AL]: `n√(nτ)/(250 L(n))` queries, which
gives the paper's `Ω(n^{3/2}√τ / log n)`; implied by `matrix_shore_lower`. -/
theorem corollary_31_matrix_shore (hτ : 1 ≤ τ) (hτn : τ < n) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Fin (7 * blockSize n))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : CountPromise (blockSize n) τ => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M S => IsMinShore (hardGraph (blockSize n) τ M.1) S) (1 / 3)) :
    (n : ℝ) * √(n * τ) / (250 * (1 + Real.log (n + 1))) ≤ q := by
  refine le_trans ?_ (matrix_shore_lower hτ hτn code A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

/-- **Corollary 31, part 3, adjacency matrix, explicit** [AL]: `n√(nτ/α)/(1000 L(n))` queries for
every `α ≥ 1` with `16α ≤ nτ`, which gives the paper's `Ω(n^{3/2}√τ / log n)` for each constant
`α > 1`; implied by `matrix_edges_lower`. -/
theorem corollary_31_matrix_edges (hτ : 1 ≤ τ) (hτn : τ < n) {α : ℝ} (hα : 1 ≤ α)
    (hαn : 16 * α ≤ n * τ) (code : ℚ → C)
    (A : QAlg (Pair (7 * blockSize n)) C (Finset (Sym2 (Fin (7 * blockSize n)))) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q
      (fun M : ApproxPromise (blockSize n) τ α => matrixRead code (hardGraph (blockSize n) τ M.1))
      (fun M E => IsApproxCutEdges (hardGraph (blockSize n) τ M.1) α E) (1 / 3)) :
    (n : ℝ) * √(n * τ / α) / (1000 * (1 + Real.log (n + 1))) ≤ q := by
  refine le_trans ?_ (matrix_edges_lower hτ hτn hα hαn code A q hA)
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

end QuantumQueryProblems.MinimumCut.Lower
