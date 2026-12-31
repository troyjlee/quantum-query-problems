import QuantumQueryProblems.FourCycle.Subgraph.Powers

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the generator against an ordered product of differences

Milestone S7 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 6, "S7. Forests and
smoothing for degree `d`"), second part: the **first bound of (13)** of the notes
(`subgraph-interpolation.tex`, p. 7, "Differences after averaging") for an arbitrary conditioned
Bernoulli law `μ : CondBern ι` and arbitrary weights, by the ordered expansion of the notes, with
explicit constants and tail.

**Notation** (as in `Subgraph.TwoSlot`). `Dᵢ = μ.dist.condDiff i`, `Xᵢ = xOp`, `Zᵢ = zOp`;
`B = varOp w = ∑ᵢ wᵢ Dᵢ`; `Aᵢ = [B, Dᵢ] = B Dᵢ − Dᵢ B`; for a list `L = [ℓ₁, …, ℓₛ]` of slots,
`D_L = ordProd D L = D_{ℓ₁} ⋯ D_{ℓₛ}` (`D_{ℓₛ}` acts first; the notes' `𝒟_A` for
`A = (ℓₛ, …, ℓ₁)` listed earliest first). `p = μ.p`, `W = wmax`; `‖h‖² = jNormSq h`,
`‖h‖∞² = μ.dist.infNormSq h`. The hypotheses are Q1's `InteractionBound μ w W G b d` (for (7) in
the form of CGZ (4.29), Decision S-D6) and S3's degree event `DegreeBound μ w W G' b' Λ` (for
(6)), with `a = 2Λ + 2pW` the energy coefficient of (6), and weights `wⱼ ≤ 2` (for
`‖[Xⱼ, Aᵢ]‖ ≤ 4p`).

## Main results

* **Sublist sums.** `levSum φ L t = ∑_{J ⊑ L, |J| = t} φ(J)` over the ordered sublists of `L`
  (`List.sublists`, which keep the order of `L`), with `levSum_succ_cons` (a sublist of `a :: L`
  omits `a` or starts with it) and `levSum_length` (the only sublist of full length is `L`);
  `sum_sublists_append_le` (`∑_{J ⊑ P} φ(J ++ X) ≤ ∑_{J' ⊑ P ++ Y} φ(J')` for `X ⊑ Y` and
  `φ ≥ 0`); `sq_sum_map_le` (Cauchy–Schwarz for a list sum); `sq_wA_le`
  (`W_L(g)² ≤ 2^{|L|} ∑_{J ⊑ L} p^{|L|−|J|} ‖D_J g‖²`).
* **Moving the differences through one `Aᵢ`** (`sqrt_jNormSq_ordProd_varOp_comm_le`), for a list
  `P` of distinct slots avoiding `i`: with `c₁ = (1+p)(pd)²`, `c₂ = (1+p)p²d·a` and
  `τ = mixTail p W b' b d`,
  `‖D_P Aᵢ g‖ ≤ √c₁ W^X_P(Dᵢ g) + (√c₂ + 4|P|√p) W^X_P(g) + √τ 2^{|P|} ‖g‖∞`. This is the notes'
  argument: expand `D_P` in `X` and `Z` with the `X`'s on the right, move each `Xⱼ` through `Aᵢ`,
  `Xⱼ Aᵢ = Aᵢ Xⱼ + [Xⱼ, Aᵢ]` with `‖[Xⱼ, Aᵢ]‖ ≤ 4p` (`Quadratic.jNormSq_xOp_comm_varOp_comm_le`)
  and `[Xⱼ, Aᵢ]` commuting with every `Xₖ`, `k ≠ i, j` (`commute_xOp_xOp_comm`), and pay for `Aᵢ`
  acting on `X_{P'} g` by (7) (`jNormSq_varOp_comm_condDiff_le_of_degreeBound`, `Xⱼ` commuting
  with `Dᵢ`). Each left `Z` costs `√p`.
* **One split** (`jNormSq_split_le`): for `L = P ++ i :: Q` of distinct slots, `s = |L|`,
  `‖D_P Aᵢ D_Q h‖² ≤ 3·8ˢ (c₁ ‖D_L h‖² + mixConst a s · properSum μ L h) + 3·4ˢ τ ‖h‖∞²`, where
  `properSum μ L h = ∑_{J ⊑ L, |J| < s} p^{s−|J|} ‖D_J h‖²` and `mixConst a s = 1 + 2a + 32 s²`.
  The reverse expansion (`wAX_le_wA`) returns the ordered sublists `J ++ i :: Q` and `J ++ Q`
  (`J ⊑ P`) of `L`, every one in the order of `L` and with the factor `p^{(s−|J'|)/2}`.
* **The first bound of (13)** (`jNormSq_varOp_comm_ordProd_le`): for a list `L` of `s` distinct
  slots, `[B, D_L] = ∑ D_P Aᵢ D_Q` over the splits `L = P ++ i :: Q`, so
  `‖[B, D_L] h‖² ≤ 3 s² 8ˢ (c₁ ‖D_L h‖² + mixConst a s · properSum μ L h) + 3 s² 4ˢ τ ‖h‖∞²`.
  The notes' form is `‖[B, 𝒟_A] h‖ ≲ √D ∑_{J ⊊ A} p^{(s−|J|)/2} ‖𝒟_J h‖`; squared by
  Cauchy–Schwarz it is `≲ D · properSum`, and `mixConst a s = O(D)`. The term
  `c₁ ‖D_L h‖²` (`J = L`, coefficient `O((pd)²)` with `pd ≤ 2/5`) is the extra term of gap g of
  the plan: it comes from the first term of CGZ (4.29), which the notes' pivotal-edge proof of
  (7) avoids; in (14) and (15) it carries the factor `R⁻²` and is absorbed on the left
  (`Subgraph.SmoothingD`).

## Proofs

The expansions are inductions on the list, as in `Subgraph.TwoSlot`: `D_{j :: P} Aᵢ g =
D_P Aᵢ (Xⱼ g) + D_P [Xⱼ, Aᵢ] g + Zⱼ D_P Aᵢ g` (`Xⱼ` commutes with `D_P` for `j ∉ P`), and
`‖D_P [Xⱼ, Aᵢ] g‖ ≤ W^X_P([Xⱼ, Aᵢ] g) ≤ 4p W^X_P(g)`. For the splits, `[B, D_{i :: Q}] =
Aᵢ D_Q + Dᵢ [B, D_Q]`, and each split is bounded by the same quantity (its sublists are sublists
of `L`), whence the factor `s²` (`s` splits, then Cauchy–Schwarz).
-/

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Quadratic (energy InteractionBound xOp zOp commute_xOp_condDiff
  xOp_comm_varOp_comm jNormSq_xOp_comm_varOp_comm_le)
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-! ## Sums over sublists -/

section Sublists

variable {κ : Type*}

/-- The sum over the sublists of `a :: L` (a public copy of the private helper of
`Subgraph.TwoSlot`): a sublist omits `a` or starts with it. -/
theorem sum_sublists_cons_eq (φ : List κ → ℝ) (a : κ) (L : List κ) :
    ((a :: L).sublists.map φ).sum
      = (L.sublists.map φ).sum + (L.sublists.map fun J => φ (a :: J)).sum := by
  rw [((List.sublists_perm_sublists' (a :: L)).map φ).sum_eq, List.sublists'_cons,
    List.map_append, List.sum_append, List.map_map,
    ((List.sublists_perm_sublists' L).map φ).sum_eq,
    ((List.sublists_perm_sublists' L).map (fun J => φ (a :: J))).sum_eq]
  rfl

theorem sum_map_nonneg {l : List κ} {φ : κ → ℝ} (hφ : ∀ x ∈ l, 0 ≤ φ x) :
    0 ≤ (l.map φ).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hφ x hx

/-- **Embedding a family of sublists**: for `φ ≥ 0` and a sublist `X` of `Y`,
`∑_{J ⊑ P} φ(J ++ X) ≤ ∑_{J' ⊑ P ++ Y} φ(J')`. -/
theorem sum_sublists_append_le (φ : List κ → ℝ) (hφ : ∀ J, 0 ≤ φ J) (P : List κ)
    {X Y : List κ} (hXY : X ∈ Y.sublists) :
    (P.sublists.map fun J => φ (J ++ X)).sum ≤ ((P ++ Y).sublists.map φ).sum := by
  induction P generalizing φ with
  | nil =>
    simp only [List.sublists_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.nil_append, add_zero]
    exact List.single_le_sum (fun x hx => by
      obtain ⟨J, _, rfl⟩ := List.mem_map.1 hx
      exact hφ J) _ (List.mem_map_of_mem hXY)
  | cons a P ih =>
    rw [sum_sublists_cons_eq (fun J => φ (J ++ X)), List.cons_append, sum_sublists_cons_eq]
    have h1 := ih φ hφ
    have h2 := ih (fun J => φ (a :: J)) fun J => hφ _
    simp only [List.cons_append] at h2 ⊢
    linarith

/-- **Cauchy–Schwarz for a list sum**: `(∑ₓ f x)² ≤ |l| ∑ₓ f x²`. -/
theorem sq_sum_map_le (l : List κ) (f : κ → ℝ) :
    (l.map f).sum ^ 2 ≤ l.length * (l.map fun x => f x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hQ : 0 ≤ (l.map fun x => f x ^ 2).sum := sum_map_nonneg fun x _ => sq_nonneg _
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · have : l = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp
    · have hn : (1 : ℝ) ≤ l.length := by exact_mod_cast hpos
      push_cast
      set S := (l.map f).sum
      set Q := (l.map fun x => f x ^ 2).sum
      set n : ℝ := (l.length : ℝ)
      have h1 : 2 * n * f a * S ≤ n ^ 2 * f a ^ 2 + S ^ 2 := by nlinarith [sq_nonneg (n * f a - S)]
      have h2 : n * (2 * f a * S + S ^ 2) ≤ n * (n * f a ^ 2 + (n + 1) * Q) := by nlinarith
      have h3 : 2 * f a * S + S ^ 2 ≤ n * f a ^ 2 + (n + 1) * Q :=
        le_of_mul_le_mul_left h2 (by linarith)
      nlinarith

/-- **The level sum** `∑_{J ⊑ L, |J| = t} φ(J)` over the ordered sublists of `L` of length `t`
(as choices of positions in `L`). -/
noncomputable def levSum (φ : List κ → ℝ) (L : List κ) (t : ℕ) : ℝ :=
  (L.sublists.map fun J => if J.length = t then φ J else 0).sum

theorem levSum_nil (φ : List κ → ℝ) (t : ℕ) :
    levSum φ [] t = if t = 0 then φ [] else 0 := by
  unfold levSum
  simp [eq_comm]

/-- A sublist of `a :: L` of length `t + 1` omits `a` or is `a` followed by a sublist of
length `t`. -/
theorem levSum_succ_cons (φ : List κ → ℝ) (a : κ) (L : List κ) (t : ℕ) :
    levSum φ (a :: L) (t + 1) = levSum φ L (t + 1) + levSum (fun J => φ (a :: J)) L t := by
  unfold levSum
  rw [sum_sublists_cons_eq]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  simp only [List.length_cons, Nat.add_right_cancel_iff]

theorem levSum_zero_cons (φ : List κ → ℝ) (a : κ) (L : List κ) :
    levSum φ (a :: L) 0 = levSum φ L 0 := by
  unfold levSum
  rw [sum_sublists_cons_eq]
  have : (L.sublists.map fun J => if (a :: J).length = 0 then φ (a :: J) else 0)
      = L.sublists.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun J _ => by simp
  rw [this, List.map_const', List.sum_replicate, smul_zero, add_zero]

theorem levSum_nonneg {φ : List κ → ℝ} (hφ : ∀ J, 0 ≤ φ J) (L : List κ) (t : ℕ) :
    0 ≤ levSum φ L t :=
  sum_map_nonneg fun J _ => by split_ifs <;> simp [hφ J]

/-- Level sums are monotone in the function on the sublists of the level. -/
theorem levSum_mono {φ ψ : List κ → ℝ} {L : List κ} {t : ℕ}
    (h : ∀ J ∈ L.sublists, J.length = t → φ J ≤ ψ J) : levSum φ L t ≤ levSum ψ L t := by
  unfold levSum
  refine List.sum_le_sum fun J hJ => ?_
  split_ifs with hJt
  · exact h J hJ hJt
  · exact le_rfl

theorem levSum_add (φ ψ : List κ → ℝ) (L : List κ) (t : ℕ) :
    levSum (fun J => φ J + ψ J) L t = levSum φ L t + levSum ψ L t := by
  unfold levSum
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  split_ifs <;> simp

theorem levSum_const_mul (c : ℝ) (φ : List κ → ℝ) (L : List κ) (t : ℕ) :
    levSum (fun J => c * φ J) L t = c * levSum φ L t := by
  unfold levSum
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  split_ifs <;> simp

/-- No sublist is longer than the list. -/
theorem levSum_eq_zero_of_lt (φ : List κ → ℝ) {L : List κ} {t : ℕ} (ht : L.length < t) :
    levSum φ L t = 0 := by
  unfold levSum
  have : (L.sublists.map fun J => if J.length = t then φ J else 0)
      = L.sublists.map fun _ => (0 : ℝ) :=
    List.map_congr_left fun J hJ => by
      have := (List.mem_sublists.1 hJ).length_le
      rw [ite_eq_right (by omega)]
  rw [this, List.map_const', List.sum_replicate, smul_zero]

/-- **The full level**: the only sublist of `L` of length `|L|` is `L`. -/
theorem levSum_length (φ : List κ → ℝ) (L : List κ) : levSum φ L L.length = φ L := by
  induction L generalizing φ with
  | nil => simp [levSum_nil]
  | cons a L ih =>
    rw [List.length_cons, levSum_succ_cons, levSum_eq_zero_of_lt _ (by omega), zero_add,
      ih (fun J => φ (a :: J))]

/-- Interchanging a list sum and a finite sum. -/
theorem sum_map_finset_sum {β : Type*} (l : List κ) (s : Finset β) (g : β → κ → ℝ) :
    (l.map fun J => ∑ t ∈ s, g t J).sum = ∑ t ∈ s, (l.map (g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- **Grouping a sum over the short sublists by length**:
`∑_{J ⊑ L, |J| < s} c_{|J|} φ(J) = ∑_{t < s} c_t levSum φ L t`. -/
theorem sum_sublists_ite_lt_eq (c : ℕ → ℝ) (φ : List κ → ℝ) (L : List κ) (s : ℕ) :
    (L.sublists.map fun J => if J.length < s then c J.length * φ J else 0).sum
      = ∑ t ∈ Finset.range s, c t * levSum φ L t := by
  have e : ∀ J : List κ, (if J.length < s then c J.length * φ J else 0)
      = ∑ t ∈ Finset.range s, (if J.length = t then c t * φ J else 0) := by
    intro J
    rw [Finset.sum_ite_eq]
    by_cases hJ : J.length < s
    · rw [ite_eq_left hJ, ite_eq_left (Finset.mem_range.2 hJ)]
    · rw [ite_eq_right hJ, ite_eq_right (fun h => hJ (Finset.mem_range.1 h))]
  rw [List.map_congr_left fun J _ => e J, sum_map_finset_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← levSum_const_mul]
  unfold levSum
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  split_ifs <;> simp_all

end Sublists

/-! ## Helpers on the bit operators -/

section Bits

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `‖Xⱼ g‖∞ ≤ ‖g‖∞`: `Xⱼ` multiplies each workspace vector by `0` or `1`. -/
theorem infNormSq_xOp_mul_le (ρ : FinDist (ι → Bool)) (j : ι) (g : JVec ρ.Supp A) :
    ρ.infNormSq (xOp ρ j * g) ≤ ρ.infNormSq g := by
  classical
  refine ρ.infNormSq_le fun x => ?_
  have e : xOp ρ j * g
      = Matrix.diagonal (fun x : ρ.Supp => if x.1 j then (1 : ℂ) else 0) * g := rfl
  rw [e, FinDist.wvec_diagonal_mul, qNormSq_smul]
  refine le_trans ?_ (ρ.qNormSq_wvec_le_infNormSq g x)
  split_ifs
  · simp
  · simp [qNormSq_nonneg (ρ.wvec g x)]

/-- `‖D_L h‖∞² ≤ 4^{|L|} ‖h‖∞²`. -/
theorem infNormSq_ordProd_condDiff_mul_le (ρ : FinDist (ι → Bool)) (L : List ι)
    (h : JVec ρ.Supp A) :
    ρ.infNormSq (ordProd ρ.condDiff L * h) ≤ 4 ^ L.length * ρ.infNormSq h := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [ordProd_cons, Matrix.mul_assoc, List.length_cons, pow_succ]
    calc ρ.infNormSq (ρ.condDiff i * (ordProd ρ.condDiff L * h))
        ≤ 4 * ρ.infNormSq (ordProd ρ.condDiff L * h) := ρ.infNormSq_condDiff_mul_le i _
      _ ≤ 4 * (4 ^ L.length * ρ.infNormSq h) := by gcongr
      _ = 4 ^ L.length * 4 * ρ.infNormSq h := by ring

/-- `‖D_L h‖² ≤ ‖h‖²`: each `Dᵢ` is an orthogonal projection. -/
theorem jNormSq_ordProd_condDiff_mul_le (ρ : FinDist (ι → Bool)) (L : List ι)
    (h : JVec ρ.Supp A) : jNormSq (ordProd ρ.condDiff L * h) ≤ jNormSq h := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [ordProd_cons, Matrix.mul_assoc]
    exact (ρ.jNormSq_condDiff_mul_le i _).trans ih

/-- The `X` form of `W_L` along `i :: L`: `W^X_{i :: L}(g) = √p W^X_L(g) + W^X_L(Xᵢ g)`. -/
theorem wAX_cons (μ : CondBern ι) (i : ι) (L : List ι) (g : JVec μ.dist.Supp A) :
    wAX μ (i :: L) g = √μ.p * wAX μ L g + wAX μ L (xOp μ.dist i * g) := by
  unfold wAX
  rw [sublistNorm_cons]
  refine congrArg (√μ.p * sublistNorm (√μ.p) (xOp μ.dist) L g + ·) ?_
  unfold sublistNorm
  refine congrArg List.sum (List.map_congr_left fun J _ => ?_)
  rw [← Matrix.mul_assoc, (commute_ordProd fun j _ => commute_xOp_xOp μ.dist i j).eq,
    Matrix.mul_assoc]

theorem wAX_nonneg (μ : CondBern ι) (L : List ι) (g : JVec μ.dist.Supp A) : 0 ≤ wAX μ L g :=
  sublistNorm_nonneg (Real.sqrt_nonneg _) _ _ _

theorem wA_nonneg (μ : CondBern ι) (L : List ι) (g : JVec μ.dist.Supp A) : 0 ≤ wA μ L g :=
  sublistNorm_nonneg (Real.sqrt_nonneg _) _ _ _

/-- **`W_L(g)` squared**: `W_L(g)² ≤ 2^{|L|} ∑_{J ⊑ L} p^{|L|−|J|} ‖D_J g‖²` (Cauchy–Schwarz over
the `2^{|L|}` sublists). -/
theorem sq_wA_le (μ : CondBern ι) (L : List ι) (g : JVec μ.dist.Supp A) :
    wA μ L g ^ 2 ≤ 2 ^ L.length * (L.sublists.map fun J =>
      μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * g)).sum := by
  unfold wA sublistNorm
  refine (sq_sum_map_le _ _).trans ?_
  rw [List.length_sublists]
  push_cast
  refine le_of_eq (congrArg _ (congrArg List.sum (List.map_congr_left fun J _ => ?_)))
  rw [mul_pow, ← pow_mul, mul_comm (L.length - J.length) 2, pow_mul,
    Real.sq_sqrt μ.p_pos.le, Real.sq_sqrt (jNormSq_nonneg _)]

end Bits

/-! ## Moving differences through one `Aᵢ` -/

section Moving

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b b' d Λ : ℝ}

/-- **The coefficient of the proper sublists in (13)**: `1 + 2a + 32 s²`, with `a` the energy
coefficient of (6). It bounds `(1+p)(pd)² + (√((1+p) pd a) + 4s)²` when `pd ≤ 2/5`
(`InteractionBound`); it is the square of the notes' `√D` up to constants. -/
noncomputable def mixConst (a : ℝ) (s : ℕ) : ℝ := 1 + 2 * a + 32 * (s : ℝ) ^ 2

/-- **The tail of (7)** in the form of CGZ (4.29) with the energy bounded by (6):
`(1+p) p² d · 2W b' + 16 p² W² b` (`jNormSq_varOp_comm_condDiff_le_of_degreeBound`). -/
noncomputable def mixTail (p wmax b' b d : ℝ) : ℝ :=
  (1 + p) * p ^ 2 * d * (2 * wmax * b') + 16 * p ^ 2 * wmax ^ 2 * b

theorem mixTail_nonneg (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) : 0 ≤ mixTail μ.p wmax b' b d := by
  have := μ.p_pos; have := hI.d_nonneg; have := hD.wmax_nonneg; have := hD.b_nonneg
  have := hI.b_nonneg
  unfold mixTail; positivity

/-- `[Xⱼ, Aᵢ]` commutes with `Xₖ` for `k ≠ i, j`. -/
theorem commute_xOp_xOp_comm (w : ι → ℝ) {i j k : ι} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    Commute (xOp μ.dist k)
      (xOp μ.dist j * (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        - (μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * xOp μ.dist j) := by
  rw [xOp_comm_varOp_comm w hij]
  refine Commute.smul_right ?_ _
  have h1 : Commute (xOp μ.dist k) (xOp μ.dist j) := commute_xOp_xOp _ k j
  have h2 : Commute (xOp μ.dist k) (μ.diffComm j i) := by
    unfold CondBern.diffComm
    have a := commute_xOp_condDiff μ.dist hkj
    have b := commute_xOp_condDiff μ.dist hki
    exact (a.mul_right b).sub_right (b.mul_right a)
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

private lemma jNormSq_zero_mixed {X : Type} [Fintype X] :
    jNormSq (0 : JVec X A) = 0 := by
  simp [jNormSq, qNormSq_def]

/-- `(2ⁿ)² = 4ⁿ`. -/
private lemma two_pow_sq (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- `√(x + y + z) ≤ √x + √y + √z` for `x, y, z ≥ 0`. -/
private lemma sqrt_add_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(x + y + z) ≤ √x + √y + √z := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz, Real.sqrt_nonneg x,
    Real.sqrt_nonneg y, Real.sqrt_nonneg z, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y),
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg z),
    mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z)]

/-- `√(ab) = √a √b` for `a, b ≥ 0`, in the order used below. -/
private lemma sqrt_mul_eq {x y : ℝ} (hx : 0 ≤ x) : √(x * y) = √x * √y := Real.sqrt_mul hx y

/-- **(7) unsquared**: `‖Aᵢ g‖ ≤ √c₁ ‖Dᵢ g‖ + √c₂ ‖g‖ + √τ ‖g‖∞`, with `c₁ = (1+p)(pd)²`,
`c₂ = (1+p) p² d (2Λ + 2pW)` and `τ = mixTail`. -/
theorem sqrt_jNormSq_varOp_comm_condDiff_le (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (i : ι) (g : JVec μ.dist.Supp A) :
    √(jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g))
      ≤ √((1 + μ.p) * (μ.p * d) ^ 2) * √(jNormSq (μ.dist.condDiff i * g))
        + √((1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax)) * √(jNormSq g)
        + √(mixTail μ.p wmax b' b d) * √(μ.dist.infNormSq g) := by
  have hp := μ.p_pos; have hd := hI.d_nonneg; have hΛ := hD.occ_nonneg
  have hW := hD.wmax_nonneg
  have h := jNormSq_varOp_comm_condDiff_le_of_degreeBound hI hD i g
  have hc1 : 0 ≤ (1 + μ.p) * (μ.p * d) ^ 2 := by positivity
  have hc2 : 0 ≤ (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) := by positivity
  have hτ := mixTail_nonneg hI hD
  have hx := jNormSq_nonneg (μ.dist.condDiff i * g)
  have hy := jNormSq_nonneg g
  have hz := μ.dist.infNormSq_nonneg g
  calc √(jNormSq ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
        * g))
      ≤ √((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (μ.dist.condDiff i * g)
          + (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) * jNormSq g
          + mixTail μ.p wmax b' b d * μ.dist.infNormSq g) := Real.sqrt_le_sqrt (by
        unfold mixTail; linarith)
    _ ≤ _ := by
        refine (sqrt_add_three_le (by positivity) (by positivity) (by positivity)).trans ?_
        rw [sqrt_mul_eq hc1, sqrt_mul_eq hc2, sqrt_mul_eq hτ]

/-- **Moving the differences through one `Aᵢ`** ([notes, p. 7]): for a list `P` of distinct
slots avoiding `i`,
`‖D_P Aᵢ g‖ ≤ √c₁ W^X_P(Dᵢ g) + (√c₂ + 4|P|√p) W^X_P(g) + √τ 2^{|P|} ‖g‖∞`. -/
theorem sqrt_jNormSq_ordProd_varOp_comm_le (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (hw2 : ∀ j, w j ≤ 2) {i : ι} {P : List ι}
    (hP : P.Nodup) (hiP : i ∉ P) (g : JVec μ.dist.Supp A) :
    √(jNormSq (ordProd μ.dist.condDiff P
        * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)))
      ≤ √((1 + μ.p) * (μ.p * d) ^ 2) * wAX μ P (μ.dist.condDiff i * g)
        + (√((1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax)) + 4 * P.length * √μ.p)
          * wAX μ P g
        + √(mixTail μ.p wmax b' b d) * 2 ^ P.length * √(μ.dist.infNormSq g) := by
  set Ai := μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w with hAi
  clear_value Ai
  set a1 := √((1 + μ.p) * (μ.p * d) ^ 2)
  set a2 := √((1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax))
  set t := √(mixTail μ.p wmax b' b d)
  have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
  have ha2 : 0 ≤ a2 := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ √μ.p := Real.sqrt_nonneg _
  have hs1 : √μ.p ≤ 1 := Real.sqrt_le_one.mpr (by linarith [μ.p_le_half])
  have hsp : √μ.p * √μ.p = μ.p := Real.mul_self_sqrt μ.p_pos.le
  induction P generalizing g with
  | nil =>
    simp only [ordProd_nil, Matrix.one_mul, wAX, sublistNorm_nil, List.length_nil,
      CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one]
    rw [hAi]
    exact sqrt_jNormSq_varOp_comm_condDiff_le hI hD i g
  | cons j P ih =>
    obtain ⟨hjP, hP'⟩ := List.nodup_cons.1 hP
    have hij : i ≠ j := fun h => hiP (h ▸ List.mem_cons_self)
    have hiP' : i ∉ P := fun h => hiP (List.mem_cons_of_mem j h)
    set M := xOp μ.dist j * Ai - Ai * xOp μ.dist j with hM
    clear_value M
    have hMcomm : ∀ k, k ≠ i → k ≠ j → Commute (xOp μ.dist k) M := fun k h1 h2 => by
      rw [hM, hAi]; exact commute_xOp_xOp_comm w hij h1 h2
    have hM16 : ∀ y : JVec μ.dist.Supp A, jNormSq (M * y) ≤ 16 * μ.p ^ 2 * jNormSq y :=
      fun y => by
        rw [hM, hAi]
        exact jNormSq_xOp_comm_varOp_comm_le (μ := μ) (w := w) hij (hI.weight_nonneg j) (hw2 j) y
    -- the decomposition `D_j D_P Aᵢ g = D_P Aᵢ (Xⱼ g) + D_P M g + Zⱼ D_P Aᵢ g`
    have hcX : Commute (xOp μ.dist j) (ordProd μ.dist.condDiff P) :=
      commute_ordProd fun k hk => commute_xOp_condDiff μ.dist fun h => hjP (h ▸ hk)
    have s1 : ordProd μ.dist.condDiff (j :: P) * (Ai * g)
        = xOp μ.dist j * (ordProd μ.dist.condDiff P * (Ai * g))
          + zOp μ.dist j * (ordProd μ.dist.condDiff P * (Ai * g)) := by
      rw [ordProd_cons, Matrix.mul_assoc, condDiff_mul_eq_xOp_add_zOp]
    have s2 : xOp μ.dist j * (ordProd μ.dist.condDiff P * (Ai * g))
        = ordProd μ.dist.condDiff P * (xOp μ.dist j * (Ai * g)) := by
      rw [← Matrix.mul_assoc, hcX.eq, Matrix.mul_assoc]
    have s3 : M * g = xOp μ.dist j * (Ai * g) - Ai * (xOp μ.dist j * g) := by
      rw [hM, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have s4 : xOp μ.dist j * (Ai * g) = Ai * (xOp μ.dist j * g) + M * g := by
      rw [s3]; abel
    have hsplit : ordProd μ.dist.condDiff (j :: P) * (Ai * g)
        = ordProd μ.dist.condDiff P * (Ai * (xOp μ.dist j * g))
          + ordProd μ.dist.condDiff P * (M * g)
          + zOp μ.dist j * (ordProd μ.dist.condDiff P * (Ai * g)) := by
      rw [s1, s2, s4, Matrix.mul_add]
    -- the three norms
    have hN1 := ih hP' hiP' (xOp μ.dist j * g)
    have hN3 := ih hP' hiP' g
    have hN3' := (sqrt_jNormSq_zOp_mul_le μ j (ordProd μ.dist.condDiff P * (Ai * g))).trans
      (mul_le_mul_of_nonneg_left hN3 hs0)
    have hN2 : √(jNormSq (ordProd μ.dist.condDiff P * (M * g))) ≤ 4 * μ.p * wAX μ P g := by
      refine (sqrt_jNormSq_ordProd_condDiff_le μ hP' (M * g)).trans ?_
      unfold wAX sublistNorm
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun T hT => ?_
      have hTP : ∀ k ∈ T, k ∈ P := fun k hk => (List.mem_sublists.1 hT).subset hk
      have hc : Commute (ordProd (xOp μ.dist) T) M :=
        (commute_ordProd (M := M) fun k hk =>
          (hMcomm k (fun h => hiP' (h ▸ hTP k hk)) (fun h => hjP (h ▸ hTP k hk))).symm).symm
      rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
      have hMy : √(jNormSq (M * (ordProd (xOp μ.dist) T * g)))
          ≤ 4 * μ.p * √(jNormSq (ordProd (xOp μ.dist) T * g)) := by
        have h16 := hM16 (ordProd (xOp μ.dist) T * g)
        calc √(jNormSq (M * (ordProd (xOp μ.dist) T * g)))
            ≤ √((4 * μ.p) ^ 2 * jNormSq (ordProd (xOp μ.dist) T * g)) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = 4 * μ.p * √(jNormSq (ordProd (xOp μ.dist) T * g)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [μ.p_pos])]
      have := mul_le_mul_of_nonneg_left hMy
        (pow_nonneg hs0 (P.length - T.length))
      linarith
    -- combine
    have hXD : xOp μ.dist j * (μ.dist.condDiff i * g)
        = μ.dist.condDiff i * (xOp μ.dist j * g) := by
      rw [← Matrix.mul_assoc, (commute_xOp_condDiff μ.dist hij.symm).eq, Matrix.mul_assoc]
    have hIX : √(μ.dist.infNormSq (xOp μ.dist j * g)) ≤ √(μ.dist.infNormSq g) :=
      Real.sqrt_le_sqrt (infNormSq_xOp_mul_le μ.dist j g)
    rw [hsplit, wAX_cons μ j P (μ.dist.condDiff i * g), wAX_cons μ j P g, hXD,
      List.length_cons]
    have hW2 := wAX_nonneg μ P (xOp μ.dist j * g)
    have t1 := sqrt_jNormSq_add_le
      (ordProd μ.dist.condDiff P * (Ai * (xOp μ.dist j * g))
        + ordProd μ.dist.condDiff P * (M * g))
      (zOp μ.dist j * (ordProd μ.dist.condDiff P * (Ai * g)))
    have t2 := sqrt_jNormSq_add_le (ordProd μ.dist.condDiff P * (Ai * (xOp μ.dist j * g)))
      (ordProd μ.dist.condDiff P * (M * g))
    have e1 : 4 * μ.p * wAX μ P g = 4 * √μ.p * (√μ.p * wAX μ P g) := by
      linear_combination (-4 * wAX μ P g) * hsp
    have k1 : t * 2 ^ P.length * √(μ.dist.infNormSq (xOp μ.dist j * g))
        ≤ t * 2 ^ P.length * √(μ.dist.infNormSq g) :=
      mul_le_mul_of_nonneg_left hIX (by positivity)
    have k2 : √μ.p * (t * 2 ^ P.length * √(μ.dist.infNormSq g))
        ≤ t * 2 ^ P.length * √(μ.dist.infNormSq g) := by
      have := mul_le_mul_of_nonneg_right hs1 (by positivity :
        (0 : ℝ) ≤ t * 2 ^ P.length * √(μ.dist.infNormSq g))
      linarith
    have k3 : 0 ≤ 4 * √μ.p * wAX μ P (xOp μ.dist j * g) := by positivity
    have e2 : t * 2 ^ (P.length + 1) * √(μ.dist.infNormSq g)
        = 2 * (t * 2 ^ P.length * √(μ.dist.infNormSq g)) := by ring
    rw [e2]
    push_cast
    linear_combination t1 + t2 + hN1 + hN2 + hN3' + k1 + k2 + k3 + e1

end Moving

/-! ## The first bound of (13) -/

section Thirteen

variable {μ : CondBern ι} {w : ι → ℝ} {wmax : ℝ} {G G' : (ι → Bool) → Prop} [DecidablePred G]
  [DecidablePred G'] {b b' d Λ : ℝ}

/-- The coefficient bound `(1+p)(pd)² + (√((1+p)(pd)a) + 4s)² ≤ 1 + 2a + 32s²` for `pd ≤ 2/5`,
`p ≤ 1/2`. -/
theorem mix_coeff_le {p d a : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hd : 0 ≤ d)
    (hpd : p * d ≤ 2 / 5) (ha : 0 ≤ a) (s : ℕ) :
    (1 + p) * (p * d) ^ 2 + (√((1 + p) * (p * d) * a) + 4 * s) ^ 2 ≤ mixConst a s := by
  have hx : 0 ≤ p * d := mul_nonneg hp.le hd
  set x := p * d
  have h1 : (1 + p) * x ^ 2 ≤ 1 := by
    have : x ^ 2 ≤ 4 / 25 := by nlinarith
    nlinarith
  have h2 : (1 + p) * x * a ≤ 3 / 5 * a := by
    have : (1 + p) * x ≤ 3 / 5 := by nlinarith
    nlinarith
  have hc : 0 ≤ (1 + p) * x * a := by positivity
  have h3 : (√((1 + p) * x * a) + 4 * s) ^ 2 ≤ 2 * ((1 + p) * x * a) + 32 * (s : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt hc, sq_nonneg (√((1 + p) * x * a) - 4 * s)]
  unfold mixConst
  linarith

/-- **The proper-sublist sum** `∑_{J ⊑ L, |J| < |L|} p^{|L|−|J|} ‖D_J h‖²`, over the ordered
sublists of `L` other than `L` itself: the square of the notes' `∑_{J ⊊ A} p^{(s−|J|)/2} ‖𝒟_J h‖`
up to the Cauchy–Schwarz factor. -/
noncomputable def properSum (μ : CondBern ι) (L : List ι) (h : JVec μ.dist.Supp A) : ℝ :=
  (L.sublists.map fun J => if J.length < L.length then
    μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h) else 0).sum

theorem properSum_nonneg (μ : CondBern ι) (L : List ι) (h : JVec μ.dist.Supp A) :
    0 ≤ properSum μ L h :=
  sum_map_nonneg fun J _ => by
    split_ifs
    · exact mul_nonneg (pow_nonneg μ.p_pos.le _) (jNormSq_nonneg _)
    · exact le_rfl

/-- The full weighted sublist sum is `‖D_L h‖²` plus the proper-sublist sum. -/
theorem sum_sublists_eq_add_properSum (μ : CondBern ι) (L : List ι) (h : JVec μ.dist.Supp A) :
    (L.sublists.map fun J =>
        μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h)).sum
      = jNormSq (ordProd μ.dist.condDiff L * h) + properSum μ L h := by
  have e : ∀ J ∈ L.sublists, μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h)
      = (if J.length = L.length then jNormSq (ordProd μ.dist.condDiff J * h) else 0)
        + (if J.length < L.length then
            μ.p ^ (L.length - J.length) * jNormSq (ordProd μ.dist.condDiff J * h) else 0) := by
    intro J hJ
    have hle := (List.mem_sublists.1 hJ).length_le
    by_cases hlt : J.length < L.length
    · rw [ite_eq_right (by omega), ite_eq_left hlt, zero_add]
    · have heq : J.length = L.length := by omega
      rw [ite_eq_left heq, ite_eq_right hlt, add_zero, heq, Nat.sub_self, pow_zero, one_mul]
  rw [List.map_congr_left e, List.sum_map_add, properSum]
  congr 1
  exact levSum_length (fun J => jNormSq (ordProd μ.dist.condDiff J * h)) L

/-- **One split** of the ordered expansion: for `L = P ++ i :: Q` of `s` distinct slots,
`‖D_P Aᵢ D_Q h‖² ≤ 3·8ˢ (c₁ ‖D_L h‖² + mixConst a s · properSum μ L h) + 3·4ˢ τ ‖h‖∞²`, with
`c₁ = (1+p)(pd)²`, `a = 2Λ + 2pW` and `τ = mixTail`. -/
theorem jNormSq_split_le (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (hw2 : ∀ j, w j ≤ 2) {P Q : List ι} {i : ι}
    (hL : (P ++ i :: Q).Nodup) (h : JVec μ.dist.Supp A) :
    jNormSq (ordProd μ.dist.condDiff P
        * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w)
          * (ordProd μ.dist.condDiff Q * h)))
      ≤ 3 * 8 ^ (P ++ i :: Q).length
          * ((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (ordProd μ.dist.condDiff (P ++ i :: Q) * h)
            + mixConst (2 * Λ + 2 * μ.p * wmax) (P ++ i :: Q).length * properSum μ (P ++ i :: Q) h)
        + 3 * 4 ^ (P ++ i :: Q).length * mixTail μ.p wmax b' b d * μ.dist.infNormSq h := by
  set L := P ++ i :: Q with hLdef
  set s := L.length with hs
  have hp := μ.p_pos; have hp2 := μ.p_le_half; have hd := hI.d_nonneg
  have hΛ := hD.occ_nonneg; have hW := hD.wmax_nonneg; have hpd := hI.p_mul_d_le
  have hPn : P.Nodup := hL.sublist (List.sublist_append_left _ _)
  have hiP : i ∉ P := fun hi => by
    have := List.nodup_append.1 hL
    exact (this.2.2 i hi i List.mem_cons_self) rfl
  have hsP : P.length + 1 + Q.length = s := by
    rw [hs, hLdef, List.length_append, List.length_cons]; ring
  set c1 := (1 + μ.p) * (μ.p * d) ^ 2 with hc1
  set c2' := (1 + μ.p) * (μ.p * d) * (2 * Λ + 2 * μ.p * wmax) with hc2'
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2' := by positivity
  have hc2 : (1 + μ.p) * μ.p ^ 2 * d * (2 * Λ + 2 * μ.p * wmax) = μ.p * c2' := by ring
  set τ := mixTail μ.p wmax b' b d
  have hτ := mixTail_nonneg hI hD
  set g := ordProd μ.dist.condDiff Q * h with hg
  -- the moving bound and the reverse expansion
  have hmove := sqrt_jNormSq_ordProd_varOp_comm_le hI hD hw2 hPn hiP g
  have hr1 := wAX_le_wA μ hPn (μ.dist.condDiff i * g)
  have hr2 := wAX_le_wA μ hPn g
  rw [hc2, Real.sqrt_mul hp.le] at hmove
  set φ : List ι → ℝ := fun J => μ.p ^ (s - J.length) * jNormSq (ordProd μ.dist.condDiff J * h)
    with hφ
  have hφ0 : ∀ J, 0 ≤ φ J := fun J => mul_nonneg (pow_nonneg hp.le _) (jNormSq_nonneg _)
  set φ' : List ι → ℝ := fun J => if J.length < s then φ J else 0 with hφ'
  have hφ'0 : ∀ J, 0 ≤ φ' J := fun J => by
    simp only [hφ']; split_ifs; exacts [hφ0 J, le_rfl]
  -- the sublists `J ++ i :: Q` and `J ++ Q`
  have hS1 : (P.sublists.map fun J => μ.p ^ (P.length - J.length)
        * jNormSq (ordProd μ.dist.condDiff J * (μ.dist.condDiff i * g))).sum
      ≤ (L.sublists.map φ).sum := by
    have e : ∀ J ∈ P.sublists, μ.p ^ (P.length - J.length)
          * jNormSq (ordProd μ.dist.condDiff J * (μ.dist.condDiff i * g))
        = φ (J ++ i :: Q) := by
      intro J hJ
      have hle := (List.mem_sublists.1 hJ).length_le
      simp only [hφ, hg, ordProd_append, ordProd_cons, Matrix.mul_assoc, List.length_append,
        List.length_cons]
      congr 2
      omega
    rw [List.map_congr_left e]
    exact sum_sublists_append_le φ hφ0 P (List.mem_sublists.2 (List.Sublist.refl _))
  have hS2 : (P.sublists.map fun J => μ.p ^ (P.length - J.length)
        * jNormSq (ordProd μ.dist.condDiff J * g)).sum * μ.p
      ≤ properSum μ L h := by
    rw [← List.sum_map_mul_right]
    have e : ∀ J ∈ P.sublists, μ.p ^ (P.length - J.length)
          * jNormSq (ordProd μ.dist.condDiff J * g) * μ.p
        = φ' (J ++ Q) := by
      intro J hJ
      have hle := (List.mem_sublists.1 hJ).length_le
      simp only [hφ', hφ, hg, ordProd_append, Matrix.mul_assoc, List.length_append]
      rw [ite_eq_left (by omega),
        show s - (J.length + Q.length) = (P.length - J.length) + 1 by omega,
        pow_succ]
      ring
    rw [List.map_congr_left e]
    have hsub := sum_sublists_append_le φ' hφ'0 P
      (List.mem_sublists.2 (List.sublist_cons_self i Q))
    refine hsub.trans (le_of_eq ?_)
    rw [properSum]
  -- squares of the reverse expansions
  have hq1 := sq_wA_le μ P (μ.dist.condDiff i * g)
  have hq2 := sq_wA_le μ P g
  -- the tail
  have hIg : μ.dist.infNormSq g ≤ 4 ^ Q.length * μ.dist.infNormSq h :=
    infNormSq_ordProd_condDiff_mul_le μ.dist Q h
  -- assemble
  set X := √(jNormSq (ordProd μ.dist.condDiff P
        * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)))
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  set α := √c1 * (2 ^ P.length * wA μ P (μ.dist.condDiff i * g))
  set β := (√μ.p * √c2' + 4 * P.length * √μ.p) * (2 ^ P.length * wA μ P g)
  set γ := √τ * 2 ^ P.length * √(μ.dist.infNormSq g)
  have hXαβγ : X ≤ α + β + γ := by
    refine hmove.trans ?_
    have hpos1 : 0 ≤ √c1 := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ √μ.p * √c2' + 4 * P.length * √μ.p := by positivity
    have := mul_le_mul_of_nonneg_left hr1 hpos1
    have := mul_le_mul_of_nonneg_left hr2 hpos2
    linarith
  have hsq : X ^ 2 ≤ 3 * (α ^ 2 + β ^ 2 + γ ^ 2) := by
    have h0 : 0 ≤ α + β + γ := hX0.trans hXαβγ
    nlinarith [sq_nonneg (α - β), sq_nonneg (α - γ), sq_nonneg (β - γ),
      pow_le_pow_left₀ hX0 hXαβγ 2]
  have hP8 : (8 : ℝ) ^ P.length ≤ 8 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have hα : α ^ 2 ≤ 8 ^ s * (c1 * (L.sublists.map φ).sum) := by
    have e : α ^ 2 = c1 * 4 ^ P.length * wA μ P (μ.dist.condDiff i * g) ^ 2 := by
      simp only [α]
      rw [mul_pow, mul_pow, Real.sq_sqrt hc10, two_pow_sq]
      ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℝ) ≤ c1 * 4 ^ P.length)
    have h2 : c1 * 4 ^ P.length * (2 ^ P.length * (P.sublists.map fun J =>
          μ.p ^ (P.length - J.length)
            * jNormSq (ordProd μ.dist.condDiff J * (μ.dist.condDiff i * g))).sum)
        ≤ c1 * 8 ^ P.length * (L.sublists.map φ).sum := by
      rw [show (8 : ℝ) ^ P.length = 4 ^ P.length * 2 ^ P.length by
        rw [← mul_pow]; norm_num]
      have := mul_le_mul_of_nonneg_left hS1
        (by positivity : (0 : ℝ) ≤ c1 * 4 ^ P.length * 2 ^ P.length)
      linarith
    have hsum0 : 0 ≤ (L.sublists.map φ).sum := sum_map_nonneg fun J _ => hφ0 J
    have h3 : c1 * 8 ^ P.length * (L.sublists.map φ).sum
        ≤ 8 ^ s * (c1 * (L.sublists.map φ).sum) := by
      have := mul_le_mul_of_nonneg_right hP8 (mul_nonneg hc10 hsum0)
      linarith
    linarith
  have hβ : β ^ 2 ≤ 8 ^ s * ((√c2' + 4 * s) ^ 2 * properSum μ L h) := by
    have e : β ^ 2 = (√c2' + 4 * P.length) ^ 2 * 4 ^ P.length * (wA μ P g ^ 2 * μ.p) := by
      simp only [β]
      have : √μ.p * √c2' + 4 * P.length * √μ.p = √μ.p * (√c2' + 4 * P.length) := by ring
      rw [this, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le, two_pow_sq]
      ring
    rw [e]
    have hk : (√c2' + 4 * P.length) ^ 2 ≤ (√c2' + 4 * s) ^ 2 := by
      have : (P.length : ℝ) ≤ s := by exact_mod_cast (by omega : P.length ≤ s)
      have := Real.sqrt_nonneg c2'
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hw : wA μ P g ^ 2 * μ.p ≤ 2 ^ P.length * properSum μ L h := by
      have h1 := mul_le_mul_of_nonneg_right hq2 hp.le
      have h2 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 2 ^ P.length)
      rw [mul_assoc] at h1
      linarith
    have hps := properSum_nonneg μ L h
    calc (√c2' + 4 * P.length) ^ 2 * 4 ^ P.length * (wA μ P g ^ 2 * μ.p)
        ≤ (√c2' + 4 * P.length) ^ 2 * 4 ^ P.length * (2 ^ P.length * properSum μ L h) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (√c2' + 4 * P.length) ^ 2 * 8 ^ P.length * properSum μ L h := by
          rw [show (8 : ℝ) ^ P.length = 4 ^ P.length * 2 ^ P.length by
            rw [← mul_pow]; norm_num]
          ring
      _ ≤ (√c2' + 4 * s) ^ 2 * 8 ^ s * properSum μ L h := by gcongr
      _ = 8 ^ s * ((√c2' + 4 * s) ^ 2 * properSum μ L h) := by ring
  have hγ : γ ^ 2 ≤ 4 ^ s * τ * μ.dist.infNormSq h := by
    have e : γ ^ 2 = τ * 4 ^ P.length * μ.dist.infNormSq g := by
      simp only [γ]
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ, Real.sq_sqrt (μ.dist.infNormSq_nonneg g),
        two_pow_sq]
    rw [e]
    have hI0 := μ.dist.infNormSq_nonneg h
    calc τ * 4 ^ P.length * μ.dist.infNormSq g
        ≤ τ * 4 ^ P.length * (4 ^ Q.length * μ.dist.infNormSq h) :=
          mul_le_mul_of_nonneg_left hIg (by positivity)
      _ = τ * 4 ^ (P.length + Q.length) * μ.dist.infNormSq h := by rw [pow_add]; ring
      _ ≤ τ * 4 ^ s * μ.dist.infNormSq h := by
          gcongr
          · norm_num
          · omega
      _ = 4 ^ s * τ * μ.dist.infNormSq h := by ring
  -- the coefficient bound `c₁ + (√c₂' + 4s)² ≤ mixConst a s`
  have hall := sum_sublists_eq_add_properSum μ L h
  have hall' : (L.sublists.map φ).sum = jNormSq (ordProd μ.dist.condDiff L * h)
      + properSum μ L h := hall
  have hκ : c1 + (√c2' + 4 * s) ^ 2 ≤ mixConst (2 * Λ + 2 * μ.p * wmax) s :=
    mix_coeff_le hp hp2 hd hpd (by positivity) s
  have hps := properSum_nonneg μ L h
  have hDL := jNormSq_nonneg (ordProd μ.dist.condDiff L * h)
  have hfin : X ^ 2 = jNormSq (ordProd μ.dist.condDiff P
        * ((μ.dist.varOp w * μ.dist.condDiff i - μ.dist.condDiff i * μ.dist.varOp w) * g)) :=
    Real.sq_sqrt (jNormSq_nonneg _)
  rw [← hfin]
  have h8 : (0 : ℝ) ≤ 3 * 8 ^ s := by positivity
  have hκ' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hps) h8
  rw [hall'] at hα
  linear_combination 3 * hα + 3 * hβ + 3 * hγ + hsq + hκ'

/-- `[B, D_{i :: Q}] = Aᵢ D_Q + Dᵢ [B, D_Q]`. -/
theorem varOp_comm_ordProd_cons (B : Matrix μ.dist.Supp μ.dist.Supp ℂ) (i : ι) (Q : List ι) :
    B * ordProd μ.dist.condDiff (i :: Q) - ordProd μ.dist.condDiff (i :: Q) * B
      = (B * μ.dist.condDiff i - μ.dist.condDiff i * B) * ordProd μ.dist.condDiff Q
        + μ.dist.condDiff i * (B * ordProd μ.dist.condDiff Q - ordProd μ.dist.condDiff Q * B) := by
  rw [ordProd_cons]
  noncomm_ring

/-- **The first bound of (13)** of the notes ([notes, p. 7]), squared: for a list `L` of `s`
distinct slots, with `c₁ = (1+p)(pd)²`, `a = 2Λ + 2pW` and `τ = mixTail p W b' b d`,
`‖[B, D_L] h‖² ≤ 3 s² 8ˢ (c₁ ‖D_L h‖² + mixConst a s · properSum μ L h) + 3 s² 4ˢ τ ‖h‖∞²`.
The term `c₁ ‖D_L h‖²` is the extra term of gap g (see the module docstring). -/
theorem jNormSq_varOp_comm_ordProd_le (hI : InteractionBound μ w wmax G b d)
    (hD : DegreeBound μ w wmax G' b' Λ) (hw2 : ∀ j, w j ≤ 2) {L : List ι} (hL : L.Nodup)
    (h : JVec μ.dist.Supp A) :
    jNormSq ((μ.dist.varOp w * ordProd μ.dist.condDiff L
        - ordProd μ.dist.condDiff L * μ.dist.varOp w) * h)
      ≤ 3 * L.length ^ 2 * 8 ^ L.length
          * ((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (ordProd μ.dist.condDiff L * h)
            + mixConst (2 * Λ + 2 * μ.p * wmax) L.length * properSum μ L h)
        + 3 * L.length ^ 2 * 4 ^ L.length * mixTail μ.p wmax b' b d * μ.dist.infNormSq h := by
  set B := μ.dist.varOp w
  set Ξ := 3 * 8 ^ L.length
      * ((1 + μ.p) * (μ.p * d) ^ 2 * jNormSq (ordProd μ.dist.condDiff L * h)
        + mixConst (2 * Λ + 2 * μ.p * wmax) L.length * properSum μ L h)
    + 3 * 4 ^ L.length * mixTail μ.p wmax b' b d * μ.dist.infNormSq h with hΞ
  have hΞ0 : 0 ≤ Ξ := by
    have := mixTail_nonneg hI hD
    have := properSum_nonneg μ L h
    have := jNormSq_nonneg (ordProd μ.dist.condDiff L * h)
    have := μ.dist.infNormSq_nonneg h
    have := μ.p_pos; have := hI.d_nonneg; have := hD.occ_nonneg; have := hD.wmax_nonneg
    have : 0 ≤ mixConst (2 * Λ + 2 * μ.p * wmax) L.length := by unfold mixConst; positivity
    positivity
  -- every split is bounded by `√Ξ`, so the prefix form `‖D_P [B, D_Q] h‖ ≤ |Q| √Ξ`
  have key : ∀ (Q P : List ι), P ++ Q = L →
      √(jNormSq (ordProd μ.dist.condDiff P
        * ((B * ordProd μ.dist.condDiff Q - ordProd μ.dist.condDiff Q * B) * h)))
        ≤ Q.length * √Ξ := by
    intro Q
    induction Q with
    | nil =>
      intro P _
      have : (B * ordProd μ.dist.condDiff [] - ordProd μ.dist.condDiff [] * B) * h = 0 := by
        simp
      rw [this, Matrix.mul_zero, jNormSq_zero_mixed]
      simp
    | cons i Q ih =>
      intro P hPQ
      have hsplit := jNormSq_split_le hI hD hw2 (P := P) (Q := Q) (i := i) (hPQ ▸ hL) h
      rw [hPQ] at hsplit
      have h1 : √(jNormSq (ordProd μ.dist.condDiff P
            * ((B * μ.dist.condDiff i - μ.dist.condDiff i * B)
              * (ordProd μ.dist.condDiff Q * h)))) ≤ √Ξ := Real.sqrt_le_sqrt hsplit
      have h2 := ih (P ++ [i]) (by rw [List.append_assoc]; exact hPQ)
      have e : ordProd μ.dist.condDiff P
            * ((B * ordProd μ.dist.condDiff (i :: Q) - ordProd μ.dist.condDiff (i :: Q) * B) * h)
          = ordProd μ.dist.condDiff P
              * ((B * μ.dist.condDiff i - μ.dist.condDiff i * B) * (ordProd μ.dist.condDiff Q * h))
            + ordProd μ.dist.condDiff (P ++ [i])
              * ((B * ordProd μ.dist.condDiff Q - ordProd μ.dist.condDiff Q * B) * h) := by
        rw [varOp_comm_ordProd_cons, ordProd_append, ordProd_cons, ordProd_nil]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_one]
      rw [e]
      refine (sqrt_jNormSq_add_le _ _).trans ?_
      rw [List.length_cons]
      push_cast
      linarith
  have hk := key L [] (List.nil_append L)
  simp only [ordProd_nil, Matrix.one_mul] at hk
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  rw [Real.sq_sqrt (jNormSq_nonneg _), mul_pow, Real.sq_sqrt hΞ0] at hsq
  calc jNormSq ((B * ordProd μ.dist.condDiff L - ordProd μ.dist.condDiff L * B) * h)
      ≤ (L.length : ℝ) ^ 2 * Ξ := hsq
    _ = _ := by rw [hΞ]; ring

end Thirteen

end QuantumQueryProblems.FourCycle.Subgraph
