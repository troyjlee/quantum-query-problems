import QuantumQueryProblems.WeldedTrees.Good.BoundaryAdjust
import QuantumQueryProblems.WeldedTrees.Good.ClassLocal

/-!
# Exact compressed queries preserve goodness (WT6)

[WT26, Section 4.3]: the goodness estimate of Theorem 4.9 for the ordinary compressed oracle
`cpWT` transfers to the exact compressed oracle `cpWT^` (`Compressed.exactWT`). By Lemma 3.8
(`Compressed.lemma_3_8`) the two differ, on states with at most `t` records, by
`pC^{inv}_{lab} (∑_b T_b) pC^{inv}_{lab}` up to `30/N`, where the class-local terms
`T_b = Compressed.Tdiff n W b` are self-adjoint, act inside the mutually orthogonal ranges of the
`Π^{src}_b`, change the number of records by at most `3`, satisfy `‖T_b ψ‖ ≤ (16/√|E_b|) ‖ψ‖` on
states `ψ` with at most `r` records when `4 (r + 4) ≤ |E_b|` (`Compressed.norm_Tdiff_le`), and
have matrix entries that depend on the rest of the database only through the labels used outside
the class. The proof works with the truncations `T^{≤r}_b = Π_{≤r} T_b Π_{≤r}` (`truncTdiff`),
where `Π_{≤r}` projects onto the databases with at most `r` records: they are again self-adjoint
and mutually orthogonal, and have operator norm at most `16/√|E_b|` when `4 (r + 4) ≤ |E_b|`
(`norm_truncTdiff_le`). To bound `[Π^{good}_r, ∑_b T^{≤r}_b]` by the orthogonal-operator
commutator bound (Lemma 2.3, `Operator.norm_commutator_sum_le`), each `T^{≤r}_b` of a small class
is compared with a good projector it commutes with: the one for the enlarged boundary
`B_b = V_bd ∪ V_class(b)` (`classBd`). By Lemma 4.11, `T_b` maps `G_r(B_b)` into `G_{r+3}(B_b)`,
so `T^{≤r}_b` (not `T_b` itself) commutes with `Π^{good}_r(B_b)`
(`commute_diagProj_size_conj_goodProjW`); by Lemma 4.10, `Π^{good}_r(B_b)` is close to the
standard `Π^{good}_r`. Large classes, among them every class with an endpoint in `V_weld`, are
handled by `‖T^{≤r}_b‖ ≤ 16/√|E_b|` alone.

Throughout, `Π^{good}_t(B) ⊗ 1` is `goodProjW X ℓ B t` (WT4) for a finite algorithm register `X`,
and `Π^{good}_t = goodProjW (QB n W) ℓ (bdPts n ℓ) t` as in `Good/Preservation`. With `N = 2^n`,
`N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}` and `η^{step}_t = etaStep n ℓ t = √(ε_ℓ + n (t + 1)/N)`.

## Main statements

* `lemma_4_10` [WT26, Lemma 4.10] (boundary adjustment): for an admissible boundary set `B` and
  `R ⊆ (V_mid ∪ V_bd) ∖ V_weld`, if (56) holds for `B ∪ R` and forests with at most `t` records
  (at most `2t` abstract vertices: `8 · 2t · |B ∪ R| ≤ N`) together with the lifting condition of
  Lemma 4.5 for `2t` vertices (`64 (n + 1) (2t)³ ≤ N`), then
  `‖Π^{good}_t(B) − Π^{good}_t(B ∪ R)‖ ≤ 128 √(t |R|/N)`, for every algorithm register.
* `lemma_4_11` [WT26, Lemma 4.11] (class-local preservation): if `V_class(b) ∩ V_weld = ∅`, then
  `T_b` maps `G_{B_b}(t) ⊗ ℂ^{QB}` into `G_{B_b}(t + 3) ⊗ ℂ^{QB}`, exactly (`T_b` changes the
  number of records by at most `3`; with the size projectors of WT4,
  `goodProjW_comm_size` and `diagProj_size_comp_goodProjW`, the truncation `Π_{≤t} T_b Π_{≤t}`
  then commutes with `Π^{good}_t(B_b)`).
* `proposition_4_12` [WT26, Proposition 4.12]: under `ExactSmall n ℓ t`,
  `‖(1 − Π^{good}_{t+6}) cpWT^ Π^{good}_t‖ ≤ 10⁵ η^{step}_t`; `proposition_4_12_of_eq49`: the same
  for `t ≤ 6q` under (49) (`exactSmall_of_eq49`). The paper's form
  `O(√ε_ℓ + √(n (t + 1)/N))` follows from `η^{step}_t ≤ √ε_ℓ + √(n (t + 1)/N)`.

**Parameters.** `ExactSmall n ℓ t` is `StepSmall n ℓ (t + 7)` (Theorem 4.9, and Lemma 4.7 at
every record count up to `t + 6`), `16 (t + 11) ≤ N_ℓ` (so `4 (t' + 4) ≤ N_ℓ/4 ≤ |E_b|` for every
record count `t' ≤ t + 7`, as the norm bound of `T_b` needs) and `32 (t + 7) |V_bd| ≤ N` (so that
for a small class, `64 t' |E_b| ≤ N`, (56) holds for `B_b`: `16 t' |B_b| ≤ 16 t' |V_bd| +
32 t' |E_b| ≤ N`). (49) gives it at every `t ≤ 6q`.

**Constants.** Lemma 4.10, the calculation of [WT26]: per recorded component `i` with `m_i`
vertices, `ε_i = 8 m_i |R|/N` (Lemma 4.3, `8/N` per point), the coefficient projectors satisfy
`‖P_i − P'_i‖ ≤ 4 √ε_i`; over the forest `‖P − P'‖² ≤ ∑_i 16 ε_i ≤ 256 t |R|/N`; Lemma 2.2 with
the lifting constant `√2` of Lemma 4.5 and Observation 4.2 give `16 √2 √(t |R|/N)`, below
`128 √(t |R|/N)`. The formal proof, described under Proofs below, orders the steps differently
(each pattern is lifted separately, and the lifts are summed before the coefficient spaces are
compared) and uses a cruder per-component constant; it obtains `√2048 √(t |R|/N)`.
Proposition 4.12: Theorem 4.9 gives `40000 η_t`; Lemma 3.8 gives `30/N ≤ η_t`. The local terms are
truncated at `r = t + 4` records (`pC^{inv}_{lab}` raises `t` to `t + 1`, the `T_b` to `r`, the
second `pC^{inv}_{lab}` to `r + 1 ≤ t + 6`): `T = ∑_b T^{≤r}_b` has `‖T‖ ≤ 4` (Lemma 2.1,
`‖T^{≤r}_b‖ ≤ 16/√|E_b| ≤ 4`, as `4 (r + 4) ≤ |E_b|`), so Lemma 4.7 at `t` and at `r` gives
`8 ‖T‖ (√(t/M) + √(r/M)) ≤ 64 √((t + 4)/M) ≤ η_t`. For the commutator, call `b` small if
`64 r |E_b| ≤ N`: then `V_class(b) ∩ V_weld = ∅` (classes at the weld have `|E_b| ≥ N/4`,
`card_edgeSet_of_weldPts`, `card_edgeSet_weld`, and `r ≥ 4`), `|V_class(b)| ≤ 2 |E_b|`, and
`‖T^{≤r}_b‖ ‖Π^{good}_r − Π^{good}_r(B_b)‖ ≤ (16/√|E_b|) · 128 √(2 r |E_b|/N) ≤ 2897 √(r/N)`;
for a large class `‖T^{≤r}_b‖ ≤ 16/√|E_b| ≤ 128 √(r/N)`. With `6 (ℓ + 1) ≤ 6n` classes,
Lemma 2.3 gives `‖[Π^{good}_r, T]‖ ≤ 2 · 2897 √(6n r/N) ≤ 28400 η_t` (`r ≤ 4 (t + 1)`), and the
total is below `(40000 + 28400 + 1 + 1) η_t < 10⁵ η_t`. `ExactSmall` leaves margin up to `t + 7`
records, so the paper's truncation at `t + 6` also fits.

## Proofs

Lemma 4.10 (`norm_goodProjW_sub_union_le`, `Good/BoundaryAdjust`), in four steps, each in both
directions. (1) One component `c` (`exists_near_bdCompSpace_union` and `_of_union`): the
constraint spaces of `c` for `B` and `B ∪ R` are compared inside the sector of each fixed
`B`-pattern `F`, where a `(B ∪ R)`-pattern sector is cut down to its intersection with it (on a
joint cell both densities are the same reference weight over constant event masses); the squared
distance is at most `64 ε_c ‖ξ‖²`, `ε_c = 8 |U_c| |R|/N` (the cases `F ∩ U_c ≠ ∅`, an indicator
cut with Lemma 4.3, and `F ∩ U_c = ∅`, the space `K` with `Π₀`, `Π₁`, (70) and (71)). (2) One
forest with `m` vertices (`exists_near_iSup_coefSub`): the quadrature bound
`‖(1 − P₁ ⋯ P_k) x‖² ≤ ∑ ‖(1 − P_i) x‖²` for the one-component constraint spaces, which commute,
gives `‖ξ − η‖² ≤ 512 m |R|/N ‖ξ‖²`. (3) One shape `H` (`exists_near_shape`): the part of a good
vector on the databases of `H` is `∑_F dbMap_H ζ_F` over the `B`-patterns `F`; it is symmetrized
over `Aut(H)` (Observation 4.2), Lemma 4.5 lifts each pattern term separately, the lifts (with
disjoint supports) are summed, the sum is compared by (2), and the result is mapped back to the
databases, at the cost of the factor `2` of Lemma 4.5. (4) The shapes are orthogonal
(`exists_near_goodSpaceW`, `m ≤ 2t`), and the two directional distances bound the difference of
the projectors (`norm_starProjection_sub_le_of_near`). The constant obtained is `√2048 < 46`.
Lemma 4.11 (`Tdiff_mem_goodSpaceW_of_classPts_subset`, `Good/ClassLocal`): by locality, `T_b`
acts on a canonical good vector for `B ⊇ V_class(b)` through class-local replacements
(`classRepl`); removing the class-local part and inserting another one (`classRepl_goodVec_mem`)
map canonical good vectors to multiples of canonical good vectors, by restricting or enlarging the
description (acyclicity from the depth of tree edges).
Proposition 4.12: the operator chain above with the truncated local terms `truncTdiff`
(`‖∑_b truncTdiff‖ ≤ 4` by Lemma 2.1); the proof bounds the commutator by `40000 η_t` with a
cruder per-class bound, for a total of at most `80002 η_t`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### Enlarged boundaries -/

/-- **The boundary for the class `b`** [WT26, Section 4.3]: `B_b = V_bd ∪ V_class(b)`, with
`V_class(b)` the tails and heads of the edges of `E_b` (`Compressed.classPts`). In the endpoint
range `2 ≤ ℓ ≤ n − 4` it is an admissible boundary set exactly when `V_class(b) ∩ V_weld = ∅` (for
`ℓ = 1`, `V_bd` meets `V_weld`). -/
def classBd (n ℓ : ℕ) (b : EdgeClass ℓ) : Finset (Pt n) :=
  bdPts n ℓ ∪ classPts (n := n) b

/-! Helpers (worker L410). -/

section

section
variable {n ℓ : ℕ}

end

end

/-- **[WT26, Lemma 4.10]** (boundary adjustment): enlarging an admissible boundary set `B` by points
`R` of `(V_mid ∪ V_bd) ∖ V_weld` moves the good projector by `O(√(t |R|/N))`, if (56) holds for
`B ∪ R` and the lifting condition of Lemma 4.5 holds, for forests with at most `t` records (at most
`2t` abstract vertices). -/
theorem lemma_4_10 {X : Type} [Fintype X] (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n) {t : ℕ}
    (h56 : 16 * t * (B ∪ R).card ≤ 2 ^ n) (hlift : 512 * (n + 1) * t ^ 3 ≤ 2 ^ n) :
    ‖goodProjW X ℓ B t - goodProjW X ℓ (B ∪ R) t‖ ≤
      128 * Real.sqrt ((t : ℝ) * R.card / 2 ^ n) := by
  exact norm_goodProjW_sub_union_le hn hℓ2 hℓn hB hR h56 hlift

/-! Helpers (worker L411). -/

section

section
variable {n ℓ : ℕ}

/-- In the endpoint range, `B_b = V_bd ∪ V_class(b)` is admissible when `V_class(b)` misses the
weld (every point of `V_class(b)` has a slot of class `b`, hence lies in `V_mid ∪ V_bd`). -/
private theorem l411_isBdSet_classBd (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) :
    IsBdSet n ℓ (classBd n ℓ b) := by
  refine ⟨Finset.subset_union_left, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (isBdSet_bdPts_of_range hℓ2 hℓn).2 hx
  · obtain ⟨d, i, hs⟩ := exists_slot_of_mem_classPts (by omega) hx
    exact Finset.mem_sdiff.mpr ⟨mem_regionPts_of_slot (by rw [hs]; simp),
      Finset.disjoint_left.mp hb hx⟩

end

end

/-- **[WT26, Lemma 4.11]** (class-local preservation): if `V_class(b) ∩ V_weld = ∅`, the local term
`T_b` of Lemma 3.8 maps the good space with boundary `B_b` into itself, exactly, raising the record
bound by the at most `3` records that `T_b` changes. -/
theorem lemma_4_11 {W : Type} [Fintype W] [DecidableEq W] (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ)
    (hℓn : ℓ ≤ n - 4) {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) t) :
    Tdiff n W b ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) (t + 3) := by
  exact Tdiff_mem_goodSpaceW_of_classPts_subset hn hℓ2 hℓn hb
    (l411_isBdSet_classBd hn hℓ2 hℓn hb) Finset.subset_union_right hψ

/-! ### Proposition 4.12 -/

/-- **The small-parameter assumptions for an exact query at record count `t`**: those of
Theorem 4.9 and of Lemma 4.7 up to `t + 6` records (`StepSmall n ℓ (t + 7)`), class sizes
`16 (t + 11) ≤ N_ℓ` for the norm bound of the local terms `T_b` at up to `t + 7` records, and
`32 (t + 7) |V_bd| ≤ N`, which gives (56) for the enlarged boundaries `B_b` of the small classes. -/
def ExactSmall (n ℓ t : ℕ) : Prop :=
  StepSmall n ℓ (t + 7) ∧ 16 * (t + 11) ≤ 2 ^ (n - ℓ) ∧ 32 * (t + 7) * (bdPts n ℓ).card ≤ 2 ^ n

/-! Helpers (worker P412). -/

section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `‖(1 − Π_K) x‖ ≤ ‖x‖`. -/
private theorem p412_norm_one_sub_apply_le (K : Submodule ℂ E) (x : E) :
    ‖(1 - K.starProjection) x‖ ≤ ‖x‖ := by
  rw [← K.starProjection_orthogonal']
  exact Kᗮ.norm_starProjection_apply_le x

/-- For `K ≤ K'`: `‖(1 − Π_{K'}) x‖ ≤ ‖(1 − Π_K) x‖`. -/
private theorem p412_norm_one_sub_apply_le_of_le {K K' : Submodule ℂ E} (h : K ≤ K') (x : E) :
    ‖(1 - K'.starProjection) x‖ ≤ ‖(1 - K.starProjection) x‖ := by
  have hfix : K'.starProjection (K.starProjection x) = K.starProjection x :=
    K'.starProjection_eq_self_iff.mpr (h (K.starProjection_apply_mem x))
  have hx : (1 - K'.starProjection) x = (1 - K'.starProjection) ((1 - K.starProjection) x) := by
    simp only [sub_apply, one_apply_eq_self, map_sub, hfix]
    abel
  rw [hx]
  exact p412_norm_one_sub_apply_le K' _

/-- **The operator chain of [WT26, Proposition 4.12]**: for a monotone family of subspaces
`G s` with projectors `Π_s`, operators `Ex`, `Cp`, an isometry `L` and `T` with `‖T‖ ≤ 4`, if
`‖(1 − Π_{t+6}) Cp Π_t‖ ≤ a`, `‖Ex v − Cp v − L T L v‖ ≤ b ‖v‖` on `G t`,
`‖(1 − Π_{t+1}) L Π_t‖ ≤ c`, `‖(1 − Π_{r+1}) L Π_r‖ ≤ d` and `‖[Π_r, T]‖ ≤ e` with
`t + 1 ≤ r` and `r + 1 ≤ t + 6`, then `‖(1 − Π_{t+6}) Ex Π_t‖ ≤ a + b + 4c + 4d + e`. -/
private theorem p412_assemble (G : ℕ → Submodule ℂ E) (hG : Monotone G)
    (Ex Cp L T : E →L[ℂ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) {t r : ℕ} (hr1 : t + 1 ≤ r)
    (hr2 : r + 1 ≤ t + 6) {a b c d e : ℝ} (hb : 0 ≤ b)
    (h1 : ‖(1 - (G (t + 6)).starProjection) ∘L Cp ∘L (G t).starProjection‖ ≤ a)
    (h2 : ∀ v ∈ G t, ‖Ex v - Cp v - L (T (L v))‖ ≤ b * ‖v‖)
    (h3 : ‖(1 - (G (t + 1)).starProjection) ∘L L ∘L (G t).starProjection‖ ≤ c)
    (h4 : ‖(1 - (G (r + 1)).starProjection) ∘L L ∘L (G r).starProjection‖ ≤ d)
    (hT : ‖T‖ ≤ 4)
    (hcomm : ‖(G r).starProjection * T - T * (G r).starProjection‖ ≤ e) :
    ‖(1 - (G (t + 6)).starProjection) ∘L Ex ∘L (G t).starProjection‖ ≤
      a + b + 4 * c + 4 * d + e := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans h1
  have hc0 : 0 ≤ c := (norm_nonneg _).trans h3
  have hd0 : 0 ≤ d := (norm_nonneg _).trans h4
  have he0 : 0 ≤ e := (norm_nonneg _).trans hcomm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  set P₀ := (G t).starProjection
  set P₁ := (G (t + 1)).starProjection
  set Pr := (G r).starProjection
  set P₆ := (G (t + 6)).starProjection
  set v := P₀ ψ with hv
  have hvG : v ∈ G t := (G t).starProjection_apply_mem ψ
  have hvψ : ‖v‖ ≤ ‖ψ‖ := (G t).norm_starProjection_apply_le ψ
  set u := L v with hu
  set w := P₁ u with hw
  set e₁ := u - w with he₁
  have hwr : Pr w = w :=
    (G r).starProjection_eq_self_iff.mpr (hG hr1 ((G (t + 1)).starProjection_apply_mem u))
  have hwψ : ‖w‖ ≤ ‖ψ‖ := ((G (t + 1)).norm_starProjection_apply_le u).trans ((hL v).trans_le hvψ)
  have he₁ψ : ‖e₁‖ ≤ c * ‖ψ‖ := by
    have : e₁ = ((1 - P₁) ∘L L ∘L P₀) ψ := by
      simp only [he₁, hw, hu, hv, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
    rw [this]
    exact (ContinuousLinearMap.le_opNorm _ ψ).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg ψ))
  set z := T w with hz
  have hzψ : ‖z‖ ≤ 4 * ‖ψ‖ :=
    (T.le_opNorm w).trans (mul_le_mul hT hwψ (norm_nonneg _) (by norm_num))
  set k := (T * Pr - Pr * T) w with hk
  have hkψ : ‖k‖ ≤ e * ‖ψ‖ := by
    refine ((T * Pr - Pr * T).le_opNorm w).trans (mul_le_mul ?_ hwψ (norm_nonneg _) he0)
    rw [norm_sub_rev]
    exact hcomm
  have hTu : T u = Pr z + k + T e₁ := by
    have hu' : u = w + e₁ := by rw [he₁]; abel
    have hk' : k = T w - Pr (T w) := by
      simp only [hk, sub_apply, mul_apply_eq_comp, hwr]
    rw [hk', hu', map_add, ← hz]
    abel
  set D := Ex v - Cp v - L (T (L v)) with hD
  have hEx : Ex v = Cp v + D + (L (Pr z) + L k + L (T e₁)) := by
    rw [← map_add, ← map_add, ← hTu, hD]
    abel
  -- the five pieces
  have b1 : ‖(1 - P₆) (Cp v)‖ ≤ a * ‖ψ‖ :=
    (((1 - P₆) ∘L Cp ∘L P₀).le_opNorm ψ).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg ψ))
  have b2 : ‖(1 - P₆) D‖ ≤ b * ‖ψ‖ :=
    (p412_norm_one_sub_apply_le _ D).trans ((h2 v hvG).trans (mul_le_mul_of_nonneg_left hvψ hb))
  have b3 : ‖(1 - P₆) (L (Pr z))‖ ≤ 4 * d * ‖ψ‖ := by
    refine (p412_norm_one_sub_apply_le_of_le (hG hr2) _).trans ?_
    have : (1 - (G (r + 1)).starProjection) (L (Pr z)) =
        ((1 - (G (r + 1)).starProjection) ∘L L ∘L Pr) z := rfl
    rw [this]
    refine (ContinuousLinearMap.le_opNorm _ z).trans ?_
    calc _ ≤ d * (4 * ‖ψ‖) := mul_le_mul h4 hzψ (norm_nonneg _) hd0
      _ = 4 * d * ‖ψ‖ := by ring
  have b4 : ‖(1 - P₆) (L k)‖ ≤ e * ‖ψ‖ :=
    (p412_norm_one_sub_apply_le _ _).trans ((hL k).trans_le hkψ)
  have b5 : ‖(1 - P₆) (L (T e₁))‖ ≤ 4 * c * ‖ψ‖ := by
    refine (p412_norm_one_sub_apply_le _ _).trans ?_
    rw [hL]
    calc _ ≤ ‖T‖ * ‖e₁‖ := T.le_opNorm e₁
      _ ≤ 4 * (c * ‖ψ‖) := mul_le_mul hT he₁ψ (norm_nonneg _) (by norm_num)
      _ = 4 * c * ‖ψ‖ := by ring
  have hsplit : ((1 - P₆) ∘L Ex ∘L P₀) ψ = (1 - P₆) (Cp v) + (1 - P₆) D +
      ((1 - P₆) (L (Pr z)) + (1 - P₆) (L k) + (1 - P₆) (L (T e₁))) := by
    simp only [ContinuousLinearMap.comp_apply, ← hv, hEx, map_add]
  rw [hsplit]
  calc _ ≤ ‖(1 - P₆) (Cp v)‖ + ‖(1 - P₆) D‖ +
        (‖(1 - P₆) (L (Pr z))‖ + ‖(1 - P₆) (L k)‖ + ‖(1 - P₆) (L (T e₁))‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) |>.trans_eq
          (by ring)
    _ ≤ a * ‖ψ‖ + b * ‖ψ‖ + (4 * d * ‖ψ‖ + e * ‖ψ‖ + 4 * c * ‖ψ‖) := by gcongr
    _ = (a + b + 4 * c + 4 * d + e) * ‖ψ‖ := by ring

end

section
variable {n ℓ : ℕ}

/-- The label of a slot endpoint of the class `b`. -/
private theorem p412_labelOfPt_of_slot {b : EdgeClass ℓ} {x : Pt n} {α : Color} {d : Bool}
    {i : Fin (regSize n ℓ (some b))} (hs : slot (ℓ := ℓ) x α = some ⟨b, d, i⟩) :
    labelOfPt x = svLabel (if d then edgeHead ((edgeEquiv n ℓ b) i).val α
      else ((edgeEquiv n ℓ b) i).val) := by
  obtain ⟨v, t, hv, he, _, ht, hi⟩ := slot_eq_some_iff_edgeAt.mp hs
  subst i
  simp only [Equiv.apply_symm_apply]
  rw [← svLabel_of_labelSV? hv]
  rcases edgeAt_spec he with ⟨rfl, rfl⟩ | ⟨rfl, hh⟩ <;> simp_all

/-- `|V_class(b)| ≤ 2 |E_b|`. -/
theorem card_classPts_le_two_mul (hr : ℓ + 2 ≤ n) (b : EdgeClass ℓ) :
    (classPts (n := n) b).card ≤ 2 * (edgeSet n ℓ b).card :=
  (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    exists_slot_of_mem_classPts hr hx⟩)).trans (card_slot_le (classColor b) b)

/-- A class whose edge set is small compared with `N` misses the weld. -/
theorem disjoint_classPts_weldPts_of_small {r : ℕ} (hn : 16 ≤ n) (hl : 2 ≤ ℓ)
    (hu : ℓ ≤ n - 4) {b : EdgeClass ℓ} (hr : 1 ≤ r)
    (hs : 64 * r * (edgeSet n ℓ b).card ≤ 2 ^ n) :
    Disjoint (classPts (n := n) b) (weldPts n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hw
  obtain ⟨d, i, he⟩ := exists_slot_of_mem_classPts (by omega) hx
  have hwc := card_edgeSet_of_weldPts hn hl hu hw he
  have hh : 64 * (edgeSet n ℓ b).card ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ (show 64 ≤ 64 * r by omega)).trans hs
  have hp : 0 < 2 ^ n := by positivity
  omega

/-- A class that misses the weld lies in `(V_mid ∪ V_bd) ∖ V_weld`. -/
theorem classPts_subset_regionPts_sdiff (hr : ℓ + 2 ≤ n) {b : EdgeClass ℓ}
    (hw : Disjoint (classPts (n := n) b) (weldPts n)) :
    classPts (n := n) b ⊆ regionPts n ℓ \ weldPts n := by
  intro x hx
  obtain ⟨d, i, hs⟩ := exists_slot_of_mem_classPts hr hx
  exact Finset.mem_sdiff.mpr ⟨mem_regionPts_of_slot (by rw [hs]; simp),
    Finset.disjoint_left.mp hw hx⟩

/-- There are `6 (ℓ + 1)` edge classes. -/
theorem card_edgeClass (ℓ : ℕ) : Fintype.card (EdgeClass ℓ) = 6 * (ℓ + 1) := by
  simp [EdgeClass, Color, Fintype.card_sum, Fintype.card_prod]; omega

/-- `64 √((t + 4)/M) ≤ η^{step}_t`. -/
theorem sqrt_labelMax_le_etaStep {t : ℕ} (hn : 16 ≤ n) :
    64 * Real.sqrt (((t : ℝ) + 4) / labelMax n) ≤ etaStep n ℓ t := by
  have hM : (labelMax n : ℝ) = (2 : ℝ) ^ n * 2 ^ n := by
    simp [labelMax, two_mul, pow_add]
  have hN : (65536 : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (show (2 : ℕ) ^ 16 ≤ 2 ^ n from Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hnr : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  have hscale : (16384 : ℝ) ≤ (n : ℝ) * 2 ^ n :=
    (by linarith : (16384 : ℝ) ≤ 2 ^ n).trans (le_mul_of_one_le_left (by positivity) hnr)
  have hnum : 4096 * ((t : ℝ) + 4) ≤ (n : ℝ) * (t + 1) * 2 ^ n := by
    nlinarith [mul_le_mul_of_nonneg_right hscale (show 0 ≤ (t : ℝ) + 1 by positivity)]
  unfold etaStep
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hM]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← mul_div_assoc, div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  norm_num
  exact hnum

end

section
variable {n ℓ : ℕ}

/-- Diagonal projectors commute. -/
private theorem p412_diagProj_diagProj_comm {X : Type*} [Fintype X] (p q : X → Prop)
    (ψ : EuclideanSpace ℂ X) : diagProj p (diagProj q ψ) = diagProj q (diagProj p ψ) := by
  ext x
  simp only [diagProj_apply]
  split_ifs <;> rfl

/-- Diagonal projectors are orthogonal projectors. -/
private theorem p412_isStarProjection_diagProj {X : Type*} [Fintype X] (p : X → Prop) :
    IsStarProjection (diagProj p) :=
  ⟨ContinuousLinearMap.ext fun ψ => diagProj_diagProj_self p ψ, isSelfAdjoint_diagProj p⟩

/-- A size cutoff `Π_{≤r}` maps `G_B(s) ⊗ ℂ^X` into `G_B(r) ⊗ ℂ^X`. -/
theorem diagProj_size_mem_goodSpaceW {X : Type} [Fintype X] (B : Finset (Pt n)) (r s : ℕ)
    {v : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))} (hv : v ∈ goodSpaceW X ℓ B s) :
    diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) v ∈ goodSpaceW X ℓ B r := by
  have hle : goodSpace ℓ B s ≤ (goodSpace ℓ B r).comap
      (diagProj (fun I : DbReg (regSize n ℓ) => totalSize I ≤ r)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, _, rfl⟩
    change diagProj _ (goodVec ℓ B D) ∈ goodSpace ℓ B r
    by_cases hD : D.H.records ≤ r
    · rw [diagProj_eq_self_of_supportedOn (goodVec_supportedOn B D) (fun I hI => hI.trans_le hD)]
      exact Submodule.subset_span ⟨D, hD, rfl⟩
    · rw [diagProj_eq_zero_of_supportedOn (goodVec_supportedOn B D)
        (fun I hI hi => hD (hI ▸ hi))]
      exact Submodule.zero_mem _
  apply mem_goodSpaceW_iff.mpr
  intro x
  rw [slice_diagProj (fun I : DbReg (regSize n ℓ) => totalSize I ≤ r) x v]
  exact hle (mem_goodSpaceW_iff.mp hv x)

/-- **A truncated self-adjoint operator that raises the record bound by at most `k` on the good
space commutes with the good projector**: if `T` is self-adjoint and maps `G_B(r) ⊗ ℂ^X` into
`G_B(r + k) ⊗ ℂ^X`, then `Π_{≤r} T Π_{≤r}` commutes with `Π^{good}_r(B) ⊗ 1`. -/
theorem commute_diagProj_size_conj_goodProjW {X : Type} [Fintype X] (B : Finset (Pt n))
    (r k : ℕ) (T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ))) (hT : IsSelfAdjoint T)
    (hmap : ∀ v ∈ goodSpaceW X ℓ B r, T v ∈ goodSpaceW X ℓ B (r + k)) :
    Commute (diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) ∘L T ∘L
      diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ r)) (goodProjW X ℓ B r) := by
  set Q := diagProj (fun p : X × DbReg (regSize n ℓ) => totalSize p.2 ≤ r)
  set K := goodSpaceW X ℓ B r
  have hsa : IsSelfAdjoint (Q ∘L T ∘L Q) := by
    have e : ContinuousLinearMap.adjoint Q = Q := (isSelfAdjoint_diagProj _).adjoint_eq
    simpa only [e] using hT.adjoint_conj Q
  have keep (v) (hv : v ∈ K) : (Q ∘L T ∘L Q) v ∈ K :=
    diagProj_size_mem_goodSpaceW B r (r + k) (hmap _ (diagProj_size_mem_goodSpaceW B r r hv))
  change (Q ∘L T ∘L Q) ∘L K.starProjection = K.starProjection ∘L (Q ∘L T ∘L Q)
  symm
  ext1 ψ
  simp only [ContinuousLinearMap.comp_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (keep _ (K.starProjection_apply_mem ψ))
  intro w hw
  change inner ℂ ((Q ∘L T ∘L Q) ψ - (Q ∘L T ∘L Q) (K.starProjection ψ)) w = 0
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
  exact K.starProjection_inner_eq_zero ψ _ (keep w hw)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The truncated local term** `Π_{≤r} T_b Π_{≤r}` [WT26, proof of Proposition 4.12], with
`Π_{≤r}` the projector onto the databases with at most `r` records. -/
def truncTdiff (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) (r : ℕ) :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) ∘L Tdiff n W b ∘L
    diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r)

/-- The truncated local terms are self-adjoint. -/
theorem isSelfAdjoint_truncTdiff (b : EdgeClass ℓ) (r : ℕ) :
    IsSelfAdjoint (truncTdiff n W b r) := by
  have e : ContinuousLinearMap.adjoint
      (diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r)) =
      diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) :=
    (isSelfAdjoint_diagProj _).adjoint_eq
  unfold truncTdiff
  simpa only [e] using (isSelfAdjoint_Tdiff (n := n) (W := W) b).adjoint_conj
    (diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r))

/-- `T_b` vanishes off `Π^{src}_b`. -/
private theorem p412_Tdiff_srcProj (b : EdgeClass ℓ)
    (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Tdiff n W b (srcProj n W b ψ) = Tdiff n W b ψ := by
  have h := fun φ => congrArg (fun T => T φ) (Tdiff_src (n := n) (W := W) b)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h (srcProj n W b ψ), srcProj_srcProj, ← h ψ]

/-- `T_b` takes values in `Π^{src}_b`. -/
private theorem p412_srcProj_Tdiff (b : EdgeClass ℓ)
    (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    srcProj n W b (Tdiff n W b ψ) = Tdiff n W b ψ := by
  have h := fun φ => congrArg (fun T => T φ) (Tdiff_src (n := n) (W := W) b)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h ψ]
  exact srcProj_srcProj b _

/-- `Π_{≤r} T_b Π_{≤r}` acts inside `Π^{src}_b`. -/
theorem truncTdiff_src (b : EdgeClass ℓ) (r : ℕ) :
    truncTdiff n W b r = srcProj n W b * truncTdiff n W b r * srcProj n W b := by
  ext1 ψ
  simp only [mul_apply_eq_comp, truncTdiff, ContinuousLinearMap.comp_apply]
  rw [srcProj, p412_diagProj_diagProj_comm _ _ (Tdiff n W b _), ← srcProj,
    p412_srcProj_Tdiff, srcProj, p412_diagProj_diagProj_comm _ _ ψ, ← srcProj,
    p412_Tdiff_srcProj]

/-- The truncated local terms of different classes multiply to zero. -/
theorem truncTdiff_mul_truncTdiff {b c : EdgeClass ℓ} (h : b ≠ c) (r : ℕ) :
    truncTdiff n W b r * truncTdiff n W c r = 0 := by
  ext1 ψ
  simp only [mul_apply_eq_comp, truncTdiff, ContinuousLinearMap.comp_apply,
    zero_apply]
  rw [← p412_srcProj_Tdiff c, ← p412_Tdiff_srcProj b, srcProj,
    p412_diagProj_diagProj_comm _ _ (diagProj _ _),
    p412_diagProj_diagProj_comm _ _ (srcProj n W c _), ← srcProj]
  have h0 := congrArg (fun T => T (Tdiff n W c (diagProj
    (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) ψ))) (srcProj_mul_srcProj (n := n)
    (W := W) h)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
  rw [h0, map_zero, map_zero, map_zero, map_zero]

/-- `T_b` raises the record bound by at most `3`. -/
private theorem p412_supportedOn_Tdiff_le (b : EdgeClass ℓ) {s : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ s) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ s + 3) (Tdiff n W b ψ) := by
  have hdec : ψ = ∑ k ∈ Finset.range (s + 1),
      diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 = k) ψ := by
    ext p
    simp only [WithLp.ofLp_sum, Finset.sum_apply, diagProj_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hψ p (fun hp => h (Finset.mem_range.mpr (by omega)))
  rw [hdec, map_sum]
  refine supportedOn_sum _ _ fun k hk => ?_
  refine supportedOn_mono ?_ (supportedOn_Tdiff b (supportedOn_diagProj _ ψ))
  intro p hp
  have := Finset.mem_range.mp hk
  omega

omit [DecidableEq W] in
/-- On states with at most `r` records the cutoff acts as the identity. -/
private theorem p412_cut_eq_self {r : ℕ} {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ r) ψ) :
    diagProj (fun p : QB n W × DbReg (regSize n ℓ) => totalSize p.2 ≤ r) ψ = ψ :=
  diagProj_eq_self_of_supportedOn hψ fun _ h => h

/-- The truncated local terms agree with the local terms on states with at most `s` records,
`s + 3 ≤ r`. -/
theorem truncTdiff_apply_of_supportedOn (b : EdgeClass ℓ) {r s : ℕ} (hsr : s + 3 ≤ r)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ s) ψ) :
    truncTdiff n W b r ψ = Tdiff n W b ψ := by
  simp only [truncTdiff, ContinuousLinearMap.comp_apply]
  rw [p412_cut_eq_self (supportedOn_mono (fun p hp => by omega) hψ)]
  exact p412_cut_eq_self (supportedOn_mono (fun p hp => by omega) (p412_supportedOn_Tdiff_le b hψ))

/-- `‖Π_{≤r} T_b Π_{≤r}‖ ≤ 16/√|E_b|` if `4 (r + 4) ≤ |E_b|`. -/
theorem norm_truncTdiff_le (b : EdgeClass ℓ) {r : ℕ} (hr : 4 * (r + 4) ≤ regSize n ℓ (some b)) :
    ‖truncTdiff n W b r‖ ≤ 16 / Real.sqrt (regSize n ℓ (some b)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  simp only [truncTdiff, ContinuousLinearMap.comp_apply]
  exact (norm_diagProj_apply_le _ _).trans ((norm_Tdiff_le b hr (supportedOn_diagProj _ ψ)).trans
    (mul_le_mul_of_nonneg_left (norm_diagProj_apply_le _ _) (by positivity)))

/-- **[WT26, Lemma 2.1] for the truncated local terms**: `‖∑_b Π_{≤r} T_b Π_{≤r}‖ ≤ 4` if every
class has `4 (r + 4) ≤ |E_b|` and `16 ≤ |E_b|`. -/
theorem norm_sum_truncTdiff_le {r : ℕ} (hr : ∀ b : EdgeClass ℓ, 4 * (r + 4) ≤ regSize n ℓ (some b))
    (h16 : ∀ b : EdgeClass ℓ, 16 ≤ regSize n ℓ (some b)) :
    ‖∑ b : EdgeClass ℓ, truncTdiff n W b r‖ ≤ 4 := by
  rw [Operator.norm_sum_orthogonal_blocks (fun b => srcProj n W b) (fun b => truncTdiff n W b r)
    (fun b => p412_isStarProjection_diagProj _) (fun b c h => srcProj_mul_srcProj h)
    (fun b => truncTdiff_src b r)]
  refine Real.iSup_le (fun b => (norm_truncTdiff_le b (hr b)).trans ?_) (by norm_num)
  have h4 : (4 : ℝ) ≤ Real.sqrt (regSize n ℓ (some b)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 4 ^ 2 ≤ regSize n ℓ (some b) by have := h16 b; omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end

section
variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The per-class commutator budget for a small class: `‖T_b‖² ‖Π_r − Π_r(B_b)‖² ≤ 9·10⁶ r/N`
from `‖T_b‖ ≤ 16/√E`, `‖Π_r − Π_r(B_b)‖ ≤ 128 √(r C/N)` and `C ≤ 2E`. -/
private theorem p412_small_budget {a d E C r N : ℝ} (ha0 : 0 ≤ a) (hd0 : 0 ≤ d) (hE : 0 < E)
    (hN : 0 < N) (hr : 0 ≤ r) (hC0 : 0 ≤ C) (hC : C ≤ 2 * E) (ha : a ≤ 16 / Real.sqrt E)
    (hd : d ≤ 128 * Real.sqrt (r * C / N)) :
    a ^ 2 * d ^ 2 ≤ 9000000 * r / N := by
  have ha2 : a ^ 2 * E ≤ 256 := by
    have h1 : a ^ 2 ≤ (16 / Real.sqrt E) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    rw [div_pow, Real.sq_sqrt hE.le] at h1
    rw [le_div_iff₀ hE] at h1
    linarith
  have hd2 : d ^ 2 * N ≤ 16384 * (r * C) := by
    have h1 : d ^ 2 ≤ (128 * Real.sqrt (r * C / N)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h2 : d ^ 2 * N ≤ 128 ^ 2 * (r * C / N) * N := mul_le_mul_of_nonneg_right h1 hN.le
    rw [mul_assoc, div_mul_cancel₀ _ hN.ne'] at h2
    linarith
  rw [le_div_iff₀ hN]
  have hprod : (a ^ 2 * E) * (d ^ 2 * N) ≤ 256 * (16384 * (r * C)) :=
    mul_le_mul ha2 hd2 (by positivity) (by norm_num)
  have hrC : r * C ≤ r * (2 * E) := mul_le_mul_of_nonneg_left hC hr
  have key : (a ^ 2 * d ^ 2 * N) * E ≤ (9000000 * r) * E := by
    nlinarith
  exact le_of_mul_le_mul_right key hE

/-- The per-class commutator budget for a large class (`N < 64 r E`):
`‖T_b‖² ‖Π_r‖² ≤ 9·10⁶ r/N`. -/
private theorem p412_large_budget {a d E r N : ℝ} (ha0 : 0 ≤ a) (hd0 : 0 ≤ d) (hE : 0 < E)
    (hN : 0 < N) (hlarge : N < 64 * r * E) (ha : a ≤ 16 / Real.sqrt E) (hd : d ≤ 1) :
    a ^ 2 * d ^ 2 ≤ 9000000 * r / N := by
  have ha2 : a ^ 2 * E ≤ 256 := by
    have h1 : a ^ 2 ≤ (16 / Real.sqrt E) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    rw [div_pow, Real.sq_sqrt hE.le] at h1
    rw [le_div_iff₀ hE] at h1
    linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ hN]
  have key : (a ^ 2 * d ^ 2 * N) * E ≤ (9000000 * r) * E := by
    have h1 : a ^ 2 * d ^ 2 * E ≤ 256 := by nlinarith [sq_nonneg a]
    nlinarith
  exact le_of_mul_le_mul_right key hE

/-- The total commutator budget: `6 (ℓ + 1) · 9·10⁶ r/N ≤ (20000 η^{step}_t)²` for
`ℓ + 1 ≤ n` and `r ≤ 4 (t + 1)`. -/
private theorem p412_total_budget {t r : ℕ} (hℓ : ℓ + 1 ≤ n) (hr : r ≤ 4 * (t + 1)) :
    ((6 * (ℓ + 1) : ℕ) : ℝ) * (9000000 * r / 2 ^ n) ≤ (20000 * etaStep n ℓ t) ^ 2 := by
  have hη : etaStep n ℓ t ^ 2 = 1 / 2 ^ ℓ + (n : ℝ) * (t + 1) / 2 ^ n := by
    unfold etaStep
    rw [Real.sq_sqrt (by positivity)]
  rw [mul_pow, hη]
  have hℓ' : ((ℓ : ℝ) + 1) ≤ n := by exact_mod_cast hℓ
  have hr' : (r : ℝ) ≤ 4 * ((t : ℝ) + 1) := by exact_mod_cast hr
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((6 * (ℓ + 1) : ℕ) : ℝ) * (9000000 * r / 2 ^ n) ≤
      20000 ^ 2 * ((n : ℝ) * (t + 1) / 2 ^ n) := by
    push_cast
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_le_mul hℓ' hr' hr0 hn0]
  have h2 : (0 : ℝ) ≤ 20000 ^ 2 * (1 / 2 ^ ℓ) := by positivity
  nlinarith

/-- **The commutator of the good projector with the truncated local terms** [WT26, proof of
Proposition 4.12]: with `r = t + 4`, `‖[Π^{good}_r, ∑_b Π_{≤r} T_b Π_{≤r}]‖ ≤ 40000 η^{step}_t`,
by Lemma 2.3 with the comparison projectors `Π^{good}_r(B_b)` for the small classes
(`64 r |E_b| ≤ N`; Lemmas 4.10 and 4.11) and `0` for the large ones. -/
theorem norm_commutator_sum_truncTdiff_le {t : ℕ} (h : ExactSmall n ℓ t) :
    ‖goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 4) * (∑ b : EdgeClass ℓ, truncTdiff n W b (t + 4)) -
        (∑ b : EdgeClass ℓ, truncTdiff n W b (t + 4)) *
          goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 4)‖ ≤ 40000 * etaStep n ℓ t := by
  obtain ⟨hs, hE16, hbd⟩ := h
  obtain ⟨hn, hℓ2, hℓn, -, -, hlift⟩ := id hs
  set r := t + 4 with hr
  set P := goodProjW (QB n W) ℓ (bdPts n ℓ) r with hP
  set Pb : EdgeClass ℓ → EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) := fun b =>
    if 64 * r * (edgeSet n ℓ b).card ≤ 2 ^ n then goodProjW (QB n W) ℓ (classBd n ℓ b) r
    else 0 with hPb
  have hEb : ∀ b : EdgeClass ℓ, 4 * (r + 4) ≤ regSize n ℓ (some b) := fun b => by
    have := card_edgeSet_ge hn hℓ2 hℓn b
    change _ ≤ (edgeSet n ℓ b).card
    omega
  have hcomm : ∀ b, Commute (truncTdiff n W b r) (Pb b) := fun b => by
    simp only [hPb]
    split_ifs with hsmall
    · have hw := disjoint_classPts_weldPts_of_small hn hℓ2 hℓn (show 1 ≤ r by omega) hsmall
      exact commute_diagProj_size_conj_goodProjW (classBd n ℓ b) r 3 (Tdiff n W b)
        (isSelfAdjoint_Tdiff b) (fun v hv => lemma_4_11 hn hℓ2 hℓn hw hv)
    · exact Commute.zero_right _
  have hmain := Operator.norm_commutator_sum_le (fun b => truncTdiff n W b r) P Pb
    (fun b => isSelfAdjoint_truncTdiff b r) (fun b c hbc => truncTdiff_mul_truncTdiff hbc r)
    isStarProjection_starProjection
    (fun b => by
      simp only [hPb]
      split_ifs
      · exact isStarProjection_starProjection
      · exact IsStarProjection.zero _)
    hcomm
  refine hmain.trans ?_
  -- per-class bound
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hclass : ∀ b : EdgeClass ℓ, ‖truncTdiff n W b r‖ ^ 2 * ‖P - Pb b‖ ^ 2 ≤
      9000000 * r / 2 ^ n := fun b => by
    have hEpos : (0 : ℝ) < (edgeSet n ℓ b).card := by
      have := hEb b
      change _ ≤ (edgeSet n ℓ b).card at this
      exact_mod_cast (show 0 < (edgeSet n ℓ b).card by omega)
    have hT := norm_truncTdiff_le (W := W) b (hEb b)
    change _ ≤ 16 / Real.sqrt ((edgeSet n ℓ b).card : ℝ) at hT
    by_cases hsmall : 64 * r * (edgeSet n ℓ b).card ≤ 2 ^ n
    · have hw := disjoint_classPts_weldPts_of_small hn hℓ2 hℓn (show 1 ≤ r by omega) hsmall
      have hC := card_classPts_le_two_mul (n := n) (by omega : ℓ + 2 ≤ n) b
      have h56 : 16 * r * (bdPts n ℓ ∪ classPts (n := n) b).card ≤ 2 ^ n := by
        have hh := Finset.card_union_le (bdPts n ℓ) (classPts (n := n) b)
        have hBr : 32 * r * (bdPts n ℓ).card ≤ 2 ^ n :=
          (Nat.mul_le_mul_right _ (by omega : 32 * r ≤ 32 * (t + 7))).trans hbd
        calc
          _ ≤ 16 * r * ((bdPts n ℓ).card + 2 * (edgeSet n ℓ b).card) := by gcongr; omega
          _ ≤ _ := by nlinarith
      have hl : 512 * (n + 1) * r ^ 3 ≤ 2 ^ n :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : r ≤ t + 7 + 1) 3)).trans hlift
      have hd := lemma_4_10 (X := QB n W) hn hℓ2 hℓn (isBdSet_bdPts_of_range hℓ2 hℓn)
        (classPts_subset_regionPts_sdiff (by omega) hw) h56 hl
      have hPbb : Pb b = goodProjW (QB n W) ℓ (bdPts n ℓ ∪ classPts (n := n) b) r := by
        simp only [hPb, hsmall, ↓reduceIte, classBd]
      rw [hPbb]
      exact p412_small_budget (norm_nonneg _) (norm_nonneg _) hEpos hNpos (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (by exact_mod_cast hC) hT hd
    · have hPbb : Pb b = 0 := by simp only [hPb, hsmall, ↓reduceIte]
      rw [hPbb, sub_zero]
      have hlarge : (2 : ℝ) ^ n < 64 * r * (edgeSet n ℓ b).card := by
        exact_mod_cast (lt_of_not_ge hsmall)
      exact p412_large_budget (norm_nonneg _) (norm_nonneg _) hEpos hNpos hlarge hT
        (by simp only [hP, goodProjW]; exact Submodule.starProjection_norm_le _)
  have hsum : ∑ b : EdgeClass ℓ, ‖truncTdiff n W b r‖ ^ 2 * ‖P - Pb b‖ ^ 2 ≤
      ((6 * (ℓ + 1) : ℕ) : ℝ) * (9000000 * r / 2 ^ n) := by
    refine (Finset.sum_le_sum fun b _ => hclass b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_edgeClass, nsmul_eq_mul]
  have hbudget := p412_total_budget (n := n) (ℓ := ℓ) (t := t) (r := r) (by omega) (by omega)
  have hη : 0 ≤ etaStep n ℓ t := Real.sqrt_nonneg _
  have hsq : Real.sqrt (∑ b : EdgeClass ℓ, ‖truncTdiff n W b r‖ ^ 2 * ‖P - Pb b‖ ^ 2) ≤
      20000 * etaStep n ℓ t := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hsum.trans hbudget
  linarith

end

section

variable {n ℓ : ℕ}

variable {W : Type} [Fintype W] [DecidableEq W]

end

end

/-- `ExactSmall` is antitone in the record count. -/
theorem ExactSmall.mono {t t' : ℕ} (h : ExactSmall n ℓ t') (ht : t ≤ t') : ExactSmall n ℓ t := by
  obtain ⟨hs, hclass, hbd⟩ := h
  exact ⟨hs.mono (by omega), by omega, (by gcongr : 32 * (t + 7) * (bdPts n ℓ).card ≤
    32 * (t' + 7) * (bdPts n ℓ).card).trans hbd⟩

/-- **(49) gives `ExactSmall` at every step of the query**: at every record count `t ≤ 6q`. -/
theorem exactSmall_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h : Eq49 n ℓ q) (ht : t ≤ 6 * q) : ExactSmall n ℓ t := by
  have hstep := stepSmall_succ_of_eq49 (t := t + 6) hn hℓ2 hℓn h (by omega)
  obtain ⟨ha, hb⟩ := h
  have hpow : 2 ^ (n - ℓ) = 2 ^ (n - ℓ - 1) * 2 := by
    conv_lhs => rw [show n - ℓ = (n - ℓ - 1) + 1 by omega, pow_succ]
  refine ⟨hstep, by omega, ?_⟩
  rw [card_bdPts hn hℓ2 hℓn]
  calc
    _ ≤ 32 * (7 * (q + 1)) * (9 * 2 ^ (n - ℓ - 1)) := by gcongr; omega
    _ = 1008 * ((q + 1) * 2 ^ (n - ℓ)) := by rw [hpow]; ring
    _ ≤ _ := by omega

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **[WT26, Proposition 4.12]**: the exact compressed oracle `cpWT^` moves `G(t)` into `G(t + 6)`
up to `10⁵ η^{step}_t`. -/
theorem proposition_4_12 {t : ℕ} (h : ExactSmall n ℓ t) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L exactWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 100000 * etaStep n ℓ t := by
  obtain ⟨hs, hE16, -⟩ := id h
  obtain ⟨hn, hℓ2, hℓn, h8, -, -⟩ := id hs
  have hEb : ∀ b : EdgeClass ℓ, 4 * (t + 4 + 4) ≤ regSize n ℓ (some b) := fun b => by
    have := card_edgeSet_ge hn hℓ2 hℓn b
    change _ ≤ (edgeSet n ℓ b).card
    omega
  have h16 : ∀ b : EdgeClass ℓ, 16 ≤ regSize n ℓ (some b) := fun b => by
    have := card_edgeSet_ge hn hℓ2 hℓn b
    change _ ≤ (edgeSet n ℓ b).card
    omega
  have hM : 4 * (t + 6) ≤ labelMax n := by
    have hp : 2 ^ (n - ℓ) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold labelMax
    omega
  have hmono : Monotone fun s => goodSpaceW (QB n W) ℓ (bdPts n ℓ) s := fun s s' hss' v hv =>
    mem_goodSpaceW_iff.mpr fun x => goodSpace_mono _ hss' (mem_goodSpaceW_iff.mp hv x)
  have h38 : ∀ v ∈ goodSpaceW (QB n W) ℓ (bdPts n ℓ) t,
      ‖exactWT n ℓ W v - cpWT n ℓ W v - invLabelComp n ℓ W
        ((∑ b : EdgeClass ℓ, truncTdiff n W b (t + 4)) (invLabelComp n ℓ W v))‖ ≤
        30 / 2 ^ n * ‖v‖ := fun v hv => by
    have hfix : goodProjW (QB n W) ℓ (bdPts n ℓ) t v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    have hvs : SupportedOn (fun p => totalSize p.2 ≤ t) v := by
      rw [supportedOn_iff_diagProj, ← hfix]
      exact congrArg (fun T => T v) (diagProj_size_comp_goodProjW (bdPts n ℓ) t)
    have hsum : (∑ b : EdgeClass ℓ, truncTdiff n W b (t + 4)) (invLabelComp n ℓ W v) =
        ∑ b, Tdiff n W b (invLabelComp n ℓ W v) := by
      rw [sum_apply]
      exact Finset.sum_congr rfl fun b _ =>
        truncTdiff_apply_of_supportedOn b (s := t + 1) (by omega) (supportedOn_invLabelComp hvs)
    rw [hsum]
    exact lemma_3_8 (by omega) hM hvs
  have hA := p412_assemble (fun s => goodSpaceW (QB n W) ℓ (bdPts n ℓ) s) hmono
    (exactWT n ℓ W) (cpWT n ℓ W) (invLabelComp n ℓ W)
    (∑ b : EdgeClass ℓ, truncTdiff n W b (t + 4)) norm_invLabelComp (t := t)
    (r := t + 4) (by omega) (by omega) (by positivity)
    (theorem_4_9 (hs.mono (by omega))) h38
    (lemma_4_7 (hs.mono (by omega))) (lemma_4_7 (t := t + 4) (hs.mono (by omega)))
    (norm_sum_truncTdiff_le hEb h16) (norm_commutator_sum_truncTdiff_le h)
  refine hA.trans ?_
  -- the constants
  have hη : 0 ≤ etaStep n ℓ t := Real.sqrt_nonneg _
  have hlab := sqrt_labelMax_le_etaStep (ℓ := ℓ) (t := t) hn
  have hsq : Real.sqrt ((t : ℝ) / labelMax n) ≤ Real.sqrt (((t + 4 : ℕ) : ℝ) / labelMax n) := by
    apply Real.sqrt_le_sqrt
    gcongr
    exact_mod_cast (show t ≤ t + 4 by omega)
  have hcast : Real.sqrt (((t + 4 : ℕ) : ℝ) / labelMax n) =
      Real.sqrt (((t : ℝ) + 4) / labelMax n) := by
    push_cast
    rfl
  rw [hcast] at hsq
  have h30 : 30 / (2 : ℝ) ^ n ≤ etaStep n ℓ t := by
    have hN : (65536 : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (show (2 : ℕ) ^ 16 ≤ 2 ^ n from
        Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    unfold etaStep
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (30 / (2 : ℝ) ^ n) ^ 2 ≤ (n : ℝ) * (t + 1) / 2 ^ n := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h2 : (16 : ℝ) * 2 ^ n ≤ (n : ℝ) * (t + 1) * 2 ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      nlinarith
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ ℓ := by positivity
    linarith
  rw [hcast]
  nlinarith

/-- **[WT26, Proposition 4.12]** as stated in the paper: for `t ≤ 6q` under (49). -/
theorem proposition_4_12_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h : Eq49 n ℓ q) (ht : t ≤ 6 * q) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L exactWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 100000 * etaStep n ℓ t := by
  exact proposition_4_12 (exactSmall_of_eq49 hn hℓ2 hℓn h ht)

end QuantumQueryProblems.WeldedTrees.Good
