import QuantumQueryProblems.Triangle.Lower.Degrees
import QuantumQueryComplexity.Quantum.Records.CommonBlock
import QuantumQueryComplexity.Quantum.Records.MovingDifference

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Star averages and Lemma 5.4

The averaging operators of Cornelissen–Gilani–Zhou [CGZ, Section 5.2] for the triangle-free
distribution `μ₋`.  All conditional differences `Dᵢ` are those of `μ₋`
(`(negDist G q).condDiff i`).

* `L_w = ∑_{i ∈ st(w)} Dᵢ` (`starOp`), which is the library's `CondBern.blockOp` for the star.
* `H_T = ∑_{w ∈ V(T)} L_w = ∑ᵢ h_T(i) Dᵢ` with `h_T(i) = |i ∩ V(T)|` (`hT`, `triOp`, (5.14)).
* `F_w = (I + L_w/R)⁻¹` (`starAvg`) and `F_T = (I + H_T/R)⁻¹` (`triAvg`).

`H_T ⪰ L_w` for `w ∈ V(T)`, so `F_T² ⪯ F_T ⪯ F_w` (5.15), and therefore
`‖F_T Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` (5.20).

**Lemma 5.4.**
* (5.18) applies the library's Lemma 4.5 (`CondBern.lemma_4_5`) to the block `st(w)`.  Its good
  event is that **the graph outside the star** has maximum degree at most `d₀`.  This event is
  determined outside the star, and it bounds the interaction counts `N_{i,st(w)}` by `d₀`
  uniformly over all permitted assignments inside the star.
* (5.19) applies the library's Lemma 4.6 (`CondBern.lemma_4_6`) with weights `h_T` and
  `wmax = 3Δ`.  Its good event is that **the full sampled graph** has `d* ≤ d₀`.

The two events are different, as CGZ's Figure 4 illustrates.  Both fail with probability at most
any `b ≥ μ₋(d* > d₀)`, for instance `bExc G q` by (5.17).  The paper's `τ² = 144p²Δ²b` is
written out in full.

## Main results

* `triOp_eq_sum_starOp` — (5.14).
* `triAvg_le_starAvg`, `triAvg_sq_le_triAvg` — (5.15).
* `jNormSq_triAvg_condDiff_le` — (5.20).
* `lemma_5_4_star` — **(5.18)**:
  `∑_{i∈st(w)} ⟨Dᵢf, F_w Dᵢf⟩ ≤ 3R‖f‖² + Δb‖f‖∞²`.
* `lemma_5_4_move` — **(5.19)**: `‖DᵢF_T f‖² ≤ 4‖F_TDᵢf‖² + (p/R)‖f‖² + (4τ²/R²)‖f‖∞²`.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity
open scoped Matrix MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : Density) {A : Type} [Fintype A] [DecidableEq A]

/-! ## Weights and operators -/

/-- **The weight** `h_T(i) = |i ∩ V(T)|`: the number of endpoints of the edge `i` in `T`. -/
def hT (T : Tri G) (i : Coord G) : ℝ := ((T.1.filter fun v => v ∈ (i.1 : Sym2 V)).card : ℝ)

theorem hT_nonneg (T : Tri G) (i : Coord G) : 0 ≤ hT G T i := Nat.cast_nonneg _

theorem hT_le_two (T : Tri G) (i : Coord G) : hT G T i ≤ 2 := by
  obtain ⟨e, he⟩ := i
  induction e using Sym2.ind with | h a b => ?_
  have h : (T.1.filter fun v => v ∈ (s(a, b) : Sym2 V)).card ≤ 2 := by
    calc _ ≤ ({a, b} : Finset V).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter, Sym2.mem_iff] at hv
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact hv.2
      _ ≤ 2 := Finset.card_le_two
  unfold hT
  exact_mod_cast h

private lemma tri_card (T : Tri G) : T.1.card = 3 :=
  (SimpleGraph.mem_cliqueFinset_iff.mp T.2).card_eq

private lemma hT_eq_sum (T : Tri G) (i : Coord G) :
    hT G T i = ∑ v ∈ T.1, if v ∈ (i.1 : Sym2 V) then (1 : ℝ) else 0 := by
  rw [hT, Finset.sum_boole]

/-- `∑ᵢ h_T(i) ≤ 3Δ`. -/
theorem sum_hT_le (T : Tri G) : ∑ i, hT G T i ≤ 3 * G.maxDegree := by
  calc ∑ i, hT G T i
        = ∑ v ∈ T.1, ∑ i : Coord G, if v ∈ (i.1 : Sym2 V) then (1 : ℝ) else 0 := by
          simp_rw [hT_eq_sum]
          exact Finset.sum_comm
    _ = ∑ v ∈ T.1, (G.degree v : ℝ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_boole, ← card_star]
          rfl
    _ ≤ ∑ _v ∈ T.1, (G.maxDegree : ℝ) :=
          Finset.sum_le_sum fun v _ => by exact_mod_cast G.degree_le_maxDegree v
    _ = 3 * G.maxDegree := by
          rw [Finset.sum_const, tri_card, nsmul_eq_mul]
          norm_num

/-- **The star operator** `L_w = ∑_{i ∈ st(w)} Dᵢ`. -/
noncomputable def starOp (w : V) : Matrix (negDist G q).Supp (negDist G q).Supp ℂ :=
  (negCB G q).blockOp (star G w)

/-- **The triangle operator** `H_T = ∑ᵢ h_T(i) Dᵢ`. -/
noncomputable def triOp (T : Tri G) : Matrix (negDist G q).Supp (negDist G q).Supp ℂ :=
  (negDist G q).varOp (hT G T)

/-- **(5.14)**: `H_T = ∑_{w ∈ V(T)} L_w`. -/
theorem triOp_eq_sum_starOp (T : Tri G) : triOp G q T = ∑ w ∈ T.1, starOp G q w := by
  unfold triOp starOp FinDist.varOp CondBern.blockOp star negDist
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, hT, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]

/-- **The star average** `F_w = (I + L_w/R)⁻¹`. -/
noncomputable def starAvg (R : ℝ) (w : V) : Matrix (negDist G q).Supp (negDist G q).Supp ℂ :=
  resolvent R (starOp G q w)

/-- **The triangle average** `F_T = (I + H_T/R)⁻¹`. -/
noncomputable def triAvg (R : ℝ) (T : Tri G) : Matrix (negDist G q).Supp (negDist G q).Supp ℂ :=
  resolvent R (triOp G q T)

/-! ## Comparison of averages -/

variable {R : ℝ}

private lemma starOp_nonneg (w : V) : 0 ≤ starOp G q w :=
  (negCB G q).blockOp_nonneg (star G w)

/-- **(5.15)**: `F_T ⪯ F_w` for every vertex `w` of `T`. -/
theorem triAvg_le_starAvg (hR : 0 < R) (T : Tri G) {w : V} (hw : w ∈ T.1) :
    triAvg G q R T ≤ starAvg G q R w := by
  unfold triAvg starAvg
  refine resolvent_le_resolvent hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg G q w)) ?_
  rw [triOp_eq_sum_starOp, ← Finset.add_sum_erase _ _ hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => starOp_nonneg G q v)

/-- **(5.15)**: `F_T² ⪯ F_T`. -/
theorem triAvg_sq_le_triAvg (hR : 0 < R) (T : Tri G) :
    triAvg G q R T * triAvg G q R T ≤ triAvg G q R T :=
  resolvent_sq_le hR (FinDist.varOp_posSemidef (hT_nonneg G T))

/-- The star quadratic forms are nonnegative: `⟨g, F_w g⟩ ≥ 0`. -/
theorem jInner_starAvg_nonneg (hR : 0 < R) (w : V) (g : JVec (negDist G q).Supp A) :
    0 ≤ (jInner g (starAvg G q R w * g)).re :=
  jInner_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
    (resolvent_posDef hR (Matrix.nonneg_iff_posSemidef.mp (starOp_nonneg G q w))).posSemidef) g

/-- **(5.20)**: `‖F_T Dᵢ f‖² ≤ ⟨Dᵢ f, F_w Dᵢ f⟩` for every vertex `w` of `T` and every
coordinate `i`. -/
theorem jNormSq_triAvg_condDiff_le (hR : 0 < R) (T : Tri G) {w : V} (hw : w ∈ T.1)
    (i : Coord G) (f : JVec (negDist G q).Supp A) :
    jNormSq (triAvg G q R T * ((negDist G q).condDiff i * f))
      ≤ (jInner ((negDist G q).condDiff i * f)
          (starAvg G q R w * ((negDist G q).condDiff i * f))).re := by
  have hH := FinDist.varOp_posSemidef (ρ := negDist G q) (hT_nonneg G T)
  apply jNormSq_mul_le
  unfold triAvg triOp
  rw [(resolvent_isHermitian hR hH).eq]
  exact (triAvg_sq_le_triAvg G q hR T).trans (triAvg_le_starAvg G q hR T hw)

/-! ## Lemma 5.4 -/

section Helpers

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

private lemma probOf_mono (ρ : FinDist Ω) {s t : Ω → Prop} [DecidablePred s] [DecidablePred t]
    (h : ∀ ω, s ω → t ω) : ρ.probOf s ≤ ρ.probOf t := by
  unfold FinDist.probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hs : s ω
  · rw [ite_eq_left hs, ite_eq_left (h ω hs)]
  · rw [ite_eq_right hs]
    split_ifs
    exacts [ρ.mass_nonneg ω, le_rfl]

end Helpers

private lemma exists_eq_mk (e : Sym2 V) : ∃ c d, e = s(c, d) := by
  induction e using Sym2.ind with | h c d => exact ⟨c, d, rfl⟩

private lemma ne_of_coord {i : Coord G} {a b : V} (hi : i.1 = s(a, b)) : a ≠ b := by
  have h := i.2
  rw [hi] at h
  exact G.ne_of_adj (by simpa using h)

/-- The candidate behind an interaction: `i, j ∈ triEdges T` for some `T`. -/
private lemma interact_tri {i j : Coord G} {x : Coord G → Bool}
    (h : (negCB G q).Interact i j x) :
    ∃ T : Tri G, (∀ v ∈ (i.1 : Sym2 V), v ∈ T.1) ∧ (∀ v ∈ (j.1 : Sym2 V), v ∈ T.1) ∧
      ∀ k : Coord G, (∀ v ∈ (k.1 : Sym2 V), v ∈ T.1) → k ≠ i → k ≠ j → x k = true := by
  obtain ⟨C, hC, hiC, hjC, hall⟩ := h
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨T, (Finset.mem_filter.mp hiC).2, (Finset.mem_filter.mp hjC).2, fun k hk => ?_⟩
  exact hall k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

/-- Two interacting coordinates `i = {a, b}` and `j = {a, c}` sharing the vertex `a` close a
triangle whose third edge `{b, c}` is present. -/
private lemma interact_third {i j : Coord G} {x : Coord G → Bool} (hji : j ≠ i)
    (h : (negCB G q).Interact i j x) {a b c : V} (hi : i.1 = s(a, b)) (hj : j.1 = s(a, c)) :
    ∃ k : Coord G, k.1 = s(b, c) ∧ x k = true := by
  obtain ⟨T, hiT, hjT, hall⟩ := interact_tri G q h
  rw [hi] at hiT
  rw [hj] at hjT
  have hbT := hiT b (Sym2.mem_mk_right a b)
  have hcT := hjT c (Sym2.mem_mk_right a c)
  have hab := ne_of_coord G hi
  have hac := ne_of_coord G hj
  have hbc : b ≠ c := by
    rintro rfl
    exact hji (Subtype.ext (hj.trans hi.symm))
  have hadj : G.Adj b c := (SimpleGraph.mem_cliqueFinset_iff.mp T.2).isClique hbT hcT hbc
  have hmem : s(b, c) ∈ G.edgeFinset := by simpa using hadj
  refine ⟨⟨s(b, c), hmem⟩, rfl, hall _ ?_ ?_ ?_⟩
  · intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · intro hk
    have := congrArg Subtype.val hk
    simp only [hi] at this
    rw [Sym2.eq_swap, Sym2.congr_left] at this
    exact hac this.symm
  · intro hk
    have := congrArg Subtype.val hk
    simp only [hj] at this
    rw [Sym2.congr_left] at this
    exact hab this.symm

/-- A coordinate interacting with `i = {u, v}` contains `u` or `v`. -/
private lemma interact_mem {i j : Coord G} {x : Coord G → Bool}
    (h : (negCB G q).Interact i j x) {u v : V} (hi : i.1 = s(u, v)) :
    u ∈ (j.1 : Sym2 V) ∨ v ∈ (j.1 : Sym2 V) := by
  obtain ⟨T, hiT, hjT, -⟩ := interact_tri G q h
  obtain ⟨c, d, hj⟩ := exists_eq_mk j.1
  rw [hi] at hiT
  rw [hj] at hjT ⊢
  have huv := ne_of_coord G hi
  have hcd := ne_of_coord G hj
  by_contra hcon
  simp only [Sym2.mem_iff, not_or] at hcon
  obtain ⟨⟨huc, hud⟩, hvc, hvd⟩ := hcon
  have hsub : ({u, v, c, d} : Finset V) ⊆ T.1 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [hiT _ (Sym2.mem_mk_left _ _), hiT _ (Sym2.mem_mk_right _ _),
      hjT _ (Sym2.mem_mk_left _ _), hjT _ (Sym2.mem_mk_right _ _)]
  have hcard := Finset.card_le_card hsub
  rw [tri_card, Finset.card_insert_of_notMem (by simp [huv, huc, hud]),
    Finset.card_insert_of_notMem (by simp [hvc, hvd]), Finset.card_pair hcd] at hcard
  omega

/-- **The interaction count.**  The coordinates `j ≠ i` interacting with `i = {a, b}` in `x`
and containing `a` inject into the present edges at `b` of any `y` that keeps the edges of `x`
avoiding `a`. -/
private lemma card_interact_le {i : Coord G} {a b : V} (hi : i.1 = s(a, b))
    (x y : Coord G → Bool) (hy : ∀ k : Coord G, x k = true → a ∉ (k.1 : Sym2 V) → y k = true)
    (S : Finset (Coord G))
    (hS : ∀ j ∈ S, j ≠ i ∧ (negCB G q).Interact i j x ∧ a ∈ (j.1 : Sym2 V)) :
    S.card ≤ degIn G y b := by
  have hab := ne_of_coord G hi
  have hother : ∀ j ∈ S, ∃ c, j.1 = s(a, c) ∧ a ≠ c := fun j hj => by
    obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp (hS j hj).2.2
    exact ⟨c, hc, ne_of_coord G hc⟩
  have hmap : ∀ j ∈ S, ∀ c, j.1 = s(a, c) → a ≠ c →
      (j.1.map fun z => if z = a then b else z) = s(b, c) := by
    intro j _ c hc hac
    rw [hc, Sym2.map_mk, ite_eq_left rfl, ite_eq_right (Ne.symm hac)]
  calc S.card
      ≤ (((star G b).filter fun k => y k = true).image Subtype.val).card := by
        refine Finset.card_le_card_of_injOn (fun j : Coord G => j.1.map fun z => if z = a then b
          else z) ?_ ?_
        · intro j hj
          obtain ⟨hji, hint, -⟩ := hS j hj
          obtain ⟨c, hc, hac⟩ := hother j hj
          obtain ⟨k, hk, hxk⟩ := interact_third G q hji hint hi hc
          have hak : a ∉ (k.1 : Sym2 V) := by
            rw [hk, Sym2.mem_iff, not_or]
            exact ⟨hab, hac⟩
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨k, Finset.mem_filter.mpr ⟨?_, hy k hxk hak⟩, ?_⟩
          · rw [star, Finset.mem_filter, hk]
            exact ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
          · rw [hk]
            exact (hmap j hj c hc hac).symm
        · intro j hj j' hj' hjj
          obtain ⟨c, hc, hac⟩ := hother j hj
          obtain ⟨c', hc', hac'⟩ := hother j' hj'
          have h' : s(b, c) = s(b, c') := by
            rw [← hmap j hj c hc hac, ← hmap j' hj' c' hc' hac']
            exact hjj
          rw [Sym2.congr_right] at h'
          exact Subtype.ext (by rw [hc, hc', h'])
    _ ≤ ((star G b).filter fun k => y k = true).card := Finset.card_image_le
    _ = degIn G y b := rfl

private lemma degIn_le_maxDegIn (x : Coord G → Bool) (v : V) : degIn G x v ≤ maxDegIn G x :=
  Finset.le_sup (f := fun w => degIn G x w) (Finset.mem_univ v)

/-- `x` with the edges of the star `st(w)` removed: the graph outside the star. -/
private def outStar (w : V) (x : Coord G → Bool) : Coord G → Bool :=
  fun k => if k ∈ star G w then false else x k

private lemma maxDegIn_outStar_le (w : V) (x : Coord G → Bool) :
    maxDegIn G (outStar G w x) ≤ maxDegIn G x := by
  refine Finset.sup_mono_fun fun v _ => Finset.card_le_card fun k hk => ?_
  rw [Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have h := hk.2
  unfold outStar at h
  split_ifs at h
  exact h

/-- **Lemma 5.4, (5.18) (bounds for star averages).**  Assume `Δp ≥ 1`, `100Δp² ≤ 1`, and
`μ₋(d* > d₀) ≤ b`.  For every vertex `w`, every `R > 0` and every negative joint vector `f`,
`∑_{i∈st(w)} ⟨Dᵢf, F_w Dᵢf⟩ ≤ 3R‖f‖² + Δb‖f‖∞²`. -/
theorem lemma_5_4_star (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (w : V) (hR : 0 < R)
    (f : JVec (negDist G q).Supp A) :
    ∑ i ∈ star G w, (jInner ((negDist G q).condDiff i * f)
        (starAvg G q R w * ((negDist G q).condDiff i * f))).re
      ≤ 3 * R * jNormSq f + G.maxDegree * b * (negDist G q).infNormSq f := by
  -- the good event: the graph outside the star has maximum degree at most `d₀`
  have hG : ∀ x y : Coord G → Bool, (∀ k ∉ star G w, x k = y k) →
      (maxDegIn G (outStar G w x) ≤ d0 G q ↔ maxDegIn G (outStar G w y) ≤ d0 G q) := by
    intro x y hxy
    have : outStar G w x = outStar G w y := by
      funext k
      unfold outStar
      split_ifs with hk
      · rfl
      · exact hxy k hk
    rw [this]
  have hb' : (negCB G q).dist.prob (Finset.univ.filter fun x : (negCB G q).dist.Supp =>
      ¬ maxDegIn G (outStar G w x.1) ≤ d0 G q) ≤ b := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn G (outStar G w x) ≤ d0 G q)]
    refine le_trans (probOf_mono _ fun x hx => ?_) hb
    exact lt_of_lt_of_le (not_le.mp hx) (maxDegIn_outStar_le G w x)
  have hpd : (negCB G q).p * (d0 G q : ℝ) ≤ 1 / 10 := by
    have := p_mul_d0_le G q h1 h2
    change q.p * (d0 G q : ℝ) ≤ 1 / 10
    linarith
  have hN : ∀ i ∈ star G w, ∀ x : (negCB G q).dist.Supp,
      maxDegIn G (outStar G w x.1) ≤ d0 G q →
        (negCB G q).blockInteract (star G w) i x.1 ≤ d0 G q := by
    intro i hi x hx
    have hwi : w ∈ (i.1 : Sym2 V) := (Finset.mem_filter.mp hi).2
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hwi
    unfold CondBern.blockInteract
    rw [Finset.sum_boole]
    have hcard := card_interact_le G q hu x.1 (outStar G w x.1) (fun k hxk hwk => by
        unfold outStar
        rw [ite_eq_right (fun hk : k ∈ star G w => hwk (Finset.mem_filter.mp hk).2)]
        exact hxk)
      (((star G w).erase i).filter fun j => (negCB G q).Interact i j x.1) (fun j hj => by
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        exact ⟨hj.1.1, hj.2, (Finset.mem_filter.mp hj.1.2).2⟩)
    exact_mod_cast (hcard.trans (degIn_le_maxDegIn G _ u)).trans hx
  have key : ∑ i ∈ star G w, (jInner ((negDist G q).condDiff i * f)
        (starAvg G q R w * ((negDist G q).condDiff i * f))).re
      ≤ 3 * R * jNormSq f + (star G w).card * b * (negDist G q).infNormSq f :=
    ((negCB G q).lemma_4_5 (star G w) (fun x => maxDegIn G (outStar G w x) ≤ d0 G q) hG hb'
      (Nat.cast_nonneg _) hpd hN (fun _ => (negCB G q).blockOp (star G w)) (fun _ _ => le_rfl)
      hR f).2
  refine key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (((negDist G q).probOf_nonneg _).trans hb))
    (Real.iSup_nonneg fun x => qNormSq_nonneg _)))
  rw [card_star]
  exact_mod_cast G.degree_le_maxDegree w

/-- **Lemma 5.4, (5.19) (moving a difference through a triangle average).**  Under the same
hypotheses, with `τ² = 144p²Δ²b`, for every candidate `T`, coordinate `i`, `R ≥ 1` and negative
joint vector `f`, `‖DᵢF_T f‖² ≤ 4‖F_TDᵢf‖² + (p/R)‖f‖² + (4τ²/R²)‖f‖∞²`. -/
theorem lemma_5_4_move (h1 : 1 ≤ (G.maxDegree : ℝ) * q.p)
    (h2 : 100 * (G.maxDegree : ℝ) * q.p ^ 2 ≤ 1) {b : ℝ}
    (hb : (negDist G q).probOf (fun x => d0 G q < maxDegIn G x) ≤ b) (T : Tri G) (i : Coord G)
    (hR : 1 ≤ R) (f : JVec (negDist G q).Supp A) :
    jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
      ≤ 4 * jNormSq (triAvg G q R T * ((negDist G q).condDiff i * f))
        + q.p / R * jNormSq f
        + 4 * (144 * q.p ^ 2 * (G.maxDegree : ℝ) ^ 2 * b) / R ^ 2
          * (negDist G q).infNormSq f := by
  have hp : (negCB G q).p = q.p := rfl
  have hΔ : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
  have hp100 : q.p ≤ 1 / 100 := by nlinarith [q.pos]
  have hd0 := d0_le G q h1
  have hpd0 := p_mul_d0_le G q h1 h2
  have hb' : (negCB G q).dist.prob (Finset.univ.filter fun x : (negCB G q).dist.Supp =>
      ¬ maxDegIn G x.1 ≤ d0 G q) ≤ b := by
    rw [FinDist.prob_filter_eq_probOf _ (fun x => ¬ maxDegIn G x ≤ d0 G q)]
    exact le_trans (probOf_mono _ fun x hx => not_le.mp hx) hb
  have hd : ∀ x : (negCB G q).dist.Supp, maxDegIn G x.1 ≤ d0 G q →
      ∑ j ∈ Finset.univ.erase i, hT G T j * (if (negCB G q).Interact i j x.1 then 1 else 0)
        ≤ 4 * (d0 G q : ℝ) := by
    intro x hx
    obtain ⟨u, v, hi⟩ := exists_eq_mk i.1
    set S := (Finset.univ.erase i).filter fun j => (negCB G q).Interact i j x.1 with hS
    have hSmem : ∀ j ∈ S, j ≠ i ∧ (negCB G q).Interact i j x.1 := fun j hj => by
      rw [hS, Finset.mem_filter, Finset.mem_erase] at hj
      exact ⟨hj.1.1, hj.2⟩
    have hu := card_interact_le G q hi x.1 x.1 (fun _ h _ => h) (S.filter fun j => u ∈ j.1)
      fun j hj => by
        rw [Finset.mem_filter] at hj
        exact ⟨(hSmem j hj.1).1, (hSmem j hj.1).2, hj.2⟩
    have hv := card_interact_le G q (hi.trans Sym2.eq_swap) x.1 x.1 (fun _ h _ => h)
      (S.filter fun j => v ∈ j.1) fun j hj => by
        rw [Finset.mem_filter] at hj
        exact ⟨(hSmem j hj.1).1, (hSmem j hj.1).2, hj.2⟩
    have hsub : S ⊆ S.filter (fun j => u ∈ (j.1 : Sym2 V)) ∪ S.filter fun j => v ∈ j.1 := by
      intro j hj
      rcases interact_mem G q (hSmem j hj).2 hi with h | h
      exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩),
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)]
    have hcard : S.card ≤ 2 * d0 G q := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := degIn_le_maxDegIn G x.1 u
      have := degIn_le_maxDegIn G x.1 v
      omega
    calc ∑ j ∈ Finset.univ.erase i, hT G T j * (if (negCB G q).Interact i j x.1 then 1 else 0)
        ≤ ∑ j ∈ Finset.univ.erase i, 2 * (if (negCB G q).Interact i j x.1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hT_le_two G T j)
            (by split_ifs <;> norm_num)
      _ = 2 * (S.card : ℝ) := by rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ 2 * (2 * d0 G q : ℕ) := by gcongr
      _ = 4 * (d0 G q : ℝ) := by push_cast; ring
  have key : jNormSq ((negDist G q).condDiff i * (triAvg G q R T * f))
      ≤ 4 * jNormSq (triAvg G q R T * ((negDist G q).condDiff i * f))
        + q.p / R * jNormSq f
        + 64 * q.p ^ 2 * (3 * (G.maxDegree : ℝ)) ^ 2 * b / R ^ 2
          * (negDist G q).infNormSq f :=
    (negCB G q).lemma_4_6 (hT G T) (hT_nonneg G T) (sum_hT_le G T) i
      (fun x => maxDegIn G x ≤ d0 G q) hb' hd (by positivity) (by nlinarith)
      (by rw [hp]; linarith) hR f
  refine key.trans (le_of_eq ?_)
  ring

end QuantumQueryProblems.Triangle.Lower
