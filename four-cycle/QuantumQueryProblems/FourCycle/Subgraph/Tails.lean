import QuantumQueryProblems.FourCycle.Subgraph.Laws

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Subgraph detection: the degree and interaction tails

Milestone S2 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md`, first part: the two tails behind the
good event of the notes (`subgraph-interpolation.tex`, p. 3, "A uniform bound on possible
interactions"), for the law of copies `μ = negDist T H hE q` on an abstract host `T : Host ι W n`
(`Subgraph.Host`, `Subgraph.Laws`). The pattern `H` has `v` vertices and `m` edges, `p = q.p`.

**Degrees.** `T.degIn x w` is the number of slots of the star of `w` set in `x`. Under the product
law `π`, `E 4^{deg} = (1 + 3p)^{|star w|} ≤ e^{3np}`, so `π(deg ≥ 4np) ≤ e^{−c₀ np}` with
`c₀ = cTail = 4 log 4 − 3 ≥ 1` (`prior_probOf_degIn_ge`); domination and a union bound over the at
most `2n` vertices give `μ(some degree > ⌈4np⌉) ≤ 2n e^{−c₀ np}` (`negDist_probOf_degIn_gt`). This
is `negDist_probOf_maxDegIn_gt` of `Lower.Interactions` for a general host, and on the square host
the degrees are those of that module (`Host.square_degIn`).

**The interaction count.** For a slot `i`, the pairs `(C, j)` are a copy `C ∋ i` and a slot
`j ∈ C ∖ {i}` (`pairs`); their required slots are `C ∖ {i, j}` (`req`); and
`Y_i(x) = ∑_{(C,j)} ∏_{ℓ ∈ req(C,j)} x_ℓ` counts the pairs whose required slots are set
(`yCount`). If `j ≠ i` interacts with `i` in `x` (CGZ (4.16), `CondBern.Interact`), some copy
through `i` and `j` has its other slots set, so `(C, j)` is counted:
`#{j ≠ i : A_ij(x)} ≤ Y_i(x)` (`card_interact_le_yCount`), and
`∑_{j ≠ i} w_j [A_ij(x)] ≤ 2 Y_i(x)` for weights `w ≤ 2` (`sum_weight_interact_le`).

**The planting exponent and the gap.** As in `Subgraph.Laws` and
`four-cycle/BLOCK_TRANSFER_PLAN.md` (A1), the density is `p ≤ c n^{−θ}` for a parameter `θ`.
Besides `OverlapHyp H θ`, whose case `ℓ = 1` is `v − 2 ≤ θ(m − 1)`, the moment needs an explicit
gap for the overlaps with at least two edges: `OverlapGap H θ γ` says `(v − a) + γ ≤ θ(m − ℓ)`
for every proper edge set with `ℓ ≥ 2` edges and `a` endpoints. `OverlapHyp` gives some `γ > 0`
(`OverlapHyp.exists_overlapGap`), in particular under `InterpHyp` at `θ = (v − 2)/(m − 1)`
(`InterpHyp.exists_overlapGap`), where the largest such `γ` is the plan's `γ_H`.

**The prefix sums** (`prefixSum_le`). For a slot set `U`,
`Φ_i(U) = ∑_{(C,j)} p^{|req(C,j) ∖ U|}` is the expected number of pairs completed once the slots
of `U` are set. Each pair comes from a labelling `f` of `H` and a slot `j` of its copy; let `e` be
the pattern edge sent to `i` and `J` the pattern edges sent to `({i} ∪ U) ∖ {j}`. Then `e ∈ J`,
`J` misses the edge sent to `j` (so `J` is proper), `|req ∖ U| = m − 1 − |J|`, the endpoints of `e`
go to the two endpoints of `i` and the other endpoints of `J` to the at most `L` vertices of
`{i} ∪ U`; with `m` choices of `j`, the pairs of type `(e, J)` number at most
`4 m L^{a−2} |W|^{v−a}`. For `ℓ = 1` this is `4m|W|^{v−2}`, with no factor `L`, and
`OverlapHyp` makes the cost `4m|W|^{v−2}p^{m−2}` at most `m 2^v c / p`; for `ℓ ≥ 2`, `OverlapGap`
leaves the factor `n^{−γ}`, which absorbs `L^{a−2}` when `L^v ≤ n^γ`. Summing over the at most
`m 2^m` types, `Φ_i(U) ≤ K/p` with **the moment constant** `K = m² 2^{m+v} c` (`momentConst`).

**The moment** (`moment_le_of_prefixSum_le`, `prior_moment_le`). Expanding one factor of `Y_i`,
`E_π[1_U Y_i^{k+1}] = ∑_{(C,j)} E_π[1_{U ∪ req(C,j)} Y_i^k]`; by induction on `k`,
`E_π[1_U Y_i^k] ≤ p^{|U|}(K/p)^k` as long as the slot sets reached span few vertices. Starting
from `U = ∅`, a set reached after fewer than `k` steps is a union of fewer than `k` required sets,
each inside a copy with at most `v` vertices, so `|V({i} ∪ U)| ≤ v(k − 1) + 2 ≤ vk`, and
`E_π Y_i^k ≤ (K/p)^k` when `(vk)^v ≤ n^γ` (the plan's moment threshold `K∘ q^v ≤ n^{γ_H}`).

**The tail** (`prior_probOf_yCount_gt`, `negDist_probOf_yCount_gt`). Markov at `2K/p` gives
`π(Y_i > 2K/p) ≤ 2^{−k}`; `Y_i` increases with the input, so domination applies, and a union bound
over the at most `n²` slots gives `μ(some Y_i > 2K/p) ≤ n²/2^k`.

`Subgraph.Hypotheses` turns these into the good event and `InteractionBound`.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The two tails
under `μ` hold for the law with an extra forbidden family `Fc` of `Subgraph.Laws`
(`Extra.negDist_probOf_degIn_gt`, `Extra.negDist_probOf_yCount_gt`): they use only domination by the
prior, which every `CondBern` law has. The names above are the case `Fc = ∅`, made by `empty_family`
(`Subgraph.ExtraFamily`), with the statements they had before. The interaction count
(`card_interact_le_yCount`, `sum_weight_interact_le`) stays with the law of copies, whose
interactions are those of the copies.
-/

open QuantumQueryComplexity Finset

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V]

/-! ## Vertices of slot sets, and degrees -/

namespace Host

variable (T : Host ι W n)

theorem verts_union (U U' : Finset ι) : T.verts (U ∪ U') = T.verts U ∪ T.verts U' := by
  ext w
  simp only [mem_verts, mem_union]
  constructor
  · rintro ⟨i, hi | hi, hw⟩
    exacts [Or.inl ⟨i, hi, hw⟩, Or.inr ⟨i, hi, hw⟩]
  · rintro (⟨i, hi, hw⟩ | ⟨i, hi, hw⟩)
    exacts [⟨i, Or.inl hi, hw⟩, ⟨i, Or.inr hi, hw⟩]

theorem verts_mono {U U' : Finset ι} (h : U ⊆ U') : T.verts U ⊆ T.verts U' := fun w hw => by
  obtain ⟨i, hi, hw⟩ := T.mem_verts.1 hw
  exact T.mem_verts.2 ⟨i, h hi, hw⟩

@[simp] theorem verts_empty : T.verts ∅ = ∅ := by
  ext w
  simp [mem_verts]

/-- A slot has at most two endpoints. -/
theorem card_filter_mem_ends_le (i : ι) : (univ.filter fun w => w ∈ T.ends i).card ≤ 2 := by
  have h : ∀ s : Sym2 W, (univ.filter fun w => w ∈ s).card ≤ 2 := by
    intro s
    induction s using Sym2.ind with
    | h a b =>
      calc (univ.filter fun w => w ∈ s(a, b)).card ≤ ({a, b} : Finset W).card := by
            refine card_le_card fun w hw => ?_
            rw [mem_filter, Sym2.mem_iff] at hw
            rcases hw.2 with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton_self _)
        _ ≤ 2 := card_le_two
  exact h _

theorem verts_singleton (i : ι) : T.verts {i} = univ.filter fun w => w ∈ T.ends i := by
  ext w
  simp [mem_verts]

/-- Adding a slot adds at most two vertices. -/
theorem card_verts_insert_le (i : ι) (U : Finset ι) :
    (T.verts (insert i U)).card ≤ (T.verts U).card + 2 := by
  rw [insert_eq, verts_union, verts_singleton]
  calc ((univ.filter fun w => w ∈ T.ends i) ∪ T.verts U).card
      ≤ (univ.filter fun w => w ∈ T.ends i).card + (T.verts U).card := card_union_le _ _
    _ ≤ 2 + (T.verts U).card := Nat.add_le_add_right (T.card_filter_mem_ends_le i) _
    _ = (T.verts U).card + 2 := Nat.add_comm _ _

/-- **The degree** of a vertex `w` in an input `x`: the slots of its star set to one. -/
def degIn (x : ι → Bool) (w : W) : ℕ := ((T.star w).filter fun i => x i = true).card

/-- Degrees increase with the input. -/
theorem degIn_mono {x y : ι → Bool} (hxy : x ≤ y) (w : W) : T.degIn x w ≤ T.degIn y w := by
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have := hxy i
  rw [hi.2] at this
  exact top_le_iff.mp this

/-- **Regression**: on the square host the stars and degrees are those of `Lower.Interactions`. -/
theorem square_star (w : Fin n ⊕ Fin n) : (square n).star w = FourCycle.star w := by
  ext e
  rw [mem_star, square_ends]
  rcases w with a | b
  · simp only [crossEdge, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false, mem_star_inl]
    exact eq_comm
  · simp only [crossEdge, Sym2.mem_iff, Sum.inr.injEq, reduceCtorEq, false_or, mem_star_inr]
    exact eq_comm

/-- **Regression**: on the square host the degrees are those of `Lower.Interactions`. -/
theorem square_degIn (x : Fin n × Fin n → Bool) (w : Fin n ⊕ Fin n) :
    (square n).degIn x w = FourCycle.degIn x w := by
  simp only [Host.degIn, FourCycle.degIn, square_star]

end Host

open Host

/-! ## The degree tail -/

section Degrees

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (q : Density)

/-- `4^{deg_x(w)}` as a product over the slots. -/
private lemma four_pow_degIn (x : ι → Bool) (w : W) :
    (4 : ℝ) ^ T.degIn x w = ∏ i, if i ∈ T.star w ∧ x i = true then 4 else 1 := by
  rw [← prod_filter, prod_const, Host.degIn]
  congr 2
  ext i
  simp

/-- **The exponential moment** `E_π 4^{deg_x(w)} = (1 + 3p)^{|star w|}`. -/
private lemma sum_bernMass_mul_four_pow (w : W) :
    ∑ x : ι → Bool, bernMass q.p x * (4 : ℝ) ^ T.degIn x w
      = (1 + 3 * q.p) ^ (T.star w).card := by
  have h : ∀ x : ι → Bool, bernMass q.p x * (4 : ℝ) ^ T.degIn x w
      = ∏ i, (if x i then q.p else 1 - q.p) * (if i ∈ T.star w ∧ x i = true then 4 else 1) := by
    intro x
    rw [prod_mul_distrib, bernMass, four_pow_degIn]
  have h2 : ∀ i, (∑ b : Bool, (if b then q.p else 1 - q.p) *
      (if i ∈ T.star w ∧ b = true then 4 else 1)) = if i ∈ T.star w then 1 + 3 * q.p else 1 := by
    intro i
    by_cases hi : i ∈ T.star w
    · simp [hi]
      ring
    · simp [hi]
  rw [sum_congr rfl fun x _ => h x, ← Fintype.prod_sum
    (fun i (b : Bool) => (if b then q.p else 1 - q.p) *
      (if i ∈ T.star w ∧ b = true then 4 else 1)),
    prod_congr rfl fun i _ => h2 i, prod_ite_mem, univ_inter, prod_const]

/-- **The degree tail under the product law**: `π(deg_x(w) ≥ 4np) ≤ exp(−c₀ np)`. -/
theorem prior_probOf_degIn_ge (w : W) :
    (prior T H hE q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ T.degIn x w)
      ≤ Real.exp (-(cTail * n * q.p)) := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hpt : ∀ x : ι → Bool,
      (if 4 * (n : ℝ) * q.p ≤ T.degIn x w then (prior T H hE q).mass x else 0)
        ≤ bernMass q.p x * (4 : ℝ) ^ T.degIn x w *
          Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
    intro x
    have hb := bernMass_nonneg q.pos.le (by linarith [q.le_half]) x
    split_ifs with hx
    · rw [prior_mass, mul_assoc]
      refine le_mul_of_one_le_right hb ?_
      have h4 : (4 : ℝ) ^ T.degIn x w = Real.exp (T.degIn x w * Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h4, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hstar : (1 + 3 * q.p) ^ (T.star w).card ≤ (1 + 3 * q.p) ^ n :=
    pow_le_pow_right₀ (by linarith [q.pos]) (T.card_star w)
  calc (prior T H hE q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ T.degIn x w)
      ≤ ∑ x : ι → Bool, bernMass q.p x * (4 : ℝ) ^ T.degIn x w *
          Real.exp (-(Real.log 4 * (4 * n * q.p))) := sum_le_sum fun x _ => hpt x
    _ = (1 + 3 * q.p) ^ (T.star w).card * Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
      rw [← sum_mul, sum_bernMass_mul_four_pow]
    _ ≤ (1 + 3 * q.p) ^ n * Real.exp (-(Real.log 4 * (4 * n * q.p))) := by gcongr
    _ ≤ Real.exp (3 * q.p) ^ n * Real.exp (-(Real.log 4 * (4 * n * q.p))) := by
      gcongr
      · have := q.pos
        positivity
      · linarith [Real.add_one_le_exp (3 * q.p)]
    _ = Real.exp (-(cTail * n * q.p)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, cTail]
      congr 1
      ring

end Degrees

namespace Extra

section Degrees

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The degree tail**: `μ(some vertex has degree above D) ≤ 2n exp(−c₀ np)`, `D = ⌈4np⌉`. -/
theorem negDist_probOf_degIn_gt :
    (negDist T H hE Fc q).probOf (fun x => ∃ w, dThr n q < T.degIn x w)
      ≤ 2 * n * Real.exp (-(cTail * n * q.p)) := by
  have hs : ∀ x, (∃ w, dThr n q < T.degIn x w) →
      ∃ w ∈ (univ : Finset W), 4 * (n : ℝ) * q.p ≤ T.degIn x w := by
    rintro x ⟨w, hw⟩
    refine ⟨w, mem_univ _, ?_⟩
    calc 4 * (n : ℝ) * q.p ≤ dThr n q := Nat.le_ceil _
      _ ≤ T.degIn x w := by exact_mod_cast hw.le
  have hup : ∀ w : W, IsUpperSet {x : ι → Bool | 4 * (n : ℝ) * q.p ≤ T.degIn x w} := by
    intro w a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact ha.trans (Nat.cast_le.mpr (T.degIn_mono hab w))
  calc (negDist T H hE Fc q).probOf (fun x => ∃ w, dThr n q < T.degIn x w)
      ≤ ∑ w : W, (negDist T H hE Fc q).probOf (fun x => 4 * (n : ℝ) * q.p ≤ T.degIn x w) :=
        FinDist.probOf_le_sum _ univ (fun w x => 4 * (n : ℝ) * q.p ≤ T.degIn x w) hs
    _ ≤ ∑ _w : W, Real.exp (-(cTail * n * q.p)) := by
      refine sum_le_sum fun w _ => ?_
      exact ((subCB T H hE Fc q).probOf_le_prior _ (hup w)).trans
        (prior_probOf_degIn_ge T H hE q w)
    _ = (Fintype.card W : ℝ) * Real.exp (-(cTail * n * q.p)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 * n * Real.exp (-(cTail * n * q.p)) := by
      gcongr
      exact_mod_cast T.card_vert_le

end Degrees

end Extra

empty_family negDist_probOf_degIn_gt

/-! ## The interaction count -/

section Count

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The pairs** at a slot `i`: a copy `C` through `i` and another slot `j` of `C`. -/
noncomputable def pairs (i : ι) : Finset (Finset ι × ι) :=
  (T.slotCopies H ×ˢ univ).filter fun P => i ∈ P.1 ∧ P.2 ∈ P.1 ∧ P.2 ≠ i

/-- **The required slots** of a pair `(C, j)` at `i`: the slots of `C` other than `i` and `j`. -/
def req (i : ι) (P : Finset ι × ι) : Finset ι := (P.1.erase i).erase P.2

/-- **The interaction count** `Y_i(x) = ∑_{C ∋ i} ∑_{j ∈ C ∖ {i}} ∏_{ℓ ∈ C ∖ {i, j}} x_ℓ`: the
number of pairs at `i` whose required slots are all set in `x`. -/
noncomputable def yCount (i : ι) (x : ι → Bool) : ℕ :=
  ((pairs T H i).filter fun P => Present (req i P) x).card

variable {T H}

theorem mem_pairs {i : ι} {P : Finset ι × ι} :
    P ∈ pairs T H i ↔ P.1 ∈ T.slotCopies H ∧ i ∈ P.1 ∧ P.2 ∈ P.1 ∧ P.2 ≠ i := by
  simp [pairs]

theorem mem_req {i k : ι} {P : Finset ι × ι} : k ∈ req i P ↔ k ∈ P.1 ∧ k ≠ i ∧ k ≠ P.2 := by
  simp only [req, mem_erase]
  tauto

/-- The required slots lie in the copy. -/
theorem req_subset (i : ι) (P : Finset ι × ι) : req i P ⊆ P.1 :=
  (erase_subset _ _).trans (erase_subset _ _)

/-- `Y_i` as a sum of indicators. -/
theorem yCount_eq_sum (i : ι) (x : ι → Bool) :
    (yCount T H i x : ℝ) = ∑ P ∈ pairs T H i, if Present (req i P) x then 1 else 0 := by
  rw [yCount, sum_boole]

/-- `Y_i` increases with the input. -/
theorem yCount_mono (i : ι) {x y : ι → Bool} (hxy : x ≤ y) :
    yCount T H i x ≤ yCount T H i y := by
  refine card_le_card fun P hP => ?_
  rw [mem_filter] at hP ⊢
  refine ⟨hP.1, fun k hk => ?_⟩
  have := hxy k
  rw [hP.2 k hk] at this
  exact top_le_iff.mp this

variable (hE : H.edgeFinset.Nonempty) (q : Density)

/-- **The interactions at `i` are counted by `Y_i`**: if `j ≠ i` interacts with `i` in `x`
(`A_ij(x)`, CGZ (4.16)), some copy `C` through `i` and `j` has its other slots set, so the pair
`(C, j)` is counted; distinct `j` give distinct pairs. -/
theorem card_interact_le_yCount (i : ι) (x : ι → Bool) :
    ((univ.erase i).filter fun j => (subCB T H hE q).Interact i j x).card ≤ yCount T H i x := by
  calc ((univ.erase i).filter fun j => (subCB T H hE q).Interact i j x).card
      ≤ (((pairs T H i).filter fun P => Present (req i P) x).image Prod.snd).card := by
        refine card_le_card fun j hj => ?_
        rw [mem_filter, mem_erase] at hj
        obtain ⟨⟨hji, -⟩, hI⟩ := hj
        have hI' : ∃ C ∈ T.slotCopies H, i ∈ C ∧ j ∈ C ∧
            ∀ k ∈ C, k ≠ i → k ≠ j → x k = true := by
          rw [CondBern.Interact, subCB_forbidden] at hI
          exact hI
        obtain ⟨C, hC, hiC, hjC, hrest⟩ := hI'
        refine mem_image.2 ⟨(C, j), mem_filter.2 ⟨mem_pairs.2 ⟨hC, hiC, hjC, hji⟩, ?_⟩, rfl⟩
        intro k hk
        rw [mem_req] at hk
        exact hrest k hk.1 hk.2.1 hk.2.2
    _ ≤ yCount T H i x := card_image_le

/-- **The weighted interactions**: for weights `w ≤ 2`, `∑_{j ≠ i} w_j [A_ij(x)] ≤ 2 Y_i(x)`. -/
theorem sum_weight_interact_le (i : ι) (x : ι → Bool) {w : ι → ℝ} (hw : ∀ j, w j ≤ 2) :
    ∑ j ∈ univ.erase i, w j * (if (subCB T H hE q).Interact i j x then 1 else 0)
      ≤ 2 * yCount T H i x := by
  calc ∑ j ∈ univ.erase i, w j * (if (subCB T H hE q).Interact i j x then 1 else 0)
      ≤ ∑ j ∈ univ.erase i, 2 * (if (subCB T H hE q).Interact i j x then (1 : ℝ) else 0) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (by split_ifs <;> norm_num)
    _ = 2 * (((univ.erase i).filter fun j => (subCB T H hE q).Interact i j x).card : ℝ) := by
        rw [← mul_sum, sum_boole]
    _ ≤ 2 * yCount T H i x := by
        gcongr
        exact_mod_cast card_interact_le_yCount hE q i x

end Count

/-! ## The overlap gap -/

section Gap

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The overlap gap** `γ` at planting exponent `θ`: every proper edge set `J` of `H` with
`ℓ = |J| ≥ 2` edges and `a` endpoints has `(v − a) + γ ≤ θ(m − ℓ)`. Under `OverlapHyp H θ` some
`γ > 0` works (`OverlapHyp.exists_overlapGap`). When such sets `J` exist, that is `m ≥ 3` (as
under `InterpHyp`), the largest such `γ` is the least slack `θ(m − ℓ) − (v − a)` over them, and
at `θ = (v − 2)/(m − 1)` it is the gap `γ_H` of the plan. When there are none (`m ≤ 2`, for
instance the two-edge path), the condition is empty and every real `γ` satisfies it. -/
def OverlapGap (θ γ : ℝ) : Prop :=
  ∀ J ⊂ H.edgeFinset, 2 ≤ J.card →
    (Fintype.card V : ℝ) - (support J).card + γ ≤ θ * ((H.edgeFinset.card : ℝ) - J.card)

variable {H}

/-- **The overlap hypothesis has a positive gap**: the least slack over the finitely many proper
edge sets with at least two edges when there are some (`m ≥ 3`, as under `InterpHyp`), and `1`
when there are none (`m ≤ 2`, for instance the two-edge path, where every `γ` works). -/
theorem OverlapHyp.exists_overlapGap {θ : ℝ} (hθ : OverlapHyp H θ) :
    ∃ γ, 0 < γ ∧ OverlapGap H θ γ := by
  set S := H.edgeFinset.ssubsets.filter fun J => 2 ≤ J.card with hS
  set g : Finset (Sym2 V) → ℝ := fun J =>
    θ * ((H.edgeFinset.card : ℝ) - J.card) - ((Fintype.card V : ℝ) - (support J).card) with hg
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · refine ⟨1, one_pos, fun J hJ h2 => ?_⟩
    have hJS : J ∈ S := mem_filter.2 ⟨mem_ssubsets.2 hJ, h2⟩
    rw [hS0] at hJS
    exact absurd hJS (notMem_empty J)
  · obtain ⟨J₀, hJ₀, hmin⟩ := S.exists_min_image g hS0
    obtain ⟨hJ₀s, hJ₀2⟩ := mem_filter.1 hJ₀
    have hpos : 0 < g J₀ := by
      have := (hθ J₀ (mem_ssubsets.1 hJ₀s) (card_pos.1 (by omega))).2 hJ₀2
      simp only [hg]
      linarith
    refine ⟨g J₀, hpos, fun J hJ h2 => ?_⟩
    have := hmin J (mem_filter.2 ⟨mem_ssubsets.2 hJ, h2⟩)
    simp only [hg] at this ⊢
    linarith

/-- **Under `InterpHyp` there is a positive gap** at `θ = (v − 2)/(m − 1)`. -/
theorem InterpHyp.exists_overlapGap {d : ℕ} (hH : InterpHyp H d) :
    ∃ γ, 0 < γ ∧
      OverlapGap H (((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1)) γ :=
  hH.overlapHyp.exists_overlapGap

end Gap

/-! ## The prefix sums -/

section Prefix

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The prefix sum** `Φ_i(U) = ∑_{(C, j)} p^{|req(C, j) ∖ U|}` over the pairs at `i`: under the
product law, the expected number of pairs completed once the slots of `U` are set. -/
noncomputable def prefixSum (i : ι) (p : ℝ) (U : Finset ι) : ℝ :=
  ∑ P ∈ pairs T H i, p ^ (req i P \ U).card

/-- **The moment constant** `K = m² 2^{m+v} c`. -/
noncomputable def momentConst (c : ℝ) : ℝ :=
  (H.edgeFinset.card : ℝ) ^ 2 * 2 ^ (H.edgeFinset.card + Fintype.card V) * c

variable {T H}

/-- A product with three levels: `∏_u (a on S₁, b on S₂ ∖ S₁, c off S₂)`. -/
private lemma prod_ite_ite {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (a b c : ℕ) :
    ∏ u, (if u ∈ S₁ then a else if u ∈ S₂ then b else c)
      = a ^ S₁.card * b ^ (S₂.card - S₁.card) * c ^ (Fintype.card V - S₂.card) := by
  rw [prod_ite, prod_ite, prod_const, prod_const, prod_const]
  have e1 : (univ.filter fun u => u ∈ S₁) = S₁ := by
    ext u
    simp
  have e2 : ((univ.filter fun u => ¬ u ∈ S₁).filter fun u => u ∈ S₂) = S₂ \ S₁ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  have e3 : ((univ.filter fun u => ¬ u ∈ S₁).filter fun u => ¬ u ∈ S₂) = univ \ S₂ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    exact ⟨fun h' => h'.2, fun h' => ⟨fun h1 => h' (h h1), h'⟩⟩
  rw [e1, e2, e3, card_sdiff_of_subset h, card_univ_sdiff, mul_assoc]

/-- The support of a single edge lies in the support of every edge set containing it. -/
private lemma support_singleton_subset {e : Sym2 V} {J : Finset (Sym2 V)} (he : e ∈ J) :
    support ({e} : Finset (Sym2 V)) ⊆ support J := by
  intro u hu
  simp only [support, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hu ⊢
  exact ⟨e, he, hu⟩

/-- **The cost of one overlap type.** For `e ∈ J ⊊ E(H)` with `ℓ = |J|`, `a = |V(J)|`, the
labelled pairs of type `(e, J)` cost at most `m 2^v c / p`. -/
private lemma type_cost_le {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    {N L : ℕ} (hN : N ≤ 2 * n) (hL1 : 1 ≤ L) (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ)
    {e : Sym2 V} (he : e ∈ H.edgeFinset) {J : Finset (Sym2 V)} (heJ : e ∈ J)
    (hJ : J ⊂ H.edgeFinset) :
    (H.edgeFinset.card : ℝ) * (4 * (L : ℝ) ^ ((support J).card - 2)
        * (N : ℝ) ^ (Fintype.card V - (support J).card))
        * p ^ (H.edgeFinset.card - 1 - J.card)
      ≤ (H.edgeFinset.card : ℝ) * 2 ^ Fintype.card V * c / p := by
  set v := Fintype.card V with hv
  set m := H.edgeFinset.card with hm
  set a := (support J).card with ha
  set ℓ := J.card with hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlm : ℓ < m := card_lt_card hJ
  have hl1 : 1 ≤ ℓ := card_pos.2 ⟨e, heJ⟩
  have ha2 : 2 ≤ a := by
    rw [← card_support_singleton he]
    exact card_le_card (support_singleton_subset heJ)
  have hav : a ≤ v := card_le_univ _
  -- the powers of `n` and `L` together are at most one
  have hX : (L : ℝ) ^ (a - 2) * ((n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) ≤ 1 := by
    have hrw : (n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)
        = (n : ℝ) ^ (((v : ℝ) - a) - θ * ((m : ℝ) - ℓ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
      congr 1
      rw [Nat.cast_sub hav, Nat.cast_sub hlm.le]
      ring
    rw [hrw]
    rcases Nat.lt_or_ge ℓ 2 with hl2 | hl2
    · -- `J = {e}`: no factor `L`, and `OverlapHyp` at `ℓ = 1`
      have hJe : J = {e} := by
        refine eq_singleton_iff_unique_mem.2 ⟨heJ, fun e' he' => ?_⟩
        have h1 : ℓ = 1 := by omega
        obtain ⟨e₀, he₀⟩ := card_eq_one.1 h1
        rw [he₀] at heJ he'
        rw [mem_singleton.1 heJ, mem_singleton.1 he']
      have ha2' : a = 2 := by rw [ha, hJe, card_support_singleton he]
      have hθJ : (v : ℝ) - a ≤ θ * ((m : ℝ) - ℓ) := (hθ J hJ ⟨e, heJ⟩).1
      rw [ha2', Nat.sub_self, pow_zero, one_mul]
      refine Real.rpow_le_one_of_one_le_of_nonpos hn1 ?_
      rw [ha2'] at hθJ
      push_cast at hθJ ⊢
      linarith
    · -- `ℓ ≥ 2`: `OverlapGap` leaves `n^{−γ}`, which absorbs `L^{a−2} ≤ L^v ≤ n^γ`
      have hγJ : (v : ℝ) - a + γ ≤ θ * ((m : ℝ) - ℓ) := hγ J hJ hl2
      have h1 : (n : ℝ) ^ (((v : ℝ) - a) - θ * ((m : ℝ) - ℓ)) ≤ (n : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h2 : (L : ℝ) ^ (a - 2) ≤ (n : ℝ) ^ γ :=
        (pow_le_pow_right₀ (by exact_mod_cast hL1) (by omega)).trans hLn
      calc (L : ℝ) ^ (a - 2) * (n : ℝ) ^ (((v : ℝ) - a) - θ * ((m : ℝ) - ℓ))
          ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
            gcongr
        _ = 1 := by rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  -- the remaining factors
  have hpow : p ^ (m - ℓ) ≤ c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp0.le hp _
  have hNp : (N : ℝ) ^ (v - a) ≤ 2 ^ (v - a) * (n : ℝ) ^ (v - a) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN) _
  have h2a : (2 : ℝ) ^ (v - a) ≤ 2 ^ (v - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : c ^ (m - ℓ) ≤ c := pow_le_of_le_one hc0 hc1 (by omega)
  have h4 : (4 : ℝ) * 2 ^ (v - 2) = 2 ^ v := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hml : m - ℓ = (m - 1 - ℓ) + 1 := by omega
  have hnn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg hn0.le _
  rw [le_div_iff₀ hp0]
  calc (m : ℝ) * (4 * (L : ℝ) ^ (a - 2) * (N : ℝ) ^ (v - a)) * p ^ (m - 1 - ℓ) * p
      = (m : ℝ) * 4 * (L : ℝ) ^ (a - 2) * (N : ℝ) ^ (v - a) * p ^ (m - ℓ) := by
        rw [hml, pow_succ]
        ring
    _ ≤ (m : ℝ) * 4 * (L : ℝ) ^ (a - 2) * (2 ^ (v - a) * (n : ℝ) ^ (v - a))
          * (c ^ (m - ℓ) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ)) := by
        gcongr
    _ = (m : ℝ) * 4 * 2 ^ (v - a) * c ^ (m - ℓ)
          * ((L : ℝ) ^ (a - 2) * ((n : ℝ) ^ (v - a) * ((n : ℝ) ^ (-θ)) ^ (m - ℓ))) := by ring
    _ ≤ (m : ℝ) * 4 * 2 ^ (v - 2) * c * 1 := by
        gcongr
    _ = (m : ℝ) * 2 ^ v * c := by rw [mul_one, mul_assoc (m : ℝ) 4, h4]

/-- **The prefix sums are at most `K/p`.** If the endpoints of `{i} ∪ U` number at most `L`, with
`L^v ≤ n^γ`, and `n ≥ 1`, `0 ≤ c ≤ 1`, `0 < p ≤ c n^{−θ}`, then under `OverlapHyp H θ` and
`OverlapGap H θ γ`, `Φ_i(U) ≤ K/p` with `K = m² 2^{m+v} c`. -/
theorem prefixSum_le {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n)
    {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hp : p ≤ c * (n : ℝ) ^ (-θ))
    (i : ι) (U : Finset ι) {L : ℕ} (hUL : (T.verts (insert i U)).card ≤ L)
    (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    prefixSum T H i p U ≤ momentConst H c / p := by
  classical
  set v := Fintype.card V with hv
  set m := H.edgeFinset.card with hm
  set F := labelings H T.top with hF
  set g : (V ↪ W) → Finset ι := fun f => T.pull (copyOf H f) with hg
  set P₀ := T.verts (insert i U) with hP₀
  set Ei := univ.filter fun w => w ∈ T.ends i with hEi
  -- the labelled pairs `(f, j)`
  set Lab := (F ×ˢ (univ : Finset ι)).filter fun t => i ∈ g t.1 ∧ t.2 ∈ g t.1 ∧ t.2 ≠ i
    with hLab
  -- the type of a labelled pair
  set Jt : (V ↪ W) × ι → Finset (Sym2 V) := fun t => overlapType T H ((insert i U).erase t.2) t.1
    with hJt
  have hgm : ∀ f ∈ F, (g f).card = m := fun f hf => by
    rw [hg, card_pull (mem_copies.2 ⟨f, hf, rfl⟩), card_copyOf]
  have hL1 : 1 ≤ L := by
    obtain ⟨w, hw⟩ : ∃ w, w ∈ T.ends i := ⟨(T.ends i).out.1, Sym2.out_fst_mem _⟩
    have : w ∈ P₀ := T.mem_verts.2 ⟨i, mem_insert_self _ _, hw⟩
    exact (card_pos.2 ⟨w, this⟩).trans_le hUL
  -- the exponent of a labelled pair
  have hexp : ∀ t ∈ Lab, (req i (g t.1, t.2) \ U).card = m - 1 - (Jt t).card := by
    intro t ht
    obtain ⟨hmem, hi, hj, hji⟩ := mem_filter.1 ht
    have hfF : t.1 ∈ F := (mem_product.1 hmem).1
    have hcard : (g t.1 ∩ (insert i U).erase t.2).card = (Jt t).card :=
      card_pull_inter_eq_card_overlapType T H ((insert i U).erase t.2) t.1
    have h1 : req i (g t.1, t.2) \ U = g t.1 \ insert t.2 (insert i U) := by
      ext k
      simp only [mem_sdiff, mem_req, mem_insert]
      tauto
    have h2 : g t.1 ∩ insert t.2 (insert i U)
        = insert t.2 (g t.1 ∩ (insert i U).erase t.2) := by
      ext k
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hk, hk'⟩
        by_cases hkj : k = t.2
        · exact Or.inl hkj
        · exact Or.inr ⟨hk, hkj, hk'.resolve_left hkj⟩
      · rintro (rfl | ⟨hk, -, hk'⟩)
        · exact ⟨hj, Or.inl rfl⟩
        · exact ⟨hk, Or.inr hk'⟩
    have h3 : t.2 ∉ g t.1 ∩ (insert i U).erase t.2 := fun h =>
      (mem_erase.1 (mem_inter.1 h).2).1 rfl
    have h4 : (g t.1 \ insert t.2 (insert i U)).card
        + (g t.1 ∩ insert t.2 (insert i U)).card = (g t.1).card :=
      card_sdiff_add_card_inter _ _
    rw [h2, card_insert_of_notMem h3, hcard, hgm t.1 hfF] at h4
    rw [h1]
    omega
  -- (1) from the pairs to the labelled pairs
  have hsurj : pairs T H i ⊆ Lab.image fun t => (g t.1, t.2) := by
    intro P hP
    obtain ⟨hC, hiC, hjC, hji⟩ := mem_pairs.1 hP
    obtain ⟨f, hf, hfC⟩ := mem_slotCopies.1 hC
    have hgf : g f = P.1 := hfC
    refine mem_image.2 ⟨(f, P.2), mem_filter.2 ⟨mem_product.2 ⟨hf, mem_univ _⟩, ?_⟩, ?_⟩
    · exact ⟨hgf ▸ hiC, hgf ▸ hjC, hji⟩
    · rw [hgf]
  have hstep1 : prefixSum T H i p U ≤ ∑ t ∈ Lab, p ^ (req i (g t.1, t.2) \ U).card :=
    calc prefixSum T H i p U = ∑ P ∈ pairs T H i, p ^ (req i P \ U).card := rfl
      _ ≤ ∑ P ∈ Lab.image (fun t => (g t.1, t.2)), p ^ (req i P \ U).card :=
          sum_le_sum_of_subset_of_nonneg hsurj fun _ _ _ => pow_nonneg hp0.le _
      _ ≤ ∑ t ∈ Lab, p ^ (req i (g t.1, t.2) \ U).card :=
          sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0.le _
  -- (2) split by the pattern edge `e` sent to `i`
  have hedge : ∀ t ∈ Lab, ∃ e ∈ H.edgeFinset, Sym2.map t.1 e = T.ends i := by
    intro t ht
    have hi := (mem_filter.1 ht).2.1
    obtain ⟨e, he, hee⟩ := mem_copyOf.1 (T.mem_pull.1 hi)
    exact ⟨e, SimpleGraph.mem_edgeFinset.2 he, hee⟩
  have hstep2 : ∑ t ∈ Lab, p ^ (req i (g t.1, t.2) \ U).card
      ≤ ∑ e ∈ H.edgeFinset, ∑ t ∈ Lab.filter (fun t => Sym2.map t.1 e = T.ends i),
          p ^ (req i (g t.1, t.2) \ U).card := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨e, he, hee⟩ := hedge t ht
    calc p ^ (req i (g t.1, t.2) \ U).card
        = if Sym2.map t.1 e = T.ends i then p ^ (req i (g t.1, t.2) \ U).card else 0 :=
          (ite_eq_left hee).symm
      _ ≤ ∑ e' ∈ H.edgeFinset, if Sym2.map t.1 e' = T.ends i
            then p ^ (req i (g t.1, t.2) \ U).card else 0 :=
          single_le_sum (f := fun e' => if Sym2.map t.1 e' = T.ends i
            then p ^ (req i (g t.1, t.2) \ U).card else 0)
            (fun e' _ => by split_ifs; exacts [pow_nonneg hp0.le _, le_rfl]) he
  -- (3) for each `e`, group by the type `J`
  set 𝒥 : Sym2 V → Finset (Finset (Sym2 V)) := fun e =>
    H.edgeFinset.powerset.filter fun J => e ∈ J ∧ J ≠ H.edgeFinset with h𝒥
  set A : Sym2 V → Finset (Sym2 V) → V → Finset W := fun e J u =>
    if u ∈ support ({e} : Finset (Sym2 V)) then Ei else if u ∈ support J then P₀ else univ
    with hA
  have hmaps : ∀ e ∈ H.edgeFinset, ∀ t ∈ Lab.filter (fun t => Sym2.map t.1 e = T.ends i),
      Jt t ∈ 𝒥 e := by
    intro e he t ht
    obtain ⟨ht, hee⟩ := mem_filter.1 ht
    obtain ⟨hmem, hi, hj, hji⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_, fun hJE => ?_⟩
    · refine mem_filter.2 ⟨he, mem_image.2 ⟨i, ?_, hee.symm⟩⟩
      exact mem_erase.2 ⟨Ne.symm hji, mem_insert_self _ _⟩
    · obtain ⟨e', he', hee'⟩ := mem_copyOf.1 (T.mem_pull.1 hj)
      have he'J : e' ∈ Jt t := by
        rw [hJE]
        exact SimpleGraph.mem_edgeFinset.2 he'
      obtain ⟨-, hmap⟩ := mem_filter.1 he'J
      obtain ⟨s, hs, hse⟩ := mem_image.1 hmap
      rw [hee'] at hse
      have := T.ends_injective hse
      exact (mem_erase.1 hs).1 this
  have hcount : ∀ e ∈ H.edgeFinset, ∀ J ∈ 𝒥 e,
      (((Lab.filter fun t => Sym2.map t.1 e = T.ends i).filter fun t => Jt t = J).card : ℝ)
        ≤ m * (4 * (L : ℝ) ^ ((support J).card - 2)
            * (Fintype.card W : ℝ) ^ (v - (support J).card)) := by
    intro e he J hJ
    obtain ⟨-, heJ, -⟩ := mem_filter.1 hJ
    set X := (Lab.filter fun t => Sym2.map t.1 e = T.ends i).filter fun t => Jt t = J with hX
    -- each labelling gives at most `m` pairs
    have hfib : ∀ f ∈ X.image Prod.fst, (X.filter fun t => t.1 = f).card ≤ m := by
      intro f hf
      obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 hf
      have hf0 : t₀.1 ∈ F :=
        (mem_product.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 ht₀).1).1).1).1
      calc (X.filter fun t => t.1 = t₀.1).card ≤ (g t₀.1).card := by
            refine card_le_card_of_injOn Prod.snd (fun t ht => ?_) (fun t ht t' ht' h => ?_)
            · rw [mem_coe, mem_filter] at ht
              have := (mem_filter.1 (mem_filter.1 (mem_filter.1 ht.1).1).1).2.2.1
              rw [ht.2] at this
              exact this
            · rw [mem_coe, mem_filter] at ht ht'
              exact Prod.ext (ht.2.trans ht'.2.symm) h
        _ = m := hgm t₀.1 hf0
    -- the labellings of the pairs of type `(e, J)` lie in a box
    have hbox : (X.image Prod.fst).card ≤ (Fintype.piFinset (A e J)).card := by
      refine card_le_card_of_injOn (fun f => ⇑f) (fun f hf => ?_)
        fun f _ f' _ h => DFunLike.coe_injective h
      rw [mem_coe] at hf
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
      obtain ⟨ht, hJ'⟩ := mem_filter.1 ht
      obtain ⟨-, hee⟩ := mem_filter.1 ht
      rw [mem_coe, Fintype.mem_piFinset]
      intro u
      simp only [hA]
      split_ifs with hu hu'
      · simp only [support, mem_filter, mem_univ, true_and, mem_singleton,
          exists_eq_left] at hu
        rw [hEi, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← hee]
        exact Sym2.mem_map.2 ⟨u, hu, rfl⟩
      · rw [← hJ'] at hu'
        exact T.verts_mono (erase_subset _ _)
          (map_mem_verts_of_mem_support_overlapType T H hu')
      · exact mem_univ _
    -- the size of the box
    have hsize : (Fintype.piFinset (A e J)).card
        ≤ 4 * L ^ ((support J).card - 2) * Fintype.card W ^ (v - (support J).card) := by
      rw [Fintype.card_piFinset]
      calc ∏ u, (A e J u).card
          ≤ ∏ u, (if u ∈ support ({e} : Finset (Sym2 V)) then 2
              else if u ∈ support J then L else Fintype.card W) := by
            refine prod_le_prod fun u _ => ?_
            simp only [hA]
            split_ifs
            · exact T.card_filter_mem_ends_le i
            · exact hUL
            · exact (card_univ).le
        _ = 2 ^ (support ({e} : Finset (Sym2 V))).card
              * L ^ ((support J).card - (support ({e} : Finset (Sym2 V))).card)
              * Fintype.card W ^ (v - (support J).card) :=
            prod_ite_ite (support_singleton_subset heJ) _ _ _
        _ = 4 * L ^ ((support J).card - 2) * Fintype.card W ^ (v - (support J).card) := by
            rw [card_support_singleton he]
            norm_num
    have hX' := card_le_mul_card_image X m hfib
    calc (X.card : ℝ) ≤ ((m * (4 * L ^ ((support J).card - 2)
          * Fintype.card W ^ (v - (support J).card)) : ℕ) : ℝ) := by
          exact_mod_cast hX'.trans (Nat.mul_le_mul_left _ (hbox.trans hsize))
      _ = _ := by push_cast; ring
  have hstep3 : ∀ e ∈ H.edgeFinset,
      ∑ t ∈ Lab.filter (fun t => Sym2.map t.1 e = T.ends i), p ^ (req i (g t.1, t.2) \ U).card
        ≤ ∑ J ∈ 𝒥 e, (m : ℝ) * 2 ^ v * c / p := by
    intro e he
    rw [← sum_fiberwise_of_maps_to (hmaps e he)]
    refine sum_le_sum fun J hJ => ?_
    obtain ⟨hJs, heJ, hJne⟩ := mem_filter.1 hJ
    have hJE : J ⊂ H.edgeFinset := Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hJs, hJne⟩
    calc ∑ t ∈ (Lab.filter fun t => Sym2.map t.1 e = T.ends i).filter (fun t => Jt t = J),
          p ^ (req i (g t.1, t.2) \ U).card
        = (((Lab.filter fun t => Sym2.map t.1 e = T.ends i).filter fun t => Jt t = J).card : ℝ)
            * p ^ (m - 1 - J.card) := by
          rw [sum_congr rfl fun t ht => by
            rw [hexp t (mem_filter.1 (mem_filter.1 ht).1).1, (mem_filter.1 ht).2],
            sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (4 * (L : ℝ) ^ ((support J).card - 2)
            * (Fintype.card W : ℝ) ^ (v - (support J).card)) * p ^ (m - 1 - J.card) :=
          mul_le_mul_of_nonneg_right (hcount e he J hJ) (pow_nonneg hp0.le _)
      _ ≤ (m : ℝ) * 2 ^ v * c / p :=
          type_cost_le hθ hγ hn hc0 hc1 hp0 hp T.card_vert_le hL1 hLn he heJ hJE
  -- (4) count the types
  have h𝒥 : ∀ e, ((𝒥 e).card : ℝ) ≤ 2 ^ m := fun e => by
    have : (𝒥 e).card ≤ H.edgeFinset.powerset.card := card_filter_le _ _
    rw [card_powerset] at this
    exact_mod_cast this
  have hterm : 0 ≤ (m : ℝ) * 2 ^ v * c / p := by positivity
  calc prefixSum T H i p U
      ≤ ∑ e ∈ H.edgeFinset, ∑ J ∈ 𝒥 e, (m : ℝ) * 2 ^ v * c / p :=
        hstep1.trans (hstep2.trans (sum_le_sum hstep3))
    _ = ∑ e ∈ H.edgeFinset, ((𝒥 e).card : ℝ) * ((m : ℝ) * 2 ^ v * c / p) := by
        simp_rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _e ∈ H.edgeFinset, (2 : ℝ) ^ m * ((m : ℝ) * 2 ^ v * c / p) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h𝒥 e) hterm
    _ = momentConst H c / p := by
        rw [sum_const, nsmul_eq_mul, momentConst, pow_add]
        ring

end Prefix

/-! ## The moment -/

section Moment

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

theorem present_union {U R : Finset ι} {x : ι → Bool} :
    Present (U ∪ R) x ↔ Present U x ∧ Present R x := by
  simp only [Present, mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨hU, hR⟩ i (hi | hi)
    exacts [hU i hi, hR i hi]

/-- The product-law mass of a cylinder: `E_π 1[U set] = p^{|U|}`. -/
private lemma sum_bernMass_present (p : ℝ) (U : Finset ι) :
    ∑ x : ι → Bool, bernMass p x * (if Present U x then 1 else 0) = p ^ U.card := by
  rw [← sum_bernMass_eq_pow_card p U (Present U) fun _ => Iff.rfl]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **The moment recursion.** If `Φ_i(U) ≤ κ` whenever `|V(U)| + v ≤ B`, then
`E_π[1[U set] Y_i^k] ≤ p^{|U|} κ^k` whenever `|V(U)| + vk ≤ B`: expanding one factor of `Y_i`
gives `∑_{(C,j)} E_π[1[U ∪ req(C,j) set] Y_i^{k−1}]`, and each required set adds at most `v`
vertices. -/
theorem moment_le_of_prefixSum_le {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 0 ≤ κ) (i : ι) (B : ℕ)
    (hΦ : ∀ U : Finset ι, (T.verts U).card + Fintype.card V ≤ B → prefixSum T H i p U ≤ κ) :
    ∀ (k : ℕ) (U : Finset ι), (T.verts U).card + Fintype.card V * k ≤ B →
      ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0) * (yCount T H i x : ℝ) ^ k)
        ≤ p ^ U.card * κ ^ k := by
  intro k
  induction k with
  | zero =>
    intro U _
    simp only [pow_zero, mul_one]
    rw [sum_bernMass_present]
  | succ k ih =>
    intro U hU
    have hind : ∀ x : ι → Bool, (if Present U x then (1 : ℝ) else 0)
        * (yCount T H i x : ℝ) ^ (k + 1)
        = ∑ P ∈ pairs T H i,
            (if Present (U ∪ req i P) x then 1 else 0) * (yCount T H i x : ℝ) ^ k := by
      intro x
      rw [pow_succ, ← sum_mul]
      conv_lhs => rw [mul_comm ((yCount T H i x : ℝ) ^ k), ← mul_assoc]
      congr 1
      conv_lhs => rw [yCount_eq_sum (T := T) (H := H) i x, mul_sum]
      refine sum_congr rfl fun P _ => ?_
      by_cases hUx : Present U x <;> by_cases hRx : Present (req i P) x <;>
        simp [hUx, hRx, present_union]
    have hverts : ∀ P ∈ pairs T H i,
        (T.verts (U ∪ req i P)).card + Fintype.card V * k ≤ B := by
      intro P hP
      have hR : (T.verts (req i P)).card ≤ Fintype.card V :=
        (card_le_card (T.verts_mono (req_subset i P))).trans
          (card_verts_le (mem_pairs.1 hP).1)
      have hU' : (T.verts (U ∪ req i P)).card ≤ (T.verts U).card + Fintype.card V := by
        rw [T.verts_union]
        exact (card_union_le _ _).trans (Nat.add_le_add_left hR _)
      nlinarith
    have hΦU : prefixSum T H i p U ≤ κ := hΦ U (by nlinarith)
    calc ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0)
          * (yCount T H i x : ℝ) ^ (k + 1))
        = ∑ P ∈ pairs T H i, ∑ x : ι → Bool, bernMass p x
            * ((if Present (U ∪ req i P) x then 1 else 0) * (yCount T H i x : ℝ) ^ k) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [hind x, mul_sum]
      _ ≤ ∑ P ∈ pairs T H i, p ^ (U ∪ req i P).card * κ ^ k :=
          sum_le_sum fun P hP => ih _ (hverts P hP)
      _ = p ^ U.card * κ ^ k * prefixSum T H i p U := by
          rw [prefixSum, mul_sum]
          refine sum_congr rfl fun P _ => ?_
          rw [union_comm, ← card_sdiff_add_card, pow_add]
          ring
      _ ≤ p ^ U.card * κ ^ k * κ := mul_le_mul_of_nonneg_left hΦU (by positivity)
      _ = p ^ U.card * κ ^ (k + 1) := by ring

variable {T H}

/-- A nonempty pattern has at least two vertices. -/
private lemma two_le_card_of_nonempty (hE : H.edgeFinset.Nonempty) : 2 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := hE
  rw [← card_support_singleton he]
  exact card_le_univ _

/-- The moment constant is positive for a nonempty pattern and `c > 0`. -/
theorem momentConst_pos (hE : H.edgeFinset.Nonempty) {c : ℝ} (hc : 0 < c) :
    0 < momentConst H c := by
  unfold momentConst
  have : (0 : ℝ) < H.edgeFinset.card := by exact_mod_cast hE.card_pos
  positivity

variable (hE : H.edgeFinset.Nonempty) (q : Density)

/-- `c > 0` once `0 < p ≤ c n^{−θ}`. -/
private lemma c_pos_of {θ c : ℝ} (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) : 0 < c := by
  by_contra h
  have h' : c ≤ 0 := le_of_not_gt h
  have hn : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have := q.pos
  nlinarith

/-- **The moment bound** `E_π Y_i^k ≤ (K/p)^k`, `K = m² 2^{m+v} c`, under `OverlapHyp H θ`,
`OverlapGap H θ γ`, `n ≥ 1`, `0 ≤ c ≤ 1`, `p ≤ c n^{−θ}` and the moment threshold
`(vk)^v ≤ n^γ`. -/
theorem prior_moment_le {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ) (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) (i : ι) :
    ∑ x : ι → Bool, (prior T H hE q).mass x * (yCount T H i x : ℝ) ^ k
      ≤ (momentConst H c / q.p) ^ k := by
  have hv2 := two_le_card_of_nonempty hE
  have hκ : 0 ≤ momentConst H c / q.p :=
    div_nonneg (momentConst_pos hE (c_pos_of q hp)).le q.pos.le
  have hΦ : ∀ U : Finset ι, (T.verts U).card + Fintype.card V ≤ Fintype.card V * k →
      prefixSum T H i q.p U ≤ momentConst H c / q.p := by
    intro U hU
    refine prefixSum_le hθ hγ hn hc0 hc1 q.pos hp i U ?_ hk
    have := T.card_verts_insert_le i U
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        omega
      · exact h0
    nlinarith
  have h := moment_le_of_prefixSum_le T H q.pos.le hκ i (Fintype.card V * k) hΦ k ∅
    (by simp)
  simp only [card_empty, pow_zero, one_mul] at h
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) h
  simp [prior_mass, Present]

/-- **Markov at `2K/p`**: `π(Y_i > 2K/p) ≤ 2^{−k}`. -/
theorem prior_probOf_yCount_gt {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) (i : ι) :
    (prior T H hE q).probOf (fun x => 2 * (momentConst H c / q.p) < yCount T H i x)
      ≤ (2 ^ k)⁻¹ := by
  set κ := momentConst H c / q.p with hκdef
  have hκ : 0 < κ := div_pos (momentConst_pos hE (c_pos_of q hp)) q.pos
  have hpt : ∀ x : ι → Bool,
      (if 2 * κ < (yCount T H i x : ℝ) then (prior T H hE q).mass x else 0)
        ≤ (prior T H hE q).mass x * (yCount T H i x : ℝ) ^ k / (2 * κ) ^ k := by
    intro x
    have hm := (prior T H hE q).mass_nonneg x
    split_ifs with h
    · rw [mul_div_assoc]
      refine le_mul_of_one_le_right hm ?_
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) h.le k
    · positivity
  calc (prior T H hE q).probOf (fun x => 2 * κ < yCount T H i x)
      ≤ ∑ x : ι → Bool, (prior T H hE q).mass x * (yCount T H i x : ℝ) ^ k / (2 * κ) ^ k :=
        sum_le_sum fun x _ => hpt x
    _ = (∑ x : ι → Bool, (prior T H hE q).mass x * (yCount T H i x : ℝ) ^ k) / (2 * κ) ^ k := by
        rw [sum_div]
    _ ≤ κ ^ k / (2 * κ) ^ k :=
        div_le_div_of_nonneg_right (prior_moment_le hE q hθ hγ hn hc0 hc1 hp k hk i)
          (by positivity)
    _ = (2 ^ k)⁻¹ := by
        rw [mul_pow]
        field_simp

end Moment

namespace Extra

section Moment

variable {T : Host ι W n} {H : SimpleGraph V} [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The interaction tail**: `μ(some Y_i > 2K/p) ≤ n²/2^k`, by domination (`Y_i` increases
with the input) and a union bound over the at most `n²` slots. -/
theorem negDist_probOf_yCount_gt {θ γ : ℝ} (hθ : OverlapHyp H θ) (hγ : OverlapGap H θ γ)
    (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-θ)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ) :
    (negDist T H hE Fc q).probOf (fun x => ∃ i, 2 * (momentConst H c / q.p) < yCount T H i x)
      ≤ n ^ 2 / 2 ^ k := by
  have hup : ∀ i : ι, IsUpperSet
      {x : ι → Bool | 2 * (momentConst H c / q.p) < yCount T H i x} := by
    intro i a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact ha.trans_le (Nat.cast_le.mpr (yCount_mono i hab))
  calc (negDist T H hE Fc q).probOf (fun x => ∃ i, 2 * (momentConst H c / q.p) < yCount T H i x)
      ≤ ∑ i : ι, (negDist T H hE Fc q).probOf
          (fun x => 2 * (momentConst H c / q.p) < yCount T H i x) :=
        FinDist.probOf_le_sum _ univ
          (fun i x => 2 * (momentConst H c / q.p) < yCount T H i x)
          fun x ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩
    _ ≤ ∑ _i : ι, ((2 : ℝ) ^ k)⁻¹ := by
        refine sum_le_sum fun i _ => ?_
        exact ((subCB T H hE Fc q).probOf_le_prior _ (hup i)).trans
          (prior_probOf_yCount_gt hE q hθ hγ hn hc0 hc1 hp k hk i)
    _ = (Fintype.card ι : ℝ) * (2 ^ k)⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ n ^ 2 / 2 ^ k := by
        rw [div_eq_mul_inv]
        gcongr
        exact_mod_cast T.card_slot_le

end Moment

end Extra

empty_family negDist_probOf_yCount_gt

end QuantumQueryProblems.FourCycle.Subgraph
