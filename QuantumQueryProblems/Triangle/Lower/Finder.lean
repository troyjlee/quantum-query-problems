import QuantumQueryProblems.Triangle.Lower.Tests
import QuantumQueryProblems.Triangle.Lower.FinderCost
import QuantumQueryComplexity.Quantum.AdaptiveRun

/-!
# Finding a triangle with a detector

The search-to-decision reduction of Cornelissen–Gilani–Patro [CGP26, Lemma 3.4], made explicit
and deterministic. Given optimal detectors at every size, it finds a triangle in an `N`-vertex
graph with `O(D(N))` value queries, where `D = detCost`.

**The algorithm.** It keeps a vertex set `S`, initially all of `Fin N`, that contains a triangle
with high probability. At level `j`, `|S| ≤ m_j = ⌊N/2^j⌋`.

1. Split `S` into 8 parts of nearly equal size. A triangle has at most three vertices, so it lies
   in the union of some three parts. There are 56 such unions, each of size at most `m_{j+1}`
   once `m_j ≥ 25`.
2. Test each union `U` for a triangle:
   * take the optimal XOR detector for `m_{j+1}` vertices;
   * run it on the subgraph induced on `U`, with the remaining vertices isolated (index
     restriction, `QAlg.restrictIdx`);
   * convert it to the value oracle (`QAlg.simToStd`, 2 value queries per query);
   * amplify it to error `2^{-(j+9)}` by `12(j+9)` runs (`amplify_plurality`;
     `(4/3)¹² ≤ 32`).
3. Replace `S` by a union that tested positive (`nextSet`). The choice of the next tests depends
   on this outcome, so the levels are composed adaptively (`Realizes.bind`, packaged with the
   success bookkeeping as `realizes_step`).
4. When `m_j < 25`, read all pairs of `S` and output a triangle among them, using at most
   `4·300 = 1200` value queries.

The total error is at most `∑_j 56·2^{-(j+9)} < 1/3`. Regularity gives
`D(m_{j+1}) ≤ 2359296 · D(N) / 2^{(j+1)/2}`, so the cost is at most
`∑_j 1344 (j + 9) D(m_{j+1}) + 1200 ≤ 10¹¹ D(N) + 1200`. Here `1344 = 56 · 12 · 2` and
`∑_j (j + 9) 2^{-(j+1)/2} < 27.6`.

This replaces [CGP26]'s random choice of a sub-vertex-set by a deterministic partition (a change
of proof). It also recurses along a single chain, with geometrically decreasing error, instead
of making three recursive calls with certificate checks.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-! ## One adaptive step, read through a success predicate -/

section Step

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {X : Type} [Finite X]

/-- **One adaptive step of the chain.** Run an algorithm with outcome law `P`; on outcome `a`, run
the algorithm with law `Q a`, and move to the state `next a b`. If from every good state `a`
the step reaches a good state with probability at least `1 - δ`, the good mass is multiplied by
at least `1 - δ`. The composition is `Realizes.bind` followed by `Realizes.map`. -/
theorem realizes_step {α β α' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] {read : X → ι → σ} {q₁ q₂ : ℕ} {P : X → α → ℝ}
    (hP : Realizes read q₁ P) {Q : α → X → β → ℝ} (hQ : ∀ a, Realizes read q₂ (Q a))
    (next : α → β → α') (good : X → α → Prop) (good' : X → α' → Prop)
    [∀ x, DecidablePred (good x)] [∀ x, DecidablePred (good' x)] {δ : ℝ}
    (hstep : ∀ x a, good x a →
      1 - δ ≤ ∑ b ∈ Finset.univ.filter (fun b => good' x (next a b)), Q a x b) :
    ∃ P' : X → α' → ℝ, Realizes read (q₁ + q₂) P' ∧
      ∀ x, (1 - δ) * ∑ a ∈ Finset.univ.filter (good x), P x a ≤
        ∑ a' ∈ Finset.univ.filter (good' x), P' x a' := by
  have := Fintype.ofFinite X
  have hM := (hP.bind hQ).map (fun p : α × β => next p.1 p.2)
  refine ⟨_, hM, fun x => ?_⟩
  set F : α × β → ℝ := fun p => P x p.1 * Q p.1 x p.2 with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg (hP.nonneg x p.1) ((hQ p.1).nonneg x p.2)
  -- regroup the good mass of the second stage by first-stage outcome
  have hfib : (∑ a' ∈ Finset.univ.filter (good' x),
        ∑ p ∈ Finset.univ.filter (fun p : α × β => next p.1 p.2 = a'), F p)
      = ∑ p ∈ Finset.univ.filter (fun p : α × β => good' x (next p.1 p.2)), F p := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter
        (fun p : α × β => good' x (next p.1 p.2))) (t := Finset.univ.filter (good' x))
        (g := fun p : α × β => next p.1 p.2) (fun p hp => by simpa using hp)]
    refine Finset.sum_congr rfl fun a' ha' => Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    constructor
    · intro h; exact ⟨h ▸ ha', h⟩
    · exact fun h => h.2
  have hsplit : (∑ p ∈ Finset.univ.filter (fun p : α × β => good' x (next p.1 p.2)), F p)
      = ∑ a, P x a * ∑ b ∈ Finset.univ.filter (fun b => good' x (next a b)), Q a x b := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hfib, hsplit, Finset.mul_sum]
  calc ∑ a ∈ Finset.univ.filter (good x), (1 - δ) * P x a
      ≤ ∑ a ∈ Finset.univ.filter (good x),
          P x a * ∑ b ∈ Finset.univ.filter (fun b => good' x (next a b)), Q a x b := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hstep x a (Finset.mem_filter.mp ha).2)
          (hP.nonneg x a)
    _ ≤ ∑ a, P x a * ∑ b ∈ Finset.univ.filter (fun b => good' x (next a b)), Q a x b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
          mul_nonneg (hP.nonneg x a) (Finset.sum_nonneg fun b _ => (hQ a).nonneg x b)

/-- `realizes_step` when from every good state a single outcome of the step reaches a good
state with probability at least `1 - δ`. -/
theorem realizes_step_of_exists {α β α' : Type} [Fintype α] [DecidableEq α] [Finite β]
    [DecidableEq β] [Fintype α'] [DecidableEq α'] {read : X → ι → σ} {q₁ q₂ : ℕ}
    {P : X → α → ℝ} (hP : Realizes read q₁ P) {Q : α → X → β → ℝ}
    (hQ : ∀ a, Realizes read q₂ (Q a)) (next : α → β → α') (good : X → α → Prop)
    (good' : X → α' → Prop) [∀ x, DecidablePred (good x)] [∀ x, DecidablePred (good' x)]
    {δ : ℝ} (hstep : ∀ x a, good x a → ∃ b, good' x (next a b) ∧ 1 - δ ≤ Q a x b) :
    ∃ P' : X → α' → ℝ, Realizes read (q₁ + q₂) P' ∧
      ∀ x, (1 - δ) * ∑ a ∈ Finset.univ.filter (good x), P x a ≤
        ∑ a' ∈ Finset.univ.filter (good' x), P' x a' := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite β
  exact realizes_step hP hQ next good good' fun x a ha => by
    obtain ⟨b, hb, hle⟩ := hstep x a ha
    exact hle.trans (Finset.single_le_sum (fun b _ => (hQ a).nonneg x b) (by simpa using hb))

end Step

/-- The good mass of an algorithm's outcomes is its success probability. -/
private lemma successProbOn_eq_sum {O W : Type} [Fintype O] [DecidableEq O] [Fintype W]
    [DecidableEq W] {N : ℕ} (A : QAlg (Sym2 (Fin N)) Bool O W) (q : ℕ)
    (Good : SimpleGraph (Fin N) → O → Prop) [∀ G, DecidablePred (Good G)]
    (G : SimpleGraph (Fin N)) :
    successProbOn A q adjRead Good G
      = ∑ o ∈ Finset.univ.filter (Good G), A.prob (adjRead G) q o := by
  rw [successProbOn, goodProb_eq_sum, Finset.sum_filter]
  rfl

/-- The errors of the levels: `∑_{i < J} 56 / 2^{i+9} ≤ 56/256`. -/
private lemma levelErr_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (56 / 2 ^ (i + 9) : ℝ) ≤ 56 / 256 := by
  have key : ∀ J : ℕ, ∑ i ∈ Finset.range J, (56 / 2 ^ (i + 9) : ℝ) + 56 / 2 ^ (J + 8)
      = 56 / 256 := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
        rw [Finset.sum_range_succ]
        have h2 : (56 / 2 ^ (J + 9) : ℝ) + 56 / 2 ^ (J + 1 + 8) = 56 / 2 ^ (J + 8) := by
          rw [show J + 1 + 8 = J + 9 by ring, show (2 : ℝ) ^ (J + 9) = 2 ^ (J + 8) * 2 by ring]
          field_simp
          ring
        linarith
  have := key J
  have hpos : (0 : ℝ) ≤ 56 / 2 ^ (J + 8) := by positivity
  linarith

/-- **The finder.** For every `N ≥ 1` there is a value-oracle algorithm that makes
`q ≤ 10¹¹ · D(N) + 1200` queries and outputs a triangle with probability at least `2/3` on every
`N`-vertex graph that contains one. -/
theorem exists_finder {N : ℕ} (hN : 0 < N) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W) (q : ℕ),
      (q : ℝ) ≤ 100000000000 * detCost N + 1200 ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        2 / 3 ≤ successProbOn A q adjRead (fun G o => IsTriangleOut G o) G := by
  classical
  -- the number of levels: the first `J` with `⌊N/2^J⌋ < 25`
  have hex : ∃ j, N / 2 ^ j < 25 :=
    ⟨N, by rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self)]; norm_num⟩
  set J := Nat.find hex with hJ
  have hJ25 : N / 2 ^ J < 25 := Nat.find_spec hex
  -- the chain of levels
  have chain : ∀ j, j ≤ J → ∃ P : SimpleGraph (Fin N) → Finset (Fin N) → ℝ,
      Realizes adjRead (∑ i ∈ Finset.range j, 1344 * (i + 9) * detCost (N / 2 ^ i / 2)) P ∧
      ∀ G : SimpleGraph (Fin N), ¬ G.CliqueFree 3 →
        1 - ∑ i ∈ Finset.range j, (56 / 2 ^ (i + 9) : ℝ) ≤
          ∑ S ∈ Finset.univ.filter (fun S => HasTriIn G S ∧ S.card ≤ N / 2 ^ j), P G S := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨_, ((realizes_zero_tuple (ι := Sym2 (Fin N)) (σ := Bool)
          (adjRead : SimpleGraph (Fin N) → _)).map fun _ => (Finset.univ : Finset (Fin N))), ?_⟩
        intro G hG
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
        have hmem : (Finset.univ : Finset (Fin N)) ∈ Finset.univ.filter
            (fun S => HasTriIn G S ∧ S.card ≤ N / 2 ^ 0) := by
          simp [hasTriIn_univ hG]
        refine le_trans ?_ (Finset.single_le_sum (fun S _ => Finset.sum_nonneg
          fun _ _ => zero_le_one) hmem)
        simp
    | succ j ih =>
        intro hj
        obtain ⟨P, hP, hgood⟩ := ih (by omega)
        have hm : 25 ≤ N / 2 ^ j := by
          have := Nat.find_min hex (show j < J by omega)
          omega
        have hdiv : N / 2 ^ j / 2 = N / 2 ^ (j + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        choose W hW hW' A hA using fun S : Finset (Fin N) =>
          exists_level S (N / 2 ^ j / 2) (j + 9) (by omega)
        have hQ : ∀ S, Realizes adjRead (1344 * (j + 9) * detCost (N / 2 ^ j / 2))
            (fun G b => (A S).prob (adjRead G) (1344 * (j + 9) * detCost (N / 2 ^ j / 2)) b) :=
          fun S => ⟨W S, hW S, hW' S, A S, fun _ _ => rfl⟩
        obtain ⟨P', hP', hmass⟩ := realizes_step_of_exists hP hQ nextSet
          (fun G S => HasTriIn G S ∧ S.card ≤ N / 2 ^ j)
          (fun G S => HasTriIn G S ∧ S.card ≤ N / 2 ^ (j + 1)) (δ := 56 / 2 ^ (j + 9))
          fun G S ⟨hS, hcard⟩ => ⟨_, ⟨hasTriIn_nextSet hcard hm hS,
            hdiv ▸ card_nextSet_le hcard hm _⟩, hA S G⟩
        refine ⟨P', by rw [Finset.sum_range_succ]; exact hP', fun G hG => ?_⟩
        have h1 := hmass G
        have h2 := hgood G hG
        have hE : (0 : ℝ) ≤ ∑ i ∈ Finset.range j, (56 / 2 ^ (i + 9) : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hd0 : (0 : ℝ) ≤ 56 / 2 ^ (j + 9) := by positivity
        have hδ : (56 / 2 ^ (j + 9) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (2 : ℝ) ^ 9 ≤ 2 ^ (j + 9) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        rw [Finset.sum_range_succ]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - 56 / 2 ^ (j + 9)),
          mul_nonneg hd0 hE]
  -- the base case
  obtain ⟨P, hP, hgood⟩ := chain J le_rfl
  choose W hW hW' A hA using fun S : Finset (Fin N) => exists_base hN S
  have hQ : ∀ S, Realizes adjRead 1200 (fun G o => (A S).prob (adjRead G) 1200 o) :=
    fun S => ⟨W S, hW S, hW' S, A S, fun _ _ => rfl⟩
  obtain ⟨P', hP', hmass⟩ := realizes_step hP hQ (fun _ o => o)
    (fun G S => HasTriIn G S ∧ S.card ≤ N / 2 ^ J) (fun G o => IsTriangleOut G o)
    (δ := 0) (by
      rintro G S ⟨hS, hcard⟩
      have := hA S G (by omega) hS
      rw [successProbOn_eq_sum] at this
      simpa using this)
  obtain ⟨V, hV, hV', B, hB⟩ := hP'
  refine ⟨V, hV, hV', B,
    (∑ i ∈ Finset.range J, 1344 * (i + 9) * detCost (N / 2 ^ i / 2)) + 1200, ?_,
    fun G hG => ?_⟩
  · have hc := levelCost_le N J
    push_cast at hc ⊢
    linarith
  · rw [successProbOn_eq_sum]
    simp_rw [hB]
    have h1 := hmass G
    have h2 := hgood G hG
    have h3 := levelErr_le J
    simp only [sub_zero, one_mul] at h1
    linarith

end QuantumQueryProblems.Triangle.Lower
