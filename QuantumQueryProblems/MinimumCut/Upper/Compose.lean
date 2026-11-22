import QuantumQueryComplexity.Quantum.AdaptiveRun
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.Relation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Composing algorithms for relations

Tools to compose the subroutines of the minimum-cut algorithm, for the library's native value
oracle. An algorithm solves a relation `R` with error `ε` (`SolvesWithErrorOn`) when, on every
promise input `x`, its output satisfies `R x` with probability at least `1 − ε`.

* **Post-processing** (`solves_postcomp`): a map `φ` sending every valid output to a valid output
  of a second relation keeps the error and the budget.
* **Sequential composition** (`solves_seq`): run an algorithm solving `R₁` with error `ε₁` and
  `q₁` queries; then, chosen by its output `o`, an algorithm that succeeds with probability at least
  `1 − ε₂` on every input `x` with `R₁ x o`, in `q₂` queries. The pair of outputs satisfies `R₂`
  with error `ε₁ + ε₂`, in `q₁ + q₂` queries. The second algorithm is selected coherently by the
  library's adaptive composition (`Realizes.bind`), after the first output is corestricted to the
  finite set of values its readout takes. Each second-stage guarantee holds conditionally on the
  first output, so the errors add.
* **Measurements** (`sum_ite_qProb_le`, `goodProb_eq_sum_of_mem`, `goodProb_mono`, …): the valid
  mass of a measurement through a finite set of outcomes, shared with the sparsifier's adjacency
  array adapter.
-/

namespace QuantumQueryProblems.MinimumCut.Upper

open Finset QuantumQueryComplexity

/-! ## Measurements: the valid mass through a finite set of outcomes -/

/-- The valid outcomes of a finite set `R`, weighted by their probabilities, are the basis states
that read into `R` with a valid output. -/
lemma sum_ite_qProb {H O O' : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (f : O → O') (G : O' → Prop) [DecidablePred G] (ψ : H → ℂ) (R : Finset O) :
    ∑ o ∈ R, (if G (f o) then qProb rd ψ o else 0) =
      ∑ h, if rd h ∈ R then (if G (f (rd h)) then Complex.normSq (ψ h) else 0) else 0 := by
  simp only [qProb]
  rw [show (∑ o ∈ R, if G (f o) then ∑ h, (if rd h = o then Complex.normSq (ψ h) else 0) else 0)
      = ∑ o ∈ R, ∑ h, if rd h = o then (if G (f o) then Complex.normSq (ψ h) else 0) else 0 from
    Finset.sum_congr rfl fun o _ => by by_cases hg : G (f o) <;> simp [hg]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq]

/-- Any finite set of outcomes carries at most the valid mass. -/
lemma sum_ite_qProb_le {H O O' : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (f : O → O') (G : O' → Prop) [DecidablePred G] (ψ : H → ℂ) (R : Finset O) :
    ∑ o ∈ R, (if G (f o) then qProb rd ψ o else 0) ≤ goodProb (fun h => f (rd h)) G ψ := by
  classical
  rw [sum_ite_qProb, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  split_ifs <;> simp [Complex.normSq_nonneg]

/-- A finite set of outcomes containing every value of the readout carries all of the valid
mass. -/
lemma goodProb_eq_sum_of_mem {H O : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) (T : Finset O) (hT : ∀ h, rd h ∈ T) :
    goodProb rd G ψ = ∑ o ∈ T, (if G o then qProb rd ψ o else 0) := by
  classical
  have h := sum_ite_qProb rd id G ψ T
  simp only [id] at h
  rw [h, goodProb_eq_sum_ite]
  exact Finset.sum_congr rfl fun h _ => by rw [ite_eq_left (hT h)]

/-- The set of outcomes the readout can announce carries all of the valid mass. -/
lemma goodProb_eq_sum_image {H O : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (G : O → Prop) [DecidablePred G] (ψ : H → ℂ) :
    goodProb rd G ψ = ∑ o ∈ univ.image rd, (if G o then qProb rd ψ o else 0) :=
  goodProb_eq_sum_of_mem rd G ψ _ fun h => Finset.mem_image_of_mem rd (Finset.mem_univ h)

/-- A weaker relation has at least the valid mass. -/
lemma goodProb_mono {H O : Type} [Fintype H] (rd : H → O) {G₁ G₂ : O → Prop}
    [DecidablePred G₁] [DecidablePred G₂] (hG : ∀ o, G₁ o → G₂ o) (ψ : H → ℂ) :
    goodProb rd G₁ ψ ≤ goodProb rd G₂ ψ := by
  classical
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases h1 : G₁ (rd h)
  · simp [h1, hG _ h1]
  · by_cases h2 : G₂ (rd h) <;> simp [h1, h2, Complex.normSq_nonneg]

/-- Equivalent relations have the same valid mass. -/
lemma goodProb_congr {H O : Type} [Fintype H] (rd : H → O) {G₁ G₂ : O → Prop}
    [DecidablePred G₁] [DecidablePred G₂] (hG : ∀ o, G₁ o ↔ G₂ o) (ψ : H → ℂ) :
    goodProb rd G₁ ψ = goodProb rd G₂ ψ :=
  le_antisymm (goodProb_mono rd (fun o => (hG o).1) ψ) (goodProb_mono rd (fun o => (hG o).2) ψ)

/-- A common factor of the valid terms. -/
lemma sum_ite_mul_left {α : Type} (R : Finset α) (p : α → Prop) [DecidablePred p]
    (a : ℝ) (f : α → ℝ) :
    ∑ y ∈ R, (if p y then a * f y else 0) = a * ∑ y ∈ R, (if p y then f y else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

section Algorithms

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- An algorithm realizes its own outcome law. -/
lemma realizes_of_alg {O W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq O]
    (read : Y → ι → σ) (A : QAlg ι σ O W) (q : ℕ) :
    Realizes read q (fun y o => A.prob (read y) q o) :=
  ⟨W, inferInstance, inferInstance, A, fun _ _ => rfl⟩

/-- **Post-processing**: a map sending valid outputs to valid outputs keeps the error. -/
lemma solves_postcomp {O O' W X : Type} [Fintype W] [DecidableEq W] [Fintype X]
    {A : QAlg ι σ O W} {q : ℕ} {read : X → ι → σ} {Good : X → O → Prop}
    [∀ x, DecidablePred (Good x)] {Good' : X → O' → Prop} [∀ x, DecidablePred (Good' x)] {δ : ℝ}
    (h : SolvesWithErrorOn A q read Good δ) (φ : O → O')
    (hφ : ∀ x o, Good x o → Good' x (φ o)) :
    SolvesWithErrorOn (A.postcomp φ) q read Good' δ := by
  intro x
  refine (h x).trans ?_
  unfold successProbOn
  rw [QAlg.postcomp_state, QAlg.postcomp_readout]
  exact goodProb_mono _ (fun o ho => hφ x o ho) _

/-- A post-processed output is at least as likely as each of its preimages. -/
lemma prob_postcomp_ge {O O' W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    [DecidableEq O'] (A : QAlg ι σ O W) (φ : O → O') (a : ι → σ) (q : ℕ) (o : O) :
    A.prob a q o ≤ (A.postcomp φ).prob a q (φ o) := by
  rw [QAlg.prob, QAlg.prob, QAlg.postcomp_state, QAlg.postcomp_readout, qProb, qProb]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hh : A.readout h = o
  · simp [hh]
  · rw [ite_eq_right hh]
    split_ifs <;> simp [Complex.normSq_nonneg]

/-- **`A` with its readout corestricted** to the finite set of values the readout takes. -/
private def corestrictAlg {O W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg ι σ O W) : QAlg ι σ {o // o ∈ univ.image A.readout} W where
  init := A.init
  init_isQState := A.init_isQState
  step := A.step
  step_unitary := A.step_unitary
  readout := fun p => ⟨A.readout p, mem_image_of_mem _ (mem_univ p)⟩

private lemma corestrictAlg_state {O W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    (A : QAlg ι σ O W) (a : ι → σ) (t : ℕ) : (corestrictAlg A).state a t = A.state a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QAlg.state_succ, QAlg.state_succ, ih]
    rfl

/-- **Sequential composition of relation solvers**: solve `R₁` with error `ε₁` in `q₁` queries,
then, chosen by the output `o`, run an algorithm that succeeds with probability at least `1 − ε₂`
on every input `x` with `R₁ x o`, in `q₂` queries. The pair of outputs satisfies `R₂` with error
`ε₁ + ε₂`, in `q₁ + q₂` queries. -/
theorem solves_seq {X O O' : Type} [Fintype X] [DecidableEq O] [DecidableEq O']
    {read : X → ι → σ} {q₁ q₂ : ℕ} {ε₁ ε₂ : ℝ} {R₁ : X → O → Prop} [∀ x, DecidablePred (R₁ x)]
    {R₂ : X → O × O' → Prop} [∀ x, DecidablePred (R₂ x)]
    (h₁ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O W),
      SolvesWithErrorOn A q₁ read R₁ ε₁)
    (h₂ : ∀ o, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ O' W),
      ∀ x, R₁ x o → 1 - ε₂ ≤ goodProb A.readout (fun o' => R₂ x (o, o')) (A.state (read x) q₂))
    (hε₂ : 0 ≤ ε₂) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg ι σ (O × O') W),
      SolvesWithErrorOn A (q₁ + q₂) read R₂ (ε₁ + ε₂) := by
  obtain ⟨W₁, hW₁, hW₁', A₁, hA₁⟩ := h₁
  choose W₂ hW₂ hW₂' A₂ hA₂ using h₂
  let _ : ∀ o, Fintype (W₂ o) := hW₂
  let _ : ∀ o, DecidableEq (W₂ o) := hW₂'
  let B₁ := corestrictAlg A₁
  have hr₁ : Realizes read q₁ (fun x r => B₁.prob (read x) q₁ r) := realizes_of_alg read B₁ q₁
  have hr₂ : ∀ r : {o // o ∈ univ.image A₁.readout},
      Realizes read q₂ (fun x o' => (A₂ r.1).prob (read x) q₂ o') :=
    fun r => realizes_of_alg read (A₂ r.1) q₂
  have hb : Realizes read (q₁ + q₂) (fun x (p : {o // o ∈ univ.image A₁.readout} × O') =>
      B₁.prob (read x) q₁ p.1 * (A₂ p.1.1).prob (read x) q₂ p.2) :=
    Realizes.bind (O := {o // o ∈ univ.image A₁.readout}) hr₁ hr₂
  obtain ⟨W, hW, hW', B, hB⟩ := hb
  refine ⟨W, hW, hW', B.postcomp fun p => (p.1.1, p.2), fun x => ?_⟩
  let T : Finset O' := (univ.image A₁.readout).biUnion fun o => univ.image (A₂ o).readout
  unfold successProbOn
  rw [QAlg.postcomp_state, QAlg.postcomp_readout]
  refine le_trans ?_ (sum_ite_qProb_le B.readout (fun p => (p.1.1, p.2)) (R₂ x)
    (B.state (read x) (q₁ + q₂)) (univ ×ˢ T))
  rw [Finset.sum_product]
  -- the inner sums are the second-stage success probabilities
  have hinner : ∀ r : {o // o ∈ univ.image A₁.readout},
      ∑ o' ∈ T, (if R₂ x (r.1, o') then qProb B.readout (B.state (read x) (q₁ + q₂)) (r, o')
        else 0) = B₁.prob (read x) q₁ r *
          goodProb (A₂ r.1).readout (fun o' => R₂ x (r.1, o')) ((A₂ r.1).state (read x) q₂) := by
    intro r
    rw [goodProb_eq_sum_of_mem _ _ _ T fun h => mem_biUnion.2
      ⟨r.1, r.2, mem_image_of_mem _ (mem_univ h)⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    have hb := hB x (r, o')
    split_ifs
    · exact hb
    · simp
  simp only [hinner]
  -- the first stage
  have hS : ∑ r : {o // o ∈ univ.image A₁.readout},
      (if R₁ x r.1 then B₁.prob (read x) q₁ r else 0) = successProbOn A₁ q₁ read R₁ x := by
    have h := goodProb_eq_sum (B₁.readout) (fun r => R₁ x r.1) (B₁.state (read x) q₁)
    simp only [QAlg.prob]
    rw [successProbOn, ← h, goodProb_eq_sum_ite, goodProb_eq_sum_ite, corestrictAlg_state]
    rfl
  have h1 := hA₁ x
  have h1' := successProbOn_le_one (A := A₁) (q := q₁) (read := read) (Good := R₁) x
  have hge : ∑ r : {o // o ∈ univ.image A₁.readout}, (if R₁ x r.1 then
        (1 - ε₂) * B₁.prob (read x) q₁ r else 0) ≤
      ∑ r : {o // o ∈ univ.image A₁.readout}, B₁.prob (read x) q₁ r *
        goodProb (A₂ r.1).readout (fun o' => R₂ x (r.1, o')) ((A₂ r.1).state (read x) q₂) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hp : 0 ≤ B₁.prob (read x) q₁ r := QAlg.prob_nonneg _ _ _ _
    have hg := goodProb_nonneg (A₂ r.1).readout (fun o' => R₂ x (r.1, o'))
      ((A₂ r.1).state (read x) q₂)
    split_ifs with hr
    · have := hA₂ r.1 x hr
      nlinarith
    · exact mul_nonneg hp hg
  rw [sum_ite_mul_left, hS] at hge
  nlinarith [mul_le_mul_of_nonneg_left h1' hε₂]

end Algorithms

end QuantumQueryProblems.MinimumCut.Upper
