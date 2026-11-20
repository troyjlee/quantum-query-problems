import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SamplerEvents

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Sum the failure masses along the actual recursive sampler
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumSTCut.Upper
open Matrix Finset
open scoped Matrix BigOperators Classical

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype V] [DecidableEq V]

theorem failureMass_publicUniform {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] (x : ι → σ) (k : A → Prog ι σ B) (good : B → Prop) :
    failureMass x (publicUniform k) good = 𝔼 a, failureMass x (k a) good := by
  simp only [failureMass, publicUniform_law, Fintype.expect_eq_sum_div_card]
  have h (b : B) : (if good b then 0 else ((∑ a, (k a).law x b) / Fintype.card A)) =
      ∑ a, (if good b then 0 else (k a).law x b) / Fintype.card A := by
    by_cases hb : good b <;> simp [hb, Finset.sum_div]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]

theorem expect_halfChild_eq {n : ℕ} (f : Finset (Fin n) → ℝ) :
    (𝔼 S : HalfChild n, f S.val) = 𝔼 S ∈ halfChildren n, f S := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_coe, Finset.sum_coe_sort]

theorem inputGram_half_eq {n : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℝ) (s t : σ → V) (S : HalfChild n) :
    inputGram x ((halfEmbed S).trans φ) w s t =
      sampleGram S.val (w ∘ x ∘ φ) (s ∘ x ∘ φ) (t ∘ x ∘ φ) :=
  halfGram_eq_mask S (w ∘ x ∘ φ) (s ∘ x ∘ φ) (t ∘ x ∘ φ)

theorem goodSketch_weaken {n L : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℝ) (s t : σ → V) (hw : ∀ v, 0 ≤ w v)
    {a b : ℝ} (hab : a ≤ b) {o : Option (SketchCode ι σ L)}
    (ho : GoodSketch x φ w s t a o) : GoodSketch x φ w s t b o := by
  cases o with
  | none => exact ho
  | some K =>
    intro v
    have hp : 0 ≤ v ⬝ᵥ inputGram x φ w s t *ᵥ v := by
      have h := (recordGram_posSemidef (fun i => w (x (φ i))) (fun i => hw _)
        (fun i => incidence (s (x (φ i))) (t (x (φ i))))).dotProduct_mulVec_nonneg v
      simpa only [star_trivial, inputGram] using h
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_left hab 1) hp
    have h2 := mul_le_mul_of_nonneg_right (add_le_add_right hab 1) hp
    exact ⟨h1.trans (ho v).1, (ho v).2.trans h2⟩

/-- The independent conditional child outcomes may have arbitrary actual
quantum probabilities. Charge overflow by their joint, unconditioned law. -/
theorem halfStep_failure_le {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (x : ι → σ) (φ : Fin n ↪ ι) (w : σ → ℝ) (s t : σ → V)
    (hw : ∀ v, 0 ≤ w v) (hends : ∀ v, 0 < w v → s v ≠ t v)
    (hLn : n ≤ L) (hα : 0 < P.multiplier n) (hδ : 0 < P.overflow n)
    {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hover : 16 * (p : ℝ) * (P.multiplier n)⁻¹ ≤ (a / 2) ^ 2)
    (child : HalfChild n → Prog ι σ (Option (SketchCode ι σ L)))
    {e : ℝ}
    (hchild : ∀ S, failureMass x (child S)
      (GoodSketch x ((halfEmbed S).trans φ) w s t (1 / 2)) ≤ e) :
    failureMass x (publicUniform (fun S : HalfChild n =>
      seqProg (fun out => match out with
        | none => .ret none
        | some K => sketchProg (L := L) P φ (decodeSketch L w s t K) w s t) (child S)))
      (GoodSketch x φ w s t a) ≤
      e + ((1 / 2 : ℝ) ^ P.repeats n + (1 / 2 : ℝ) ^ (2 * p) + P.overflow n) := by
  let O := Option (SketchCode ι σ L)
  let d := Fintype.card V
  let e0 : ℝ := (1 / 2 : ℝ) ^ P.repeats n + (1 / 2 : ℝ) ^ (2 * p)
  let G (S : HalfChild n) := GoodSketch (L := L) x ((halfEmbed S).trans φ) w s t (1 / 2)
  let next (o : O) : Prog ι σ O := match o with
    | none => .ret none
    | some K => sketchProg (L := L) P φ (decodeSketch L w s t K) w s t
  let H (o : O) : Matrix V V ℝ := (o.map (decodeSketch L w s t)).getD 0
  let history (S : Finset (Fin n)) (o : O) : ℝ :=
    if h : S ∈ halfChildren n then (child ⟨S,h⟩).law x o else if o = none then 1 else 0
  let ww : Fin n → ℝ := w ∘ x ∘ φ
  let ss : Fin n → V := s ∘ x ∘ φ
  let tt : Fin n → V := t ∘ x ∘ φ
  let ov (S : Finset (Fin n)) (o : O) :=
    𝔼 coin : Fin n → Fin L,
      if EnergySandwich (1 / 2) (sampleGram S ww ss tt) (H o) ∧
        P.cap d n < freshMarkCount (sketchNumerators L (P.multiplier n) ww ss tt (H o)) coin
        then (1 : ℝ) else 0
  have hn (S) (o) : 0 ≤ history S o := by
    dsimp only [history]
    split
    · apply Prog.law_nonneg
    · split <;> norm_num
  have hs (S) : ∑ o, history S o = 1 := by
    by_cases hS : S ∈ halfChildren n
    · simpa only [history, dite_eq_left hS] using (child ⟨S,hS⟩).sum_law x
    · simp only [history, dite_eq_right hS]
      rw [Finset.sum_eq_single (none : O)]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
  have hov : (𝔼 S ∈ halfChildren n, ∑ o, history S o * ov S o) ≤ P.overflow n :=
    good_overflow_probability_le hLn hα.le hδ ww (fun i => hw _) ss tt
      (fun _ o => H o) history hn hs
  have hcont (S : HalfChild n) (o : O) (ho : G S o) :
      failureMass x (next o) (GoodSketch x φ w s t a) ≤ e0 + ov S.val o := by
    cases o with
    | none => exact False.elim (show False from ho)
    | some K =>
      have hb : EnergySandwich (1 / 2) (sampleGram S.val ww ss tt) (H (some K)) := by
        change EnergySandwich (1 / 2) (inputGram x ((halfEmbed S).trans φ) w s t)
          (decodeSketch L w s t K) at ho
        rw [inputGram_half_eq] at ho
        exact ho
      have hb' : EnergySandwich (1 / 2) (sampleGram S.val ww ss tt) (decodeSketch L w s t K) := hb
      have hh := sketchProg_failure_le (L := L) P x φ w s t hw hends S.val
        (decodeSketch L w s t K) hb' hα hp hdim ha ha1 hover
      simpa only [next, e0, ov, H, Option.map_some, Option.getD_some, hb', true_and] using hh
  have hpoint (S : HalfChild n) (o : O) :
      (child S).law x o * failureMass x (next o) (GoodSketch x φ w s t a) ≤
        ((if G S o then 0 else (child S).law x o) +
          (child S).law x o * e0) + (child S).law x o * ov S.val o := by
    have hq := Prog.law_nonneg x (child S) o
    by_cases ho : G S o
    · simpa only [ho, ite_true, zero_add, mul_add] using
        mul_le_mul_of_nonneg_left (hcont S o ho) hq
    · have h1 := mul_le_mul_of_nonneg_left
        (failureMass_le_one x (next o) (GoodSketch x φ w s t a)) hq
      have he : 0 ≤ e0 := by dsimp [e0]; positivity
      have hov0 : 0 ≤ ov S.val o := Finset.expect_nonneg fun coin _ => by split <;> norm_num
      simp only [mul_one] at h1
      simp only [ho, ite_false]
      linarith only [h1, mul_nonneg hq he, mul_nonneg hq hov0]
  have hstep (S : HalfChild n) :
      failureMass x (seqProg next (child S)) (GoodSketch x φ w s t a) ≤
        (e + e0) + ∑ o, history S.val o * ov S.val o := by
    rw [failureMass_seq]
    refine (Finset.sum_le_sum fun o _ => hpoint S o).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      (child S).sum_law x, one_mul]
    have hc := hchild S
    change (∑ o, if G S o then 0 else (child S).law x o) ≤ e at hc
    simp only [history, dite_eq_left S.property]
    linarith only [hc]
  change failureMass x (publicUniform (fun S : HalfChild n => seqProg next (child S)))
    (GoodSketch x φ w s t a) ≤ _
  rw [failureMass_publicUniform]
  calc
    _ ≤ Finset.expect univ (fun S : HalfChild n => (e + e0) + ∑ o, history S.val o * ov S.val o) :=
      Finset.expect_le_expect fun S _ => hstep S
    _ = (e + e0) + (𝔼 S ∈ halfChildren n, ∑ o, history S o * ov S o) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const,
        expect_halfChild_eq (fun S => ∑ o, history S o * ov S o)]
    _ ≤ _ := by
      change _ ≤ e + (e0 + P.overflow n)
      linarith only [hov]

noncomputable def SamplerPlan.error (d : ℕ) (P : SamplerPlan) (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  if h : P.direct d n then 0 else
    P.error d p (n / 2) + ((1 / 2 : ℝ) ^ P.repeats n + (1 / 2 : ℝ) ^ (2 * p n) + P.overflow n)
termination_by n
decreasing_by
  apply Nat.div_lt_self
  · by_contra! hn
    apply h
    exact Or.inl (by omega)
  · decide

/-- The finite capped query driver succeeds for the original unconditioned law.
Each stage is compared to its own exact parent, so relative errors do not multiply. -/
theorem recursiveSampler_failure_le {L : ℕ} [NeZero L] (P : SamplerPlan)
    (x : ι → σ) (w : σ → ℝ) (s t : σ → V)
    (hw : ∀ v, 0 ≤ w v) (hends : ∀ v, 0 < w v → s v ≠ t v)
    (a : ℕ → ℝ) (p : ℕ → ℕ)
    (ha : ∀ n, 0 < a n) (haHalf : ∀ n, a n ≤ 1 / 2)
    (hα : ∀ n, 0 < P.multiplier n) (hδ : ∀ n, 0 < P.overflow n)
    (hp : ∀ n, 0 < p n) (hdim : ∀ n, Fintype.card V ≤ 2 ^ p n)
    (hover : ∀ n, 16 * (p n : ℝ) * (P.multiplier n)⁻¹ ≤ (a n / 2) ^ 2)
    (n : ℕ) (φ : Fin n ↪ ι) (hLn : n ≤ L) :
    failureMass x (recursiveSampler (L := L) P w s t n φ) (GoodSketch x φ w s t (a n)) ≤
      P.error (Fintype.card V) p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recursiveSampler, SamplerPlan.error]
    split
    · rw [fullSketchProg_failure_zero φ x w s t hw (ha n).le]
    · rename_i hskip
      apply halfStep_failure_le P x φ w s t hw hends hLn (hα n) (hδ n) (hp n) (hdim n)
        (ha n) ((haHalf n).trans (by norm_num)) (hover n)
      intro S
      have hs : n / 2 < n := by
        apply Nat.div_lt_self
        · by_contra! hh
          apply hskip
          exact Or.inl (by omega)
        · decide
      let ψ := (halfEmbed S).trans φ
      have hh := ih (n / 2) hs ψ (hs.le.trans hLn)
      refine (Finset.sum_le_sum ?_).trans hh
      intro o _
      change (if GoodSketch (L := L) x ψ w s t (1 / 2) o then 0
        else (recursiveSampler (L := L) P w s t (n / 2) ψ).law x o) ≤
        (if GoodSketch (L := L) x ψ w s t (a (n / 2)) o then 0
        else (recursiveSampler (L := L) P w s t (n / 2) ψ).law x o)
      by_cases hg : GoodSketch (L := L) x ψ w s t (a (n / 2)) o
      · have ht := goodSketch_weaken x ψ w s t hw (haHalf _) hg
        rw [ite_eq_left ht, ite_eq_left hg]
      · by_cases ht : GoodSketch (L := L) x ψ w s t (1 / 2) o
        · rw [ite_eq_left ht, ite_eq_right hg]
          exact Prog.law_nonneg x _ o
        · rw [ite_eq_right ht, ite_eq_right hg]

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
