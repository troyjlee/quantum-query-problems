import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.RecursiveSampler

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumSTCut.Upper
open Matrix Finset
open scoped Matrix BigOperators Classical

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype V] [DecidableEq V]

noncomputable def inputGram {n : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℝ) (s t : σ → V) : Matrix V V ℝ :=
  recordGram (fun i => w (x (φ i))) (fun i => incidence (s (x (φ i))) (t (x (φ i))))

def GoodSketch {n L : ℕ} (x : ι → σ) (φ : Fin n ↪ ι)
    (w : σ → ℝ) (s t : σ → V) (a : ℝ) : Option (SketchCode ι σ L) → Prop
  | none => False
  | some K => EnergySandwich a (inputGram x φ w s t) (decodeSketch L w s t K)

theorem failureMass_ret_indicator {A : Type} [Fintype A] [DecidableEq A]
    (x : ι → σ) (y : A) (good : A → Prop) :
    failureMass x (.ret y) good = if good y then 0 else 1 := by
  unfold failureMass
  rw [Finset.sum_eq_single y]
  · simp [Prog.law]
  · intro z _ hz
    simp [Prog.law, hz]
  · simp

theorem failureMass_readout_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : ι → σ) (p : Prog ι σ A) (f : A → B) (good : B → Prop) :
    failureMass x (seqProg (fun a => .ret (f a)) p) good =
      failureMass x p (fun a => good (f a)) := by
  rw [failureMass_seq, failureMass]
  apply Finset.sum_congr rfl
  intro a _
  rw [failureMass_ret_indicator]
  by_cases h : good (f a) <;> simp [h]

/-- Sum the guaranteed masses of the single exact answer per coin. Wrong-coin
and wrong-answer outcomes are all accounted for by the complement. -/
theorem failureMass_le_coins {C R : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype R] [DecidableEq R]
    (x : ι → σ) (p : Prog ι σ (C × R)) (truth : C → R) (good : C × R → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (hprob : ∀ c, (1 - ε) / Fintype.card C ≤ p.law x (c, truth c)) :
    failureMass x p good ≤ ε + (𝔼 c, if good (c, truth c) then (0 : ℝ) else 1) := by
  let a : ℝ := Fintype.card C
  have ha : 0 < a := by
    change (0 : ℝ) < (Fintype.card C : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card C)
  let f (c : C) := (c, truth c)
  let mass (y : C × R) := if good y then p.law x y else 0
  let bad (c : C) : ℝ := if good (f c) then 0 else 1
  have hf : Function.Injective f := fun c d h => congrArg Prod.fst h
  have hsum (c : C) : ((1 - ε) - bad c) / a ≤ mass (f c) := by
    by_cases hc : good (f c)
    · simpa [bad, mass, hc] using hprob c
    · simp only [bad, mass, hc, ite_false]
      apply div_nonpos_of_nonpos_of_nonneg _ ha.le
      linarith only [hε]
  have hdom : (∑ c, mass (f c)) ≤ ∑ y, mass y := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hf h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => by
      unfold mass
      split
      · exact Prog.law_nonneg x p y
      · exact le_rfl)
  have hmass : failureMass x p good + (∑ y, mass y) = 1 := by
    rw [failureMass, ← Finset.sum_add_distrib, ← p.sum_law x]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : good y <;> simp [mass, hy]
  have hbound : (1 - ε) - (𝔼 c, bad c) ≤ ∑ y, mass y := by
    calc
      _ = ∑ c, ((1 - ε) - bad c) / a := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul,
          Fintype.expect_eq_sum_div_card]
        change _ = a * (1 - ε) / a - _
        rw [mul_comm a, mul_div_cancel_right₀ _ ha.ne']
      _ ≤ ∑ c, mass (f c) := Finset.sum_le_sum fun c _ => hsum c
      _ ≤ _ := hdom
  change _ ≤ ε + (𝔼 c, bad c)
  linarith only [hmass, hbound]

theorem fullSketchProg_failure_zero {n L : ℕ} [NeZero L] (φ : Fin n ↪ ι)
    (x : ι → σ) (w : σ → ℝ) (s t : σ → V) (hw : ∀ v, 0 ≤ w v)
    {a : ℝ} (ha : 0 ≤ a) :
    failureMass x (fullSketchProg (L := L) φ) (GoodSketch x φ w s t a) = 0 := by
  let y : Option (SketchCode ι σ L) := some (fullSketchCode φ (fun i => some (x (φ i))))
  have hg : GoodSketch x φ w s t a y := by
    change EnergySandwich a (inputGram x φ w s t) (decodeSketch L w s t _)
    rw [decode_fullSketchCode]
    intro v
    have h := (recordGram_posSemidef (fun i => w (x (φ i))) (fun i => hw _)
      (fun i => incidence (s (x (φ i))) (t (x (φ i))))).dotProduct_mulVec_nonneg v
    rw [star_trivial] at h
    have hc := mul_nonneg ha h
    unfold inputGram
    constructor <;> nlinarith only [hc]
  unfold failureMass
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b = y
  · simp [hb, hg]
  · have hh := fullSketchProg_law (L := L) φ x b
    change _ = (if b = y then 1 else 0) at hh
    simp [hh, hb]

/-- Failure at a fixed good child stage is charged separately to spectral error,
enumeration error and the coin-overflow event. -/
theorem sketchProg_failure_le {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (x : ι → σ) (φ : Fin n ↪ ι) (w : σ → ℝ) (s t : σ → V)
    (hw : ∀ v, 0 ≤ w v) (hends : ∀ v, 0 < w v → s v ≠ t v)
    (S : Finset (Fin n)) (H : Matrix V V ℝ)
    (hH : EnergySandwich (1 / 2) (sampleGram S (w ∘ x ∘ φ) (s ∘ x ∘ φ) (t ∘ x ∘ φ)) H)
    (hα : 0 < P.multiplier n) {p : ℕ} (hp : 0 < p) (hdim : Fintype.card V ≤ 2 ^ p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hover : 16 * (p : ℝ) * (P.multiplier n)⁻¹ ≤ (a / 2) ^ 2) :
    failureMass x (sketchProg (L := L) P φ H w s t) (GoodSketch x φ w s t a) ≤
      (1 / 2 : ℝ) ^ P.repeats n + (1 / 2 : ℝ) ^ (2 * p) +
      (𝔼 coin : Fin n → Fin L, if P.cap (Fintype.card V) n <
        freshMarkCount (sketchNumerators L (P.multiplier n) (w ∘ x ∘ φ)
          (s ∘ x ∘ φ) (t ∘ x ∘ φ) H) coin then (1 : ℝ) else 0) := by
  let α := P.multiplier n
  let cap := P.cap (Fintype.card V) n
  let truth (coin : Fin n → Fin L) := enumUpTo (sketchMark α H w s t coin) cap (x ∘ φ)
  let good (r : (Fin n → Fin L) × Option (Finset (Fin n × σ))) :=
    GoodSketch x φ w s t a (codeLevelAnswer P φ H w s t r)
  let k := sketchNumerators L α (w ∘ x ∘ φ) (s ∘ x ∘ φ) (t ∘ x ∘ φ) H
  let T (coin : Fin n → Fin L) :=
    recordGram (fun i => bernoulliCoefficient (w (x (φ i))) (k i) (coin i))
      (fun i => incidence (s (x (φ i))) (t (x (φ i))))
  let invG := inputGram x φ w s t
  have hcoin (coin : Fin n → Fin L) :
      (if good (coin, truth coin) then (0 : ℝ) else 1) ≤
        (if EnergySandwich a invG (T coin) then 0 else 1) +
        (if cap < freshMarkCount k coin then 1 else 0) := by
    by_cases hcap : cap < freshMarkCount k coin
    · by_cases hs : EnergySandwich a invG (T coin)
      all_goals (by_cases hg : good (coin, truth coin) <;> simp [hcap, hs, hg])
    · by_cases hs : EnergySandwich a invG (T coin)
      · have hcard : (markedSet (sketchMark α H w s t coin) (x ∘ φ)).card ≤ cap := by
          rw [sketchMark_markedSet_card]
          exact Nat.le_of_not_gt hcap
        obtain ⟨R, hR⟩ : ∃ R, truth coin = some R := by
          unfold truth enumUpTo
          rw [ite_eq_left hcard]
          exact ⟨_, rfl⟩
        have hg : good (coin, truth coin) := by
          change GoodSketch x φ w s t a (codeLevelAnswer P φ H w s t (coin, truth coin))
          rw [hR]
          change EnergySandwich a invG (decodeSketch L w s t (packSketch φ
            (levelNumer L α H w s t) R))
          rw [decode_packLevel, decodeLevelGram_eq_bernoulli_of_enumUpTo α H w s t coin
            (x ∘ φ) cap R hR]
          exact hs
        simp [hcap, hs, hg]
      · by_cases hg : good (coin, truth coin) <;> simp [hcap, hs, hg]
  have hspec : (𝔼 coin : Fin n → Fin L, if EnergySandwich a invG (T coin) then (0 : ℝ) else 1) ≤
      (1 / 2 : ℝ) ^ (2 * p) :=
    sketchBernoulli_sandwich_tail (w ∘ x ∘ φ) (fun _ => hw _) (s ∘ x ∘ φ) (t ∘ x ∘ φ)
      (fun _ => hends _) S H hH hα hp hdim ha ha1 hover
  have h := failureMass_le_coins x (rawSketchProg (L := L) P φ H w s t) truth good
    (pow_nonneg (by norm_num) _) ((rawSketchProg_spec (L := L) P φ H w s t).2.1 x)
  have h1 : (𝔼 coin, if good (coin, truth coin) then (0 : ℝ) else 1) ≤
      (𝔼 coin : Fin n → Fin L, if EnergySandwich a invG (T coin) then (0 : ℝ) else 1) +
        (𝔼 coin : Fin n → Fin L, if cap < freshMarkCount k coin then (1 : ℝ) else 0) := by
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => hcoin c
  rw [sketchProg, failureMass_readout_eq]
  exact h.trans (by linarith only [h1, hspec])

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
