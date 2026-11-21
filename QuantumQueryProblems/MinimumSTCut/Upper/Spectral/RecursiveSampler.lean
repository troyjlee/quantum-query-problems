import QuantumQueryProblems.MinimumSTCut.Upper.Spectral.SamplerCodes

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The recursive finite spectral query program

Each stage takes a public uniform subset of exactly half the local address size.
Reinspection always uses the original physical oracle. The finite terminal code
contains the records themselves, not analytic matrices.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper.Spectral

open QuantumQueryComplexity QuantumQueryProblems.MinimumCut.Upper
open QuantumQueryProblems.MinimumSTCut.Upper
open Finset Matrix
open scoped BigOperators Matrix

variable {ι σ V : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype V] [DecidableEq V]

structure SamplerPlan where
  bottom : ℕ
  multiplier : ℕ → ℝ
  overflow : ℕ → ℝ
  repeats : ℕ → ℕ
  repeats_pos : ∀ n, 1 ≤ repeats n

noncomputable def SamplerPlan.cap (d : ℕ) (P : SamplerPlan) (n : ℕ) : ℕ :=
  sampleCap n d (P.multiplier n) (P.overflow n)

def SamplerPlan.direct (d : ℕ) (P : SamplerPlan) (n : ℕ) : Prop :=
  n ≤ P.bottom ∨ P.cap d n = n

open scoped Classical in
noncomputable def SamplerPlan.budget (d : ℕ) (P : SamplerPlan) (n : ℕ) : ℕ :=
  if h : P.direct d n then n else
    P.budget d (n / 2) + (4 * P.repeats n * enumBudget n (P.cap d n) + P.cap d n)
termination_by n
decreasing_by
  apply Nat.div_lt_self
  · by_contra! hn
    apply h
    exact Or.inl (by omega)
  · decide

abbrev HalfChild (n : ℕ) := ↥(halfChildren n)

instance halfChildNonempty (n : ℕ) : Nonempty (HalfChild n) := by
  obtain ⟨S, hS⟩ := halfChildren_nonempty n
  exact ⟨⟨S, hS⟩⟩

/-- Reindex the exact-size child by a local finite domain. -/
noncomputable def halfEquiv {n : ℕ} (S : HalfChild n) : Fin (n / 2) ≃ ↥S.val :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp S.property).2.symm)

noncomputable def halfEmbed {n : ℕ} (S : HalfChild n) : Fin (n / 2) ↪ Fin n :=
  ⟨fun i => (halfEquiv S i).val, fun _ _ h => (halfEquiv S).injective (Subtype.ext h)⟩

theorem univ_map_halfEmbed {n : ℕ} (S : HalfChild n) :
    univ.map (halfEmbed S) = S.val := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (halfEquiv S j).property
  · intro hi
    obtain ⟨j, hj⟩ := (halfEquiv S).surjective ⟨i, hi⟩
    exact Finset.mem_map.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩

theorem halfGram_eq_mask {n : ℕ} (S : HalfChild n) (w : Fin n → ℝ) (s t : Fin n → V) :
    recordGram (w ∘ halfEmbed S)
      (fun i => incidence (s (halfEmbed S i)) (t (halfEmbed S i))) =
      sampleGram S.val w s t := by
  unfold sampleGram recordGram
  have hm := Finset.sum_map (univ : Finset (Fin (n / 2))) (halfEmbed S)
    (fun i => weightedRankOne (w i) (incidence (s i) (t i)))
  change (∑ i, weightedRankOne (w (halfEmbed S i))
    (incidence (s (halfEmbed S i)) (t (halfEmbed S i)))) = _
  rw [← hm, univ_map_halfEmbed]
  have h (i : Fin n) :
      weightedRankOne (if i ∈ S.val then w i else 0) (incidence (s i) (t i)) =
        if i ∈ S.val then weightedRankOne (w i) (incidence (s i) (t i)) else 0 := by
    by_cases hi : i ∈ S.val <;> simp [hi]
  simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

noncomputable def rawSketchProg {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (φ : Fin n ↪ ι) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V) :
    Prog ι σ ((Fin n → Fin L) × Option (Finset (Fin n × σ))) :=
  Classical.choose (exists_sketch_level_prog (L := L) φ (P.multiplier n) H w s t
    (P.cap (Fintype.card V) n) (P.repeats n) (P.repeats_pos n))

theorem rawSketchProg_spec {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (φ : Fin n ↪ ι) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V) :
    let p := rawSketchProg (L := L) P φ H w s t
    let cap := P.cap (Fintype.card V) n
    p.budget ≤ 4 * P.repeats n * enumBudget n cap + cap ∧
    (∀ x coin, (1 - (1 / 2 : ℝ) ^ P.repeats n) / Fintype.card (Fin n → Fin L) ≤
      p.law x (coin, enumUpTo (sketchMark (P.multiplier n) H w s t coin) cap (x ∘ φ))) ∧
    (∀ x coin R, 0 < p.law x (coin, some R) →
      EnumSound φ (sketchMark (P.multiplier n) H w s t coin) cap x R) :=
  Classical.choose_spec (exists_sketch_level_prog (L := L) φ (P.multiplier n) H w s t
    (P.cap (Fintype.card V) n) (P.repeats n) (P.repeats_pos n))

noncomputable def codeLevelAnswer {n L : ℕ} (P : SamplerPlan)
    (φ : Fin n ↪ ι) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V)
    (r : (Fin n → Fin L) × Option (Finset (Fin n × σ))) : Option (SketchCode ι σ L) :=
  r.2.map (packSketch φ (levelNumer L (P.multiplier n) H w s t))

noncomputable def sketchProg {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (φ : Fin n ↪ ι) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V) :
    Prog ι σ (Option (SketchCode ι σ L)) :=
  seqProg (fun r => .ret (codeLevelAnswer P φ H w s t r))
    (rawSketchProg (L := L) P φ H w s t)

theorem sketchProg_budget {n L : ℕ} [NeZero L] (P : SamplerPlan)
    (φ : Fin n ↪ ι) (H : Matrix V V ℝ) (w : σ → ℝ) (s t : σ → V) :
    (sketchProg (L := L) P φ H w s t).budget ≤
      4 * P.repeats n * enumBudget n (P.cap (Fintype.card V) n) + P.cap (Fintype.card V) n := by
  have h := seqProg_budget_le (rawSketchProg (L := L) P φ H w s t)
    (fun r => .ret (codeLevelAnswer P φ H w s t r)) (fun _ => show _ ≤ 0 from le_rfl)
  exact (h.trans (by simpa using (rawSketchProg_spec (L := L) P φ H w s t).1))

open scoped Classical in
/-- Recursive spectral sampler with fixed-size public half children and
a hard worst-case number of physical queries on every branch. -/
noncomputable def recursiveSampler {L : ℕ} [NeZero L] (P : SamplerPlan)
    (w : σ → ℝ) (s t : σ → V) (n : ℕ) (φ : Fin n ↪ ι) :
    Prog ι σ (Option (SketchCode ι σ L)) :=
  if _h : P.direct (Fintype.card V) n then fullSketchProg φ
  else publicUniform (fun S : HalfChild n =>
    seqProg (fun out => match out with
      | none => .ret none
      | some K => sketchProg P φ (decodeSketch L w s t K) w s t)
      (recursiveSampler P w s t (n / 2) ((halfEmbed S).trans φ)))
termination_by n
decreasing_by
  apply Nat.div_lt_self
  · by_contra! hn
    apply _h
    exact Or.inl (by omega)
  · decide

theorem recursiveSampler_budget {L : ℕ} [NeZero L] (P : SamplerPlan)
    (w : σ → ℝ) (s t : σ → V) (n : ℕ) (φ : Fin n ↪ ι) :
    (recursiveSampler (L := L) P w s t n φ).budget ≤ P.budget (Fintype.card V) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recursiveSampler, SamplerPlan.budget]
    split
    · rename_i hb
      rw [fullSketchProg_budget]
    · rename_i hb
      rw [publicUniform_budget]
      apply Finset.sup_le
      intro S _
      have h := seqProg_budget_le
        (recursiveSampler (L := L) P w s t (n / 2) ((halfEmbed S).trans φ))
        (fun out => match out with
          | none => .ret none
          | some K => sketchProg P φ (decodeSketch L w s t K) w s t)
        (C := 4 * P.repeats n * enumBudget n (P.cap (Fintype.card V) n) + P.cap (Fintype.card V) n)
        (fun out => by cases out with
          | none => exact Nat.zero_le _
          | some K => exact sketchProg_budget (L := L) P φ (decodeSketch L w s t K) w s t)
      apply h.trans
      apply Nat.add_le_add_right
      apply ih
      apply Nat.div_lt_self
      · by_contra! hn
        apply hb
        exact Or.inl (by omega)
      · decide

end QuantumQueryProblems.MinimumSTCut.Upper.Spectral
