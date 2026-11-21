import QuantumQueryProblems.MinimumSTCut.Lower.AllSizes
import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalSweep
import QuantumQueryProblems.MinimumSTCut.Upper.SweepCompile

set_option linter.style.header false
set_option linter.style.openClassical false

/-! Exact fixed-terminal min-cut in arbitrary-order weighted adjacency arrays. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut QuantumQueryComplexity
open Lower (HasWeightCap)

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

noncomputable def sweepWeightK (n : ℕ) (τ : ℝ) : ℕ := n * ⌈τ⌉₊

noncomputable def weightedSTQueryBudget (n m : ℕ) (τ : ℝ) : ℕ :=
  n + min (2 * m) (if τ ≤ n then sweepBodyBudget n (sweepWeightK n τ) else n ^ 2)

theorem weightedSTQueryBudget_le (n m : ℕ) {τ : ℝ} (hn : 0 < n) (hτ : 1 ≤ τ) :
    (weightedSTQueryBudget n m τ : ℝ) ≤ (n : ℝ) + min (2 * (m : ℝ))
      (48000000000000 * (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6) := by
  unfold weightedSTQueryBudget
  split
  · have hK := sweep_integer_weight_cap hτ n
    exact sweepQueryBudget_le_weight_scale hn (hn.trans_le hK.1) m (by linarith) hK.2.2
  · rename_i hlarge
    push_cast
    apply add_le_add_right
    apply min_le_min_left
    have hn₀ : (0 : ℝ) ≤ n := by positivity
    have hτ' : (n : ℝ) ≤ τ := le_of_not_ge hlarge
    have hs : (n : ℝ) ≤ Real.sqrt ((n : ℝ) * τ) := by
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ' hn₀)
      simpa only [← pow_two, Real.sqrt_sq hn₀] using hs
    have hlog : (1 : ℝ) ≤ sweepLog n := by exact_mod_cast sweepLog_pos n
    have hpow : (1 : ℝ) ≤ (sweepLog n : ℝ) ^ 6 := one_le_pow₀ hlog
    have hscale := mul_le_mul_of_nonneg_left hs hn₀
    calc
      (n : ℝ) ^ 2 ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * τ) := by simpa [pow_two] using hscale
      _ ≤ ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) * (sweepLog n : ℝ) ^ 6 :=
        le_mul_of_one_le_right (by positivity) hpow
      _ ≤ _ := by
        rw [mul_assoc]
        have hh := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 48000000000000 by norm_num)
          (show 0 ≤ (n : ℝ) * Real.sqrt ((n : ℝ) * τ) * (sweepLog n : ℝ) ^ 6 by positivity)
        simpa [mul_assoc] using hh

private theorem sweepWeights_of_cap {τ : ℝ} {G : WGraph (Fin n)}
    (hw : HasWeightCap τ G) (hτ : τ ≤ n) : SweepWeights G := by
  intro e
  induction e using Sym2.ind with
  | _ v u =>
    intro he
    rw [WGraph.wPair_mk]
    obtain ⟨h₁, h₂⟩ := hw v u ((mem_edges_mk G v u).mp he)
    exact ⟨h₁, by exact_mod_cast h₂.trans hτ⟩

private theorem terminal_weight_le_K {τ : ℝ} (hτ : 1 ≤ τ) {G : WGraph (Fin n)}
    (hw : HasWeightCap τ G) (s : Fin n) : cutWeight G {s} ≤ sweepWeightK n τ := by
  have hn : ((n : ℕ) : ℝ) * τ ≤ (sweepWeightK n τ : ℝ) :=
    (sweep_integer_weight_cap hτ n).2.1
  have hpos : 0 ≤ τ := by linarith
  have hbound (v : Fin n) : (G.w s v : ℝ) ≤ τ := by
    by_cases h : 0 < G.w s v
    · exact (hw s v h).2
    · have hz : G.w s v = 0 := le_antisymm (le_of_not_gt h) (G.nonneg _ _)
      simpa [hz] using hpos
  have hc : (cutWeight G {s} : ℝ) ≤ (n : ℝ) * τ := by
    simp only [cutWeight, sum_singleton, Rat.cast_sum]
    calc
      _ ≤ ∑ _v ∈ ({s} : Finset (Fin n))ᶜ, τ := sum_le_sum fun v _ => hbound v
      _ = ((({s} : Finset (Fin n))ᶜ.card : ℕ) : ℝ) * τ := by simp
      _ ≤ _ := by
        have hh : ({s} : Finset (Fin n))ᶜ.card ≤ n := by
          simpa using Finset.card_le_univ (({s} : Finset (Fin n))ᶜ)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hpos
  exact_mod_cast hc.trans hn

/-- All choices between full read and the nontrivial sweep use public parameters;
the degree scan itself does not select the advertised worst-case budget. -/
noncomputable def weightedSTUpperProg (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    SweepProg n C (JointSTAnswer n C) :=
  if τ ≤ n ∧ sweepBodyBudget n (sweepWeightK n τ) < 2 * m then
    degreeScanProg (fun d hd => physicalSweepBody code dec s t hst d hd
      (sweepWeightK n τ) (sweep_integer_weight_cap hτ n).1)
  else readArrayProg (min (2 * m) (n ^ 2)) (∅, ∅) (finishReadAll code dec s t hst)

theorem weightedSTUpperProg_budget (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    (weightedSTUpperProg code dec s t hst m τ hτ).budget ≤ weightedSTQueryBudget n m τ := by
  unfold weightedSTUpperProg weightedSTQueryBudget
  split
  · rename_i h
    rw [ite_eq_left h.1, min_eq_right h.2.le]
    exact degreeScanProg_budget_le _ (fun d hd => physicalSweepBody_budget code dec s t hst d hd
      (sweepWeightK n τ) (sweep_integer_weight_cap hτ n).1)
  · rename_i h
    apply (readArrayProg_budget_le _ _ _).trans
    by_cases hsmall : τ ≤ n
    · have hr : 2 * m ≤ sweepBodyBudget n (sweepWeightK n τ) :=
        le_of_not_gt (fun hc => h ⟨hsmall, hc⟩)
      rw [ite_eq_left hsmall, min_eq_left hr]
      exact Nat.add_le_add_left (min_le_left _ _) _
    · rw [ite_eq_right hsmall]

theorem weightedSTUpperProg_failure (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ)
    (G : WGraph (Fin n)) (nb : NbrTable n) (hnb : IsNbrTable G nb) (hm : G.edges.card ≤ m)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hw : HasWeightCap τ G) :
    failureMass (arrayRead code G nb) (weightedSTUpperProg code dec s t hst m τ hτ)
      (SweepAnswerGood dec G s t) ≤ 1 / 3 := by
  classical
  unfold weightedSTUpperProg
  split
  · rename_i h
    let hD : ∀ v, G.deg v ≤ n := fun v => (degree_lt_size G v).le
    have hg := physicalSweepBody_failure code dec s t hst (sweepWeightK n τ)
      (sweep_integer_weight_cap hτ n).1 G nb hnb hdec (sweepWeights_of_cap hw h.1)
      (terminal_weight_le_K hτ hw s) (terminal_weight_le_K hτ hw t) hD
    unfold failureMass at hg ⊢
    simp_rw [degreeScanProg_law_actual _ code G nb hD]
    exact hg
  · let finish := finishReadAll code dec s t hst
    let p := readArrayProg (min (2 * m) (n ^ 2)) (∅, ∅) finish
    let o := finish (actualTranscript code G nb)
    let x := arrayRead code G nb
    let good := SweepAnswerGood dec G s t
    have hg : good o := finishReadAll_correct code dec hst G nb hnb hdec
    have hb : ∑ v, G.deg v ≤ min (2 * m) (n ^ 2) := by
      apply le_min
      · rw [degreeSum]
        exact Nat.mul_le_mul_left _ hm
      · calc
          _ ≤ ∑ _v : Fin n, n := sum_le_sum fun v _ => (degree_lt_size G v).le
          _ = _ := by simp [pow_two]
    have hl (a : JointSTAnswer n C) : p.law x a = (.ret o : SweepProg n C _).law x a := by
      rw [readArrayProg_law_actual _ _ _ code G nb hb]
      rfl
    have hz : failureMass x p good = failureMass x (.ret o) good := by
      unfold failureMass
      simp only [hl]
    rw [show failureMass x p good = 0 from hz.trans (failureMass_ret x o good hg)]
    norm_num

open scoped Classical in
/-- One bounded-error quantum query algorithm returns an exact cut value and
a minimizing source shore, on the same event, in arbitrary valid row order. -/
theorem orderedOrUnorderedArray_stMinCut_upper (code : ℚ → C) (dec : C → ℚ)
    (s t : Fin n) (hst : s ≠ t) (m : ℕ) (τ : ℝ) (hτ : 1 ≤ τ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0 := by
  classical
  let p := weightedSTUpperProg code dec s t hst m τ hτ
  have hp : p.budget ≤ weightedSTQueryBudget n m τ :=
    weightedSTUpperProg_budget code dec s t hst m τ hτ
  obtain ⟨W, hW, hEq, A, hA⟩ := p.realizes
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  refine ⟨CtrlWork (ArrayQuery n) W, inferInstance, inferInstance, padAlg A p.budget k, ?_⟩
  intro G nb hnb hm hdec hw
  let x := arrayRead code G nb
  have he (o : JointSTAnswer n C) :
      (padAlg A p.budget k).prob x (weightedSTQueryBudget n m τ) o = p.law x o := by
    rw [hk, padAlg_prob]
    exact hA _ _
  change (2 / 3 : ℝ) ≤ ∑ o, if SweepAnswerGood dec G s t o then
    (padAlg A p.budget k).prob x (weightedSTQueryBudget n m τ) o else 0
  simp only [he]
  rw [sum_law_good_eq]
  have hh := weightedSTUpperProg_failure code dec s t hst m τ hτ G nb hnb hm hdec hw
  linarith only [hh]

end QuantumQueryProblems.MinimumSTCut.Upper
