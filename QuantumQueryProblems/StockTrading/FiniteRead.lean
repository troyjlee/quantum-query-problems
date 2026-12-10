import QuantumQueryProblems.StockTrading.Extraction

/-! Exact adaptive descriptor traces with finite support per request. -/

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

/-- Only the image of a single descriptor read needs to be finite.
The result type may contain integers, and need not be uniformly finite over
all reads. Its reachable values are finite because the input is finite. -/
theorem finiteRead_adaptive {ι σ D O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [DecidableEq D] [DecidableEq O]
    {read : (ι → σ) → D} {next : D → (ι → σ) → O} {a b : ℝ}
    (hread : HasDual read a) (hnext : ∀ d, HasDual (next d) b) :
    HasDual (fun x => (read x, next (read x) x)) (a + b) := by
  classical
  let R := Set.range read
  let lift : (ι → σ) → R := fun x => ⟨read x, ⟨x, rfl⟩⟩
  let _ : Fintype R := (Set.finite_range read).fintype
  have hr : HasDual lift a := hread.ofKer (by intro x y; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have hj := HasDual.adaptiveCall (D := lift) (T := fun d => next d.val) hr
    (fun d => hnext d.val)
  apply hj.ofKer
  intro x y
  simp only [Prod.mk.injEq, lift, Subtype.ext_iff]

theorem DescriptorPlan.hasDual_trace_finiteRead {ι σ D O : Type}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq D] [DecidableEq O]
    {p : DescriptorPlan ι σ D O} {c : ℝ} (h : p.Budget c) :
    HasDual p.trace c := by
  induction h with
  | done o => exact hasDual_const fun _ _ => rfl
  | @ask read next g c hread hnext ih =>
    have hj := finiteRead_adaptive (next := fun d => (next d).trace) hread ih
    apply hj.ofKer
    intro x y
    simp [trace, Prod.ext_iff, and_assoc]
  | mono _ hab ih => exact ih.mono hab

theorem DescriptorPlan.qQuery_output {ι σ D O : Type}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq D] [DecidableEq O]
    [Nonempty O] {p : DescriptorPlan ι σ D O} {c : ℝ} (h : p.Budget c) (hc : 0 ≤ c) :
    (qQueryOn id (fun x => (p.trace x).2) (1 / 3) : ℝ) ≤
      uniformExtractionConstant * (1 + 2 * c) :=
  qQueryOn_third_le_of_hasDualOn_uniform
    ((p.hasDual_trace_finiteRead h).postcomp hc Prod.snd).hasDualOn (by positivity)

end QuantumQueryProblems.StockTrading
