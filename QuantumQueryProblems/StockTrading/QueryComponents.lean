import QuantumQueryProblems.StockTrading.ScanSpec
import QuantumQueryComplexity.HasDual
import QuantumQueryComplexity.Adaptive

/-!
# Query certificates for stock summaries

Each input coordinate contains one finite-alphabet market letter. Coordinate
transforms, comparisons, midpoint arithmetic, and output recoding do not
cost extra input reads.
-/

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.StockTrading

open QuantumQueryComplexity

section Extrema

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- WithBot separates a missing eligible endpoint from an actual score of zero.
The lexicographic key carries a witness coordinate. -/
abbrev Endpoint (ι : Type) := WithBot (ℤ ×ₗ ι)

abbrev PairKey (ι : Type) := WithBot (ℤ ×ₗ (ι ×ₗ ι))

def maskedExtremum [LinearOrder ι] (s : Finset ι) (allowed : σ → Bool)
    (value : σ → ℤ) (x : ι → σ) : Endpoint ι :=
  s.sup fun i => if allowed (x i) then ↑(toLex (value (x i), i)) else ⊥

theorem hasDual_maskedExtremum [LinearOrder ι] (s : Finset ι) (allowed : σ → Bool)
    (value : σ → ℤ) :
    HasDual (maskedExtremum s allowed value) (2 * (24 * Real.sqrt (s.card + 1))) := by
  apply HasDual.finsetSup s (by norm_num)
  intro i _
  exact hasDual_ofCoord i fun y => if allowed y then (↑(toLex (value y, i)) : Endpoint ι) else ⊥

/-- Combine two present extrema into a witnessed pair. -/
def addEndpoints (a b : Endpoint ι) : PairKey ι :=
  match a, b with
  | some x, some y => ↑(toLex ((ofLex x).1 + (ofLex y).1,
      toLex ((ofLex x).2, (ofLex y).2)))
  | _, _ => ⊥

def crossingBest [LinearOrder ι] (l r : Finset ι) (ol cl : σ → Bool)
    (ov cv : σ → ℤ) (x : ι → σ) : PairKey ι :=
  addEndpoints (maskedExtremum l ol ov x) (maskedExtremum r cl cv x)

theorem hasDual_crossingBest [LinearOrder ι] (l r : Finset ι) (ol cl : σ → Bool)
    (ov cv : σ → ℤ) :
    HasDual (crossingBest l r ol cl ov cv)
      (2 * (2 * (24 * Real.sqrt (l.card + 1)) + 2 * (24 * Real.sqrt (r.card + 1)))) := by
  apply HasDual.combine₂ addEndpoints
  · positivity
  · positivity
  · exact hasDual_maskedExtremum l ol ov
  · exact hasDual_maskedExtremum r cl cv

/-- The best crossing pair over a family of rectangle layers. Each rectangle
contains disjoint, ordered left and right day sets in stock applications. -/
def layeredCrossingBest [LinearOrder ι] {δ ρ : Type}
    (levels : Finset δ) (rectangles : δ → Finset ρ)
    (left right : δ → ρ → Finset ι)
    (ol cl : σ → Bool) (ov cv : σ → ℤ) (x : ι → σ) : PairKey ι :=
  levels.sup fun d => (rectangles d).sup fun r => crossingBest (left d r) (right d r) ol cl ov cv x

/-- Maximize within each layer, then maximize over the layers. This avoids
adding the costs of all layers on a single raw-interval query. -/
theorem hasDual_layeredCrossingBest [LinearOrder ι] {δ ρ : Type}
    [DecidableEq δ] [DecidableEq ρ] (levels : Finset δ) (rectangles : δ → Finset ρ)
    (left right : δ → ρ → Finset ι) (ol cl : σ → Bool) (ov cv : σ → ℤ)
    {C : ℝ} (c : δ → ℝ) (hC : 0 ≤ C) (hc : ∀ d ∈ levels, 0 ≤ c d)
    (hr : ∀ d ∈ levels, ∀ r ∈ rectangles d,
      2 * (2 * (24 * Real.sqrt ((left d r).card + 1)) +
        2 * (24 * Real.sqrt ((right d r).card + 1))) ≤ c d)
    (hlayer : ∀ d ∈ levels, c d * (24 * Real.sqrt ((rectangles d).card + 1)) ≤ C) :
    HasDual (layeredCrossingBest levels rectangles left right ol cl ov cv)
      (C * (24 * Real.sqrt (levels.card + 1))) := by
  apply HasDual.finsetSup levels hC
  intro d hd
  apply HasDual.mono _ (hlayer d hd)
  apply HasDual.finsetSup (rectangles d) (hc d hd)
  intro r hrd
  exact (hasDual_crossingBest (left d r) (right d r) ol cl ov cv).mono (hr d hd r hrd)

/-- Raw signed-prefix keys are doubled quotes when the holdings are all false. -/
theorem raw_keys_are_quotes {n : ℕ} (market : Fin n → Quote) (i : Fin n) :
    lowKey market (fun _ => false) i = 2 * (market i).buy ∧
      highKey market (fun _ => false) i = 2 * (market i).sell := by
  rw [lowKey, highKey, signedPrefix_idle]
  constructor <;> unfold mid spread <;> ring

end Extrema

/-- A deterministic adaptive descriptor program. Its execution trace is
retained until after query extraction; discarding a descriptor at each
composition would generally increase the dual cost. -/
inductive DescriptorPlan (ι σ D O : Type)
  | done (o : O)
  | ask (read : (ι → σ) → D) (next : D → DescriptorPlan ι σ D O)

namespace DescriptorPlan

variable {ι σ D O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype D] [DecidableEq D] [DecidableEq O]

def trace : DescriptorPlan ι σ D O → (ι → σ) → List D × O
  | .done o, _ => ([], o)
  | .ask read next, x =>
      let d := read x
      let rest := (next d).trace x
      (d :: rest.1, rest.2)

/-- A bound on the most expensive branch, not the sum over possible answers. -/
inductive Budget : DescriptorPlan ι σ D O → ℝ → Prop
  | done (o : O) : Budget (.done o) 0
  | ask {read : (ι → σ) → D} {next : D → DescriptorPlan ι σ D O}
      {g c : ℝ} (hread : HasDual read g) (hnext : ∀ d, Budget (next d) c) :
      Budget (.ask read next) (g + c)
  | mono {p : DescriptorPlan ι σ D O} {a b : ℝ} :
      Budget p a → a ≤ b → Budget p b

theorem hasDual_trace {p : DescriptorPlan ι σ D O} {c : ℝ} (h : Budget p c) :
    HasDual p.trace c := by
  induction h with
  | done o => exact hasDual_const fun _ _ => rfl
  | @ask read next g c hread hnext ih =>
    have hj := HasDual.adaptiveCall (T := fun d => (next d).trace) hread ih
    apply hj.ofKer
    intro x y
    simp [trace, Prod.ext_iff, and_assoc]
  | mono _ hab ih => exact ih.mono hab

end DescriptorPlan

end QuantumQueryProblems.StockTrading
