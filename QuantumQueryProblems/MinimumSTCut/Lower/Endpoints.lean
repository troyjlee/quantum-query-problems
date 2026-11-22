import QuantumQueryProblems.MinimumSTCut.Lower.Transfer
import QuantumQueryProblems.MinimumSTCut.Lower.TwoShore

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Conditional fixed-terminal cut lower-bound endpoints

These adapters apply the counting transfer to the actual exact-value and minimum-shore
relations. The source, sink, output decoder, and marker are public and input-independent.
The graph family and its local reading are parameters: the concrete hard-family modules
must discharge their locality and cut-classification hypotheses. No correctness claim for
an unimplemented gadget is made here.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open QuantumQueryComplexity
open MinimumCut (WGraph cutWeight)
open MinimumCut.Lower (IsLocal hw)

variable {U V ι σ : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {d : ℕ} {graph : (U → Bool) → WGraph V} {s t : V}
  {enc : (U → Bool) → ι → σ}

/-- Value-only lower bound for any exact public value representation. It is enough to
classify the exact optimum on the two promised layers as two distinct rational values. -/
theorem value_lower_of_isLocal (hd : 1 ≤ d) (hN : 2 * d + 1 ≤ Fintype.card U)
    (henc : IsLocal enc) {upperValue lowerValue : ℚ} (hne : upperValue ≠ lowerValue)
    (hupper : ∀ x, hw x = d + 1 → stMinCut (graph x) s t = upperValue)
    (hlower : ∀ x, hw x = d - 1 → stMinCut (graph x) s t = lowerValue)
    {O : Type} (valueDecode : O → ℚ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x o => IsValueOutput valueDecode (graph x.1) s t o) (1 / 3)) :
    Real.sqrt ((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  refine relation_lower_of_layer_decoder hd hN henc
    (fun x o => IsValueOutput valueDecode (graph x) s t o)
    (fun o => decide (valueDecode o = upperValue)) ?_ ?_ A q hA
  · intro x o hx ho
    exact decide_eq_true (ho.trans (hupper x hx))
  · intro x o hx ho
    apply decide_eq_false
    intro heq
    exact hne (heq.symm.trans (ho.trans (hlower x hx)))

/-- Shore-only lower bound. Every optimal oriented shore must put the public marker on
opposite sides on the two layers; no uniqueness of the optimal shore is required. -/
theorem shore_lower_of_isLocal (hd : 1 ≤ d) (hN : 2 * d + 1 ≤ Fintype.card U)
    (henc : IsLocal enc) (marker : V)
    (hupper : ∀ x S, hw x = d + 1 → IsMinSTShore (graph x) s t S → marker ∈ S)
    (hlower : ∀ x S, hw x = d - 1 → IsMinSTShore (graph x) s t S → marker ∉ S)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ (Finset V) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x S => IsMinSTShore (graph x.1) s t S) (1 / 3)) :
    Real.sqrt ((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  exact relation_lower_of_layer_decoder hd hN henc
    (fun x S => IsMinSTShore (graph x) s t S) (fun S => decide (marker ∈ S))
    (fun x S hx hS => decide_eq_true (hupper x S hx hS))
    (fun x S hx hS => decide_eq_false (hlower x S hx hS)) A q hA

/-- A public shore predicate may be more convenient than choosing a marker; this adapter
also permits either orientation of a marker test. -/
theorem shore_lower_of_public_decoder (hd : 1 ≤ d)
    (hN : 2 * d + 1 ≤ Fintype.card U) (henc : IsLocal enc)
    (decode : Finset V → Bool)
    (hupper : ∀ x S, hw x = d + 1 → IsMinSTShore (graph x) s t S → decode S = true)
    (hlower : ∀ x S, hw x = d - 1 → IsMinSTShore (graph x) s t S → decode S = false)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ (Finset V) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x S => IsMinSTShore (graph x.1) s t S) (1 / 3)) :
    Real.sqrt ((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  exact relation_lower_of_layer_decoder hd hN henc
    (fun x S => IsMinSTShore (graph x) s t S) decode hupper hlower A q hA

section TwoCompetitors

variable {threshold variableShore : Finset V}

/-- Two competing shores suffice for the value endpoint: the threshold has fixed cost,
the variable shore is strictly more expensive on the upper layer and has a fixed strictly
smaller cost on the lower layer. All other feasible shores exceed the threshold. -/
theorem value_lower_of_two_shores (hd : 1 ≤ d) (hN : 2 * d + 1 ≤ Fintype.card U)
    (henc : IsLocal enc)
    (hthreshold : IsSTShore s t threshold) (hvariable : IsSTShore s t variableShore)
    {upperValue lowerValue : ℚ} (hlt : lowerValue < upperValue)
    (hcost : ∀ x : CountPromise U d, cutWeight (graph x.1) threshold = upperValue)
    (hother : ∀ (x : CountPromise U d) S, IsSTShore s t S → S ≠ threshold →
      S ≠ variableShore → cutWeight (graph x.1) threshold < cutWeight (graph x.1) S)
    (hupper : ∀ x, hw x = d + 1 → upperValue < cutWeight (graph x) variableShore)
    (hlower : ∀ x, hw x = d - 1 → cutWeight (graph x) variableShore = lowerValue)
    {O : Type} (valueDecode : O → ℚ)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ O W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x o => IsValueOutput valueDecode (graph x.1) s t o) (1 / 3)) :
    Real.sqrt ((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  refine value_lower_of_isLocal hd hN henc (ne_of_gt hlt) ?_ ?_ valueDecode A q hA
  · intro x hx
    let xp : CountPromise U d := ⟨x, Or.inl hx⟩
    rw [stMinCut_eq_min_of_two hthreshold hvariable (hother xp), hcost xp]
    exact min_eq_left (hupper x hx).le
  · intro x hx
    let xp : CountPromise U d := ⟨x, Or.inr hx⟩
    rw [stMinCut_eq_min_of_two hthreshold hvariable (hother xp), hcost xp, hlower x hx]
    exact min_eq_right hlt.le

/-- Two competing shores give a shore-only lower bound through the public test of equality
with the threshold shore. Strict comparisons distinguish every optimal output, not merely a
chosen optimizer. -/
theorem shore_lower_of_two_shores (hd : 1 ≤ d) (hN : 2 * d + 1 ≤ Fintype.card U)
    (henc : IsLocal enc)
    (hthreshold : IsSTShore s t threshold) (hvariable : IsSTShore s t variableShore)
    (hother : ∀ (x : CountPromise U d) S, IsSTShore s t S → S ≠ threshold →
      S ≠ variableShore → cutWeight (graph x.1) threshold < cutWeight (graph x.1) S)
    (hupper : ∀ x, hw x = d + 1 →
      cutWeight (graph x) threshold < cutWeight (graph x) variableShore)
    (hlower : ∀ x, hw x = d - 1 →
      cutWeight (graph x) variableShore < cutWeight (graph x) threshold)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι σ (Finset V) W) (q : ℕ)
    (hA : SolvesWithErrorOn A q (fun x : CountPromise U d => enc x.1)
      (fun x S => IsMinSTShore (graph x.1) s t S) (1 / 3)) :
    Real.sqrt ((Fintype.card U : ℝ) * d) / 102 ≤ q := by
  refine shore_lower_of_public_decoder hd hN henc (fun S => decide (S = threshold))
    ?_ ?_ A q hA
  · intro x S hx hS
    exact decide_eq_true (thresholdShore_of_threshold_lt hthreshold
      (hother ⟨x, Or.inl hx⟩) (hupper x hx) hS)
  · intro x S hx hS
    have hS' := variableShore_of_lt_threshold hthreshold hvariable
      (hother ⟨x, Or.inr hx⟩) (hlower x hx) hS
    apply decide_eq_false
    intro heq
    have hsame : variableShore = threshold := hS'.symm.trans heq
    have hlt := hlower x hx
    rw [hsame] at hlt
    exact lt_irrefl _ hlt

end TwoCompetitors

end QuantumQueryProblems.MinimumSTCut.Lower
