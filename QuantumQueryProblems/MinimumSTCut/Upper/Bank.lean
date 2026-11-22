import QuantumQueryProblems.MinimumSTCut.Upper.Atoms

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact records suffice at the final partition

The bank records each unordered pair at most once. Its graph is constructed only from the
bank itself. Correspondence with the input graph is a separate invariant, not an input to
the extractor.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper

open Finset MinimumCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Input-independent state of the exact record bank, with null records read as weight zero. -/
structure EdgeBank (V : Type) where
  record : Sym2 V → Option ℚ
  nonneg : ∀ u v, 0 ≤ (record s(u, v)).getD 0
  loopless : ∀ v, (record s(v, v)).getD 0 = 0

namespace EdgeBank

/-- Weighted graph that the algorithm can evaluate without consulting the input. -/
def graph (B : EdgeBank V) : WGraph V where
  w u v := (B.record s(u, v)).getD 0
  symm u v := by rw [Sym2.eq_swap]
  loopless := B.loopless
  nonneg := B.nonneg

/-- Every occupied slot in the bank agrees with the hidden graph. -/
def ExactFor (B : EdgeBank V) (G : WGraph V) : Prop :=
  ∀ e a, B.record e = some a → G.wPair e = a

/-- All edges still relevant to the quotient are present in the bank. -/
def Covers (B : EdgeBank V) (G : WGraph V) (P : Partition V) : Prop :=
  ∀ e ∈ crossingEdges G P, (B.record e).isSome

theorem cutWeight_eq_of_covers {B : EdgeBank V} {G : WGraph V} {P : Partition V}
    (hExact : B.ExactFor G) (hCov : B.Covers G P)
    {S : Finset V} (hS : Respects P S) : cutWeight B.graph S = cutWeight G S := by
  unfold cutWeight
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  unfold graph
  cases he : B.record s(u, v) with
  | some a =>
    have h := hExact _ _ he
    simpa [he, WGraph.wPair_mk] using h.symm
  | none =>
    have hz : G.w u v = 0 := by
      by_contra hne
      have hpos : 0 < G.w u v := lt_of_le_of_ne (G.nonneg u v) (Ne.symm hne)
      have hedg : s(u, v) ∈ cutEdges G S := by
        refine mem_filter.mpr ⟨?_, ⟨u, hu, v, hv, rfl⟩⟩
        exact mem_filter.mpr ⟨mem_univ _, hpos⟩
      have hs := hCov _ (cutEdges_subset_crossingEdges hS G hedg)
      simp [he] at hs
    simp [he, hz]

/-- A shore minimizing over the bank's feasible atom unions. -/
def BankMinimum (B : EdgeBank V) (P : Partition V) (s t : V) (S : Finset V) : Prop :=
  IsSTShore s t S ∧ Respects P S ∧
    ∀ T, IsSTShore s t T → Respects P T → cutWeight B.graph S ≤ cutWeight B.graph T

theorem exists_bankMinimum {B : EdgeBank V} {P : Partition V} {s t : V}
    {S₀ : Finset V} (hST : IsSTShore s t S₀) (hS₀ : Respects P S₀) :
    ∃ S, B.BankMinimum P s t S := by
  classical
  let choices := (Finset.univ : Finset (Finset V)).filter fun S =>
    IsSTShore s t S ∧ Respects P S
  have hne : choices.Nonempty :=
    ⟨S₀, mem_filter.mpr ⟨mem_univ _, hST, hS₀⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_mem_eq_inf' hne (cutWeight B.graph)
  have hS' := (mem_filter.mp hS).2
  refine ⟨S, hS'.1, hS'.2, fun T hT hTres => ?_⟩
  rw [← hmin]
  exact inf'_le (cutWeight B.graph) (mem_filter.mpr ⟨mem_univ _, hT, hTres⟩)

/-- Exact output recovery once all crossing edges are banked: a true optimum among legal
atom unions suffices; no claim about unrestricted optima in the bank graph is needed. -/
theorem bankMinimum_correct {B : EdgeBank V} {G : WGraph V} {P : Partition V}
    {s t : V} (hExact : B.ExactFor G) (hCov : B.Covers G P)
    {T : Finset V} (hT : IsMinSTShore G s t T) (hTres : Respects P T)
    {S : Finset V} (hS : B.BankMinimum P s t S) :
    IsMinSTShore G s t S ∧ cutWeight B.graph S = stMinCut G s t := by
  have hSbank := cutWeight_eq_of_covers hExact hCov hS.2.1
  have hTbank := cutWeight_eq_of_covers hExact hCov hTres
  have hle := hS.2.2 T hT.1 hTres
  rw [hSbank, hTbank] at hle
  have hSmin : IsMinSTShore G s t S :=
    ⟨hS.1, fun U hU => hle.trans (hT.2 U hU)⟩
  exact ⟨hSmin, hSbank.trans (isMinSTShore_iff.mp hSmin).2⟩

end EdgeBank
end QuantumQueryProblems.MinimumSTCut.Upper
