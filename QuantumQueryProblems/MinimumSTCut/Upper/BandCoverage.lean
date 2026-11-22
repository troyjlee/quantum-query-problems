import QuantumQueryProblems.MinimumSTCut.Upper.RatioBands

set_option linter.style.header false

/-! The prefix invariant for the finite ratio sweep. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper
open Finset MinimumCut

variable {n : ℕ}

def Crosses (P : Partition (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  P.part (recordEnds e).1 ≠ P.part (recordEnds e).2

noncomputable instance (P : Partition (Fin n)) (e : Sym2 (Fin n)) : Decidable (Crosses P e) :=
  Classical.propDecidable _

theorem crosses_mk (P : Partition (Fin n)) (v u : Fin n) :
    Crosses P s(v, u) ↔ P.part v ≠ P.part u := by
  have h := recordEnds_eq (s(v, u) : Sym2 (Fin n))
  rw [Sym2.eq_iff] at h
  unfold Crosses
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, ne_comm]

theorem crossingEdges_iff_crosses (G : WGraph (Fin n))
    (P : Partition (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ crossingEdges G P ↔ e ∈ G.edges ∧ Crosses P e := by
  simp only [crossingEdges, mem_filter]
  apply and_congr_right
  intro _
  have he := recordEnds_eq e
  unfold Crosses
  conv_lhs => rw [← he]
  constructor
  · intro hn heq
    apply hn
    refine ⟨P.part (recordEnds e).1, P.part_mem.mpr (mem_univ _), ?_⟩
    intro v hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact P.mem_part (mem_univ _)
    · exact heq.symm ▸ P.mem_part (mem_univ _)
  · rintro hn ⟨B, hB, hf⟩
    apply hn
    rw [P.part_eq_of_mem hB (hf _ (by simp)), P.part_eq_of_mem hB (hf _ (by simp))]

theorem edgeMinDegree_pos_lt (G : WGraph (Fin n)) {e : Sym2 (Fin n)} (he : e ∈ G.edges) :
    1 ≤ edgeMinDegree G.deg e ∧ edgeMinDegree G.deg e < n := by
  induction e using Sym2.ind with
  | h v u =>
    have hh := (mem_edges_mk G v u).mp he
    have hv : u ∈ G.nbrs v := by simp [WGraph.nbrs, hh]
    have hu : v ∈ G.nbrs u := by simp [WGraph.nbrs, ← G.symm v u, hh]
    constructor
    · exact le_min (card_pos.mpr ⟨u, hv⟩) (card_pos.mpr ⟨v, hu⟩)
    · exact (min_le_left _ _).trans_lt (degree_lt_size G v)

def edgeRatioIndex (G : WGraph (Fin n)) (e : Sym2 (Fin n)) : ℕ :=
  ratioIndex n (edgeMinDegree G.deg e) (G.wPair e)

/-- Finite-edge restriction in the nontrivial (sweep) branch. -/
def SweepWeights (G : WGraph (Fin n)) : Prop :=
  ∀ e ∈ G.edges, 1 ≤ G.wPair e ∧ G.wPair e ≤ n

/-- Every earlier-band edge still crossing this partition has been learned. -/
def CoveredBefore (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (P : Partition (Fin n)) (j : ℕ) : Prop :=
  ∀ e ∈ crossingEdges G P, edgeRatioIndex G e < j → (B.record e).isSome

theorem coveredBefore_zero (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (P : Partition (Fin n)) : CoveredBefore G B P 0 := by
  intro e _ hj
  omega

theorem coveredBefore_final {G : WGraph (Fin n)} {B : EdgeBank (Fin n)}
    {P : Partition (Fin n)} (hw : SweepWeights G)
    (hcover : CoveredBefore G B P (2 * bandCountBase n)) : B.Covers G P := by
  intro e he
  have heG := (crossingEdges_iff_crosses G P e).mp he |>.1
  have hd := edgeMinDegree_pos_lt G heG
  have ht := ratioIndex_spec hd.1 hd.2 (hw e heG).1 (hw e heG).2
  exact hcover e he ht.1

theorem residual_band_lower {G : WGraph (Fin n)} {B : EdgeBank (Fin n)}
    {P : Partition (Fin n)} {j : ℕ} (hw : SweepWeights G) (hcover : CoveredBefore G B P j)
    {e : Sym2 (Fin n)} (he : e ∈ residualEdges G B P) :
    ratioLower n j * G.wPair e ≤ edgeMinDegree G.deg e := by
  have ⟨heG, hb, hcross⟩ := mem_filter.mp he
  have hidx : j ≤ edgeRatioIndex G e := by
    by_contra! hlt
    have hs := hcover e ((crossingEdges_iff_crosses G P e).mpr ⟨heG, hcross⟩) hlt
    simp [hb] at hs
  have hd := edgeMinDegree_pos_lt G heG
  have hspec := (ratioIndex_spec hd.1 hd.2 (hw e heG).1 (hw e heG).2).2
  exact (mul_le_mul_of_nonneg_right (ratioLower_mono n hidx) ((hw e heG).1.trans'
    (by norm_num : (0 : ℚ) ≤ 1))).trans hspec.1

theorem residual_row_band_lower {G : WGraph (Fin n)} {B : EdgeBank (Fin n)}
    {P : Partition (Fin n)} {j : ℕ} (hw : SweepWeights G) (hcover : CoveredBefore G B P j) :
    ∀ v, ∀ u ∈ residualNeighbors G B P v, ratioLower n j * G.w v u ≤ G.deg v := by
  intro v u hu
  have he := (mem_residualEdges_mk G B P v u).mpr hu
  have hh := residual_band_lower hw hcover he
  simpa using hh.trans (show (edgeMinDegree G.deg s(v, u) : ℚ) ≤ G.deg v by simp)

def BankExtends (B' B : EdgeBank (Fin n)) : Prop :=
  ∀ e a, B.record e = some a → B'.record e = some a

/-- After the current acquisition, omitted edges cannot cross the coarsened
partition in the processed prefix. -/
theorem coveredBefore_step {G : WGraph (Fin n)} {B B' : EdgeBank (Fin n)}
    {P Q : Partition (Fin n)} {j : ℕ} (hcoarse : Coarsens Q P)
    (hcover : CoveredBefore G B P j) (hExt : BankExtends B' B)
    (hnew : ∀ e ∈ residualEdges G B P, Crosses Q e → edgeRatioIndex G e = j →
      (B'.record e).isSome) :
    CoveredBefore G B' Q (j + 1) := by
  intro e he hj
  have hOld := crossingEdges_subset_of_coarsens hcoarse G he
  obtain ⟨heG, hq⟩ := (crossingEdges_iff_crosses G Q e).mp he
  cases hb : B.record e with
  | some a => simp [hExt e a hb]
  | none =>
    have hne : ¬ edgeRatioIndex G e < j := by
      intro hlt
      have hh := hcover e hOld hlt
      simp [hb] at hh
    have hp := (crossingEdges_iff_crosses G P e).mp hOld |>.2
    exact hnew e (mem_filter.mpr ⟨heG, hb, hp⟩) hq (by omega)

end QuantumQueryProblems.MinimumSTCut.Upper
