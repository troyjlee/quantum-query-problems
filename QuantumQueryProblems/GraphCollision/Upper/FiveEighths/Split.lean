import QuantumQueryProblems.GraphCollision.Upper.LeastSquares
import QuantumQueryProblems.GraphCollision.Upper.Estimation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A one-sided estimate and the two marked volumes

The output of the existing sharp estimator determines a set of high columns.
On negative inputs the complementary graphs have, respectively, small marked
row and column volumes. On every input their union is the full graph.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)

/-- The two sides of a piece. Isolated vertices need not belong to either. -/
structure Sides : Prop where
  disj : Disjoint A B
  bip : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A

variable {G A B}

theorem Sides.row {u v : V} (s : Sides G A B) (hu : u ∈ A) (e : G.Adj u v) : v ∈ B :=
  (s.bip _ _ e).elim And.right fun h => (disjoint_left.mp s.disj hu h.1).elim

theorem Sides.col {u v : V} (s : Sides G A B) (hu : u ∈ B) (e : G.Adj u v) : v ∈ A :=
  (s.bip _ _ e).elim (fun h => (disjoint_left.mp s.disj h.1 hu).elim) And.right

theorem Sides.mono {H : SimpleGraph V} (s : Sides G A B) (h : H ≤ G) : Sides H A B :=
  ⟨s.disj, fun u v e => s.bip u v (h e)⟩

theorem Sides.split (s : Sides G A B) {L : Finset V} (hl : L ⊆ B) :
    isolate G (B \ L) ⊔ isolate G L = G := by
  ext u v
  change (G.Adj u v ∧ u ∉ B \ L ∧ v ∉ B \ L) ∨
    (G.Adj u v ∧ u ∉ L ∧ v ∉ L) ↔ G.Adj u v
  refine ⟨fun h => h.elim And.left And.left, fun e => ?_⟩
  have aux : ∀ w ∈ A, w ∉ B ∧ w ∉ L :=
    fun w hw => ⟨disjoint_left.mp s.disj hw, fun h => disjoint_left.mp s.disj hw (hl h)⟩
  simp only [mem_sdiff]
  rcases s.bip u v e with h | h
  · have := aux _ h.1
    tauto
  · have := aux _ h.2
    tauto

theorem Sides.partition (s : Sides G A B) (L : Finset V) :
    Disjoint (isolate G (B \ L)) (isolate G L) := by
  refine disjoint_iff_inf_le.mpr ?_
  intro u v e
  have hu : u ∉ B := fun hu => e.1.2.1 (mem_sdiff.mpr ⟨hu, e.2.2.1⟩)
  have hv : v ∉ B := fun hv => e.1.2.2 (mem_sdiff.mpr ⟨hv, e.2.2.2⟩)
  exact ((s.bip _ _ e.1.1).elim (fun h => hv h.2) (fun h => hu h.1)).elim

theorem vol_mono {H : SimpleGraph V} [DecidableRel H.Adj] (h : H ≤ G)
    (S : Finset V) (x : V → Bool) : markedVol H S x ≤ markedVol G S x := by
  exact sum_le_sum fun _ _ => SimpleGraph.degree_le_of_le h

theorem Sides.vol_low (s : Sides G A B) (x : V → Bool) (L : Finset V) :
    (markedVol (isolate G (B \ L)) A x : ℝ) ≤ ∑ u ∈ L, (nbrCount G (marked x) u : ℝ) := by
  rw [markedVol_eq_sum_card]
  push_cast
  rw [← sum_subset (subset_univ L) (fun u _ hu => ?_)]
  · refine sum_le_sum fun u _ => ?_
    exact Nat.cast_le.mpr (card_le_card fun v hv => by
      obtain ⟨h,hm⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((isolate G (B \ L)).mem_neighborFinset _ _).mp (mem_inter.mp h).1).1, hm⟩)
  · rw [Nat.cast_eq_zero, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro v h
    obtain ⟨hv,ha⟩ := mem_inter.mp (mem_inter.mp h).1
    obtain ⟨e,hn,_⟩ := ((isolate G (B \ L)).mem_neighborFinset _ _).mp hv
    exact hn (mem_sdiff.mpr ⟨s.row ha e.symm, hu⟩)

theorem vol_high (G : SimpleGraph V) [DecidableRel G.Adj] (B L : Finset V)
    (x : V → Bool) {D : ℝ} (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) :
    (markedVol (isolate G L) B x : ℝ) ≤ (((B \ L) ∩ marked x).card : ℝ) * D := by
  unfold markedVol
  push_cast
  rw [← sum_subset (show (B \ L) ∩ marked x ⊆ B ∩ marked x from
    inter_subset_inter (sdiff_subset) (Subset.refl _)) (fun u hu hn => ?_)]
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu =>
      le_trans ?_ (hd _ (mem_sdiff.mp (mem_inter.mp hu).1).1)
    exact Nat.cast_le.mpr (SimpleGraph.degree_le_of_le (show isolate G L ≤ G from fun _ _ e => e.1))
  · have hL : u ∈ L := by
      by_contra h
      exact hn (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hu).1,h⟩,(mem_inter.mp hu).2⟩)
    rw [Nat.cast_eq_zero, ← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
    exact eq_empty_of_forall_notMem fun v h => (((isolate G L).mem_neighborFinset _ _).mp h).2.1 hL

theorem Sides.sumErr_eq (s : Sides G A B) (x : V → Bool) (z : V → ℝ) {v : V} (hv : v ∈ A) :
    sumErr G z x v = z v - (coefSum G v (A ∩ marked x) : ℝ) := by
  unfold sumErr coefSum
  push_cast
  congr 1
  symm
  refine sum_subset inter_subset_right fun w hw hn => ?_
  rw [Nat.cast_eq_zero, card_eq_zero]
  refine eq_empty_of_forall_notMem fun u hu => ?_
  simp only [commonNeighbors, mem_inter, SimpleGraph.mem_neighborFinset] at hu
  exact hn (mem_inter.mpr ⟨s.col (s.row hv hu.1) hu.2.symm, hw⟩)

theorem Sides.high_neighbors (s : Sides G A B) (x : V → Bool) {L : Finset V} (hl : L ⊆ B)
    {u : V} (hu : u ∈ B \ L) :
    markedNbrs (isolate G L) A x u = G.neighborFinset u ∩ marked x := by
  ext v
  simp only [markedNbrs, mem_inter, SimpleGraph.mem_neighborFinset]
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hu
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h =>
    ⟨⟨h.1, hn, fun hv => disjoint_left.mp s.disj (s.col hb h.1) (hl hv)⟩, s.col hb h.1,h.2⟩⟩

/-- The same estimates certify both choices of how to handle the high columns. -/
structure PredictionGood (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V)
    (x : V → Bool) (τ D E : ℝ) : Prop where
  low : (markedVol (isolate G (B \ lowSet G S B τ)) A x : ℝ) ≤
    B.card * τ + Real.sqrt (B.card * E)
  high : (markedVol (isolate G (lowSet G S B τ)) B x : ℝ) ≤ E / τ ^ 2 * D
  signed : ∑ u ∈ B \ lowSet G S B τ, ((nbrCount G S u : ℝ) -
    ((markedNbrs (isolate G (lowSet G S B τ)) A x u).card : ℝ)) ^ 2 ≤ E

theorem Sides.predictionGood (s : Sides G A B) (x : V → Bool) (z : V → ℝ)
    {p η τ D : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hx : ¬HasCollision G x) (hMA : ((A ∩ marked x).card : ℝ) ≤ A.card * p)
    (hz : ∀ v ∈ A, |z v - coefSum G v (A ∩ marked x)| ≤ η) :
    PredictionGood G A B (psiMin G B A 0 (A.card * p) z) x τ D (4 * A.card * p * η) := by
  let S := psiMin G B A 0 (A.card * p) z
  have he := oneSide_sqErr_le G B A s.disj.symm (fun u v e => (s.bip _ _ e).symm)
    x z hMA (fun v hv => by rw [s.sumErr_eq x z hv]; exact hz v hv)
    (psiMin_spec G B A (le_refl 0) (by positivity) z)
  refine ⟨(s.vol_low x _).trans ((ls_low_sum_le G S B x hτ.le).trans ?_),
    (vol_high G B _ x hd).trans ?_, ?_⟩
  · exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity)))
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < τ ^ 2)).mpr
      ((ls_high_marked_le G S B x hτ.le hx).trans he)) hD
  · refine le_trans ?_ he
    refine le_trans (le_of_eq (sum_congr (rfl : B \ lowSet G S B τ = B \ lowSet G S B τ)
      ?_)) (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _))
    intro u hu
    rw [s.high_neighbors x (show lowSet G S B τ ⊆ B from filter_subset _ _) hu]
    rfl

open Classical in
/-- Operational prediction. The two subgraphs cover the input for every outcome.
Only the cost analysis on negative inputs needs accuracy. -/
theorem exists_prediction (s : Sides G A B) {p τ D v δ ε : ℝ}
    (hp : 0 ≤ p) (hτ : 0 < τ) (hD : 0 ≤ D) (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hδ : 0 < δ) (hv : 0 < v) (hvδ : v ≤ δ ^ 2) (hε : 0 < ε) :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (S : O → Finset V)
      (P : (V → Bool) → O → ℝ),
      Realizes (id : (V → Bool) → V → Bool)
        (sharpEstimateBudget (Fintype.card V) A.card (A.card * p) v δ ε) P ∧
      ∀ x, ¬HasCollision G x → ((A ∩ marked x).card : ℝ) ≤ A.card * p →
        (∀ u ∈ A, RowSplit G A x δ v u) →
        1 - ε ≤ ∑ o, if PredictionGood G A B (S o) x τ D (4 * A.card * p * (26 * δ))
          then P x o else 0 := by
  obtain ⟨O,fo,do',z,P,hP,hgood⟩ :=
    exists_estimateSums_sharp G A (A.card * p) hδ hv hvδ hε
  refine ⟨O, fo, do', fun o => psiMin G B A 0 (A.card * p) (z o), P, hP,
    fun x hx hc hsplit => (hgood x hc hsplit).trans ?_⟩
  refine sum_le_sum fun o _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (s.predictionGood x (z o) hp hτ hD hd hx hc h)).elim
  · exact hP.nonneg x o
  · exact le_rfl

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
