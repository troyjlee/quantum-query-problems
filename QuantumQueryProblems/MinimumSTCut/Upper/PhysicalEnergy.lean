import QuantumQueryProblems.MinimumSTCut.Upper.BankUpdate

set_option linter.style.header false
set_option linter.style.haveILetI false

/-! Moving between physical slot energies and undirected record energies. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper
open Finset MinimumCut

variable {n : ℕ}

noncomputable def keptBucketEdges (G : WGraph (Fin n)) (h : ℕ)
    (keep : Sym2 (Fin n) → Prop) : Finset (Sym2 (Fin n)) := by
  classical
  exact G.edges.filter fun e => h ≤ edgeMinDegree G.deg e ∧
    edgeMinDegree G.deg e < 2 * h ∧ keep e

theorem mem_keptBucketEdges (G : WGraph (Fin n)) (h : ℕ)
    (keep : Sym2 (Fin n) → Prop) (e : Sym2 (Fin n)) :
    e ∈ keptBucketEdges G h keep ↔
      e ∈ G.edges ∧ h ≤ edgeMinDegree G.deg e ∧ edgeMinDegree G.deg e < 2 * h ∧ keep e := by
  classical
  unfold keptBucketEdges
  exact mem_filter

/-- Bilinear forms transported through the same bijection as enumeration. -/
theorem slotEnergy_eq_keptBucketEdges {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (h : ℕ) (keep : Sym2 (Fin n) → Prop)
    (x y : Fin n → ℚ) :
    letI : Fintype (LiveSlot hnb h keep) := Fintype.ofFinite _
    (∑ a : LiveSlot hnb h keep, G.w a.val.1.val (graphNeighbor hnb a.val) *
      (x a.val.1.val - x (graphNeighbor hnb a.val)) *
      (y a.val.1.val - y (graphNeighbor hnb a.val))) =
      layerForm (keptBucketEdges G h keep) (fun e => (recordEnds e).1)
        (fun e => (recordEnds e).2) G.wPair x y := by
  classical
  letI : Fintype (LiveSlot hnb h keep) := Fintype.ofFinite _
  letI : Fintype (BucketEdge G h keep) := Fintype.ofFinite _
  let f : Sym2 (Fin n) → ℚ := fun e => G.wPair e *
    (x (recordEnds e).1 - x (recordEnds e).2) * (y (recordEnds e).1 - y (recordEnds e).2)
  unfold layerForm
  rw [Finset.sum_subtype (keptBucketEdges G h keep)
    (fun e => by unfold keptBucketEdges; exact mem_filter) f]
  apply Fintype.sum_equiv (ownerSlotEquiv hnb h keep)
  intro a
  change _ = f (slotEdge hnb a.val)
  dsimp [f, slotEdge]
  have he := recordEnds_eq (s(a.val.1.val, graphNeighbor hnb a.val) : Sym2 (Fin n))
  rw [Sym2.eq_iff] at he
  rcases he with ⟨ha, hu⟩ | ⟨ha, hu⟩
  · rw [ha, hu]
  · rw [ha, hu]
    ring

/-- Physical quadratic form before dropping null records. -/
noncomputable def paddedSlotForm {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (h : ℕ) (keep : Sym2 (Fin n) → Prop)
    (x y : Fin n → ℚ) : ℚ := by
  classical
  exact ∑ a : GraphBucketSlot G h, if Owns G.deg a.1.val (graphNeighbor hnb a) ∧
        keep (slotEdge hnb a) then
      G.w a.1.val (graphNeighbor hnb a) *
        (x a.1.val - x (graphNeighbor hnb a)) * (y a.1.val - y (graphNeighbor hnb a))
      else 0

/-- A blank or non-owner slot contributes zero, so the full public address
domain has the same form as the compact active records. -/
theorem paddedSlotEnergy_eq_keptBucketEdges {G : WGraph (Fin n)} {nb : NbrTable n}
    (hnb : IsNbrTable G nb) (h : ℕ) (keep : Sym2 (Fin n) → Prop)
    (x y : Fin n → ℚ) :
    paddedSlotForm hnb h keep x y =
      layerForm (keptBucketEdges G h keep) (fun e => (recordEnds e).1)
        (fun e => (recordEnds e).2) G.wPair x y := by
  classical
  letI : Fintype (LiveSlot hnb h keep) := Fintype.ofFinite _
  let f : GraphBucketSlot G h → ℚ := fun a => G.w a.1.val (graphNeighbor hnb a) *
    (x a.1.val - x (graphNeighbor hnb a)) * (y a.1.val - y (graphNeighbor hnb a))
  let p : GraphBucketSlot G h → Prop := fun a =>
    Owns G.deg a.1.val (graphNeighbor hnb a) ∧ keep (slotEdge hnb a)
  have hp : (∑ a, if p a then f a else 0) =
      ∑ a : LiveSlot hnb h keep, f a.val := by
    rw [← sum_filter]
    exact Finset.sum_subtype _ (fun a => by simp [p]) _
  change (∑ a, if p a then f a else 0) = _
  rw [hp]
  exact slotEnergy_eq_keptBucketEdges hnb h keep x y


/-- Sweep layers are indexed by the logarithm of the smaller endpoint degree.
Only the accuracy coefficient, not the physical domain, is clipped at K. -/
def physicalLayerData {F : Type} (d : Fin n → ℕ) (K : ℚ) (accuracy : ℕ → ℚ)
    (sketch : ℕ → Finset F) (src dst : ℕ → F → Fin n) (w : ℕ → F → ℚ) :
    GraphLayerData (Fin n) ℕ F where
  layers := range (bandCountBase n)
  index e := bucketIndex (edgeMinDegree d e)
  scale i := min ((2 ^ i : ℕ) : ℚ) K
  accuracy := accuracy
  sketch := sketch
  src := src
  dst := dst
  weight := w

theorem physicalLayerData_edges {F : Type} (G : WGraph (Fin n)) (B : EdgeBank (Fin n))
    (old : Partition (Fin n)) (K : ℚ) (accuracy : ℕ → ℚ)
    (sketch : ℕ → Finset F) (src dst : ℕ → F → Fin n) (w : ℕ → F → ℚ) (i : ℕ) :
    (physicalLayerData G.deg K accuracy sketch src dst w).edges G B old i =
      keptBucketEdges G (2 ^ i) (fun e => e ∈ residualEdges G B old) := by
  classical
  ext e
  rw [mem_keptBucketEdges]
  have hm : e ∈ (physicalLayerData G.deg K accuracy sketch src dst w).edges G B old i ↔
      e ∈ residualEdges G B old ∧ bucketIndex (edgeMinDegree G.deg e) = i := by
    unfold GraphLayerData.edges
    exact mem_filter
  rw [hm]
  constructor
  · rintro ⟨hr, hb⟩
    have hG : e ∈ G.edges := (mem_filter.mp hr).1
    have hd := edgeMinDegree_pos_lt G hG
    have hidx := (bucketIndex_spec hd.1 hd.2).2
    rw [hb] at hidx
    exact ⟨hG, hidx.1, hidx.2, hr⟩
  · rintro ⟨_, hlo, hhi, hr⟩
    refine ⟨hr, Nat.log_eq_of_pow_le_of_lt_pow hlo ?_⟩
    simpa [pow_succ, Nat.mul_comm] using hhi

/-- A successful spectral sandwich for the padded physical slots supplies
the exact successful-layer hypothesis consumed by the deterministic round. -/
theorem physicalLayerData_good {F : Type} (G : WGraph (Fin n)) (nb : NbrTable n)
    (hnb : IsNbrTable G nb) (B : EdgeBank (Fin n)) (old : Partition (Fin n))
    {K : ℚ} (hK : 0 ≤ K) (accuracy : ℕ → ℚ)
    (sketch : ℕ → Finset F) (src dst : ℕ → F → Fin n) (w : ℕ → F → ℚ)
    (hacc : ∀ i < bandCountBase n, accuracy i ≤ sweepAccuracy)
    (haccsq : ∀ i < bandCountBase n,
      K * (accuracy i) ^ 2 ≤ sweepAccuracy ^ 2 * min ((2 ^ i : ℕ) : ℚ) K)
    (hweight : ∀ i e, 0 ≤ w i e) (hloop : ∀ i, ∀ e ∈ sketch i, src i e ≠ dst i e)
    (hsandwich : ∀ i < bandCountBase n, ∀ x : Fin n → ℚ,
      |layerForm (sketch i) (src i) (dst i) (w i) x x -
        paddedSlotForm hnb (2 ^ i) (fun e => e ∈ residualEdges G B old) x x| ≤
        accuracy i * paddedSlotForm hnb (2 ^ i) (fun e => e ∈ residualEdges G B old) x x) :
    (physicalLayerData G.deg K accuracy sketch src dst w).Good G B old K := by
  let M := physicalLayerData G.deg K accuracy sketch src dst w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hweight, hloop, ?_⟩
  · intro e he
    apply mem_range.mpr
    have hG : e ∈ G.edges := (mem_filter.mp he).1
    have hd := edgeMinDegree_pos_lt G hG
    exact (bucketIndex_spec hd.1 hd.2).1
  · intro i
    exact le_min (by positivity : 0 ≤ ((2 ^ i : ℕ) : ℚ)) hK
  · intro i _
    exact min_le_right _ _
  · intro i hi e he
    have he' := he
    rw [physicalLayerData_edges] at he'
    have hm := ((mem_keptBucketEdges _ _ _ _).mp he').2.1
    have heq : edgeMinDegree G.deg e =
        min (G.deg (recordEnds e).1) (G.deg (recordEnds e).2) := by
      conv_lhs => rw [← recordEnds_eq e, edgeMinDegree_mk]
    have ht : ((2 ^ i : ℕ) : ℚ) ≤ edgeMinDegree G.deg e := by exact_mod_cast hm
    have hx := (min_le_left ((2 ^ i : ℕ) : ℚ) K).trans ht
    rw [heq, Nat.cast_min] at hx
    exact ⟨hx.trans (min_le_left _ _), hx.trans (min_le_right _ _)⟩
  · exact fun i hi => hacc i (mem_range.mp hi)
  · exact fun i hi => haccsq i (mem_range.mp hi)
  · intro i hi x
    have hh := hsandwich i (mem_range.mp hi) x
    rw [paddedSlotEnergy_eq_keptBucketEdges] at hh
    have he := physicalLayerData_edges G B old K accuracy sketch src dst w i
    rw [← he] at hh
    exact hh

end QuantumQueryProblems.MinimumSTCut.Upper
