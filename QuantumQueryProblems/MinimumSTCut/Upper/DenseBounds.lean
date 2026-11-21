import QuantumQueryProblems.MinimumSTCut.Upper.Main

set_option linter.style.header false
set_option linter.style.openClassical false

/-! Place the upper bound and both lower bounds in the same public-edge-cap
array model. The lower bound is asserted at its hard family's cap, not at
every possible edge count. -/
namespace QuantumQueryProblems.MinimumSTCut.Upper

open QuantumQueryComplexity MinimumCut
open Lower

variable {n : ℕ} {τ : ℝ}

noncomputable def hardFamilyEdges (hn : 33 ≤ n) (τ : ℝ) : ℕ :=
  (allSizeHardGraph hn τ (fun _ => false)).edges.card

theorem allSizeHardGraph_edges_eq_public (hn : 33 ≤ n) (τ : ℝ)
    (z : OffDiag (allSizeQ n) → Bool) :
    (allSizeHardGraph hn τ z).edges.card = hardFamilyEdges hn τ := by
  have hsum : (∑ v, (allSizeHardGraph hn τ z).deg v) =
      ∑ v, (allSizeHardGraph hn τ (fun _ => false)).deg v :=
    Finset.sum_congr rfl (fun v _ => allSizeHardGraph_deg_eq hn τ z (fun _ => false) v)
  rw [degreeSum, degreeSum] at hsum
  unfold hardFamilyEdges
  omega

/-- The public cap really is dense: one preserved clique suffices. -/
theorem hardFamilyEdges_dense (hn : 33 ≤ n) (hτ : 1 ≤ τ) :
    n ^ 2 ≤ 256 * hardFamilyEdges hn τ := by
  classical
  let q := allSizeQ n
  let G := allSizeHardGraph hn τ (fun _ => false)
  let f : Fin q ↪ Fin n := ⟨fun i => Fin.castLE (allSizeN₀_le hn) (vtx q .X i), by
    intro a b h
    have hh := congrArg Fin.val h
    change 2 * a.val = 2 * b.val at hh
    exact Fin.ext (by omega)⟩
  have hp : ∀ i : Fin q, q - 1 ≤ G.deg (f i) := by
    intro i
    have hsub : ((Finset.univ : Finset (Fin q)).erase i).map f ⊆ G.nbrs (f i) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      have hji := (Finset.mem_erase.mp hj).1
      have hpos : (0 : ℚ) < allSizeW n τ := by exact_mod_cast allSizeW_pos hn hτ
      have hweight : G.w (f i) (f j) = (allSizeW n τ : ℚ) := by
        change (padGraph (allSizeN₀_le hn) _ _).w
          (Fin.castLE (allSizeN₀_le hn) (vtx q .X i))
          (Fin.castLE (allSizeN₀_le hn) (vtx q .X j)) = _
        rw [padGraph_w_old, hardGraph_w_vtx]
        simp [coreW, cliqueW, hji.symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweight ▸ hpos⟩
    simpa [WGraph.deg, Finset.card_erase_of_mem (Finset.mem_univ i)] using Finset.card_le_card hsub
  have hdegree : q * (q - 1) ≤ 2 * hardFamilyEdges hn τ := by
    calc
      _ = ∑ _i : Fin q, (q - 1) := by simp
      _ ≤ ∑ i : Fin q, G.deg (f i) := Finset.sum_le_sum fun i _ => hp i
      _ = ∑ v ∈ (Finset.univ : Finset (Fin q)).map f, G.deg v := (Finset.sum_map ..).symm
      _ ≤ ∑ v, G.deg v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [degreeSum]; rfl
  have hq : 8 ≤ q := allSizeQ_ge hn
  have hsize : n ≤ 8 * q := by unfold q allSizeQ; omega
  have hlarge : q ≤ 2 * (q - 1) := by omega
  calc
    n ^ 2 ≤ (8 * q) ^ 2 := Nat.pow_le_pow_left hsize _
    _ = 64 * q ^ 2 := by ring
    _ ≤ 64 * (q * (2 * (q - 1))) := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlarge)
    _ = 128 * (q * (q - 1)) := by ring
    _ ≤ 128 * (2 * hardFamilyEdges hn τ) := Nat.mul_le_mul_left _ hdegree
    _ = _ := by ring

section Endpoint
variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
theorem allSizeHardGraph_encoded (hn : 33 ≤ n) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ)
    (z : OffDiag (allSizeQ n) → Bool) (u v : Fin n)
    (h : 0 < (allSizeHardGraph hn τ z).w u v) :
    dec (code ((allSizeHardGraph hn τ z).w u v)) = (allSizeHardGraph hn τ z).w u v := by
  unfold allSizeHardGraph at h ⊢
  rcases padGraph_w_cases (allSizeN₀_le hn) (hardGraph (allSizeQ n) (allSizeW n τ) z)
    (source (allSizeQ n)) u v with h0 | h1 | ⟨a, b, hab⟩
  · simp [h0] at h
  · simpa only [h1] using hOne
  · rw [hab] at h ⊢
    rcases hardGraph_w_mem (allSizeW n τ) z a b with hz | h1 | hw
    · simp [hz] at h
    · simpa only [h1] using hOne
    · simpa only [hw] using hHeavy

open scoped Classical in
/-- Both output tasks are hard in one fixed public budget/edge-cap model, even
when all the neighbor tables are sorted. The upper algorithm, which returns
both answers, works for arbitrary valid order. -/
theorem stMinCut_dense_query_bounds (hn : 33 ≤ n) (hτ : 1 ≤ τ) (code : ℚ → C) (dec : C → ℚ)
    (hOne : dec (code 1) = 1) (hHeavy : dec (code (allSizeW n τ)) = allSizeW n τ) :
    let s := allSizeSource hn
    let t := allSizeTerminal hn
    let m := hardFamilyEdges hn τ
    let bound := min ((n : ℝ) ^ 2) ((n : ℝ) * Real.sqrt ((n : ℝ) * τ)) / 48960
    (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ ∑ o, if SweepAnswerGood dec G s t o then
          A.prob (arrayRead code G nb) (weightedSTQueryBudget n m τ) o else 0) ∧
    (∀ {O W : Type} [Fintype W] [DecidableEq W] (value : O → ℚ)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) O W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsValueOutput value G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W]
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (Finset (Fin n)) W) (q : ℕ),
      (∀ (G : WGraph (Fin n)) (nb : NbrTable n), IsNbrTable G nb → G.edges.card ≤ m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) → HasWeightCap τ G →
        2 / 3 ≤ goodProb A.readout (IsMinSTShore G s t) (A.state (arrayRead code G nb) q)) →
      bound ≤ q) := by
  classical
  dsimp only
  have hHardCode := allSizeHardGraph_encoded hn code dec hOne hHeavy
  refine ⟨orderedOrUnorderedArray_stMinCut_upper code dec (allSizeSource hn)
    (allSizeTerminal hn) (allSizeSource_ne_terminal hn) (hardFamilyEdges hn τ) τ hτ, ?_, ?_⟩
  · intro O W _ _ value A q hA
    apply all_n_ordered_value_lower hn hτ code value A q
    intro z
    let G := allSizeHardGraph hn τ z.1
    have hq := hA G (sortedTable G) (isSortedTable_sortedTable G).1
      (allSizeHardGraph_edges_eq_public hn τ z.1).le (hHardCode z.1)
      (allSizeHardGraph_weightCap hn hτ z.1)
    simpa only [successProbOn, orderedRead, G, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using hq
  · intro W _ _ A q hA
    apply all_n_ordered_shore_lower hn hτ code A q
    intro z
    let G := allSizeHardGraph hn τ z.1
    have hq := hA G (sortedTable G) (isSortedTable_sortedTable G).1
      (allSizeHardGraph_edges_eq_public hn τ z.1).le (hHardCode z.1)
      (allSizeHardGraph_weightCap hn hτ z.1)
    simpa only [successProbOn, orderedRead, G, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using hq

end Endpoint
end QuantumQueryProblems.MinimumSTCut.Upper
