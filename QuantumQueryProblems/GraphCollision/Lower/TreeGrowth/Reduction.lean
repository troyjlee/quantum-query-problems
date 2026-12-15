import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Probabilities
import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Gain
import QuantumQueryProblems.GraphCollision.Lower.Tree.Certificate

set_option linter.style.header false

/-!
# Reduction to the finite tree matrix

For each sufficiently large n this constructs the numerical parameters,
a regular sparse design and the embedding into Fin n. The final operational
implication has a separate hypothesis for the finite matrix construction.
-/

open QuantumQueryComplexity Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

/-- All finite design and probability conditions together at a given size. -/
structure Instance (n : ℕ) (c : ℝ) where
  z : ℕ
  k : ℕ
  D : Shape z k
  big : 1000000 ≤ z
  depth_pos : 1 ≤ k
  depth_le : (k : ℝ) ≤ log z
  regular : D.Regular z (labels z k)
  sparse : D.Sparse z (labels z k)
  probabilities : Balanced z k (labels z k) (plant z k (labels z k)) (activate z)
    (mark z (labels z k))
  embed : Vertex z k ↪ Fin n
  bound : target n c ≤ gain z k

/-- An unconditional existence statement including the exact numerical lower-bound target. -/
theorem exists_instance (z₀ : ℕ) {c : ℝ} (hc : c < leading) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Instance n c, z₀ ≤ w.z := by
  filter_upwards [eventually_target_le_gain (max z₀ 1000000) hc] with n h
  obtain ⟨z,k,hz,hk,hk',hn,hv⟩ := h
  obtain ⟨hz₀,hbig⟩ := max_le_iff.mp hz
  obtain ⟨D,hr,hs⟩ := sparse_at hbig hk'
  have hcard : Fintype.card (Vertex z k) ≤ Fintype.card (Fin n) := by
    rwa [vertex_card,Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨⟨z,k,D,hbig,hk,hk',hr,hs,balanced_tree (by omega) _,e,hv⟩,hz₀⟩

/-- This statement concerns finite matrices only. It contains no query lower bound. -/
def FiniteMatrices : Prop :=
  ∃ z₀ : ℕ, ∀ z k : ℕ, z₀ ≤ z → 1000000 ≤ z → 1 ≤ k → (k : ℝ) ≤ log z →
    ∀ D : Shape z k, D.Regular z (labels z k) → D.Sparse z (labels z k) →
      Tree.Certificate D.graph (side z k) z k

variable {n : ℕ} {c : ℝ}

def Instance.graph (w : Instance n c) : SimpleGraph (Fin n) := w.D.graph.map w.embed

open Classical in
theorem Instance.query_lower (w : Instance n c)
    (cert : Tree.Certificate w.D.graph (side w.z w.k) w.z w.k) :
    target n c ≤ boundedErrorQQuery (graphCollision w.graph) := by
  apply w.bound.trans
  unfold Instance.graph gain
  convert Tree.certificate_bound_map cert w.embed using 1
  congr 3

open Classical in
/-- Quantitative asymptotic transfer with an explicit finite-matrix hypothesis. -/
theorem lower_of_finiteMatrices (h : FiniteMatrices) (hc : c < 1 / (8 * log 2)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      √(n : ℝ) * exp (c * (log (log n)) ^ 2) ≤ boundedErrorQQuery (graphCollision G) := by
  obtain ⟨z₀,H⟩ := h
  filter_upwards [exists_instance z₀ hc] with n h
  obtain ⟨w,hw⟩ := h
  exact ⟨w.graph,w.query_lower (H _ _ hw w.big w.depth_pos w.depth_le _ w.regular w.sparse)⟩

open Classical in
/-- The transfer excludes each fixed power of the log, with arbitrary real exponent. -/
theorem superpolylog_of_finiteMatrices (h : FiniteMatrices) (a C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      C * √(n : ℝ) * (log n) ^ a < boundedErrorQQuery (graphCollision G) := by
  filter_upwards [lower_of_finiteMatrices h (half_lt_self leading_pos),
    eventually_polylog_lt_target (half_pos leading_pos) a C] with n hn hm
  obtain ⟨G,hG⟩ := hn
  exact ⟨G,hm.trans_le hG⟩

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
