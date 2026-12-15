import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.Bucket

set_option linter.style.header false

/-!
# Degree buckets for active volume reduction

The buckets are chosen from the current graph alone. Isolating the other rows
preserves the original side bounds. All columns remain visible to the filter.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

/-- High rows of original degree scale m/a or larger use group one.
The remaining high rows use dyadically increasing dilution factors. -/
structure DegreeBuckets (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (P m s t : ℝ) where
  orig : Sides G A B
  two : 2 ≤ P
  low : Finset V
  idx : Finset ℕ
  rows : ℕ → Finset V
  group : ℕ → ℝ
  card : (idx.card : ℝ) ≤ P
  cover : ∀ u ∈ A, u ∈ low ∨ ∃ i ∈ idx, u ∈ rows i
  disj : Set.PairwiseDisjoint (↑idx) rows
  rows_sub : ∀ i, i ∈ idx → rows i ⊆ A
  low_sub : low ⊆ A
  low_disj : ∀ i, i ∈ idx → Disjoint low (rows i)
  small : ∀ u ∈ low, (G.degree u : ℝ) ≤ t ^ 2 / (A.card * s ^ 2)
  group_one : ∀ i, i ∈ idx → 1 ≤ group i
  kept : ∀ i, i ∈ idx → 1 ≤ ActiveVolume.scale m s t (group i)
  upper : ∀ i, i ∈ idx → ∀ u ∈ rows i, (G.degree u : ℝ) ≤ P * (m / (A.card * group i))
  lower : ∀ i, i ∈ idx → ∀ u ∈ rows i, m / (2 * (A.card * group i)) ≤ (G.degree u : ℝ)

namespace DegreeBuckets

variable (D : DegreeBuckets G A B P m s t)

abbrev graph (i : ℕ) := isolate G (A \ D.rows i)

abbrev lowGraph := isolate G (A \ D.low)

theorem graph_le (i : ℕ) : D.graph i ≤ G := fun _ _ h => h.1

theorem low_le : D.lowGraph ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableRel G.Adj] in
private theorem restricted_sides (h : Sides G A B) {T : Finset V} (hT : T ⊆ A) :
    Sides (isolate G (A \ T)) T B := by
  refine ⟨h.disj.mono_left hT, ?_⟩
  intro u w e
  rcases h.bip u w e.1 with hw | hw
  · exact .inl ⟨Classical.byContradiction fun hu => e.2.1 (mem_sdiff.mpr ⟨hw.1,hu⟩),hw.2⟩
  · exact .inr ⟨hw.1,Classical.byContradiction fun hu => e.2.2 (mem_sdiff.mpr ⟨hw.2,hu⟩)⟩

theorem sides (i : ℕ) (hi : i ∈ D.idx) : Sides (D.graph i) (D.rows i) B :=
  restricted_sides D.orig (D.rows_sub i hi)

theorem low_sides : Sides D.lowGraph D.low B := restricted_sides D.orig D.low_sub

theorem graph_row (i : ℕ) {u w : V} (hu : u ∈ A) (e : (D.graph i).Adj w u) : u ∈ D.rows i :=
  Classical.byContradiction fun h => e.2.2 (mem_sdiff.mpr ⟨hu,h⟩)

theorem edge (i : ℕ) {u w : V} (hu : u ∈ D.rows i) (hw : w ∈ B) (e : G.Adj w u) :
    (D.graph i).Adj w u :=
  ⟨e,fun h => disjoint_left.mp D.orig.disj (mem_sdiff.mp h).1 hw,
    fun h => (mem_sdiff.mp h).2 hu⟩

theorem low_edge {u w : V} (hu : u ∈ D.low) (hw : w ∈ B) (e : G.Adj w u) :
    D.lowGraph.Adj w u :=
  ⟨e,fun h => disjoint_left.mp D.orig.disj (mem_sdiff.mp h).1 hw,
    fun h => (mem_sdiff.mp h).2 hu⟩

def active (F : Bucket.Filter V) (i : ℕ) : Bucket.Filter V :=
  fun x u => if u ∈ D.rows i ∨ u ∈ B then F x u else false

theorem active_on (F : Bucket.Filter V) (i : ℕ) {u : V} (hu : u ∈ D.rows i) (x : V → Bool) :
    D.active F i x u = F x u := ite_eq_left (.inl hu)

theorem active_col (F : Bucket.Filter V) (i : ℕ) {u : V} (hu : u ∈ B) (x : V → Bool) :
    D.active F i x u = F x u := ite_eq_left (.inr hu)

theorem active_sub (F : Bucket.Filter V) (i : ℕ) (x : V → Bool) (u : V)
    (h : D.active F i x u = true) : F x u = true := by
  unfold active at h
  split at h
  · exact h
  · contradiction

theorem active_collision_iff (F : Bucket.Filter V) (i : ℕ) (hi : i ∈ D.idx) {x : V → Bool} :
    HasCollision (D.graph i) (D.active F i x) ↔ HasCollision (D.graph i) (F x) := by
  constructor
  · rintro ⟨u,w,e,hu,hw⟩
    exact ⟨u,w,e,D.active_sub F i x u hu,D.active_sub F i x w hw⟩
  · intro hc
    obtain ⟨u,hu,w,hw,e,hxu,hxw⟩ := (D.sides i hi).collision hc
    exact ⟨u,w,e,(D.active_col F i hu x).trans hxu,(D.active_on F i hw x).trans hxw⟩

end DegreeBuckets

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
