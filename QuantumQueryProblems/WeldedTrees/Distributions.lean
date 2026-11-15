import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import QuantumQueryComplexity.Quantum.JointState.Conditioning
import QuantumQueryProblems.WeldedTrees.Oracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: the hard distributions and valid instances

[WT26, Section 3.1]. `D_prod` samples `σ = (σ_label, σ_edge)` uniformly from
`S_M^{(0)} × S_edge` (`Dprod`). The weld edges of `σ` form a 2-regular bipartite multigraph on the
leaves (each leaf has its two weld colors); it can split into several cycles, and two weld edges
can join the same pair of leaves. `D_sing` is `D_prod` conditioned on the event `S` that the weld
is a single cycle (`IsSingleCycle`), which for a 2-regular multigraph is the same as being
connected. Conditioning needs `0 < Pr[S]`; `Dsing` is defined by cases so that it does not
depend on a proof, and `probOf_isSingleCycle_pos` is the obligation that the first case holds.
By `Dsing_mass`, `D_sing` is the uniform distribution on the inputs with a single-cycle weld.

**Valid instances** (`IsWeldedTrees`) are defined independently of the construction, on a
neighbor function `F` on labels: each `F(·, α)` is an involution (the edges of each color form a
matching, so the coloring is proper), and there is a column function on the vertex labels such
that the entrance is the only vertex of column `0` and the exit the only one of column `2n + 1`,
non-vertex labels have no edges, every edge joins adjacent columns, every vertex of column `c` has
`upDeg n c` edge colors leading to column `c + 1` and `downDeg n c` leading to column `c − 1`
(two children and one parent in `T₁`, the reverse in `T₂`, and two weld edges on each side of the
weld), and the weld edges between columns `n` and `n + 1` form a connected graph, hence (being
2-regular) a single cycle. Columns `0, …, n` then form a binary tree of height `n` rooted at the
entrance, and columns `n + 1, …, 2n + 1` one rooted at the exit.

## Main definitions

* `weldGraph σ_edge`, `IsSingleCycle σ_edge`: the weld and the event `S`.
* `Dprod n ℓ`, `Dsing n ℓ`: the two distributions on `WTInput n ℓ`.
* `upDeg`, `downDeg`, `IsWeldedTrees n F entr exit`: labelled welded trees graphs.

## Main statements

* `probOf_isSingleCycle_pos`: `S` has positive probability (`n ≥ 2`).
* `Dsing_mass`: `D_sing` is uniform on the single-cycle inputs.
* `isWeldedTrees_of_mass_pos`: every input in the support of `D_sing` is a valid instance.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

/-- **Weld adjacency**: a leaf `u` of `T₁` is joined, for each color `α ≠ χ(u)`, to the leaf
`swapSide (σ_{wld,α} u)` of `T₂`. -/
def WeldRel (σe : EdgePerm n ℓ) (u v : SVert n) : Prop :=
  u.InT1 ∧ u.IsLeaf ∧ ∃ α : Color, α ≠ u.parentColor ∧ v = (permApply σe (.inr α) u).swapSide

instance (σe : EdgePerm n ℓ) : DecidableRel (WeldRel σe) := fun u v =>
  inferInstanceAs (Decidable (u.InT1 ∧ u.IsLeaf ∧
    ∃ α : Color, α ≠ u.parentColor ∧ v = (permApply σe (.inr α) u).swapSide))

/-- **The weld** of `σ_edge`, as a simple graph on the structural vertices (its edges join the
leaves of `T₁` to those of `T₂`). -/
def weldGraph (σe : EdgePerm n ℓ) : SimpleGraph (SVert n) := SimpleGraph.fromRel (WeldRel σe)

instance (σe : EdgePerm n ℓ) : DecidableRel (weldGraph σe).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (WeldRel σe u v ∨ WeldRel σe v u)))

/-- **The event `S`** [WT26, Section 3.1]: the weld edges form a single cycle, i.e. any two leaves
are joined in the weld. (The weld is a 2-regular multigraph, so it is a single cycle iff it is
connected; a double edge would be a whole component.) -/
def IsSingleCycle (σe : EdgePerm n ℓ) : Prop :=
  ∀ u v : SVert n, u.IsLeaf → v.IsLeaf → (weldGraph σe).Reachable u v

instance : DecidablePred (IsSingleCycle (n := n) (ℓ := ℓ)) := fun σe =>
  inferInstanceAs (Decidable (∀ u v : SVert n, u.IsLeaf → v.IsLeaf → (weldGraph σe).Reachable u v))

/-- **`D_prod`** [WT26, Section 3.1]: `σ_label` and the permutations `σ_b` independent and
uniform. -/
noncomputable def Dprod (n ℓ : ℕ) : FinDist (WTInput n ℓ) := FinDist.uniform (WTInput n ℓ)

/-- **`D_sing = D_prod | S`** [WT26, Section 3.1]: `D_prod` conditioned on a single-cycle weld
(defined by cases; the event has positive probability by `probOf_isSingleCycle_pos`). -/
noncomputable def Dsing (n ℓ : ℕ) : FinDist (WTInput n ℓ) :=
  if h : 0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) then
    (Dprod n ℓ).condOn _ h
  else Dprod n ℓ

/-! ### Layer 1: arithmetic on indices

The `T₁` leaves are indexed by `[0, K)`, `K = a₁ + a₀ + a₂`, sorted by parent color: color `1` on
`[0, a₁)`, `0` on `[a₁, a₁ + a₀)`, `2` on `[a₁ + a₀, K)`. The `T₂` leaves use the same indices
(through `swapSide`). -/

/-- Every color is `0`, `1` or `2`. -/
private lemma cy_color_cases (α : Color) : α = 0 ∨ α = 1 ∨ α = 2 := by
  revert α; decide

/-- The number of indices `K = a₁ + a₀ + a₂`. -/
private def cy_K (a : Color → ℕ) : ℕ := a 1 + a 0 + a 2

/-- The parent color of the leaf of index `i`. -/
private def cy_tau (a : Color → ℕ) (i : ℕ) : Color :=
  if i < a 1 then 1 else if i < a 1 + a 0 then 0 else 2

/-- The first index of color `t`. -/
private def cy_lo (a : Color → ℕ) (t : Color) : ℕ :=
  if t = 1 then 0 else if t = 0 then a 1 else a 1 + a 0

/-- The weld permutation of color `α` on indices: the identity for `0`, a cyclic shift down on
`[a₁, K)` for `1`, and the cycle `0 → 1 → ⋯ → a₁ → 0` for `2`. -/
private def cy_p (a : Color → ℕ) (α : Color) (i : ℕ) : ℕ :=
  if α = 0 then i
  else if α = 1 then (if i = a 1 then cy_K a - 1 else i - 1)
  else (if i < a 1 then i + 1 else if i = a 1 then 0 else i)

/-- The index of the `T₁` leaf at position `2j` of the cycle (the inverse of `cy_p a 2`). -/
private def cy_pi (a : Color → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then a 1 else if j ≤ a 1 then j - 1 else j

/-- `cy_p` for the color `0`. -/
private lemma cy_p_zero (a : Color → ℕ) (i : ℕ) : cy_p a 0 i = i := by
  simp [cy_p]

/-- `cy_p` for the color `1`. -/
private lemma cy_p_one (a : Color → ℕ) (i : ℕ) :
    cy_p a 1 i = if i = a 1 then cy_K a - 1 else i - 1 := by
  simp [cy_p]

/-- `cy_p` for the color `2`. -/
private lemma cy_p_two (a : Color → ℕ) (i : ℕ) :
    cy_p a 2 i = if i < a 1 then i + 1 else if i = a 1 then 0 else i := by
  simp [cy_p]

/-- The index `i` does not have color `0`. -/
private lemma cy_tau_ne_zero (a : Color → ℕ) (i : ℕ) :
    cy_tau a i ≠ 0 ↔ i < a 1 ∨ a 1 + a 0 ≤ i := by
  unfold cy_tau; split_ifs <;> simp <;> omega

/-- The index `i` does not have color `1`. -/
private lemma cy_tau_ne_one (a : Color → ℕ) (i : ℕ) : cy_tau a i ≠ 1 ↔ a 1 ≤ i := by
  unfold cy_tau; split_ifs <;> simp <;> omega

/-- The index `i` does not have color `2`. -/
private lemma cy_tau_ne_two (a : Color → ℕ) (i : ℕ) : cy_tau a i ≠ 2 ↔ i < a 1 + a 0 := by
  unfold cy_tau; split_ifs <;> simp <;> omega

/-- The first index of each color. -/
private lemma cy_lo_vals (a : Color → ℕ) :
    cy_lo a 1 = 0 ∧ cy_lo a 0 = a 1 ∧ cy_lo a 2 = a 1 + a 0 := by
  simp [cy_lo]

/-- The color fibres are intervals. -/
private lemma cy_tau_eq_iff (a : Color → ℕ) (t : Color) (i : ℕ) (hi : i < cy_K a) :
    cy_tau a i = t ↔ cy_lo a t ≤ i ∧ i < cy_lo a t + a t := by
  unfold cy_K at hi
  obtain ⟨h1, h0, h2⟩ := cy_lo_vals a
  rcases cy_color_cases t with rfl | rfl | rfl
  · rw [h0]; unfold cy_tau; split_ifs <;> simp <;> omega
  · rw [h1]; unfold cy_tau; split_ifs <;> simp <;> omega
  · rw [h2]; unfold cy_tau; split_ifs <;> simp <;> omega

/-- The fibre of color `t` lies in `[0, K)`. -/
private lemma cy_lo_add_le (a : Color → ℕ) (t : Color) : cy_lo a t + a t ≤ cy_K a := by
  unfold cy_K
  obtain ⟨h1, h0, h2⟩ := cy_lo_vals a
  rcases cy_color_cases t with rfl | rfl | rfl
  · rw [h0]; omega
  · rw [h1]; omega
  · rw [h2]

/-- The weld permutations stay in `[0, K)`. -/
private lemma cy_p_lt (a : Color → ℕ) (h0 : 1 ≤ a 0) (α : Color) (i : ℕ) (hi : i < cy_K a) :
    cy_p a α i < cy_K a := by
  have hK : a 1 + a 0 ≤ cy_K a := by unfold cy_K; omega
  rcases cy_color_cases α with rfl | rfl | rfl
  · rw [cy_p_zero]; exact hi
  · rw [cy_p_one]; (repeat' split) <;> omega
  · rw [cy_p_two]; (repeat' split) <;> omega

/-- The weld permutation of color `α` preserves the indices of color `≠ α`. -/
private lemma cy_tau_p (a : Color → ℕ) (h0 : 1 ≤ a 0) (α : Color) (i : ℕ) (hi : i < cy_K a)
    (hα : cy_tau a i ≠ α) : cy_tau a (cy_p a α i) ≠ α := by
  have hK : a 1 + a 0 ≤ cy_K a := by unfold cy_K; omega
  rcases cy_color_cases α with rfl | rfl | rfl
  · rw [cy_p_zero]; exact hα
  · rw [cy_tau_ne_one] at hα ⊢; rw [cy_p_one]; (repeat' split) <;> omega
  · rw [cy_tau_ne_two] at hα ⊢; rw [cy_p_two]; (repeat' split) <;> omega

/-- The weld permutation of color `α` is injective on the indices of color `≠ α`. -/
private lemma cy_p_inj (a : Color → ℕ) (α : Color) (i j : ℕ) (hi : i < cy_K a)
    (hj : j < cy_K a) (hαi : cy_tau a i ≠ α) (hαj : cy_tau a j ≠ α)
    (h : cy_p a α i = cy_p a α j) : i = j := by
  rcases cy_color_cases α with rfl | rfl | rfl
  · rwa [cy_p_zero, cy_p_zero] at h
  · rw [cy_tau_ne_one] at hαi hαj; rw [cy_p_one, cy_p_one] at h; (repeat' split at h) <;> omega
  · rw [cy_tau_ne_two] at hαi hαj; rw [cy_p_two, cy_p_two] at h; (repeat' split at h) <;> omega

/-- `cy_pi` inverts `cy_p a 2`. -/
private lemma cy_pi_p_two (a : Color → ℕ) (i : ℕ) : cy_pi a (cy_p a 2 i) = i := by
  rw [cy_p_two]; unfold cy_pi; (repeat' split) <;> omega

/-- An even step of the cycle: the leaf of index `cy_pi a j` is welded to the `T₂` leaf of
index `j`. -/
private lemma cy_step_even (a : Color → ℕ) (h0 : 1 ≤ a 0) (j : ℕ) (hj : j < cy_K a) :
    ∃ α, cy_tau a (cy_pi a j) ≠ α ∧ cy_pi a j < cy_K a ∧ cy_p a α (cy_pi a j) = j := by
  have hK : a 1 + a 0 ≤ cy_K a := by unfold cy_K; omega
  by_cases hj2 : j < a 1 + a 0
  · refine ⟨2, ?_, ?_, ?_⟩
    · rw [cy_tau_ne_two]; unfold cy_pi; (repeat' split) <;> omega
    · unfold cy_pi; (repeat' split) <;> omega
    · rw [cy_p_two]; unfold cy_pi; (repeat' split) <;> omega
  · have hpi : cy_pi a j = j := by unfold cy_pi; (repeat' split) <;> omega
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [hpi, cy_tau_ne_zero]; omega
    · rw [hpi]; exact hj
    · rw [hpi, cy_p_zero]

/-- An odd step of the cycle: the leaf of index `cy_pi a (j + 1)` is welded to the `T₂` leaf of
index `j`. -/
private lemma cy_step_odd (a : Color → ℕ) (j : ℕ) (hj : j + 1 < cy_K a) :
    ∃ α, cy_tau a (cy_pi a (j + 1)) ≠ α ∧ cy_pi a (j + 1) < cy_K a ∧
      cy_p a α (cy_pi a (j + 1)) = j := by
  by_cases hj1 : j + 1 ≤ a 1
  · have hpi : cy_pi a (j + 1) = j := by unfold cy_pi; (repeat' split) <;> omega
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [hpi, cy_tau_ne_zero]; omega
    · rw [hpi]; omega
    · rw [hpi, cy_p_zero]
  · have hpi : cy_pi a (j + 1) = j + 1 := by unfold cy_pi; (repeat' split) <;> omega
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [hpi, cy_tau_ne_one]; omega
    · rw [hpi]; exact hj
    · rw [hpi, cy_p_one]; (repeat' split) <;> omega

/-! ### Layer 2: the `T₁` leaves, sorted by parent color -/

/-- The leaves of `T₁`. -/
private abbrev cy_L (n : ℕ) : Type := {v : SVert n // v.InT1 ∧ v.IsLeaf}

/-- The number of `T₁` leaves of parent color `t`. -/
private def cy_a (n : ℕ) (t : Color) : ℕ :=
  Fintype.card {v : cy_L n // v.1.parentColor = t}

/-- The indices of color `t` form an interval of length `a t`. -/
private def cy_eK (a : Color → ℕ) (t : Color) :
    {i : Fin (cy_K a) // cy_tau a i = t} ≃ Fin (a t) where
  toFun x := ⟨x.1 - cy_lo a t, by
    have := (cy_tau_eq_iff a t x.1 x.1.2).1 x.2; omega⟩
  invFun k := ⟨⟨cy_lo a t + k, by have := cy_lo_add_le a t; omega⟩,
    (cy_tau_eq_iff a t (cy_lo a t + k) (by have := cy_lo_add_le a t; omega)).2
      ⟨by omega, by omega⟩⟩
  left_inv x := by
    have := (cy_tau_eq_iff a t x.1 x.1.2).1 x.2
    ext; simp; omega
  right_inv k := by ext; simp

/-- The `T₁` leaves sorted by parent color: index `i` has parent color `cy_tau (cy_a n) i`. -/
private noncomputable def cy_psi (n : ℕ) : Fin (cy_K (cy_a n)) ≃ cy_L n :=
  Equiv.ofFiberEquiv (f := fun i : Fin (cy_K (cy_a n)) => cy_tau (cy_a n) i)
    (g := fun v : cy_L n => v.1.parentColor)
    (fun t => (cy_eK (cy_a n) t).trans (Fintype.equivFin _).symm)

/-- The parent color of the leaf of index `i`. -/
private lemma cy_psi_color (i : Fin (cy_K (cy_a n))) :
    (cy_psi n i).1.parentColor = cy_tau (cy_a n) i :=
  Equiv.ofFiberEquiv_map (g := fun v : cy_L n => v.1.parentColor) _ i

/-- For `n ≥ 2` some `T₁` leaf has parent color `0`. -/
private lemma cy_a_zero_pos (hn : 2 ≤ n) : 1 ≤ cy_a n 0 := by
  have hc := SVert.card_parentColor_depth (n := n) true n (by omega) le_rfl 0
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpos : 0 < (Finset.univ.filter fun v : SVert n =>
      decide v.InT1 = true ∧ v.depth = n ∧ v.parentColor = 0).card := by
    rw [hc]
    simp only [ite_true]
    split_ifs with he
    · omega
    · have h2 : n ≠ 2 := by rintro rfl; exact he (by decide)
      have h8 : 8 ≤ 2 ^ n := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv
  exact Fintype.card_pos_iff.2 ⟨⟨⟨v, hv.1, hv.2.1⟩, hv.2.2⟩⟩

/-- The `T₁` leaf of index `i` (the entrance if `i ≥ K`). -/
private noncomputable def cy_X (n i : ℕ) : SVert n :=
  if h : i < cy_K (cy_a n) then (cy_psi n ⟨i, h⟩).1 else SVert.entrance

/-- `cy_X` below `K`. -/
private lemma cy_X_eq (i : ℕ) (h : i < cy_K (cy_a n)) : cy_X n i = (cy_psi n ⟨i, h⟩).1 := by
  simp [cy_X, h]

/-- The leaf of index `i` is a `T₁` leaf of parent color `cy_tau (cy_a n) i`. -/
private lemma cy_X_spec (i : ℕ) (h : i < cy_K (cy_a n)) :
    (cy_X n i).InT1 ∧ (cy_X n i).IsLeaf ∧ (cy_X n i).parentColor = cy_tau (cy_a n) i := by
  rw [cy_X_eq i h]
  exact ⟨(cy_psi n ⟨i, h⟩).2.1, (cy_psi n ⟨i, h⟩).2.2, cy_psi_color _⟩

/-- The index of a `T₁` leaf. -/
private noncomputable def cy_idx (v : SVert n) (h : v.InT1 ∧ v.IsLeaf) : ℕ :=
  ((cy_psi n).symm ⟨v, h⟩).1

/-- The index of a `T₁` leaf is below `K`. -/
private lemma cy_idx_lt (v : SVert n) (h : v.InT1 ∧ v.IsLeaf) : cy_idx v h < cy_K (cy_a n) :=
  ((cy_psi n).symm ⟨v, h⟩).2

/-- The leaf of the index of `v` is `v`. -/
private lemma cy_X_idx (v : SVert n) (h : v.InT1 ∧ v.IsLeaf) : cy_X n (cy_idx v h) = v := by
  rw [cy_X_eq _ (cy_idx_lt v h)]
  simp [cy_idx]

/-- The index of the leaf of index `i` is `i`. -/
private lemma cy_idx_X (i : ℕ) (hi : i < cy_K (cy_a n)) (h : (cy_X n i).InT1 ∧ (cy_X n i).IsLeaf) :
    cy_idx (cy_X n i) h = i := by
  have he : (⟨cy_X n i, h⟩ : cy_L n) = cy_psi n ⟨i, hi⟩ := Subtype.ext (cy_X_eq i hi)
  simp [cy_idx, he]

/-- `cy_idx` does not depend on the proof. -/
private lemma cy_idx_congr {v w : SVert n} (hvw : v = w) (hv : v.InT1 ∧ v.IsLeaf)
    (hw : w.InT1 ∧ w.IsLeaf) : cy_idx v hv = cy_idx w hw := by
  subst hvw; rfl

/-- `cy_X` is injective below `K`. -/
private lemma cy_X_inj (i j : ℕ) (hi : i < cy_K (cy_a n)) (hj : j < cy_K (cy_a n))
    (h : cy_X n i = cy_X n j) : i = j := by
  have hi' := cy_X_spec i hi
  have hj' := cy_X_spec j hj
  rw [← cy_idx_X i hi ⟨hi'.1, hi'.2.1⟩, ← cy_idx_X j hj ⟨hj'.1, hj'.2.1⟩]
  exact cy_idx_congr h _ _

/-- The parent color of a `T₁` leaf is the color of its index. -/
private lemma cy_tau_idx (v : SVert n) (h : v.InT1 ∧ v.IsLeaf) :
    cy_tau (cy_a n) (cy_idx v h) = v.parentColor := by
  rw [← (cy_X_spec _ (cy_idx_lt v h)).2.2, cy_X_idx]

/-! ### Layer 3: the weld permutations -/

/-- Membership in a weld class. -/
private lemma cy_mem_weld (v : SVert n) (α : Color) :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- A member of a weld class is a `T₁` leaf. -/
private lemma cy_memL {α : Color} (v : Edges n ℓ (.inr α)) : v.1.InT1 ∧ v.1.IsLeaf :=
  ⟨((cy_mem_weld v.1 α).1 v.2).1, ((cy_mem_weld v.1 α).1 v.2).2.1⟩

/-- The leaf of index `cy_p α i` lies in the weld class `α` if the index `i` has color `≠ α`. -/
private lemma cy_X_p_mem (hn : 2 ≤ n) (α : Color) (i : ℕ) (hi : i < cy_K (cy_a n))
    (hα : cy_tau (cy_a n) i ≠ α) : cy_X n (cy_p (cy_a n) α i) ∈ edgeSet n ℓ (.inr α) := by
  have hp := cy_p_lt (cy_a n) (cy_a_zero_pos hn) α i hi
  obtain ⟨h1, h2, h3⟩ := cy_X_spec _ hp
  refine (cy_mem_weld _ α).2 ⟨h1, h2, ?_⟩
  rw [h3]
  exact cy_tau_p (cy_a n) (cy_a_zero_pos hn) α i hi hα

/-- The weld permutation of color `α`, as a function: in index coordinates it is `cy_p α`. -/
private noncomputable def cy_sigmaFun (hn : 2 ≤ n) (α : Color) (v : Edges n ℓ (.inr α)) :
    Edges n ℓ (.inr α) :=
  ⟨cy_X n (cy_p (cy_a n) α (cy_idx v.1 (cy_memL v))),
    cy_X_p_mem hn α _ (cy_idx_lt _ _) (by rw [cy_tau_idx]; exact ((cy_mem_weld v.1 α).1 v.2).2.2)⟩

/-- `cy_sigmaFun` is injective. -/
private lemma cy_sigmaFun_inj (hn : 2 ≤ n) (α : Color) :
    Function.Injective (cy_sigmaFun (ℓ := ℓ) hn α) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [cy_sigmaFun] at h'
  have hv := cy_idx_lt v.1 (cy_memL v)
  have hw := cy_idx_lt w.1 (cy_memL w)
  have hαv : cy_tau (cy_a n) (cy_idx v.1 (cy_memL v)) ≠ α := by
    rw [cy_tau_idx]; exact ((cy_mem_weld v.1 α).1 v.2).2.2
  have hαw : cy_tau (cy_a n) (cy_idx w.1 (cy_memL w)) ≠ α := by
    rw [cy_tau_idx]; exact ((cy_mem_weld w.1 α).1 w.2).2.2
  have hpv := cy_p_lt (cy_a n) (cy_a_zero_pos hn) α _ hv
  have hpw := cy_p_lt (cy_a n) (cy_a_zero_pos hn) α _ hw
  have hidx := cy_p_inj (cy_a n) α _ _ hv hw hαv hαw (cy_X_inj _ _ hpv hpw h')
  apply Subtype.ext
  rw [← cy_X_idx v.1 (cy_memL v), ← cy_X_idx w.1 (cy_memL w), hidx]

/-- The weld permutation of color `α`. -/
private noncomputable def cy_sigma (hn : 2 ≤ n) (α : Color) : Equiv.Perm (Edges n ℓ (.inr α)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (cy_sigmaFun_inj hn α))

/-- The edge permutation: the identity on the tree classes, `cy_sigma` on the weld classes. -/
private noncomputable def cy_sigmaE (hn : 2 ≤ n) : EdgePerm n ℓ
  | .inl _ => 1
  | .inr α => cy_sigma hn α

/-- The weld of color `α` sends the leaf of index `i` to the leaf of index `cy_p α i`. -/
private lemma cy_permApply (hn : 2 ≤ n) (α : Color) (i : ℕ) (hi : i < cy_K (cy_a n))
    (hα : cy_tau (cy_a n) i ≠ α) :
    permApply (cy_sigmaE (ℓ := ℓ) hn) (.inr α) (cy_X n i) = cy_X n (cy_p (cy_a n) α i) := by
  obtain ⟨h1, h2, h3⟩ := cy_X_spec i hi
  have hmem : cy_X n i ∈ edgeSet n ℓ (.inr α) := (cy_mem_weld _ α).2 ⟨h1, h2, h3 ▸ hα⟩
  simp only [permApply, hmem, dite_true]
  simp only [cy_sigmaE, cy_sigma, Equiv.ofBijective_apply, cy_sigmaFun]
  rw [cy_idx_X i hi]

/-! ### Layer 4: the cycle and reachability -/

/-- The value of `swapSide`. -/
private lemma cy_swapSide_val (v : SVert n) :
    (v.swapSide : ℕ) = if (v : ℕ) < treeSize n then v + treeSize n else v - treeSize n := by
  by_cases h : v.InT1
  · have h' : (v : ℕ) < treeSize n := h
    simp [SVert.swapSide, h, h']
  · have h' : ¬ (v : ℕ) < treeSize n := h
    simp [SVert.swapSide, h, h']

/-- `swapSide` flips the side. -/
private lemma cy_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  unfold SVert.InT1
  rw [cy_swapSide_val]
  split_ifs <;> omega

/-- `swapSide` is an involution. -/
private lemma cy_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v := by
  have := v.2
  apply Fin.ext
  rw [cy_swapSide_val, cy_swapSide_val]
  split_ifs <;> omega

/-- `swapSide` preserves the heap index. -/
private lemma cy_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  have h2 := cy_swapSide_InT1 v
  unfold SVert.loc
  by_cases h : v.InT1
  · have h' : ¬ v.swapSide.InT1 := fun h' => h2.1 h' h
    simp only [h, h', ite_true, ite_false]
    unfold SVert.InT1 at h
    rw [cy_swapSide_val]
    simp only [h, ite_true]
    omega
  · have h' : v.swapSide.InT1 := h2.2 h
    simp only [h, h', ite_true, ite_false]
    unfold SVert.InT1 at h
    rw [cy_swapSide_val]
    simp only [h, ite_false]

/-- `swapSide` preserves the leaves. -/
private lemma cy_swapSide_isLeaf (v : SVert n) : v.swapSide.IsLeaf ↔ v.IsLeaf := by
  unfold SVert.IsLeaf SVert.depth
  rw [cy_swapSide_loc]

/-- The weld joins the leaf of index `i` to the `T₂` leaf of index `cy_p α i`. -/
private lemma cy_adj (hn : 2 ≤ n) (α : Color) (i : ℕ) (hi : i < cy_K (cy_a n))
    (hα : cy_tau (cy_a n) i ≠ α) :
    (weldGraph (cy_sigmaE (ℓ := ℓ) hn)).Adj (cy_X n i) (cy_X n (cy_p (cy_a n) α i)).swapSide := by
  obtain ⟨h1, h2, h3⟩ := cy_X_spec i hi
  have hp := cy_p_lt _ (cy_a_zero_pos hn) α i hi
  have h1' := (cy_X_spec _ hp).1
  rw [weldGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨h1, h2, α, ?_, ?_⟩⟩
  · intro h
    exact (cy_swapSide_InT1 _).1 (h ▸ h1) h1'
  · rw [h3]; exact Ne.symm hα
  · rw [cy_permApply hn α i hi hα]

/-- The cycle: position `2j` holds the `T₁` leaf of index `cy_pi j` and position `2j + 1` the
`T₂` leaf of index `j`. -/
private noncomputable def cy_Z (n q : ℕ) : SVert n :=
  if q % 2 = 0 then cy_X n (cy_pi (cy_a n) (q / 2)) else (cy_X n (q / 2)).swapSide

/-- The even positions of the cycle. -/
private lemma cy_Z_even (j : ℕ) : cy_Z n (2 * j) = cy_X n (cy_pi (cy_a n) j) := by
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [cy_Z, h1, h2, ite_true]

/-- The odd positions of the cycle. -/
private lemma cy_Z_odd (j : ℕ) : cy_Z n (2 * j + 1) = (cy_X n j).swapSide := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [cy_Z, h1, h2]
  rfl

/-- Consecutive positions of the cycle are welded. -/
private lemma cy_Z_adj (hn : 2 ≤ n) (q : ℕ) (hq : q + 1 < 2 * cy_K (cy_a n)) :
    (weldGraph (cy_sigmaE (ℓ := ℓ) hn)).Adj (cy_Z n q) (cy_Z n (q + 1)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' q
  · obtain ⟨α, hα, hlt, hp⟩ := cy_step_even (cy_a n) (cy_a_zero_pos hn) j (by omega)
    have h := cy_adj (ℓ := ℓ) hn α _ hlt hα
    rw [hp] at h
    rw [cy_Z_even, cy_Z_odd]
    exact h
  · obtain ⟨α, hα, hlt, hp⟩ := cy_step_odd (cy_a n) j (by omega)
    have h := cy_adj (ℓ := ℓ) hn α _ hlt hα
    rw [hp] at h
    rw [cy_Z_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, cy_Z_even]
    exact h.symm

/-- Every position of the cycle is reachable from position `0`. -/
private lemma cy_reach (hn : 2 ≤ n) (q : ℕ) (hq : q < 2 * cy_K (cy_a n)) :
    (weldGraph (cy_sigmaE (ℓ := ℓ) hn)).Reachable (cy_Z n 0) (cy_Z n q) := by
  induction q with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ q ih => exact (ih (by omega)).trans (cy_Z_adj hn q hq).reachable

/-- Every leaf lies on the cycle. -/
private lemma cy_Z_surj (hn : 2 ≤ n) (v : SVert n) (hv : v.IsLeaf) :
    ∃ q < 2 * cy_K (cy_a n), cy_Z n q = v := by
  by_cases h1 : v.InT1
  · have hi := cy_idx_lt v ⟨h1, hv⟩
    refine ⟨2 * cy_p (cy_a n) 2 (cy_idx v ⟨h1, hv⟩), ?_, ?_⟩
    · have := cy_p_lt (cy_a n) (cy_a_zero_pos hn) 2 _ hi
      omega
    · rw [cy_Z_even, cy_pi_p_two, cy_X_idx]
  · have h1' : v.swapSide.InT1 := (cy_swapSide_InT1 v).2 h1
    have hv' : v.swapSide.IsLeaf := (cy_swapSide_isLeaf v).2 hv
    have hi := cy_idx_lt v.swapSide ⟨h1', hv'⟩
    refine ⟨2 * cy_idx v.swapSide ⟨h1', hv'⟩ + 1, by omega, ?_⟩
    rw [cy_Z_odd, cy_X_idx, cy_swapSide_swapSide]

/-- The weld of `cy_sigmaE` is a single cycle. -/
private lemma cy_isSingleCycle (hn : 2 ≤ n) : IsSingleCycle (cy_sigmaE (ℓ := ℓ) hn) := by
  intro u v hu hv
  obtain ⟨q, hq, rfl⟩ := cy_Z_surj hn u hu
  obtain ⟨q', hq', rfl⟩ := cy_Z_surj hn v hv
  exact (cy_reach hn q hq).symm.trans (cy_reach hn q' hq')

/-! ### Layer 5: the probability -/

/-- The explicit single-cycle weld `cy_sigmaE` has positive probability under `D_prod` (proof of
`probOf_isSingleCycle_pos`). -/
private theorem cy_probOf_isSingleCycle_pos (hn : 2 ≤ n) :
    0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) := by
  unfold Dprod FinDist.probOf
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨(⟨1, rfl⟩, cy_sigmaE hn), Finset.mem_univ _, ?_⟩
  · split_ifs
    · rw [FinDist.uniform_mass]; positivity
    · exact le_rfl
  · simp only [cy_isSingleCycle hn, ite_true, FinDist.uniform_mass]
    positivity

/-- **The single-cycle event has positive probability**: some edge permutation welds the leaves
into one cycle. -/
theorem probOf_isSingleCycle_pos (hn : 2 ≤ n) :
    0 < (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) := by
  exact cy_probOf_isSingleCycle_pos hn

/-! ### `D_sing` is uniform on the single-cycle inputs -/

/-- `D_sing` is uniform on the single-cycle inputs (proof of `Dsing_mass`). -/
private theorem vi_Dsing_mass (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Dsing n ℓ).mass σ =
      if IsSingleCycle σ.2 then
        1 / ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
      else 0 := by
  have hp := probOf_isSingleCycle_pos (ℓ := ℓ) hn
  unfold Dsing
  simp only [hp, dite_true, FinDist.condOn_mass]
  have hprob : (Dprod n ℓ).probOf (fun σ : WTInput n ℓ => IsSingleCycle σ.2) =
      ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ) /
        (Fintype.card (WTInput n ℓ) : ℝ) := by
    unfold FinDist.probOf Dprod
    simp only [FinDist.uniform_mass]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  split_ifs with hs
  · rw [hprob]
    unfold Dprod
    rw [FinDist.uniform_mass]
    have hc : (0 : ℝ) < (Fintype.card (WTInput n ℓ) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hS : (0 : ℝ) <
        ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨σ, by simpa using hs⟩
    field_simp
  · rfl

/-- **`D_sing` is uniform on the single-cycle inputs.** -/
theorem Dsing_mass (hn : 2 ≤ n) (σ : WTInput n ℓ) :
    (Dsing n ℓ).mass σ =
      if IsSingleCycle σ.2 then
        1 / ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
      else 0 := by
  exact vi_Dsing_mass hn σ

/-- The number of edge colors at a vertex of column `c` leading to column `c + 1`. -/
def upDeg (n c : ℕ) : ℕ := if c ≤ n then 2 else if c ≤ 2 * n then 1 else 0

/-- The number of edge colors at a vertex of column `c` leading to column `c − 1`. -/
def downDeg (n c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ n then 1 else 2

/-- **A labelled welded trees graph of height `n`** with entrance `entr` and exit `ext`, given by
its neighbor function `F` on labels (an absent edge is a fixed point). -/
def IsWeldedTrees (n : ℕ) (F : Label n → Color → Label n) (entr ext : Label n) : Prop :=
  (∀ l α, F (F l α) α = l) ∧
  ∃ col : Label n → Option ℕ,
    (∀ l, col l = some 0 ↔ l = entr) ∧
    (∀ l, col l = some (2 * n + 1) ↔ l = ext) ∧
    (∀ l c, col l = some c → c ≤ 2 * n + 1) ∧
    (∀ l α, col l = none → F l α = l) ∧
    (∀ l c α, col l = some c → F l α ≠ l →
      col (F l α) = some (c + 1) ∨ ∃ c', col (F l α) = some c' ∧ c' + 1 = c) ∧
    (∀ l c, col l = some c →
      (Finset.univ.filter fun α => F l α ≠ l ∧ col (F l α) = some (c + 1)).card = upDeg n c ∧
      (Finset.univ.filter fun α => F l α ≠ l ∧
        ∃ c', col (F l α) = some c' ∧ c' + 1 = c).card = downDeg n c) ∧
    (∀ l l', (col l = some n ∨ col l = some (n + 1)) → (col l' = some n ∨ col l' = some (n + 1)) →
      (SimpleGraph.fromRel fun a b =>
        col a = some n ∧ col b = some (n + 1) ∧ ∃ α, F a α = b).Reachable l l')

/-! ### Structure of the trees -/

/-- `treeSize n + 1 = 2 * 2 ^ n`. -/
private theorem vi_treeSize_succ (n : ℕ) : treeSize n + 1 = 2 * 2 ^ n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold treeSize
  rw [pow_succ]
  omega

/-- The heap index is below `treeSize n`. -/
private theorem vi_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  unfold SVert.loc
  by_cases h : v.InT1
  · simp only [h, ite_true]
    exact h
  · simp only [h, ite_false]
    unfold SVert.InT1 at h
    omega

/-- Every vertex has depth at most `n`. -/
private theorem vi_depth_le (v : SVert n) : v.depth ≤ n := by
  have h1 := vi_loc_lt v
  have h2 := vi_treeSize_succ n
  have : v.loc + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) this
  unfold SVert.depth
  omega

/-- A root is a vertex of depth `0`. -/
private theorem vi_isRoot_iff (v : SVert n) : v.IsRoot ↔ v.depth = 0 := by
  unfold SVert.IsRoot SVert.depth
  rw [Nat.log_eq_zero_iff]
  omega

/-- The column in terms of the side and the depth. -/
private theorem vi_col_spec (v : SVert n) :
    (v.InT1 ∧ v.col = v.depth) ∨ (¬ v.InT1 ∧ v.col = 2 * n + 1 - v.depth) := by
  unfold SVert.col
  by_cases h : v.InT1 <;> simp [h]

/-- `atLoc` stays in the tree of `v` and has the requested heap index. -/
private theorem vi_atLoc {v : SVert n} {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  unfold SVert.atLoc
  by_cases h : v.InT1
  · simp only [hu, h, dite_true, ite_true]
    unfold SVert.loc SVert.InT1
    simp [hu]
  · simp only [hu, h, dite_true, ite_false]
    unfold SVert.loc SVert.InT1
    simp

/-- The parent is in the same tree, one level up. -/
private theorem vi_parent {v p : SVert n} (h : v.parent? = some p) :
    (p.InT1 ↔ v.InT1) ∧ p.depth + 1 = v.depth := by
  unfold SVert.parent? at h
  by_cases h0 : v.loc = 0
  · simp [h0] at h
  · simp only [h0, ite_false, Option.some.injEq] at h
    subst h
    have hl := vi_loc_lt v
    obtain ⟨h1, h2⟩ := vi_atLoc (v := v) (u := (v.loc - 1) / 2) (by omega)
    refine ⟨h1, ?_⟩
    unfold SVert.depth
    rw [h2]
    have e : (v.loc - 1) / 2 + 1 = (v.loc + 1) / 2 := by omega
    rw [e, Nat.log_div_base]
    have := Nat.log_pos (b := 2) (n := v.loc + 1) (by norm_num) (by omega)
    omega

/-- A child of a non-leaf is in the same tree, one level down. -/
private theorem vi_child {v : SVert n} (hv : v.depth < n) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).depth = v.depth + 1 := by
  have hlt : v.loc + 1 < 2 ^ n := Nat.lt_pow_of_log_lt (by norm_num) hv
  have hT := vi_treeSize_succ n
  have hu : 2 * v.loc + 1 + (if r then 1 else 0) < treeSize n := by
    split <;> omega
  obtain ⟨h1, h2⟩ := vi_atLoc (v := v) hu
  unfold SVert.child
  refine ⟨h1, ?_⟩
  unfold SVert.depth
  rw [h2]
  have e : (2 * v.loc + 1 + (if r then 1 else 0) + 1) / 2 = v.loc + 1 := by split <;> omega
  have h3 := Nat.log_div_base 2 (2 * v.loc + 1 + (if r then 1 else 0) + 1)
  rw [e] at h3
  have := Nat.log_pos (b := 2) (n := 2 * v.loc + 1 + (if r then 1 else 0) + 1) (by norm_num)
    (by omega)
  omega

/-- `swapSide` changes the tree and keeps the heap index. -/
private theorem vi_swapSide (v : SVert n) :
    (v.swapSide.InT1 ↔ ¬ v.InT1) ∧ v.swapSide.loc = v.loc := by
  have := v.2
  unfold SVert.swapSide
  by_cases h : v.InT1
  · simp only [h, dite_true, not_true_eq_false, iff_false]
    unfold SVert.loc SVert.InT1 at *
    simp [h]
  · simp only [h, dite_false, not_false_eq_true, iff_true]
    unfold SVert.loc SVert.InT1 at *
    have : (v : ℕ) - treeSize n < treeSize n := by omega
    simp [h, this]

/-- The column of the entrance is `0`, and only the entrance has column `0`. -/
private theorem vi_col_eq_zero (s : SVert n) : s.col = 0 ↔ s = SVert.entrance := by
  constructor
  · intro h
    have hd := vi_depth_le s
    rcases vi_col_spec s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr : s.IsRoot := (vi_isRoot_iff s).2 (by omega)
      unfold SVert.IsRoot SVert.loc at hr
      simp only [h1, ite_true] at hr
      exact Fin.ext hr
    · omega
  · rintro rfl
    have hT := one_le_treeSize n
    simp [SVert.col, SVert.depth, SVert.loc, SVert.InT1, SVert.entrance]
    omega

/-- The column of the exit is `2n + 1`, and only the exit has column `2n + 1`. -/
private theorem vi_col_eq_top (s : SVert n) : s.col = 2 * n + 1 ↔ s = SVert.exit := by
  constructor
  · intro h
    have hd := vi_depth_le s
    rcases vi_col_spec s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have hr : s.IsRoot := (vi_isRoot_iff s).2 (by omega)
      unfold SVert.IsRoot SVert.loc at hr
      simp only [h1, ite_false] at hr
      unfold SVert.InT1 at h1
      exact Fin.ext (by unfold SVert.exit; simp only; omega)
  · rintro rfl
    simp [SVert.col, SVert.depth, SVert.loc, SVert.InT1, SVert.exit]

/-- The column of a vertex of `T₁` is its depth. -/
private theorem vi_col_T1 {v : SVert n} (h : v.InT1) : v.col = v.depth := by
  unfold SVert.col
  simp [h]

/-- The column of a vertex of `T₂` is `2n + 1` minus its depth. -/
private theorem vi_col_T2 {v : SVert n} (h : ¬ v.InT1) : v.col = 2 * n + 1 - v.depth := by
  unfold SVert.col
  simp [h]

/-- `T₁` is the set of columns `≤ n`. -/
private theorem vi_InT1_iff (v : SVert n) : v.InT1 ↔ v.col ≤ n := by
  have := vi_depth_le v
  by_cases h : v.InT1
  · simp only [h, vi_col_T1 h, true_iff]
    omega
  · simp only [h, vi_col_T2 h, false_iff]
    omega

/-- The column of the parent. -/
private theorem vi_parent_col {w p : SVert n} (h : w.parent? = some p) :
    if w.InT1 then p.col + 1 = w.col else p.col = w.col + 1 := by
  obtain ⟨hi, hd⟩ := vi_parent h
  have := vi_depth_le w
  by_cases hw : w.InT1
  · simp only [hw, ite_true, vi_col_T1 hw, vi_col_T1 (hi.2 hw)]
    omega
  · have hp : ¬ p.InT1 := fun hp => hw (hi.1 hp)
    simp only [hw, ite_false, vi_col_T2 hw, vi_col_T2 hp]
    omega

/-- The column of a child. -/
private theorem vi_child_col {v : SVert n} (hv : v.depth < n) (r : Bool) :
    if v.InT1 then (v.child r).col = v.col + 1 else (v.child r).col + 1 = v.col := by
  obtain ⟨hi, hd⟩ := vi_child hv r
  by_cases h : v.InT1
  · simp only [h, ite_true, vi_col_T1 h, vi_col_T1 (hi.2 h)]
    omega
  · have hc : ¬ (v.child r).InT1 := fun hc => h (hi.1 hc)
    simp only [h, ite_false, vi_col_T2 h, vi_col_T2 hc]
    omega

/-! ### The edge classes and the neighbor function -/

/-- `σ_b` maps `E_b` to itself. -/
private theorem vi_permApply_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b v ∈ edgeSet n ℓ b := by
  unfold permApply
  simp only [h, dite_true]
  exact (σe b ⟨v, h⟩).2

/-- `σ_b⁻¹` maps `E_b` to itself. -/
private theorem vi_permApplyInv_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b v ∈ edgeSet n ℓ b := by
  unfold permApplyInv
  simp only [h, dite_true]
  exact ((σe b).symm ⟨v, h⟩).2

/-- The class of a tail contains it, and its members are non-roots of the same column. -/
private theorem vi_tailClass_mem {v : SVert n} {b : EdgeClass ℓ} (h : tailClass n ℓ v = some b) :
    v ∈ edgeSet n ℓ b ∧ ∀ w ∈ edgeSet n ℓ b, ¬ w.IsRoot ∧ w.col = v.col := by
  unfold tailClass at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨hc.1, by omega, trivial⟩, fun w hw => ⟨hw.1, by omega⟩⟩

/-- Membership in a weld class. -/
private theorem vi_mem_weld {v : SVert n} {α : Color} :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- `swapSide` keeps the depth. -/
private theorem vi_depth_swapSide (v : SVert n) : v.swapSide.depth = v.depth := by
  unfold SVert.depth
  rw [(vi_swapSide v).2]

/-- `swapSide` keeps the parent color. -/
private theorem vi_parentColor_swapSide (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  unfold SVert.parentColor
  rw [(vi_swapSide v).2]

/-- At a root, the missing color `0` is a fixed point. -/
private theorem vi_nbSV_root (σe : EdgePerm n ℓ) {s : SVert n} {α : Color}
    (hα : α = s.parentColor) (hr : s.IsRoot) : nbSV σe s α = s := by
  have hp : s.parent? = none := by
    unfold SVert.parent?
    unfold SVert.IsRoot at hr
    simp [hr]
  unfold nbSV
  simp only [hα, ite_true, hp]

/-- The parent edge leads to the parent of a vertex of the same column. -/
private theorem vi_nbSV_parent (σe : EdgePerm n ℓ) {s : SVert n} {α : Color}
    (hα : α = s.parentColor) (hr : ¬ s.IsRoot) :
    ∃ w : SVert n, w.col = s.col ∧ w.parent? = some (nbSV σe s α) := by
  unfold nbSV
  simp only [hα, ite_true]
  split
  · next hp =>
    unfold SVert.parent? at hp
    unfold SVert.IsRoot at hr
    simp [hr] at hp
  · next p hp =>
    split
    · exact ⟨s, rfl, hp⟩
    · next b hb =>
      obtain ⟨hmem, hall⟩ := vi_tailClass_mem hb
      obtain ⟨hwr, hwc⟩ := hall _ (vi_permApply_mem σe hmem)
      have hp' : (permApply σe b s).parent? =
          some ((permApply σe b s).atLoc (((permApply σe b s).loc - 1) / 2)) := by
        unfold SVert.parent?
        unfold SVert.IsRoot at hwr
        simp [hwr]
      refine ⟨permApply σe b s, hwc, ?_⟩
      rw [hp']
      rfl

/-- A child edge leads to a vertex of the column of a child. -/
private theorem vi_nbSV_child (σe : EdgePerm n ℓ) {s : SVert n} {α : Color}
    (hα : α ≠ s.parentColor) (hl : ¬ s.IsLeaf) :
    ∃ r : Bool, (nbSV σe s α).col = (s.child r).col := by
  refine ⟨decide (α = s.parentColor + 2), ?_⟩
  unfold nbSV
  simp only [hα, ite_false, hl]
  split
  · rfl
  · next b hb =>
    obtain ⟨hmem, hall⟩ := vi_tailClass_mem hb
    exact (hall _ (vi_permApplyInv_mem σe hmem)).2

/-- A weld edge from `T₁` leads to a leaf of `T₂`. -/
private theorem vi_nbSV_weld1 (σe : EdgePerm n ℓ) {s : SVert n} {α : Color}
    (hα : α ≠ s.parentColor) (hl : s.IsLeaf) (h1 : s.InT1) :
    nbSV σe s α = (permApply σe (.inr α) s).swapSide ∧
      ¬ (nbSV σe s α).InT1 ∧ (nbSV σe s α).IsLeaf := by
  have e : nbSV σe s α = (permApply σe (.inr α) s).swapSide := by
    unfold nbSV
    simp only [hα, ite_false, hl, h1, ite_true]
  have hm := vi_permApply_mem σe (vi_mem_weld.2 ⟨h1, hl, Ne.symm hα⟩)
  rw [vi_mem_weld] at hm
  refine ⟨e, ?_, ?_⟩
  · rw [e, (vi_swapSide _).1]
    exact not_not.2 hm.1
  · rw [e]
    unfold SVert.IsLeaf
    rw [vi_depth_swapSide]
    exact hm.2.1

/-- A weld edge from `T₂` leads to a leaf of `T₁`. -/
private theorem vi_nbSV_weld2 (σe : EdgePerm n ℓ) {s : SVert n} {α : Color}
    (hα : α ≠ s.parentColor) (hl : s.IsLeaf) (h1 : ¬ s.InT1) :
    (nbSV σe s α).InT1 ∧ (nbSV σe s α).IsLeaf := by
  have e : nbSV σe s α = permApplyInv σe (.inr α) s.swapSide := by
    unfold nbSV
    simp only [hα, ite_false, hl, h1, ite_true]
  have hs : s.swapSide ∈ edgeSet n ℓ (.inr α) := by
    rw [vi_mem_weld, (vi_swapSide s).1]
    refine ⟨h1, ?_, ?_⟩
    · unfold SVert.IsLeaf
      rw [vi_depth_swapSide]
      exact hl
    · rw [vi_parentColor_swapSide]
      exact Ne.symm hα
  have hm := vi_permApplyInv_mem σe hs
  rw [vi_mem_weld, ← e] at hm
  exact ⟨hm.1, hm.2.1⟩

/-- The moves to the next column: child and weld edges in `T₁`, parent edges in `T₂`. -/
private theorem vi_nbSV_up (σe : EdgePerm n ℓ) (s : SVert n) (α : Color)
    (h : if s.InT1 then α ≠ s.parentColor else α = s.parentColor ∧ ¬ s.IsRoot) :
    (nbSV σe s α).col = s.col + 1 := by
  by_cases h1 : s.InT1
  · simp only [h1, ite_true] at h
    by_cases hl : s.IsLeaf
    · obtain ⟨-, h2, h3⟩ := vi_nbSV_weld1 σe h hl h1
      unfold SVert.IsLeaf at hl h3
      rw [vi_col_T1 h1, vi_col_T2 h2]
      omega
    · obtain ⟨r, hr⟩ := vi_nbSV_child σe h hl
      have hd := vi_depth_le s
      unfold SVert.IsLeaf at hl
      have := vi_child_col (v := s) (by omega) r
      simp only [h1, ite_true] at this
      omega
  · simp only [h1, ite_false] at h
    obtain ⟨w, hw, hp⟩ := vi_nbSV_parent σe h.1 h.2
    have := vi_parent_col hp
    have hw1 : ¬ w.InT1 := by
      rw [vi_InT1_iff] at h1 ⊢
      omega
    simp only [hw1, ite_false] at this
    omega

/-- The moves to the previous column: parent edges in `T₁`, child and weld edges in `T₂`. -/
private theorem vi_nbSV_down (σe : EdgePerm n ℓ) (s : SVert n) (α : Color)
    (h : if s.InT1 then α = s.parentColor ∧ ¬ s.IsRoot else α ≠ s.parentColor) :
    (nbSV σe s α).col + 1 = s.col := by
  by_cases h1 : s.InT1
  · simp only [h1, ite_true] at h
    obtain ⟨w, hw, hp⟩ := vi_nbSV_parent σe h.1 h.2
    have := vi_parent_col hp
    have hw1 : w.InT1 := by
      rw [vi_InT1_iff] at h1 ⊢
      omega
    simp only [hw1, ite_true] at this
    omega
  · simp only [h1, ite_false] at h
    by_cases hl : s.IsLeaf
    · obtain ⟨h2, h3⟩ := vi_nbSV_weld2 σe h hl h1
      unfold SVert.IsLeaf at hl h3
      rw [vi_col_T2 h1, vi_col_T1 h2]
      omega
    · obtain ⟨r, hr⟩ := vi_nbSV_child σe h hl
      have hd := vi_depth_le s
      unfold SVert.IsLeaf at hl
      have := vi_child_col (v := s) (by omega) r
      simp only [h1, ite_false] at this
      omega

/-- Every color is a fixed point (the color `0` at a root), a move up or a move down. -/
private theorem vi_nbSV_cases (s : SVert n) (α : Color) :
    (α = s.parentColor ∧ s.IsRoot) ∨
      (if s.InT1 then α ≠ s.parentColor else α = s.parentColor ∧ ¬ s.IsRoot) ∨
      (if s.InT1 then α = s.parentColor ∧ ¬ s.IsRoot else α ≠ s.parentColor) := by
  by_cases h1 : s.InT1 <;> simp only [h1, ite_true, ite_false] <;> tauto

/-- A color leads to the next column iff it is a child or weld edge in `T₁` or a parent edge in
`T₂`. -/
private theorem vi_up_iff (σe : EdgePerm n ℓ) (s : SVert n) (α : Color) :
    (nbSV σe s α ≠ s ∧ (nbSV σe s α).col = s.col + 1) ↔
      (if s.InT1 then α ≠ s.parentColor else α = s.parentColor ∧ ¬ s.IsRoot) := by
  constructor
  · rintro ⟨hne, hc⟩
    rcases vi_nbSV_cases s α with ⟨h1, h2⟩ | hup | hdn
    · exact absurd (vi_nbSV_root σe h1 h2) hne
    · exact hup
    · have := vi_nbSV_down σe s α hdn
      omega
  · intro hup
    have hc := vi_nbSV_up σe s α hup
    refine ⟨fun he => ?_, hc⟩
    rw [he] at hc
    omega

/-- A color leads to the previous column iff it is a parent edge in `T₁` or a child or weld edge
in `T₂`. -/
private theorem vi_down_iff (σe : EdgePerm n ℓ) (s : SVert n) (α : Color) :
    (nbSV σe s α ≠ s ∧ (nbSV σe s α).col + 1 = s.col) ↔
      (if s.InT1 then α = s.parentColor ∧ ¬ s.IsRoot else α ≠ s.parentColor) := by
  constructor
  · rintro ⟨hne, hc⟩
    rcases vi_nbSV_cases s α with ⟨h1, h2⟩ | hup | hdn
    · exact absurd (vi_nbSV_root σe h1 h2) hne
    · have := vi_nbSV_up σe s α hup
      omega
    · exact hdn
  · intro hdn
    have hc := vi_nbSV_down σe s α hdn
    refine ⟨fun he => ?_, hc⟩
    rw [he] at hc
    omega

/-- Two colors differ from a given one. -/
private theorem vi_card_ne (χ : Color) :
    (Finset.univ.filter fun α : Color => α ≠ χ).card = 2 := by
  revert χ
  decide

/-- One color equals a given one. -/
private theorem vi_card_eq_and (χ : Color) (P : Prop) [Decidable P] :
    (Finset.univ.filter fun α : Color => α = χ ∧ P).card = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP, Finset.filter_eq']

/-- The degree counts of `nbSV` towards the next and the previous column. -/
private theorem vi_deg (σe : EdgePerm n ℓ) (s : SVert n) :
    (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col = s.col + 1).card =
        upDeg n s.col ∧
      (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col + 1 = s.col).card =
        downDeg n s.col := by
  have hd := vi_depth_le s
  by_cases h1 : s.InT1
  · have e1 : (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col = s.col + 1) =
        Finset.univ.filter fun α => α ≠ s.parentColor := by
      apply Finset.filter_congr
      intro α _
      have := vi_up_iff σe s α
      simp only [h1, ite_true] at this
      exact this
    have e2 : (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col + 1 = s.col) =
        Finset.univ.filter fun α => α = s.parentColor ∧ ¬ s.IsRoot := by
      apply Finset.filter_congr
      intro α _
      have := vi_down_iff σe s α
      simp only [h1, ite_true] at this
      exact this
    rw [e1, e2, vi_card_ne, vi_card_eq_and, vi_col_T1 h1]
    simp only [vi_isRoot_iff]
    unfold upDeg downDeg
    constructor <;> split_ifs <;> omega
  · have e1 : (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col = s.col + 1) =
        Finset.univ.filter fun α => α = s.parentColor ∧ ¬ s.IsRoot := by
      apply Finset.filter_congr
      intro α _
      have := vi_up_iff σe s α
      simp only [h1, ite_false] at this
      exact this
    have e2 : (Finset.univ.filter fun α => nbSV σe s α ≠ s ∧ (nbSV σe s α).col + 1 = s.col) =
        Finset.univ.filter fun α => α ≠ s.parentColor := by
      apply Finset.filter_congr
      intro α _
      have := vi_down_iff σe s α
      simp only [h1, ite_false] at this
      exact this
    rw [e1, e2, vi_card_ne, vi_card_eq_and, vi_col_T2 h1]
    simp only [vi_isRoot_iff]
    unfold upDeg downDeg
    constructor <;> split_ifs <;> omega

/-! ### Labels -/

/-- For `n ≥ 2` every structural index is a label. -/
private theorem vi_lt_label (hn : 2 ≤ n) (s : SVert n) : (s : ℕ) < labelMax n + 1 := by
  have h1 := s.2
  have h2 := vi_treeSize_succ n
  have h3 : 2 ^ (n + 2) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold labelMax
  rw [pow_succ, pow_succ] at h3
  omega

/-- For `n ≥ 2` the label of a structural vertex has its index as value. -/
private theorem vi_svLabel_val (hn : 2 ≤ n) (s : SVert n) : ((svLabel s : Label n) : ℕ) = s :=
  Nat.mod_eq_of_lt (vi_lt_label hn s)

/-- For `n ≥ 2` the label of a structural vertex addresses it. -/
private theorem vi_labelSV?_svLabel (hn : 2 ≤ n) (s : SVert n) :
    labelSV? (svLabel s) = some s := by
  unfold labelSV?
  simp [vi_svLabel_val hn]

/-- A label addressing a structural vertex is its label. -/
private theorem vi_eq_svLabel (hn : 2 ≤ n) {l : Label n} {s : SVert n}
    (h : labelSV? l = some s) : l = svLabel s := by
  unfold labelSV? at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  exact Fin.ext (vi_svLabel_val hn (⟨l, hl⟩ : SVert n)).symm

/-- `nbIdx` on the label of a structural vertex. -/
private theorem vi_nbIdx_svLabel (hn : 2 ≤ n) (σe : EdgePerm n ℓ) (s : SVert n) (α : Color) :
    nbIdx σe (svLabel s) α = svLabel (nbSV σe s α) := by
  unfold nbIdx
  rw [vi_labelSV?_svLabel hn]

/-- `nbIdx` fixes the indices that are not vertices. -/
private theorem vi_nbIdx_none (σe : EdgePerm n ℓ) {l : Label n} (h : labelSV? l = none)
    (α : Color) : nbIdx σe l α = l := by
  unfold nbIdx
  rw [h]

/-- The label of a structural vertex under `σ_label`. -/
private def vi_f (σ : WTInput n ℓ) (s : SVert n) : Label n := σ.1.1 (svLabel s)

/-- The column function on labels. -/
private def vi_col (σ : WTInput n ℓ) (l : Label n) : Option ℕ :=
  (labelSV? (σ.1.1.symm l)).map SVert.col

/-- The column of the label of a vertex. -/
private theorem vi_col_f (hn : 2 ≤ n) (σ : WTInput n ℓ) (s : SVert n) :
    vi_col σ (vi_f σ s) = some s.col := by
  unfold vi_col vi_f
  rw [Equiv.symm_apply_apply, vi_labelSV?_svLabel hn]
  rfl

/-- The oracle on the label of a vertex. -/
private theorem vi_nbLabel_f (hn : 2 ≤ n) (σ : WTInput n ℓ) (s : SVert n) (α : Color) :
    nbLabel σ (vi_f σ s) α = vi_f σ (nbSV σ.2 s α) := by
  unfold nbLabel vi_f
  rw [Equiv.symm_apply_apply, vi_nbIdx_svLabel hn]

/-- Labels of vertices are distinct. -/
private theorem vi_f_inj (hn : 2 ≤ n) (σ : WTInput n ℓ) {s t : SVert n} :
    vi_f σ s = vi_f σ t ↔ s = t := by
  constructor
  · intro h
    unfold vi_f at h
    have h2 := congrArg Fin.val (σ.1.1.injective h)
    rw [vi_svLabel_val hn, vi_svLabel_val hn] at h2
    exact Fin.ext h2
  · rintro rfl
    rfl

/-- A label is either not a vertex or the label of a vertex. -/
private theorem vi_label_cases (hn : 2 ≤ n) (σ : WTInput n ℓ) (l : Label n) :
    (vi_col σ l = none ∧ ∀ α, nbLabel σ l α = l) ∨ ∃ s, l = vi_f σ s := by
  rcases h : labelSV? (σ.1.1.symm l) with _ | s
  · left
    refine ⟨by unfold vi_col; rw [h]; rfl, fun α => ?_⟩
    unfold nbLabel
    rw [vi_nbIdx_none σ.2 h, Equiv.apply_symm_apply]
  · right
    refine ⟨s, ?_⟩
    unfold vi_f
    rw [← vi_eq_svLabel hn h, Equiv.apply_symm_apply]

/-- The label of the entrance is `0`. -/
private theorem vi_f_entrance (σ : WTInput n ℓ) : vi_f σ SVert.entrance = 0 := by
  unfold vi_f
  have : (svLabel (SVert.entrance : SVert n)) = 0 := by
    apply Fin.ext
    simp [svLabel, SVert.entrance]
  rw [this, σ.1.2]

/-! ### Valid instances -/

/-- Every input in the support of `D_sing` is a valid instance (proof of
`isWeldedTrees_of_mass_pos`). -/
private theorem vi_isWeldedTrees_of_mass_pos (hn : 2 ≤ n) (σ : WTInput n ℓ)
    (h : 0 < (Dsing n ℓ).mass σ) :
    IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ) := by
  have hS : IsSingleCycle σ.2 := by
    by_contra hS
    rw [vi_Dsing_mass hn] at h
    simp [hS] at h
  refine ⟨nbLabel_nbLabel hn σ, vi_col σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the entrance
    intro l
    rcases vi_label_cases hn σ l with ⟨hl, -⟩ | ⟨s, rfl⟩
    · rw [hl]
      constructor
      · intro h0
        cases h0
      · rintro rfl
        rw [← vi_f_entrance σ, vi_col_f hn] at hl
        cases hl
    · rw [vi_col_f hn, Option.some.injEq, vi_col_eq_zero, ← vi_f_entrance σ, vi_f_inj hn]
  · -- the exit
    intro l
    have he : exitLabel σ = vi_f σ SVert.exit := rfl
    rcases vi_label_cases hn σ l with ⟨hl, -⟩ | ⟨s, rfl⟩
    · rw [hl, he]
      constructor
      · intro h0
        cases h0
      · rintro rfl
        rw [vi_col_f hn] at hl
        cases hl
    · rw [vi_col_f hn, Option.some.injEq, vi_col_eq_top, he, vi_f_inj hn]
  · -- columns are at most `2n + 1`
    intro l c hc
    rcases vi_label_cases hn σ l with ⟨hl, -⟩ | ⟨s, rfl⟩
    · rw [hl] at hc
      cases hc
    · rw [vi_col_f hn, Option.some.injEq] at hc
      subst hc
      have := vi_depth_le s
      rcases vi_col_spec s with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · -- non-vertices have no edges
    intro l α hl
    rcases vi_label_cases hn σ l with ⟨-, hF⟩ | ⟨s, rfl⟩
    · exact hF α
    · rw [vi_col_f hn] at hl
      cases hl
  · -- edges join adjacent columns
    intro l c α hc hne
    rcases vi_label_cases hn σ l with ⟨hl, -⟩ | ⟨s, rfl⟩
    · rw [hl] at hc
      cases hc
    · rw [vi_col_f hn, Option.some.injEq] at hc
      subst hc
      rw [vi_nbLabel_f hn, Ne, vi_f_inj hn] at hne
      rw [vi_nbLabel_f hn, vi_col_f hn]
      rcases vi_nbSV_cases s α with ⟨h1, h2⟩ | hup | hdn
      · exact absurd (vi_nbSV_root σ.2 h1 h2) hne
      · left
        rw [vi_nbSV_up σ.2 s α hup]
      · right
        exact ⟨_, rfl, vi_nbSV_down σ.2 s α hdn⟩
  · -- degrees
    intro l c hc
    rcases vi_label_cases hn σ l with ⟨hl, -⟩ | ⟨s, rfl⟩
    · rw [hl] at hc
      cases hc
    · rw [vi_col_f hn, Option.some.injEq] at hc
      subst hc
      obtain ⟨hu, hd⟩ := vi_deg σ.2 s
      constructor
      · rw [← hu]
        congr 1
        apply Finset.filter_congr
        intro α _
        rw [vi_nbLabel_f hn, vi_col_f hn, Ne, Ne, vi_f_inj hn, Option.some.injEq]
      · rw [← hd]
        congr 1
        apply Finset.filter_congr
        intro α _
        rw [vi_nbLabel_f hn, vi_col_f hn, Ne, Ne, vi_f_inj hn]
        simp
  · -- the weld is connected
    have leaf_of : ∀ l, (vi_col σ l = some n ∨ vi_col σ l = some (n + 1)) →
        ∃ s : SVert n, s.IsLeaf ∧ l = vi_f σ s := by
      intro l hl
      rcases vi_label_cases hn σ l with ⟨h0, -⟩ | ⟨s, rfl⟩
      · rw [h0] at hl
        simp at hl
      · rw [vi_col_f hn, Option.some.injEq, Option.some.injEq] at hl
        refine ⟨s, ?_, rfl⟩
        have := vi_depth_le s
        unfold SVert.IsLeaf
        rcases vi_col_spec s with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    intro l l' hl hl'
    obtain ⟨s, hs, rfl⟩ := leaf_of l hl
    obtain ⟨s', hs', rfl⟩ := leaf_of l' hl'
    have key : ∀ a b, WeldRel σ.2 a b → vi_col σ (vi_f σ a) = some n ∧
        vi_col σ (vi_f σ b) = some (n + 1) ∧ ∃ α, nbLabel σ (vi_f σ a) α = vi_f σ b := by
      rintro a b ⟨ha1, hal, α, hα, rfl⟩
      obtain ⟨e, h2, h3⟩ := vi_nbSV_weld1 σ.2 hα hal ha1
      rw [← e, vi_col_f hn, vi_col_f hn, vi_col_T1 ha1, vi_col_T2 h2]
      unfold SVert.IsLeaf at hal h3
      refine ⟨by rw [hal], by rw [h3]; congr 1; omega, α, vi_nbLabel_f hn σ a α⟩
    let φ : weldGraph σ.2 →g SimpleGraph.fromRel (fun a b => vi_col σ a = some n ∧
        vi_col σ b = some (n + 1) ∧ ∃ α, nbLabel σ a α = b) :=
      { toFun := vi_f σ
        map_rel' := by
          intro u v huv
          rw [weldGraph, SimpleGraph.fromRel_adj] at huv
          rw [SimpleGraph.fromRel_adj]
          exact ⟨fun he => huv.1 ((vi_f_inj hn σ).1 he), huv.2.imp (key u v) (key v u)⟩ }
    exact (hS s s' hs hs').map φ

/-- **The support of `D_sing` consists of valid welded trees instances**, with entrance `0` and
exit `σ_label(2^{n+1} − 1)`. -/
theorem isWeldedTrees_of_mass_pos (hn : 2 ≤ n) (σ : WTInput n ℓ) (h : 0 < (Dsing n ℓ).mass σ) :
    IsWeldedTrees n (nbLabel σ) 0 (exitLabel σ) := by
  exact vi_isWeldedTrees_of_mass_pos hn σ h

end QuantumQueryProblems.WeldedTrees
