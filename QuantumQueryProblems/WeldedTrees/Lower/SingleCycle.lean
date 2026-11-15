import QuantumQueryProblems.WeldedTrees.Distributions
import QuantumQueryProblems.WeldedTrees.WordHybrid
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import QuantumQueryProblems.WeldedTrees.SeqCoupling

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Transfer to a single-cycle weld

[WT26, Lemma 4.13]. An algorithm accepts with probability under `D_sing` at most
`2 p_{D_prod} + 32 n q²/N`, where `N = 2^n`. The bound does not divide by the probability that
the weld is a single cycle, which can be small.

**The coupling** ([WT26, proof of Lemma 4.13]). For a color `η`, the weld edges of color `η` form
a bijection from the leaves `L_η` of `T₁` whose parent color is not `η` to the corresponding
leaves `R_η` of `T₂`, with `m_η = |L_η|` and `N/2 ≤ m_η ≤ N` (`card_edgeSet_weld`). Here this
bijection is `u ↦ swapSide (σ_{wld,η} u)`. Let `h = (h_η)` be the weld of `σ' ∼ D_sing`.

One color at a time, the points of `L_η` are revealed in a uniformly random order, independent
of `h`. At each step, `r` points are still unrevealed. Reveal `u` and `y = h_η(u)`. With
probability `1 − 1/r`, set `z = y`. Otherwise, draw `z` from the correction distribution
`t(u, ·) = 1 − (r − 1) Pr[h_η(u) = · | revealed record]`, the probability taken given the record
before `(u, y)` is added. Then exchange the values of `φ_η` at `y` and `z`, where `φ_η` starts as
the identity on `R_η`. At the last step (`r = 1`) the only unrevealed value is `y`, so `z = y`
and nothing moves.

For `r ≥ 2` the correction distribution is nonnegative by the conditional marginal estimate
[WT26, (73)]: `Pr[h_η(u) = v | record] ≤ 1/(r − 1)`, a property of uniform single-cycle welds.
It sums to one in each argument. Then `z` is uniform on the unrevealed values, so
`g_η = φ_η ∘ h_η` is a uniform bijection, independent across colors. This is the weld of
`D_prod`.

A point is unrevealed at the step with `r` points left with probability `r/m_η`, and its value
under `φ_η` moves at that step with probability at most `2/r²` if `r ≥ 2` (never if `r = 1`).
Hence, for every fixed `h` and every point `x` [WT26, (74)],
`Pr[g_η(x) ≠ h_η(x) | h] ≤ (2/m_η) ∑_{r=2}^{m_η} 1/r ≤ 2n/m_η ≤ 4n/N`,
and the same bound holds for `g_η⁻¹` against `h_η⁻¹`.

The label permutation and the tree-class permutations are shared by `σ` and `σ'`. So
`F_σ(l, α)` and `F_σ'(l, α)` can differ only when `σ_label⁻¹(l)` is a leaf and `α` is one of its
weld colors. Conditioned on `σ'`, this happens with probability at most `4n/N`
(`exists_coupling_Dprod_Dsing`).

**The transfer.** The hybrid argument along this coupling (`avgWordSuccessProb_le_of_coupling`,
with `ε = 4n/N`) gives `p_{D_sing}(Acc) ≤ 2 p_{D_prod}(Acc) + 8 q² · 4n/N` (`lemma_4_13`). Its
disagreement hypothesis is conditioned on `σ' ∼ D_sing`, the distribution of the oracle on whose
run the hybrid's intermediate states depend. Conditioning on `σ ∼ D_prod` instead would fail:
for a weld that splits into many cycles, every single-cycle weld differs from it at many points.

**Scope.** [WT26] states `p_{D_sing}(A) = O(p_{D_prod}(A) + n q²/N)` for `q ≥ 1`. Here the
constants are explicit, every `q` is allowed (for `q = 0` the two probabilities are equal), and
so are every finite workspace, every output type and every acceptance predicate on outputs. The
predicate must not depend on the input. Downstream it is applied to the verifier of [WT26,
Algorithm 3.9], which runs the pathfinding algorithm and checks the output path with further
queries, not to the pathfinding algorithm itself.

**The proof.** The conditional marginal estimate (73) is proved for the uniform single-cycle
completions of one weld class, conditioned on the two other classes and on any partial record
(a stronger form than the paper's, whose conditioning is an average of these). It stays in the
actual weld graph: fixed paths, a closure argument, and four moves (two rotations, a reversal and
an exchange of paths), each a bijection of completions that preserves connectivity by a
reachability transfer along an explicit vertex map. The three per-color kernels of
`SeqCoupling.exists_seqKernel` (for the conditional laws of the three classes, in a fixed order)
are multiplied, and the label permutation and tree classes are copied.

## Main statements

* `exists_coupling_Dprod_Dsing`: a coupling of `D_prod` and `D_sing` in which every oracle value
  disagrees with probability at most `4n/2^n`, conditioned on the `D_sing` input.
* `lemma_4_13` [WT26, Lemma 4.13]: `p_{D_sing}(Acc) ≤ 2 p_{D_prod}(Acc) + 32 n q²/2^n`.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

variable {n ℓ : ℕ}

section PathEnds
/-- A walk of `F` starting in a set `C` closed under adjacency gives reachability in the induced
graph on `C`. -/
private lemma pe_reachable_induce {V : Type} (F : SimpleGraph V) (C : Set V)
    (hclosed : ∀ x ∈ C, ∀ y, F.Adj x y → y ∈ C) :
    ∀ {x y : V} (_p : F.Walk x y) (hx : x ∈ C) (hy : y ∈ C),
      (F.induce C).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _, _ => .rfl
  | x, y, .cons (v := z) h p, hx, hy => by
    have hz : z ∈ C := hclosed x hx z h
    exact (SimpleGraph.Adj.reachable (G := F.induce C) (u := ⟨x, hx⟩) (v := ⟨z, hz⟩) h).trans
      (pe_reachable_induce F C hclosed p hz hy)

private theorem pe_pathEnds_card {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (C : Finset V) (hclosed : ∀ x ∈ C, ∀ y, F.Adj x y → y ∈ C)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, F.Reachable x y)
    (hdeg : ∀ x ∈ C, F.degree x = 1 ∨ F.degree x = 2) :
    (C.filter fun x => F.degree x = 1).card = 0 ∨ (C.filter fun x => F.degree x = 1).card = 2 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set H := F.induce (C : Set V)
  have hHconn : H.Connected := by
    have : Nonempty (C : Set V) := ⟨⟨x₀, hx₀⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hconn a a.2 b b.2
    exact pe_reachable_induce F (C : Set V) hclosed p a.2 b.2
  have hdegH : ∀ a : (C : Set V), H.degree a = F.degree a := by
    intro a
    convert SimpleGraph.degree_induce_of_neighborSet_subset (s := (C : Set V)) (G := F)
      (fun y hy => hclosed a a.2 y hy)
  have hcard := hHconn.card_vert_le_card_edgeSet_add_one
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcard
  simp only [hdegH] at hsum
  have hsum' : ∑ x ∈ C, F.degree x = 2 * H.edgeFinset.card := by
    rw [← hsum]
    exact (Finset.sum_coe_sort C _).symm
  have hsplit : ∑ x ∈ C, F.degree x = (C.filter fun x => F.degree x = 1).card +
      2 * (C.filter fun x => ¬ F.degree x = 1).card := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun x => F.degree x = 1)]
    congr 1
    · rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.1 hx).2)]
      simp
    · rw [Finset.sum_congr rfl (fun x hx => ((hdeg x (Finset.mem_filter.1 hx).1).resolve_left
        (Finset.mem_filter.1 hx).2))]
      simp [mul_comm]
  have hparts := Finset.card_filter_add_card_filter_not (s := C)
    (fun x => F.degree x = 1)
  have hCH : Fintype.card (C : Set V) = C.card := by simp
  omega

end PathEnds

section CondMarginal
/-! ### Part 1: structural facts on leaves, `swapSide` and the weld classes -/

/-- The heap index of a `T₁` vertex. -/
private theorem cm_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

/-- The heap index of a `T₂` vertex. -/
private theorem cm_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

/-- A vertex is determined by its tree and its heap index. -/
private theorem cm_ext {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [cm_loc_of_InT1 hv1, cm_loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [cm_loc_of_not_InT1 hv1, cm_loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

/-- `swapSide` flips the tree. -/
private theorem cm_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]; simp only [SVert.InT1] at h ⊢; omega

/-- `swapSide` keeps the heap index. -/
private theorem cm_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by rw [cm_swapSide_InT1]; exact not_not.2 h
    rw [cm_loc_of_not_InT1 h', cm_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by rw [cm_swapSide_InT1]; exact h
    rw [cm_loc_of_InT1 h', cm_loc_of_not_InT1 h, e]

/-- `swapSide` is an involution. -/
private theorem cm_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  cm_ext (by rw [cm_swapSide_InT1, cm_swapSide_InT1, not_not])
    (by rw [cm_swapSide_loc, cm_swapSide_loc])

/-- `swapSide` is injective. -/
private theorem cm_swapSide_inj {v w : SVert n} (h : v.swapSide = w.swapSide) : v = w := by
  rw [← cm_swapSide_swapSide v, h, cm_swapSide_swapSide]

/-- `swapSide` keeps leaves. -/
private theorem cm_swapSide_IsLeaf (v : SVert n) : v.swapSide.IsLeaf ↔ v.IsLeaf := by
  simp only [SVert.IsLeaf, SVert.depth, cm_swapSide_loc]

/-- `swapSide` keeps the parent color. -/
private theorem cm_swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, cm_swapSide_loc]

/-- Membership in a weld class. -/
private theorem cm_mem_weld {v : SVert n} {α : Color} :
    v ∈ edgeSet n ℓ (.inr α) ↔ v.InT1 ∧ v.IsLeaf ∧ v.parentColor ≠ α := by
  simp [edgeSet]

/-- `σ_b` keeps the class. -/
private theorem cm_permApply_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b v ∈ edgeSet n ℓ b := by
  simp [permApply, h]

/-- `σ_b⁻¹` keeps the class. -/
private theorem cm_permApplyInv_mem (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b v ∈ edgeSet n ℓ b := by
  simp [permApplyInv, h]

/-- `σ_b⁻¹ ∘ σ_b = id` on the class. -/
private theorem cm_permApplyInv_permApply (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApplyInv σe b (permApply σe b v) = v := by
  simp [permApplyInv, permApply, h]

/-- `σ_b ∘ σ_b⁻¹ = id` on the class. -/
private theorem cm_permApply_permApplyInv (σe : EdgePerm n ℓ) {b : EdgeClass ℓ} {v : SVert n}
    (h : v ∈ edgeSet n ℓ b) : permApply σe b (permApplyInv σe b v) = v := by
  simp [permApplyInv, permApply, h]

/-- Replacing the class `η` does not change the weld classes of the other colors. -/
private theorem cm_permApply_upd_ne (σe : EdgePerm n ℓ) {η α : Color}
    (h : Equiv.Perm (Edges n ℓ (.inr η))) (hα : α ≠ η) (v : SVert n) :
    permApply (Function.update σe (.inr η) h) (.inr α) v = permApply σe (.inr α) v := by
  have hne : (Sum.inr α : EdgeClass ℓ) ≠ .inr η := by simpa using hα
  simp [permApply, Function.update_of_ne hne]

/-- The replaced class `η` acts by `h`. -/
private theorem cm_permApply_upd_eq (σe : EdgePerm n ℓ) {η : Color}
    (h : Equiv.Perm (Edges n ℓ (.inr η))) (p : Edges n ℓ (.inr η)) :
    permApply (Function.update σe (.inr η) h) (.inr η) p.1 = (h p).1 := by
  simp [permApply, p.2]

/-- Three colors: a color other than `c` is one of two given distinct colors other than `c`. -/
private theorem cm_color3 (a b c g : Color) (ha : a ≠ c) (hb : b ≠ c) (hab : a ≠ b)
    (hg : g ≠ c) : g = a ∨ g = b := by
  revert a b c g; decide

/-- Three colors: two colors other than two distinct colors are equal. -/
private theorem cm_color3' (a b c d : Color) (hcd : c ≠ d) (ha : a ≠ c) (ha' : a ≠ d)
    (hb : b ≠ c) (hb' : b ≠ d) : a = b := by
  revert a b c d; decide

/-! ### Part 2: records and counts (generic) -/

section Records

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The unrevealed values of a record: those that are not a second coordinate. -/
private def cm_unrevV (R : Finset (X × X)) : Finset X :=
  Finset.univ.filter fun y => ∀ q ∈ R, q.2 ≠ y

/-- Membership in `unrev`. -/
private theorem cm_mem_unrev {R : Finset (X × X)} {a : X} :
    a ∈ SeqCoupling.unrev R ↔ ∀ q ∈ R, q.1 ≠ a := by
  simp [SeqCoupling.unrev]

/-- Membership in `cm_unrevV`. -/
private theorem cm_mem_unrevV {R : Finset (X × X)} {y : X} :
    y ∈ cm_unrevV R ↔ ∀ q ∈ R, q.2 ≠ y := by
  simp [cm_unrevV]

/-- A bijection extending `R` maps the unrevealed points exactly to the unrevealed values. -/
private theorem cm_unrevV_iff {R : Finset (X × X)} {h : Equiv.Perm X}
    (hR : SeqCoupling.Extends R h) (p : X) :
    h p ∈ cm_unrevV R ↔ p ∈ SeqCoupling.unrev R := by
  rw [cm_mem_unrevV, cm_mem_unrev]
  constructor
  · intro H q hq hqp
    exact H q hq (by rw [← hqp, hR q hq])
  · intro H q hq hqp
    exact H q hq (h.injective ((hR q hq).trans hqp))

/-- As many unrevealed values as unrevealed points, when `R` is extendable. -/
private theorem cm_card_unrevV {R : Finset (X × X)} {h : Equiv.Perm X}
    (hR : SeqCoupling.Extends R h) :
    (cm_unrevV R).card = (SeqCoupling.unrev R).card := by
  have e : cm_unrevV R = (SeqCoupling.unrev R).map h.toEmbedding := by
    ext y
    rw [Finset.mem_map_equiv, ← cm_unrevV_iff hR, Equiv.apply_symm_apply]
  rw [e, Finset.card_map]

/-- Extending a record with one more pair. -/
private theorem cm_extends_insert {R : Finset (X × X)} {u v : X} {h : Equiv.Perm X} :
    SeqCoupling.Extends (insert (u, v) R) h ↔ SeqCoupling.Extends R h ∧ h u = v := by
  simp only [SeqCoupling.Extends, Finset.forall_mem_insert]
  tauto

/-- Post-composing with a permutation fixing the revealed values keeps `⊇ R`. -/
private theorem cm_extends_trans {R : Finset (X × X)} {h τ : Equiv.Perm X}
    (hR : SeqCoupling.Extends R h) (hτ : ∀ y, y ∉ cm_unrevV R → τ y = y) :
    SeqCoupling.Extends R (h.trans τ) := by
  intro q hq
  have h1 : q.2 ∉ cm_unrevV R := fun H => (cm_mem_unrevV.1 H) q hq rfl
  simp [Equiv.trans_apply, hR q hq, hτ _ h1]

/-- Pre-composing with a permutation fixing the revealed points keeps `⊇ R`. -/
private theorem cm_extends_trans_left {R : Finset (X × X)} {h c : Equiv.Perm X}
    (hR : SeqCoupling.Extends R h) (hc : ∀ x, x ∉ SeqCoupling.unrev R → c x = x) :
    SeqCoupling.Extends R (c.trans h) := by
  intro q hq
  have h1 : q.1 ∉ SeqCoupling.unrev R := fun H => (cm_mem_unrev.1 H) q hq rfl
  simp [Equiv.trans_apply, hc _ h1, hR q hq]

variable (P : Equiv.Perm X → Prop) [DecidablePred P]

/-- `N(u, v)`: the number of `h` with `P h`, `h ⊇ R` and `h u = v`. -/
private def cm_N (R : Finset (X × X)) (u v : X) : ℕ :=
  (Finset.univ.filter fun h : Equiv.Perm X => P h ∧ SeqCoupling.Extends R h ∧ h u = v).card

/-- `N`: the number of `h` with `P h` and `h ⊇ R`. -/
private def cm_T (R : Finset (X × X)) : ℕ :=
  (Finset.univ.filter fun h : Equiv.Perm X => P h ∧ SeqCoupling.Extends R h).card

/-- Summing `N(u, ·)` over the unrevealed values gives `N`. -/
private theorem cm_sum_N_val {R : Finset (X × X)} {u : X} (hu : u ∈ SeqCoupling.unrev R) :
    ∑ v ∈ cm_unrevV R, cm_N P R u v = cm_T P R := by
  unfold cm_N cm_T
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h : Equiv.Perm X => h u)
    (s := Finset.univ.filter fun h : Equiv.Perm X => P h ∧ SeqCoupling.Extends R h)
    (t := cm_unrevV R)]
  · apply Finset.sum_congr rfl
    intro v _
    rw [Finset.filter_filter]
    apply congrArg
    apply Finset.filter_congr
    intro h _
    tauto
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh
    exact (cm_unrevV_iff hh.2 u).2 hu

/-- Summing `N(·, v)` over the unrevealed points gives `N`. -/
private theorem cm_sum_N_pt {R : Finset (X × X)} {v : X} (hv : v ∈ cm_unrevV R) :
    ∑ u ∈ SeqCoupling.unrev R, cm_N P R u v = cm_T P R := by
  unfold cm_N cm_T
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h : Equiv.Perm X => h.symm v)
    (s := Finset.univ.filter fun h : Equiv.Perm X => P h ∧ SeqCoupling.Extends R h)
    (t := SeqCoupling.unrev R)]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.filter_filter]
    apply congrArg
    apply Finset.filter_congr
    intro h _
    rw [Equiv.symm_apply_eq]
    tauto
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh
    rw [Finset.mem_coe, ← cm_unrevV_iff hh.2, Equiv.apply_symm_apply]
    exact hv

/-- `N(u, v) ≤ N`. -/
private theorem cm_N_le_T (R : Finset (X × X)) (u v : X) : cm_N P R u v ≤ cm_T P R := by
  unfold cm_N cm_T
  apply Finset.card_le_card
  intro h hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact ⟨hh.1, hh.2.1⟩

/-- `N(u, v) = 0` for a revealed value `v`. -/
private theorem cm_N_eq_zero {R : Finset (X × X)} {u v : X} (hu : u ∈ SeqCoupling.unrev R)
    (hv : v ∉ cm_unrevV R) : cm_N P R u v = 0 := by
  unfold cm_N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro h - ⟨-, hR, rfl⟩
  exact hv ((cm_unrevV_iff hR u).2 hu)

/-- Comparing two counts through an injective map. -/
private theorem cm_N_le_of_map {R : Finset (X × X)} {u v u' v' : X}
    (Φ : Equiv.Perm X → Equiv.Perm X) (hinj : Function.Injective Φ)
    (hmap : ∀ h, P h → SeqCoupling.Extends R h → h u = v →
      P (Φ h) ∧ SeqCoupling.Extends R (Φ h) ∧ Φ h u' = v') :
    cm_N P R u v ≤ cm_N P R u' v' := by
  unfold cm_N
  apply Finset.card_le_card_of_injOn Φ
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
    exact hmap h hh.1 hh.2.1 hh.2.2
  · exact hinj.injOn

end Records

/-! ### Part 3: generic graph tools -/

/-- A predicate closed under adjacency is closed under reachability. -/
private theorem cm_reach_closed {V : Type} {G : SimpleGraph V} (C : V → Prop)
    (hC : ∀ a b, G.Adj a b → C a → C b) {a b : V} (h : G.Reachable a b) (ha : C a) : C b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hC _ _ hadj ha)

/-- **Reachability transfer**: if every edge `{a, b}` of `G` has `f a` and `f b` joined in `G'`,
then `f` maps reachable pairs to reachable pairs. -/
private theorem cm_reach_map {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V → V') (hf : ∀ a b, G.Adj a b → G'.Reachable (f a) (f b)) {a b : V}
    (h : G.Reachable a b) : G'.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

open Classical in
/-- **The collapse** of the `F`-component of `e₁` onto `c₁` and of the `F`-component of `e₂`
onto `c₂` (the identity elsewhere). -/
private noncomputable def cm_coll {V : Type} (F : SimpleGraph V) (e₁ c₁ e₂ c₂ : V) (z : V) : V :=
  if F.Reachable e₁ z then c₁ else if F.Reachable e₂ z then c₂ else z

/-- The collapse on the first component. -/
private theorem cm_coll_1 {V : Type} {F : SimpleGraph V} {e₁ c₁ e₂ c₂ z : V}
    (h : F.Reachable e₁ z) : cm_coll F e₁ c₁ e₂ c₂ z = c₁ := by
  simp [cm_coll, h]

/-- The collapse on the second component. -/
private theorem cm_coll_2 {V : Type} {F : SimpleGraph V} {e₁ c₁ e₂ c₂ z : V}
    (h : ¬ F.Reachable e₁ z) (h' : F.Reachable e₂ z) : cm_coll F e₁ c₁ e₂ c₂ z = c₂ := by
  simp [cm_coll, h, h']

/-- The collapse outside the two components. -/
private theorem cm_coll_0 {V : Type} {F : SimpleGraph V} {e₁ c₁ e₂ c₂ z : V}
    (h : ¬ F.Reachable e₁ z) (h' : ¬ F.Reachable e₂ z) : cm_coll F e₁ c₁ e₂ c₂ z = z := by
  simp [cm_coll, h, h']

/-- An edge of `F` is collapsed to a point or left unchanged. -/
private theorem cm_coll_adj {V : Type} {F : SimpleGraph V} (e₁ c₁ e₂ c₂ : V) {a b : V}
    (hab : F.Adj a b) :
    cm_coll F e₁ c₁ e₂ c₂ a = cm_coll F e₁ c₁ e₂ c₂ b ∨
      (cm_coll F e₁ c₁ e₂ c₂ a = a ∧ cm_coll F e₁ c₁ e₂ c₂ b = b) := by
  have h1 : F.Reachable e₁ a ↔ F.Reachable e₁ b :=
    ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
  have h2 : F.Reachable e₂ a ↔ F.Reachable e₂ b :=
    ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
  by_cases ha1 : F.Reachable e₁ a
  · left
    rw [cm_coll_1 ha1, cm_coll_1 (h1.1 ha1)]
  · by_cases ha2 : F.Reachable e₂ a
    · left
      rw [cm_coll_2 ha1 ha2, cm_coll_2 (fun h => ha1 (h1.2 h)) (h2.1 ha2)]
    · right
      exact ⟨cm_coll_0 ha1 ha2, cm_coll_0 (fun h => ha1 (h1.2 h)) (fun h => ha2 (h2.2 h))⟩

/-! ### Part 4: the fixed graph `F`, endpoints and slots -/

/-- The single-cycle property of the weld with the class `η` replaced by `h`. -/
private def cm_SC (σe : EdgePerm n ℓ) (η : Color) (h : Equiv.Perm (Edges n ℓ (.inr η))) : Prop :=
  IsSingleCycle (Function.update σe (.inr η) h)

/-- Decidability of `cm_SC`. -/
private instance cm_instDecSC (σe : EdgePerm n ℓ) (η : Color) : DecidablePred (cm_SC σe η) :=
  fun h => inferInstanceAs (Decidable (IsSingleCycle (Function.update σe (.inr η) h)))

/-- A point of a weld class is a leaf. -/
private theorem cm_pt_leaf {η : Color} (p : Edges n ℓ (.inr η)) : p.1.IsLeaf :=
  (cm_mem_weld.1 p.2).2.1

/-- The value leaf of a weld class element is a leaf. -/
private theorem cm_val_leaf {η : Color} (y : Edges n ℓ (.inr η)) : y.1.swapSide.IsLeaf :=
  (cm_swapSide_IsLeaf _).2 (cm_mem_weld.1 y.2).2.1

/-- A point and a value leaf are on different sides. -/
private theorem cm_ne_sides {η : Color} (p y : Edges n ℓ (.inr η)) : p.1 ≠ y.1.swapSide := by
  intro he
  have h1 := (cm_mem_weld.1 p.2).1
  have h2 := (cm_mem_weld.1 y.2).1
  rw [he, cm_swapSide_InT1] at h1
  exact h1 h2

section Weld

variable {η : Color} (σe : EdgePerm n ℓ)
  (R : Finset (Edges n ℓ (.inr η) × Edges n ℓ (.inr η))) (h₀ : Equiv.Perm (Edges n ℓ (.inr η)))

/-- `z` is an unrevealed point (a `T₁` leaf whose `η`-edge is not revealed). -/
private def cm_IsP (z : SVert n) : Prop :=
  ∃ p : Edges n ℓ (.inr η), p ∈ SeqCoupling.unrev R ∧ z = p.1

/-- `z` is the `T₂` leaf of an unrevealed value. -/
private def cm_IsQ (z : SVert n) : Prop :=
  ∃ y : Edges n ℓ (.inr η), y ∈ cm_unrevV R ∧ z = y.1.swapSide

/-- `z` is an endpoint: a leaf whose `η`-edge is not revealed. -/
private def cm_IsEnd (z : SVert n) : Prop := cm_IsP R z ∨ cm_IsQ R z

/-- The weld slot of color `α` at `z` is an edge of `F`. -/
private def cm_slot (z : SVert n) (α : Color) : Prop :=
  z.IsLeaf ∧ α ≠ z.parentColor ∧ ¬ (α = η ∧ cm_IsEnd R z)

/-- The other end of the weld edge of color `α` at the leaf `z`, in the weld of `h₀`. -/
private def cm_sp (z : SVert n) (α : Color) : SVert n :=
  if z.InT1 then (permApply (Function.update σe (.inr η) h₀) (.inr α) z).swapSide
  else permApplyInv (Function.update σe (.inr η) h₀) (.inr α) z.swapSide

/-- The relation of `F`, oriented from `T₁`. -/
private def cm_FRel (a b : SVert n) : Prop :=
  a.InT1 ∧ ∃ α, cm_slot R a α ∧ b = cm_sp σe h₀ a α

/-- **The fixed graph** `F`: the weld edges of the two colors other than `η` and the revealed
`η`-edges. -/
private def cm_F : SimpleGraph (SVert n) := SimpleGraph.fromRel (cm_FRel σe R h₀)

/-- The replaced class `η` acts by `h` (membership form). -/
private theorem cm_permApply_upd_eq' {h : Equiv.Perm (Edges n ℓ (.inr η))} {a : SVert n}
    (ha : a ∈ edgeSet n ℓ (.inr η)) :
    permApply (Function.update σe (.inr η) h) (.inr η) a = (h ⟨a, ha⟩).1 :=
  cm_permApply_upd_eq σe h ⟨a, ha⟩

/-- An unrevealed point is a `T₁` leaf of parent color `≠ η`. -/
private theorem cm_IsP_spec {z : SVert n} (h : cm_IsP R z) :
    z.InT1 ∧ z.IsLeaf ∧ z.parentColor ≠ η := by
  obtain ⟨p, -, rfl⟩ := h
  exact cm_mem_weld.1 p.2

/-- The leaf of an unrevealed value is a `T₂` leaf of parent color `≠ η`. -/
private theorem cm_IsQ_spec {z : SVert n} (h : cm_IsQ R z) :
    ¬ z.InT1 ∧ z.IsLeaf ∧ z.parentColor ≠ η := by
  obtain ⟨y, -, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := cm_mem_weld.1 y.2
  refine ⟨?_, (cm_swapSide_IsLeaf _).2 h2, by rw [cm_swapSide_parentColor]; exact h3⟩
  rw [cm_swapSide_InT1, not_not]
  exact h1

/-- Endpoints are leaves. -/
private theorem cm_IsEnd_leaf {z : SVert n} (h : cm_IsEnd R z) : z.IsLeaf :=
  h.elim (fun h => (cm_IsP_spec R h).2.1) (fun h => (cm_IsQ_spec R h).2.1)

/-- Endpoints have parent color `≠ η`. -/
private theorem cm_IsEnd_color {z : SVert n} (h : cm_IsEnd R z) : z.parentColor ≠ η :=
  h.elim (fun h => (cm_IsP_spec R h).2.2) (fun h => (cm_IsQ_spec R h).2.2)

/-- A `T₁` endpoint is an unrevealed point. -/
private theorem cm_IsEnd_T1 {z : SVert n} (hz : z.InT1) (h : cm_IsEnd R z) : cm_IsP R z :=
  h.resolve_right (fun h' => (cm_IsQ_spec R h').1 hz)

/-- A `T₂` endpoint is the leaf of an unrevealed value. -/
private theorem cm_IsEnd_T2 {z : SVert n} (hz : ¬ z.InT1) (h : cm_IsEnd R z) : cm_IsQ R z :=
  h.resolve_left (fun h' => hz (cm_IsP_spec R h').1)

/-- A point is an endpoint iff it is unrevealed. -/
private theorem cm_IsP_iff (p : Edges n ℓ (.inr η)) : cm_IsP R p.1 ↔ p ∈ SeqCoupling.unrev R := by
  constructor
  · rintro ⟨p', hp', he⟩
    rw [Subtype.ext he]
    exact hp'
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- A value leaf is an endpoint iff the value is unrevealed. -/
private theorem cm_IsQ_iff (y : Edges n ℓ (.inr η)) :
    cm_IsQ R y.1.swapSide ↔ y ∈ cm_unrevV R := by
  constructor
  · rintro ⟨y', hy', he⟩
    rw [Subtype.ext (cm_swapSide_inj he)]
    exact hy'
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- **Slots come in pairs**: the slot of color `α` at the other end of a slot of color `α` at
`z` is a slot, and leads back to `z`, on the other side. -/
private theorem cm_slot_sp (hR₀ : SeqCoupling.Extends R h₀) {z : SVert n} {α : Color}
    (hs : cm_slot R z α) :
    cm_slot R (cm_sp σe h₀ z α) α ∧ cm_sp σe h₀ (cm_sp σe h₀ z α) α = z ∧
      ((cm_sp σe h₀ z α).InT1 ↔ ¬ z.InT1) := by
  obtain ⟨hl, hα, hne⟩ := hs
  by_cases hz : z.InT1
  · have hm : z ∈ edgeSet n ℓ (.inr α) := cm_mem_weld.2 ⟨hz, hl, Ne.symm hα⟩
    have hma := cm_permApply_mem (Function.update σe (.inr η) h₀) hm
    obtain ⟨ha1, ha2, ha3⟩ := cm_mem_weld.1 hma
    have hsp : cm_sp σe h₀ z α =
        (permApply (Function.update σe (.inr η) h₀) (.inr α) z).swapSide := by
      simp [cm_sp, hz]
    have hw1 : ¬ (permApply (Function.update σe (.inr η) h₀) (.inr α) z).swapSide.InT1 := by
      rw [cm_swapSide_InT1, not_not]
      exact ha1
    rw [hsp]
    refine ⟨⟨(cm_swapSide_IsLeaf _).2 ha2, ?_, ?_⟩, ?_, ?_⟩
    · rw [cm_swapSide_parentColor]
      exact Ne.symm ha3
    · rintro ⟨hαη, hend⟩
      subst hαη
      obtain ⟨y, hy, hya⟩ := cm_IsEnd_T2 R hw1 hend
      have e1 := cm_swapSide_inj hya
      have e2 := cm_permApply_upd_eq' σe (h := h₀) hm
      have e3 : y = h₀ ⟨z, hm⟩ := Subtype.ext (e1.symm.trans e2)
      rw [e3, cm_unrevV_iff hR₀] at hy
      exact hne ⟨rfl, Or.inl ⟨_, hy, rfl⟩⟩
    · simp [cm_sp, hw1, cm_swapSide_swapSide, cm_permApplyInv_permApply _ hm]
    · simp [hw1, hz]
  · have hzs : z.swapSide ∈ edgeSet n ℓ (.inr α) := by
      refine cm_mem_weld.2 ⟨(cm_swapSide_InT1 z).2 hz, (cm_swapSide_IsLeaf z).2 hl, ?_⟩
      rw [cm_swapSide_parentColor]
      exact Ne.symm hα
    have hmw := cm_permApplyInv_mem (Function.update σe (.inr η) h₀) hzs
    obtain ⟨hw1, hw2, hw3⟩ := cm_mem_weld.1 hmw
    have hsp : cm_sp σe h₀ z α =
        permApplyInv (Function.update σe (.inr η) h₀) (.inr α) z.swapSide := by
      simp [cm_sp, hz]
    rw [hsp]
    refine ⟨⟨hw2, Ne.symm hw3, ?_⟩, ?_, ?_⟩
    · rintro ⟨hαη, hend⟩
      subst hαη
      obtain ⟨p, hp, hpw⟩ := cm_IsEnd_T1 R hw1 hend
      have e1 := cm_permApply_permApplyInv (Function.update σe (.inr _) h₀) hzs
      have e2 := cm_permApply_upd_eq' σe (h := h₀) hmw
      rw [e2] at e1
      have e3 : p = ⟨_, hmw⟩ := Subtype.ext hpw.symm
      have hq : cm_IsQ R z := by
        refine ⟨h₀ ⟨_, hmw⟩, (cm_unrevV_iff hR₀ _).2 (e3 ▸ hp), ?_⟩
        rw [e1, cm_swapSide_swapSide]
      exact hne ⟨rfl, Or.inr hq⟩
    · simp [cm_sp, hw1, cm_permApply_permApplyInv _ hzs, cm_swapSide_swapSide]
    · simp [hw1, hz]

/-- A relation pair of `F` is an edge of `F`. -/
private theorem cm_FRel_adj (hR₀ : SeqCoupling.Extends R h₀) {a b : SVert n}
    (h : cm_FRel σe R h₀ a b) : (cm_F σe R h₀).Adj a b := by
  obtain ⟨ha, α, hs, rfl⟩ := h
  rw [cm_F, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨ha, α, hs, rfl⟩⟩
  intro he
  have := (cm_slot_sp σe R h₀ hR₀ hs).2.2
  rw [← he] at this
  exact this.1 ha ha

/-- **The edges of `F`** at a vertex are its slots. -/
private theorem cm_F_adj (hR₀ : SeqCoupling.Extends R h₀) {a b : SVert n} :
    (cm_F σe R h₀).Adj a b ↔ ∃ α, cm_slot R a α ∧ b = cm_sp σe h₀ a α := by
  constructor
  · intro hab
    rw [cm_F, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨-, α, hs, rfl⟩ | ⟨-, α, hs, rfl⟩
    · exact ⟨α, hs, rfl⟩
    · obtain ⟨h1, h2, -⟩ := cm_slot_sp σe R h₀ hR₀ hs
      exact ⟨α, h1, h2.symm⟩
  · rintro ⟨α, hs, rfl⟩
    by_cases ha : a.InT1
    · exact cm_FRel_adj σe R h₀ hR₀ ⟨ha, α, hs, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := cm_slot_sp σe R h₀ hR₀ hs
      exact (cm_FRel_adj σe R h₀ hR₀ ⟨h3.2 ha, α, h1, h2.symm⟩).symm

/-- The edges of `F` join leaves. -/
private theorem cm_F_leaf (hR₀ : SeqCoupling.Extends R h₀) {a b : SVert n}
    (h : (cm_F σe R h₀).Adj a b) : b.IsLeaf := by
  obtain ⟨α, hs, rfl⟩ := (cm_F_adj σe R h₀ hR₀).1 h
  exact (cm_slot_sp σe R h₀ hR₀ hs).1.1

/-- The number of slots at a leaf: one at an endpoint, two elsewhere. -/
private theorem cm_card_slot {z : SVert n} (hz : z.IsLeaf) [DecidablePred (cm_slot R z)]
    [Decidable (cm_IsEnd R z)] :
    (Finset.univ.filter (cm_slot R z)).card = if cm_IsEnd R z then 1 else 2 := by
  classical
  have key : ∀ (c e : Color) (b : Bool), (b = true → c ≠ e) →
      (Finset.univ.filter fun α : Color => α ≠ c ∧ ¬ (α = e ∧ b = true)).card =
        if b = true then 1 else 2 := by
    decide
  rw [Finset.filter_congr (q := fun α : Color =>
    α ≠ z.parentColor ∧ ¬ (α = η ∧ decide (cm_IsEnd R z) = true)) ?_]
  · rw [key z.parentColor η (decide (cm_IsEnd R z))
      (fun hb => cm_IsEnd_color R (of_decide_eq_true hb))]
    simp
  · intro α _
    simp [cm_slot, hz]

/-- The degree in `F` is the number of distinct slot ends. -/
private theorem cm_degree_eq (hR₀ : SeqCoupling.Extends R h₀) [DecidableRel (cm_F σe R h₀).Adj]
    (z : SVert n) [DecidablePred (cm_slot R z)] :
    (cm_F σe R h₀).degree z =
      ((Finset.univ.filter (cm_slot R z)).image (cm_sp σe h₀ z)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [cm_F_adj σe R h₀ hR₀]
  constructor
  · rintro ⟨α, hs, rfl⟩
    exact ⟨α, hs, rfl⟩
  · rintro ⟨α, hs, rfl⟩
    exact ⟨α, hs, rfl⟩

/-- **A double edge is a whole component**: if the two slots of a leaf `z` lead to the same `w`,
then `w` is not an endpoint and `{z, w}` is closed in `F`. -/
private theorem cm_double (hR₀ : SeqCoupling.Extends R h₀) {z : SVert n} {α β : Color}
    (hαβ : α ≠ β) (hα : cm_slot R z α) (hβ : cm_slot R z β)
    (he : cm_sp σe h₀ z α = cm_sp σe h₀ z β) :
    ¬ cm_IsEnd R (cm_sp σe h₀ z α) ∧
      ∀ t, (cm_F σe R h₀).Reachable z t → t = z ∨ t = cm_sp σe h₀ z α := by
  obtain ⟨hwα, hwz, -⟩ := cm_slot_sp σe R h₀ hR₀ hα
  obtain ⟨hwβ, hwz', -⟩ := cm_slot_sp σe R h₀ hR₀ hβ
  rw [← he] at hwβ hwz'
  refine ⟨?_, ?_⟩
  · intro hend
    exact hαβ (cm_color3' α β _ η (cm_IsEnd_color R hend) hwα.2.1
      (fun h => hwα.2.2 ⟨h, hend⟩) hwβ.2.1 (fun h => hwβ.2.2 ⟨h, hend⟩))
  · intro t ht
    refine cm_reach_closed (fun x => x = z ∨ x = cm_sp σe h₀ z α) ?_ ht (Or.inl rfl)
    intro a b hab hb
    obtain ⟨γ, hγ, rfl⟩ := (cm_F_adj σe R h₀ hR₀).1 hab
    rcases hb with rfl | rfl
    · rcases cm_color3 α β _ γ hα.2.1 hβ.2.1 hαβ hγ.2.1 with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr he.symm
    · rcases cm_color3 α β _ γ hwα.2.1 hwβ.2.1 hαβ hγ.2.1 with rfl | rfl
      · exact Or.inl hwz
      · exact Or.inl hwz'

/-- **Path structure**: the `F`-component of an endpoint `e` contains exactly one other endpoint,
its partner. -/
private theorem cm_path (hR₀ : SeqCoupling.Extends R h₀) {e : SVert n} (he : cm_IsEnd R e) :
    ∃ e', cm_IsEnd R e' ∧ e' ≠ e ∧ (cm_F σe R h₀).Reachable e e' ∧
      ∀ z, cm_IsEnd R z → (cm_F σe R h₀).Reachable e z → z = e ∨ z = e' := by
  classical
  set C : Finset (SVert n) := Finset.univ.filter fun x => (cm_F σe R h₀).Reachable e x with hC
  have hmem : ∀ x, x ∈ C ↔ (cm_F σe R h₀).Reachable e x := by
    intro x
    simp [hC]
  have hclosed : ∀ x ∈ C, ∀ y, (cm_F σe R h₀).Adj x y → y ∈ C := by
    intro x hx y hxy
    rw [hmem] at hx ⊢
    exact hx.trans hxy.reachable
  have hconn : ∀ x ∈ C, ∀ y ∈ C, (cm_F σe R h₀).Reachable x y := by
    intro x hx y hy
    rw [hmem] at hx hy
    exact hx.symm.trans hy
  have hleaf : ∀ x ∈ C, x.IsLeaf := by
    intro x hx
    rw [hmem] at hx
    exact cm_reach_closed (fun x => x.IsLeaf) (fun a b hab _ => cm_F_leaf σe R h₀ hR₀ hab) hx
      (cm_IsEnd_leaf R he)
  have hdeg' : ∀ x ∈ C, (cm_F σe R h₀).degree x = if cm_IsEnd R x then 1 else 2 := by
    intro x hx
    rw [cm_degree_eq σe R h₀ hR₀ x]
    have hcard := cm_card_slot R (hleaf x hx)
    have hle := Finset.card_image_le (s := Finset.univ.filter (cm_slot R x))
      (f := cm_sp σe h₀ x)
    have hpos : 0 < ((Finset.univ.filter (cm_slot R x)).image (cm_sp σe h₀ x)).card := by
      apply Finset.card_pos.2
      apply Finset.Nonempty.image
      apply Finset.card_pos.1
      rw [hcard]
      split_ifs <;> norm_num
    by_cases hx' : cm_IsEnd R x
    · simp only [hx', ite_true] at hcard ⊢
      omega
    · simp only [hx', ite_false] at hcard ⊢
      by_contra hne
      have h1 : ((Finset.univ.filter (cm_slot R x)).image (cm_sp σe h₀ x)).card = 1 := by
        omega
      have hninj : ¬ Set.InjOn (cm_sp σe h₀ x) ↑(Finset.univ.filter (cm_slot R x)) := by
        intro hinj
        rw [Finset.card_image_of_injOn hinj, hcard] at h1
        exact absurd h1 (by norm_num)
      apply hninj
      intro α hα β hβ hab
      by_contra hαβ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα hβ
      obtain ⟨hnend, hreach⟩ := cm_double σe R h₀ hR₀ hαβ hα hβ hab
      rw [hmem] at hx
      rcases hreach e hx.symm with rfl | rfl
      · exact hx' he
      · exact hnend he
  have hdeg : ∀ x ∈ C, (cm_F σe R h₀).degree x = 1 ∨ (cm_F σe R h₀).degree x = 2 := by
    intro x hx
    rw [hdeg' x hx]
    split_ifs <;> simp
  have hfilt : C.filter (fun x => (cm_F σe R h₀).degree x = 1) = C.filter (cm_IsEnd R) := by
    apply Finset.filter_congr
    intro x hx
    rw [hdeg' x hx]
    split_ifs with h <;> simp [h]
  have hpe := pe_pathEnds_card (cm_F σe R h₀) C hclosed hconn hdeg
  rw [hfilt] at hpe
  have hmem2 : ∀ z, z ∈ C.filter (cm_IsEnd R) ↔ cm_IsEnd R z ∧ (cm_F σe R h₀).Reachable e z := by
    intro z
    rw [Finset.mem_filter, hmem]
    tauto
  have heC : e ∈ C.filter (cm_IsEnd R) := (hmem2 e).2 ⟨he, SimpleGraph.Reachable.refl e⟩
  have h2 : (C.filter (cm_IsEnd R)).card = 2 := by
    rcases hpe with h | h
    · rw [Finset.card_eq_zero] at h
      rw [h] at heC
      simp at heC
    · exact h
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 h2
  have hx := (hmem2 x).1 (by rw [hs]; simp)
  have hy := (hmem2 y).1 (by rw [hs]; simp)
  have hall : ∀ z, cm_IsEnd R z → (cm_F σe R h₀).Reachable e z → z = x ∨ z = y := by
    intro z hz hr
    have := (hmem2 z).2 ⟨hz, hr⟩
    rw [hs] at this
    simpa using this
  rcases hall e he (SimpleGraph.Reachable.refl e) with rfl | rfl
  · exact ⟨y, hy.1, hxy.symm, hy.2, hall⟩
  · refine ⟨x, hx.1, hxy, hx.2, fun z hz hr => (hall z hz hr).symm⟩

/-- **Partners**: if two distinct endpoints are joined in `F`, they are the only endpoints of
their component. -/
private theorem cm_partner (hR₀ : SeqCoupling.Extends R h₀) {e e' : SVert n}
    (he : cm_IsEnd R e) (he' : cm_IsEnd R e') (hne : e' ≠ e)
    (hr : (cm_F σe R h₀).Reachable e e') :
    ∀ z, cm_IsEnd R z → (cm_F σe R h₀).Reachable e z → z = e ∨ z = e' := by
  obtain ⟨e'', -, -, -, h4⟩ := cm_path σe R h₀ hR₀ he
  rcases h4 e' he' hr with h | h
  · exact absurd h hne
  · subst h
    exact h4

/-! ### Part 5: the weld of `h ⊇ R` is `F` plus the unrevealed `η`-edges -/

/-- For `h ⊇ R`, the slots of `F` at a `T₁` leaf are read the same in `h` and in `h₀`. -/
private theorem cm_permApply_slot (hR₀ : SeqCoupling.Extends R h₀)
    {h : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h) {a : SVert n}
    {α : Color} (ha : a.InT1) (hs : cm_slot R a α) :
    permApply (Function.update σe (.inr η) h) (.inr α) a =
      permApply (Function.update σe (.inr η) h₀) (.inr α) a := by
  by_cases hαη : α = η
  · subst hαη
    have hm : a ∈ edgeSet n ℓ (.inr α) := cm_mem_weld.2 ⟨ha, hs.1, Ne.symm hs.2.1⟩
    obtain ⟨q, hq, hqa⟩ : ∃ q ∈ R, q.1 = ⟨a, hm⟩ := by
      by_contra H
      exact hs.2.2 ⟨rfl, Or.inl ⟨⟨a, hm⟩, cm_mem_unrev.2 (fun q hq hqa => H ⟨q, hq, hqa⟩), rfl⟩⟩
    rw [cm_permApply_upd_eq' σe hm, cm_permApply_upd_eq' σe hm, ← hqa, hR q hq, hR₀ q hq]
  · rw [cm_permApply_upd_ne σe h hαη, cm_permApply_upd_ne σe h₀ hαη]

/-- A relation pair of `F` is a weld relation pair of every `h ⊇ R`. -/
private theorem cm_FRel_weldRel (hR₀ : SeqCoupling.Extends R h₀)
    {h : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h) {a b : SVert n}
    (hab : cm_FRel σe R h₀ a b) : WeldRel (Function.update σe (.inr η) h) a b := by
  obtain ⟨ha, α, hs, rfl⟩ := hab
  refine ⟨ha, hs.1, α, hs.2.1, ?_⟩
  rw [cm_permApply_slot σe R h₀ hR₀ hR ha hs]
  simp [cm_sp, ha]

/-- `F` is a subgraph of the weld of every `h ⊇ R`. -/
private theorem cm_F_le (hR₀ : SeqCoupling.Extends R h₀)
    {h : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h) :
    cm_F σe R h₀ ≤ weldGraph (Function.update σe (.inr η) h) := by
  intro a b hab
  rw [cm_F, SimpleGraph.fromRel_adj] at hab
  rw [weldGraph, SimpleGraph.fromRel_adj]
  exact ⟨hab.1, hab.2.imp (cm_FRel_weldRel σe R h₀ hR₀ hR) (cm_FRel_weldRel σe R h₀ hR₀ hR)⟩

/-- `F`-reachability gives reachability in the weld of every `h ⊇ R`. -/
private theorem cm_F_reach (hR₀ : SeqCoupling.Extends R h₀)
    {h : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h) {a b : SVert n}
    (hab : (cm_F σe R h₀).Reachable a b) :
    (weldGraph (Function.update σe (.inr η) h)).Reachable a b :=
  hab.mono (cm_F_le σe R h₀ hR₀ hR)

/-- The `η`-edge at a point `p` of the weld of `h`. -/
private theorem cm_eta_adj (h : Equiv.Perm (Edges n ℓ (.inr η))) (p : Edges n ℓ (.inr η)) :
    (weldGraph (Function.update σe (.inr η) h)).Adj p.1 (h p).1.swapSide := by
  obtain ⟨h1, h2, h3⟩ := cm_mem_weld.1 p.2
  rw [weldGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨h1, h2, η, Ne.symm h3, by rw [cm_permApply_upd_eq]⟩⟩
  intro he
  have := cm_swapSide_InT1 (h p).1
  rw [← he] at this
  exact this.1 h1 (cm_mem_weld.1 (h p).2).1

/-- The `η`-edge at a point `p`, as reachability. -/
private theorem cm_eta_reach (h : Equiv.Perm (Edges n ℓ (.inr η))) (p : Edges n ℓ (.inr η))
    {y : Edges n ℓ (.inr η)} (hy : h p = y) :
    (weldGraph (Function.update σe (.inr η) h)).Reachable p.1 y.1.swapSide := by
  rw [← hy]
  exact (cm_eta_adj σe h p).reachable

/-- **The edges of the weld of `h ⊇ R`**: edges of `F` and the `η`-edges at unrevealed points. -/
private theorem cm_weldRel_cases (hR₀ : SeqCoupling.Extends R h₀)
    {h : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h) {a b : SVert n}
    (hab : WeldRel (Function.update σe (.inr η) h) a b) :
    cm_FRel σe R h₀ a b ∨ ∃ p ∈ SeqCoupling.unrev R, a = p.1 ∧ b = (h p).1.swapSide := by
  obtain ⟨ha, hl, α, hα, rfl⟩ := hab
  by_cases hs : cm_slot R a α
  · left
    refine ⟨ha, α, hs, ?_⟩
    rw [cm_permApply_slot σe R h₀ hR₀ hR ha hs]
    simp [cm_sp, ha]
  · right
    have h' : α = η ∧ cm_IsEnd R a := by
      by_contra H
      exact hs ⟨hl, hα, H⟩
    obtain ⟨p, hp, rfl⟩ := cm_IsEnd_T1 R ha h'.2
    refine ⟨p, hp, rfl, ?_⟩
    rw [h'.1, cm_permApply_upd_eq]

/-- **The move lemma**: a map `f` of the vertices that collapses or fixes each edge of `F`,
sends each unrevealed `η`-edge of `h` to a reachable pair of `h'`, and lets every leaf reach a
fixed point of `f` in the weld of `h'`, carries the single-cycle property from `h` to `h'`. -/
private theorem cm_move (hR₀ : SeqCoupling.Extends R h₀)
    {h h' : Equiv.Perm (Edges n ℓ (.inr η))} (hR : SeqCoupling.Extends R h)
    (hR' : SeqCoupling.Extends R h') (hS : IsSingleCycle (Function.update σe (.inr η) h))
    (f : SVert n → SVert n)
    (hF : ∀ a b, (cm_F σe R h₀).Adj a b → f a = f b ∨ (f a = a ∧ f b = b))
    (hη : ∀ p ∈ SeqCoupling.unrev R,
      (weldGraph (Function.update σe (.inr η) h')).Reachable (f p.1) (f (h p).1.swapSide))
    (hleaf : ∀ z : SVert n, z.IsLeaf → ∃ t : SVert n, t.IsLeaf ∧ f t = t ∧
      (weldGraph (Function.update σe (.inr η) h')).Reachable z t) :
    IsSingleCycle (Function.update σe (.inr η) h') := by
  have key : ∀ a b, WeldRel (Function.update σe (.inr η) h) a b →
      (weldGraph (Function.update σe (.inr η) h')).Reachable (f a) (f b) := by
    intro a b hab
    rcases cm_weldRel_cases σe R h₀ hR₀ hR hab with hF' | ⟨p, hp, rfl, rfl⟩
    · rcases hF a b (cm_FRel_adj σe R h₀ hR₀ hF') with he | ⟨ha, hb⟩
      · rw [he]
      · rw [ha, hb]
        exact (cm_F_le σe R h₀ hR₀ hR' (cm_FRel_adj σe R h₀ hR₀ hF')).reachable
    · exact hη p hp
  have hedge : ∀ a b, (weldGraph (Function.update σe (.inr η) h)).Adj a b →
      (weldGraph (Function.update σe (.inr η) h')).Reachable (f a) (f b) := by
    intro a b hab
    rw [weldGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h1 | h1
    · exact key a b h1
    · exact (key b a h1).symm
  intro x y hx hy
  obtain ⟨t₁, ht₁, hf₁, hr₁⟩ := hleaf x hx
  obtain ⟨t₂, ht₂, hf₂, hr₂⟩ := hleaf y hy
  have := cm_reach_map f hedge (hS t₁ t₂ ht₁ ht₂)
  rw [hf₁, hf₂] at this
  exact hr₁.trans (this.trans hr₂.symm)

/-! ### Part 6: closure and the four moves -/

/-- **Closure**: if the unrevealed point `u` and the value leaf of `y` are partners, no
single-cycle `h ⊇ R` has `h u = y` (when `r ≥ 2`). -/
private theorem cm_closure (hR₀ : SeqCoupling.Extends R h₀)
    (hr : 2 ≤ (SeqCoupling.unrev R).card) {u y : Edges n ℓ (.inr η)}
    (hu : u ∈ SeqCoupling.unrev R) (hy : y ∈ cm_unrevV R)
    (hp : (cm_F σe R h₀).Reachable u.1 y.1.swapSide) :
    cm_N (cm_SC σe η) R u y = 0 := by
  have huniq := cm_partner σe R h₀ hR₀ (Or.inl ⟨u, hu, rfl⟩) (Or.inr ⟨y, hy, rfl⟩)
    (cm_ne_sides u y).symm hp
  unfold cm_N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro h - ⟨hS, hR, hhu⟩
  obtain ⟨u', hu', hne⟩ := Finset.exists_mem_ne (s := SeqCoupling.unrev R) (by omega) u
  have key : ∀ a b, WeldRel (Function.update σe (.inr η) h) a b →
      ((cm_F σe R h₀).Reachable u.1 a ↔ (cm_F σe R h₀).Reachable u.1 b) := by
    intro a b hab
    rcases cm_weldRel_cases σe R h₀ hR₀ hR hab with hF | ⟨p, hp', rfl, rfl⟩
    · have hadj := cm_FRel_adj σe R h₀ hR₀ hF
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    · constructor
      · intro h1
        rcases huniq p.1 (Or.inl ⟨p, hp', rfl⟩) h1 with h2 | h2
        · rw [Subtype.ext h2, hhu]
          exact hp
        · exact absurd h2 (cm_ne_sides p y)
      · intro h1
        rcases huniq _ (Or.inr ⟨h p, (cm_unrevV_iff hR p).2 hp', rfl⟩) h1 with h2 | h2
        · exact absurd h2.symm (cm_ne_sides u (h p))
        · have e : h p = h u := (Subtype.ext (cm_swapSide_inj h2)).trans hhu.symm
          rw [h.injective e]
  have hC : ∀ a b, (weldGraph (Function.update σe (.inr η) h)).Adj a b →
      (cm_F σe R h₀).Reachable u.1 a → (cm_F σe R h₀).Reachable u.1 b := by
    intro a b hab ha
    rw [weldGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h1 | h1
    · exact (key a b h1).1 ha
    · exact (key b a h1).2 ha
  have hr' := cm_reach_closed _ hC (hS u.1 u'.1 (cm_pt_leaf u) (cm_pt_leaf u'))
    (SimpleGraph.Reachable.refl _)
  rcases huniq u'.1 (Or.inl ⟨u', hu', rfl⟩) hr' with h2 | h2
  · exact hne (Subtype.ext h2)
  · exact cm_ne_sides u' y h2

/-- **Move M1** (rotation of the path of the point `u`, whose partner is the value leaf of `y`):
`N(u, v₁) ≤ N(u, v₂)` for unrevealed values `v₁ ≠ v₂` other than `y`. -/
private theorem cm_M1 (hR₀ : SeqCoupling.Extends R h₀) {u y v₁ v₂ : Edges n ℓ (.inr η)}
    (hu : u ∈ SeqCoupling.unrev R) (hy : y ∈ cm_unrevV R)
    (hp : (cm_F σe R h₀).Reachable u.1 y.1.swapSide) (hv₁ : v₁ ∈ cm_unrevV R)
    (hv₂ : v₂ ∈ cm_unrevV R) (h12 : v₁ ≠ v₂) (h1y : v₁ ≠ y) (h2y : v₂ ≠ y) :
    cm_N (cm_SC σe η) R u v₁ ≤ cm_N (cm_SC σe η) R u v₂ := by
  have huniq := cm_partner σe R h₀ hR₀ (Or.inl ⟨u, hu, rfl⟩) (Or.inr ⟨y, hy, rfl⟩)
    (cm_ne_sides u y).symm hp
  have hPu : ∀ q ∈ SeqCoupling.unrev R, (cm_F σe R h₀).Reachable u.1 q.1 → q = u :=
    fun q hq hr => (huniq q.1 (Or.inl ⟨q, hq, rfl⟩) hr).elim Subtype.ext
      (fun h => absurd h (cm_ne_sides q y))
  have hQy : ∀ z ∈ cm_unrevV R, (cm_F σe R h₀).Reachable u.1 z.1.swapSide → z = y :=
    fun z hz hr => (huniq _ (Or.inr ⟨z, hz, rfl⟩) hr).elim
      (fun h => absurd h.symm (cm_ne_sides u z)) (fun h => Subtype.ext (cm_swapSide_inj h))
  obtain ⟨τ, τy, τv₁, τv₂, τo⟩ : ∃ τ : Equiv.Perm (Edges n ℓ (.inr η)), τ y = v₁ ∧ τ v₁ = v₂ ∧
      τ v₂ = y ∧ ∀ z, z ≠ y → z ≠ v₁ → z ≠ v₂ → τ z = z :=
    ⟨(Equiv.swap y v₁).trans (Equiv.swap y v₂),
      by simp [Equiv.swap_apply_of_ne_of_ne h1y h12],
      by simp,
      by simp [Equiv.swap_apply_of_ne_of_ne h2y (Ne.symm h12)],
      fun z h1 h2 h3 => by simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]⟩
  refine cm_N_le_of_map _ (fun h => h.trans τ)
    (fun h₁ h₂ he => Equiv.ext fun x => τ.injective (Equiv.congr_fun he x)) ?_
  intro h hS hR hhu
  have hh' : ∀ z, (h.trans τ) z = τ (h z) := fun z => rfl
  have hR' : SeqCoupling.Extends R (h.trans τ) := cm_extends_trans hR
    (fun z hz => τo z (fun e => hz (e ▸ hy)) (fun e => hz (e ▸ hv₁)) (fun e => hz (e ▸ hv₂)))
  refine ⟨?_, hR', by rw [hh', hhu, τv₁]⟩
  have hx : h (h.symm y) = y := h.apply_symm_apply y
  have hn₁ : ¬ (cm_F σe R h₀).Reachable u.1 v₁.1.swapSide := fun hr => h1y (hQy v₁ hv₁ hr)
  have hn₂ : ¬ (cm_F σe R h₀).Reachable u.1 v₂.1.swapSide := fun hr => h2y (hQy v₂ hv₂ hr)
  have hreach_u : (weldGraph (Function.update σe (.inr η) (h.trans τ))).Reachable u.1
      v₂.1.swapSide := cm_eta_reach σe _ u (by rw [hh', hhu, τv₁])
  apply cm_move σe R h₀ hR₀ hR hR' hS
    (cm_coll (cm_F σe R h₀) u.1 (h.symm y).1 u.1 (h.symm y).1)
  · intro a b hab
    exact cm_coll_adj _ _ _ _ hab
  · intro q hq
    by_cases hqu : q = u
    · rw [hqu, cm_coll_1 (SimpleGraph.Reachable.refl _), hhu, cm_coll_0 hn₁ hn₁]
      exact cm_eta_reach σe _ (h.symm y) (by rw [hh', hx, τy])
    · have hq1 : ¬ (cm_F σe R h₀).Reachable u.1 q.1 := fun hr => hqu (hPu q hq hr)
      rw [cm_coll_0 hq1 hq1]
      by_cases hqx : h q = y
      · rw [hqx, cm_coll_1 hp]
        have e : q = h.symm y := by rw [← hqx, Equiv.symm_apply_apply]
        rw [← e]
      · by_cases hqw : h q = v₂
        · rw [hqw, cm_coll_0 hn₂ hn₂]
          exact (cm_eta_reach σe _ q (by rw [hh', hqw, τv₂])).trans
            ((cm_F_reach σe R h₀ hR₀ hR' hp.symm).trans hreach_u)
        · have hq' : h q ∈ cm_unrevV R := (cm_unrevV_iff hR q).2 hq
          have hqv₁ : h q ≠ v₁ := fun e => hqu (h.injective (e.trans hhu.symm))
          have hn : ¬ (cm_F σe R h₀).Reachable u.1 (h q).1.swapSide :=
            fun hr => hqx (hQy _ hq' hr)
          rw [cm_coll_0 hn hn]
          exact cm_eta_reach σe _ q (by rw [hh', τo _ hqx hqv₁ hqw])
  · intro z hz
    by_cases hzu : (cm_F σe R h₀).Reachable u.1 z
    · exact ⟨v₂.1.swapSide, cm_val_leaf v₂, cm_coll_0 hn₂ hn₂,
        (cm_F_reach σe R h₀ hR₀ hR' hzu.symm).trans hreach_u⟩
    · exact ⟨z, hz, cm_coll_0 hzu hzu, SimpleGraph.Reachable.refl _⟩

/-- **Move M2** (rotation of the path of the value leaf of `v`, whose partner is the point `p`):
`N(u₁, v) ≤ N(u₂, v)` for unrevealed points `u₁ ≠ u₂` other than `p`. -/
private theorem cm_M2 (hR₀ : SeqCoupling.Extends R h₀) {v p u₁ u₂ : Edges n ℓ (.inr η)}
    (hv : v ∈ cm_unrevV R) (hp : p ∈ SeqCoupling.unrev R)
    (hpart : (cm_F σe R h₀).Reachable v.1.swapSide p.1) (hu₁ : u₁ ∈ SeqCoupling.unrev R)
    (hu₂ : u₂ ∈ SeqCoupling.unrev R) (h12 : u₁ ≠ u₂) (h1p : u₁ ≠ p) (h2p : u₂ ≠ p) :
    cm_N (cm_SC σe η) R u₁ v ≤ cm_N (cm_SC σe η) R u₂ v := by
  have huniq := cm_partner σe R h₀ hR₀ (Or.inr ⟨v, hv, rfl⟩) (Or.inl ⟨p, hp, rfl⟩)
    (cm_ne_sides p v) hpart
  have hPp : ∀ q ∈ SeqCoupling.unrev R, (cm_F σe R h₀).Reachable v.1.swapSide q.1 → q = p :=
    fun q hq hr => (huniq q.1 (Or.inl ⟨q, hq, rfl⟩) hr).elim
      (fun h => absurd h (cm_ne_sides q v)) Subtype.ext
  have hQv : ∀ z ∈ cm_unrevV R, (cm_F σe R h₀).Reachable v.1.swapSide z.1.swapSide → z = v :=
    fun z hz hr => (huniq _ (Or.inr ⟨z, hz, rfl⟩) hr).elim
      (fun h => Subtype.ext (cm_swapSide_inj h)) (fun h => absurd h.symm (cm_ne_sides p z))
  obtain ⟨c, c₂, c₁, cp, co⟩ : ∃ c : Equiv.Perm (Edges n ℓ (.inr η)), c u₂ = u₁ ∧ c u₁ = p ∧
      c p = u₂ ∧ ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ p → c z = z :=
    ⟨(Equiv.swap u₂ u₁).trans (Equiv.swap u₂ p),
      by simp [Equiv.swap_apply_of_ne_of_ne h12 h1p],
      by simp,
      by simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm h2p) (Ne.symm h1p)],
      fun z h1 h2 h3 => by simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]⟩
  refine cm_N_le_of_map _ (fun h => c.trans h)
    (fun h₁ h₂ he => Equiv.ext fun x => by simpa using Equiv.congr_fun he (c.symm x)) ?_
  intro h hS hR hhu
  have hh' : ∀ z, (c.trans h) z = h (c z) := fun z => rfl
  have hR' : SeqCoupling.Extends R (c.trans h) := cm_extends_trans_left hR
    (fun z hz => co z (fun e => hz (e ▸ hu₁)) (fun e => hz (e ▸ hu₂)) (fun e => hz (e ▸ hp)))
  refine ⟨?_, hR', by rw [hh', c₂, hhu]⟩
  have hpv : h p ≠ v := fun e => h1p (h.injective (hhu.trans e.symm))
  have hu₂v : h u₂ ≠ v := fun e => h12 (h.injective (hhu.trans e.symm))
  have hnp : ¬ (cm_F σe R h₀).Reachable v.1.swapSide (h p).1.swapSide :=
    fun hr => hpv (hQv _ ((cm_unrevV_iff hR p).2 hp) hr)
  have hnu₂ : ¬ (cm_F σe R h₀).Reachable v.1.swapSide (h u₂).1.swapSide :=
    fun hr => hu₂v (hQv _ ((cm_unrevV_iff hR u₂).2 hu₂) hr)
  have hreach_p : (weldGraph (Function.update σe (.inr η) (c.trans h))).Reachable p.1
      (h u₂).1.swapSide := cm_eta_reach σe _ p (by rw [hh', cp])
  apply cm_move σe R h₀ hR₀ hR hR' hS
    (cm_coll (cm_F σe R h₀) v.1.swapSide (h p).1.swapSide v.1.swapSide (h p).1.swapSide)
  · intro a b hab
    exact cm_coll_adj _ _ _ _ hab
  · intro q hq
    by_cases hqp : q = p
    · rw [hqp, cm_coll_1 hpart, cm_coll_0 hnp hnp]
    · have hq1 : ¬ (cm_F σe R h₀).Reachable v.1.swapSide q.1 := fun hr => hqp (hPp q hq hr)
      rw [cm_coll_0 hq1 hq1]
      by_cases hq₁ : q = u₁
      · rw [hq₁, hhu, cm_coll_1 (SimpleGraph.Reachable.refl _)]
        exact cm_eta_reach σe _ u₁ (by rw [hh', c₁])
      · by_cases hq₂ : q = u₂
        · rw [hq₂, cm_coll_0 hnu₂ hnu₂]
          exact (cm_eta_reach σe _ u₂ (by rw [hh', c₂, hhu])).trans
            ((cm_F_reach σe R h₀ hR₀ hR' hpart).trans hreach_p)
        · have hqv : h q ≠ v := fun e => hq₁ (h.injective (e.trans hhu.symm))
          have hn : ¬ (cm_F σe R h₀).Reachable v.1.swapSide (h q).1.swapSide :=
            fun hr => hqv (hQv _ ((cm_unrevV_iff hR q).2 hq) hr)
          rw [cm_coll_0 hn hn]
          exact cm_eta_reach σe _ q (by rw [hh', co q hq₁ hq₂ hqp])
  · intro z hz
    by_cases hzv : (cm_F σe R h₀).Reachable v.1.swapSide z
    · exact ⟨(h u₂).1.swapSide, cm_val_leaf _, cm_coll_0 hnu₂ hnu₂,
        (cm_F_reach σe R h₀ hR₀ hR' (hzv.symm.trans hpart)).trans hreach_p⟩
    · exact ⟨z, hz, cm_coll_0 hzv hzv, SimpleGraph.Reachable.refl _⟩

/-- **Move M3** (reversal of a path joining the value leaves of `v` and `w`):
`N(u, v) ≤ N(u, w)`. -/
private theorem cm_M3 (hR₀ : SeqCoupling.Extends R h₀) {u v w : Edges n ℓ (.inr η)}
    (hv : v ∈ cm_unrevV R) (hw : w ∈ cm_unrevV R)
    (hpart : (cm_F σe R h₀).Reachable v.1.swapSide w.1.swapSide) :
    cm_N (cm_SC σe η) R u v ≤ cm_N (cm_SC σe η) R u w := by
  refine cm_N_le_of_map _ (fun h => h.trans (Equiv.swap v w))
    (fun h₁ h₂ he => Equiv.ext fun x => (Equiv.swap v w).injective (Equiv.congr_fun he x)) ?_
  intro h hS hR hhu
  have hh' : ∀ z, (h.trans (Equiv.swap v w)) z = Equiv.swap v w (h z) := fun z => rfl
  have hR' : SeqCoupling.Extends R (h.trans (Equiv.swap v w)) := cm_extends_trans hR
    (fun z hz => Equiv.swap_apply_of_ne_of_ne (fun e => hz (e ▸ hv)) (fun e => hz (e ▸ hw)))
  refine ⟨?_, hR', by rw [hh', hhu, Equiv.swap_apply_left]⟩
  apply cm_move σe R h₀ hR₀ hR hR' hS id
  · intro a b _
    exact Or.inr ⟨rfl, rfl⟩
  · intro q _
    simp only [id]
    by_cases hqv : h q = v
    · rw [hqv]
      exact (cm_eta_reach σe _ q (by rw [hh', hqv, Equiv.swap_apply_left])).trans
        (cm_F_reach σe R h₀ hR₀ hR' hpart.symm)
    · by_cases hqw : h q = w
      · rw [hqw]
        exact (cm_eta_reach σe _ q (by rw [hh', hqw, Equiv.swap_apply_right])).trans
          (cm_F_reach σe R h₀ hR₀ hR' hpart)
      · exact cm_eta_reach σe _ q (by rw [hh', Equiv.swap_apply_of_ne_of_ne hqv hqw])
  · intro z hz
    exact ⟨z, hz, rfl, SimpleGraph.Reachable.refl _⟩

/-- **Move M4** (exchange of two paths joining value leaves, `v₁ — w₁` and `v₂ — w₂`):
`N(u, v₁) ≤ N(u, v₂)`. -/
private theorem cm_M4 (hR₀ : SeqCoupling.Extends R h₀) {u v₁ w₁ v₂ w₂ : Edges n ℓ (.inr η)}
    (hv₁ : v₁ ∈ cm_unrevV R) (hw₁ : w₁ ∈ cm_unrevV R) (hv₂ : v₂ ∈ cm_unrevV R)
    (hw₂ : w₂ ∈ cm_unrevV R) (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂)
    (hp₁ : (cm_F σe R h₀).Reachable v₁.1.swapSide w₁.1.swapSide)
    (hp₂ : (cm_F σe R h₀).Reachable v₂.1.swapSide w₂.1.swapSide)
    (hn : ¬ (cm_F σe R h₀).Reachable v₁.1.swapSide v₂.1.swapSide) :
    cm_N (cm_SC σe η) R u v₁ ≤ cm_N (cm_SC σe η) R u v₂ := by
  have hne : ∀ {a b : Edges n ℓ (.inr η)}, a ≠ b → b.1.swapSide ≠ a.1.swapSide :=
    fun hab he => hab (Subtype.ext (cm_swapSide_inj he.symm))
  have hu₁ := cm_partner σe R h₀ hR₀ (Or.inr ⟨v₁, hv₁, rfl⟩) (Or.inr ⟨w₁, hw₁, rfl⟩) (hne h1) hp₁
  have hu₂ := cm_partner σe R h₀ hR₀ (Or.inr ⟨v₂, hv₂, rfl⟩) (Or.inr ⟨w₂, hw₂, rfl⟩) (hne h2) hp₂
  have hP₁ : ∀ q ∈ SeqCoupling.unrev R, ¬ (cm_F σe R h₀).Reachable v₁.1.swapSide q.1 :=
    fun q hq hr => (hu₁ q.1 (Or.inl ⟨q, hq, rfl⟩) hr).elim (cm_ne_sides q v₁) (cm_ne_sides q w₁)
  have hP₂ : ∀ q ∈ SeqCoupling.unrev R, ¬ (cm_F σe R h₀).Reachable v₂.1.swapSide q.1 :=
    fun q hq hr => (hu₂ q.1 (Or.inl ⟨q, hq, rfl⟩) hr).elim (cm_ne_sides q v₂) (cm_ne_sides q w₂)
  have hQ₁ : ∀ z ∈ cm_unrevV R, (cm_F σe R h₀).Reachable v₁.1.swapSide z.1.swapSide →
      z = v₁ ∨ z = w₁ := fun z hz hr => (hu₁ _ (Or.inr ⟨z, hz, rfl⟩) hr).imp
        (fun h => Subtype.ext (cm_swapSide_inj h)) (fun h => Subtype.ext (cm_swapSide_inj h))
  have hQ₂ : ∀ z ∈ cm_unrevV R, (cm_F σe R h₀).Reachable v₂.1.swapSide z.1.swapSide →
      z = v₂ ∨ z = w₂ := fun z hz hr => (hu₂ _ (Or.inr ⟨z, hz, rfl⟩) hr).imp
        (fun h => Subtype.ext (cm_swapSide_inj h)) (fun h => Subtype.ext (cm_swapSide_inj h))
  have d1 : v₁ ≠ v₂ := fun e => hn (by rw [e])
  have d2 : v₁ ≠ w₂ := fun e => hn (by rw [e]; exact hp₂.symm)
  have d3 : w₁ ≠ v₂ := fun e => hn (hp₁.trans (by rw [e]))
  have d4 : w₁ ≠ w₂ := fun e => hn (hp₁.trans (by rw [e]; exact hp₂.symm))
  obtain ⟨τ, τv₁, τv₂, τw₁, τw₂, τo⟩ : ∃ τ : Equiv.Perm (Edges n ℓ (.inr η)), τ v₁ = v₂ ∧
      τ v₂ = v₁ ∧ τ w₁ = w₂ ∧ τ w₂ = w₁ ∧
      ∀ z, z ≠ v₁ → z ≠ v₂ → z ≠ w₁ → z ≠ w₂ → τ z = z :=
    ⟨(Equiv.swap v₁ v₂).trans (Equiv.swap w₁ w₂),
      by simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm d3) h2],
      by simp [Equiv.swap_apply_of_ne_of_ne h1 d2],
      by simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) d3],
      by simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm d2) (Ne.symm h2)],
      fun z e1 e2 e3 e4 => by simp [Equiv.swap_apply_of_ne_of_ne, e1, e2, e3, e4]⟩
  refine cm_N_le_of_map _ (fun h => h.trans τ)
    (fun h₁ h₂ he => Equiv.ext fun x => τ.injective (Equiv.congr_fun he x)) ?_
  intro h hS hR hhu
  have hh' : ∀ z, (h.trans τ) z = τ (h z) := fun z => rfl
  have hR' : SeqCoupling.Extends R (h.trans τ) := cm_extends_trans hR
    (fun z hz => τo z (fun e => hz (e ▸ hv₁)) (fun e => hz (e ▸ hv₂)) (fun e => hz (e ▸ hw₁))
      (fun e => hz (e ▸ hw₂)))
  refine ⟨?_, hR', by rw [hh', hhu, τv₁]⟩
  have ha₁ : h (h.symm v₁) = v₁ := h.apply_symm_apply v₁
  have ha₂ : h (h.symm v₂) = v₂ := h.apply_symm_apply v₂
  have ha₁U : h.symm v₁ ∈ SeqCoupling.unrev R :=
    (cm_unrevV_iff hR _).1 (by rw [ha₁]; exact hv₁)
  have ha₂U : h.symm v₂ ∈ SeqCoupling.unrev R :=
    (cm_unrevV_iff hR _).1 (by rw [ha₂]; exact hv₂)
  apply cm_move σe R h₀ hR₀ hR hR' hS
    (cm_coll (cm_F σe R h₀) v₁.1.swapSide v₂.1.swapSide v₂.1.swapSide v₁.1.swapSide)
  · intro a b hab
    exact cm_coll_adj _ _ _ _ hab
  · intro q hq
    rw [cm_coll_0 (hP₁ q hq) (hP₂ q hq)]
    by_cases e1 : h q = v₁
    · rw [e1, cm_coll_1 (SimpleGraph.Reachable.refl _)]
      exact cm_eta_reach σe _ q (by rw [hh', e1, τv₁])
    by_cases e2 : h q = w₁
    · rw [e2, cm_coll_1 hp₁]
      exact (cm_eta_reach σe _ q (by rw [hh', e2, τw₁])).trans
        (cm_F_reach σe R h₀ hR₀ hR' hp₂.symm)
    by_cases e3 : h q = v₂
    · rw [e3, cm_coll_2 hn (SimpleGraph.Reachable.refl _)]
      exact cm_eta_reach σe _ q (by rw [hh', e3, τv₂])
    by_cases e4 : h q = w₂
    · have hn' : ¬ (cm_F σe R h₀).Reachable v₁.1.swapSide w₂.1.swapSide :=
        fun hr => hn (hr.trans hp₂.symm)
      rw [e4, cm_coll_2 hn' hp₂]
      exact (cm_eta_reach σe _ q (by rw [hh', e4, τw₂])).trans
        (cm_F_reach σe R h₀ hR₀ hR' hp₁.symm)
    have hq' := (cm_unrevV_iff hR q).2 hq
    have n1 : ¬ (cm_F σe R h₀).Reachable v₁.1.swapSide (h q).1.swapSide :=
      fun hr => (hQ₁ _ hq' hr).elim e1 e2
    have n2 : ¬ (cm_F σe R h₀).Reachable v₂.1.swapSide (h q).1.swapSide :=
      fun hr => (hQ₂ _ hq' hr).elim e3 e4
    rw [cm_coll_0 n1 n2]
    exact cm_eta_reach σe _ q (by rw [hh', τo _ e1 e3 e2 e4])
  · intro z hz
    by_cases hz1 : (cm_F σe R h₀).Reachable v₁.1.swapSide z
    · exact ⟨(h.symm v₂).1, cm_pt_leaf _, cm_coll_0 (hP₁ _ ha₂U) (hP₂ _ ha₂U),
        (cm_F_reach σe R h₀ hR₀ hR' hz1.symm).trans
          (cm_eta_reach σe _ (h.symm v₂) (by rw [hh', ha₂, τv₂])).symm⟩
    · by_cases hz2 : (cm_F σe R h₀).Reachable v₂.1.swapSide z
      · exact ⟨(h.symm v₁).1, cm_pt_leaf _, cm_coll_0 (hP₁ _ ha₁U) (hP₂ _ ha₁U),
          (cm_F_reach σe R h₀ hR₀ hR' hz2.symm).trans
            (cm_eta_reach σe _ (h.symm v₁) (by rw [hh', ha₁, τv₁])).symm⟩
      · exact ⟨z, hz, cm_coll_0 hz1 hz2, SimpleGraph.Reachable.refl _⟩

/-! ### Part 7: the count -/

/-- **Case 1**: the partner of the point `u` is the value leaf of `y`. Then `N(u, y) = 0` and
`N(u, ·)` is constant on the other `r − 1` values, so `(r − 1) N(u, v) ≤ N`. -/
private theorem cm_case1 (hR₀ : SeqCoupling.Extends R h₀)
    (hr : 2 ≤ (SeqCoupling.unrev R).card) {u y : Edges n ℓ (.inr η)}
    (hu : u ∈ SeqCoupling.unrev R) (hy : y ∈ cm_unrevV R)
    (hp : (cm_F σe R h₀).Reachable u.1 y.1.swapSide) (v : Edges n ℓ (.inr η)) :
    ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u v ≤ cm_T (cm_SC σe η) R := by
  by_cases hv : v ∈ cm_unrevV R
  · by_cases hvy : v = y
    · rw [hvy, cm_closure σe R h₀ hR₀ hr hu hy hp]
      simp
    · calc ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u v
          = ((cm_unrevV R).erase y).card • cm_N (cm_SC σe η) R u v := by
            rw [Finset.card_erase_of_mem hy, cm_card_unrevV hR₀, smul_eq_mul]
        _ ≤ ∑ v' ∈ (cm_unrevV R).erase y, cm_N (cm_SC σe η) R u v' := by
            apply Finset.card_nsmul_le_sum
            intro v' hv'
            rw [Finset.mem_erase] at hv'
            by_cases e : v' = v
            · rw [e]
            · exact cm_M1 σe R h₀ hR₀ hu hy hp hv hv'.2 (Ne.symm e) hvy hv'.1
        _ ≤ ∑ v' ∈ cm_unrevV R, cm_N (cm_SC σe η) R u v' :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ = cm_T (cm_SC σe η) R := cm_sum_N_val _ hu
  · rw [cm_N_eq_zero _ hu hv]
    simp

/-- **Case 2**: the partner of the value leaf of `v` is the point `p ≠ u`. Then `N(p, v) = 0`
and `N(·, v)` is constant on the other `r − 1` points, so `(r − 1) N(u, v) = N`. -/
private theorem cm_case2 (hR₀ : SeqCoupling.Extends R h₀)
    (hr : 2 ≤ (SeqCoupling.unrev R).card) {v p u : Edges n ℓ (.inr η)}
    (hv : v ∈ cm_unrevV R) (hp : p ∈ SeqCoupling.unrev R)
    (hpart : (cm_F σe R h₀).Reachable v.1.swapSide p.1) (hu : u ∈ SeqCoupling.unrev R)
    (hup : u ≠ p) :
    ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u v = cm_T (cm_SC σe η) R := by
  rw [← cm_sum_N_pt _ hv, ← Finset.add_sum_erase _ _ hp,
    cm_closure σe R h₀ hR₀ hr hp hv hpart.symm, zero_add]
  have hc : ∀ u' ∈ (SeqCoupling.unrev R).erase p,
      cm_N (cm_SC σe η) R u' v = cm_N (cm_SC σe η) R u v := by
    intro u' hu'
    rw [Finset.mem_erase] at hu'
    by_cases e : u' = u
    · rw [e]
    · exact le_antisymm (cm_M2 σe R h₀ hR₀ hv hp hpart hu'.2 hu e hu'.1 hup)
        (cm_M2 σe R h₀ hR₀ hv hp hpart hu hu'.2 (Ne.symm e) hup hu'.1)
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul]

/-- **The count** (73): `(r − 1) N(u, v) ≤ N` whenever some bijection extends `R`. -/
private theorem cm_count (hR₀ : SeqCoupling.Extends R h₀)
    (hr : 2 ≤ (SeqCoupling.unrev R).card) {u : Edges n ℓ (.inr η)}
    (hu : u ∈ SeqCoupling.unrev R) (v : Edges n ℓ (.inr η)) :
    ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u v ≤ cm_T (cm_SC σe η) R := by
  classical
  obtain ⟨e', he', hne, hreach, huniq⟩ := cm_path σe R h₀ hR₀ (Or.inl ⟨u, hu, rfl⟩)
  rcases he' with ⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩
  swap
  · exact cm_case1 σe R h₀ hR₀ hr hu hy hreach v
  -- the partner of `u` is a point: no value leaf is joined to `u`
  have hnoQ : ∀ z ∈ cm_unrevV R, ¬ (cm_F σe R h₀).Reachable u.1 z.1.swapSide :=
    fun z hz hr' => (huniq _ (Or.inr ⟨z, hz, rfl⟩) hr').elim
      (fun h => cm_ne_sides u z h.symm) (fun h => cm_ne_sides p z h.symm)
  by_cases hv : v ∈ cm_unrevV R
  swap
  · rw [cm_N_eq_zero _ hu hv]
    simp
  obtain ⟨e'', he'', hne', hreach', huniq'⟩ := cm_path σe R h₀ hR₀ (Or.inr ⟨v, hv, rfl⟩)
  rcases he'' with ⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩
  · have hqu : u ≠ q := fun e => hnoQ v hv (by rw [e]; exact hreach'.symm)
    exact (cm_case2 σe R h₀ hR₀ hr hv hq hreach' hu hqu).le
  -- **Case 3**: `u` is a point–point end and `v` a value–value end
  have hvw : v ≠ w := fun e => hne' (by rw [e])
  set A := (cm_unrevV R).filter
    (fun z => ∃ q ∈ SeqCoupling.unrev R, (cm_F σe R h₀).Reachable z.1.swapSide q.1) with hA
  set B := (cm_unrevV R).filter
    (fun z => ¬ ∃ q ∈ SeqCoupling.unrev R, (cm_F σe R h₀).Reachable z.1.swapSide q.1) with hB
  have hAeq : ∀ z ∈ A, ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u z =
      cm_T (cm_SC σe η) R := by
    intro z hz
    rw [hA, Finset.mem_filter] at hz
    obtain ⟨hzV, q, hq, hzq⟩ := hz
    have hqu : u ≠ q := fun e => hnoQ z hzV (by rw [e]; exact hzq.symm)
    exact cm_case2 σe R h₀ hR₀ hr hzV hq hzq hu hqu
  have hBge : ∀ z ∈ B, cm_N (cm_SC σe η) R u v ≤ cm_N (cm_SC σe η) R u z := by
    intro z hz
    rw [hB, Finset.mem_filter] at hz
    obtain ⟨hzV, hzn⟩ := hz
    obtain ⟨e₃, he₃, hne₃, hr₃, -⟩ := cm_path σe R h₀ hR₀ (Or.inr ⟨z, hzV, rfl⟩)
    rcases he₃ with ⟨q, hq, rfl⟩ | ⟨z', hz', rfl⟩
    · exact absurd ⟨q, hq, hr₃⟩ hzn
    · by_cases hzv : z = v
      · rw [hzv]
      by_cases hzw : z = w
      · rw [hzw]
        exact cm_M3 σe R h₀ hR₀ hv hw hreach'
      have hnr : ¬ (cm_F σe R h₀).Reachable v.1.swapSide z.1.swapSide := fun hr' =>
        (huniq' _ (Or.inr ⟨z, hzV, rfl⟩) hr').elim
          (fun h => hzv (Subtype.ext (cm_swapSide_inj h)))
          (fun h => hzw (Subtype.ext (cm_swapSide_inj h)))
      have hzz' : z ≠ z' := fun e => hne₃ (by rw [e])
      exact cm_M4 σe R h₀ hR₀ hv hw hzV hz' hvw hzz' hreach' hr₃ hnr
  have hvB : v ∈ B := by
    rw [hB, Finset.mem_filter]
    refine ⟨hv, ?_⟩
    rintro ⟨q, hq, hr'⟩
    rcases huniq' q.1 (Or.inl ⟨q, hq, rfl⟩) hr' with h | h
    · exact cm_ne_sides q v h
    · exact cm_ne_sides q w h
  have hsplit : ∑ z ∈ cm_unrevV R, cm_N (cm_SC σe η) R u z =
      ∑ z ∈ A, cm_N (cm_SC σe η) R u z + ∑ z ∈ B, cm_N (cm_SC σe η) R u z :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcardAB : A.card + B.card = (SeqCoupling.unrev R).card := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, cm_card_unrevV hR₀]
  have hT := cm_sum_N_val (cm_SC σe η) hu
  have h1 : ((SeqCoupling.unrev R).card - 1) * ∑ z ∈ A, cm_N (cm_SC σe η) R u z =
      A.card * cm_T (cm_SC σe η) R := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hAeq, Finset.sum_const, smul_eq_mul]
  have h2 : B.card * cm_N (cm_SC σe η) R u v ≤ ∑ z ∈ B, cm_N (cm_SC σe η) R u z := by
    have := Finset.card_nsmul_le_sum B (fun z => cm_N (cm_SC σe η) R u z) _ hBge
    simpa using this
  have hk : 1 ≤ B.card := Finset.card_pos.2 ⟨v, hvB⟩
  -- arithmetic: `(r − 1) N = |A| N + (r − 1) ∑_B ≥ |A| N + (r − 1) |B| c`
  obtain ⟨s, hs⟩ : ∃ s, (SeqCoupling.unrev R).card = s + 1 := ⟨_, (Nat.sub_add_cancel
    (by omega : 1 ≤ (SeqCoupling.unrev R).card)).symm⟩
  rw [hs, Nat.add_sub_cancel] at h1 ⊢
  rw [hs] at hcardAB
  set T := cm_T (cm_SC σe η) R
  set c := cm_N (cm_SC σe η) R u v
  set SA := ∑ z ∈ A, cm_N (cm_SC σe η) R u z
  set SB := ∑ z ∈ B, cm_N (cm_SC σe η) R u z
  have hTs : T = SA + SB := hT.symm.trans hsplit
  have e1 : s * T = A.card * T + s * SB := by
    conv_lhs => rw [hTs]
    rw [mul_add, h1]
  by_contra hcon
  have hcon' : T + 1 ≤ s * c := by omega
  have e2 : B.card * (T + 1) ≤ B.card * (s * c) := Nat.mul_le_mul_left _ hcon'
  have e3 : s * (B.card * c) ≤ s * SB := Nat.mul_le_mul_left _ h2
  have e4 : A.card * T + B.card * T = s * T + T := by
    rw [← add_mul, hcardAB, add_mul, one_mul]
  nlinarith

end Weld

/-! ### The theorem -/

/-- **The conditional marginal estimate [WT26, (73)] for single-cycle welds**, conditioned on the
two other weld classes (and on the tree classes, which do not matter): among the permutations `h`
of the weld class of color `η` that make the weld a single cycle, conditioned on any record of
revealed values with `r ≥ 2` unrevealed points, an unrevealed point takes any given value with
probability at most `1/(r − 1)`. -/
private theorem cm_condMarginalBound (_hn : 2 ≤ n) (σe : EdgePerm n ℓ) (η : Color) :
    SeqCoupling.CondMarginalBound (fun h : Equiv.Perm (Edges n ℓ (.inr η)) =>
      if IsSingleCycle (Function.update σe (.inr η) h) then (1 : ℝ) else 0) := by
  intro R u v hu hr
  have hW : ∀ R' : Finset (Edges n ℓ (.inr η) × Edges n ℓ (.inr η)),
      SeqCoupling.recW (fun h : Equiv.Perm (Edges n ℓ (.inr η)) =>
        if IsSingleCycle (Function.update σe (.inr η) h) then (1 : ℝ) else 0) R' =
        (cm_T (cm_SC σe η) R' : ℝ) := by
    intro R'
    unfold SeqCoupling.recW cm_T
    rw [Finset.sum_boole, Finset.filter_filter]
    refine congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_bij (fun h _ => h) ?_ ?_ ?_)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨hh.2, hh.1⟩
    · intro a _ b _ hab
      exact hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hb.2, hb.1⟩,
        rfl⟩
  have hTN : cm_T (cm_SC σe η) (insert (u, v) R) = cm_N (cm_SC σe η) R u v := by
    unfold cm_T cm_N
    congr 1
    apply Finset.filter_congr
    intro h _
    rw [cm_extends_insert]
  rw [hW, hW, hTN]
  have key : ((SeqCoupling.unrev R).card - 1) * cm_N (cm_SC σe η) R u v ≤
      cm_T (cm_SC σe η) R := by
    by_cases hex : ∃ h₀ : Equiv.Perm (Edges n ℓ (.inr η)), SeqCoupling.Extends R h₀
    · obtain ⟨h₀, hR₀⟩ := hex
      exact cm_count σe R h₀ hR₀ hr hu v
    · have hN : cm_N (cm_SC σe η) R u v = 0 := by
        unfold cm_N
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro h - ⟨-, hR, -⟩
        exact hex ⟨h, hR⟩
      rw [hN]
      simp
  have hc : ((SeqCoupling.unrev R).card : ℝ) - 1 = (((SeqCoupling.unrev R).card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc]
  exact_mod_cast key

end CondMarginal

section CouplingProof
/-! ### The kernel of a weight -/

open Classical in
/-- The sequential-coupling kernel of a weight (`exists_seqKernel`), and the identity kernel if
the hypotheses fail. -/
private noncomputable def cp_ker {E : Type} [Fintype E] [DecidableEq E]
    (w : Equiv.Perm E → ℝ) : Equiv.Perm E → Equiv.Perm E → ℝ :=
  if h : (∀ g, 0 ≤ w g) ∧ SeqCoupling.CondMarginalBound w then
    Classical.choose (SeqCoupling.exists_seqKernel w h.1 h.2)
  else fun g g' => if g' = g then 1 else 0

/-- The properties of `cp_ker` under the hypotheses of `exists_seqKernel`. -/
private theorem cp_ker_spec {E : Type} [Fintype E] [DecidableEq E] (w : Equiv.Perm E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hH : SeqCoupling.CondMarginalBound w) :
    (∀ g, ∑ h, w h * cp_ker w h g = (∑ h, w h) / Fintype.card (Equiv.Perm E)) ∧
      ∀ h, 0 < w h → ∀ x : E,
        ∑ g, (if g x = h x then 0 else cp_ker w h g) ≤ SeqCoupling.seqBound (Fintype.card E) := by
  have hh : (∀ g, 0 ≤ w g) ∧ SeqCoupling.CondMarginalBound w := ⟨hw, hH⟩
  have e : cp_ker w = Classical.choose (SeqCoupling.exists_seqKernel w hw hH) := by
    unfold cp_ker
    split_ifs
    rfl
  rw [e]
  exact (Classical.choose_spec (SeqCoupling.exists_seqKernel w hw hH)).2.2

/-- `cp_ker` is nonnegative. -/
private theorem cp_ker_nonneg {E : Type} [Fintype E] [DecidableEq E] (w : Equiv.Perm E → ℝ)
    (h g : Equiv.Perm E) : 0 ≤ cp_ker w h g := by
  unfold cp_ker
  split_ifs with hh
  · exact (Classical.choose_spec (SeqCoupling.exists_seqKernel w hh.1 hh.2)).1 h g
  · positivity

/-- The rows of `cp_ker` sum to one. -/
private theorem cp_ker_sum {E : Type} [Fintype E] [DecidableEq E] (w : Equiv.Perm E → ℝ)
    (h : Equiv.Perm E) : ∑ g, cp_ker w h g = 1 := by
  unfold cp_ker
  split_ifs with hh
  · exact (Classical.choose_spec (SeqCoupling.exists_seqKernel w hh.1 hh.2)).2.1 h
  · simp

/-- The conditional marginal bound is closed under finite sums. -/
private theorem cp_cmb_sum {E : Type} [Fintype E] [DecidableEq E] {ι : Type} (s : Finset ι)
    (w : ι → Equiv.Perm E → ℝ) (hw : ∀ i ∈ s, SeqCoupling.CondMarginalBound (w i)) :
    SeqCoupling.CondMarginalBound (fun h => ∑ i ∈ s, w i h) := by
  intro R u v hu hr
  have key : ∀ R', SeqCoupling.recW (fun h => ∑ i ∈ s, w i h) R' =
      ∑ i ∈ s, SeqCoupling.recW (w i) R' := by
    intro R'
    unfold SeqCoupling.recW
    exact Finset.sum_comm
  rw [key, key, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hw i hi R u v hu hr

/-! ### The three weights -/

/-- The weight of color `0` in the context `τ`: the single-cycle indicator. -/
private noncomputable def cp_w0 (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ :=
  if IsSingleCycle (Function.update τ (.inr 0) h) then 1 else 0

/-- The weight of color `1` in the context `τ`: color `0` summed out. -/
private noncomputable def cp_w1 (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 1))) : ℝ :=
  ∑ x, cp_w0 (Function.update τ (.inr 1) h) x

/-- The weight of color `2` in the context `τ`: colors `0` and `1` summed out. -/
private noncomputable def cp_w2 (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 2))) : ℝ :=
  ∑ x, cp_w1 (Function.update τ (.inr 2) h) x

/-- The weld classes `0`, `1`, `2` are distinct. -/
private theorem cp_ne01 : (.inr 0 : EdgeClass ℓ) ≠ .inr 1 := by simp

/-- The weld classes `0`, `1`, `2` are distinct. -/
private theorem cp_ne02 : (.inr 0 : EdgeClass ℓ) ≠ .inr 2 := by simp

/-- The weld classes `0`, `1`, `2` are distinct. -/
private theorem cp_ne12 : (.inr 1 : EdgeClass ℓ) ≠ .inr 2 := by simp

/-- `cp_w0` ignores the class `0` of the context. -/
private theorem cp_w0_upd0 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 0))) :
    cp_w0 (Function.update τ (.inr 0) y) = cp_w0 τ := by
  funext h
  simp only [cp_w0, Function.update_idem]

/-- `cp_w1` ignores the class `0` of the context. -/
private theorem cp_w1_upd0 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 0))) :
    cp_w1 (Function.update τ (.inr 0) y) = cp_w1 τ := by
  funext h
  simp only [cp_w1, Function.update_comm cp_ne01, cp_w0_upd0]

/-- `cp_w1` ignores the class `1` of the context. -/
private theorem cp_w1_upd1 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 1))) :
    cp_w1 (Function.update τ (.inr 1) y) = cp_w1 τ := by
  funext h
  simp only [cp_w1, Function.update_idem]

/-- `cp_w2` ignores the class `0` of the context. -/
private theorem cp_w2_upd0 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 0))) :
    cp_w2 (Function.update τ (.inr 0) y) = cp_w2 τ := by
  funext h
  simp only [cp_w2, Function.update_comm cp_ne02, cp_w1_upd0]

/-- `cp_w2` ignores the class `1` of the context. -/
private theorem cp_w2_upd1 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 1))) :
    cp_w2 (Function.update τ (.inr 1) y) = cp_w2 τ := by
  funext h
  simp only [cp_w2, Function.update_comm cp_ne12, cp_w1_upd1]

/-- `cp_w2` ignores the class `2` of the context. -/
private theorem cp_w2_upd2 (τ : EdgePerm n ℓ) (y : Equiv.Perm (Edges n ℓ (.inr 2))) :
    cp_w2 (Function.update τ (.inr 2) y) = cp_w2 τ := by
  funext h
  simp only [cp_w2, Function.update_idem]

/-- `cp_w0` is nonnegative. -/
private theorem cp_w0_nonneg (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 0))) :
    0 ≤ cp_w0 τ h := by
  unfold cp_w0
  split_ifs <;> norm_num

/-- `cp_w1` is nonnegative. -/
private theorem cp_w1_nonneg (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 1))) :
    0 ≤ cp_w1 τ h :=
  Finset.sum_nonneg fun _ _ => cp_w0_nonneg _ _

/-- `cp_w2` is nonnegative. -/
private theorem cp_w2_nonneg (τ : EdgePerm n ℓ) (h : Equiv.Perm (Edges n ℓ (.inr 2))) :
    0 ≤ cp_w2 τ h :=
  Finset.sum_nonneg fun _ _ => cp_w1_nonneg _ _

/-- `cp_w0` has the conditional marginal bound. -/
private theorem cp_w0_cmb (hn : 2 ≤ n) (τ : EdgePerm n ℓ) :
    SeqCoupling.CondMarginalBound (cp_w0 τ) :=
  cm_condMarginalBound hn τ 0

/-- `cp_w1` has the conditional marginal bound. -/
private theorem cp_w1_cmb (hn : 2 ≤ n) (τ : EdgePerm n ℓ) :
    SeqCoupling.CondMarginalBound (cp_w1 τ) := by
  have e : cp_w1 τ = fun h => ∑ x ∈ Finset.univ, (fun h' : Equiv.Perm (Edges n ℓ (.inr 1)) =>
      if IsSingleCycle (Function.update (Function.update τ (.inr 0) x) (.inr 1) h') then
        (1 : ℝ) else 0) h := by
    funext h
    simp only [cp_w1, cp_w0, Function.update_comm cp_ne01]
  rw [e]
  exact cp_cmb_sum _ _ fun x _ => cm_condMarginalBound hn _ 1

/-- `cp_w2` has the conditional marginal bound. -/
private theorem cp_w2_cmb (hn : 2 ≤ n) (τ : EdgePerm n ℓ) :
    SeqCoupling.CondMarginalBound (cp_w2 τ) := by
  have e : cp_w2 τ = fun h => ∑ x1 ∈ Finset.univ, (fun h' : Equiv.Perm (Edges n ℓ (.inr 2)) =>
      ∑ x0 ∈ Finset.univ, (fun h'' : Equiv.Perm (Edges n ℓ (.inr 2)) =>
        if IsSingleCycle (Function.update (Function.update (Function.update τ (.inr 0) x0)
          (.inr 1) x1) (.inr 2) h'') then (1 : ℝ) else 0) h') h := by
    funext h
    simp only [cp_w2, cp_w1, cp_w0]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x0 _ => ?_
    rw [Function.update_comm cp_ne12, Function.update_comm cp_ne02,
      Function.update_comm cp_ne01]
  rw [e]
  exact cp_cmb_sum _ _ fun x1 _ => cp_cmb_sum _ _ fun x0 _ => cm_condMarginalBound hn _ 2

/-- `cp_w0` is `1` at the class `0` of a single-cycle context. -/
private theorem cp_w0_self {τ : EdgePerm n ℓ} (hτ : IsSingleCycle τ) :
    cp_w0 τ (τ (.inr 0)) = 1 := by
  simp [cp_w0, hτ]

/-- `cp_w1` is at least `1` at the class `1` of a single-cycle context. -/
private theorem cp_w1_self {τ : EdgePerm n ℓ} (hτ : IsSingleCycle τ) :
    1 ≤ cp_w1 τ (τ (.inr 1)) := by
  rw [cp_w1, Function.update_eq_self, ← cp_w0_self hτ]
  exact Finset.single_le_sum (fun x _ => cp_w0_nonneg τ x) (Finset.mem_univ _)

/-- `cp_w2` is at least `1` at the class `2` of a single-cycle context. -/
private theorem cp_w2_self {τ : EdgePerm n ℓ} (hτ : IsSingleCycle τ) :
    1 ≤ cp_w2 τ (τ (.inr 2)) := by
  rw [cp_w2, Function.update_eq_self]
  exact (cp_w1_self hτ).trans
    (Finset.single_le_sum (fun x _ => cp_w1_nonneg τ x) (Finset.mem_univ _))

/-- The weight of color `η` in the context `τ`. -/
private noncomputable def cp_w (τ : EdgePerm n ℓ) :
    (η : Color) → Equiv.Perm (Edges n ℓ (.inr η)) → ℝ
  | 0 => cp_w0 τ
  | 1 => cp_w1 τ
  | 2 => cp_w2 τ

/-- Every color is `0`, `1` or `2`. -/
private theorem cp_color_cases (η : Color) : η = 0 ∨ η = 1 ∨ η = 2 := by
  revert η; decide

/-- `cp_w` is nonnegative. -/
private theorem cp_w_nonneg (τ : EdgePerm n ℓ) (η : Color)
    (h : Equiv.Perm (Edges n ℓ (.inr η))) : 0 ≤ cp_w τ η h := by
  obtain rfl | rfl | rfl := cp_color_cases η
  exacts [cp_w0_nonneg τ h, cp_w1_nonneg τ h, cp_w2_nonneg τ h]

/-- `cp_w` has the conditional marginal bound. -/
private theorem cp_w_cmb (hn : 2 ≤ n) (τ : EdgePerm n ℓ) (η : Color) :
    SeqCoupling.CondMarginalBound (cp_w τ η) := by
  obtain rfl | rfl | rfl := cp_color_cases η
  exacts [cp_w0_cmb hn τ, cp_w1_cmb hn τ, cp_w2_cmb hn τ]

/-- `cp_w` is positive at the classes of a single-cycle context. -/
private theorem cp_w_pos {τ : EdgePerm n ℓ} (hτ : IsSingleCycle τ) (η : Color) :
    0 < cp_w τ η (τ (.inr η)) := by
  obtain rfl | rfl | rfl := cp_color_cases η
  · change 0 < cp_w0 τ (τ (.inr 0))
    rw [cp_w0_self hτ]
    norm_num
  · exact lt_of_lt_of_le one_pos (cp_w1_self hτ)
  · exact lt_of_lt_of_le one_pos (cp_w2_self hτ)

/-! ### The kernel on inputs -/

/-- The factor of the kernel at the class `b`, in the context `τ`: the identity on tree classes,
the sequential coupling on weld classes. -/
private noncomputable def cp_k (τ : EdgePerm n ℓ) :
    (b : EdgeClass ℓ) → Equiv.Perm (Edges n ℓ b) → Equiv.Perm (Edges n ℓ b) → ℝ
  | .inl _ => fun h g => if g = h then 1 else 0
  | .inr η => cp_ker (cp_w τ η)

/-- `cp_k` is nonnegative. -/
private theorem cp_k_nonneg (τ : EdgePerm n ℓ) (b : EdgeClass ℓ)
    (h g : Equiv.Perm (Edges n ℓ b)) : 0 ≤ cp_k τ b h g := by
  rcases b with k | η
  · change 0 ≤ (if g = h then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · exact cp_ker_nonneg _ h g

/-- The rows of `cp_k` sum to one. -/
private theorem cp_k_sum (τ : EdgePerm n ℓ) (b : EdgeClass ℓ) (h : Equiv.Perm (Edges n ℓ b)) :
    ∑ g, cp_k τ b h g = 1 := by
  rcases b with k | η
  · change ∑ g, (if g = h then (1 : ℝ) else 0) = 1
    simp
  · exact cp_ker_sum _ h

/-- **The coupling kernel** from the `D_sing` input `σ'` to the `D_prod` input `σ`: the label
permutation and the tree classes are copied, and each weld class is coupled sequentially. -/
private noncomputable def cp_K (σ' σ : WTInput n ℓ) : ℝ :=
  if σ.1 = σ'.1 then ∏ b, cp_k σ'.2 b (σ'.2 b) (σ.2 b) else 0

/-- `cp_K` is nonnegative. -/
private theorem cp_K_nonneg (σ' σ : WTInput n ℓ) : 0 ≤ cp_K σ' σ := by
  unfold cp_K
  split_ifs
  · exact Finset.prod_nonneg fun b _ => cp_k_nonneg _ _ _ _
  · exact le_rfl

/-- The rows of the product kernel on edge permutations sum to one. -/
private theorem cp_prod_sum (τ : EdgePerm n ℓ) :
    ∑ σe : EdgePerm n ℓ, ∏ b, cp_k τ b (τ b) (σe b) = 1 := by
  rw [← Fintype.prod_sum (fun b g => cp_k τ b (τ b) g)]
  exact Finset.prod_eq_one fun b _ => cp_k_sum τ b (τ b)

/-- Summing out the label permutation. -/
private theorem cp_sum_label (σ' : WTInput n ℓ) (F : EdgePerm n ℓ → ℝ) :
    ∑ σ : WTInput n ℓ, (if σ.1 = σ'.1 then F σ.2 else 0) = ∑ σe, F σe := by
  rw [Fintype.sum_prod_type]
  simp

/-- The rows of `cp_K` sum to one. -/
private theorem cp_K_sum (σ' : WTInput n ℓ) : ∑ σ, cp_K σ' σ = 1 := by
  unfold cp_K
  rw [cp_sum_label σ' (fun σe => ∏ b, cp_k σ'.2 b (σ'.2 b) (σe b))]
  exact cp_prod_sum σ'.2

/-- **One class under the product kernel**: an event on the class `b₀` has the probability given
by the factor of `b₀` alone. -/
private theorem cp_prod_event (τ : EdgePerm n ℓ) (b₀ : EdgeClass ℓ)
    (Q : (b : EdgeClass ℓ) → Equiv.Perm (Edges n ℓ b) → Prop) [∀ b, DecidablePred (Q b)] :
    ∑ σe : EdgePerm n ℓ, (if Q b₀ (σe b₀) then 0 else ∏ b, cp_k τ b (τ b) (σe b)) =
      ∑ g, (if Q b₀ g then 0 else cp_k τ b₀ (τ b₀) g) := by
  set f : (b : EdgeClass ℓ) → Equiv.Perm (Edges n ℓ b) → ℝ := fun b g =>
    (if b = b₀ then (if Q b g then (0 : ℝ) else 1) else 1) * cp_k τ b (τ b) g with hf
  have e : ∀ σe : EdgePerm n ℓ, (if Q b₀ (σe b₀) then 0 else ∏ b, cp_k τ b (τ b) (σe b)) =
      ∏ b, f b (σe b) := by
    intro σe
    rw [hf, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ b₀ (fun b => if Q b (σe b) then (0 : ℝ) else 1)]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun σe _ => e σe, ← Fintype.prod_sum f,
    Finset.prod_eq_single b₀ (fun b _ hb => by simp [hf, hb, cp_k_sum]) (by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [hf, ite_true]
  split_ifs <;> simp

/-! ### The fibers over the tree classes -/

/-- The edge permutation `ρ` with its three weld classes replaced. -/
private def cp_Φ (ρ : EdgePerm n ℓ) (x0 : Equiv.Perm (Edges n ℓ (.inr 0)))
    (x1 : Equiv.Perm (Edges n ℓ (.inr 1))) (x2 : Equiv.Perm (Edges n ℓ (.inr 2))) :
    EdgePerm n ℓ :=
  Function.update (Function.update (Function.update ρ (.inr 2) x2) (.inr 1) x1) (.inr 0) x0

/-- `cp_Φ` keeps the tree classes. -/
private theorem cp_Φ_inl (ρ : EdgePerm n ℓ) (x0 : Equiv.Perm (Edges n ℓ (.inr 0)))
    (x1 : Equiv.Perm (Edges n ℓ (.inr 1))) (x2 : Equiv.Perm (Edges n ℓ (.inr 2)))
    (k : Fin (2 * ℓ + 1) × Color) : cp_Φ ρ x0 x1 x2 (.inl k) = ρ (.inl k) := by
  simp [cp_Φ]

/-- The class `0` of `cp_Φ`. -/
private theorem cp_Φ_0 (ρ : EdgePerm n ℓ) (x0 : Equiv.Perm (Edges n ℓ (.inr 0)))
    (x1 : Equiv.Perm (Edges n ℓ (.inr 1))) (x2 : Equiv.Perm (Edges n ℓ (.inr 2))) :
    cp_Φ ρ x0 x1 x2 (.inr 0) = x0 := by
  simp [cp_Φ]

/-- The class `1` of `cp_Φ`. -/
private theorem cp_Φ_1 (ρ : EdgePerm n ℓ) (x0 : Equiv.Perm (Edges n ℓ (.inr 0)))
    (x1 : Equiv.Perm (Edges n ℓ (.inr 1))) (x2 : Equiv.Perm (Edges n ℓ (.inr 2))) :
    cp_Φ ρ x0 x1 x2 (.inr 1) = x1 := by
  simp [cp_Φ]

/-- The class `2` of `cp_Φ`. -/
private theorem cp_Φ_2 (ρ : EdgePerm n ℓ) (x0 : Equiv.Perm (Edges n ℓ (.inr 0)))
    (x1 : Equiv.Perm (Edges n ℓ (.inr 1))) (x2 : Equiv.Perm (Edges n ℓ (.inr 2))) :
    cp_Φ ρ x0 x1 x2 (.inr 2) = x2 := by
  simp [cp_Φ]

/-- An edge permutation with the tree classes of `ρ` is `cp_Φ ρ` of its weld classes. -/
private theorem cp_Φ_self {ρ τ : EdgePerm n ℓ} (h : ∀ k, ρ (.inl k) = τ (.inl k)) :
    cp_Φ ρ (τ (.inr 0)) (τ (.inr 1)) (τ (.inr 2)) = τ := by
  funext b
  rcases b with k | η
  · rw [cp_Φ_inl, h k]
  · obtain rfl | rfl | rfl := cp_color_cases η
    · exact cp_Φ_0 _ _ _ _
    · exact cp_Φ_1 _ _ _ _
    · exact cp_Φ_2 _ _ _ _

/-- **Sum over the fiber** of the tree classes of `ρ`: the three weld classes are free. -/
private theorem cp_sum_fiber (ρ : EdgePerm n ℓ) (F : EdgePerm n ℓ → ℝ) :
    ∑ τ : EdgePerm n ℓ, (if ∀ k, ρ (.inl k) = τ (.inl k) then F τ else 0) =
      ∑ x2, ∑ x1, ∑ x0, F (cp_Φ ρ x0 x1 x2) := by
  rw [← Finset.sum_filter]
  have e : ∑ x2, ∑ x1, ∑ x0, F (cp_Φ ρ x0 x1 x2) =
      ∑ p : Equiv.Perm (Edges n ℓ (.inr 2)) × Equiv.Perm (Edges n ℓ (.inr 1)) ×
        Equiv.Perm (Edges n ℓ (.inr 0)), F (cp_Φ ρ p.2.2 p.2.1 p.1) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
  rw [e]
  refine Finset.sum_nbij' (fun τ => (τ (.inr 2), τ (.inr 1), τ (.inr 0)))
    (fun p => cp_Φ ρ p.2.2 p.2.1 p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro p _
    simp [cp_Φ_inl]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact cp_Φ_self hτ
  · intro p _
    simp [cp_Φ_0, cp_Φ_1, cp_Φ_2]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [cp_Φ_self hτ]

/-! ### The first marginal -/

/-- The product kernel, with the tree classes and the three weld classes separated. -/
private theorem cp_prod_split (τ σe : EdgePerm n ℓ) :
    ∏ b, cp_k τ b (τ b) (σe b) =
      (if ∀ k, σe (.inl k) = τ (.inl k) then 1 else 0) *
        (cp_ker (cp_w0 τ) (τ (.inr 0)) (σe (.inr 0)) *
          cp_ker (cp_w1 τ) (τ (.inr 1)) (σe (.inr 1)) *
          cp_ker (cp_w2 τ) (τ (.inr 2)) (σe (.inr 2))) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_three]
  congr 1
  change ∏ k, (if σe (.inl k) = τ (.inl k) then (1 : ℝ) else 0) = _
  rw [Finset.prod_boole]
  simp

/-- The single-cycle event depends only on the weld classes. -/
private theorem cp_isSingleCycle_congr {τ τ' : EdgePerm n ℓ}
    (h : ∀ η, τ (.inr η) = τ' (.inr η)) : IsSingleCycle τ ↔ IsSingleCycle τ' := by
  have e : WeldRel τ = WeldRel τ' := by
    funext u v
    simp only [WeldRel, permApply, h]
  unfold IsSingleCycle weldGraph
  rw [e]

/-- `cp_w2` does not depend on its context. -/
private theorem cp_w2_const (τ τ' : EdgePerm n ℓ) : cp_w2 τ = cp_w2 τ' := by
  funext h
  unfold cp_w2 cp_w1
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x0 _ => ?_
  change (if IsSingleCycle (cp_Φ τ x0 x1 h) then (1 : ℝ) else 0) =
    if IsSingleCycle (cp_Φ τ' x0 x1 h) then (1 : ℝ) else 0
  have hw : ∀ η, cp_Φ τ x0 x1 h (.inr η) = cp_Φ τ' x0 x1 h (.inr η) := by
    intro η
    obtain rfl | rfl | rfl := cp_color_cases η
    · rw [cp_Φ_0, cp_Φ_0]
    · rw [cp_Φ_1, cp_Φ_1]
    · rw [cp_Φ_2, cp_Φ_2]
  simp only [cp_isSingleCycle_congr hw]

/-- **The inflow into `σe`**: the single-cycle indicator pushed through the product kernel. -/
private theorem cp_inflow (hn : 2 ≤ n) (σe : EdgePerm n ℓ) :
    ∑ τ : EdgePerm n ℓ, (if IsSingleCycle τ then (1 : ℝ) else 0) * ∏ b, cp_k τ b (τ b) (σe b) =
      (∑ x, cp_w2 σe x) / (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 2))) : ℝ) /
        (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 1))) : ℝ) /
        (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ) := by
  have e1 : ∀ τ : EdgePerm n ℓ,
      (if IsSingleCycle τ then (1 : ℝ) else 0) * ∏ b, cp_k τ b (τ b) (σe b) =
        if ∀ k, σe (.inl k) = τ (.inl k) then (if IsSingleCycle τ then (1 : ℝ) else 0) *
          (cp_ker (cp_w0 τ) (τ (.inr 0)) (σe (.inr 0)) *
            cp_ker (cp_w1 τ) (τ (.inr 1)) (σe (.inr 1)) *
            cp_ker (cp_w2 τ) (τ (.inr 2)) (σe (.inr 2))) else 0 := by
    intro τ
    rw [cp_prod_split]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun τ _ => e1 τ, cp_sum_fiber]
  have e2 : ∀ x0 x1 x2, (if IsSingleCycle (cp_Φ σe x0 x1 x2) then (1 : ℝ) else 0) *
      (cp_ker (cp_w0 (cp_Φ σe x0 x1 x2)) (cp_Φ σe x0 x1 x2 (.inr 0)) (σe (.inr 0)) *
        cp_ker (cp_w1 (cp_Φ σe x0 x1 x2)) (cp_Φ σe x0 x1 x2 (.inr 1)) (σe (.inr 1)) *
        cp_ker (cp_w2 (cp_Φ σe x0 x1 x2)) (cp_Φ σe x0 x1 x2 (.inr 2)) (σe (.inr 2))) =
      cp_ker (cp_w2 σe) x2 (σe (.inr 2)) *
        (cp_ker (cp_w1 (Function.update σe (.inr 2) x2)) x1 (σe (.inr 1)) *
          (cp_w0 (Function.update (Function.update σe (.inr 2) x2) (.inr 1) x1) x0 *
            cp_ker (cp_w0 (Function.update (Function.update σe (.inr 2) x2) (.inr 1) x1)) x0
              (σe (.inr 0)))) := by
    intro x0 x1 x2
    have hsc : (if IsSingleCycle (cp_Φ σe x0 x1 x2) then (1 : ℝ) else 0) =
        cp_w0 (Function.update (Function.update σe (.inr 2) x2) (.inr 1) x1) x0 := rfl
    rw [hsc, cp_Φ_0, cp_Φ_1, cp_Φ_2]
    simp only [cp_Φ, cp_w0_upd0, cp_w1_upd0, cp_w1_upd1, cp_w2_upd0, cp_w2_upd1, cp_w2_upd2]
    ring
  simp_rw [e2, ← Finset.mul_sum]
  have m0 : ∀ ρ : EdgePerm n ℓ, ∀ x1,
      ∑ x0, cp_w0 (Function.update ρ (.inr 1) x1) x0 *
        cp_ker (cp_w0 (Function.update ρ (.inr 1) x1)) x0 (σe (.inr 0)) =
      cp_w1 ρ x1 / (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ) := fun ρ x1 =>
    (cp_ker_spec _ (cp_w0_nonneg _) (cp_w0_cmb hn _)).1 _
  simp_rw [m0]
  have m1 : ∀ x2, ∑ x1, cp_ker (cp_w1 (Function.update σe (.inr 2) x2)) x1 (σe (.inr 1)) *
      (cp_w1 (Function.update σe (.inr 2) x2) x1 /
        (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ)) =
      cp_w2 σe x2 / (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 1))) : ℝ) /
        (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ) := by
    intro x2
    rw [cp_w2, ← (cp_ker_spec _ (cp_w1_nonneg _) (cp_w1_cmb hn _)).1 (σe (.inr 1)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring
  simp_rw [m1]
  rw [← (cp_ker_spec _ (cp_w2_nonneg _) (cp_w2_cmb hn _)).1 (σe (.inr 2)), Finset.sum_div,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  ring

/-! ### Unfolding the oracle -/

/-- `tailClass` returns tree classes only. -/
private theorem cp_tailClass_inl {v : SVert n} {b : EdgeClass ℓ}
    (h : tailClass n ℓ v = some b) : ∃ k, b = .inl k := by
  unfold tailClass at h
  split_ifs at h
  exact ⟨_, (Option.some_inj.1 h).symm⟩

/-- Off the weld edges, `nbSV` reads only the tree classes. -/
private theorem cp_nbSV_off {σe σe' : EdgePerm n ℓ} (ht : ∀ k, σe (.inl k) = σe' (.inl k))
    {s : SVert n} {α : Color} (hg : ¬ (s.IsLeaf ∧ α ≠ s.parentColor)) :
    nbSV σe s α = nbSV σe' s α := by
  have hp : ∀ b v, tailClass n ℓ v = some b → permApply σe b v = permApply σe' b v := by
    intro b v hb
    obtain ⟨k, rfl⟩ := cp_tailClass_inl hb
    simp [permApply, ht k]
  have hq : ∀ b v, tailClass n ℓ v = some b → permApplyInv σe b v = permApplyInv σe' b v := by
    intro b v hb
    obtain ⟨k, rfl⟩ := cp_tailClass_inl hb
    simp [permApplyInv, ht k]
  unfold nbSV
  by_cases hα : α = s.parentColor
  · subst hα
    simp only [↓reduceIte]
    cases s.parent? with
    | none => rfl
    | some p =>
      cases hb : tailClass n ℓ s with
      | none => rfl
      | some b => simp only [hp b s hb]
  · have hl : ¬ s.IsLeaf := fun hl => hg ⟨hl, hα⟩
    simp only [hα, hl, ↓reduceIte]
    cases hb : tailClass n ℓ (s.child (decide (α = s.parentColor + 2))) with
    | none => rfl
    | some b => simp only [hq b _ hb]

/-- A weld edge from `T₁`. -/
private theorem cp_nbSV_T1 (σe : EdgePerm n ℓ) {v : SVert n} {α : Color}
    (hα : α ≠ v.parentColor) (hl : v.IsLeaf) (h1 : v.InT1) :
    nbSV σe v α = (permApply σe (.inr α) v).swapSide := by
  simp [nbSV, hα, hl, h1]

/-- A weld edge from `T₂`. -/
private theorem cp_nbSV_T2 (σe : EdgePerm n ℓ) {v : SVert n} {α : Color}
    (hα : α ≠ v.parentColor) (hl : v.IsLeaf) (h1 : ¬ v.InT1) :
    nbSV σe v α = permApplyInv σe (.inr α) v.swapSide := by
  simp [nbSV, hα, hl, h1]

/-- `nbLabel` agrees if the label permutations agree and `nbSV` agrees at the queried vertex. -/
private theorem cp_nbLabel_eq_of {σ σ' : WTInput n ℓ} (h1 : σ.1 = σ'.1) {l : Label n}
    {α : Color} (h : ∀ s, labelSV? (σ'.1.1.symm l) = some s → nbSV σ.2 s α = nbSV σ'.2 s α) :
    nbLabel σ l α = nbLabel σ' l α := by
  unfold nbLabel nbIdx
  rw [h1]
  cases hs : labelSV? (σ'.1.1.symm l) with
  | none => rfl
  | some s => simp only [h s hs]

/-- The `T₂` vertex `v` and its partner `swapSide v`, a `T₁` vertex with the same heap index. -/
private theorem cp_swapSide_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) :
    v.swapSide.InT1 ∧ v.swapSide.loc = v.loc := by
  have hv := v.isLt
  simp only [SVert.InT1] at h
  have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by
    simp [SVert.swapSide, SVert.InT1, h]
  have h2 : (v.swapSide : ℕ) < treeSize n := by
    rw [e]
    simp only
    omega
  refine ⟨h2, ?_⟩
  simp only [SVert.loc, SVert.InT1, h, ite_false, e]
  have h3 : (v : ℕ) - treeSize n < treeSize n := by omega
  simp only [h3, ite_true]

/-- `σ_b` applied to `v`, as a function of the permutation of the class `b` alone. -/
private def cp_papp (b : EdgeClass ℓ) (p : Equiv.Perm (Edges n ℓ b)) (v : SVert n) : SVert n :=
  if h : v ∈ edgeSet n ℓ b then (p ⟨v, h⟩).1 else v

/-- `σ_b⁻¹` applied to `v`, as a function of the permutation of the class `b` alone. -/
private def cp_pappInv (b : EdgeClass ℓ) (p : Equiv.Perm (Edges n ℓ b)) (v : SVert n) :
    SVert n :=
  if h : v ∈ edgeSet n ℓ b then (p.symm ⟨v, h⟩).1 else v

/-- A nonzero entry of `cp_K` copies the label permutation and the tree classes. -/
private theorem cp_K_ne_zero {σ' σ : WTInput n ℓ} (h : cp_K σ' σ ≠ 0) :
    σ.1 = σ'.1 ∧ ∀ k, σ.2 (.inl k) = σ'.2 (.inl k) := by
  unfold cp_K at h
  split_ifs at h with h1
  · refine ⟨h1, fun k => ?_⟩
    have hk := Finset.prod_ne_zero_iff.1 h (.inl k) (Finset.mem_univ _)
    change (if σ.2 (.inl k) = σ'.2 (.inl k) then (1 : ℝ) else 0) ≠ 0 at hk
    by_contra hne
    simp [hne] at hk
  · exact absurd rfl h

/-- Comparing two indicator-weighted entries. -/
private theorem cp_ite_le {A Q : Prop} [Decidable A] [Decidable Q] {K : ℝ} (hK : 0 ≤ K)
    (h : Q → K ≠ 0 → A) : (if A then 0 else K) ≤ (if Q then 0 else K) := by
  by_cases hQ : Q
  · by_cases hK0 : K = 0
    · simp [hK0]
    · simp [hQ, h hQ hK0]
  · simp only [hQ, ite_false]
    split_ifs
    exacts [hK, le_rfl]

/-- Events of the `D_prod` edge permutation under `cp_K`. -/
private theorem cp_sum_event (σ' : WTInput n ℓ) (Q : EdgePerm n ℓ → Prop) [DecidablePred Q] :
    ∑ σ, (if Q σ.2 then 0 else cp_K σ' σ) =
      ∑ σe, (if Q σe then 0 else ∏ b, cp_k σ'.2 b (σ'.2 b) (σe b)) := by
  rw [← cp_sum_label σ' (fun σe => if Q σe then 0 else ∏ b, cp_k σ'.2 b (σ'.2 b) (σe b))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold cp_K
  split_ifs <;> rfl

/-- **The disagreement bound of one weld class**: `b(m_α) ≤ 4n/2^n`. -/
private theorem cp_seqBound_le (hn : 2 ≤ n) (α : Color) :
    SeqCoupling.seqBound (Fintype.card (Edges n ℓ (.inr α))) ≤ 4 * (n : ℝ) / 2 ^ n := by
  have hc : Fintype.card (Edges n ℓ (.inr α)) = (edgeSet n ℓ (.inr α)).card :=
    Fintype.card_coe _
  have hlow := card_edgeSet_weld (ℓ := ℓ) (by omega : 1 ≤ n) α
  have hup : (edgeSet n ℓ (.inr α)).card ≤ 2 ^ n := by
    have hsub : edgeSet n ℓ (.inr α) ⊆ Finset.univ.filter fun v : SVert n => v.col = n := by
      intro v hv
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simp only [SVert.col, hv.1, ite_true]
      exact hv.2.1
    have hcol := SVert.card_col (n := n) n (by omega)
    rw [show min n (2 * n + 1 - n) = n by omega] at hcol
    exact hcol ▸ Finset.card_le_card hsub
  rw [hc]
  refine (SeqCoupling.seqBound_le hup).trans ?_
  have hpow : 0 < 2 ^ n := by positivity
  have hm : (0 : ℝ) < (edgeSet n ℓ (.inr α)).card := by exact_mod_cast (by omega)
  rw [div_le_div_iff₀ hm (by positivity)]
  have h2 : (2 : ℝ) ^ n ≤ 2 * (edgeSet n ℓ (.inr α)).card := by exact_mod_cast hlow
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-! ### The disagreement bound -/

/-- **The per-value disagreement**, conditioned on a single-cycle `D_sing` input `σ'`: the case
split on the side of the queried vertex comes first, so each side is a single event on the weld
class `α`. -/
private theorem cp_disagree (hn : 2 ≤ n) (σ' : WTInput n ℓ) (hS : IsSingleCycle σ'.2)
    (l : Label n) (α : Color) :
    ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else cp_K σ' σ) ≤ 4 * (n : ℝ) / 2 ^ n := by
  have hB := cp_seqBound_le (ℓ := ℓ) hn α
  have hpos : (0 : ℝ) ≤ 4 * (n : ℝ) / 2 ^ n := by positivity
  have hspec := (cp_ker_spec (cp_w σ'.2 α) (cp_w_nonneg σ'.2 α) (cp_w_cmb hn σ'.2 α)).2
    (σ'.2 (.inr α)) (cp_w_pos hS α)
  cases hs : labelSV? (σ'.1.1.symm l) with
  | none =>
    refine le_of_eq_of_le (Finset.sum_eq_zero fun σ _ => ?_) hpos
    by_cases hK : cp_K σ' σ = 0
    · simp [hK]
    · have he := cp_nbLabel_eq_of (l := l) (α := α) (cp_K_ne_zero hK).1
        (fun s hs' => by simp [hs] at hs')
      simp [he]
  | some s =>
    by_cases hg : s.IsLeaf ∧ α ≠ s.parentColor
    · by_cases h1 : s.InT1
      · have hmem : s ∈ edgeSet n ℓ (.inr α) := by
          simp [edgeSet, h1, hg.1, Ne.symm hg.2]
        calc ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else cp_K σ' σ)
            ≤ ∑ σ, (if cp_papp (.inr α) (σ.2 (.inr α)) s = cp_papp (.inr α) (σ'.2 (.inr α)) s
                then 0 else cp_K σ' σ) := by
              refine Finset.sum_le_sum fun σ _ => cp_ite_le (cp_K_nonneg _ _) fun hQ hK => ?_
              refine cp_nbLabel_eq_of (cp_K_ne_zero hK).1 fun s' hs' => ?_
              rw [hs, Option.some_inj] at hs'
              subst hs'
              rw [cp_nbSV_T1 _ hg.2 hg.1 h1, cp_nbSV_T1 _ hg.2 hg.1 h1]
              exact congrArg SVert.swapSide hQ
          _ = ∑ σe : EdgePerm n ℓ, (if cp_papp (.inr α) (σe (.inr α)) s =
                cp_papp (.inr α) (σ'.2 (.inr α)) s then 0
                else ∏ b, cp_k σ'.2 b (σ'.2 b) (σe b)) :=
              cp_sum_event σ' (fun σe => cp_papp (.inr α) (σe (.inr α)) s =
                cp_papp (.inr α) (σ'.2 (.inr α)) s)
          _ = ∑ g, (if cp_papp (.inr α) g s = cp_papp (.inr α) (σ'.2 (.inr α)) s then 0
                else cp_k σ'.2 (.inr α) (σ'.2 (.inr α)) g) :=
              cp_prod_event σ'.2 (.inr α) (fun b g => cp_papp b g s = cp_papp b (σ'.2 b) s)
          _ = ∑ g, (if g ⟨s, hmem⟩ = σ'.2 (.inr α) ⟨s, hmem⟩ then 0
                else cp_ker (cp_w σ'.2 α) (σ'.2 (.inr α)) g) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              simp only [cp_papp, hmem, dite_true, ← Subtype.ext_iff]
              rfl
          _ ≤ _ := hspec ⟨s, hmem⟩
          _ ≤ _ := hB
      · obtain ⟨hy1, hyl⟩ := cp_swapSide_of_not_InT1 h1
        have hmem : s.swapSide ∈ edgeSet n ℓ (.inr α) := by
          simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hy1, ?_, ?_⟩
          · unfold SVert.IsLeaf SVert.depth
            rw [hyl]
            exact hg.1
          · unfold SVert.parentColor
            rw [hyl]
            exact Ne.symm hg.2
        calc ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else cp_K σ' σ)
            ≤ ∑ σ, (if cp_pappInv (.inr α) (σ.2 (.inr α)) s.swapSide =
                cp_pappInv (.inr α) (σ'.2 (.inr α)) s.swapSide then 0 else cp_K σ' σ) := by
              refine Finset.sum_le_sum fun σ _ => cp_ite_le (cp_K_nonneg _ _) fun hQ hK => ?_
              refine cp_nbLabel_eq_of (cp_K_ne_zero hK).1 fun s' hs' => ?_
              rw [hs, Option.some_inj] at hs'
              subst hs'
              rw [cp_nbSV_T2 _ hg.2 hg.1 h1, cp_nbSV_T2 _ hg.2 hg.1 h1]
              exact hQ
          _ = ∑ σe : EdgePerm n ℓ, (if cp_pappInv (.inr α) (σe (.inr α)) s.swapSide =
                cp_pappInv (.inr α) (σ'.2 (.inr α)) s.swapSide then 0
                else ∏ b, cp_k σ'.2 b (σ'.2 b) (σe b)) :=
              cp_sum_event σ' (fun σe => cp_pappInv (.inr α) (σe (.inr α)) s.swapSide =
                cp_pappInv (.inr α) (σ'.2 (.inr α)) s.swapSide)
          _ = ∑ g, (if cp_pappInv (.inr α) g s.swapSide =
                cp_pappInv (.inr α) (σ'.2 (.inr α)) s.swapSide then 0
                else cp_k σ'.2 (.inr α) (σ'.2 (.inr α)) g) :=
              cp_prod_event σ'.2 (.inr α)
                (fun b g => cp_pappInv b g s.swapSide = cp_pappInv b (σ'.2 b) s.swapSide)
          _ = ∑ g, (if g ((σ'.2 (.inr α)).symm ⟨s.swapSide, hmem⟩) =
                σ'.2 (.inr α) ((σ'.2 (.inr α)).symm ⟨s.swapSide, hmem⟩) then 0
                else cp_ker (cp_w σ'.2 α) (σ'.2 (.inr α)) g) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              have hiff : (g.symm ⟨s.swapSide, hmem⟩ : SVert n) =
                  ((σ'.2 (.inr α)).symm ⟨s.swapSide, hmem⟩ : SVert n) ↔
                  g ((σ'.2 (.inr α)).symm ⟨s.swapSide, hmem⟩) =
                    σ'.2 (.inr α) ((σ'.2 (.inr α)).symm ⟨s.swapSide, hmem⟩) := by
                rw [← Subtype.ext_iff, Equiv.apply_symm_apply, Equiv.symm_apply_eq, eq_comm]
              simp only [cp_pappInv, hmem, dite_true]
              split_ifs with ha hb hb
              · rfl
              · exact absurd (hiff.1 ha) hb
              · exact absurd (hiff.2 hb) ha
              · rfl
          _ ≤ _ := hspec _
          _ ≤ _ := hB
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun σ _ => ?_) hpos
      by_cases hK : cp_K σ' σ = 0
      · simp [hK]
      · obtain ⟨h1', ht⟩ := cp_K_ne_zero hK
        have he := cp_nbLabel_eq_of (l := l) (α := α) h1' fun s' hs' => by
          rw [hs, Option.some_inj] at hs'
          subst hs'
          exact cp_nbSV_off ht hg
        simp [he]

/-! ### The coupling -/

/-- **The coupling of `D_prod` and `D_sing`** [WT26, proof of Lemma 4.13]. The first coordinate
`σ` has law `D_prod` and the second `σ'` has law `D_sing`. For every `σ'`, every label `l` and
every color `α`, `Pr[F_σ(l, α) ≠ F_σ'(l, α) | σ'] ≤ 4n/2^n`, stated without division. -/
private theorem cp_exists_coupling_Dprod_Dsing (hn : 2 ≤ n) :
    ∃ π : FinDist (WTInput n ℓ × WTInput n ℓ), IsCoupling π (Dprod n ℓ) (Dsing n ℓ) ∧
      ∀ (σ' : WTInput n ℓ) (l : Label n) (α : Color),
        ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else π.mass (σ, σ')) ≤
          4 * (n : ℝ) / 2 ^ n * (Dsing n ℓ).mass σ' := by
  let π : FinDist (WTInput n ℓ × WTInput n ℓ) :=
    { mass := fun p => (Dsing n ℓ).mass p.2 * cp_K p.2 p.1
      mass_nonneg := fun p => mul_nonneg ((Dsing n ℓ).mass_nonneg _) (cp_K_nonneg _ _)
      sum_mass := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, cp_K_sum, mul_one]
        exact (Dsing n ℓ).sum_mass }
  have hπ : ∀ σ σ', π.mass (σ, σ') = (Dsing n ℓ).mass σ' * cp_K σ' σ := fun _ _ => rfl
  -- the first marginal is constant
  set S := ((Finset.univ.filter fun τ : WTInput n ℓ => IsSingleCycle τ.2).card : ℝ)
  set C : ℝ := 1 / S * ((∑ x, cp_w2 (fun _ => 1 : EdgePerm n ℓ) x) /
    (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 2))) : ℝ) /
    (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 1))) : ℝ) /
    (Fintype.card (Equiv.Perm (Edges n ℓ (.inr 0))) : ℝ))
  have hm : ∀ σ, ∑ σ', π.mass (σ, σ') = C := by
    intro σ
    simp only [hπ]
    rw [Fintype.sum_prod_type]
    have e : ∀ a τ, (Dsing n ℓ).mass (a, τ) * cp_K (a, τ) σ =
        if σ.1 = a then 1 / S * ((if IsSingleCycle τ then (1 : ℝ) else 0) *
          ∏ b, cp_k τ b (τ b) (σ.2 b)) else 0 := by
      intro a τ
      rw [Dsing_mass hn]
      unfold cp_K
      split_ifs <;> simp only [S, one_mul, zero_mul, mul_zero]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, cp_inflow hn, cp_w2_const σ.2 (fun _ => 1)]
  have htot : ∑ σ, ∑ σ', π.mass (σ, σ') = 1 :=
    (Fintype.sum_prod_type (fun p => π.mass p)).symm.trans π.sum_mass
  have hC : C = 1 / (Fintype.card (WTInput n ℓ) : ℝ) := by
    simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    have hc : (0 : ℝ) < Fintype.card (WTInput n ℓ) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨π, ⟨fun σ => ?_, fun σ' => ?_⟩, fun σ' l α => ?_⟩
  · rw [hm σ, hC]
    unfold Dprod
    rw [FinDist.uniform_mass]
  · simp only [hπ]
    rw [← Finset.mul_sum, cp_K_sum, mul_one]
  · simp only [hπ]
    by_cases hS : IsSingleCycle σ'.2
    · have e : ∀ σ, (if nbLabel σ l α = nbLabel σ' l α then 0
          else (Dsing n ℓ).mass σ' * cp_K σ' σ) =
          (Dsing n ℓ).mass σ' * (if nbLabel σ l α = nbLabel σ' l α then 0 else cp_K σ' σ) := by
        intro σ
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (cp_disagree hn σ' hS l α) ((Dsing n ℓ).mass_nonneg σ')
    · have h0 : (Dsing n ℓ).mass σ' = 0 := by
        rw [Dsing_mass hn]
        simp [hS]
      simp [h0]

end CouplingProof

/-- **The coupling of `D_prod` and `D_sing`** [WT26, proof of Lemma 4.13]. The first coordinate
`σ` has law `D_prod` and the second `σ'` has law `D_sing`. For every `σ'`, every label `l` and
every color `α`, `Pr[F_σ(l, α) ≠ F_σ'(l, α) | σ'] ≤ 4n/2^n`, stated without division. -/
theorem exists_coupling_Dprod_Dsing (hn : 2 ≤ n) :
    ∃ π : FinDist (WTInput n ℓ × WTInput n ℓ), IsCoupling π (Dprod n ℓ) (Dsing n ℓ) ∧
      ∀ (σ' : WTInput n ℓ) (l : Label n) (α : Color),
        ∑ σ, (if nbLabel σ l α = nbLabel σ' l α then 0 else π.mass (σ, σ')) ≤
          4 * (n : ℝ) / 2 ^ n * (Dsing n ℓ).mass σ' := by
  exact cp_exists_coupling_Dprod_Dsing hn

section Lemma413Proof
/-- The welded trees oracle at `(w, α)` reads the neighbor function only at the label of `w`:
if the two neighbor functions agree there, so do the two oracles. -/
private lemma hy4_oracleInput_eq (σ σ' : WTInput n ℓ) (w : Word n) (α : Color)
    (h : ∀ l, wordLabel? w = some l → nbLabel σ l α = nbLabel σ' l α) :
    oracleInput σ (w, α) = oracleInput σ' (w, α) := by
  simp only [oracleInput, oracleOf]
  cases hl : wordLabel? w with
  | none => rfl
  | some l => exact congrArg labelWord (h l hl)

/-- **Lemma 4.13** [WT26]: for every algorithm on every finite workspace, every number of
queries `q` and every acceptance predicate `Acc` on outputs, the acceptance probability under
`D_sing` is at most twice the acceptance probability under `D_prod`, plus `32 n q²/2^n`. -/
private theorem hy_lemma_4_13 (hn : 2 ≤ n) (W : Type) [Fintype W] [DecidableEq W] {O : Type}
    (A : QAlg (Query n) (Word n) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun _ => Acc) ≤
      2 * avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun _ => Acc) +
        32 * (n : ℝ) * (q : ℝ) ^ 2 / 2 ^ n := by
  obtain ⟨π, hπ, hdis⟩ := exists_coupling_Dprod_Dsing (ℓ := ℓ) hn
  have hε0 : (0 : ℝ) ≤ 4 * (n : ℝ) / 2 ^ n := by positivity
  have hε : ∀ (σ' : WTInput n ℓ) (i : Query n),
      ∑ σ, (if oracleInput σ i = oracleInput σ' i then 0 else π.mass (σ, σ')) ≤
        4 * (n : ℝ) / 2 ^ n * (Dsing n ℓ).mass σ' := by
    rintro σ' ⟨w, α⟩
    cases hl : wordLabel? w with
    | none =>
        have hz : ∀ σ : WTInput n ℓ, oracleInput σ (w, α) = hotZero := fun σ => by
          simp [oracleInput, oracleOf, hl]
        rw [Finset.sum_eq_zero fun σ _ => by simp [hz]]
        exact mul_nonneg hε0 ((Dsing n ℓ).mass_nonneg σ')
    | some l =>
        refine le_trans (Finset.sum_le_sum fun σ _ => ?_) (hdis σ' l α)
        by_cases h : nbLabel σ l α = nbLabel σ' l α
        · have he := hy4_oracleInput_eq σ σ' w α fun l' hl' => by
            rw [hl] at hl'
            cases hl'
            exact h
          simp [he, h]
        · simp only [h, ↓reduceIte]
          split_ifs
          · exact π.mass_nonneg _
          · exact le_rfl
  have key := avgWordSuccessProb_le_of_coupling hπ oracleInput hε0 hε A q Acc
  have h32 : 8 * (q : ℝ) ^ 2 * (4 * (n : ℝ) / 2 ^ n) = 32 * (n : ℝ) * (q : ℝ) ^ 2 / 2 ^ n := by
    ring
  linarith

end Lemma413Proof

/-- **Lemma 4.13** [WT26]: for every algorithm on every finite workspace, every number of
queries `q` and every acceptance predicate `Acc` on outputs, the acceptance probability under
`D_sing` is at most twice the acceptance probability under `D_prod`, plus `32 n q²/2^n`. -/
theorem lemma_4_13 (hn : 2 ≤ n) (W : Type) [Fintype W] [DecidableEq W] {O : Type}
    (A : QAlg (Query n) (Word n) O W) (q : ℕ) (Acc : O → Prop) [DecidablePred Acc] :
    avgWordSuccessProb (Dsing n ℓ) A q oracleInput (fun _ => Acc) ≤
      2 * avgWordSuccessProb (Dprod n ℓ) A q oracleInput (fun _ => Acc) +
        32 * (n : ℝ) * (q : ℝ) ^ 2 / 2 ^ n := by
  exact hy_lemma_4_13 hn W A q Acc

end QuantumQueryProblems.WeldedTrees
