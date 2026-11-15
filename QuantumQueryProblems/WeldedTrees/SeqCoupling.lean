import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Sequential couplings of a random bijection with a uniform one

[WT26, proof of Lemma 4.13]. Let `w` be a weight on the bijections `α ≃ β` between two finite
sets of the same size `m`. Suppose that, conditioned on any record of revealed values with `r ≥ 2`
points still unrevealed, an unrevealed point takes any given value with probability at most
`1/(r − 1)` (`CondMarginalBound`, the hereditary form of [WT26, (73)]). Then a random bijection
`h` drawn from `w` can be coupled with a uniform bijection `g` so that, for every fixed `h` in the
support and every point `x`, `Pr[g x ≠ h x | h] ≤ b(m) = (2/m) ∑_{s=2}^{m} 1/s`
(`exists_seqKernel`), and `b(m) ≤ 2n/m` when `m ≤ 2^n` (`seqBound_le`).

**The construction.** Reveal the points in a uniformly random order. When `r` points are
unrevealed, reveal a uniform unrevealed point `u` and its value `y = h u`; with probability
`1 − 1/r` set `z = y`, and otherwise draw `z` from the correction distribution
`t(u, ·) = 1 − (r − 1) Pr[h u = · | record]` on the unrevealed values, which is nonnegative by the
hypothesis and sums to one. Set `g u = z`, and let the rest of `g` be the recursive output for the
remaining points, composed with the transposition of `y` and `z`. Then `z` is uniform, and given
`(y, z)` the rest is uniform, so `g` is uniform. A fixed point `x` disagrees at the step where it
is revealed with probability at most `1/r²`, and its value is moved by a later transposition with
probability at most `1/r²` (the correction weights of a fixed value sum to one over the
unrevealed points), whence `b(r) = 2/r² + ((r − 1)/r) b(r − 1)` and `b(1) = 0`.

The statements are stated with weights, not distributions, and without division: the mixture of
the kernel over `w` is `(∑ w) / |α ≃ β|` at every bijection.

## Main definitions

* `SeqCoupling.Extends R h`, `SeqCoupling.unrev R`, `SeqCoupling.recW w R`: records of revealed
  pairs, the unrevealed points, and the weight of the bijections extending a record.
* `SeqCoupling.CondMarginalBound w`: the hereditary conditional marginal bound.
* `SeqCoupling.seqBound m = (2/m) ∑_{s=2}^{m} 1/s`.

## Main statements

* `SeqCoupling.exists_seqKernel`: the coupling kernel.
* `SeqCoupling.seqBound_le`: `b(m) ≤ 2n/m` for `m ≤ 2^n`.
-/

namespace QuantumQueryProblems.WeldedTrees.SeqCoupling

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **A bijection extends a record** `R` of revealed pairs: it maps the first coordinate of each
pair to the second. -/
def Extends (R : Finset (α × β)) (h : α ≃ β) : Prop := ∀ p ∈ R, h p.1 = p.2

instance (R : Finset (α × β)) : DecidablePred (Extends R) := fun h =>
  inferInstanceAs (Decidable (∀ p ∈ R, h p.1 = p.2))

/-- **The unrevealed points** of a record: those that are not the first coordinate of a pair. -/
def unrev (R : Finset (α × β)) : Finset α := Finset.univ.filter fun a => ∀ p ∈ R, p.1 ≠ a

/-- **The weight of a record**: the total weight of the bijections extending it. -/
noncomputable def recW (w : (α ≃ β) → ℝ) (R : Finset (α × β)) : ℝ :=
  ∑ h ∈ Finset.univ.filter (Extends R), w h

/-- **The hereditary conditional marginal bound** [WT26, (73)]: for every record with `r ≥ 2`
unrevealed points, every unrevealed point `u` and every value `v`,
`(r − 1) · w(h ⊇ R, h u = v) ≤ w(h ⊇ R)`; that is, `Pr[h u = v | h ⊇ R] ≤ 1/(r − 1)`, stated
without division. -/
def CondMarginalBound (w : (α ≃ β) → ℝ) : Prop :=
  ∀ (R : Finset (α × β)) (u : α) (v : β), u ∈ unrev R → 2 ≤ (unrev R).card →
    (((unrev R).card : ℝ) - 1) * recW w (insert (u, v) R) ≤ recW w R

/-- **The disagreement bound** `b(m) = (2/m) ∑_{s=2}^{m} 1/s`. -/
noncomputable def seqBound (m : ℕ) : ℝ := 2 / m * ∑ s ∈ Finset.Icc 2 m, (1 : ℝ) / s

section SeqCouplingProof
/-! ### Records, extensions and unrevealed values -/

/-- The bijections extending a record. -/
private def sc_ext (R : Finset (α × β)) : Finset (α ≃ β) := Finset.univ.filter (Extends R)

/-- The unrevealed values of a record: those that are not the second coordinate of a pair. -/
private def sc_vals (R : Finset (α × β)) : Finset β :=
  Finset.univ.filter fun b => ∀ p ∈ R, p.2 ≠ b

/-- Membership in `sc_ext`. -/
private lemma sc_mem_ext {R : Finset (α × β)} {h : α ≃ β} : h ∈ sc_ext R ↔ Extends R h := by
  simp [sc_ext]

/-- The weight of a record as a sum over `sc_ext`. -/
private lemma sc_recW_eq (w : (α ≃ β) → ℝ) (R : Finset (α × β)) :
    recW w R = ∑ h ∈ sc_ext R, w h := rfl

/-- Membership in `unrev`. -/
private lemma sc_mem_unrev {R : Finset (α × β)} {a : α} : a ∈ unrev R ↔ ∀ p ∈ R, p.1 ≠ a := by
  simp [unrev]

/-- Membership in `sc_vals`. -/
private lemma sc_mem_vals {R : Finset (α × β)} {b : β} : b ∈ sc_vals R ↔ ∀ p ∈ R, p.2 ≠ b := by
  simp [sc_vals]

/-- Extending a record with one more pair. -/
private lemma sc_extends_insert {R : Finset (α × β)} {u : α} {y : β} {h : α ≃ β} :
    Extends (insert (u, y) R) h ↔ h u = y ∧ Extends R h := by
  simp [Extends]

/-- The unrevealed points of a record with one more pair. -/
private lemma sc_unrev_insert (R : Finset (α × β)) (u : α) (y : β) :
    unrev (insert (u, y) R) = (unrev R).erase u := by
  ext a
  simp [unrev, eq_comm]

/-- An extension maps exactly the unrevealed points to unrevealed values. -/
private lemma sc_apply_mem_vals {R : Finset (α × β)} {h : α ≃ β} (hR : Extends R h) (a : α) :
    h a ∈ sc_vals R ↔ a ∈ unrev R := by
  rw [sc_mem_vals, sc_mem_unrev]
  constructor
  · intro H p hp hpa
    exact H p hp (by rw [← hR p hp, hpa])
  · intro H p hp hpa
    exact H p hp (h.injective (by rw [hR p hp, hpa]))

/-- If a record has an extension, it has as many unrevealed values as unrevealed points. -/
private lemma sc_card_vals {R : Finset (α × β)} {h : α ≃ β} (hR : Extends R h) :
    (sc_vals R).card = (unrev R).card := by
  have : sc_vals R = (unrev R).map h.toEmbedding := by
    ext b
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hb
      refine ⟨h.symm b, ?_, by simp⟩
      rw [← sc_apply_mem_vals hR]
      simpa using hb
    · rintro ⟨a, ha, rfl⟩
      exact (sc_apply_mem_vals hR a).2 ha
  rw [this, Finset.card_map]

/-- Post-composing with a transposition of unrevealed values preserves extending a record. -/
private lemma sc_extends_trans_swap {R : Finset (α × β)} {y z : β} (hy : y ∈ sc_vals R)
    (hz : z ∈ sc_vals R) (g : α ≃ β) :
    Extends R (g.trans (Equiv.swap y z)) ↔ Extends R g := by
  rw [sc_mem_vals] at hy hz
  unfold Extends
  refine forall₂_congr fun p hp => ?_
  rw [Equiv.trans_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_of_ne_of_ne (hy p hp) (hz p hp)]

/-- Post-composition with a transposition, as an involution of the bijections. -/
private def sc_swapEquiv (y z : β) : (α ≃ β) ≃ (α ≃ β) where
  toFun g := g.trans (Equiv.swap y z)
  invFun g := g.trans (Equiv.swap y z)
  left_inv g := by ext a; simp
  right_inv g := by ext a; simp

/-- Post-composing twice with the same transposition. -/
@[simp] private lemma sc_trans_swap_trans_swap (g : α ≃ β) (y z : β) :
    (g.trans (Equiv.swap y z)).trans (Equiv.swap y z) = g := by
  ext a; simp

/-- Reindexing a sum by post-composition with a transposition. -/
private lemma sc_sum_trans_swap (F : (α ≃ β) → ℝ) (y z : β) :
    ∑ g : α ≃ β, F (g.trans (Equiv.swap y z)) = ∑ g, F g :=
  (sc_swapEquiv y z).sum_comp F

/-- The weight of a record with one more pair, as a sum over the extensions of the record. -/
private lemma sc_recW_insert (w : (α ≃ β) → ℝ) (R : Finset (α × β)) (u : α) (y : β) :
    recW w (insert (u, y) R) = ∑ h ∈ sc_ext R, if h u = y then w h else 0 := by
  rw [← Finset.sum_filter, sc_recW_eq]
  congr 1
  ext h
  simp [sc_ext, sc_extends_insert, and_comm]

/-- Summing the weights of `R ∪ (u, z)` over the unrevealed values `z`. -/
private lemma sc_sum_vals_recW (w : (α ≃ β) → ℝ) {R : Finset (α × β)} {u : α}
    (hu : u ∈ unrev R) : ∑ z ∈ sc_vals R, recW w (insert (u, z) R) = recW w R := by
  simp_rw [sc_recW_insert]
  rw [Finset.sum_comm, sc_recW_eq]
  refine Finset.sum_congr rfl fun h hh => ?_
  simp [Finset.sum_ite_eq, (sc_apply_mem_vals (sc_mem_ext.1 hh) u).2 hu]

/-- Summing the weights of `R ∪ (u, z)` over the unrevealed points `u`. -/
private lemma sc_sum_unrev_recW (w : (α ≃ β) → ℝ) {R : Finset (α × β)} {z : β}
    (hz : z ∈ sc_vals R) : ∑ u ∈ unrev R, recW w (insert (u, z) R) = recW w R := by
  simp_rw [sc_recW_insert]
  rw [Finset.sum_comm, sc_recW_eq]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hz' : h.symm z ∈ unrev R := by
    rw [← sc_apply_mem_vals (sc_mem_ext.1 hh)]
    simpa using hz
  simp_rw [← Equiv.eq_symm_apply]
  simp [Finset.sum_ite_eq', hz']

/-- The extensions of `R ∪ (u, y)` as a filter of the extensions of `R`. -/
private lemma sc_filter_ext (R : Finset (α × β)) (u : α) (y : β) :
    (sc_ext R).filter (fun h => h u = y) = sc_ext (insert (u, y) R) := by
  ext h
  simp [sc_ext, sc_extends_insert, and_comm]

/-- The fibers of `h ↦ h u` over the unrevealed values have comparable sizes. -/
private lemma sc_card_ext_le {R : Finset (α × β)} {u : α} {y y' : β} (hy : y ∈ sc_vals R)
    (hy' : y' ∈ sc_vals R) :
    (sc_ext (insert (u, y) R)).card ≤ (sc_ext (insert (u, y') R)).card := by
  refine Finset.card_le_card_of_injOn (fun g => g.trans (Equiv.swap y y')) ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, sc_mem_ext, sc_extends_insert] at hg ⊢
    exact ⟨by simp [hg.1], (sc_extends_trans_swap hy hy' g).2 hg.2⟩
  · intro g _ g' _ hgg'
    exact (sc_swapEquiv y y').injective hgg'

/-- **The counting lemma** `r · |ext(R ∪ (u, y))| = |ext R|`. -/
private lemma sc_card_ext_insert {R : Finset (α × β)} {h0 : α ≃ β} (h0R : Extends R h0)
    {u : α} (hu : u ∈ unrev R) {y : β} (hy : y ∈ sc_vals R) :
    (unrev R).card * (sc_ext (insert (u, y) R)).card = (sc_ext R).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h => h u) (t := sc_vals R)
    (fun h hh => (sc_apply_mem_vals (sc_mem_ext.1 hh) u).2 hu)]
  rw [← sc_card_vals h0R, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  rw [sc_filter_ext]
  exact le_antisymm (sc_card_ext_le hy hy') (sc_card_ext_le hy' hy)

/-- A record with at most one unrevealed point has at most one extension. -/
private lemma sc_unique {R : Finset (α × β)} (hU : (unrev R).card ≤ 1) {g g' : α ≃ β}
    (hg : Extends R g) (hg' : Extends R g') : g = g' := by
  have key : ∀ a, a ∉ unrev R → g a = g' a := by
    intro a ha
    simp only [sc_mem_unrev, not_forall, not_not] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    rw [hg p hp, hg' p hp]
  ext a
  by_cases ha : a ∈ unrev R
  · by_contra hne
    have ha' : g.symm (g' a) ≠ a := fun h => hne (by rw [← h, Equiv.apply_symm_apply, h])
    have hn : g.symm (g' a) ∉ unrev R := fun h => ha' (Finset.card_le_one.1 hU _ h _ ha)
    apply ha'
    apply g'.injective
    rw [← key _ hn]
    simp
  · exact key a ha

/-! ### The disagreement bound -/

/-- The disagreement bound is nonnegative. -/
private lemma sc_seqBound_nonneg (m : ℕ) : 0 ≤ seqBound m := by
  unfold seqBound
  positivity

/-- The recursion `b(r) = 2/r² + ((r − 1)/r) b(r − 1)` for `r ≥ 2`. -/
private lemma sc_seqBound_rec {r : ℕ} (hr : 2 ≤ r) :
    seqBound r = 2 / (r : ℝ) ^ 2 + ((r : ℝ) - 1) / r * seqBound (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold seqBound
  rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-! ### The induction invariant and the base case -/

/-- The induction invariant for a record `R` and a kernel `K`: nonnegativity, row sums on the
extensions of `R`, support in the extensions of `R`, uniform mixture over the extensions of `R`,
and the disagreement bound `b(r)` for `r` unrevealed points. -/
private def sc_Good (w : (α ≃ β) → ℝ) (R : Finset (α × β))
    (K : (α ≃ β) → (α ≃ β) → ℝ) : Prop :=
  (∀ h g, 0 ≤ K h g) ∧
  (∀ h, Extends R h → ∑ g, K h g = 1) ∧
  (∀ h g, Extends R h → K h g ≠ 0 → Extends R g) ∧
  (∀ g, ∑ h ∈ sc_ext R, w h * K h g =
    if Extends R g then recW w R / (sc_ext R).card else 0) ∧
  (∀ h, Extends R h → 0 < w h → ∀ x,
    ∑ g, (if g x = h x then 0 else K h g) ≤ seqBound (unrev R).card)

/-- The identity kernel is good when the weight is already uniform on the extensions. -/
private lemma sc_good_delta (w : (α ≃ β) → ℝ) (R : Finset (α × β))
    (hb : ∀ g, Extends R g → w g = recW w R / (sc_ext R).card) :
    sc_Good w R (fun h g => if g = h then 1 else 0) := by
  refine ⟨fun h g => by positivity, fun h _ => by simp, fun h g hh hne => ?_, fun g => ?_,
    fun h _ _ x => ?_⟩
  · by_cases hgh : g = h
    · exact hgh ▸ hh
    · simp [hgh] at hne
  · simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hg : Extends R g
    · simp [sc_mem_ext, hg, hb g hg]
    · simp [sc_mem_ext, hg]
  · rw [Finset.sum_eq_zero fun g _ => ?_]
    · exact sc_seqBound_nonneg _
    · by_cases hgh : g = h
      · simp [hgh]
      · simp [hgh]

/-- The base case: at most one unrevealed point. -/
private lemma sc_good_base (w : (α ≃ β) → ℝ) (R : Finset (α × β)) (hU : (unrev R).card ≤ 1) :
    ∃ K, sc_Good w R K := by
  refine ⟨_, sc_good_delta w R fun g hg => ?_⟩
  have : sc_ext R = {g} := by
    ext g'
    simp only [sc_mem_ext, Finset.mem_singleton]
    exact ⟨fun hg' => sc_unique hU hg' hg, fun h => h ▸ hg⟩
  rw [sc_recW_eq, this]
  simp

/-- The degenerate case: zero total weight on the extensions. -/
private lemma sc_good_zero (w : (α ≃ β) → ℝ) (hw : ∀ h, 0 ≤ w h) (R : Finset (α × β))
    (hW : recW w R = 0) : ∃ K, sc_Good w R K := by
  refine ⟨_, sc_good_delta w R fun g hg => ?_⟩
  rw [hW, zero_div]
  rw [sc_recW_eq] at hW
  exact (Finset.sum_eq_zero_iff_of_nonneg fun h _ => hw h).1 hW g (sc_mem_ext.2 hg)

/-! ### The correction weights and the step distribution -/

/-- The correction weights `t(u, z) = 1 − (r − 1) W_{R ∪ (u, z)} / W_R`. -/
private noncomputable def sc_t (w : (α ≃ β) → ℝ) (R : Finset (α × β)) (u : α) (z : β) : ℝ :=
  1 - (((unrev R).card : ℝ) - 1) * recW w (insert (u, z) R) / recW w R

/-- The step distribution `c(u, y, z) = (1 − 1/r)[z = y] + t(u, z)/r`. -/
private noncomputable def sc_c (w : (α ≃ β) → ℝ) (R : Finset (α × β)) (u : α) (y z : β) : ℝ :=
  (if z = y then 1 - 1 / ((unrev R).card : ℝ) else 0) + sc_t w R u z / (unrev R).card

/-- The correction weights are nonnegative, by the conditional marginal bound. -/
private lemma sc_t_nonneg {w : (α ≃ β) → ℝ} (hH : CondMarginalBound w) {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) {u : α} (hu : u ∈ unrev R) (z : β) :
    0 ≤ sc_t w R u z := by
  unfold sc_t
  rw [sub_nonneg, div_le_one hW]
  exact hH R u z hu hr

/-- The correction weights of a point sum to one over the unrevealed values. -/
private lemma sc_sum_t_vals (w : (α ≃ β) → ℝ) {R : Finset (α × β)} (hW : 0 < recW w R)
    (hV : (sc_vals R).card = (unrev R).card) {u : α} (hu : u ∈ unrev R) :
    ∑ z ∈ sc_vals R, sc_t w R u z = 1 := by
  unfold sc_t
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, sc_sum_vals_recW w hu,
    mul_div_assoc, div_self hW.ne']
  simp [hV]

/-- The correction weights of a value sum to one over the unrevealed points. -/
private lemma sc_sum_t_unrev (w : (α ≃ β) → ℝ) {R : Finset (α × β)} (hW : 0 < recW w R)
    {z : β} (hz : z ∈ sc_vals R) : ∑ u ∈ unrev R, sc_t w R u z = 1 := by
  unfold sc_t
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, sc_sum_unrev_recW w hz,
    mul_div_assoc, div_self hW.ne']
  simp

/-- The step distribution is nonnegative. -/
private lemma sc_c_nonneg {w : (α ≃ β) → ℝ} (hH : CondMarginalBound w) {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) {u : α} (hu : u ∈ unrev R) (y z : β) :
    0 ≤ sc_c w R u y z := by
  unfold sc_c
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  have h1 : 0 ≤ 1 - 1 / ((unrev R).card : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h2 := sc_t_nonneg hH hr hW hu z
  split_ifs <;> positivity

/-- The step distribution sums to one. -/
private lemma sc_sum_c (w : (α ≃ β) → ℝ) {R : Finset (α × β)} (hW : 0 < recW w R)
    (hV : (sc_vals R).card = (unrev R).card) {u : α} (hu : u ∈ unrev R) {y : β}
    (hy : y ∈ sc_vals R) : ∑ z ∈ sc_vals R, sc_c w R u y z = 1 := by
  unfold sc_c
  rw [Finset.sum_add_distrib, ← Finset.sum_div, sc_sum_t_vals w hW hV hu]
  simp [Finset.sum_ite_eq', hy]

/-- The step distribution reweighted by the weights of the next records. -/
private lemma sc_sum_c_recW (w : (α ≃ β) → ℝ) {R : Finset (α × β)} (hr : 2 ≤ (unrev R).card)
    (hW : 0 < recW w R) {u : α} (hu : u ∈ unrev R) {z : β} (hz : z ∈ sc_vals R) :
    ∑ y ∈ sc_vals R, sc_c w R u y z * recW w (insert (u, y) R) =
      recW w R / (unrev R).card := by
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  unfold sc_c
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ← Finset.mul_sum, sc_sum_vals_recW w hu]
  simp only [hz, ite_true]
  unfold sc_t
  field_simp
  ring

/-! ### The step kernel -/

/-- The step kernel: draw `u` uniform among the unrevealed points, `z` from `c(u, h u, ·)`, `g'`
from the kernel `K' u (h u)` of `R ∪ (u, h u)`, and output `g = swap(h u, z) ∘ g'`. -/
private noncomputable def sc_stepK (w : (α ≃ β) → ℝ) (R : Finset (α × β))
    (K' : α → β → (α ≃ β) → (α ≃ β) → ℝ) (h g : α ≃ β) : ℝ :=
  1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R,
    sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z))

/-- The step kernel is nonnegative. -/
private lemma sc_step_nonneg {w : (α ≃ β) → ℝ} (hH : CondMarginalBound w)
    {R : Finset (α × β)} (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R)
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) (h g : α ≃ β) :
    0 ≤ sc_stepK w R K' h g := by
  unfold sc_stepK
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun z _ => ?_)
  exact mul_nonneg (sc_c_nonneg hH hr hW hu _ _) ((hK' u hu (h u)).1 _ _)

/-- The rows of the step kernel sum to one. -/
private lemma sc_step_rowsum {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) (hV : (sc_vals R).card = (unrev R).card)
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) {h : α ≃ β}
    (hh : Extends R h) : ∑ g, sc_stepK w R K' h g = 1 := by
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  unfold sc_stepK
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z _ => by
    rw [sc_sum_trans_swap (K' u (h u) h) (h u) z,
      (hK' u hu (h u)).2.1 h (sc_extends_insert.2 ⟨rfl, hh⟩), mul_one]]
  rw [Finset.sum_congr rfl fun u hu =>
    sc_sum_c w hW hV hu ((sc_apply_mem_vals hh u).2 hu)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp

/-- The step kernel is supported on the extensions of the record. -/
private lemma sc_step_support {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) {h g : α ≃ β}
    (hh : Extends R h) (hne : sc_stepK w R K' h g ≠ 0) : Extends R g := by
  unfold sc_stepK at hne
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := (hK' u hu (h u)).2.2.1 h _ (sc_extends_insert.2 ⟨rfl, hh⟩)
    (right_ne_zero_of_mul hne)
  exact (sc_extends_trans_swap ((sc_apply_mem_vals hh u).2 hu) hz g).1
    (sc_extends_insert.1 h1).2

/-- The mixture of one `(u, z)` branch of the step kernel. -/
private lemma sc_mix_branch {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) {h0 : α ≃ β} (h0R : Extends R h0)
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y))
    {u : α} (hu : u ∈ unrev R) {z : β} (hz : z ∈ sc_vals R) (g : α ≃ β) :
    ∑ h ∈ sc_ext R, w h * (sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z))) =
      if g u = z ∧ Extends R g then recW w R / (sc_ext R).card else 0 := by
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  have hN : (0 : ℝ) < (sc_ext R).card := by
    exact_mod_cast Finset.card_pos.2 ⟨h0, sc_mem_ext.2 h0R⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h => h u) (t := sc_vals R)
    (fun h hh => (sc_apply_mem_vals (sc_mem_ext.1 hh) u).2 hu)]
  have step : ∀ y ∈ sc_vals R,
      ∑ h ∈ (sc_ext R).filter (fun h => h u = y),
        w h * (sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z))) =
      sc_c w R u y z * (if g u = z ∧ Extends R g then
        recW w (insert (u, y) R) * (unrev R).card / (sc_ext R).card else 0) := by
    intro y hy
    rw [sc_filter_ext]
    calc ∑ h ∈ sc_ext (insert (u, y) R),
          w h * (sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z)))
        = sc_c w R u y z * ∑ h ∈ sc_ext (insert (u, y) R),
            w h * K' u y h (g.trans (Equiv.swap y z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [(sc_extends_insert.1 (sc_mem_ext.1 hh)).1]
          ring
      _ = _ := by
          have hiff : Extends (insert (u, y) R) (g.trans (Equiv.swap y z)) ↔
              g u = z ∧ Extends R g := by
            rw [sc_extends_insert, sc_extends_trans_swap hy hz, Equiv.trans_apply,
              Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
          rw [(hK' u hu y).2.2.2.1]
          simp only [hiff]
          congr 1
          split_ifs
          · have hc := sc_card_ext_insert h0R hu hy
            have hN' : (0 : ℝ) < (sc_ext (insert (u, y) R)).card := by
              rcases Nat.eq_zero_or_pos (sc_ext (insert (u, y) R)).card with h | h
              · rw [h, mul_zero] at hc
                rw [← hc] at hN
                simp at hN
              · exact_mod_cast h
            rw [← hc]
            push_cast
            field_simp
          · rfl
  rw [Finset.sum_congr rfl step]
  by_cases hP : g u = z ∧ Extends R g
  · simp only [hP, and_self, ite_true]
    simp_rw [mul_div_assoc', ← mul_assoc]
    rw [← Finset.sum_div, ← Finset.sum_mul, sc_sum_c_recW w hr hW hu hz]
    field_simp
  · simp [hP]

/-- The mixture of the step kernel over the extensions of the record is uniform. -/
private lemma sc_step_mix {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) {h0 : α ≃ β} (h0R : Extends R h0)
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) (g : α ≃ β) :
    ∑ h ∈ sc_ext R, w h * sc_stepK w R K' h g =
      if Extends R g then recW w R / (sc_ext R).card else 0 := by
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  unfold sc_stepK
  calc ∑ h ∈ sc_ext R, w h * (1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R,
        sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z)))
      = 1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R, ∑ h ∈ sc_ext R,
          w h * (sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
        ring
    _ = 1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R,
          (if g u = z ∧ Extends R g then recW w R / (sc_ext R).card else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun z hz =>
          sc_mix_branch hr hW h0R hK' hu hz g
    _ = _ := by
        by_cases hg : Extends R g
        · have hin : ∀ u ∈ unrev R, ∑ z ∈ sc_vals R,
              (if g u = z ∧ Extends R g then recW w R / (sc_ext R).card else 0) =
                recW w R / (sc_ext R).card := by
            intro u hu
            simp [hg, Finset.sum_ite_eq, (sc_apply_mem_vals hg u).2 hu]
          rw [Finset.sum_congr rfl hin]
          simp only [Finset.sum_const, nsmul_eq_mul, hg, ite_true]
          field_simp
        · simp [hg]

/-- The disagreement mass of the step kernel, branch by branch. -/
private lemma sc_step_dis_eq (w : (α ≃ β) → ℝ) (R : Finset (α × β))
    (K' : α → β → (α ≃ β) → (α ≃ β) → ℝ) (h : α ≃ β) (x : α) :
    ∑ g, (if g x = h x then 0 else sc_stepK w R K' h g) =
      1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R, sc_c w R u (h u) z *
        ∑ g, (if (g.trans (Equiv.swap (h u) z)) x = h x then 0 else 1) * K' u (h u) h g := by
  have e1 : ∀ g, (if g x = h x then 0 else sc_stepK w R K' h g) =
      (if g x = h x then 0 else 1) * sc_stepK w R K' h g := fun g => by
    split_ifs <;> simp
  have e2 : ∀ u z, ∑ g : α ≃ β, (if g x = h x then (0 : ℝ) else 1) *
      K' u (h u) h (g.trans (Equiv.swap (h u) z)) =
      ∑ g, (if (g.trans (Equiv.swap (h u) z)) x = h x then 0 else 1) * K' u (h u) h g := by
    intro u z
    rw [← sc_sum_trans_swap _ (h u) z]
    simp
  simp_rw [e1]
  unfold sc_stepK
  calc ∑ g : α ≃ β, (if g x = h x then (0 : ℝ) else 1) * (1 / ((unrev R).card : ℝ) *
        ∑ u ∈ unrev R, ∑ z ∈ sc_vals R,
          sc_c w R u (h u) z * K' u (h u) h (g.trans (Equiv.swap (h u) z)))
      = 1 / ((unrev R).card : ℝ) * ∑ u ∈ unrev R, ∑ z ∈ sc_vals R, sc_c w R u (h u) z *
          ∑ g : α ≃ β, (if g x = h x then (0 : ℝ) else 1) *
            K' u (h u) h (g.trans (Equiv.swap (h u) z)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun g _ => ?_
        ring
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        rw [e2]

/-- The branch `u = x` of the disagreement mass: `x` disagrees iff `z ≠ h x`. -/
private lemma sc_dis_self {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) {h : α ≃ β}
    (hh : Extends R h) {x : α} (hx : x ∈ unrev R) (z : β) :
    ∑ g, (if (g.trans (Equiv.swap (h x) z)) x = h x then 0 else 1) * K' x (h x) h g =
      if z = h x then 0 else 1 := by
  have hh' : Extends (insert (x, h x) R) h := sc_extends_insert.2 ⟨rfl, hh⟩
  have e : ∀ g : α ≃ β, (if (g.trans (Equiv.swap (h x) z)) x = h x then (0 : ℝ) else 1) *
      K' x (h x) h g = (if z = h x then 0 else 1) * K' x (h x) h g := by
    intro g
    by_cases hK : K' x (h x) h g = 0
    · simp [hK]
    · have hgx : g x = h x :=
        (sc_extends_insert.1 ((hK' x hx (h x)).2.2.1 h g hh' hK)).1
      simp [hgx]
  rw [Finset.sum_congr rfl fun g _ => e g, ← Finset.mul_sum, (hK' x hx (h x)).2.1 h hh',
    mul_one]

/-- A branch `u ≠ x` of the disagreement mass: either the recursive output disagrees at `x`,
or the transposition moves the value `h x`. -/
private lemma sc_dis_other {w : (α ≃ β) → ℝ} {R : Finset (α × β)}
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) {h : α ≃ β}
    (hh : Extends R h) (hwh : 0 < w h) {x u : α} (hu : u ∈ unrev R) (hux : u ≠ x) (z : β) :
    ∑ g, (if (g.trans (Equiv.swap (h u) z)) x = h x then 0 else 1) * K' u (h u) h g ≤
      seqBound ((unrev R).card - 1) + (if z = h x then 1 else 0) := by
  have hh' : Extends (insert (u, h u) R) h := sc_extends_insert.2 ⟨rfl, hh⟩
  have hne : h x ≠ h u := fun e => hux (h.injective e).symm
  have hpt : ∀ g : α ≃ β, (if (g.trans (Equiv.swap (h u) z)) x = h x then (0 : ℝ) else 1) *
      K' u (h u) h g ≤ (if g x = h x then 0 else 1) * K' u (h u) h g +
        (if z = h x then 1 else 0) * K' u (h u) h g := by
    intro g
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ ((hK' u hu (h u)).1 h g)
    by_cases h1 : g x = h x
    · by_cases h2 : z = h x
      · simp only [h1, h2, ite_true, zero_add]
        split_ifs <;> norm_num
      · have : (g.trans (Equiv.swap (h u) z)) x = h x := by
          rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne hne (Ne.symm h2)]
        simp [this, h1, h2]
    · simp only [h1, ite_false]
      split_ifs <;> norm_num
  have hD := (hK' u hu (h u)).2.2.2.2 h hh' hwh x
  rw [sc_unrev_insert, Finset.card_erase_of_mem hu] at hD
  calc _ ≤ ∑ g : α ≃ β, ((if g x = h x then 0 else 1) * K' u (h u) h g +
          (if z = h x then 1 else 0) * K' u (h u) h g) := Finset.sum_le_sum fun g _ => hpt g
    _ = ∑ g, (if g x = h x then 0 else K' u (h u) h g) + (if z = h x then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, (hK' u hu (h u)).2.1 h hh', mul_one]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> simp
    _ ≤ _ := by gcongr

/-- **The disagreement bound** of the step kernel: `b(r) = 2/r² + ((r − 1)/r) b(r − 1)`. -/
private lemma sc_step_dis {w : (α ≃ β) → ℝ} (hH : CondMarginalBound w) {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) (hV : (sc_vals R).card = (unrev R).card)
    {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) {h : α ≃ β}
    (hh : Extends R h) (hwh : 0 < w h) (x : α) :
    ∑ g, (if g x = h x then 0 else sc_stepK w R K' h g) ≤ seqBound (unrev R).card := by
  by_cases hx : x ∈ unrev R
  swap
  · rw [Finset.sum_eq_zero fun g _ => ?_]
    · exact sc_seqBound_nonneg _
    · by_cases hK : sc_stepK w R K' h g = 0
      · simp [hK]
      · have hg := sc_step_support hK' hh hK
        simp only [sc_mem_unrev, not_forall, not_not] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        simp [hg p hp, hh p hp]
  have hr' : (2 : ℝ) ≤ (unrev R).card := by exact_mod_cast hr
  have hxV : h x ∈ sc_vals R := (sc_apply_mem_vals hh x).2 hx
  rw [sc_step_dis_eq, ← Finset.add_sum_erase _ _ hx]
  have hTx : ∑ z ∈ sc_vals R, sc_c w R x (h x) z *
      ∑ g, (if (g.trans (Equiv.swap (h x) z)) x = h x then 0 else 1) * K' x (h x) h g ≤
        1 / (unrev R).card := by
    simp_rw [sc_dis_self hK' hh hx]
    calc _ ≤ ∑ z ∈ sc_vals R, sc_t w R x z / (unrev R).card := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : z = h x
          · simp only [hz, ite_true, mul_zero]
            exact div_nonneg (sc_t_nonneg hH hr hW hx _) (by positivity)
          · simp [sc_c, hz]
      _ = _ := by rw [← Finset.sum_div, sc_sum_t_vals w hW hV hx]
  have hTu : ∀ u ∈ (unrev R).erase x, ∑ z ∈ sc_vals R, sc_c w R u (h u) z *
      ∑ g, (if (g.trans (Equiv.swap (h u) z)) x = h x then 0 else 1) * K' u (h u) h g ≤
        seqBound ((unrev R).card - 1) + sc_t w R u (h x) / (unrev R).card := by
    intro u hu'
    obtain ⟨hux, hu⟩ := Finset.mem_erase.1 hu'
    have hne : h x ≠ h u := fun e => hux (h.injective e).symm
    calc _ ≤ ∑ z ∈ sc_vals R, sc_c w R u (h u) z *
          (seqBound ((unrev R).card - 1) + (if z = h x then 1 else 0)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (sc_dis_other hK' hh hwh hu hux z) (sc_c_nonneg hH hr hW hu _ _)
      _ = seqBound ((unrev R).card - 1) + sc_c w R u (h u) (h x) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            sc_sum_c w hW hV hu ((sc_apply_mem_vals hh u).2 hu), one_mul]
          simp [Finset.sum_ite_eq', hxV]
      _ = _ := by simp [sc_c, hne]
  have hsum_t : ∑ u ∈ (unrev R).erase x, sc_t w R u (h x) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x _)
      fun u hu _ => sc_t_nonneg hH hr hW hu _).trans (sc_sum_t_unrev w hW hxV).le
  have hB := sc_seqBound_nonneg ((unrev R).card - 1)
  have hcard : (((unrev R).erase x).card : ℝ) = (unrev R).card - 1 := by
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum := Finset.sum_le_sum hTu
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_div] at hsum
  rw [sc_seqBound_rec hr]
  have hr0 : (0 : ℝ) < (unrev R).card := by linarith
  calc _ ≤ 1 / ((unrev R).card : ℝ) * (1 / (unrev R).card +
        ((((unrev R).card : ℝ) - 1) * seqBound ((unrev R).card - 1) +
          1 / (unrev R).card)) := by
        gcongr
        calc _ ≤ _ := hsum
          _ ≤ _ := by gcongr
    _ = _ := by
        field_simp
        ring

/-- **The induction step**: the step kernel is good. -/
private lemma sc_good_step {w : (α ≃ β) → ℝ} (hH : CondMarginalBound w) {R : Finset (α × β)}
    (hr : 2 ≤ (unrev R).card) (hW : 0 < recW w R) {K' : α → β → (α ≃ β) → (α ≃ β) → ℝ}
    (hK' : ∀ u ∈ unrev R, ∀ y, sc_Good w (insert (u, y) R) (K' u y)) :
    sc_Good w R (sc_stepK w R K') := by
  obtain ⟨h0, hh0⟩ : (sc_ext R).Nonempty := by
    rw [sc_recW_eq] at hW
    exact Finset.nonempty_of_sum_ne_zero hW.ne'
  have h0R := sc_mem_ext.1 hh0
  have hV := sc_card_vals h0R
  exact ⟨sc_step_nonneg hH hr hW hK', fun h hh => sc_step_rowsum hr hW hV hK' hh,
    fun h g hh hne => sc_step_support hK' hh hne, sc_step_mix hr hW h0R hK',
    fun h hh hwh x => sc_step_dis hH hr hW hV hK' hh hwh x⟩

/-- **The induction** on the number of unrevealed points: every record has a good kernel. -/
private lemma sc_exists_good (w : (α ≃ β) → ℝ) (hw : ∀ h, 0 ≤ w h) (hH : CondMarginalBound w) :
    ∀ r, ∀ R : Finset (α × β), (unrev R).card = r → ∃ K, sc_Good w R K := by
  intro r
  induction r with
  | zero => exact fun R hR => sc_good_base w R (by omega)
  | succ r ih =>
    intro R hR
    by_cases hr : r = 0
    · exact sc_good_base w R (by omega)
    by_cases hW : recW w R = 0
    · exact sc_good_zero w hw R hW
    have hW' : 0 < recW w R :=
      lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hw h) (Ne.symm hW)
    have hK : ∀ u y, ∃ K, u ∈ unrev R → sc_Good w (insert (u, y) R) K := by
      intro u y
      by_cases hu : u ∈ unrev R
      · obtain ⟨K, hK⟩ := ih (insert (u, y) R)
          (by rw [sc_unrev_insert, Finset.card_erase_of_mem hu, hR, Nat.add_sub_cancel])
        exact ⟨K, fun _ => hK⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hu⟩
    choose K' hK' using hK
    exact ⟨_, sc_good_step hH (by omega) hW' fun u hu y => hK' u y hu⟩

/-- The dyadic bound `∑_{s=2}^{2^n} 1/s ≤ n`. -/
private lemma sc_sum_inv_le (n : ℕ) : ∑ s ∈ Finset.Icc 2 (2 ^ n : ℕ), (1 : ℝ) / s ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_consecutive _ (show 2 ≤ 2 ^ n + 1 by
      omega) (show 2 ^ n + 1 ≤ 2 ^ (n + 1) + 1 by rw [pow_succ]; omega),
      Finset.Ico_add_one_right_eq_Icc]
    have hblock : ∑ s ∈ Finset.Ico (2 ^ n + 1 : ℕ) (2 ^ (n + 1) + 1), (1 : ℝ) / s ≤ 1 := by
      calc _ ≤ ∑ s ∈ Finset.Ico (2 ^ n + 1 : ℕ) (2 ^ (n + 1) + 1), (1 : ℝ) / 2 ^ n := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs' : 2 ^ n + 1 ≤ s := (Finset.mem_Ico.1 hs).1
            have : ((2 : ℝ) ^ n) ≤ s := by exact_mod_cast (show 2 ^ n ≤ s by omega)
            gcongr
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, pow_succ]
            have : 2 ^ n * 2 + 1 - (2 ^ n + 1) = 2 ^ n := by omega
            rw [this]
            push_cast
            field_simp
    push_cast
    linarith

/-- **The sequential coupling** (proof of `SeqCoupling.exists_seqKernel`): the good kernel of the
empty record. -/
private theorem sc_exists_seqKernel (w : (α ≃ β) → ℝ) (hw : ∀ h, 0 ≤ w h)
    (hH : CondMarginalBound w) :
    ∃ K : (α ≃ β) → (α ≃ β) → ℝ,
      (∀ h g, 0 ≤ K h g) ∧ (∀ h, ∑ g, K h g = 1) ∧
      (∀ g, ∑ h, w h * K h g = (∑ h, w h) / Fintype.card (α ≃ β)) ∧
      ∀ h, 0 < w h → ∀ x : α,
        ∑ g, (if g x = h x then 0 else K h g) ≤ seqBound (Fintype.card α) := by
  have hE : ∀ h : α ≃ β, Extends (∅ : Finset (α × β)) h := fun h p hp => absurd hp (by simp)
  have hext : sc_ext (∅ : Finset (α × β)) = Finset.univ := by
    ext h
    simp [sc_mem_ext, hE h]
  have hU : unrev (∅ : Finset (α × β)) = Finset.univ := by
    ext a
    simp [unrev]
  obtain ⟨K, hK0, hK1, -, hK3, hK4⟩ :=
    sc_exists_good w hw hH _ (∅ : Finset (α × β)) rfl
  refine ⟨K, hK0, fun h => hK1 h (hE h), fun g => ?_, fun h hwh x => ?_⟩
  · have := hK3 g
    rw [hext, sc_recW_eq, hext] at this
    simpa [hE g] using this
  · have := hK4 h (hE h) hwh x
    rwa [hU, Finset.card_univ] at this

/-- **`b(m) ≤ 2n/m` for `m ≤ 2^n`** (proof of `SeqCoupling.seqBound_le`). -/
private theorem sc_seqBound_le {n m : ℕ} (hm : m ≤ 2 ^ n) : seqBound m ≤ 2 * n / m := by
  unfold seqBound
  have hS : ∑ s ∈ Finset.Icc 2 m, (1 : ℝ) / s ≤ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hm)
      fun s _ _ => by positivity).trans (sc_sum_inv_le n)
  rw [div_mul_eq_mul_div]
  gcongr

end SeqCouplingProof

/-- **The sequential coupling** [WT26, proof of Lemma 4.13]: for a nonnegative weight satisfying
the hereditary conditional marginal bound, there is a Markov kernel `K` (from `h` to `g`) whose
mixture over `w` is uniform, `∑_h w(h) K(h, g) = (∑ w)/|α ≃ β|`, and such that for every `h` of
positive weight and every point `x`, `K(h, {g : g x ≠ h x}) ≤ b(|α|)`. -/
theorem exists_seqKernel (w : (α ≃ β) → ℝ) (hw : ∀ h, 0 ≤ w h) (hH : CondMarginalBound w) :
    ∃ K : (α ≃ β) → (α ≃ β) → ℝ,
      (∀ h g, 0 ≤ K h g) ∧ (∀ h, ∑ g, K h g = 1) ∧
      (∀ g, ∑ h, w h * K h g = (∑ h, w h) / Fintype.card (α ≃ β)) ∧
      ∀ h, 0 < w h → ∀ x : α,
        ∑ g, (if g x = h x then 0 else K h g) ≤ seqBound (Fintype.card α) := by
  exact sc_exists_seqKernel w hw hH

/-- **`b(m) ≤ 2n/m` for `m ≤ 2^n`**, from `∑_{s=2}^{2^n} 1/s ≤ n`. -/
theorem seqBound_le {n m : ℕ} (hm : m ≤ 2 ^ n) : seqBound m ≤ 2 * n / m := by
  exact sc_seqBound_le hm

end QuantumQueryProblems.WeldedTrees.SeqCoupling
