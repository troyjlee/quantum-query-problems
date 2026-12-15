import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.SeedTarget

set_option linter.style.header false

/-!
# An operational two-level search by the signed dual

The promise on the positive input consists of a collision whose row has
large total mass from marked seeds. The negative input has no collision.
Neither promise involves uniqueness or a successful sample event.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths FiveEighths.Signed Finset

namespace Seed

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A B : Finset V} {ρ L R U : ℝ} {p : V → V → ℝ}

variable {X Y : Type} {l : X → V → Bool} {r : Y → V → Bool} {G : SimpleGraph V}

def cost (a b R L ρ U : ℝ) :=
  complementCost a R ρ L + correctionCost a R L +
    (Real.sqrt (R * L * (1 / U)) + Real.sqrt (b * (1 + 1 / (ρ * U))))

theorem row_factor (d : Rates A p ρ L) (hR : 0 ≤ R) (hL : 0 ≤ L) (hU : 0 < U)
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R) {i : Y → V}
    (hi : ∀ y, r y (i y) = true) (hy : ∀ y, U ≤ mass A p (r y) (i y)) :
    Factor l r (fun x y => if l x (i y) = true then 0 else target A p ρ (l x) (r y) (i y))
      (Real.sqrt (R * L * (1 / U))) := by
  refine Factor.support (fun _ => univ) (fun y => {i y})
    (fun x => tag A p ρ (leave A) (fun _ => univ) (fun _ => 1) (l x))
    (fun y j => tag A p ρ (leave A) (fun _ => univ)
      (fun _ => (mass A p (r y) j)⁻¹) (r y) j)
    ?_ (by positivity) (by positivity) ?_ ?_
  · intro x y
    rw [univ_inter,sum_singleton,hi y,target_tag_dot d]
  · intro x
    refine (tag_total d _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ hL)
    simpa using hl x
  · intro y
    rw [sum_singleton]
    exact target_tag_mass d _ (hy y) hU

theorem column_factor (d : Rates A p ρ L) (hU : 0 < U)
    (hn : ∀ x, ¬HasCollision G (l x)) {i u : Y → V}
    (hi : ∀ y, r y (i y) = true) (hu : ∀ y, r y (u y) = true)
    (hb : ∀ y, u y ∈ B) (he : ∀ y, G.Adj (i y) (u y))
    (hy : ∀ y, U ≤ mass A p (r y) (i y)) :
    Factor l r (fun x y => if l x (i y) = true then target A p ρ (l x) (r y) (i y) else 0)
      (Real.sqrt (B.card * (1 + 1 / (ρ * U)))) := by
  have hp := d.pos
  refine Factor.support (fun _ => B) (fun y => {u y}) (fun x _ => register p ρ A (l x))
    (fun y _ => pinned A p ρ (r y) (i y))
    ?_ (Nat.cast_nonneg _) (by positivity) ?_ ?_
  · intro x y
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (hb y)),sum_singleton,hu y,
      pinned_dot d _ _ (hi y)]
    split
    next h =>
      exact (ite_eq_right (show ¬l x (i y) = true from
        fun hx => hn x ⟨i y,u y,he y,hx,h⟩)).symm
    · rfl
  · intro x
    simp [register_mass d]
  · intro y
    rw [sum_singleton]
    exact pinned_mass d _ (hi y) (hy y) hU

open Classical in
omit [DecidableEq V] in
theorem factor (d : Rates A p ρ L) (hR : 0 ≤ R) (hL : 0 ≤ L) (hU : 0 < U)
    (hn : ∀ x, ¬HasCollision G (l x))
    (hl : ∀ x, ((markedIn A (l x)).card : ℝ) ≤ R)
    (hr : ∀ y, ((markedIn A (r y)).card : ℝ) ≤ R) {i u : Y → V}
    (hi : ∀ y, r y (i y) = true) (hu : ∀ y, r y (u y) = true)
    (hb : ∀ y, u y ∈ B) (he : ∀ y, G.Adj (i y) (u y))
    (hy : ∀ y, U ≤ mass A p (r y) (i y)) :
    Factor l r (fun _ _ => 1) (cost A.card B.card R L ρ U) := by
  have h₁ := complement d hR hL hl hr
  have h₂ := correction d hR hL hl (fun y => hU.trans_le (hy y))
  have h₃ := row_factor d hR hL hU hl hi hy
  have h₄ := column_factor d hU hn hi hu hb he hy
  refine ((h₁.add h₂).add (h₃.add h₄)).congr fun x y => ?_
  split <;> ring

def Heavy (G : SimpleGraph V) (A B : Finset V) (p : V → V → ℝ) (U : ℝ)
    (x : V → Bool) : Prop :=
  ∃ i ∈ A, ∃ u ∈ B, G.Adj i u ∧ x i = true ∧ x u = true ∧ U ≤ mass A p x i

omit [Fintype V] [DecidableEq V] in
theorem Heavy.collision {x : V → Bool} (h : Heavy G A B p U x) : HasCollision G x := by
  obtain ⟨i,_,u,_,he,hx,hy,_⟩ := h
  exact ⟨i,u,he,hx,hy⟩

def queries (a b R L ρ U : ℝ) (s : ℕ) := 4 * s * ⌊8192 * (1 + cost a b R L ρ U)⌋₊

theorem search (G : SimpleGraph V) (B : Finset V) (d : Rates A p ρ L)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hU : 0 < U) {s : ℕ} (hs : 1 ≤ s) :
    Procedure (queries A.card B.card R L ρ U s) ((1 / 2) ^ s)
      (fun x => ((A ∩ marked x).card : ℝ) ≤ R)
      (fun x o => (¬ HasCollision G x → o = false) ∧ (Heavy G A B p U x → o = true)) := by
  classical
  let N := {x : V → Bool // ¬ HasCollision G x ∧ ((A ∩ marked x).card : ℝ) ≤ R}
  let M := {y : V → Bool // Heavy G A B p U y ∧ ((A ∩ marked y).card : ℝ) ≤ R}
  have hh : ∀ y : M, Heavy G A B p U y.val := fun y => y.property.1
  unfold Heavy at hh
  choose i hi u hu he hx hy hm using hh
  have f : Factor (fun x : N => x.val) (fun y : M => y.val) (fun _ _ => 1)
      (cost A.card B.card R L ρ U) := factor d hR hL hU (fun x => x.property.1)
    (fun x => by rw [markedIn_eq]; exact x.property.2)
    (fun y => by rw [markedIn_eq]; exact y.property.2) hx hy hu he hm
  obtain ⟨Q,hQ,hn,hp⟩ := f.realizesAmplified
    (by unfold cost complementCost correctionCost; positivity) hs
  refine Procedure.test hQ id (by positivity) fun x h o hbad => ?_
  cases o
  · simp only [id,imp_true_iff,Bool.false_eq_true,imp_false,true_and,not_not] at hbad
    exact ⟨⟨fun h => (h hbad.collision).elim,fun _ => rfl⟩,hp ⟨x,hbad,h⟩⟩
  · simp only [id,imp_true_iff,Bool.true_eq_false,imp_false,and_true,not_not] at hbad
    exact ⟨⟨fun _ => rfl,fun h => (hbad h.collision).elim⟩,hn ⟨x,hbad,h⟩⟩

end Seed

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
