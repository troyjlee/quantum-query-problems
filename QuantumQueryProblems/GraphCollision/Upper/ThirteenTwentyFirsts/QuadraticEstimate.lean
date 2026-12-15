import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.BernoulliMedian

set_option linter.style.header false

/-!
# Computing a quadratic estimate from sampled marks

An earlier graph and the eligible row sets are frozen for the analysis.
The same error bound remains valid when estimating with a new center on
any subgraph and a subset of the original rows.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
variable {A B S : Finset V} {P ε : ℝ} {L l : ℕ}

/-- Parameters public before the two estimates. -/
structure Model (V : Type) where
  a : ℝ
  r : ℝ
  θ : ℝ
  M : ℝ
  H : ℝ
  A₀ : ℝ
  B₀ : ℝ
  h : ℝ
  Z : ℝ
  F : ℝ
  R : ℝ
  K : ℝ
  center : V → ℝ
  eligible : V → Finset V

namespace Model

variable {D : Model V}

def rate (D : Model V) := D.R / D.θ

def cost (D : Model V) (j : ℕ) :=
  (2 * j + 1) * samplingBudget D.a D.r D.rate

def observed (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ)
    (o : Record V) (i : V) :=
  batch (G.neighborFinset i) (estimate D.rate (o.2 ∩ D.eligible i) (entry G) z) o.1

def read (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℝ)
    {j : ℕ} (o : Samples V j) := readMedian (D.observed G z) o

def residual (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : V → Bool) (u : V) := |prediction G (A ∩ marked x) u - D.center u|

def errorBar (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : V → Bool) (i : V) :=
  allowance G i (D.residual G A x) D.θ D.M D.A₀ D.B₀ D.h

structure Valid (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Prop where
  bip : Sides G A B
  aPos : 0 < D.a
  rPos : 0 < D.r
  size : (A.card : ℝ) ≤ D.a
  center : ∀ u ∈ B, 0 ≤ D.center u ∧ D.center u ≤ D.Z ∧ D.center u ≤ D.θ
  scales : Bounds D.θ D.M D.H D.A₀ D.B₀ D.h
  k : 1 ≤ D.K
  z : 0 ≤ D.Z
  z1 : D.Z ≤ D.K * D.H
  z2 : D.Z ^ 2 ≤ D.K * D.H ^ 2
  tail : Tail B (rowCodegree G) (split D.θ D.M D.h) D.K D.A₀ D.B₀
  boost : 1 ≤ D.R
  small : D.R ≤ D.θ
  f : 0 < D.F
  samples : 10000 * D.K * D.F ^ 2 ≤ D.R

/-- The only input-dependent bounds needed for coordinate accuracy. -/
structure Frozen (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : V → Bool) : Prop where
  marks : ((A ∩ marked x).card : ℝ) ≤ D.r
  neighbors : ∀ u, prediction G (A ∩ marked x) u ≤ D.θ
  mass : ∀ i ∈ A, ∑ j ∈ (A ∩ marked x) ∩ D.eligible i,
    rowCodegree G i j ^ 2 ≤ 5 * D.M
  omitted : ∀ i ∈ A, 2 * D.F * (2 * D.θ * ∑ j ∈ (A ∩ marked x) \ D.eligible i,
    rowCodegree G i j) ≤ D.h

theorem observed_eq (D : Model V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : V → Bool) (w : Coins V) (z : V → ℝ) (i : V) :
    D.observed G z (ideal A x w) i = batch (G.neighborFinset i)
      (estimate D.rate ((A ∩ marked x) ∩ D.eligible i) (entry G) z) w := by
  have hs : selected A w ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi (u : V) (v : V → Bool) (hv : v = w.1 ∨ v = w.2) :
      estimate D.rate ((selected A w ∩ marked x) ∩ D.eligible i) (entry G) z u v =
      estimate D.rate ((A ∩ marked x) ∩ D.eligible i) (entry G) z u v := by
    unfold estimate
    refine congrArg (fun r => r - z u) (sum_subset
      (inter_subset_inter (inter_subset_inter hs (Subset.refl _)) (Subset.refl _)) ?_)
    intro j hj hn
    have h0 : ¬v j = true := by
      intro hvj
      obtain ⟨hm,hl⟩ := mem_inter.mp hj
      obtain ⟨ha,hx⟩ := mem_inter.mp hm
      apply hn
      refine mem_inter.mpr ⟨mem_inter.mpr ⟨?_,hx⟩,hl⟩
      rcases hv with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,hvj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,hvj⟩)
    simp [weight,h0]
  simp only [observed,ideal,batch,hi _ _ (.inl rfl),hi _ _ (.inr rfl)]

theorem codegree_mono (sub : G ≤ G₀) (i j : V) :
    rowCodegree G i j ≤ rowCodegree G₀ i j :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter
    (rect_neighbors_mono sub _) (rect_neighbors_mono sub _)))

def squareTarget (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : V → ℝ)
    (x : V → Bool) (i : V) :=
  ∑ u ∈ G.neighborFinset i, (prediction G (S ∩ marked x) u - z u) ^ 2

theorem Valid.simultaneous (d : D.Valid G₀ A B)
    (o : Overhead (Fintype.card V) P ε 400 L l)
    (sub : G ≤ G₀) (hs : S ⊆ A) (z : V → ℝ)
    (hz : ∀ u ∈ B, 0 ≤ z u ∧ z u ≤ D.Z ∧ z u ≤ D.θ) :
    Procedure (D.cost (repeats L l)) ε (D.Frozen G₀ A)
      (fun x (y : Samples V (repeats L l)) => ∀ i ∈ S,
        D.F * |D.read G z y i - squareTarget G S z x i| ≤ D.errorBar G₀ A x i) := by
  have hθ := d.scales.θ_pos
  have hR := d.boost
  have hρ : 0 < D.rate := by unfold rate; positivity
  have hρ' : D.rate ≤ 1 := (div_le_one hθ).mpr d.small
  have hR' : D.R ≤ D.θ * D.rate := by rw [rate,mul_div_cancel₀ _ hθ.ne']
  have hc := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans d.size
  have ht (x : V → Bool) : S ∩ marked x ⊆ A ∩ marked x :=
    inter_subset_inter hs (Subset.refl _)
  refine Procedure.weaken (Variance.simultaneous S d.aPos hc d.rPos hρ hρ' d.f
    (D.Frozen G₀ A) (D.observed G z) (squareTarget G S z) (D.errorBar G₀ A)
    (fun x hx => (Nat.cast_le.mpr (card_le_card (ht x))).trans hx.marks)
    ?_ (repeats L l)) (fun _ => id) (fun _ _ _ => id) le_rfl (median_error o S)
  intro x hx i hi
  simp only [observed_eq]
  have hn : G₀.neighborFinset i ⊆ B :=
    fun _ hu => d.bip.row (hs hi) ((G₀.mem_neighborFinset _ _).mp hu)
  refine graph_failure sub inter_subset_left (ht x) hn
    (fun u hu => ⟨(hz u hu).1,(hz u hu).2.1⟩)
    (fun u hu => (d.center u hu).2.1) d.scales d.k d.z d.z1 d.z2 d.tail
    ?_ hρ hρ' hR hR' d.f d.samples
    (fun u _ => (count_mono sub (ht x) u).trans (hx.neighbors u))
    (fun u hu => (hz u (hn (rect_neighbors_mono sub i hu))).2.2) ?_
  · refine le_trans ?_ (hx.mass i (hs hi))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (inter_subset_inter (ht x) (Subset.refl _)) (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (codegree_mono sub i j) 2
  · have he : (S ∩ marked x) \ ((S ∩ marked x) ∩ D.eligible i) ⊆
        (A ∩ marked x) \ D.eligible i := by
      intro j hj
      obtain ⟨hm,h'⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨ht x hm,fun hj' => h' (mem_inter.mpr ⟨hm,hj'⟩)⟩
    refine le_trans ?_ (hx.omitted i (hs hi))
    have hf := d.f
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact (sum_le_sum fun j _ => codegree_mono sub i j).trans
      (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => Nat.cast_nonneg _))

end Model
end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
