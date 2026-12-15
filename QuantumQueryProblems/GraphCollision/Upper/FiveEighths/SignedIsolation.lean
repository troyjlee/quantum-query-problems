import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedMasks
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.SignedWeights
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Thin
import QuantumQueryComplexity.Quantum.PromiseOr

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Removing the positive promise in bipartite graph collision

Keep a subset of rows and remove edges at the other rows. An input is useful
for the restricted test when exactly one row participating in any collision
is kept. That row still has a marked neighbor, and every marked column has
at most one marked neighbor. The signed weighted combination above only
pays the square root of the number of dyadic guesses.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open QuantumQueryComplexity Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {q : ℕ}

/-- Promise made to each of the subgraph tests. -/
def ThinTest (H : SimpleGraph V) (A B : Finset V) (q : ℕ) : Prop :=
  ∃ P : (V → Bool) → Bool → ℝ,
    Realizes (id : (V → Bool) → V → Bool) q P ∧
    IsPromiseLaw P (fun x => HasCollision H x ∧ Thin H A B x)
      (fun x => ¬ HasCollision H x) (1 / 3)

namespace Isolation

open Classical in
/-- The rows incident to at least one marked edge. -/
noncomputable def active (G : SimpleGraph V) (A B : Finset V)
    (x : V → Bool) : Finset V :=
  A.filter fun v => x v = true ∧ ∃ u ∈ B, G.Adj u v ∧ x u = true

theorem active_nonempty (s : Sides G A B) {x : V → Bool} (h : HasCollision G x) :
    (active G A B x).Nonempty := by
  classical
  obtain ⟨u, hu, v, hv, he, hxu, hxv⟩ := s.collision h
  exact ⟨v, mem_filter.mpr ⟨hv, hxv, u, hu, he, hxu⟩⟩

/-- Restrict to rows retained by the public mask. -/
def restrictRows (G : SimpleGraph V) (A : Finset V) (f : V → Bool) : SimpleGraph V :=
  isolate G (A \ marked f)

theorem restrictRows_le (G : SimpleGraph V) (A : Finset V) (f : V → Bool) :
    restrictRows G A f ≤ G := fun _ _ h => h.1

theorem single_active (s : Sides G A B) {x f : V → Bool}
    (h : (active G A B x ∩ marked f).card = 1) :
    HasCollision (restrictRows G A f) x ∧ Thin (restrictRows G A f) A B x := by
  classical
  obtain ⟨v, heq⟩ := card_eq_one.mp h
  obtain ⟨hv, hunique⟩ := eq_singleton_iff_unique_mem.mp heq
  obtain ⟨hva, hvf⟩ := mem_inter.mp hv
  obtain ⟨hvA, hvx, u, huB, huv, hux⟩ := mem_filter.mp hva
  have eqv (a : V) (ha : a ∈ B) (hxa : x a = true) (b : V) (hb : b ∈ A)
      (he : (restrictRows G A f).Adj a b) (hxb : x b = true) : b = v := by
    apply hunique
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb, hxb, a, ha, he.1, hxa⟩,
      by_contra fun hbf => he.2.2 (mem_sdiff.mpr ⟨hb, hbf⟩)⟩
  refine ⟨⟨u, v, ⟨huv, ?_, ?_⟩, hux, hvx⟩, ?_⟩
  · exact fun h' => disjoint_left.mp s.disj (mem_sdiff.mp h').1 huB
  · exact fun h' => (mem_sdiff.mp h').2 hvf
  · exact fun a ha hxa b hb e hxb c hc e' hxc =>
      (eqv a ha hxa c hc e' hxc).trans (eqv a ha hxa b hb e hxb).symm

/-- Signed certificate for unrestricted graph collision on the two sides. -/
theorem factor (s : Sides G A B)
    (tests : ∀ H : SimpleGraph V, H ≤ G → ThinTest H A B q) :
    Signed.Factor (fun x : {x // ¬ HasCollision G x} => x.1)
      (fun y : {y // HasCollision G y} => y.1) (fun _ _ => 1)
      (Real.sqrt (guesses (Fintype.card V) * Average.charge q ^ 2 * (1 / (1 / 8)))) := by
  classical
  have masks (f : V → Bool) : ThinTest (restrictRows G A f) A B q :=
    tests _ (restrictRows_le _ _ _)
  unfold ThinTest at masks
  choose P hP hgood using masks
  refine Signed.weightedTests (fun x : {x // ¬ HasCollision G x} => x.1)
    (fun y : {y // HasCollision G y} => y.1)
    weight (fun y => univ.filter fun f => (active G A B y.1 ∩ marked f).card = 1)
    P hP ?_ ?_ weight_nonneg weight_sum (by norm_num : (0 : ℝ) < 1 / 8)
    (fun y => weight_good _ (active_nonempty s y.2))
  · intro x f
    apply (hgood f).2
    exact fun h => x.2 (h.mono (restrictRows_le G A f))
  · intro y f hf
    exact (hgood f).1 y.1 (single_active s (mem_filter.mp hf).2)

end Isolation

/-- The fixed cost of removing the promise at error `1/16`. -/
noncomputable def isolationBudget (n q : ℕ) : ℕ :=
  ⌊8192 * (1 + Real.sqrt (Isolation.guesses n * Average.charge q ^ 2 * (1 / (1 / 8))))⌋₊

theorem isolationBudget_le (n q : ℕ) :
    (isolationBudget n q : ℝ) ≤
      10 ^ 6 * ((q : ℝ) + 1) * Real.sqrt (Isolation.guesses n) := by
  have hq := Average.charge_pos q
  have hg : (1 : ℝ) ≤ Isolation.guesses n :=
    by exact_mod_cast (Nat.succ_pos (Nat.clog 2 n))
  have hg' : 1 ≤ Real.sqrt (Isolation.guesses n) := by
    simpa using Real.sqrt_le_sqrt hg
  unfold isolationBudget
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
  have h8 : Real.sqrt (1 / ((1 : ℝ) / 8)) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h := mul_le_mul_of_nonneg_left h8
    (mul_nonneg (Real.sqrt_nonneg (Isolation.guesses n)) hq.le)
  unfold Average.charge at h ⊢
  linarith only [h, hg', show 0 ≤ (q : ℝ) * Real.sqrt (Isolation.guesses n) by positivity]

/-- Removing the positive promise incurs only a square root of a logarithm. -/
theorem Sides.exists_isolatedTest (s : Sides G A B)
    (tests : ∀ H : SimpleGraph V, H ≤ G → ThinTest H A B q) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (isolationBudget (Fintype.card V) q) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) (1 / 16) := by
  classical
  obtain ⟨P, hP, hn, hy⟩ := (Isolation.factor s tests).realizes (Real.sqrt_nonneg _)
  exact ⟨P, hP, fun y h => hy ⟨y,h⟩, fun x h => hn ⟨x,h⟩⟩

/-- Amplified restriction test at error `2⁻ˢ`. -/
theorem Sides.exists_isolatedTest_amplified (s : Sides G A B)
    (tests : ∀ H : SimpleGraph V, H ≤ G → ThinTest H A B q)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (4 * k * isolationBudget (Fintype.card V) q) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x) ((1 / 2) ^ k) := by
  classical
  obtain ⟨P, hP, hn, hy⟩ :=
    (Isolation.factor s tests).realizesAmplified (Real.sqrt_nonneg _) hk
  exact ⟨P, hP, fun y h => hy ⟨y,h⟩, fun x h => hn ⟨x,h⟩⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
