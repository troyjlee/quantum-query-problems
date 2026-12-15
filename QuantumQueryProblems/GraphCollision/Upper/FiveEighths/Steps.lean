import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.StepsRound

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Closing the two-volume recurrence

The `r + 1` possible row-decrease counts index the groups after `r` rounds.
At the last round each group has decreased at least one cap often enough to
invoke the elementary cover test. Executing the groups sequentially uses at
most `(L + 1)²` calls in total, including the final tests.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}
variable {P t m ε : ℝ} {q L : ℕ}

namespace Steps

/-- Finish by testing the smaller of the two caps in each group, accepting
if any of the cover tests accepts. -/
theorem Setup.finish (s : Setup G A B P t ε q) (hm : m ≤ 2 ^ L)
    {H : Groups V L} (sub : ∀ i, H i ≤ G) :
    Procedure ((L + 1) * q) (((L + 1 : ℕ) : ℝ) * ε) (Valid G A B P m H)
      (fun x out => out = true ↔ HasCollision G x) := by
  classical
  have ht : 1 ≤ t ^ 2 := one_le_pow₀ s.ht
  have small : ∀ i : Fin (L + 1), cap P m L i ≤ t ^ 2 ∨
      cap P m L (L - i.val) ≤ t ^ 2 := by
    intro i
    by_cases hi : L ≤ 2 * i.val
    · exact Or.inl ((cap_finish s.hp hm hi).trans ht)
    · exact Or.inr ((cap_finish s.hp hm (by omega : L ≤ 2 * (L - i.val))).trans ht)
  have tests := Procedure.allFin
    (post := fun i x o => (¬HasCollision G x ∨ HasCollision (H i) x) →
      (o = true ↔ HasCollision (H i) x)) s.he.le
    (fun i => (s.cover (sub i) (small i)).guard s.he.le (Valid G A B P m H) _
      (fun _ h => h.local_input sub i))
  refine tests.map (fun f => decide (∃ i, f i = true)) ?_
  intro x hx f hf
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi⟩
    by_contra hn
    exact hn (HasCollision.mono (sub i) ((hf i (Or.inl hn)).mp hi))
  · intro hc
    obtain ⟨i,hi⟩ := hx.2.2 hc
    exact ⟨i,(hf i (Or.inr hi)).mpr hi⟩

/-- Run the remaining `k` rounds, then finish. Every branch has a fixed
worst-case cost, even for a transcript outside all local promises. -/
theorem Setup.rounds (s : Setup G A B P t ε q) (hm0 : 0 ≤ m) (hm : m ≤ 2 ^ L)
    (k r : ℕ) (hr : r + k = L) {H : Groups V r} (sub : ∀ i, H i ≤ G) :
    Procedure ((k + 1) * ((L + 1) * q)) (((k + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) * ε))
      (Valid G A B P m H) (fun x out => out = true ↔ HasCollision G x) := by
  classical
  induction k generalizing r with
  | zero =>
    simp only [Nat.add_zero] at hr
    subst r
    simpa using s.finish hm sub
  | succ k ih =>
    have he := s.he
    have hr' : r + 1 ≤ L + 1 := by omega
    have run := (s.run hm0 sub).weaken (fun _ => id) (fun _ _ _ => id)
      (Nat.mul_le_mul_right q hr')
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr') he.le)
    rw [Nat.succ_mul, Nat.add_comm _ ((L + 1) * q), Nat.cast_succ (k + 1),
      add_mul _ (1 : ℝ), one_mul, add_comm _ (((L + 1 : ℕ) : ℝ) * ε)]
    refine run.bind (by positivity) ?_
    intro o
    by_cases good : ∃ D, Continue G o D
    · obtain ⟨D,hD⟩ := good
      exact (ih (r + 1) (by omega) hD.sub).weaken
        (fun _ h => h.2.next sub s.hp hm0 h.1 hD) (fun _ _ _ => id) le_rfl le_rfl
    · refine Procedure.ret true ?_ (by positivity)
      intro x hx
      exact ⟨fun _ => by
        by_contra hn
        exact good (hx.2.continue_of_neg sub hn), fun _ => rfl⟩

end Steps

open Classical in
/-- From a uniform one-round algorithm, obtain a test under the hereditary
row-isolation promise. Only the `L + 1` bound on the number of groups and
the `L` rounds contribute to the overhead. -/
theorem Sides.exists_steps (s : Sides G A B) (hp : 128 ≤ P) (ht : 1 ≤ t)
    (ha : (A.card : ℝ) ≤ t ^ 2) (hb : (B.card : ℝ) ≤ t ^ 2)
    (hε : 0 < ε) (hn : 1 + Real.log (Fintype.card V + 1) ≤ P)
    (hl : 1 + Real.log (1 / ε) ≤ P) (hL : (A.card : ℝ) * B.card ≤ 2 ^ L)
    (hq : elementaryBudget P t ≤ q)
    (round : ∀ H ≤ G, ∀ U W : ℝ, t ^ 2 < U → t ^ 2 < W →
      Procedure q ε (StepInput H A B U W) (StepGood H A B P U W P)) :
    Procedure ((L + 1) ^ 2 * q) ((L + 1 : ℝ) ^ 2 * ε) (Thin G A B)
      (fun x out => out = true ↔ HasCollision G x) := by
  have setup : Steps.Setup G A B P t ε q := ⟨s,hp,ht,ha,hb,hε,hn,hl,hq,round⟩
  have run := setup.rounds (by positivity) hL L 0 (Nat.zero_add L) (H := fun _ => G)
    (fun _ => le_rfl)
  rw [pow_two, mul_assoc, pow_two, mul_assoc]
  refine run.weaken ?_ (fun _ _ _ => id) le_rfl (by simp)
  intro x hx
  refine ⟨hx,?_,fun h => ⟨0,h⟩⟩
  intro _ i
  have hi : i.val = 0 := by omega
  simpa [Steps.cap, hi, mul_comm] using And.intro (s.volume_le_product x)
    (s.flip.volume_le_product x)

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
