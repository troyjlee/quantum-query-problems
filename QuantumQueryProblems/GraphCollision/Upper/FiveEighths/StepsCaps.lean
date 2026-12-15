import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.RoundPartitionVolume
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Elementary

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Merging two-volume subproblems after a round

After `r` rounds, `r + 1` graphs suffice. The graph at index `i` contains paths
that have decreased the row cap `i` times and the column cap `r - i` times.
Each new index receives at most two graphs. Their union has volume at most
the sum of their volumes, so a factor of two in each cap pays for merging.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

/-- All the marks on one side together cost at most the size of the rectangle. -/
theorem Sides.volume_le_product (s : Sides G A B) (x : V → Bool) :
    volume G A x ≤ (A.card : ℝ) * B.card := by
  classical
  rw [volume_eq, ← Nat.cast_mul, Nat.cast_le]
  unfold markedVol
  calc
    _ ≤ ∑ _ ∈ A ∩ marked x, B.card := by
      refine sum_le_sum fun v hv => ?_
      rw [← G.card_neighborFinset_eq_degree]
      exact card_le_card fun w hw =>
        s.row (mem_inter.mp hv).1 ((G.mem_neighborFinset _ _).mp hw)
    _ = (A ∩ marked x).card * B.card := by simp
    _ ≤ A.card * B.card := Nat.mul_le_mul_right _ (card_le_card inter_subset_left)

namespace Steps

noncomputable section

variable {P m : ℝ} {r i : ℕ} {x : V → Bool}

def cap (P m : ℝ) (r i : ℕ) : ℝ := m * (2 * P) ^ r / (P ^ 10) ^ i

theorem cap_nonneg (hp : 128 ≤ P) (hm : 0 ≤ m) (r i : ℕ) : 0 ≤ cap P m r i := by
  unfold cap
  positivity

theorem cap_keep (P m : ℝ) (r i : ℕ) :
    P * cap P m r i = cap P m (r + 1) i / 2 := by
  simp only [cap, pow_succ]
  ring

theorem cap_drop (P m : ℝ) (r i : ℕ) :
    P * cap P m r i / P ^ 10 = cap P m (r + 1) (i + 1) / 2 := by
  simp only [cap, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem cap_finish (hp : 128 ≤ P) (hm : m ≤ 2 ^ r) (hi : r ≤ 2 * i) :
    cap P m r i ≤ 1 := by
  have h1 : 1 ≤ P := by linarith
  have h2 : 2 * (2 * P) ≤ P ^ 5 := by
    have h3 := pow_le_pow_right₀ h1 (by decide : (2 : ℕ) ≤ 5)
    nlinarith
  rw [cap, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ 2 ^ r * (2 * P) ^ r := by gcongr
    _ = (2 * (2 * P)) ^ r := by rw [← mul_pow]
    _ ≤ (P ^ 5) ^ (2 * i) := by
      have : 1 ≤ 2 * (2 * P) := by linarith
      exact (pow_le_pow_right₀ this hi).trans (pow_le_pow_left₀ (by linarith) h2 _)
    _ = (P ^ 10) ^ i := by rw [pow_mul, ← pow_mul P]

abbrev Groups (V : Type) (r : ℕ) := Fin (r + 1) → SimpleGraph V
abbrev Pairs (V : Type) (r : ℕ) := Fin (r + 1) → SimpleGraph V × SimpleGraph V

/-- The validity invariant only imposes volume bounds on global negatives.
On global positives some group must retain a collision. -/
def Valid (G : SimpleGraph V) (A B : Finset V) (P m : ℝ) {r : ℕ} (H : Groups V r)
    (x : V → Bool) : Prop :=
  Thin G A B x ∧
    (¬HasCollision G x → ∀ i, volume (H i) A x ≤ cap P m r i ∧
      volume (H i) B x ≤ cap P m r (r - i.val)) ∧
    (HasCollision G x → ∃ i, HasCollision (H i) x)

def first (D : Pairs V r) : Groups V (r + 1) :=
  Fin.cons ⊥ (fun i => (D i).1)

def second (D : Pairs V r) : Groups V (r + 1) :=
  Fin.snoc (fun i => (D i).2) ⊥

def merge (D : Pairs V r) : Groups V (r + 1) := fun i => first D i ⊔ second D i

theorem merge_le {D : Pairs V r} (h : ∀ i, (D i).1 ≤ G ∧ (D i).2 ≤ G) :
    ∀ i, merge D i ≤ G := by
  intro i
  apply sup_le
  · induction i using Fin.cases with
    | zero => simp [first]
    | succ i => simpa [first] using (h i).1
  · induction i using Fin.lastCases with
    | last => simp [second]
    | cast i => simpa [second] using (h i).2

theorem merge_collision {D : Pairs V r} {i : Fin (r + 1)}
    (h : HasCollision (D i).1 x ∨ HasCollision (D i).2 x) :
    ∃ j, HasCollision (merge D j) x := by
  classical
  rcases h with h | h
  · refine ⟨i.succ, HasCollision.mono ?_ h⟩
    exact le_sup_of_le_left (by simp [first])
  · refine ⟨i.castSucc, HasCollision.mono ?_ h⟩
    exact le_sup_of_le_right (by simp [second])

def Bounded (A B : Finset V) (P m : ℝ) {r : ℕ} (D : Pairs V r) (x : V → Bool) : Prop :=
  ∀ i, volume (D i).1 A x ≤ P * cap P m r i / P ^ 10 ∧
       volume (D i).1 B x ≤ P * cap P m r (r - i.val) ∧
       volume (D i).2 A x ≤ P * cap P m r i ∧
       volume (D i).2 B x ≤ P * cap P m r (r - i.val) / P ^ 10

theorem merge_volume (hp : 128 ≤ P) (hm : 0 ≤ m) {D : Pairs V r}
    (hd : Bounded A B P m D x) (i : Fin (r + 2)) :
    volume (merge D i) A x ≤ cap P m (r + 1) i ∧
    volume (merge D i) B x ≤ cap P m (r + 1) (r + 1 - i.val) := by
  have h1 : volume (first D i) A x ≤ cap P m (r + 1) i / 2 ∧
      volume (first D i) B x ≤ cap P m (r + 1) (r + 1 - i.val) / 2 := by
    induction i using Fin.cases with
    | zero =>
      simp only [first, Fin.cons_zero, bottom_volume]
      exact ⟨div_nonneg (cap_nonneg hp hm _ _) (by norm_num),
        div_nonneg (cap_nonneg hp hm _ _) (by norm_num)⟩
    | succ i =>
      simp only [first, Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
        ← cap_drop, ← cap_keep]
      exact ⟨(hd i).1, (hd i).2.1⟩
  have h2 : volume (second D i) A x ≤ cap P m (r + 1) i / 2 ∧
      volume (second D i) B x ≤ cap P m (r + 1) (r + 1 - i.val) / 2 := by
    clear h1
    induction i using Fin.lastCases with
    | last =>
      simp only [second, Fin.snoc_last, bottom_volume]
      exact ⟨div_nonneg (cap_nonneg hp hm _ _) (by norm_num),
        div_nonneg (cap_nonneg hp hm _ _) (by norm_num)⟩
    | cast i =>
      have hsub : r + 1 - i.val = r - i.val + 1 := by omega
      simp only [second, Fin.snoc_castSucc, Fin.val_castSucc, hsub, ← cap_drop, ← cap_keep]
      exact (hd i).2.2
  constructor
  · exact (volume_sup_le _ _ _ _).trans ((add_le_add h1.1 h2.1).trans_eq (add_halves _))
  · exact (volume_sup_le _ _ _ _).trans ((add_le_add h1.2 h2.2).trans_eq (add_halves _))

end

end Steps

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
