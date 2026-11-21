import QuantumQueryProblems.FourCycle.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The degree moment of a four-cycle-free graph

*A log-free quantum query upper bound for four-cycle detection*, end of the proof of Theorem 1:
"counting length-two paths by their endpoints". Ordered walks `a, v, b` of length two (with
`a = b` allowed) are counted once by their center, giving `∑_v d_v²`, and once by their endpoint
pair, giving `∑_{a,b} |N(a) ∩ N(b)|` (`sum_degree_sq_eq`). In a graph without four-cycles the
diagonal contributes `∑_a d_a ≤ N(N − 1)` and each of the `N(N − 1)` off-diagonal pairs at most
one, so `∑_v d_v² ≤ 2N(N − 1)` (`sum_degree_sq_le`).
-/

namespace QuantumQueryProblems.FourCycle.Upper

open Finset

variable {N : ℕ}

/-- A sum of natural numbers each at most `c` is at most `#s * c`. -/
private lemma sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ)
    (h : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ #s * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm (#s * c)]
    exact Nat.add_le_add (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **Length-two walks, counted twice**: `∑_v d_v² = ∑_{a,b} |N(a) ∩ N(b)|`. -/
theorem sum_degree_sq_eq (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ v, G.degree v ^ 2 = ∑ a, ∑ b, #(G.neighborFinset a ∩ G.neighborFinset b) := by
  have hsq : ∀ v, G.degree v ^ 2 =
      ∑ a, ∑ b, if G.Adj v a ∧ G.Adj v b then 1 else 0 := by
    intro v
    rw [sq, ← G.card_neighborFinset_eq_degree, ← card_product, ← Fintype.sum_prod_type',
      ← card_filter]
    congr 1
    ext p
    simp
  have hcard : ∀ a b, #(G.neighborFinset a ∩ G.neighborFinset b) =
      ∑ v, if G.Adj v a ∧ G.Adj v b then 1 else 0 := by
    intro a b
    rw [← card_filter]
    congr 1
    ext v
    simp [G.adj_comm]
  simp_rw [hsq, hcard]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

/-- **The degree moment of a four-cycle-free graph**: `∑_v d_v² ≤ 2N(N − 1)`. -/
theorem sum_degree_sq_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : ¬ HasFourCycle G) :
    ∑ v, G.degree v ^ 2 ≤ 2 * N * (N - 1) := by
  rw [sum_degree_sq_eq]
  have hrow : ∀ a, ∑ b, #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 2 * (N - 1) := by
    intro a
    rw [← add_sum_erase _ _ (mem_univ a), inter_self, G.card_neighborFinset_eq_degree]
    have h1 : G.degree a ≤ N - 1 := by
      have := G.degree_lt_card_verts a
      simp only [Fintype.card_fin] at this
      omega
    have h2 : ∑ b ∈ univ.erase a, #(G.neighborFinset a ∩ G.neighborFinset b) ≤ N - 1 := by
      have := sum_le_card_mul (univ.erase a)
        (fun b => #(G.neighborFinset a ∩ G.neighborFinset b)) 1 fun b hb => by
          refine card_le_one.mpr fun x hx y hy => ?_
          have hab : a ≠ b := (ne_of_mem_erase hb).symm
          simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
          exact commonNeighbors_subsingleton G hG hab
            (G.mem_commonNeighbors.mpr hx) (G.mem_commonNeighbors.mpr hy)
      simpa [card_erase_of_mem] using this
    omega
  have := sum_le_card_mul univ _ _ fun a _ => hrow a
  rw [card_univ, Fintype.card_fin, Nat.mul_left_comm, ← Nat.mul_assoc] at this
  exact this

end QuantumQueryProblems.FourCycle.Upper
