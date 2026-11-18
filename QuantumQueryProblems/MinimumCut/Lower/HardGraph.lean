import QuantumQueryProblems.MinimumCut.Oracle
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The hard graphs of the lower bound

[AL, Section 6.2, proof of Theorem 29]. Fix a block size `b` (the paper's `n`), a weight
`τ ∈ ℕ`, and a Boolean matrix `M : Fin b × Fin b → Bool`, with `|M|` ones. The graph `G_M`
(`hardGraph b τ M`) has `7b` vertices in seven blocks `L, R, K, X, Y, A, B` of size `b`. The base
graph `G₀` has weight-`τ` cliques on `L ∪ X ∪ Y`, on `R ∪ A ∪ B` and on `K`, and a weight-`τ`
matching between `R` and `K` (here `rᵢ kᵢ` for `2i < b`, which is `b/2` edges for even `b`).
For each `M(i, j) = 1`, the weight-`τ` edges `xᵢ yⱼ` and `aⱼ bᵢ` are replaced by the weight-`1`
edges `xᵢ aⱼ` and `yⱼ bᵢ`.

The vertex set is `Fin (7b)` with the paper's labels, shifted to start at `0`: `xᵢ = 4i`,
`yᵢ = 4i + 1`, `aᵢ = 4i + 2`, `bᵢ = 4i + 3` for `i < b`, then `L = [4b, 5b)`, `R = [5b, 6b)` and
`K = [6b, 7b)` (`vtx`; `blk` and `idx` decode a label). The ordered adjacency array is with
respect to these labels.

The swaps preserve every degree (`deg_hardGraph_eq`), so the degrees are public, and the number
of edges, `2 binom(3b, 2) + binom(b, 2) + b/2 = Θ(b²)` (`card_edges_hardGraph`). Every weight is
`0`, `1` or `τ` (`hardW_mem`).

## Main definitions

* `Block`, `vtx b P i`, `blk v`, `idx v`.
* `blockW`, `hardW b τ M`, `hardGraph b τ M`.
-/

namespace QuantumQueryProblems.MinimumCut.Lower

open Finset

/-- The seven blocks of the hard graph. -/
inductive Block
  | X | Y | A | B | L | R | K
  deriving DecidableEq, Repr

variable {b : ℕ}

/-- **The vertex `i` of block `P`**, labelled as in [AL, proof of Theorem 29] (from `0`):
`xᵢ = 4i`, `yᵢ = 4i + 1`, `aᵢ = 4i + 2`, `bᵢ = 4i + 3`, `L = [4b, 5b)`, `R = [5b, 6b)`,
`K = [6b, 7b)`. -/
def vtx (b : ℕ) : Block → Fin b → Fin (7 * b)
  | .X, i => ⟨4 * i, by have := i.isLt; omega⟩
  | .Y, i => ⟨4 * i + 1, by have := i.isLt; omega⟩
  | .A, i => ⟨4 * i + 2, by have := i.isLt; omega⟩
  | .B, i => ⟨4 * i + 3, by have := i.isLt; omega⟩
  | .L, i => ⟨4 * b + i, by have := i.isLt; omega⟩
  | .R, i => ⟨5 * b + i, by have := i.isLt; omega⟩
  | .K, i => ⟨6 * b + i, by have := i.isLt; omega⟩

/-- The block of a label. -/
def blk (v : Fin (7 * b)) : Block :=
  if (v : ℕ) < 4 * b then
    match (v : ℕ) % 4 with
    | 0 => .X
    | 1 => .Y
    | 2 => .A
    | _ => .B
  else if (v : ℕ) < 5 * b then .L
  else if (v : ℕ) < 6 * b then .R
  else .K

/-- The index of a label within its block. -/
def idx (v : Fin (7 * b)) : Fin b :=
  if h : (v : ℕ) < 4 * b then ⟨v / 4, by omega⟩
  else if h' : (v : ℕ) < 5 * b then ⟨v - 4 * b, by omega⟩
  else if h'' : (v : ℕ) < 6 * b then ⟨v - 5 * b, by omega⟩
  else ⟨v - 6 * b, by have := v.isLt; omega⟩

theorem blk_vtx (P : Block) (i : Fin b) : blk (vtx b P i) = P := by
  have hi := i.isLt
  cases P
  · have h1 : 4 * (i : ℕ) < 4 * b := by omega
    have h2 : 4 * (i : ℕ) % 4 = 0 := by omega
    simp [blk, vtx, h1, h2]
  · have h1 : 4 * (i : ℕ) + 1 < 4 * b := by omega
    have h2 : (4 * (i : ℕ) + 1) % 4 = 1 := by omega
    simp only [blk, vtx, h1, h2, ↓reduceIte]
  · have h1 : 4 * (i : ℕ) + 2 < 4 * b := by omega
    have h2 : (4 * (i : ℕ) + 2) % 4 = 2 := by omega
    simp only [blk, vtx, h1, h2, ↓reduceIte]
  · have h1 : 4 * (i : ℕ) + 3 < 4 * b := by omega
    have h2 : (4 * (i : ℕ) + 3) % 4 = 3 := by omega
    simp only [blk, vtx, h1, h2, ↓reduceIte]
  · have h1 : ¬ 4 * b + (i : ℕ) < 4 * b := by omega
    have h2 : 4 * b + (i : ℕ) < 5 * b := by omega
    simp only [blk, vtx, h1, h2, ↓reduceIte]
  · have h1 : ¬ 5 * b + (i : ℕ) < 4 * b := by omega
    have h2 : ¬ 5 * b + (i : ℕ) < 5 * b := by omega
    have h3 : 5 * b + (i : ℕ) < 6 * b := by omega
    simp only [blk, vtx, h1, h2, h3, ↓reduceIte]
  · have h1 : ¬ 6 * b + (i : ℕ) < 4 * b := by omega
    have h2 : ¬ 6 * b + (i : ℕ) < 5 * b := by omega
    have h3 : ¬ 6 * b + (i : ℕ) < 6 * b := by omega
    simp only [blk, vtx, h1, h2, h3, ↓reduceIte]

/-- The value of `idx v`, as a natural number. -/
private lemma idx_val (v : Fin (7 * b)) : (idx v : ℕ) =
    if (v : ℕ) < 4 * b then (v : ℕ) / 4 else if (v : ℕ) < 5 * b then (v : ℕ) - 4 * b
    else if (v : ℕ) < 6 * b then (v : ℕ) - 5 * b else (v : ℕ) - 6 * b := by
  unfold idx
  split_ifs <;> rfl

theorem idx_vtx (P : Block) (i : Fin b) : idx (vtx b P i) = i := by
  have hi := i.isLt
  rw [Fin.ext_iff, idx_val]
  cases P
  · have h1 : 4 * (i : ℕ) < 4 * b := by omega
    simp only [vtx, h1, ↓reduceIte]; omega
  · have h1 : 4 * (i : ℕ) + 1 < 4 * b := by omega
    simp only [vtx, h1, ↓reduceIte]; omega
  · have h1 : 4 * (i : ℕ) + 2 < 4 * b := by omega
    simp only [vtx, h1, ↓reduceIte]; omega
  · have h1 : 4 * (i : ℕ) + 3 < 4 * b := by omega
    simp only [vtx, h1, ↓reduceIte]; omega
  · have h1 : ¬ 4 * b + (i : ℕ) < 4 * b := by omega
    have h2 : 4 * b + (i : ℕ) < 5 * b := by omega
    simp only [vtx, h1, h2, ↓reduceIte]; omega
  · have h1 : ¬ 5 * b + (i : ℕ) < 4 * b := by omega
    have h2 : ¬ 5 * b + (i : ℕ) < 5 * b := by omega
    have h3 : 5 * b + (i : ℕ) < 6 * b := by omega
    simp only [vtx, h1, h2, h3, ↓reduceIte]; omega
  · have h1 : ¬ 6 * b + (i : ℕ) < 4 * b := by omega
    have h2 : ¬ 6 * b + (i : ℕ) < 5 * b := by omega
    have h3 : ¬ 6 * b + (i : ℕ) < 6 * b := by omega
    simp only [vtx, h1, h2, h3, ↓reduceIte]; omega

theorem vtx_blk_idx (v : Fin (7 * b)) : vtx b (blk v) (idx v) = v := by
  have hv := v.isLt
  by_cases h1 : (v : ℕ) < 4 * b
  · have hm : (v : ℕ) % 4 = 0 ∨ (v : ℕ) % 4 = 1 ∨ (v : ℕ) % 4 = 2 ∨ (v : ℕ) % 4 = 3 := by
      omega
    rcases hm with hm | hm | hm | hm
    · have hb : blk v = .X := by simp only [blk, h1, hm, ↓reduceIte]
      rw [hb]; ext; simp only [vtx, idx, h1, ↓reduceDIte]; omega
    · have hb : blk v = .Y := by simp only [blk, h1, hm, ↓reduceIte]
      rw [hb]; ext; simp only [vtx, idx, h1, ↓reduceDIte]; omega
    · have hb : blk v = .A := by simp only [blk, h1, hm, ↓reduceIte]
      rw [hb]; ext; simp only [vtx, idx, h1, ↓reduceDIte]; omega
    · have hb : blk v = .B := by simp only [blk, h1, hm, ↓reduceIte]
      rw [hb]; ext; simp only [vtx, idx, h1, ↓reduceDIte]; omega
  · by_cases h2 : (v : ℕ) < 5 * b
    · have hb : blk v = .L := by simp only [blk, h1, h2, ↓reduceIte]
      rw [hb]; ext; simp only [vtx, idx, h1, h2, ↓reduceDIte]; omega
    · by_cases h3 : (v : ℕ) < 6 * b
      · have hb : blk v = .R := by simp only [blk, h1, h2, h3, ↓reduceIte]
        rw [hb]; ext; simp only [vtx, idx, h1, h2, h3, ↓reduceDIte]; omega
      · have hb : blk v = .K := by simp only [blk, h1, h2, h3, ↓reduceIte]
        rw [hb]; ext; simp only [vtx, idx, h1, h2, h3, ↓reduceDIte]; omega

/-- **The weight between two distinct vertices**, by blocks and indices: `τ` inside a block, between
`L` and `X ∪ Y` and between `R` and `A ∪ B`; `xᵢ yⱼ` and `aⱼ bᵢ` weigh `τ` if `M(i, j) = 0`;
`xᵢ aⱼ` and `yⱼ bᵢ` weigh `1` if `M(i, j) = 1`; `rᵢ kᵢ` weighs `τ` for `2i < b`; all other pairs
weigh `0`. -/
def blockW (b τ : ℕ) (M : Fin b × Fin b → Bool) : Block → Fin b → Block → Fin b → ℚ
  | .X, _, .X, _ | .Y, _, .Y, _ | .A, _, .A, _ | .B, _, .B, _ => τ
  | .L, _, .L, _ | .R, _, .R, _ | .K, _, .K, _ => τ
  | .L, _, .X, _ | .X, _, .L, _ | .L, _, .Y, _ | .Y, _, .L, _ => τ
  | .R, _, .A, _ | .A, _, .R, _ | .R, _, .B, _ | .B, _, .R, _ => τ
  | .X, i, .Y, j | .Y, j, .X, i => if M (i, j) then 0 else τ
  | .A, j, .B, i | .B, i, .A, j => if M (i, j) then 0 else τ
  | .X, i, .A, j | .A, j, .X, i => if M (i, j) then 1 else 0
  | .Y, j, .B, i | .B, i, .Y, j => if M (i, j) then 1 else 0
  | .R, i, .K, j | .K, j, .R, i => if i = j ∧ 2 * (i : ℕ) < b then τ else 0
  | _, _, _, _ => 0

theorem blockW_symm (b τ : ℕ) (M : Fin b × Fin b → Bool) (P : Block) (i : Fin b) (Q : Block)
    (j : Fin b) : blockW b τ M P i Q j = blockW b τ M Q j P i := by
  cases P <;> cases Q <;> rfl

theorem blockW_nonneg (b τ : ℕ) (M : Fin b × Fin b → Bool) (P : Block) (i : Fin b) (Q : Block)
    (j : Fin b) : 0 ≤ blockW b τ M P i Q j := by
  cases P <;> cases Q <;> simp only [blockW] <;> (try split_ifs) <;> norm_num

/-- **The weights of `G_M`**: `0` on the diagonal, `blockW` between distinct vertices. -/
def hardW (b τ : ℕ) (M : Fin b × Fin b → Bool) (u v : Fin (7 * b)) : ℚ :=
  if u = v then 0 else blockW b τ M (blk u) (idx u) (blk v) (idx v)

/-- **The hard graph `G_M`** [AL, proof of Theorem 29]. -/
def hardGraph (b τ : ℕ) (M : Fin b × Fin b → Bool) : WGraph (Fin (7 * b)) where
  w := hardW b τ M
  symm u v := by
    unfold hardW
    by_cases h : u = v
    · simp [h]
    · simp only [h, Ne.symm h, ↓reduceIte, blockW_symm]
  loopless v := by simp [hardW]
  nonneg u v := by
    unfold hardW
    split_ifs
    · exact le_rfl
    · exact blockW_nonneg _ _ _ _ _ _ _

/-- **Weights in `{1, τ}`** [AL, Theorem 29]: every weight of `G_M` is `0`, `1` or `τ`. -/
theorem hardW_mem (b τ : ℕ) (M : Fin b × Fin b → Bool) (u v : Fin (7 * b)) :
    hardW b τ M u v = 0 ∨ hardW b τ M u v = 1 ∨ hardW b τ M u v = τ := by
  unfold hardW
  split_ifs
  · exact Or.inl rfl
  · cases blk u <;> cases blk v <;> simp only [blockW] <;> (try split_ifs) <;> simp

section DegreeCount

/-! ### Counting degrees: reindexing the vertices by `Block × Fin b` -/

/-- A local `Fintype` structure on `Block` (the derive handler is unavailable). -/
@[reducible] private def blockFintype : Fintype Block where
  elems := ⟨([.X, .Y, .A, .B, .L, .R, .K] : List Block), by decide⟩
  complete x := by cases x <;> decide

attribute [local instance] blockFintype

private lemma sum_block (f : Block → ℕ) :
    ∑ Q, f Q = f .X + f .Y + f .A + f .B + f .L + f .R + f .K := by
  change (Multiset.map f ↑[Block.X, .Y, .A, .B, .L, .R, .K]).sum = _
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map, List.sum_cons, List.sum_nil]
  omega

/-- The labelling `vtx` as an equivalence `Block × Fin b ≃ Fin (7b)`. -/
private def vtxEquiv (b : ℕ) : Block × Fin b ≃ Fin (7 * b) where
  toFun q := vtx b q.1 q.2
  invFun v := (blk v, idx v)
  left_inv q := by simp [blk_vtx, idx_vtx]
  right_inv v := vtx_blk_idx v

private lemma vtxEquiv_apply (q : Block × Fin b) : vtxEquiv b q = vtx b q.1 q.2 := rfl

private lemma vtx_inj {P Q : Block} {i j : Fin b} :
    vtx b P i = vtx b Q j ↔ P = Q ∧ i = j := by
  constructor
  · intro h
    exact ⟨by rw [← blk_vtx P i, h, blk_vtx], by rw [← idx_vtx P i, h, idx_vtx]⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma hardW_vtx (τ : ℕ) (M : Fin b × Fin b → Bool) (P Q : Block) (i j : Fin b) :
    hardW b τ M (vtx b P i) (vtx b Q j) =
      if P = Q ∧ i = j then 0 else blockW b τ M P i Q j := by
  simp only [hardW, vtx_inj, blk_vtx, idx_vtx]

/-- Number of blocks other than the own block that are completely joined to a vertex. -/
private def cB : Block → ℕ
  | .K => 0
  | _ => 2

/-- The matching edge `rᵢ kᵢ` (present for `2i < b`). -/
private def eB (b : ℕ) : Block → Fin b → ℕ
  | .R, i | .K, i => if 2 * (i : ℕ) < b then 1 else 0
  | _, _ => 0

/-- The neighbours of `vtx P i` with index `j`, summed over the seven blocks. -/
private lemma row_sum {τ : ℕ} (hτ : 1 ≤ τ) (M : Fin b × Fin b → Bool) (P : Block)
    (i j : Fin b) :
    ∑ Q, (if 0 < hardW b τ M (vtx b P i) (vtx b Q j) then 1 else 0) =
      (if j = i then eB b P i else 1) + cB P := by
  have hτ' : (0 : ℚ) < τ := by exact_mod_cast hτ
  rw [sum_block]
  simp only [hardW_vtx]
  by_cases hij : i = j
  · subst hij
    cases P <;> simp [blockW, cB, eB, hτ'] <;> split_ifs <;> simp_all
  · have hji : ¬ j = i := fun h => hij h.symm
    cases P <;> simp [blockW, cB, hτ', hij, hji] <;> split_ifs <;> simp_all

/-- The degree of `vtx P i`, in closed form. -/
private def degF (b : ℕ) (P : Block) (i : Fin b) : ℕ := eB b P i + (b - 1) + cB P * b

private lemma deg_vtx {τ : ℕ} (hτ : 1 ≤ τ) (M : Fin b × Fin b → Bool) (P : Block)
    (i : Fin b) : (hardGraph b τ M).deg (vtx b P i) = degF b P i := by
  unfold WGraph.deg WGraph.nbrs
  rw [card_filter, ← (vtxEquiv b).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have key : ∀ j, ∑ Q, (if 0 < (hardGraph b τ M).w (vtx b P i) (vtxEquiv b (Q, j)) then 1 else 0)
      = (if j = i then eB b P i else 1) + cB P := fun j => row_sum hτ M P i j
  rw [Finset.sum_congr rfl fun j _ => key j]
  rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (mem_univ i)]
  rw [Finset.sum_congr rfl (fun j hj => by simp [ne_of_mem_erase hj] :
    ∀ j ∈ univ.erase i, (if j = i then eB b P i else 1) = 1)]
  simp [card_erase_of_mem, degF, mul_comm]

private lemma sum_deg {τ : ℕ} (hτ : 1 ≤ τ) (M : Fin b × Fin b → Bool) :
    ∑ v, (hardGraph b τ M).deg v = ∑ P, ∑ i, degF b P i := by
  rw [← (vtxEquiv b).sum_comp, Fintype.sum_prod_type]
  simp only [vtxEquiv_apply, deg_vtx hτ M]

end DegreeCount

private lemma sum_half (hb : 2 ∣ b) :
    ∑ i : Fin b, (if 2 * (i : ℕ) < b then 1 else 0) = b / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 2 * i < b then 1 else 0), sum_boole]
  have : (range b).filter (fun i => 2 * i < b) = range (b / 2) := by
    ext i; simp only [mem_filter, mem_range]; omega
  simp [this]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]

/-- The handshake lemma for a weighted graph, via the `SimpleGraph` of its positive weights. -/
private lemma sum_deg_eq_two_mul {V : Type} [Fintype V] (G : WGraph V) :
    ∑ v, G.deg v = 2 * G.edges.card := by
  let H : SimpleGraph V :=
    { Adj := fun u v => 0 < G.w u v
      symm := ⟨fun u v h => by simpa only [G.symm u v] using h⟩
      loopless := ⟨fun v h => by simp [G.loopless v] at h⟩ }
  let _ : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (0 < G.w u v))
  have hdeg : ∀ v, H.degree v = G.deg v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  have hE : H.edgeFinset = G.edges := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [H, WGraph.edges]
  rw [← hE, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [hdeg]

/-- **The degrees are public**: the swaps preserve the degree of every vertex, so it does not
depend on `M` (for `τ ≥ 1`). -/
theorem deg_hardGraph_eq {τ : ℕ} (hτ : 1 ≤ τ) (M M' : Fin b × Fin b → Bool) (v : Fin (7 * b)) :
    (hardGraph b τ M).deg v = (hardGraph b τ M').deg v := by
  rw [← vtx_blk_idx v, deg_vtx hτ M, deg_vtx hτ M']

/-- **The number of edges** [AL, Theorem 29: `m ∈ Ω(n²)`]: for `τ ≥ 1` and even `b`, `G_M` has
`2 binom(3b, 2) + binom(b, 2) + b/2` edges. -/
theorem card_edges_hardGraph {τ : ℕ} (hτ : 1 ≤ τ) (hb : 2 ∣ b) (M : Fin b × Fin b → Bool) :
    (hardGraph b τ M).edges.card = 2 * (3 * b).choose 2 + b.choose 2 + b / 2 := by
  have h2 := sum_deg_eq_two_mul (hardGraph b τ M)
  rw [sum_deg hτ M, sum_block] at h2
  simp only [degF, eB, cB, Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, sum_half hb] at h2
  have c1 := two_mul_choose_two (3 * b)
  have c2 := two_mul_choose_two b
  have c3 : 3 * b * (3 * b - 1) = 3 * (b * (b - 1)) + 6 * (b * b) := by
    rcases b with _ | c
    · simp
    · have : 3 * (c + 1) - 1 = 3 * c + 2 := by omega
      rw [this, Nat.add_sub_cancel]
      ring
  have c4 : b * (2 * b) = 2 * (b * b) := by ring
  simp only [mul_zero, zero_mul, c4] at h2
  omega

end QuantumQueryProblems.MinimumCut.Lower
