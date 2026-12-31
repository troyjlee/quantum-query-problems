import QuantumQueryProblems.FourCycle.Subgraph.Blocks.Oracle
import QuantumQueryProblems.FourCycle.Subgraph.Copies

set_option linter.style.header false

/-!
# Block transfer: patterns with a maximum-edge square block

Milestone B1 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, second part: the first end-to-end endpoint,
from the prototype `SquareBlocks.lean` (in `../output/lean/`, outside Git), stated with S0's
`answer`. It uses the proved `Ω(N^{13/12})` bound for four-cycles, `Quadratic.detection_lower`
(Theorem 1 of The-Anh Ta's paper), and no general two-connected lower bound.

* `square`, the four-cycle `K₂,₂` on `Bool × Bool` (two vertices are adjacent when their first
  coordinates differ), is `NoCut` (`square_no_cut`), and containing it is having a four-cycle
  (`contains_square_iff`), so `answer square` is `Lower.fourCycleAnswer` (`answer_square`) and
  S0's `answer (cycleGraph 4)` (`answer_square_cycleGraph`).
* **`square_block_lower`**: let `H` be a connected pattern on `h = |V|` vertices that contains a
  four-cycle and in which no induced `NoCut` subgraph has more edges than a square
  (`MostEdges square H`); the maximum-edge blocks may be tied and repeated. For
  `N ≥ 10²⁰ h`, every `t`-query XOR algorithm computing `answer H` with error at most `1/3` on
  all graphs on `Fin N` has `⌊N/h⌋^{13/12}/10¹² ≤ t`. The proof runs the algorithm on the placed
  gadget (`maximum_block_detector`) with `n = ⌊N/h⌋ ≥ 10²⁰` and applies
  `Quadratic.detection_lower` at `n`; the floor and the threshold are the prototype's.
  `square_block_lower_cost` is the same bound for every attainable budget, `Cost H N t`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity
open QuantumQueryProblems.FourCycle.Lower (adjRead fourCycleAnswer fourCycleAnswer_eq_true_iff)
open scoped SimpleGraph

variable {V : Type}

/-- **The square** `K₂,₂` with two Boolean labels in each part: two vertices are adjacent when
their first coordinates differ. -/
def square : SimpleGraph (Bool × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel square.Adj := fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1))

/-- **The square has no cut.** -/
theorem square_no_cut : NoCut square := by
  intro U Z hz edge u hu hnu v
  by_contra hv
  have he : u.1 = v.1 := by
    by_contra hn
    exact hnu (edge hn hu hv)
  have both : ∀ i : Bool, (!u.1, i) ∈ Z := by
    intro i
    have h₁ : square.Adj u (!u.1, i) := by
      change u.1 ≠ !u.1
      cases u.1 <;> decide
    have h₂ : square.Adj (!u.1, i) v := by
      change (!u.1) ≠ v.1
      rw [he]
      cases v.1 <;> decide
    refine edge h₂ ?_ hv
    by_contra h
    exact hnu (edge h₁ hu h)
  have heq := congrArg Prod.snd (hz (both true) (both false))
  exact (Ne.symm Bool.false_ne_true) heq

/-- **Containing the square is having a four-cycle.** -/
theorem contains_square_iff (G : SimpleGraph V) : square ⊑ G ↔ HasFourCycle G := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e (false, false), e (true, false), e (false, true), e (true, true), ?_, ?_, ?_, ?_, ?_,
      ?_, e.toHom.map_rel' Bool.false_ne_true, e.toHom.map_rel' (Ne.symm Bool.false_ne_true),
      e.toHom.map_rel' Bool.false_ne_true, e.toHom.map_rel' (Ne.symm Bool.false_ne_true)⟩
    all_goals exact e.injective.ne (by decide)
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e₁, e₂, e₃, e₄⟩
    let f : Bool × Bool → V
      | (false, false) => a
      | (true, false) => b
      | (false, true) => c
      | (true, true) => d
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      change i ≠ k at h
      cases i <;> cases j <;> cases k <;> cases l <;>
        first | exact (h rfl).elim | exact e₁ | exact e₂ | exact e₃ | exact e₄
              | exact e₁.symm | exact e₂.symm | exact e₃.symm | exact e₄.symm
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      cases i <;> cases j <;> cases k <;> cases l <;> simp [f] at h ⊢ <;> grind

/-- **Square detection is four-cycle detection.** -/
theorem answer_square (G : SimpleGraph V) : answer square G = fourCycleAnswer G := by
  rw [Bool.eq_iff_iff, answer_eq_true_iff, fourCycleAnswer_eq_true_iff, contains_square_iff]

/-- The square and S0's `C₄ = cycleGraph 4` have the same answer on every graph. -/
theorem answer_square_cycleGraph (G : SimpleGraph V) :
    answer square G = answer (SimpleGraph.cycleGraph 4) G := by
  rw [answer_square, answer_cycleGraph_four]

/-- **The `13/12` bound for a pattern with a maximum-edge square block.** For a connected `H` on
`h` vertices with a four-cycle and `MostEdges square H`, and `N ≥ 10²⁰ h`, every `t`-query XOR
algorithm computing `answer H` with error at most `1/3` on all graphs on `Fin N` has
`⌊N/h⌋^{13/12}/10¹² ≤ t`. -/
theorem square_block_lower [Fintype V] (H : SimpleGraph V)
    (hc : H.Connected) (hex : HasFourCycle H) (hm : MostEdges square H)
    {N : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N)
    {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer H G)
      (1 / 3)) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  classical
  let n := N / Fintype.card V
  have hn : 10 ^ 20 ≤ n :=
    (Nat.le_div_iff_mul_le (Fintype.card_pos_iff.mpr hc.nonempty)).mpr hN
  obtain ⟨D, hD⟩ := maximum_block_detector hc square_no_cut ((contains_square_iff H).mpr hex)
    hm (show n * Fintype.card V ≤ N from Nat.div_mul_le_self _ _) A t _ hA
  refine Quadratic.detection_lower hn D t fun G => ?_
  have h := hD G
  rw [answer_square] at h
  exact h

/-- **The `13/12` bound for every attainable budget**: under the hypotheses of
`square_block_lower`, `Cost H N t` gives `⌊N/h⌋^{13/12}/10¹² ≤ t`. -/
theorem square_block_lower_cost [Fintype V] (H : SimpleGraph V)
    (hc : H.Connected) (hex : HasFourCycle H) (hm : MostEdges square H)
    {N t : ℕ} (hN : 10 ^ 20 * Fintype.card V ≤ N) (ht : Cost H N t) :
    ((N / Fintype.card V : ℕ) : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t := by
  obtain ⟨W, _, _, A, hA⟩ := ht
  exact square_block_lower H hc hex hm hN A t hA

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
