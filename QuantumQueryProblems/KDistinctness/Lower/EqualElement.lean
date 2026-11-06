import QuantumQueryComplexity
import QuantumQueryProblems.KDistinctness.Lower.Partition

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The Equal Element Problem

[Bel26, Section 4.1 and 4.3]. A hidden problem in the sense of [Bel26, Definition 3.3] whose
types are partitions of `[n]`: the input is constant on each block of its type.

**The relaxed version** [Bel26, Definition 4.3] is the one the analysis uses. For a finite
collection of partitions `part : M → Part n`, an input is a pair `(μ, x)` with `x` constant on
every block of `part μ` (`RInput part q`); in Belovs's notation `x = z↑μ` for some `z ∈ Z_q^μ`.
On average the type `μ` is uniform on `M`, and then `x` is uniform among the inputs constant on
the blocks of `part μ` (`relaxedDist part q`). Unlike in the strict version, `x` may have more
equal elements than `part μ` says.

The strict version [Bel26, Definition 4.2], where the input has exactly the equalities of its
type, is defined for Element Distinctness directly (`IsUniqueCollision`, in
`ElementDistinctness.lean`), and compared to the relaxed version there (Proposition 4.4).

**Finding `k` equal elements** [Bel26, Definition 4.7]: the valid outputs on `(μ, x)` are the
`k`-subsets of `[n]` lying inside a block of `part μ` (`KEqualOut k part`). For a highlighted
collection the knowledge system is the supersets of the highlighted block (`hlKnow hl`)
[Bel26, Section 4.3 and Definition 6.1].

## Main definitions

* `IsBlockConst P x`: `x` is constant on every block of `P`.
* `RInput part q`, `relaxedDist part q`, `rRead`, `rType`: the relaxed Equal Element Problem.
* `hlKnow hl`: the knowledge system of a highlighted collection.
* `KEqualOut k part`: the relation of finding `k` equal elements.
* `IsKEqual k x r`: `r` is a set of `k` equal elements of `x`.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity

variable {n q : ℕ} [NeZero q]

/-- `x` is **constant on every block** of `P`: `x = z↑P` for some `z ∈ Z_q^P` [Bel26, (4.1)]. -/
def IsBlockConst (P : Part n) (x : Fin n → ZMod q) : Prop :=
  ∀ i j, j ∈ P.part i → x i = x j

instance (P : Part n) : DecidablePred (IsBlockConst (q := q) P) := fun x => by
  unfold IsBlockConst; infer_instance

/-- **The lift** `z↑P` of block values `z ∈ Z_q^P` [Bel26, (4.1)]: `(z↑P)ᵢ = z_B` for the block
`B ∋ i`. -/
def liftBlocks (P : Part n) (z : P.parts → ZMod q) : Fin n → ZMod q :=
  fun i => z ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩

/-- A lift is constant on the blocks. -/
theorem isBlockConst_liftBlocks (P : Part n) (z : P.parts → ZMod q) :
    IsBlockConst P (liftBlocks P z) := by
  intro i j hj
  have h : P.part j = P.part i := P.part_eq_of_mem (P.part_mem.2 (mem_univ i)) hj
  simp only [liftBlocks, h]

/-- Different block values lift to different inputs. -/
theorem liftBlocks_injective (P : Part n) : Function.Injective (liftBlocks (q := q) P) := by
  intro z w h
  funext B
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts B.2
  have hB : (⟨P.part i, P.part_mem.2 (mem_univ i)⟩ : P.parts) = B :=
    Subtype.ext (P.part_eq_of_mem B.2 hi)
  have := congrFun h i
  simp only [liftBlocks, hB] at this
  exact this

/-- Every input constant on the blocks is a lift. -/
theorem exists_liftBlocks_of_isBlockConst {P : Part n} {x : Fin n → ZMod q}
    (hx : IsBlockConst P x) : ∃ z, liftBlocks P z = x := by
  refine ⟨fun B => x (P.nonempty_of_mem_parts B.2).choose, funext fun i => ?_⟩
  have hmem : (P.nonempty_of_mem_parts (P.part_mem.2 (mem_univ i))).choose ∈ P.part i :=
    (P.nonempty_of_mem_parts (P.part_mem.2 (mem_univ i))).choose_spec
  exact (hx i _ hmem).symm

/-- There are `q^{|P|}` inputs constant on the blocks of `P`. -/
theorem card_filter_isBlockConst (P : Part n) :
    (univ.filter (IsBlockConst (q := q) P)).card = q ^ P.parts.card := by
  have himg : univ.filter (IsBlockConst (q := q) P) = univ.image (liftBlocks P) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hx => exists_liftBlocks_of_isBlockConst hx,
      fun ⟨z, hz⟩ => hz ▸ isBlockConst_liftBlocks P z⟩
  rw [himg, card_image_of_injective _ (liftBlocks_injective P), card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_coe]

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **The inputs of the relaxed Equal Element Problem** with types `part : M → Part n`
[Bel26, Definition 4.3]: a type `μ` and an input constant on the blocks of `part μ`. -/
abbrev RInput (part : M → Part n) (q : ℕ) [NeZero q] :=
  {p : M × (Fin n → ZMod q) // IsBlockConst (part p.1) p.2}

/-- The input string of a relaxed input. -/
def rRead {part : M → Part n} (ω : RInput part q) : Fin n → ZMod q := ω.1.2

/-- The type of a relaxed input. -/
def rType {part : M → Part n} (ω : RInput part q) : M := ω.1.1

/-- **The average-case relaxed problem** [Bel26, after Definition 4.3]: the type is uniform on
`M`, then the input is uniform among the `q^{|part μ|}` inputs constant on its blocks. -/
noncomputable def relaxedDist [Nonempty M] (part : M → Part n) (q : ℕ) [NeZero q] :
    FinDist (RInput part q) where
  mass ω := 1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part (rType ω)).parts.card)
  mass_nonneg _ := by positivity
  sum_mass := by
    simp only [rType]
    rw [← Finset.sum_subtype (univ.filter fun p : M × (Fin n → ZMod q) =>
        IsBlockConst (part p.1) p.2) (fun p => by simp)
      (fun p : M × (Fin n → ZMod q) =>
        1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part p.1).parts.card)),
      Finset.sum_filter, Fintype.sum_prod_type]
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hM : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
    have hinner : ∀ μ : M, (∑ x : Fin n → ZMod q, if IsBlockConst (part μ) x then
        1 / ((Fintype.card M : ℝ) * (q : ℝ) ^ (part μ).parts.card) else 0)
          = 1 / (Fintype.card M : ℝ) := by
      intro μ
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_isBlockConst, nsmul_eq_mul]
      push_cast
      field_simp
    simp only [hinner, Finset.sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **The knowledge system of a highlighted collection** [Bel26, Definition 6.1]: the supersets
of the highlighted block. -/
def hlKnow (hl : M → Finset (Fin n)) : M → Set (Finset (Fin n)) :=
  fun μ => {S | hl μ ⊆ S}

/-- The supersets of a nonempty highlighted block form a knowledge system
[Bel26, Definition 3.16]. -/
theorem isKnowledgeSystem_hlKnow {hl : M → Finset (Fin n)} (h : ∀ μ, (hl μ).Nonempty) :
    FinDist.IsKnowledgeSystem (hlKnow hl) :=
  ⟨fun μ h0 => (h μ).ne_empty (Finset.subset_empty.mp h0),
    fun _ _ _ hST hS => hS.trans hST⟩

/-- **Finding `k` equal elements** [Bel26, Definition 4.7]: on the relaxed input `ω`, the valid
outputs are the `k`-subsets of `[n]` inside a block of its type. -/
def KEqualOut (k : ℕ) (part : M → Part n) (ω : RInput part q) (r : Finset (Fin n)) : Prop :=
  r.card = k ∧ ∃ B ∈ (part (rType ω)).parts, r ⊆ B

instance (k : ℕ) (part : M → Part n) (ω : RInput part q) : DecidablePred (KEqualOut k part ω) :=
  fun r => by unfold KEqualOut; infer_instance

/-- `r` is **a set of `k` equal elements** of `x`. -/
def IsKEqual (k : ℕ) (x : Fin n → ZMod q) (r : Finset (Fin n)) : Prop :=
  r.card = k ∧ ∀ i ∈ r, ∀ j ∈ r, x i = x j

instance (k : ℕ) (x : Fin n → ZMod q) : DecidablePred (IsKEqual k x) :=
  fun r => by unfold IsKEqual; infer_instance

end QuantumQueryProblems.KDistinctness.Lower
