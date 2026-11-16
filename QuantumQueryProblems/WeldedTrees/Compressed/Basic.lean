import QuantumQueryProblems.WeldedTrees.Oracle
import QuantumQueryProblems.WeldedTrees.WordOracle
import QuantumQueryProblems.WeldedTrees.PermOracle.Registers

/-!
# The welded trees oracle on permutation and database registers (WT2)

[WT26, Section 3.2] on top of the permutation-oracle package `PermOracle` (milestones P2–P4).

**Registers.** The hidden input `σ = (σ_label, σ_edge)` is held in permutation registers indexed by
`Reg ℓ = Option (EdgeClass ℓ)`: `none` is the label register and `some b` the register of the
permuted edge class `b ∈ B_edge`. The label permutation fixes the entrance label `0`, so the label
register is a permutation of the `M` nonzero labels: the point `x : Fin M` is the label (or
structural index) `x + 1` (`labelOfPt`). The register of class `b` is a permutation of
`Fin |E_b|`, the edges of `E_b` enumerated in increasing order of their tails (`edgeEquiv`).
`toInput` reads a register state as an input `σ` (`toInput_bijective`). A database register
state `D : DbReg (regSize n ℓ)` is the pair `I = (L, C)` of [WT26]: the label database `L = D none`
(on nonzero labels; the convention `L(0) = 0` is built in by `labelInv`) and the edge databases
`C_b = D (some b)`.

**The oracle with a permutation register.** `owt` is `O^{(wt)}` controlled by the permutation
registers: `|b⟩|π⟩ ↦ (O^{(wt)}_{toInput π} |b⟩)|π⟩`, on an algorithm basis state `b` (the library's
`QBasis`, with its idle index and blank answer, on which the oracle is the identity) and register
state `π`. `prodIso` of `PermOracle` is the product isometry `I_P` of [WT26, (41)].

**Answer encodings.** A permutation query XORs its answer into a register of bits through an
injective encoding (Kim's `Encoding`). The intermediate register `Z = (Z_v, Z_f)` of [WT26,
Section 3.2] has two words of `2n + 2` bits (`ZWord`); answers are written there as the binary
expansion of `x + 1` (`zEnc`), so the zero word encodes `⊥`. The forward label query writes into
the algorithm's answer word (`2n + 1` bits) the binary expansion of the label `x + 1` (`yEnc`, the
library's `labelWord`); the edge registers are never queried into the answer word, and get the
plain binary expansion there only to make the encoding family total.

## Main definitions

* `Reg ℓ`, `regSize n ℓ`, `edgeEquiv`, `labelOfPt`, `ptOfLabel?`, `labelPermOf`, `toInput`.
* `natBits`, `bitsVal`, `succEnc`, `plainEnc`, `ZWord`, `zEnc`, `yEnc`.
* `QB n W`: the algorithm basis; `basisCtrl op = ∑_b op b ∘ |b⟩⟨b|`; `algStep U = U ⊗ 1`.
* `owt`: the welded trees oracle with the permutations in registers.
* `labelInv D l`: `L⁻¹(l)` as a structural index, with `L⁻¹(0) = 0`; `labelVal D v`: `L(v)`.

## Main statements

* `toInput_bijective`: the register states are exactly the inputs `S_M^{(0)} × S_edge`.
* `yEnc_none`: the forward label answer is the library's `labelWord`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

attribute [local instance] Classical.propDecidable

/-- **Register indices**: `none` is the label register, `some b` the register of the permuted edge
class `b`. -/
abbrev Reg (ℓ : ℕ) : Type := Option (EdgeClass ℓ)

/-- **Register sizes**: `M` nonzero labels for the label register, `|E_b|` for class `b`. -/
abbrev regSize (n ℓ : ℕ) : Reg ℓ → ℕ
  | none => labelMax n
  | some b => (edgeSet n ℓ b).card

variable {n ℓ : ℕ}

/-- **The edges of class `b`, enumerated** in increasing order of their tails. -/
def edgeEquiv (n ℓ : ℕ) (b : EdgeClass ℓ) : Fin (regSize n ℓ (some b)) ≃ Edges n ℓ b :=
  ((edgeSet n ℓ b).orderIsoOfFin rfl).toEquiv

/-- The nonzero label (or structural index) `x + 1` of a label-register point `x`. -/
def labelOfPt (x : Fin (labelMax n)) : Label n := x.succ

/-- The label-register point of a nonzero label: `l − 1`; `none` for the entrance label `0`. -/
def ptOfLabel? (l : Label n) : Option (Fin (labelMax n)) := finSuccEquiv (labelMax n) l

/-- The label permutation fixing `0` that sends `x + 1` to `π(x) + 1`. -/
def labelPermOf (π : Equiv.Perm (Fin (labelMax n))) : LabelPerm n :=
  ⟨(finSuccEquiv (labelMax n)).trans
      ((Equiv.optionCongr π).trans (finSuccEquiv (labelMax n)).symm), by simp⟩

/-- **The input held by permutation registers**: `σ_label = labelPermOf π_label` fixes `0` and
sends `x + 1` to `π_label(x) + 1`; `σ_b` is `π_b` transported along `edgeEquiv`. -/
def toInput (π : PermReg (regSize n ℓ)) : WTInput n ℓ :=
  (labelPermOf (π none), fun b => (edgeEquiv n ℓ b).permCongr (π (some b)))

/-- `labelPermOf π` sends the label `x + 1` to `π(x) + 1`. -/
theorem labelPermOf_succ (π : Equiv.Perm (Fin (labelMax n))) (x : Fin (labelMax n)) :
    (labelPermOf π).1 x.succ = (π x).succ := by
  simp [labelPermOf]

/-- `labelPermOf` is injective. -/
theorem labelPermOf_injective : Function.Injective (labelPermOf (n := n)) := by
  intro π π' h
  ext x
  have hx := congrArg (fun σ : LabelPerm n => σ.1 x.succ) h
  simp only [labelPermOf_succ] at hx
  exact congrArg Fin.val (Fin.succ_injective _ hx)

/-- `labelPermOf` is surjective: a permutation of `[0, M]` fixing `0` is `decomposeFin.symm (0, π)`
for the permutation `π` it induces on the nonzero labels. -/
theorem labelPermOf_surjective : Function.Surjective (labelPermOf (n := n)) := by
  intro σ
  obtain ⟨⟨a, π⟩, h⟩ := Equiv.Perm.decomposeFin.symm.surjective σ.1
  have ha : a = 0 := by
    have h0 := congrArg (fun τ : Equiv.Perm (Label n) => τ 0) h
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
    rw [h0, σ.2]
  subst ha
  refine ⟨π, Subtype.ext (Equiv.ext fun l => ?_)⟩
  cases l using Fin.cases with
  | zero => rw [(labelPermOf π).2, σ.2]
  | succ x =>
    rw [labelPermOf_succ, ← h, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply]

/-- **The register states are the inputs**: `toInput` is a bijection onto
`S_M^{(0)} × S_edge` (so the uniform register state is `D_prod`). -/
theorem toInput_bijective : Function.Bijective (toInput (n := n) (ℓ := ℓ)) := by
  refine ⟨fun π π' h => ?_, fun σ => ?_⟩
  · simp only [toInput, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    funext j
    cases j with
    | none => exact labelPermOf_injective h1
    | some b => exact (edgeEquiv n ℓ b).permCongr.injective (congrFun h2 b)
  · obtain ⟨p, hp⟩ := labelPermOf_surjective σ.1
    refine ⟨fun j => match j with
      | none => p
      | some b => (edgeEquiv n ℓ b).permCongr.symm (σ.2 b), ?_⟩
    simp only [toInput, hp, Equiv.apply_symm_apply]

/-! ### Bit encodings -/

/-- The binary expansion of `k` on `w` bits (least significant bit first). -/
def natBits (w k : ℕ) : Bits w := fun i => k.testBit i

/-- The value of a bit string, least significant bit first. -/
def bitsVal {w : ℕ} (z : Bits w) : ℕ := ∑ i, if z i then 2 ^ (i : ℕ) else 0

theorem natBits_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : natBits w a = natBits w b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun h ⟨i, hi⟩
  · have hw : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- The encoding `x ↦ x + 1` (never the zero word), for `s < 2^w`. -/
def succEnc (w s : ℕ) (h : s < 2 ^ w) : Encoding s w :=
  ⟨fun x => natBits w (x + 1), fun x y hxy => by
    have := natBits_inj (by omega) (by omega) hxy
    exact Fin.ext (by omega)⟩

/-- The plain encoding `x ↦ x`, for `s ≤ 2^w`. -/
def plainEnc (w s : ℕ) (h : s ≤ 2 ^ w) : Encoding s w :=
  ⟨fun x => natBits w x, fun x y hxy => Fin.ext (natBits_inj (by omega) (by omega) hxy)⟩

/-- A permuted class has at most `|V| = 2^{n+2} − 2 ≤ 2^{2n+1}` edges. -/
theorem card_edgeSet_le (b : EdgeClass ℓ) : (edgeSet n ℓ b).card ≤ 2 ^ (2 * n + 1) := by
  have h1 : (edgeSet n ℓ b).card ≤ Fintype.card (SVert n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h1
  have h2 : 2 * treeSize n ≤ 2 ^ (2 * n + 1) := by
    unfold treeSize
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : 2 ^ (n + 1) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ]; ring
      omega
  omega

theorem labelMax_lt (n : ℕ) : labelMax n < 2 ^ (2 * n + 1) := by
  unfold labelMax
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- Every register size is below `2^{2n+2}`. -/
theorem regSize_lt (j : Reg ℓ) : regSize n ℓ j < 2 ^ (2 * n + 2) := by
  have h : 2 ^ (2 * n + 1) < 2 ^ (2 * n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  cases j with
  | none => exact (labelMax_lt n).trans h
  | some b => exact (card_edgeSet_le b).trans_lt h

/-- The words of the intermediate register `Z = (Z_v, Z_f)`: `2n + 2` bits. -/
abbrev ZWord (n : ℕ) : Type := Bits (2 * n + 2)

/-- **Encoding into the intermediate register**: point `x` of any register as the binary expansion
of `x + 1`; the zero word encodes `⊥`. -/
def zEnc (n ℓ : ℕ) (j : Reg ℓ) : Encoding (regSize n ℓ j) (2 * n + 2) :=
  succEnc _ _ (regSize_lt j)

/-- **Encoding into the answer word**: the label `x + 1` for the label register (the library's
`labelWord`, `yEnc_none`); the plain expansion for the edge registers, which are never queried into
the answer word. -/
def yEnc (n ℓ : ℕ) : (j : Reg ℓ) → Encoding (regSize n ℓ j) (2 * n + 1)
  | none => succEnc _ _ (labelMax_lt n)
  | some b => plainEnc _ _ (card_edgeSet_le b)

/-- The forward label answer is the word of the label `x + 1`. -/
theorem yEnc_none (x : Fin (labelMax n)) : yEnc n ℓ none x = labelWord (labelOfPt x) :=
  rfl

/-! ### Operators on the algorithm basis -/

/-- **The algorithm basis** of [WT26]'s query model: the library's `QBasis` for queries
`Query n`, answer words `Word n` and workspace `W` (with the idle index and the blank answer). -/
abbrev QB (n : ℕ) (W : Type) : Type := QBasis (Query n) (Word n) W

/-- **Basis-controlled operator** `∑_b op b ∘ |b⟩⟨b|`: on the basis vector `|b⟩` it acts as
`op b`. -/
def basisCtrl {B : Type*} [Fintype B]
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B)) :
    EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B :=
  ∑ b, op b ∘L diagProj (fun c => c = b)

/-- **An algorithm step on the algorithm register**: `U ⊗ 1` on `X × R`. -/
def algStep {X R : Type*} [Fintype X] [Fintype R] (U : Matrix X X ℂ) :
    EuclideanSpace ℂ (X × R) →L[ℂ] EuclideanSpace ℂ (X × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => ∑ x, U p.1 x * ψ (x, p.2)
      map_add' := fun ψ φ => by
        ext p
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext p
        simp [Finset.mul_sum, mul_left_comm] }

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The welded trees oracle with the permutations in registers** [WT26, (26)]:
`|b⟩|π⟩ ↦ (O^{(wt)}_{toInput π} |b⟩)|π⟩`, the word-XOR oracle of `oracleInput (toInput π)` on the
algorithm basis state `b`. -/
def owt (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ)) :=
  Query.linearLift (Query.registerBasis fun π => wordOraclePerm (oracleInput (toInput π)))

/-! ### Database accessors -/

/-- The query of an algorithm index: the addressed label and the color, if the index is a query to
an address `l ≤ M`; `none` for the idle index and for addresses above `M` (where the oracle is the
identity). -/
def queryOfIdx : Option (Query n) → Option (Label n × Color)
  | some (w, α) => (wordLabel? w).map fun l => (l, α)
  | none => none

/-- The query of an algorithm basis state (`queryOfIdx` of its index). -/
def queryOf (x : QB n W) : Option (Label n × Color) := queryOfIdx x.1

/-- **`L⁻¹(l)`** as a structural index, with the convention `L⁻¹(0) = 0`; `none` if `l` is a
nonzero label outside the image of `L`. -/
def labelInv (D : DbReg (regSize n ℓ)) (l : Label n) : Option (Label n) :=
  match ptOfLabel? l with
  | none => some 0
  | some p => ((D none).inverse.lookup p).map labelOfPt

/-- **`L(v)`** for a structural index `v`, with the convention `L(0) = 0`; `none` if `v ≠ 0` is not
in the domain of `L`. -/
def labelVal (D : DbReg (regSize n ℓ)) (v : Label n) : Option (Label n) :=
  match ptOfLabel? v with
  | none => some 0
  | some p => ((D none).lookup p).map labelOfPt

/-- The total number of records `|L| + |C| = |L| + ∑_b |C_b|`. -/
def totalSize (D : DbReg (regSize n ℓ)) : ℕ := ∑ j, (D j).size

/-- The number of edge records `|C| = ∑_b |C_b|`. -/
def edgeSize (D : DbReg (regSize n ℓ)) : ℕ := ∑ b, (D (some b)).size

end QuantumQueryProblems.WeldedTrees.Compressed
