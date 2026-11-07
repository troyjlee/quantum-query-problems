import QuantumQueryProblems.KDistinctness.Lower.Highlighted

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Orbits of partitions and the collections of k-distinctness

[Bel26, Definition 5.1 and Section 6.1]. Belovs's collections are orbits of one partition under
the symmetric group on `[n]`, with the uniform distribution. Two partitions of `[n]` lie in the
same orbit iff they have the same block sizes, counted with multiplicity. So here an orbit is
the type of partitions with a given **profile** `P.profile`, the multiset of block sizes
(`ProfColl s`), and the orbit of `P₀` is `Orbit P₀ = ProfColl P₀.profile`. No group action is
needed.

**The k-distinctness collections** [Bel26, Section 6.1]. Let `P₀` be a partition with exactly
one block of size `k`, all blocks of size at most `k`, and at least `m` blocks of each size
`ℓ ∈ [1, k − 1]` (`IsKDPart k m P₀`). Then:

* `M_k` is the orbit of `P₀` (`Orbit P₀`). Its knowledge system is that of finding `k` equal
  elements (`kKnow`, in `AntiConcentration.lean`): the supersets of the unique `k`-block.
* For `ℓ ∈ [1, k − 1]`, `M_ℓ` (`HlColl P₀ k ℓ`) is the orbit of the highlighted partition
  `μ_ℓ` obtained from `P₀` by replacing its `k`-block with a highlighted `ℓ`-block and `k − ℓ`
  singletons. Its profile is `splitProfile P₀.profile k ℓ`. A type is a pair `(P, B)` of a
  partition with that profile and a block `B` of `P` of size `ℓ`, the highlighted block.
* For `ℓ ∈ [1, k − 1]`, `M◦_ℓ` (`UColl P₀ k ℓ`) is the orbit of `μ_ℓ` unhighlighted.

**Claim 6.5** is exact here. Splitting an element off the highlighted block, and merging a
non-highlighted singleton back, give
`(ℓ + 1)|M_{ℓ+1}| = (#{singletons of P₀} + k − ℓ)|M_ℓ|` (`succ_mul_card_hlColl`,
`mul_card_orbit`). Highlighting one of the `ℓ`-blocks gives `|M_ℓ| = b_ℓ |M◦_ℓ|`, with `b_ℓ`
the number of `ℓ`-blocks of `μ_ℓ` (`card_hlColl`).

**The strict problem** [Bel26, Definition 4.2]. An input `x ∈ Z_qⁿ` agrees to the partition into
its level sets (`levelPart x`). It is a strict input for the orbit of `P₀` when that partition
lies in the orbit (`IsStrictFor P₀ x`). The k-distinctness inputs promise exactly one `k`-subset
of equal elements (`IsUniqueKEqual k x`).

## Main definitions

* `Part.profile`, `Part.numBlocks`: the block sizes of a partition, and the number of blocks of
  a given size.
* `ProfColl s`, `Orbit P₀`, `orbitPart`: the orbit of a partition.
* `splitProfile`, `HlColl`, `hlCollPart`, `hlCollHl`, `UColl`: the collections `M_ℓ`, `M◦_ℓ`.
* `IsKDPart k m P₀`: the hard partition for k-distinctness.
* `levelPart`, `IsStrictFor`, `IsUniqueKEqual`: strict inputs.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist

variable {n q : ℕ} [NeZero q]

/-- Partitions have decidable equality, through their blocks. -/
instance : DecidableEq (Part n) := fun P Q =>
  decidable_of_iff (P.parts = Q.parts) ⟨fun h => Finpartition.ext h, fun h => h ▸ rfl⟩

/-- **The profile** of a partition: its block sizes, with multiplicity. -/
def Part.profile (P : Part n) : Multiset ℕ := P.parts.val.map Finset.card

/-- The number of blocks of size `ℓ`. -/
def Part.numBlocks (P : Part n) (ℓ : ℕ) : ℕ := (P.parts.filter fun B => B.card = ℓ).card

/-! ## Orbits -/

/-- **The partitions with profile `s`**: an orbit of the symmetric group on `[n]`
[Bel26, Definition 5.1]. -/
def ProfColl (n : ℕ) (s : Multiset ℕ) : Type := {P : Part n // P.profile = s}

instance (s : Multiset ℕ) : Fintype (ProfColl n s) := by unfold ProfColl; infer_instance

instance (s : Multiset ℕ) : DecidableEq (ProfColl n s) := by unfold ProfColl; infer_instance

/-- The partition of a type of an orbit. -/
def ProfColl.part {s : Multiset ℕ} (P : ProfColl n s) : Part n := P.1

/-- **The orbit of `P₀`** [Bel26, Definition 5.1]: the partitions with the block sizes of `P₀`. -/
abbrev Orbit (P₀ : Part n) : Type := ProfColl n P₀.profile

instance (P₀ : Part n) : Nonempty (Orbit P₀) := ⟨⟨P₀, rfl⟩⟩

/-- The partition of a type of the orbit of `P₀`. -/
abbrev orbitPart (P₀ : Part n) : Orbit P₀ → Part n := ProfColl.part

/-! ## The collections `M_ℓ` and `M◦_ℓ` -/

/-- **The profile of `μ_ℓ`** [Bel26, Section 6.1]: one block of size `k` replaced by a block of
size `ℓ` and `k − ℓ` singletons. -/
def splitProfile (s : Multiset ℕ) (k ℓ : ℕ) : Multiset ℕ :=
  s.erase k + {ℓ} + Multiset.replicate (k - ℓ) 1

/-- **The collection `M_ℓ`** [Bel26, Section 6.1]: the highlighted partitions `(P, B)` with the
profile of `μ_ℓ` and a highlighted block `B` of size `ℓ`. -/
def HlColl (P₀ : Part n) (k ℓ : ℕ) : Type :=
  {p : Part n × Finset (Fin n) //
    p.1.profile = splitProfile P₀.profile k ℓ ∧ p.2 ∈ p.1.parts ∧ p.2.card = ℓ}

instance (P₀ : Part n) (k ℓ : ℕ) : Fintype (HlColl P₀ k ℓ) := by unfold HlColl; infer_instance

instance (P₀ : Part n) (k ℓ : ℕ) : DecidableEq (HlColl P₀ k ℓ) := by
  unfold HlColl; infer_instance

/-- The partition of a type of `M_ℓ`. -/
def hlCollPart {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) : Part n := μ.1.1

/-- The highlighted block of a type of `M_ℓ`. -/
def hlCollHl {P₀ : Part n} {k ℓ : ℕ} (μ : HlColl P₀ k ℓ) : Finset (Fin n) := μ.1.2

/-- **The collection `M◦_ℓ`** [Bel26, Section 6.1]: the orbit of `μ_ℓ`, unhighlighted. -/
abbrev UColl (P₀ : Part n) (k ℓ : ℕ) : Type := ProfColl n (splitProfile P₀.profile k ℓ)

/-! ## The hard partition -/

/-- **The hard partition for k-distinctness** [Bel26, Section 6.1]: exactly one block of size
`k`, every block of size at most `k`, and at least `m ≥ 1` blocks of each size `ℓ ∈ [1, k − 1]`.
[Bel26] takes `m = Ω(n)`. -/
structure IsKDPart (k m : ℕ) (P₀ : Part n) : Prop where
  two_le : 2 ≤ k
  pos : 0 < m
  numBlocks_k : P₀.numBlocks k = 1
  card_le : ∀ B ∈ P₀.parts, B.card ≤ k
  le_numBlocks : ∀ ℓ ∈ Icc 1 (k - 1), m ≤ P₀.numBlocks ℓ

/-- The collections `M_ℓ` are nonempty. -/
theorem nonempty_hlColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) : Nonempty (HlColl P₀ k ℓ) := by
  sorry

/-- The collections `M◦_ℓ` are nonempty. -/
theorem nonempty_uColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) : Nonempty (UColl P₀ k ℓ) := by
  sorry

/-- **Claim 6.5**, first part, exact: `(ℓ + 1)|M_{ℓ+1}| = (s + k − ℓ)|M_ℓ|` for the highlighted
collections, where `s` is the number of singletons of `P₀`, so `s + k − ℓ` is the number of
non-highlighted singletons of `μ_ℓ`. -/
theorem succ_mul_card_hlColl {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k - 1) :
    (ℓ + 1) * Fintype.card (HlColl P₀ k (ℓ + 1))
      = (P₀.numBlocks 1 + k - ℓ) * Fintype.card (HlColl P₀ k ℓ) := by
  sorry

/-- **Claim 6.5**, first part, at the top: `k |M_k| = (s + 1)|M_{k−1}|`. -/
theorem mul_card_orbit {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀) :
    k * Fintype.card (Orbit P₀) = (P₀.numBlocks 1 + 1) * Fintype.card (HlColl P₀ k (k - 1)) := by
  sorry

/-- **Claim 6.5**, second part, exact: `|M_ℓ| = b_ℓ |M◦_ℓ|`, where `b_ℓ` is the number of blocks
of size `ℓ` of `μ_ℓ`. -/
theorem card_hlColl (P₀ : Part n) (k ℓ : ℕ) :
    Fintype.card (HlColl P₀ k ℓ)
      = (splitProfile P₀.profile k ℓ).count ℓ * Fintype.card (UColl P₀ k ℓ) := by
  sorry

/-- **A hard partition exists**: for `2k² ≤ n`, one `k`-block, `⌊n/k²⌋` blocks of each size
`ℓ ∈ [2, k − 1]` and singletons elsewhere give `IsKDPart k m P₀` with `n ≤ 2k²m`. -/
theorem exists_isKDPart {k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    ∃ (m : ℕ) (P₀ : Part n), IsKDPart k m P₀ ∧ n ≤ 2 * k ^ 2 * m := by
  sorry

/-! ## Strict inputs -/

/-- **The level sets of an input**: the partition of `[n]` into the classes of `x i = x j`. An
input agrees to exactly this partition [Bel26, Section 4.1]. -/
def levelPart (x : Fin n → ZMod q) : Part n :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker x) (fun i j => decEq (x i) (x j))

/-- **The strict inputs for the orbit of `P₀`** [Bel26, Definition 4.2]: `x` agrees to a partition
in the orbit of `P₀`, that is, its level sets have the block sizes of `P₀`. -/
def IsStrictFor (P₀ : Part n) (x : Fin n → ZMod q) : Prop := (levelPart x).profile = P₀.profile

instance (P₀ : Part n) : DecidablePred (IsStrictFor (q := q) P₀) := fun x => by
  unfold IsStrictFor; infer_instance

/-- **Exactly one `k`-subset of equal elements** [Bel26, Definition 4.8]: the inputs of
k-distinctness with a unique `k`-tuple. For `k = 2` this is `IsUniqueCollision`. -/
def IsUniqueKEqual (k : ℕ) (x : Fin n → ZMod q) : Prop := (univ.filter (IsKEqual k x)).card = 1

instance (k : ℕ) : DecidablePred (IsUniqueKEqual (n := n) (q := q) k) := fun x => by
  unfold IsUniqueKEqual; infer_instance

/-- The strict inputs for a hard partition have exactly one `k`-subset of equal elements. -/
theorem IsStrictFor.isUniqueKEqual {k m : ℕ} {P₀ : Part n} (h : IsKDPart k m P₀)
    {x : Fin n → ZMod q} (hx : IsStrictFor P₀ x) : IsUniqueKEqual k x := by
  sorry

/-- There are strict inputs when the alphabet has at least `n` symbols. -/
theorem card_isStrictFor_pos (P₀ : Part n) (hq : n ≤ q) :
    0 < (univ.filter (IsStrictFor (q := q) P₀)).card := by
  sorry

end QuantumQueryProblems.KDistinctness.Lower
