import QuantumQueryProblems.WeldedTrees.Compressed.Exact

/-!
# The exact and the ordinary compressed oracles ([WT26, Lemma 3.8], WT2)

[WT26, Section 3.3]: `cpWT^` and `cpWT` differ by class-local terms `T_b` sandwiched between
inverse-label compressions, up to an `O(1/N)` error on states with few records.

**The local terms.** With `Π^{src}_b` the projector onto the queries whose recorded vertex
`v = L⁻¹(l)` has its queried edge `e_α(v)` in the class `b` (`srcProj`), the work projector
`Π^{work}_b` (the same test read from the intermediate register, `workProj`), the lookup `P^{inv}`
of `L⁻¹(l)` into `Z_v` (`pinvPerm`), and the exact and ordinary edge calls and the ordinary
forward-label call of `Exact.lean`,
`Δ_b = Π^{work}_b (cpO^_{edge} cpO^{for}_{lab} cpO^_{edge} − cpO_{edge} cpO^{for}_{lab} cpO_{edge})
Π^{work}_b` and `T_b = I_Z† P^{inv} Δ_b P^{inv} I_Z` (`Tdiff`). The paper states the existence of
such `T_b`; here they are explicit. (The forward-label call inside `Δ_b` is the ordinary one in both
terms; replacing the exact forward-label query by the ordinary one costs `8/N`, which is part of
the error of (43).)

**Records.** `totalSize D = |L| + ∑_b |C_b|`. The split `I = (I_b, I_{¬b})` of [WT26]: `I_b` is
`C_b` and the label records at the vertex class `V_class(b)` (the tails and heads of the edges of
`E_b`, `classPts b`); `SameIn b I J` and `SameOut b I J` say that `I_b = J_b`, resp.
`I_{¬b} = J_{¬b}`; `outLabels b I` is the set of labels used by `L` outside `V_class(b)` (its
cardinality is the number of those labels).

## Main statements ([WT26, Lemma 3.8], with explicit constants)

* `isSelfAdjoint_Tdiff`, `Tdiff_src` (`T_b = Π^{src}_b T_b Π^{src}_b`), `srcProj_mul_srcProj`
  (the `Π^{src}_b` are mutually orthogonal), `supportedOn_Tdiff` (`T_b` changes the number of
  records by at most `3`).
* `norm_Tdiff_le`: on states with at most `r` records and `4(r + 4) ≤ |E_b|`,
  `‖T_b ψ‖ ≤ (16/√|E_b|) ‖ψ‖`.
* `lemma_3_8` ((43)): on states with at most `t` records, `4(t + 6) ≤ M` and `ℓ + 2 ≤ n`,
  `‖(cpWT^ − cpWT − pC^{inv}_{lab} (∑_b T_b) pC^{inv}_{lab}) ψ‖ ≤ (30/N) ‖ψ‖`, `N = 2^n`. No
  hypothesis on the class sizes is needed: the edge differences are exactly the terms `T_b`.
* `Tdiff_inner_eq_zero`, `Tdiff_inner_congr` (locality): `⟨a', J|T_b|a, I⟩ = 0` unless
  `J_{¬b} = I_{¬b}`, and otherwise it depends only on `a`, `a'`, `I_b`, `J_b` and the labels used
  by `I` outside `b`.

*Constants.* (43): the three label queries of `cpWT^°` are replaced by ordinary ones at `8/√M`
each (Lemma 2.8, at sizes `≤ t + 4`), and the inner pair of inverse-label compressions is removed
at `2 (2/(M − t − 1))^{1/2} ≤ 3.3/√M` (Proposition 2.6, the record `L(v) = l` being kept in `Z_v`);
the rest is an identity, since the edge compression commutes with the forward-label call and the
lookups in `Z` agree with the databases. `√M = N`. `T_b`: two edge queries replaced at
`8/√|E_b|` each.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The color of the edges of a permuted class. -/
def classColor : EdgeClass ℓ → Color
  | .inl (_, α) => α
  | .inr α => α

/-- **`Π^{src}_b`** [WT26, before Lemma 3.8]: the query is a label `l ≠ 0` with a nonblank answer,
`l ∈ Im(L)`, and the queried edge `e_α(L⁻¹(l))` lies in `E_b`. -/
def srcProj (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  diagProj fun p => p.1.2.1.isSome ∧ ∃ l α, queryOf p.1 = some (l, α) ∧ l ≠ 0 ∧
    ∃ v, labelInv p.2 l = some v ∧ ∃ inv x, edgeInstr v α = some ⟨some b, inv, x⟩

/-- **`Π^{work}_b`** [WT26, proof of Lemma 3.8]: the query is a label `l ≠ 0` with a nonblank
answer, `Z_v` holds a vertex `v ≠ ⊥`, and `e_α(v)` lies in `E_b`. -/
def workProj (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) :
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  diagProj fun p => p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧
    ∃ v, decV l p.1.2.1 = some v ∧ ∃ inv x, edgeInstr v α = some ⟨some b, inv, x⟩

/-- The word XORed into `Z_v` by `P^{inv}`: the encoding of `L⁻¹(l)` when the inverse-label call
is active and `l ∈ Im(L)`, the zero word otherwise. -/
def pinvWord (x : QB n W) (D : DbReg (regSize n ℓ)) : ZWord n :=
  match instrInv (ℓ := ℓ) x with
  | some ⟨j, inv, p⟩ => ordinaryAnswer (zEnc n ℓ j) (if inv then (D j).inverse else D j) p
  | none => fun _ => false

/-- **The lookup `P^{inv}`**: XOR the encoding of `L⁻¹(l)` into `Z_v` (the lookup part of the
inverse-label calls). -/
def pinvPerm (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    Equiv.Perm ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  Query.registerBasis fun D =>
    Equiv.prodShear (Equiv.refl (QB n W)) fun x =>
      Equiv.prodCongr (xorPerm (pinvWord x D)) (Equiv.refl (ZWord n))

/-- **`Δ_b`** [WT26, proof of Lemma 3.8]: the difference of the exact and the ordinary edge calls
around the ordinary forward-label call, on `Π^{work}_b`. -/
def deltaOp (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) :
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  workProj n W b ∘L
    (exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
      ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W) ∘L workProj n W b

/-- **The local term** `T_b = I_Z† P^{inv} Δ_b P^{inv} I_Z` [WT26, Lemma 3.8]. -/
def Tdiff (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) :
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  let P : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _ :=
    (Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv
  ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) ∘L P ∘L deltaOp n W b ∘L P ∘L
    zEmb n W (DbReg (regSize n ℓ))

/-- **The vertex class** `V_class(b)` [WT26, before Lemma 3.8] as label-register points: the
structural indices `x + 1` of the tails and heads of the edges of `E_b`. -/
def classPts (b : EdgeClass ℓ) : Finset (Fin (labelMax n)) :=
  Finset.univ.filter fun x => ∃ t ∈ edgeSet n ℓ b,
    svLabel t = labelOfPt x ∨ svLabel (edgeHead t (classColor b)) = labelOfPt x

/-- `I_b = J_b`: the same database of class `b` and the same label records at `V_class(b)`. -/
def SameIn (b : EdgeClass ℓ) (I J : DbReg (regSize n ℓ)) : Prop :=
  I (some b) = J (some b) ∧ ∀ x ∈ classPts (n := n) b, (I none).lookup x = (J none).lookup x

/-- `I_{¬b} = J_{¬b}`: the same databases of the other classes and the same label records outside
`V_class(b)`. -/
def SameOut (b : EdgeClass ℓ) (I J : DbReg (regSize n ℓ)) : Prop :=
  (∀ c, c ≠ b → I (some c) = J (some c)) ∧
    ∀ x ∉ classPts (n := n) b, (I none).lookup x = (J none).lookup x

/-- The labels used by `L` outside `V_class(b)`. -/
def outLabels (b : EdgeClass ℓ) (I : DbReg (regSize n ℓ)) : Finset (Fin (labelMax n)) :=
  ((I none).edges.filter fun e => e.1 ∉ classPts (n := n) b).image Prod.snd

/-! ### Lemma 3.8 -/

/-- `T_b` is self-adjoint. -/
theorem isSelfAdjoint_Tdiff (b : EdgeClass ℓ) : IsSelfAdjoint (Tdiff n W b) := by
  sorry

/-- `T_b = Π^{src}_b T_b Π^{src}_b`. -/
theorem Tdiff_src (b : EdgeClass ℓ) :
    Tdiff n W b = srcProj n W b ∘L Tdiff n W b ∘L srcProj n W b := by
  sorry

/-- The projectors `Π^{src}_b` of different classes are orthogonal (so `T_b T_c = 0` for
`b ≠ c`). -/
theorem srcProj_mul_srcProj {b c : EdgeClass ℓ} (h : b ≠ c) :
    srcProj n W b ∘L srcProj n W c = 0 := by
  sorry

/-- `T_b` changes the number of records by at most `3`. -/
theorem supportedOn_Tdiff (b : EdgeClass ℓ) {r : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 = r) ψ) :
    SupportedOn (fun p => r ≤ totalSize p.2 + 3 ∧ totalSize p.2 ≤ r + 3) (Tdiff n W b ψ) := by
  sorry

/-- **[WT26, Lemma 3.8]**, the local terms are small: on states with at most `r` records and
`4(r + 4) ≤ |E_b|`, `‖T_b ψ‖ ≤ (16/√|E_b|) ‖ψ‖`. -/
theorem norm_Tdiff_le (b : EdgeClass ℓ) {r : ℕ} (hr : 4 * (r + 4) ≤ regSize n ℓ (some b))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ r) ψ) :
    ‖Tdiff n W b ψ‖ ≤ 16 / Real.sqrt (regSize n ℓ (some b)) * ‖ψ‖ := by
  sorry

/-- **[WT26, Lemma 3.8, (43)]**: on states with at most `t` records and `4(t + 6) ≤ M`,
`‖(cpWT^ − cpWT − pC^{inv}_{lab} (∑_b T_b) pC^{inv}_{lab}) ψ‖ ≤ (30/N) ‖ψ‖` with `N = 2^n`.
The edges at the entrance must be unpermuted (`ℓ + 2 ≤ n`; the paper assumes `ℓ ≤ n − 4`): at the
query `l = 0` no edge is permuted, so the only difference there is in the forward-label call. -/
theorem lemma_3_8 (hℓ : ℓ + 2 ≤ n) {t : ℕ} (ht : 4 * (t + 6) ≤ labelMax n)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    ‖exactWT n ℓ W ψ - cpWT n ℓ W ψ -
        invLabelComp n ℓ W (∑ b, Tdiff n W b (invLabelComp n ℓ W ψ))‖ ≤
      30 / 2 ^ n * ‖ψ‖ := by
  sorry

/-- **[WT26, Lemma 3.8]**, locality: `⟨a', J|T_b|a, I⟩ = 0` unless `J_{¬b} = I_{¬b}` (for
`n ≥ 2`, where structural indices and labels agree). -/
theorem Tdiff_inner_eq_zero (hn : 2 ≤ n) (b : EdgeClass ℓ) (a a' : QB n W)
    {I J : DbReg (regSize n ℓ)}
    (h : ¬ SameOut b I J) :
    inner ℂ (EuclideanSpace.single (a', J) (1 : ℂ))
      (Tdiff n W b (EuclideanSpace.single (a, I) 1)) = 0 := by
  sorry

/-- **[WT26, Lemma 3.8]**, locality: when `J_{¬b} = I_{¬b}`, the matrix entry
`⟨a', J|T_b|a, I⟩` depends only on `a`, `a'`, `I_b`, `J_b` and the labels used by `I` outside
`b` (and so their number); `n ≥ 2`. -/
theorem Tdiff_inner_congr (hn : 2 ≤ n) (b : EdgeClass ℓ) (a a' : QB n W)
    {I J I' J' : DbReg (regSize n ℓ)}
    (hI : SameIn b I I') (hJ : SameIn b J J') (h : SameOut b I J) (h' : SameOut b I' J')
    (hout : outLabels b I = outLabels b I') :
    inner ℂ (EuclideanSpace.single (a', J) (1 : ℂ))
        (Tdiff n W b (EuclideanSpace.single (a, I) 1)) =
      inner ℂ (EuclideanSpace.single (a', J') (1 : ℂ))
        (Tdiff n W b (EuclideanSpace.single (a, I') 1)) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Compressed
