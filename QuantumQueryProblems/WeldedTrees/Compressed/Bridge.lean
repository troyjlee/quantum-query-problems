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
each (Lemma 2.8, at sizes `≤ t + 4`), `24/√M` in all, and the inner pair of inverse-label
compressions is removed at `2 (2/(M − t − 3))^{1/2} ≤ 6/√M` (Proposition 2.6 at record count
`t + 4`, the record `L(v) = l` being kept in `Z_v`; [WT26] has `M − t − 1`), so the error is
`30/√M`; the rest is an identity, since the edge compression commutes with the forward-label call
and the lookups in `Z` agree with the databases. `√M = N`. `T_b`: two edge queries replaced at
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

section Generic

/-- A norm-preserving involution is self-adjoint. -/
theorem isSelfAdjoint_of_norm_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (hn : ∀ x, ‖T x‖ = ‖x‖)
    (hi : ∀ x, T (T x) = x) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have h1 : ContinuousLinearMap.adjoint T ∘L T = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp hn
  have h2 : T ∘L T = ContinuousLinearMap.id ℂ E := by
    ext1 x
    exact hi x
  calc ContinuousLinearMap.adjoint T = ContinuousLinearMap.adjoint T ∘L (T ∘L T) := by
        rw [h2, ContinuousLinearMap.comp_id]
    _ = T := by
        rw [← ContinuousLinearMap.comp_assoc, h1]
        rfl

/-- A self-adjoint involution preserves norms. -/
theorem norm_map_of_isSelfAdjoint_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hi : ∀ x, T (T x) = x) (x : E) : ‖T x‖ = ‖x‖ := by
  have h : inner ℂ (T x) (T x) = inner ℂ x x := by
    have := hT.isSymmetric x (T x)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, hi]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

variable {X : Type*} [Fintype X]

/-- A diagonal projector is a contraction. -/
theorem norm_diagProj_apply_le (p : X → Prop) (ψ : EuclideanSpace ℂ X) :
    ‖diagProj p ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagProj_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, sq, zero_mul]
    positivity

/-- Diagonal projectors are idempotent. -/
theorem diagProj_diagProj_self (p : X → Prop) (ψ : EuclideanSpace ℂ X) :
    diagProj p (diagProj p ψ) = diagProj p ψ := by
  ext x
  simp only [diagProj_apply]
  split_ifs <;> rfl

/-- Support propagation through a linear operator, read on basis vectors. -/
theorem supportedOn_of_single {Y : Type*} [Finite Y] [DecidableEq Y]
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)
    {R : Y → Y → Prop} (hT : ∀ x, SupportedOn (R x) (T (EuclideanSpace.single x 1)))
    {Q : Y → Prop} {ψ : EuclideanSpace ℂ Y} (hψ : SupportedOn Q ψ) :
    SupportedOn (fun y => ∃ x, Q x ∧ R x y) (T ψ) := by
  have := Fintype.ofFinite Y
  have hsum : ψ = ∑ x, ψ x • EuclideanSpace.single x (1 : ℂ) := by
    ext y
    simp [WithLp.ofLp_sum, Pi.single_apply]
  intro y hy
  rw [hsum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [map_smul, PiLp.smul_apply]
  by_cases hQ : Q x
  · rw [hT x y fun h => hy ⟨x, hQ, h⟩, smul_zero]
  · rw [hψ x hQ, zero_smul]

end Generic

omit [DecidableEq W] in
/-- Coordinates of `I_Z`. -/
theorem zEmb_apply {R : Type*} [Fintype R] (ψ : EuclideanSpace ℂ (QB n W × R))
    (p : (QB n W × ZReg n) × R) :
    zEmb n W R ψ p = if p.1.2 = zeroZ then ψ (p.1.1, p.2) else 0 := rfl

omit [DecidableEq W] in
/-- Coordinates of `I_Z†`: the slice `Z = |0, 0⟩`. -/
theorem zEmb_adjoint_apply {R : Type*} [Fintype R]
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (x : QB n W) (D : R) :
    ContinuousLinearMap.adjoint (zEmb n W R) φ (x, D) = φ ((x, zeroZ), D) := by
  have h := ContinuousLinearMap.adjoint_inner_right (zEmb n W R) (EuclideanSpace.single (x, D) 1) φ
  rw [EuclideanSpace.inner_single_left, zEmb_single, EuclideanSpace.inner_single_left] at h
  simpa using h

omit [DecidableEq W] in
/-- `I_Z†` is a contraction. -/
theorem norm_zEmb_adjoint_le {R : Type*} [Fintype R]
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖ContinuousLinearMap.adjoint (zEmb n W R) φ‖ ≤ ‖φ‖ := by
  have h : ‖ContinuousLinearMap.adjoint (zEmb n W R) φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ p, ‖ContinuousLinearMap.adjoint (zEmb n W R) φ p‖ ^ 2 =
        ∑ p : (QB n W × ZReg n) × R, (if p.1.2 = zeroZ then ‖φ p‖ ^ 2 else 0) := by
          refine Fintype.sum_of_injective (fun p : QB n W × R => ((p.1, zeroZ), p.2)) ?_ _ _
            ?_ ?_
          · intro p p' h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1.1 h.2
          · intro p hp
            have hz : p.1.2 ≠ zeroZ := fun hz => hp ⟨(p.1.1, p.2), by rw [← hz]⟩
            simp [hz]
          · rintro ⟨x, D⟩
            simp [zEmb_adjoint_apply]
      _ ≤ ∑ p, ‖φ p‖ ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- `P^{inv}` is an involution. -/
theorem pinvPerm_involutive : Function.Involutive (pinvPerm n ℓ W) := by
  rintro ⟨⟨x, zv, zf⟩, D⟩
  simp [pinvPerm, Query.registerBasis, xorPerm]

/-- `P^{inv}` is self-adjoint. -/
theorem isSelfAdjoint_pinvPerm :
    IsSelfAdjoint ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :=
  isSelfAdjoint_of_involutive _ (CompressedQuery.linearLift_involutive _ pinvPerm_involutive)

/-- The inverse of `P^{inv}` on a basis state (it XORs the same word). -/
private theorem pinvPerm_symm_apply (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ)) :
    (pinvPerm n ℓ W).symm ((x, z), D) = ((x, (xor z.1 (pinvWord x D), z.2)), D) := rfl

private theorem sum_testBit_range (m k : ℕ) :
    ∑ i ∈ Finset.range k, (if m.testBit i then 2 ^ i else 0) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- The value of the zero word. -/
theorem bitsVal_zero {w : ℕ} : bitsVal (fun _ : Fin w => false) = 0 := by
  simp [bitsVal]

/-- The label-register point of a nonzero label. -/
theorem ptOfLabel?_of_ne_zero {l : Label n} (hl : l ≠ 0) : ptOfLabel? l = some (l.pred hl) := by
  conv_lhs => rw [← Fin.succ_pred l hl]
  exact finSuccEquiv_succ _

omit [Fintype W] [DecidableEq W] in
/-- On a nonblank query `l ≠ 0`, decoding the word written by `P^{inv}` gives `L⁻¹(l)`. -/
theorem decV_pinvWord {x : QB n W} {D : DbReg (regSize n ℓ)} {l : Label n} {α : Color}
    (hx : x.2.1.isSome) (hq : queryOf x = some (l, α)) (hl : l ≠ 0) :
    decV l (pinvWord x D) = labelInv D l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
  have hinv : instrInv (ℓ := ℓ) x = some ⟨none, true, l.pred hl⟩ := by
    unfold instrInv
    rw [ha, hq]
    simp [ptOfLabel?_of_ne_zero hl]
  unfold pinvWord labelInv
  rw [hinv, ptOfLabel?_of_ne_zero hl]
  simp only [ordinaryAnswer, ite_true]
  cases h : (D none).inverse.lookup (l.pred hl) with
  | none => simp [decV, hl, bitsVal_zero]
  | some y =>
    have hy : bitsVal (zEnc n ℓ none y) = y + 1 :=
      bitsVal_natBits ((Nat.succ_le_of_lt y.isLt).trans_lt (regSize_lt (n := n) none))
    simp only [decV, hl, ite_false, hy, Option.map_some]
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, y.isLt⟩)]
    rfl

/-- `z ⊕ a = 0` iff `z = a`. -/
theorem bitsXor_eq_zero_iff {w : ℕ} {z a : Bits w} : xor z a = (fun _ => false) ↔ z = a := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    change Bool.xor (z i) (a i) = false at this
    simpa using this
  · rintro rfl
    funext i
    change Bool.xor (z i) (z i) = false
    simp

/-- `Π^{work}_b P^{inv} I_Z = P^{inv} I_Z Π^{src}_b`: after `P^{inv}` writes `L⁻¹(l)` into `Z_v`,
the work test reads the source test. -/
theorem workProj_pinvPerm_zEmb (b : EdgeClass ℓ)
    (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    workProj n W b (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ)) =
      Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) (srcProj n W b ψ)) := by
  ext ⟨⟨x, zv, zf⟩, D⟩
  simp only [workProj, srcProj, diagProj_apply, linearLift_apply_symm, pinvPerm_symm_apply,
    zEmb_apply]
  by_cases hz : (xor zv (pinvWord x D), zf) = zeroZ
  · have hzv : zv = pinvWord x D := bitsXor_eq_zero_iff.mp (congrArg Prod.fst hz)
    subst hzv
    simp only [hz, ite_true]
    congr 1
    apply propext
    constructor
    · rintro ⟨hs, l, α, hq, hl, h⟩
      exact ⟨hs, l, α, hq, hl, by rwa [← decV_pinvWord hs hq hl]⟩
    · rintro ⟨hs, l, α, hq, hl, h⟩
      exact ⟨hs, l, α, hq, hl, by rwa [decV_pinvWord hs hq hl]⟩
  · simp only [hz, ite_false, ite_self]

section OnSome

variable {R : Type*} [Fintype R]

omit [Fintype W] [DecidableEq W] in
/-- The basis states with a nonblank answer, as an embedding. -/
def someEmb (q : (ForAux n W × Word n) × R) : (QB n W × ZReg n) × R :=
  (((q.1.1.1, some q.1.2, q.1.1.2.1), q.1.1.2.2), q.2)

omit [Fintype W] [DecidableEq W] [Fintype R] in
private theorem someEmb_injective : Function.Injective (someEmb (n := n) (W := W) (R := R)) := by
  rintro ⟨⟨⟨i, w, z⟩, a⟩, D⟩ ⟨⟨⟨i', w', z'⟩, a'⟩, D'⟩ h
  simp only [someEmb, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

omit [DecidableEq W] in
/-- Coordinates of the restriction to the nonblank answers. -/
theorem someRestr_apply (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R))
    (q : (ForAux n W × Word n) × R) : someRestr ψ q = ψ (someEmb q) := rfl

omit [DecidableEq W] in
/-- The extension by zero on a nonblank basis state. -/
theorem someExt_someEmb (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (q : (ForAux n W × Word n) × R) : someExt φ (someEmb q) = φ q := rfl

omit [DecidableEq W] in
/-- The extension by zero vanishes on the blank answer. -/
theorem someExt_apply_of_none (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    {p : (QB n W × ZReg n) × R} (hp : p.1.1.2.1 = none) : someExt φ p = 0 := by
  obtain ⟨⟨⟨i, a, w⟩, z⟩, D⟩ := p
  cases hp
  rfl

omit [Fintype W] [DecidableEq W] [Fintype R] in
/-- A basis state with a nonblank answer is in the image of `someEmb`. -/
theorem mem_range_someEmb {p : (QB n W × ZReg n) × R} {a : Word n} (hp : p.1.1.2.1 = some a) :
    p = someEmb (((p.1.1.1, p.1.1.2.2, p.1.2), a), p.2) := by
  obtain ⟨⟨⟨i, a', w⟩, z⟩, D⟩ := p
  cases hp
  rfl

omit [DecidableEq W] in
/-- The extension by zero from the nonblank answers is the adjoint of the restriction to them. -/
theorem someExt_eq_adjoint_someRestr :
    (someExt : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × R)) = ContinuousLinearMap.adjoint someRestr := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  simp only [PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective someEmb someEmb_injective _ _ (fun p hp => ?_) fun q => rfl
  rcases ha : p.1.1.2.1 with _ | a
  · rw [someExt_apply_of_none φ ha, inner_zero_left]
  · exact absurd ⟨_, (mem_range_someEmb ha).symm⟩ hp

omit [DecidableEq W] in
/-- The blank-answer part restricts to zero. -/
theorem someRestr_diagProj_none (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    someRestr (diagProj (fun p : (QB n W × ZReg n) × R => p.1.1.2.1 = none) ψ) = 0 := by
  ext q
  simp [someRestr_apply, diagProj_apply, someEmb]

omit [DecidableEq W] in
/-- An extension by zero has no blank-answer part. -/
theorem diagProj_none_someExt (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    diagProj (fun p : (QB n W × ZReg n) × R => p.1.1.2.1 = none) (someExt φ) = 0 := by
  ext p
  rw [diagProj_apply]
  split_ifs with h
  · exact someExt_apply_of_none φ h
  · rfl

omit [DecidableEq W] in
/-- `onSomeAnswer op`, unfolded on a vector. -/
theorem onSomeAnswer_apply
    (op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer op ψ = someExt (op (someRestr ψ)) +
      diagProj (fun p : (QB n W × ZReg n) × R => p.1.1.2.1 = none) ψ := rfl

omit [DecidableEq W] in
/-- `onSomeAnswer` of an involution is an involution. -/
theorem onSomeAnswer_onSomeAnswer
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)} (hop : ∀ φ, op (op φ) = φ)
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer (n := n) (W := W) op (onSomeAnswer op ψ) = ψ := by
  simp only [onSomeAnswer_apply, map_add, someRestr_someExt, someRestr_diagProj_none, map_zero,
    add_zero, hop, diagProj_none_someExt, diagProj_diagProj_self, zero_add, someExt_someRestr_add]

omit [DecidableEq W] in
/-- The restriction to the nonblank answers keeps the predicates of the index, the
workspace and `Z`. -/
theorem someRestr_diagProj_aux (Pa : ForAux n W → Prop)
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    someRestr (diagProj (fun p : (QB n W × ZReg n) × R => Pa (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun q => Pa q.1.1) (someRestr ψ) := rfl

omit [DecidableEq W] in
/-- The extension by zero keeps the predicates of the index, the workspace and `Z`. -/
theorem someExt_diagProj_aux (Pa : ForAux n W → Prop)
    (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    someExt (diagProj (fun q => Pa q.1.1) φ) =
      diagProj (fun p : (QB n W × ZReg n) × R => Pa (p.1.1.1, p.1.1.2.2, p.1.2)) (someExt φ) := by
  ext p
  rcases ha : p.1.1.2.1 with _ | a
  · rw [someExt_apply_of_none _ ha, diagProj_apply, someExt_apply_of_none _ ha, ite_self]
  · rw [mem_range_someEmb ha, someExt_someEmb, diagProj_apply, diagProj_apply, someExt_someEmb]
    rfl

omit [DecidableEq W] in
/-- `onSomeAnswer op` keeps the predicates of the index, the workspace and `Z` that `op` keeps. -/
theorem onSomeAnswer_diagProj_aux (Pa : ForAux n W → Prop)
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)}
    (hop : ∀ φ, op (diagProj (fun q => Pa q.1.1) φ) = diagProj (fun q => Pa q.1.1) (op φ))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer op
        (diagProj (fun p : (QB n W × ZReg n) × R => Pa (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun p : (QB n W × ZReg n) × R => Pa (p.1.1.1, p.1.1.2.2, p.1.2))
        (onSomeAnswer op ψ) := by
  rw [onSomeAnswer_apply, onSomeAnswer_apply, someRestr_diagProj_aux, hop, someExt_diagProj_aux,
    map_add]
  congr 1
  ext p
  simp only [diagProj_apply]
  split_ifs <;> rfl

end OnSome

section Calls

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {Aux : Type*} [Fintype Aux] {w : ℕ}

/-- The controlled ordinary query is self-adjoint (a unitary involution). -/
theorem isSelfAdjoint_cpQueryC (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s) :
    IsSelfAdjoint (cpQueryC encode q) :=
  isSelfAdjoint_of_norm_involutive _ (norm_cpQueryC encode q) (cpQueryC_cpQueryC encode q)

/-- The ordinary query selected by an instruction keeps every predicate of the workspace. -/
theorem cpOpFor_diagProj_fst (encode : ∀ j, Encoding (s j) w) (i : Instr s) (P : Aux → Prop)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpOpFor s Aux encode i (diagProj (fun p => P p.1.1) ψ) =
      diagProj (fun p => P p.1.1) (cpOpFor s Aux encode i ψ) := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · exact cpQueryAt_diagProj j (encode j) inv x (fun r => P r.1) ψ

/-- The controlled ordinary query keeps every predicate of the workspace. -/
theorem cpQueryC_diagProj_fst (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s)
    (P : Aux → Prop) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    cpQueryC encode q (diagProj (fun p => P p.1.1) ψ) =
      diagProj (fun p => P p.1.1) (cpQueryC encode q ψ) := by
  ext p
  change cpOpFor s Aux encode (q p.1.1) (diagProj (fun p => P p.1.1) ψ) p = _
  rw [cpOpFor_diagProj_fst, diagProj_apply, diagProj_apply]
  rfl

end Calls

omit [DecidableEq W] in
/-- The ordinary edge call is self-adjoint. -/
theorem isSelfAdjoint_ordEdge : IsSelfAdjoint (ordEdge n ℓ W) :=
  isSelfAdjoint_conjLift layEdge (isSelfAdjoint_cpQueryC _ _)

omit [DecidableEq W] in
/-- The ordinary edge call preserves norms. -/
theorem norm_ordEdge (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖ordEdge n ℓ W ψ‖ = ‖ψ‖ := by
  rw [ordEdge, conjLift_apply, LinearIsometryEquiv.norm_map, norm_cpQueryC,
    LinearIsometryEquiv.norm_map]

omit [Fintype W] [DecidableEq W] in
/-- When the classical word is nonzero (`w = v`), the forward-label call makes no query. -/
theorem instrFor_eq_none {i : Option (Query n)} {z : ZReg n}
    (h : classicalWord (ℓ := ℓ) i z ≠ fun _ => false) : instrFor (ℓ := ℓ) i z = none := by
  unfold classicalWord at h
  unfold instrFor
  rcases hq : queryOfIdx i with _ | ⟨l, α⟩
  · rfl
  · rw [hq] at h
    simp only at h ⊢
    rcases hz : nbZ (ℓ := ℓ) l α z with _ | ⟨v, u⟩
    · rfl
    · rw [hz] at h
      simp only at h ⊢
      split_ifs with hw
      · rfl
      · simp [hw] at h

/-- The classical part of the 3rd step is an involution. -/
theorem classicalPerm_involutive : Function.Involutive (classicalPerm n ℓ W) := by
  rintro ⟨⟨i, a, w⟩, z⟩
  rcases a with _ | a <;> simp [classicalPerm, Query.registerBasis, xorPerm]

/-- The classical part of the 3rd step, on the databases. -/
theorem classicalPerm_prodCongr_involutive :
    Function.Involutive ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ)))) := by
  rintro ⟨x, D⟩
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, classicalPerm_involutive x]

/-- The classical part of the 3rd step is self-adjoint. -/
theorem isSelfAdjoint_classicalLift :
    IsSelfAdjoint ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
      (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :=
  isSelfAdjoint_of_involutive _
    (CompressedQuery.linearLift_involutive _ classicalPerm_prodCongr_involutive)

/-- The inverse of the classical part on a basis state. -/
private theorem classicalPerm_prodCongr_symm_apply (i : Option (Query n)) (a : Option (Word n))
    (u : W) (z : ZReg n) (D : DbReg (regSize n ℓ)) :
    ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ)))).symm
        (((i, a, u), z), D) =
      (((i, a.map fun c => xor c (classicalWord (ℓ := ℓ) i z), u), z), D) := rfl

/-- Where the classical word vanishes, the classical part is the identity. -/
theorem classicalLift_diagProj_zero
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
        (diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ) =
      diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ := by
  ext ⟨⟨⟨i, a, u⟩, z⟩, D⟩
  rw [linearLift_apply_symm, classicalPerm_prodCongr_symm_apply, diagProj_apply, diagProj_apply]
  split_ifs with h
  · rw [h]
    simp
  · rfl

/-- The classical part keeps the predicates of the index and `Z`. -/
theorem classicalLift_diagProj_ne
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
        (diagProj (fun p => ¬ classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ) =
      diagProj (fun p => ¬ classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false)
        (Query.linearLift ((classicalPerm n ℓ W).prodCongr
          (Equiv.refl (DbReg (regSize n ℓ)))) ψ) := rfl

omit [DecidableEq W] in
/-- Where the classical word does not vanish (`w = v`), the forward-label query is idle. -/
theorem forQuery_diagProj_ne
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2)
      (diagProj (fun p => ¬ classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ) =
    diagProj (fun p => ¬ classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ := by
  have hC : ∀ φ : EuclideanSpace ℂ ((ForAux n W × Word n) × DbReg (regSize n ℓ)),
      cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
          (fun a => instrFor (ℓ := ℓ) a.1 a.2.2)
          (diagProj (fun q => ¬ classicalWord (ℓ := ℓ) q.1.1.1 q.1.1.2.2 = fun _ => false) φ) =
        diagProj (fun q => ¬ classicalWord (ℓ := ℓ) q.1.1.1 q.1.1.2.2 = fun _ => false) φ := by
    intro φ
    ext q
    change cpOpFor (regSize n ℓ) (ForAux n W) (yEnc n ℓ) (instrFor q.1.1.1 q.1.1.2.2)
      (diagProj (fun q => ¬ classicalWord (ℓ := ℓ) q.1.1.1 q.1.1.2.2 = fun _ => false) φ) q = _
    by_cases hq : classicalWord (ℓ := ℓ) q.1.1.1 q.1.1.2.2 = fun _ => false
    · rw [cpOpFor_diagProj_fst (P := fun a : ForAux n W =>
          ¬ classicalWord (ℓ := ℓ) a.1 a.2.2 = fun _ => false), diagProj_apply, diagProj_apply]
      simp only [hq, not_true_eq_false, ite_false]
    · rw [instrFor_eq_none hq]
      rfl
  have hR := someRestr_diagProj_aux (R := DbReg (regSize n ℓ))
    (fun a : ForAux n W => ¬ classicalWord (ℓ := ℓ) a.1 a.2.2 = fun _ => false) ψ
  rw [onSomeAnswer_apply, hR, hC, ← hR, someExt_someRestr_add]

omit [DecidableEq W] in
/-- The forward-label query keeps the vanishing of the classical word. -/
theorem forQuery_diagProj_zero
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2)
      (diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ) =
    diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false)
      (onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2) ψ) :=
  onSomeAnswer_diagProj_aux
    (fun a : ForAux n W => classicalWord (ℓ := ℓ) a.1 a.2.2 = fun _ => false)
    (cpQueryC_diagProj_fst _ _
      (fun a : ForAux n W => classicalWord (ℓ := ℓ) a.1 a.2.2 = fun _ => false)) ψ

/-- The quantum and the classical parts of the forward-label call commute. -/
theorem forQuery_classicalLift_comm
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2)
      (Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ)))) ψ) =
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
      (onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2) ψ) := by
  rw [← diagProj_add_diagProj_not
    (fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) =>
      classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ]
  rw [map_add, map_add, classicalLift_diagProj_zero, classicalLift_diagProj_ne,
    forQuery_diagProj_ne,
    map_add, map_add, forQuery_diagProj_zero, classicalLift_diagProj_zero, forQuery_diagProj_ne,
    classicalLift_diagProj_ne]

/-- `cpO^{for}_{lab}` is the forward-label query after the classical part. -/
theorem ordFor_apply (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ordFor n ℓ W ψ = onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2)
      (Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ)))) ψ) :=
  rfl

/-- The ordinary forward-label call is an involution. -/
theorem ordFor_ordFor (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ordFor n ℓ W (ordFor n ℓ W ψ) = ψ := by
  rw [ordFor_apply, ordFor_apply, ← forQuery_classicalLift_comm,
    CompressedQuery.linearLift_involutive _ classicalPerm_prodCongr_involutive,
    onSomeAnswer_onSomeAnswer (cpQueryC_cpQueryC _ _)]

/-- The ordinary forward-label call is self-adjoint. -/
theorem isSelfAdjoint_ordFor : IsSelfAdjoint (ordFor n ℓ W) := by
  have hS := isSelfAdjoint_onSomeAnswer (n := n) (W := W) (R := DbReg (regSize n ℓ))
    (isSelfAdjoint_cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      fun a => instrFor (ℓ := ℓ) a.1 a.2.2)
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold ordFor
  rw [ContinuousLinearMap.adjoint_comp, hS.adjoint_eq, isSelfAdjoint_classicalLift.adjoint_eq]
  ext1 ψ
  exact (forQuery_classicalLift_comm ψ).symm

/-- The ordinary forward-label call preserves norms. -/
theorem norm_ordFor (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖ordFor n ℓ W ψ‖ = ‖ψ‖ :=
  norm_map_of_isSelfAdjoint_involutive _ isSelfAdjoint_ordFor ordFor_ordFor ψ

/-- `Δ_b` is self-adjoint: the calls are, and both terms are palindromes. -/
theorem isSelfAdjoint_deltaOp (b : EdgeClass ℓ) : IsSelfAdjoint (deltaOp n W b) := by
  have hW : IsSelfAdjoint (workProj n W b) := isSelfAdjoint_diagProj _
  have hA := isSelfAdjoint_ordFor.adjoint_conj (exactEdge n ℓ W)
  have hB := isSelfAdjoint_ordFor.adjoint_conj (ordEdge n ℓ W)
  rw [isSelfAdjoint_exactEdge.adjoint_eq] at hA
  rw [isSelfAdjoint_ordEdge.adjoint_eq] at hB
  have h := (hA.sub hB).adjoint_conj (workProj n W b)
  rwa [hW.adjoint_eq] at h

/-- `T_b` is self-adjoint. -/
theorem isSelfAdjoint_Tdiff (b : EdgeClass ℓ) : IsSelfAdjoint (Tdiff n W b) := by
  have h1 := (isSelfAdjoint_deltaOp (n := n) (W := W) b).adjoint_conj
    ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)))
  rw [isSelfAdjoint_pinvPerm.adjoint_eq] at h1
  have h2 := h1.adjoint_conj (zEmb n W (DbReg (regSize n ℓ)))
  simpa only [Tdiff, ContinuousLinearMap.comp_assoc] using h2

/-- `Π^{src}_b` is idempotent. -/
theorem srcProj_srcProj (b : EdgeClass ℓ) (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    srcProj n W b (srcProj n W b ψ) = srcProj n W b ψ :=
  diagProj_diagProj_self _ _

/-- `T_b = Π^{src}_b T_b Π^{src}_b`. -/
theorem Tdiff_src (b : EdgeClass ℓ) :
    Tdiff n W b = srcProj n W b ∘L Tdiff n W b ∘L srcProj n W b := by
  set P := ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)))
  have hP : IsSelfAdjoint P := isSelfAdjoint_pinvPerm
  have hWPZ : workProj n W b ∘L P ∘L zEmb n W (DbReg (regSize n ℓ)) =
      P ∘L zEmb n W (DbReg (regSize n ℓ)) ∘L srcProj n W b := by
    ext1 ψ
    exact workProj_pinvPerm_zEmb b ψ
  have hZPW : ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) ∘L P ∘L
      workProj n W b = srcProj n W b ∘L
        ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) ∘L P := by
    have hW : IsSelfAdjoint (workProj n W b) := isSelfAdjoint_diagProj _
    have hS : IsSelfAdjoint (srcProj n W b) := isSelfAdjoint_diagProj _
    have h := congrArg ContinuousLinearMap.adjoint hWPZ
    simp only [ContinuousLinearMap.adjoint_comp, hP.adjoint_eq, hW.adjoint_eq, hS.adjoint_eq,
      ContinuousLinearMap.comp_assoc] at h
    exact h
  have key : ∀ ψ, Tdiff n W b ψ = srcProj n W b
      (ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) (P
        ((exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
          ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W)
          (P (zEmb n W (DbReg (regSize n ℓ)) (srcProj n W b ψ)))))) := by
    intro ψ
    have e1 := congrArg (fun T => T ψ) hWPZ
    have e2 := fun φ => congrArg (fun T => T φ) hZPW
    simp only [ContinuousLinearMap.comp_apply] at e1 e2
    simp only [Tdiff, deltaOp, ContinuousLinearMap.comp_apply]
    rw [e1, e2]
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, key, key, srcProj_srcProj,
    srcProj_srcProj]

/-- The projectors `Π^{src}_b` of different classes are orthogonal (so `T_b T_c = 0` for
`b ≠ c`). -/
theorem srcProj_mul_srcProj {b c : EdgeClass ℓ} (h : b ≠ c) :
    srcProj n W b ∘L srcProj n W c = 0 := by
  ext ψ p
  simp only [ContinuousLinearMap.comp_apply, srcProj, diagProj_apply,
    zero_apply, PiLp.zero_apply]
  split_ifs with hb hc
  · exfalso
    obtain ⟨_, l, α, hq, _, v, hv, inv, x, he⟩ := hb
    obtain ⟨_, l', α', hq', _, v', hv', inv', x', he'⟩ := hc
    rw [hq] at hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ hq')
    rw [hv] at hv'
    cases Option.some_injective _ hv'
    rw [he] at he'
    exact h (Option.some_injective _ (congrArg Sigma.fst (Option.some_injective _ he')))
  · rfl
  · rfl

omit [Fintype W] [DecidableEq W] in
/-- The test of `Π^{work}_b` on the algorithm register and `Z_v`. -/
def workSec (b : EdgeClass ℓ) (a : QB n W × ZWord n) : Prop :=
  a.1.2.1.isSome ∧ ∃ l α, queryOf a.1 = some (l, α) ∧ l ≠ 0 ∧
    ∃ v, decV l a.2 = some v ∧ ∃ inv x, edgeInstr v α = some ⟨some b, inv, x⟩

omit [Fintype W] [DecidableEq W] in
/-- How a call moves a basis state: it keeps the blankness of the answer, the query and `Z_v`,
and changes the total number of records by at most one. -/
def CallRel (p p' : (QB n W × ZReg n) × DbReg (regSize n ℓ)) : Prop :=
  p'.1.1.2.1.isSome = p.1.1.2.1.isSome ∧ queryOf p'.1.1 = queryOf p.1.1 ∧ p'.1.2.1 = p.1.2.1 ∧
    totalSize p.2 ≤ totalSize p'.2 + 1 ∧ totalSize p'.2 ≤ totalSize p.2 + 1

omit [Fintype W] [DecidableEq W] in
private theorem callRel_refl (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) : CallRel p p :=
  ⟨rfl, rfl, rfl, Nat.le_succ _, Nat.le_succ _⟩

/-- A query instruction changes the total number of records by at most one. -/
theorem totalSize_near {i : Instr (regSize n ℓ)} {D D' : DbReg (regSize n ℓ)}
    (h : Near (regSize n ℓ) i D D') :
    totalSize D ≤ totalSize D' + 1 ∧ totalSize D' ≤ totalSize D + 1 := by
  rcases i with _ | ⟨j, inv, x⟩
  · change D' = D at h
    subst h
    omega
  · obtain ⟨hrest, h1, h2⟩ := h
    have hs : ∀ E : DbReg (regSize n ℓ), totalSize E =
        (E j).size + ∑ k ∈ Finset.univ.erase j, (E k).size := fun E =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hr : ∑ k ∈ Finset.univ.erase j, (D' k).size = ∑ k ∈ Finset.univ.erase j, (D k).size :=
      Finset.sum_congr rfl fun k hk => by rw [hrest k (Finset.ne_of_mem_erase hk)]
    rw [hs D, hs D', hr]
    omega

/-- A basis vector lives in its workspace sector and database. -/
private theorem single_supportedOn_sector {A Y R : Type*} [DecidableEq ((A × Y) × R)]
    (q0 : (A × Y) × R) :
    SupportedOn (fun p => p.1.1 = q0.1.1 ∧ p.2 = q0.2) (EuclideanSpace.single q0 (1 : ℂ)) := by
  intro p hp
  have hne : p ≠ q0 := fun h => hp (h ▸ ⟨rfl, rfl⟩)
  simp [hne]

section Single

variable {Aux : Type*} [Fintype Aux] {w : ℕ}

/-- The controlled exact query moves a basis state within its workspace sector, changing the
total number of records by at most one. -/
theorem exactQueryC_single [DecidableEq ((Aux × Bits w) × DbReg (regSize n ℓ))]
    (encode : ∀ j, Encoding (regSize n ℓ j) w)
    (q : Aux → Instr (regSize n ℓ)) (q0 : (Aux × Bits w) × DbReg (regSize n ℓ)) :
    SupportedOn (fun y => y.1.1 = q0.1.1 ∧ totalSize q0.2 ≤ totalSize y.2 + 1 ∧
      totalSize y.2 ≤ totalSize q0.2 + 1) (exactQueryC encode q (EuclideanSpace.single q0 1)) :=
  supportedOn_mono (fun _ hy => ⟨hy.1, totalSize_near hy.2⟩)
    (supportedOn_exactQueryC encode q q0.1.1 q0.2 (single_supportedOn_sector q0))

/-- The controlled ordinary query moves a basis state within its workspace sector, changing
the total number of records by at most one. -/
theorem cpQueryC_single [DecidableEq ((Aux × Bits w) × DbReg (regSize n ℓ))]
    (encode : ∀ j, Encoding (regSize n ℓ j) w)
    (q : Aux → Instr (regSize n ℓ)) (q0 : (Aux × Bits w) × DbReg (regSize n ℓ)) :
    SupportedOn (fun y => y.1.1 = q0.1.1 ∧ totalSize q0.2 ≤ totalSize y.2 + 1 ∧
      totalSize y.2 ≤ totalSize q0.2 + 1) (cpQueryC encode q (EuclideanSpace.single q0 1)) :=
  supportedOn_mono (fun _ hy => ⟨hy.1, totalSize_near hy.2⟩)
    (supportedOn_cpQueryC encode q q0.1.1 q0.2 (single_supportedOn_sector q0))

end Single

omit [DecidableEq W] in
/-- An edge call (transported along `layEdge`) moves basis states along `CallRel`. -/
theorem conjLift_layEdge_single
    (op : EuclideanSpace ℂ (((QB n W × ZWord n) × ZWord n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (((QB n W × ZWord n) × ZWord n) × DbReg (regSize n ℓ)))
    (hop : ∀ q0, SupportedOn (fun y => y.1.1 = q0.1.1 ∧ totalSize q0.2 ≤ totalSize y.2 + 1 ∧
      totalSize y.2 ≤ totalSize q0.2 + 1) (op (EuclideanSpace.single q0 1)))
    (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    SupportedOn (CallRel p) (conjLift layEdge op (EuclideanSpace.single p 1)) := by
  intro y hy
  rw [conjLift_apply, Query.linearLift_single]
  apply hop
  rintro ⟨h1, h2⟩
  have h1' : (y.1.1, y.1.2.1) = (p.1.1, p.1.2.1) := h1
  have e1 : y.1.1 = p.1.1 := (Prod.mk.inj h1').1
  have e2 : y.1.2.1 = p.1.2.1 := (Prod.mk.inj h1').2
  exact hy ⟨by rw [e1], by rw [e1], e2, h2⟩

omit [DecidableEq W] in
/-- The exact edge call moves basis states along `CallRel`. -/
theorem exactEdge_single (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    SupportedOn (CallRel p) (exactEdge n ℓ W (EuclideanSpace.single p 1)) :=
  conjLift_layEdge_single _ (exactQueryC_single _ _) p

omit [DecidableEq W] in
/-- The ordinary edge call moves basis states along `CallRel`. -/
theorem ordEdge_single (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    SupportedOn (CallRel p) (ordEdge n ℓ W (EuclideanSpace.single p 1)) :=
  conjLift_layEdge_single _ (cpQueryC_single _ _) p

omit [DecidableEq W] in
/-- The forward-label query moves basis states along `CallRel`. -/
theorem forQuery_single (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    SupportedOn (CallRel p) (onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W)
      (yEnc n ℓ) fun a => instrFor a.1 a.2.2) (EuclideanSpace.single p 1)) := by
  obtain ⟨⟨⟨i, a, u⟩, z⟩, D⟩ := p
  rcases a with _ | a
  · have h1 : someRestr (EuclideanSpace.single ((((i, none, u), z), D) :
        (QB n W × ZReg n) × DbReg (regSize n ℓ)) (1 : ℂ)) = 0 := by
      ext q
      have hne : someEmb q ≠ (((i, none, u), z), D) := fun h => by
        simp [someEmb] at h
      simp [someRestr_apply, hne]
    intro y hy
    have hne : y ≠ (((i, none, u), z), D) := fun h => hy (h ▸ callRel_refl _)
    rw [onSomeAnswer_apply, h1, map_zero, map_zero, zero_add, diagProj_apply]
    split_ifs
    · simp [hne]
    · rfl
  · set q0 : (ForAux n W × Word n) × DbReg (regSize n ℓ) := (((i, u, z), a), D)
    have h1 : someRestr (EuclideanSpace.single (someEmb q0) (1 : ℂ)) =
        EuclideanSpace.single q0 1 := by
      ext q
      rw [someRestr_apply]
      by_cases hq : q = q0
      · subst hq
        simp
      · have hne : someEmb q ≠ someEmb q0 := someEmb_injective.ne hq
        simp [hq, hne]
    have h2 : diagProj (fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) => p.1.1.2.1 = none)
        (EuclideanSpace.single (someEmb q0) (1 : ℂ)) = 0 := by
      ext p
      rw [diagProj_apply]
      split_ifs with hp
      · have hne : p ≠ someEmb q0 := fun h => by
          rw [h] at hp
          simp [someEmb] at hp
        simp [hne]
      · rfl
    change SupportedOn (CallRel (someEmb q0))
      (onSomeAnswer _ (EuclideanSpace.single (someEmb q0) 1))
    rw [onSomeAnswer_apply, h1, h2, add_zero]
    intro y hy
    rcases hya : y.1.1.2.1 with _ | b
    · exact someExt_apply_of_none _ hya
    · rw [mem_range_someEmb hya, someExt_someEmb]
      apply cpQueryC_single (yEnc n ℓ) (fun a : ForAux n W => instrFor (ℓ := ℓ) a.1 a.2.2) q0
      rintro ⟨e1, e2⟩
      apply hy
      have ei : y.1.1.1 = i := congrArg Prod.fst e1
      have ez : y.1.2 = z := congrArg (fun c => c.2.2) e1
      refine ⟨by simp [hya, someEmb], ?_, by rw [ez]; rfl, e2⟩
      change queryOfIdx y.1.1.1 = queryOfIdx i
      rw [ei]

/-- The ordinary forward-label call moves basis states along `CallRel`. -/
theorem ordFor_single (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    SupportedOn (CallRel p) (ordFor n ℓ W (EuclideanSpace.single p 1)) := by
  rw [ordFor_apply, Query.linearLift_single]
  refine supportedOn_mono (fun y hy => ?_) (forQuery_single _)
  obtain ⟨⟨⟨i, a, u⟩, z⟩, D⟩ := p
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  refine ⟨?_, h2, h3, h4, h5⟩
  rw [h1]
  cases a <;> rfl

omit [Fintype W] [DecidableEq W] in
/-- A call shifts a band of total record numbers by at most one. -/
theorem supportedOn_band_of_callRel [Finite W]
    {T : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hT : ∀ p, SupportedOn (CallRel p) (T (EuclideanSpace.single p 1))) {r k : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => r ≤ totalSize p.2 + k ∧ totalSize p.2 ≤ r + k) ψ) :
    SupportedOn (fun p => r ≤ totalSize p.2 + (k + 1) ∧ totalSize p.2 ≤ r + (k + 1)) (T ψ) :=
  supportedOn_mono (fun _ ⟨_, hx, hxy⟩ => ⟨by have := hxy.2.2.2.1; omega,
    by have := hxy.2.2.2.2; omega⟩) (supportedOn_of_single T hT hψ)

omit [Fintype W] [DecidableEq W] in
/-- A call keeps the work sector `Π^{work}_b` and adds at most one record. -/
theorem supportedOn_work_of_callRel [Finite W]
    {T : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hT : ∀ p, SupportedOn (CallRel p) (T (EuclideanSpace.single p 1))) (b : EdgeClass ℓ)
    {t : ℕ} {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ totalSize p.2 ≤ t + 1) (T ψ) := by
  refine supportedOn_mono (fun y hy => ?_) (supportedOn_of_single T hT hψ)
  obtain ⟨x, ⟨⟨hs, l, α, hq, hl, v, hv, hb⟩, ht⟩, h1, h2, h3, -, h5⟩ := hy
  refine ⟨⟨h1.trans hs, l, α, h2.trans hq, hl, v, ?_, hb⟩, by omega⟩
  change decV l y.1.2.1 = some v
  rw [h3]
  exact hv

omit [DecidableEq W] in
/-- `I_Z` keeps the predicates of the algorithm register and the databases. -/
theorem zEmb_supportedOn {R : Type*} [Fintype R] {Q : QB n W × R → Prop}
    {ψ : EuclideanSpace ℂ (QB n W × R)} (hψ : SupportedOn Q ψ) :
    SupportedOn (fun p => Q (p.1.1, p.2)) (zEmb n W R ψ) := by
  intro p hp
  rw [zEmb_apply]
  split_ifs
  · exact hψ _ hp
  · rfl

omit [DecidableEq W] in
/-- `I_Z†` keeps the predicates of the algorithm register and the databases. -/
theorem zEmb_adjoint_supportedOn {R : Type*} [Fintype R] {Q : QB n W × R → Prop}
    {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)}
    (hφ : SupportedOn (fun p => Q (p.1.1, p.2)) φ) :
    SupportedOn Q (ContinuousLinearMap.adjoint (zEmb n W R) φ) := by
  rintro ⟨x, D⟩ hp
  rw [zEmb_adjoint_apply]
  exact hφ _ hp

/-- `P^{inv}` keeps the predicates of the databases. -/
theorem pinvPerm_supportedOn {Q : DbReg (regSize n ℓ) → Prop}
    {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => Q p.2) φ) :
    SupportedOn (fun p => Q p.2) (Query.linearLift (pinvPerm n ℓ W) φ) :=
  fun _ hp => hφ _ hp

/-- `Π^{work}_b` restricts the support to its sector. -/
theorem workProj_supportedOn (b : EdgeClass ℓ)
    {Q : (QB n W × ZReg n) × DbReg (regSize n ℓ) → Prop}
    {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))} (hφ : SupportedOn Q φ) :
    SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ Q p) (workProj n W b φ) := by
  intro p hp
  rw [workProj, diagProj_apply]
  split_ifs with h
  · exact hφ p fun hq => hp ⟨h, hq⟩
  · rfl

/-- `T_b`, unfolded on a vector. -/
theorem Tdiff_apply (b : EdgeClass ℓ) (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Tdiff n W b ψ = ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ)))
      (Query.linearLift (pinvPerm n ℓ W) (workProj n W b
        (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W (workProj n W b
            (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ))))) -
          ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W (workProj n W b
            (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ)))))))) :=
  rfl

/-- `T_b` changes the number of records by at most `3`. -/
theorem supportedOn_Tdiff (b : EdgeClass ℓ) {r : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 = r) ψ) :
    SupportedOn (fun p => r ≤ totalSize p.2 + 3 ∧ totalSize p.2 ≤ r + 3) (Tdiff n W b ψ) := by
  have h0 : SupportedOn (fun p => r ≤ totalSize p.2 + 0 ∧ totalSize p.2 ≤ r + 0)
      (workProj n W b
        (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ))) := by
    refine supportedOn_mono ?_ (workProj_supportedOn b (pinvPerm_supportedOn
      (Q := fun D => totalSize D = r) (zEmb_supportedOn (Q := fun p => totalSize p.2 = r) hψ)))
    intro p hp
    have := hp.2
    omega
  have hA := supportedOn_band_of_callRel exactEdge_single (supportedOn_band_of_callRel
    ordFor_single (supportedOn_band_of_callRel exactEdge_single h0))
  have hB := supportedOn_band_of_callRel ordEdge_single (supportedOn_band_of_callRel
    ordFor_single (supportedOn_band_of_callRel ordEdge_single h0))
  rw [Tdiff_apply]
  refine zEmb_adjoint_supportedOn (Q := fun p => r ≤ totalSize p.2 + 3 ∧ totalSize p.2 ≤ r + 3)
    (pinvPerm_supportedOn (Q := fun D => r ≤ totalSize D + 3 ∧ totalSize D ≤ r + 3) ?_)
  refine supportedOn_mono ?_ (workProj_supportedOn b (supportedOn_sub hA hB))
  intro p hp
  exact hp.2

section Congr

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {Aux : Type*} [Fintype Aux] {w : ℕ}

/-- The controlled exact query only depends on the instructions of the sectors where the vector
lives. -/
theorem exactQueryC_congr (encode : ∀ j, Encoding (s j) w) {q q' : Aux → Instr s}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => q p.1.1 = q' p.1.1) ψ) :
    exactQueryC encode q ψ = exactQueryC encode q' ψ := by
  ext p
  change exactOpFor s Aux encode (q p.1.1) ψ p = exactOpFor s Aux encode (q' p.1.1) ψ p
  by_cases h : q p.1.1 = q' p.1.1
  · rw [h]
  · have hsec : diagProj (fun y : (Aux × Bits w) × DbReg s => y.1.1 = p.1.1) ψ = 0 := by
      ext y
      rw [diagProj_apply]
      split_ifs with hy
      · exact hψ y fun h' => h (by rw [← hy]; exact h')
      · rfl
    have e : ∀ i, exactOpFor s Aux encode i ψ p = 0 := fun i => by
      have h2 := congrArg (fun v : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) => v p)
        (exactOpFor_diagProj encode i p.1.1 ψ)
      simp only [hsec, map_zero, diagProj_apply, PiLp.zero_apply] at h2
      simpa using h2.symm
    rw [e, e]

/-- The controlled ordinary query only depends on the instructions of the sectors where the
vector lives. -/
theorem cpQueryC_congr (encode : ∀ j, Encoding (s j) w) {q q' : Aux → Instr s}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => q p.1.1 = q' p.1.1) ψ) :
    cpQueryC encode q ψ = cpQueryC encode q' ψ := by
  ext p
  change cpOpFor s Aux encode (q p.1.1) ψ p = cpOpFor s Aux encode (q' p.1.1) ψ p
  by_cases h : q p.1.1 = q' p.1.1
  · rw [h]
  · have hsec : diagProj (fun y : (Aux × Bits w) × DbReg s => y.1.1 = p.1.1) ψ = 0 := by
      ext y
      rw [diagProj_apply]
      split_ifs with hy
      · exact hψ y fun h' => h (by rw [← hy]; exact h')
      · rfl
    have e : ∀ i, cpOpFor s Aux encode i ψ p = 0 := fun i => by
      have h2 := congrArg (fun v : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) => v p)
        (cpOpFor_diagProj encode i p.1.1 ψ)
      simp only [hsec, map_zero, diagProj_apply, PiLp.zero_apply] at h2
      simpa using h2.symm
    rw [e, e]

end Congr

omit [Fintype W] [DecidableEq W] in
/-- The edge instruction restricted to the class `b` (no query in the other sectors). -/
def instrEdgeIn (b : EdgeClass ℓ) (a : QB n W × ZWord n) : Instr (regSize n ℓ) :=
  if ∃ inv x, instrEdge (ℓ := ℓ) a.1 a.2 = some ⟨some b, inv, x⟩ then instrEdge a.1 a.2 else none

omit [Fintype W] [DecidableEq W] in
/-- On the work sector of class `b`, the edge call queries class `b`. -/
theorem instrEdge_of_workSec {b : EdgeClass ℓ} {a : QB n W × ZWord n} (h : workSec b a) :
    ∃ inv x, instrEdge (ℓ := ℓ) a.1 a.2 = some ⟨some b, inv, x⟩ := by
  obtain ⟨hs, l, α, hq, -, v, hv, inv, x, he⟩ := h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨inv, x, ?_⟩
  unfold instrEdge
  rw [hu, hq]
  simp only [hv, he]

omit [Fintype W] [DecidableEq W] in
/-- On the work sector of class `b`, the restricted edge instruction is the edge instruction. -/
theorem instrEdgeIn_of_workSec {b : EdgeClass ℓ} {a : QB n W × ZWord n} (h : workSec b a) :
    instrEdgeIn b a = instrEdge a.1 a.2 := by
  simp only [instrEdgeIn, instrEdge_of_workSec h, ite_true]

omit [Fintype W] [DecidableEq W] in
/-- The restricted edge instruction only queries the register of class `b`. -/
theorem regSize_le_of_instrEdgeIn {b : EdgeClass ℓ} (a : QB n W × ZWord n) (j : Reg ℓ)
    (inv : Bool) (x : Fin (regSize n ℓ j)) (h : instrEdgeIn b a = some ⟨j, inv, x⟩) :
    regSize n ℓ (some b) ≤ regSize n ℓ j := by
  unfold instrEdgeIn at h
  split_ifs at h with hc
  obtain ⟨inv', x', he⟩ := hc
  rw [he] at h
  have hj : some b = j := congrArg Sigma.fst (Option.some_injective _ h)
  subst hj
  exact le_rfl

omit [DecidableEq W] in
/-- **The edge calls on the work sector of class `b`**: there the edge instruction queries class
`b`, so P4's estimate ([WT26, Lemma 2.8, (15)]) gives `‖(cpÔ_{edge} − cpO_{edge}) χ‖ ≤
(8/√|E_b|) ‖χ‖` on states with at most `t` records, `4(t + 2) ≤ |E_b|`. -/
theorem norm_exactEdge_sub_ordEdge_le (b : EdgeClass ℓ) {t : ℕ}
    (ht : 4 * (t + 2) ≤ regSize n ℓ (some b))
    {χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hχ : SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ totalSize p.2 ≤ t) χ) :
    ‖exactEdge n ℓ W χ - ordEdge n ℓ W χ‖ ≤ 8 / Real.sqrt (regSize n ℓ (some b)) * ‖χ‖ := by
  set L := Query.linearLift
    ((layEdge (n := n) (W := W)).prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
  have hL : SupportedOn (fun y => workSec b y.1.1 ∧ totalSize y.2 ≤ t) (L χ) :=
    fun y hy => hχ _ hy
  have hq : SupportedOn (fun y => (fun a : QB n W × ZWord n => instrEdge (ℓ := ℓ) a.1 a.2) y.1.1 =
      instrEdgeIn b y.1.1) (L χ) := by
    refine supportedOn_mono ?_ hL
    intro y hy
    exact (instrEdgeIn_of_workSec hy.1).symm
  have hsize : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) (L χ) := by
    intro j y hy
    refine hL y fun h => hy ?_
    change (y.2 j).size ≤ t
    exact (Finset.single_le_sum (f := fun k => (y.2 k).size) (fun k _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans h.2
  have e1 : exactEdge n ℓ W χ = L.symm (exactQueryC (zEnc n ℓ) (instrEdgeIn b) (L χ)) := by
    rw [exactEdge, conjLift_apply, exactQueryC_congr _ hq]
  have e2 : ordEdge n ℓ W χ = L.symm (cpQueryC (zEnc n ℓ) (instrEdgeIn b) (L χ)) := by
    rw [ordEdge, conjLift_apply, cpQueryC_congr _ hq]
  rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map, ← L.norm_map χ]
  exact norm_exactQueryC_sub_le (zEnc n ℓ) (instrEdgeIn b) _ t ht regSize_le_of_instrEdgeIn hsize

/-- **[WT26, Lemma 3.8]**, the local terms are small: on states with at most `r` records and
`4(r + 4) ≤ |E_b|`, `‖T_b ψ‖ ≤ (16/√|E_b|) ‖ψ‖`. -/
theorem norm_Tdiff_le (b : EdgeClass ℓ) {r : ℕ} (hr : 4 * (r + 4) ≤ regSize n ℓ (some b))
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ r) ψ) :
    ‖Tdiff n W b ψ‖ ≤ 16 / Real.sqrt (regSize n ℓ (some b)) * ‖ψ‖ := by
  set c := 8 / Real.sqrt (regSize n ℓ (some b)) with hc
  have hc0 : 0 ≤ c := by positivity
  set φ := workProj n W b
    (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ))
  have hφs : SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ totalSize p.2 ≤ r) φ :=
    workProj_supportedOn b (pinvPerm_supportedOn (Q := fun D => totalSize D ≤ r)
      (zEmb_supportedOn (Q := fun p => totalSize p.2 ≤ r) hψ))
  have hφn : ‖φ‖ ≤ ‖ψ‖ := by
    refine (norm_diagProj_apply_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_zEmb]
  have hFE : SupportedOn (fun p => workSec b (p.1.1, p.1.2.1) ∧ totalSize p.2 ≤ r + 1 + 1)
      (ordFor n ℓ W (exactEdge n ℓ W φ)) :=
    supportedOn_work_of_callRel ordFor_single b (supportedOn_work_of_callRel exactEdge_single b hφs)
  have h1 := norm_exactEdge_sub_ordEdge_le b (by omega) hFE
  have h2 := norm_exactEdge_sub_ordEdge_le b (by omega) hφs
  have hFEn : ‖ordFor n ℓ W (exactEdge n ℓ W φ)‖ ≤ ‖φ‖ := by
    rw [norm_ordFor]
    exact norm_exactEdge_le φ
  have hsplit : exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
      ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ)) =
      (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
        ordEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))) +
      ordEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ - ordEdge n ℓ W φ)) := by
    rw [map_sub, map_sub]
    abel
  have hX : ‖exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
      ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ))‖ ≤ 2 * c * ‖φ‖ := by
    rw [hsplit]
    calc _ ≤ ‖exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
            ordEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ +
          ‖ordEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ - ordEdge n ℓ W φ))‖ :=
          norm_add_le _ _
      _ = ‖exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
            ordEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ +
          ‖exactEdge n ℓ W φ - ordEdge n ℓ W φ‖ := by rw [norm_ordEdge, norm_ordFor]
      _ ≤ c * ‖ordFor n ℓ W (exactEdge n ℓ W φ)‖ + c * ‖φ‖ := add_le_add h1 h2
      _ ≤ c * ‖φ‖ + c * ‖φ‖ := by gcongr
      _ = 2 * c * ‖φ‖ := by ring
  have hT : ‖Tdiff n W b ψ‖ ≤ ‖exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
      ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ))‖ := by
    rw [Tdiff_apply]
    refine (norm_zEmb_adjoint_le _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact norm_diagProj_apply_le _ _
  calc ‖Tdiff n W b ψ‖ ≤ 2 * c * ‖φ‖ := hT.trans hX
    _ ≤ 2 * c * ‖ψ‖ := by gcongr
    _ = 16 / Real.sqrt (regSize n ℓ (some b)) * ‖ψ‖ := by
        rw [hc]
        ring

/-- The slice at a fixed value `z` of the intermediate register. -/
def zSlice {R : Type*} [Fintype R] (z : ZReg n) :
    EuclideanSpace ℂ ((QB n W × ZReg n) × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => ψ ((p.1, z), p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **An operator lifted to act trivially on `Z`**: `T` applied to each slice of a fixed `z`. -/
def zLift {R : Type*} [Fintype R]
    (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R)) :
    EuclideanSpace ℂ ((QB n W × ZReg n) × R) →L[ℂ] EuclideanSpace ℂ ((QB n W × ZReg n) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => T (zSlice p.1.2 ψ) (p.1.1, p.2)
      map_add' := fun ψ φ => by
        ext p
        simp
      map_smul' := fun c ψ => by
        ext p
        simp }

section CtlComp

variable {κ : Type*} [DecidableEq κ] {s : κ → ℕ}

/-- A database or its inverse, by a direction bit. -/
def dbFlip {N : ℕ} (inv : Bool) (I : Database N) : Database N := if inv then I.inverse else I

@[simp] theorem dbFlip_dbFlip {N : ℕ} (inv : Bool) (I : Database N) :
    dbFlip inv (dbFlip inv I) = I := by
  cases inv <;> simp [dbFlip]

/-- The databases on the line of an instruction through `D`: `D` itself for `none`; those
agreeing with `D` off the selected register otherwise. -/
def OnLine : Instr s → DbReg s → DbReg s → Prop
  | none, D, E => E = D
  | some ⟨j, _, _⟩, D, E => ∀ k, k ≠ j → E k = D k

theorem onLine_update {j : κ} {inv : Bool} {x : Fin (s j)} (D : DbReg s) (I : Database (s j)) :
    OnLine (some ⟨j, inv, x⟩) D (Function.update D j I) :=
  fun _ hk => Function.update_of_ne hk _ _

/-- The coordinate of the register compression selected by an instruction, on a function of the
databases: the identity for `none`; for `⟨j, inv, x⟩`, Kim's `pC_x` on register `j` (read
through the flip of register `j` when `inv`). -/
def ctlCoord (i : Instr s) (f : DbReg s → ℂ) (D : DbReg s) : ℂ :=
  match i with
  | none => f D
  | some ⟨j, inv, x⟩ => Compression.pC x (WithLp.toLp 2 fun I =>
      f (Function.update D j (dbFlip inv I))) (dbFlip inv (D j))

theorem ctlCoord_add (i : Instr s) (f g : DbReg s → ℂ) (D : DbReg s) :
    ctlCoord i (fun E => f E + g E) D = ctlCoord i f D + ctlCoord i g D := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · simp only [ctlCoord]
    rw [show (WithLp.toLp 2 fun I => f (Function.update D j (dbFlip inv I)) +
        g (Function.update D j (dbFlip inv I))) =
      WithLp.toLp 2 (fun I => f (Function.update D j (dbFlip inv I))) +
        WithLp.toLp 2 (fun I => g (Function.update D j (dbFlip inv I))) from rfl, map_add]
    rfl

theorem ctlCoord_smul (i : Instr s) (a : ℂ) (f : DbReg s → ℂ) (D : DbReg s) :
    ctlCoord i (fun E => a * f E) D = a * ctlCoord i f D := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · simp only [ctlCoord]
    rw [show (WithLp.toLp 2 fun I => a * f (Function.update D j (dbFlip inv I))) =
      a • WithLp.toLp 2 (fun I => f (Function.update D j (dbFlip inv I))) from rfl, map_smul]
    rfl

/-- `ctlCoord` reads `f` only on the line of the instruction. -/
theorem ctlCoord_congr (i : Instr s) {f g : DbReg s → ℂ} (D : DbReg s)
    (h : ∀ E, OnLine i D E → f E = g E) : ctlCoord i f D = ctlCoord i g D := by
  rcases i with _ | ⟨j, inv, x⟩
  · exact h D rfl
  · simp only [ctlCoord]
    rw [show (fun I => f (Function.update D j (dbFlip inv I))) =
      fun I => g (Function.update D j (dbFlip inv I)) from
        funext fun I => h _ (onLine_update D _)]

theorem ctlCoord_zero (i : Instr s) (D : DbReg s) : ctlCoord i (fun _ => 0) D = 0 := by
  have h := ctlCoord_smul i 0 (fun _ => 0) D
  simpa using h

/-- `ctlCoord` is an involution. -/
theorem ctlCoord_ctlCoord (i : Instr s) (f : DbReg s → ℂ) (D : DbReg s) :
    ctlCoord i (fun E => ctlCoord i f E) D = f D := by
  rcases i with _ | ⟨j, inv, x⟩
  · rfl
  · simp only [ctlCoord, Function.update_self, Function.update_idem, dbFlip_dbFlip,
      WithLp.toLp_ofLp, Compression.pC_involutive, PiLp.toLp_apply, Function.update_eq_self]

/-- A linear isometry of finite coordinate spaces in matrix form. -/
private theorem apply_eq_sum_single {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (T : EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) (φ : EuclideanSpace ℂ X) (y : Y) :
    T φ y = ∑ x, φ x * T (EuclideanSpace.single x 1) y := by
  have hφ : φ = ∑ x, φ x • EuclideanSpace.single x (1 : ℂ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hφ]
  simp [map_sum, map_smul]

/-- Kim's compressions of two different registers commute (Fubini for the matrix entries). -/
theorem pC_pC_comm {N₁ N₂ : ℕ} (x₁ : Fin N₁) (x₂ : Fin N₂) (g : Database N₁ → Database N₂ → ℂ)
    (K₁ : Database N₁) (K₂ : Database N₂) :
    Compression.pC x₁ (WithLp.toLp 2 fun I => Compression.pC x₂ (WithLp.toLp 2 fun I' => g I I') K₂)
        K₁ =
      Compression.pC x₂ (WithLp.toLp 2 fun I' => Compression.pC x₁ (WithLp.toLp 2 fun I => g I I')
        K₁) K₂ := by
  have h₁ : ∀ I, Compression.pC x₂ (WithLp.toLp 2 fun I' => g I I') K₂ =
      ∑ I', g I I' * Compression.pC x₂ (EuclideanSpace.single I' 1) K₂ := fun I => by
    rw [apply_eq_sum_single]
  have h₂ : ∀ I', Compression.pC x₁ (WithLp.toLp 2 fun I => g I I') K₁ =
      ∑ I, g I I' * Compression.pC x₁ (EuclideanSpace.single I 1) K₁ := fun I' => by
    rw [apply_eq_sum_single]
  conv_lhs => rw [apply_eq_sum_single (Compression.pC x₁)]
  conv_rhs => rw [apply_eq_sum_single (Compression.pC x₂)]
  simp only [h₁, h₂, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
  ring

/-- Compressions selected on different registers commute. -/
theorem ctlCoord_comm (i₁ i₂ : Instr s)
    (h : ∀ j₁ inv₁ x₁ j₂ inv₂ x₂, i₁ = some ⟨j₁, inv₁, x₁⟩ → i₂ = some ⟨j₂, inv₂, x₂⟩ → j₁ ≠ j₂)
    (f : DbReg s → ℂ) (D : DbReg s) :
    ctlCoord i₁ (fun E => ctlCoord i₂ f E) D = ctlCoord i₂ (fun E => ctlCoord i₁ f E) D := by
  rcases i₁ with _ | ⟨j₁, inv₁, x₁⟩
  · rfl
  rcases i₂ with _ | ⟨j₂, inv₂, x₂⟩
  · rfl
  have hj : j₁ ≠ j₂ := h _ _ _ _ _ _ rfl rfl
  simp only [ctlCoord, Function.update_of_ne hj, Function.update_of_ne hj.symm]
  simp_rw [Function.update_comm hj]
  exact pC_pC_comm x₁ x₂ (fun I I' => f (Function.update (Function.update D j₂ (dbFlip inv₂ I'))
    j₁ (dbFlip inv₁ I))) _ _

/-- The forward compression at `x` of register `j` preserves the vanishing outside a predicate
that is insensitive to the record of register `j` at `x` (Kim's compression acts within the
fibres of `I ↦ I.erase x`). -/
theorem ctlCoord_erase (j : κ) (x : Fin (s j)) (Q : DbReg s → Prop)
    (hQ : ∀ E I, I.erase x = (E j).erase x → (Q (Function.update E j I) ↔ Q E))
    (f : DbReg s → ℂ) (D : DbReg s) (hD : ¬ Q D) (hf : ∀ E, ¬ Q E → f E = 0) :
    ctlCoord (some ⟨j, false, x⟩) f D = 0 := by
  simp only [ctlCoord, dbFlip, Bool.false_eq_true, ↓reduceIte]
  refine supportedOn_pC_erase x (fun E' => Q (Function.update D j E'))
    (φ := WithLp.toLp 2 fun I => f (Function.update D j I)) ?_ (D j) ?_
  · intro I hI
    refine hf _ fun hQI => hI ?_
    have h := hQ (Function.update D j (I.erase x)) I (by simp)
    rw [Function.update_idem] at h
    exact h.mp hQI
  · intro hQD
    exact hD ((hQ D ((D j).erase x) (by simp)).mp hQD)

variable [Fintype κ] (X : Type*) [Fintype X]

/-- **The controlled register compression**: in the workspace sector `w`, the compression of the
register selected by the instruction `c w` (forward, or conjugated by the flip of that register
in the inverse direction); the identity for `c w = none`. -/
def ctlComp (c : X → Instr s) :
    EuclideanSpace ℂ (X × DbReg s) →L[ℂ] EuclideanSpace ℂ (X × DbReg s) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => ctlCoord (c p.1) (fun D => ψ (p.1, D)) p.2
      map_add' := fun ψ φ => by
        ext p
        exact ctlCoord_add (c p.1) (fun D => ψ (p.1, D)) (fun D => φ (p.1, D)) p.2
      map_smul' := fun a ψ => by
        ext p
        exact ctlCoord_smul (c p.1) a (fun D => ψ (p.1, D)) p.2 }

variable {X}

theorem ctlComp_apply (c : X → Instr s) (ψ : EuclideanSpace ℂ (X × DbReg s)) (p : X × DbReg s) :
    ctlComp X c ψ p = ctlCoord (c p.1) (fun D => ψ (p.1, D)) p.2 := rfl

theorem ctlComp_ctlComp (c : X → Instr s) (ψ : EuclideanSpace ℂ (X × DbReg s)) :
    ctlComp X c (ctlComp X c ψ) = ψ := by
  ext p
  exact ctlCoord_ctlCoord (c p.1) (fun D => ψ (p.1, D)) p.2

theorem ctlComp_none (ψ : EuclideanSpace ℂ (X × DbReg s)) :
    ctlComp X (fun _ => (none : Instr s)) ψ = ψ := rfl

/-- On a vector supported where two controls agree, the controlled compressions agree. -/
theorem ctlComp_congr {c₁ c₂ : X → Instr s} {ψ : EuclideanSpace ℂ (X × DbReg s)}
    (h : SupportedOn (fun p => c₁ p.1 = c₂ p.1) ψ) : ctlComp X c₁ ψ = ctlComp X c₂ ψ := by
  ext ⟨w, D⟩
  rw [ctlComp_apply, ctlComp_apply]
  by_cases hw : c₁ w = c₂ w
  · rw [hw]
  · have h0 : (fun E => ψ (w, E)) = fun _ => 0 := funext fun E => h (w, E) hw
    rw [h0, ctlCoord_zero, ctlCoord_zero]

/-- Controlled compressions of different registers commute. -/
theorem ctlComp_comm (c₁ c₂ : X → Instr s)
    (h : ∀ w j₁ inv₁ x₁ j₂ inv₂ x₂, c₁ w = some ⟨j₁, inv₁, x₁⟩ → c₂ w = some ⟨j₂, inv₂, x₂⟩ →
      j₁ ≠ j₂) (ψ : EuclideanSpace ℂ (X × DbReg s)) :
    ctlComp X c₁ (ctlComp X c₂ ψ) = ctlComp X c₂ (ctlComp X c₁ ψ) := by
  ext p
  exact ctlCoord_comm (c₁ p.1) (c₂ p.1) (h p.1) (fun D => ψ (p.1, D)) p.2

/-- A controlled compression commutes with a basis permutation of the workspace that keeps the
control and reads no register on the line of the compression. -/
theorem ctlComp_linearLift (c : X → Instr s) (g : Equiv.Perm (X × DbReg s))
    (h : X → DbReg s → X) (hg : ∀ w D, g.symm (w, D) = (h w D, D))
    (hc : ∀ w D, c (h w D) = c w) (hh : ∀ w D E, OnLine (c w) D E → h w E = h w D)
    (ψ : EuclideanSpace ℂ (X × DbReg s)) :
    ctlComp X c (Query.linearLift g ψ) = Query.linearLift g (ctlComp X c ψ) := by
  ext ⟨w, D⟩
  rw [linearLift_apply_symm, hg, ctlComp_apply, ctlComp_apply, hc]
  refine ctlCoord_congr (c w) D fun E hE => ?_
  rw [linearLift_apply_symm, hg, hh w D E hE]

/-- A controlled compression keeps the support on a predicate constant on its lines. -/
theorem ctlComp_supportedOn (c : X → Instr s) (Q : X × DbReg s → Prop)
    (hQ : ∀ w D E, OnLine (c w) D E → (Q (w, E) ↔ Q (w, D)))
    {ψ : EuclideanSpace ℂ (X × DbReg s)} (hψ : SupportedOn Q ψ) :
    SupportedOn Q (ctlComp X c ψ) := by
  rintro ⟨w, D⟩ hn
  rw [ctlComp_apply, ctlCoord_congr (c w) D (g := fun _ => 0)
    (fun E hE => hψ _ fun hq => hn ((hQ w D E hE).mp hq)), ctlCoord_zero]

/-- A forward compression keeps the support on a predicate insensitive to its record. -/
theorem ctlComp_supportedOn_erase (j : κ) (x : Fin (s j)) (Q : X × DbReg s → Prop)
    (hQ : ∀ w E I, I.erase x = (E j).erase x → (Q (w, Function.update E j I) ↔ Q (w, E)))
    {ψ : EuclideanSpace ℂ (X × DbReg s)} (hψ : SupportedOn Q ψ) :
    SupportedOn Q (ctlComp X (fun _ => some ⟨j, false, x⟩) ψ) := by
  rintro ⟨w, D⟩ hn
  rw [ctlComp_apply]
  exact ctlCoord_erase j x (fun E => Q (w, E)) (hQ w) _ D hn fun E hE => hψ (w, E) hE

end CtlComp

section Library

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ}

/-- The word looked up by an instruction: the encoding of the selected database value (in the
selected direction), and the zero word for `none` or an undefined value. -/
def lookupWord {w : ℕ} (encode : ∀ j, Encoding (s j) w) : Instr s → DbReg s → Bits w
  | none, _ => fun _ => false
  | some ⟨j, inv, x⟩, D => ordinaryAnswer (encode j) (dbFlip inv (D j)) x

omit [Fintype κ] in
private theorem piSplitAt_symm_eq_update (j : κ) (I : Database (s j)) (D : DbReg s) :
    (Equiv.piSplitAt j fun i => Database (s i)).symm (I, fun i => D i) =
      Function.update D j I := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [piSplitAt_symm_apply_self, Function.update_self]
  · rw [piSplitAt_symm_apply_ne hk, Function.update_of_ne hk]

omit [Fintype κ] in
private theorem splitD_symm_apply {w : ℕ} (Aux : Type*) (j : κ) (a : Aux) (z : Bits w)
    (I : Database (s j)) (D : DbReg s) :
    (splitD s Aux j).symm (((a, fun i => D i), z), I) = ((a, z), Function.update D j I) := by
  rw [← piSplitAt_symm_eq_update]
  rfl

/-- **The ordinary compressed query in coordinates**: `pC · P · pC` on the selected register. -/
theorem cpOpFor_apply {w : ℕ} (Aux : Type*) [Fintype Aux] (encode : ∀ j, Encoding (s j) w)
    (t : Instr s) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) (a : Aux) (z : Bits w)
    (D : DbReg s) :
    cpOpFor s Aux encode t ψ ((a, z), D) =
      ctlCoord t (fun E => ctlCoord t (fun E' => ψ ((a, xor z (lookupWord encode t E)), E')) E)
        D := by
  rcases t with _ | ⟨j, inv, x⟩
  · simp [cpOpFor, ctlCoord, lookupWord]
  · change cpQueryAt s Aux j (encode j) inv x ψ ((a, z), D) = _
    rw [cpQueryAt_apply, linearLift_symm_eq]
    change cpQuery _ (encode j) inv x (Query.linearLift (splitD s Aux j) ψ)
      (((a, fun i => D i), z), D j) = _
    cases inv
    · simp [cpQuery, ctlCoord, lookupWord, dbFlip, linearLift_apply_symm, lookupBasis,
        Query.registerBasis, xorPerm, splitD_symm_apply]
    · simp [cpQuery, ctlCoord, lookupWord, dbFlip, linearLift_apply_symm, lookupBasis,
        Query.registerBasis, xorPerm, splitD_symm_apply, CompressedQuery.flip, BasisLookup.flip]

omit [Fintype κ] in
private theorem splitW_symm_apply (X : Type*) (j : κ) (w : X) (I : Database (s j)) (D : DbReg s) :
    (splitW s X j).symm ((w, fun i => D i), I) = (w, Function.update D j I) := by
  rw [← piSplitAt_symm_eq_update]
  rfl

/-- Kim's compression of register `j` in coordinates. -/
theorem compressAt_apply (X : Type*) [Fintype X] (j : κ) (x : Fin (s j))
    (ψ : EuclideanSpace ℂ (X × DbReg s)) (w : X) (D : DbReg s) :
    compressAt s X j x ψ (w, D) =
      Compression.pC x (WithLp.toLp 2 fun I => ψ (w, Function.update D j I)) (D j) := by
  change ((Query.linearLift (splitW s X j)).symm (CompressedQuery.compression (X × RestD s j) x
    (Query.linearLift (splitW s X j) ψ))) (w, D) = _
  rw [linearLift_symm_eq]
  change CompressedQuery.compression (X × RestD s j) x (Query.linearLift (splitW s X j) ψ)
    ((w, fun i => D i), D j) = _
  simp [linearLift_apply_symm, splitW_symm_apply]

end Library

private theorem flipReg_symm_apply (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    (flipReg (n := n) j).symm D = Function.update D j (D j).inverse := rfl

/-- **`compressReg` is a constant controlled compression.** -/
theorem compressReg_eq (X : Type*) [Fintype X] (j : Reg ℓ) (inv : Bool)
    (x : Fin (regSize n ℓ j)) :
    compressReg X j inv x = ctlComp X (fun _ => some ⟨j, inv, x⟩) := by
  ext ψ ⟨w, D⟩
  rw [ctlComp_apply]
  cases inv
  · simp [compressReg, compressAt_apply, ctlCoord, dbFlip]
  · simp [compressReg, compressAt_apply, ctlCoord, dbFlip, linearLift_apply_symm,
      flipReg_symm_apply]

section Generic

variable {B : Type*} [Fintype B]

private theorem sum_diagProj_eq (ψ : EuclideanSpace ℂ B) :
    ∑ b, diagProj (fun c => c = b) ψ = ψ := by
  ext p
  simp [diagProj_apply, WithLp.ofLp_sum]

/-- A basis-controlled operator on a vector whose support selects one operator `T`. -/
theorem basisCtrl_apply_of_supp (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (T : EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B) {ψ : EuclideanSpace ℂ B}
    (h : ∀ b, ψ b ≠ 0 → op b = T) : basisCtrl op ψ = T ψ := by
  unfold basisCtrl
  rw [sum_apply]
  conv_rhs => rw [← sum_diagProj_eq ψ, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases hb : ψ b = 0
  · have h0 : diagProj (fun c => c = b) ψ = 0 := by
      ext c
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with hc
      · rw [hc, hb]
      · rfl
    rw [h0, map_zero, map_zero]
  · rw [h b hb]

/-- A basis-controlled operator agreeing with `T` on every basis line is `T`. -/
theorem basisCtrl_eq (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (T : EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B)
    (h : ∀ b φ, op b (diagProj (fun c => c = b) φ) = T (diagProj (fun c => c = b) φ)) :
    basisCtrl op = T := by
  ext1 ψ
  unfold basisCtrl
  rw [sum_apply]
  conv_rhs => rw [← sum_diagProj_eq ψ, map_sum]
  exact Finset.sum_congr rfl fun b _ => h b ψ

/-- An operator preserving the support on `P` (a basis-controlled one, each operator doing so). -/
theorem basisCtrl_supportedOn (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B))
    (P : B → Prop) (h : ∀ b φ, SupportedOn P φ → SupportedOn P (op b φ))
    {ψ : EuclideanSpace ℂ B} (hψ : SupportedOn P ψ) : SupportedOn P (basisCtrl op ψ) := by
  unfold basisCtrl
  rw [sum_apply]
  refine supportedOn_sum _ _ fun b _ => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine h b _ fun c hc => ?_
  rw [diagProj_apply]
  split_ifs
  · exact hψ c hc
  · rfl

theorem supportedOn_diagProj (P : B → Prop) (ψ : EuclideanSpace ℂ B) :
    SupportedOn P (diagProj P ψ) := by
  intro b hb
  simp [diagProj_apply, hb]

/-- Two operators agree on a vector if they agree on each of its blocks. -/
theorem apply_eq_of_blocks {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {Γ : Type*} [Finite Γ] (A₁ A₂ : EuclideanSpace ℂ B →L[ℂ] V) (β : B → Γ)
    (ψ : EuclideanSpace ℂ B)
    (h : ∀ γ, A₁ (diagProj (fun b => β b = γ) ψ) = A₂ (diagProj (fun b => β b = γ) ψ)) :
    A₁ ψ = A₂ ψ := by
  have := Fintype.ofFinite Γ
  have hψ : ∑ γ, diagProj (fun b => β b = γ) ψ = ψ := by
    ext b
    simp [diagProj_apply, WithLp.ofLp_sum]
  rw [← hψ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun γ _ => h γ

/-- An involutive isometry is self-adjoint. -/
theorem isSelfAdjoint_of_involutive_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (h₁ : ∀ v, T (T v) = v)
    (h₂ : ∀ v, ‖T v‖ = ‖v‖) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let L : E →ₗᵢ[ℂ] E := ⟨T.toLinearMap, h₂⟩
  calc inner ℂ (T x) y = inner ℂ (T x) (T (T y)) := by rw [h₁]
    _ = inner ℂ (L x) (L (T y)) := rfl
    _ = inner ℂ x (T y) := L.inner_map_map x (T y)

end Generic

section ZReg

variable {W : Type} [Fintype W] {R : Type*} [Fintype R]

/-- Writes into `Z` the value `f (x, r)`: `|x, r⟩ ↦ |x, f(x, r), r⟩`. -/
def zWrite (f : QB n W × R → ZReg n) :
    EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ ((QB n W × ZReg n) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun q =>
        if q.1.2 = f (q.1.1, q.2) then φ (q.1.1, q.2) else 0
      map_add' := fun φ χ => by
        ext q
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun a φ => by
        ext q
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem zWrite_apply (f : QB n W × R → ZReg n) (φ : EuclideanSpace ℂ (QB n W × R))
    (q : (QB n W × ZReg n) × R) :
    zWrite f φ q = if q.1.2 = f (q.1.1, q.2) then φ (q.1.1, q.2) else 0 := rfl

theorem zEmb_eq_zWrite : zEmb n W R = zWrite fun _ => zeroZ := rfl

theorem zWrite_congr {f g : QB n W × R → ZReg n} {φ : EuclideanSpace ℂ (QB n W × R)}
    (h : SupportedOn (fun p => f p = g p) φ) : zWrite f φ = zWrite g φ := by
  ext q
  rw [zWrite_apply, zWrite_apply]
  by_cases hq : f (q.1.1, q.2) = g (q.1.1, q.2)
  · rw [hq]
  · rw [h _ hq, ite_self, ite_self]

theorem zWrite_supportedOn (P : QB n W × R → Prop) (f : QB n W × R → ZReg n)
    {φ : EuclideanSpace ℂ (QB n W × R)} (hφ : SupportedOn P φ) :
    SupportedOn (fun q => P (q.1.1, q.2) ∧ q.1.2 = f (q.1.1, q.2)) (zWrite f φ) := by
  intro q hq
  rw [zWrite_apply]
  split_ifs with h
  · exact hφ _ fun hP => hq ⟨hP, h⟩
  · rfl

private theorem sum_ite_zeroZ (g : (QB n W × ZReg n) × R → ℂ) :
    (∑ q : (QB n W × ZReg n) × R, if q.1.2 = zeroZ then g q else 0) =
      ∑ p : QB n W × R, g ((p.1, zeroZ), p.2) := by
  calc (∑ q : (QB n W × ZReg n) × R, if q.1.2 = zeroZ then g q else 0)
      = ∑ a : QB n W × ZReg n, ∑ r : R, if a.2 = zeroZ then g (a, r) else 0 :=
        Fintype.sum_prod_type _
    _ = ∑ x : QB n W, ∑ z : ZReg n, ∑ r : R, if z = zeroZ then g ((x, z), r) else 0 :=
        Fintype.sum_prod_type (fun a : QB n W × ZReg n =>
          ∑ r : R, if a.2 = zeroZ then g (a, r) else 0)
    _ = ∑ x : QB n W, ∑ r : R, ∑ z : ZReg n, if z = zeroZ then g ((x, z), r) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : QB n W, ∑ r : R, g ((x, zeroZ), r) := by
        simp
    _ = ∑ p : QB n W × R, g ((p.1, zeroZ), p.2) :=
        (Fintype.sum_prod_type (fun p : QB n W × R => g ((p.1, zeroZ), p.2))).symm

/-- The adjoint of `I_Z` reads the slice `Z = |0, 0⟩`. -/
theorem adjoint_zEmb : ContinuousLinearMap.adjoint (zEmb n W R) = zSlice zeroZ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  simp only [PiLp.inner_apply]
  change ∑ p : QB n W × R, (inner ℂ (φ ((p.1, zeroZ), p.2) : ℂ) (ψ p : ℂ) : ℂ) =
    ∑ q : (QB n W × ZReg n) × R,
      (inner ℂ (φ q : ℂ) ((if q.1.2 = zeroZ then ψ (q.1.1, q.2) else 0 : ℂ)) : ℂ)
  simp only [apply_ite (inner ℂ _), inner_zero_right]
  rw [sum_ite_zeroZ]

theorem zSlice_zeroZ_zLift
    (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R))
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    zSlice zeroZ (zLift T φ) = T (zSlice zeroZ φ) := rfl

theorem zLift_zEmb (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R))
    (ψ : EuclideanSpace ℂ (QB n W × R)) :
    zLift T (zEmb n W R ψ) = zEmb n W R (T ψ) := by
  ext ⟨⟨x, z⟩, r⟩
  have h : zSlice z (zEmb n W R ψ) = if z = zeroZ then ψ else 0 := by
    ext p
    change (if z = zeroZ then ψ (p.1, p.2) else 0) = _
    by_cases hz : z = zeroZ <;> simp [hz]
  change T (zSlice z (zEmb n W R ψ)) (x, r) = (if z = zeroZ then T ψ (x, r) else 0)
  rw [h]
  by_cases hz : z = zeroZ <;> simp [hz]

theorem zSlice_zeroZ_zEmb (ψ : EuclideanSpace ℂ (QB n W × R)) :
    zSlice zeroZ (zEmb n W R ψ) = ψ := by
  ext p
  change (if zeroZ = (zeroZ : ZReg n) then ψ (p.1, p.2) else 0) = ψ p
  simp

end ZReg

section Recording

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The instruction of `pC^{inv}_{lab}`: the inverse compression of the label register at the
queried label `l ∈ [M]`. -/
def invCtl (x : QB n W) : Instr (regSize n ℓ) :=
  match queryOf x with
  | some (l, _) => (ptOfLabel? l).map fun p => ⟨none, true, p⟩
  | none => none

/-- The instruction of `pC_{edge}` at a basis state. -/
def edgeCtl (p : QB n W × DbReg (regSize n ℓ)) : Instr (regSize n ℓ) :=
  match queryOf p.1 with
  | none => none
  | some (l, α) => (labelInv p.2 l).bind fun v => edgeInstr v α

/-- The instruction of `pC^{for}_{lab}` at a basis state. -/
def forCtl (p : QB n W × DbReg (regSize n ℓ)) : Instr (regSize n ℓ) :=
  match queryOf p.1 with
  | none => none
  | some (l, α) =>
    match sF p.2 l α with
    | none => none
    | some w =>
      if some w = labelInv p.2 l then none else (ptOfLabel? w).map fun q => ⟨none, false, q⟩

/-- A basis-controlled family of constant compressions selected by the workspace alone is the
controlled compression. -/
theorem basisCtrl_ctlComp {X : Type*} [Fintype X] (c : X → Instr (regSize n ℓ)) :
    basisCtrl (fun p : X × DbReg (regSize n ℓ) => ctlComp X (fun _ => c p.1)) = ctlComp X c := by
  apply basisCtrl_eq
  intro b φ
  refine ctlComp_congr fun p hp => ?_
  rw [diagProj_apply]
  split_ifs with h
  · exact absurd (by rw [h]) hp
  · rfl

theorem invLabelComp_eq : invLabelComp n ℓ W = ctlComp (QB n W) (invCtl (ℓ := ℓ)) := by
  rw [← basisCtrl_ctlComp]
  unfold invLabelComp
  congr 1
  funext p
  rcases hq : queryOf p.1 with _ | ⟨l, α⟩
  · simp [hq, invCtl]
    rfl
  · rcases hp : ptOfLabel? l with _ | x
    · simp [hq, hp, invCtl]
      rfl
    · simp [hq, hp, invCtl, compressReg_eq]

theorem edgeComp_eq :
    edgeComp n ℓ W = basisCtrl fun p => ctlComp (QB n W) (fun _ => edgeCtl p) := by
  unfold edgeComp
  congr 1
  funext p
  rcases hq : queryOf p.1 with _ | ⟨l, α⟩
  · simp [hq, edgeCtl]
    rfl
  · rcases hv : labelInv p.2 l with _ | v
    · simp [hq, hv, edgeCtl]
      rfl
    · rcases he : edgeInstr (ℓ := ℓ) v α with _ | ⟨j, inv, x⟩
      · simp [hq, hv, he, edgeCtl]
        rfl
      · simp [hq, hv, he, edgeCtl, compressReg_eq]

theorem forLabelComp_eq :
    forLabelComp n ℓ W = basisCtrl fun p => ctlComp (QB n W) (fun _ => forCtl p) := by
  unfold forLabelComp
  congr 1
  funext p
  rcases hq : queryOf p.1 with _ | ⟨l, α⟩
  · simp [hq, forCtl]
    rfl
  · rcases hs : sF p.2 l α with _ | w
    · simp [hq, hs, forCtl]
      rfl
    · by_cases hw : labelInv p.2 l = some w
      · simp [hq, hs, hw, forCtl]
        rfl
      · have hw' : ¬ some w = labelInv p.2 l := fun h => hw h.symm
        rcases hp : ptOfLabel? w with _ | x
        · simp [hq, hs, hw', hp, forCtl]
          rfl
        · simp [hq, hs, hw', hp, forCtl, compressReg_eq]

omit [DecidableEq W] in
theorem zLift_ctlComp (c : QB n W → Instr (regSize n ℓ)) :
    zLift (ctlComp (QB n W) c) = ctlComp (QB n W × ZReg n) (fun q => c q.1) := by
  ext ψ q
  rfl

end Recording

section Calls

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem conjLift_apply_pair {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R] (e : X ≃ Y)
    (op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R))
    (ψ : EuclideanSpace ℂ (X × R)) (x : X) (r : R) :
    conjLift e op ψ (x, r) = op (Query.linearLift (e.prodCongr (Equiv.refl R)) ψ) (e x, r) := by
  simp only [conjLift, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, linearLift_symm_eq, linearLift_apply_symm,
    Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]

omit [DecidableEq W] in
theorem ordInv_apply (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)))
    (x : QB n W) (zv zf : ZWord n) (D : DbReg (regSize n ℓ)) :
    ordInv n ℓ W ψ ((x, (zv, zf)), D) = ctlCoord (instrInv x) (fun E => ctlCoord (instrInv x)
      (fun E' => ψ ((x, (xor zv (lookupWord (zEnc n ℓ) (instrInv x) E), zf)), E')) E) D := by
  rw [ordInv, conjLift_apply_pair]
  exact cpOpFor_apply _ _ _ _ _ _ _

omit [Fintype W] [DecidableEq W] in
theorem pinvWord_eq (x : QB n W) (D : DbReg (regSize n ℓ)) :
    pinvWord (ℓ := ℓ) x D = lookupWord (zEnc n ℓ) (instrInv x) D := by
  unfold pinvWord lookupWord
  rcases instrInv (ℓ := ℓ) x with _ | ⟨j, inv, p⟩ <;> rfl

private theorem pinvPerm_symm_apply_pair (x : QB n W) (zv zf : ZWord n) (D : DbReg (regSize n ℓ)) :
    (pinvPerm n ℓ W).symm ((x, (zv, zf)), D) = ((x, (xor zv (pinvWord x D), zf)), D) := rfl

omit [Fintype W] [DecidableEq W] in
theorem instrInv_eq_invCtl_or (x : QB n W) :
    instrInv (ℓ := ℓ) x = invCtl x ∨ instrInv (ℓ := ℓ) x = none := by
  rcases x with ⟨i, _ | a, w⟩
  · right
    rfl
  · left
    unfold instrInv invCtl queryOf
    rcases queryOfIdx i with _ | ⟨l, α⟩
    · rfl
    · simp only
      rcases ptOfLabel? l with _ | p <;> rfl

omit [DecidableEq W] in
private theorem onSomeAnswer_apply_none {R : Type*} [Fintype R]
    (op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (i : Option (Query n)) (w : W) (z : ZReg n)
    (r : R) : onSomeAnswer op φ (((i, none, w), z), r) = φ (((i, none, w), z), r) := by
  simp [onSomeAnswer, someExt, diagProj_apply]

omit [DecidableEq W] in
private theorem onSomeAnswer_apply_some {R : Type*} [Fintype R]
    (op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (i : Option (Query n)) (a : Word n) (w : W)
    (z : ZReg n) (r : R) :
    onSomeAnswer op φ (((i, some a, w), z), r) = op (someRestr φ) (((i, w, z), a), r) := by
  simp [onSomeAnswer, someExt, diagProj_apply]

private theorem classicalPerm_symm_apply (i : Option (Query n)) (a : Option (Word n)) (w : W)
    (z : ZReg n) :
    (classicalPerm n ℓ W).symm ((i, a, w), z) =
      ((i, a.map fun b => xor b (classicalWord (ℓ := ℓ) i z), w), z) := by
  rcases a with _ | b <;> rfl

/-- The control of the edge calls: the edge instruction read from the algorithm register and
`Z_v`. -/
def edgeCallCtl (q : QB n W × ZReg n) : Instr (regSize n ℓ) := instrEdge q.1 q.2.1

/-- The control of the forward-label call: its instruction on a nonblank answer. -/
def forCallCtl (q : QB n W × ZReg n) : Instr (regSize n ℓ) :=
  match q.1.2.1 with
  | some _ => instrFor q.1.1 q.2
  | none => none

/-- XOR into the answer register of the algorithm (the blank answer is fixed). -/
def ansXor (x : QB n W) (c : Word n) : QB n W := (x.1, x.2.1.map fun a => xor a c, x.2.2)

omit [Fintype W] [DecidableEq W] in
@[simp] theorem ansXor_fst (x : QB n W) (c : Word n) : (ansXor x c).1 = x.1 := rfl

omit [Fintype W] [DecidableEq W] in
theorem ansXor_ansXor (x : QB n W) (c : Word n) : ansXor (ansXor x c) c = x := by
  rcases x with ⟨i, _ | a, w⟩ <;> simp [ansXor]

/-- The word XORed into the answer by the forward-label call: the lookup of `L(w)` and the
classical part. -/
def forCallWord (i : Option (Query n)) (z : ZReg n) (D : DbReg (regSize n ℓ)) : Word n :=
  xor (lookupWord (yEnc n ℓ) (instrFor i z) D) (classicalWord (ℓ := ℓ) i z)

variable (n ℓ W) in
/-- The lookup of the edge calls (XOR into `Z_f`). -/
def edgeLookupPerm : Equiv.Perm ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  Function.Involutive.toPerm (fun q => ((q.1.1, (q.1.2.1,
      xor q.1.2.2 (lookupWord (zEnc n ℓ) (instrEdge q.1.1 q.1.2.1) q.2))), q.2)) fun q => by
    simp

variable (n ℓ W) in
/-- The lookup and classical part of the forward-label call (XOR into the answer). -/
def forXorPerm : Equiv.Perm ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  Function.Involutive.toPerm (fun q => ((ansXor q.1.1 (forCallWord q.1.1.1 q.1.2 q.2), q.1.2),
      q.2)) fun q => by
    simp [ansXor_ansXor]

omit [Fintype W] [DecidableEq W] in
private theorem edgeLookupPerm_apply (q : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    edgeLookupPerm n ℓ W q = ((q.1.1, (q.1.2.1,
      xor q.1.2.2 (lookupWord (zEnc n ℓ) (instrEdge q.1.1 q.1.2.1) q.2))), q.2) := rfl

omit [Fintype W] [DecidableEq W] in
private theorem edgeLookupPerm_symm_apply (q : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    (edgeLookupPerm n ℓ W).symm q = ((q.1.1, (q.1.2.1,
      xor q.1.2.2 (lookupWord (zEnc n ℓ) (instrEdge q.1.1 q.1.2.1) q.2))), q.2) := rfl

omit [Fintype W] [DecidableEq W] in
private theorem forXorPerm_symm_apply (q : (QB n W × ZReg n) × DbReg (regSize n ℓ)) :
    (forXorPerm n ℓ W).symm q =
      ((ansXor q.1.1 (forCallWord q.1.1.1 q.1.2 q.2), q.1.2), q.2) := rfl

omit [DecidableEq W] in
private theorem someRestr_apply'' {R : Type*} [Fintype R]
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R))
    (q : (ForAux n W × Word n) × R) :
    someRestr φ q = φ (((q.1.1.1, some q.1.2, q.1.1.2.1), q.1.1.2.2), q.2) := rfl

private theorem bitsXor_assoc {w : ℕ} (a b c : Bits w) : xor (xor a b) c = xor a (xor b c) := by
  funext k
  simp [BasisLookup.xor]

omit [DecidableEq W] in
/-- **The edge calls**: `cpO_{edge} = pC' · P_{edge} · pC'`. -/
theorem ordEdge_eq :
    ordEdge n ℓ W = ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) ∘L
      ((Query.linearLift (edgeLookupPerm n ℓ W)).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
      ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) := by
  ext ψ ⟨⟨x, zv, zf⟩, D⟩
  rw [ordEdge, conjLift_apply_pair]
  refine (cpOpFor_apply _ _ _ _ _ _ _).trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ctlComp_apply, linearLift_apply_symm,
    edgeLookupPerm]
  rfl

/-- **The forward-label call**: `cpO^{for}_{lab} = pC'' · X · pC''`, with the lookup and the
classical part in `X`. -/
theorem ordFor_eq :
    ordFor n ℓ W = ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) ∘L
      ((Query.linearLift (forXorPerm n ℓ W)).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
      ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) := by
  ext ψ ⟨⟨⟨i, _ | a, w⟩, z⟩, D⟩
  · rw [ordFor, ContinuousLinearMap.comp_apply, onSomeAnswer_apply_none]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ctlComp_apply, linearLift_apply_symm,
      forXorPerm, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    rfl
  · rw [ordFor, ContinuousLinearMap.comp_apply, onSomeAnswer_apply_some]
    refine (cpOpFor_apply _ _ _ _ _ _ _).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ctlComp_apply, linearLift_apply_symm,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, classicalPerm_symm_apply,
      forXorPerm_symm_apply, someRestr_apply'', ansXor, forCallCtl, Option.map_some, forCallWord,
      bitsXor_assoc, Prod.map, Equiv.refl_symm, Equiv.refl_apply]

end Calls

section Combinatorics

theorem ptOfLabel?_labelOfPt (y : Fin (labelMax n)) : ptOfLabel? (labelOfPt y) = some y :=
  finSuccEquiv_succ y

theorem labelOfPt_of_ptOfLabel? {l : Label n} {p : Fin (labelMax n)}
    (h : ptOfLabel? l = some p) : labelOfPt p = l := by
  unfold ptOfLabel? at h
  unfold labelOfPt
  rw [← finSuccEquiv_symm_some, ← h, Equiv.symm_apply_apply]

theorem eq_zero_of_ptOfLabel?_eq_none {l : Label n} (h : ptOfLabel? l = none) : l = 0 :=
  finSuccEquiv_eq_none.mp h

private theorem sum_testBit_eq_mod (m k : ℕ) :
    ∑ i ∈ Finset.range k, (if m.testBit i then 2 ^ i else 0) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

private theorem bitsVal_natBits_of_lt {w k : ℕ} (hk : k < 2 ^ w) : bitsVal (natBits w k) = k := by
  unfold bitsVal natBits
  rw [Fin.sum_univ_eq_sum_range (fun i => if k.testBit i then 2 ^ i else 0), sum_testBit_eq_mod]
  exact Nat.mod_eq_of_lt hk

private theorem bitsVal_false (w : ℕ) : bitsVal (fun _ : Fin w => false) = 0 := by
  simp [bitsVal]

theorem bitsVal_zEnc (j : Reg ℓ) (y : Fin (regSize n ℓ j)) :
    bitsVal (zEnc n ℓ j y) = y + 1 := by
  have h := regSize_lt (n := n) j
  exact bitsVal_natBits_of_lt (by omega)

theorem decV_false {l : Label n} (hl : l ≠ 0) : decV l (fun _ => false) = none := by
  simp [decV, hl, bitsVal_false]

theorem decF_false (b : EdgeClass ℓ) : decF (n := n) b (fun _ => false) = none := by
  simp [decF, bitsVal_false]

theorem labelWord_zero : labelWord (0 : Label n) = fun _ => false := by
  funext i
  simp [labelWord]

/-- `L(L⁻¹(l)) = l`. -/
theorem labelVal_of_labelInv {D : DbReg (regSize n ℓ)} {l v : Label n}
    (h : labelInv D l = some v) : labelVal D v = some l := by
  unfold labelInv at h
  rcases hp : ptOfLabel? l with _ | p
  · rw [hp] at h
    obtain rfl := Option.some.inj h
    rw [eq_zero_of_ptOfLabel?_eq_none hp]
    simp [labelVal, ptOfLabel?_zero]
  · rw [hp] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    have hy' : (D none).lookup y = some p := (lookup_inverse _ _ _).mp hy
    simp [labelVal, ptOfLabel?_labelOfPt, hy', labelOfPt_of_ptOfLabel? hp]

theorem lookupWord_congr {κ : Type*} {s : κ → ℕ} {w : ℕ}
    (encode : ∀ j, Encoding (s j) w) (t : Instr s) {D E : DbReg s}
    (h : ∀ j inv x, t = some ⟨j, inv, x⟩ → E j = D j) :
    lookupWord encode t E = lookupWord encode t D := by
  rcases t with _ | ⟨j, inv, x⟩
  · rfl
  · simp only [lookupWord, h j inv x rfl]

/-- The partial neighbor map reads its edge values only at the edge of the edge instruction. -/
theorem nbVia_congr_edgeInstr {look look' : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b)))} {v : Label n} {α : Color}
    (h : ∀ b inv e, edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, e⟩ → look b inv e = look' b inv e) :
    nbVia look v α = nbVia look' v α := by
  unfold nbVia
  unfold edgeInstr at h
  rcases hs : labelSV? v with _ | s
  · rfl
  simp only [hs] at h ⊢
  rcases he : edgeAt s α with _ | ⟨t, isHead⟩
  · rfl
  simp only [he] at h ⊢
  rcases hc : edgeClassAt (ℓ := ℓ) t α with _ | b
  · rfl
  simp only [hc] at h ⊢
  by_cases ht : t ∈ edgeSet n ℓ b
  · rw [dite_eq_left ht] at h
    rw [dite_eq_left ht, dite_eq_left ht, h b isHead _ rfl]
  · rw [dite_eq_right ht, dite_eq_right ht]

theorem edgeInstr_reg {v : Label n} {α : Color} {j : Reg ℓ} {inv : Bool}
    {x : Fin (regSize n ℓ j)} (h : edgeInstr (ℓ := ℓ) v α = some ⟨j, inv, x⟩) : j ≠ none := by
  unfold edgeInstr at h
  rcases hs : labelSV? v with _ | s
  · simp [hs] at h
  simp only [hs] at h
  rcases he : edgeAt s α with _ | ⟨t, isHead⟩
  · simp [he] at h
  simp only [he] at h
  rcases hc : edgeClassAt (ℓ := ℓ) t α with _ | b
  · simp [hc] at h
  simp only [hc] at h
  split_ifs at h with ht
  · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
    simp

end Combinatorics

section ZComputation

variable {W : Type}

theorem instrInv_reg {x : QB n W} {j : Reg ℓ} {inv : Bool} {p : Fin (regSize n ℓ j)}
    (h : instrInv x = some ⟨j, inv, p⟩) : j = none := by
  unfold instrInv at h
  rcases x with ⟨i, _ | a, w⟩
  · simp at h
  rcases hq : queryOf (i, some a, w) with _ | ⟨l, α⟩
  · simp [hq] at h
  simp only [hq] at h
  rcases hp : ptOfLabel? l with _ | q
  · simp [hp] at h
  simp only [hp] at h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
  rfl

theorem pinvWord_congr_label (x : QB n W) {D E : DbReg (regSize n ℓ)} (h : E none = D none) :
    pinvWord x E = pinvWord x D := by
  rw [pinvWord_eq, pinvWord_eq]
  refine lookupWord_congr _ _ fun j inv p hj => ?_
  rw [instrInv_reg hj, h]

theorem instrEdge_reg {x : QB n W} {zv : ZWord n} {j : Reg ℓ} {inv : Bool}
    {e : Fin (regSize n ℓ j)} (h : instrEdge x zv = some ⟨j, inv, e⟩) : j ≠ none := by
  unfold instrEdge at h
  rcases x with ⟨i, _ | a, w⟩
  · simp at h
  rcases hq : queryOf (i, some a, w) with _ | ⟨l, α⟩
  · simp [hq] at h
  simp only [hq] at h
  rcases hv : decV l zv with _ | v
  · simp [hv] at h
  simp only [hv] at h
  exact edgeInstr_reg h

theorem instrFor_eq_none_or_label (i : Option (Query n)) (z : ZReg n) :
    instrFor (ℓ := ℓ) i z = none ∨ ∃ p, instrFor (ℓ := ℓ) i z = some ⟨none, false, p⟩ := by
  unfold instrFor
  rcases queryOfIdx i with _ | ⟨l, α⟩
  · exact Or.inl rfl
  simp only
  rcases nbZ (ℓ := ℓ) l α z with _ | ⟨v, w⟩
  · exact Or.inl rfl
  simp only
  split_ifs
  · exact Or.inl rfl
  · rcases ptOfLabel? w with _ | p
    · exact Or.inl rfl
    · exact Or.inr ⟨p, rfl⟩

/-- `Z_v` decodes to `L⁻¹(l)` after the inverse lookup. -/
theorem decV_pinvWord_of_isSome (x : QB n W) (hx : x.2.1.isSome) {l : Label n} {α : Color}
    (hq : queryOf x = some (l, α)) (D : DbReg (regSize n ℓ)) :
    decV l (pinvWord x D) = labelInv D l := by
  rcases x with ⟨i, _ | a, w⟩
  · simp at hx
  rw [pinvWord_eq]
  rcases hp : ptOfLabel? l with _ | p
  · have hl := eq_zero_of_ptOfLabel?_eq_none hp
    subst hl
    simp [decV, labelInv, ptOfLabel?_zero]
  · have hl : l ≠ 0 := by
      rintro rfl
      rw [ptOfLabel?_zero] at hp
      exact Option.some_ne_none p hp.symm
    have hI : instrInv (ℓ := ℓ) (i, some a, w) = some ⟨none, true, p⟩ := by
      unfold instrInv
      simp only [hq, hp]
    rw [hI]
    simp only [lookupWord, dbFlip, ite_true]
    unfold labelInv ordinaryAnswer
    rw [hp]
    rcases hy : (D none).inverse.lookup p with _ | y
    · simp only [hy, Option.map_none]
      exact decV_false hl
    · simp only [hy, Option.map_some]
      exact decV_zEnc hl y

/-- The edge compression's instruction is the edge call's, read from `Z_v` after the inverse
lookup. -/
theorem edgeCtl_eq_instrEdge (x : QB n W) (hx : x.2.1.isSome) (D : DbReg (regSize n ℓ)) :
    edgeCtl (x, D) = instrEdge x (pinvWord x D) := by
  rcases x with ⟨i, _ | a, w⟩
  · simp at hx
  unfold edgeCtl instrEdge
  rcases hq : queryOf (i, some a, w) with _ | ⟨l, α⟩
  · simp only
  · simp only
    rw [decV_pinvWord_of_isSome _ (by simp) hq]
    rcases labelInv D l with _ | v <;> rfl

/-- The content of `Z` after the inverse lookup: `(L⁻¹(l), 0)`. -/
def zAfterInv (p : QB n W × DbReg (regSize n ℓ)) : ZReg n := (pinvWord p.1 p.2, fun _ => false)

/-- The content of `Z` after the inverse lookup and the edge lookup: `(L⁻¹(l), C_b^{±1}(e))`. -/
def zAfterEdge (p : QB n W × DbReg (regSize n ℓ)) : ZReg n :=
  (pinvWord p.1 p.2, lookupWord (zEnc n ℓ) (instrEdge p.1 (pinvWord p.1 p.2)) p.2)

theorem decF_lookupWord (b : EdgeClass ℓ) (inv : Bool) (e : Fin (regSize n ℓ (some b)))
    (D : DbReg (regSize n ℓ)) :
    decF b (lookupWord (zEnc n ℓ) (some ⟨some b, inv, e⟩) D) =
      (if inv then (D (some b)).inverse else D (some b)).lookup e := by
  simp only [lookupWord, dbFlip, ordinaryAnswer]
  rcases h : (if inv then (D (some b)).inverse else D (some b)).lookup e with _ | y
  · simp [decF_false]
  · exact decF_zEnc b y

/-- **The neighbor computed from `Z`** agrees with the databases: `Nb(v, α, f) = sF(l, α, L, C)`
after the inverse and edge lookups. -/
theorem nbZ_zAfterEdge (x : QB n W) (hx : x.2.1.isSome) {l : Label n} {α : Color}
    (hq : queryOf x = some (l, α)) (D : DbReg (regSize n ℓ)) :
    nbZ (ℓ := ℓ) l α (zAfterEdge (x, D)) =
      (labelInv D l).bind fun v => (nbC D v α).map fun w => (v, w) := by
  unfold nbZ zAfterEdge
  simp only
  rw [decV_pinvWord_of_isSome x hx hq]
  rcases hv : labelInv D l with _ | v
  · rfl
  simp only [Option.bind_some]
  have hE : instrEdge x (pinvWord x D) = edgeInstr (ℓ := ℓ) v α := by
    rw [← edgeCtl_eq_instrEdge x hx]
    simp [edgeCtl, hq, hv]
  rw [hE]
  unfold nbC
  congr 1
  apply nbVia_congr_edgeInstr
  intro b inv e he
  rw [he, decF_lookupWord]

private theorem bitsXor_false_left {w : ℕ} (c : Bits w) : xor (fun _ => false) c = c := by
  funext k
  simp [BasisLookup.xor]

/-- The forward compression's instruction is the forward call's, read from `Z` after the inverse
and edge lookups. -/
theorem forCtl_eq_instrFor (x : QB n W) (hx : x.2.1.isSome) (D : DbReg (regSize n ℓ)) :
    forCtl (x, D) = instrFor x.1 (zAfterEdge (x, D)) := by
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · have hq' : queryOfIdx x.1 = none := hq
    simp [forCtl, instrFor, hq, hq']
  · have hq' : queryOfIdx x.1 = some (l, α) := hq
    unfold forCtl instrFor
    simp only [hq, hq']
    rw [nbZ_zAfterEdge x hx hq]
    unfold sF
    rcases hv : labelInv D l with _ | v
    · rfl
    simp only [Option.bind_some]
    rcases hw : nbC D v α with _ | w
    · rfl
    simp only [Option.map_some]
    by_cases hwv : w = v
    · subst hwv
      simp
    · have hne : ¬ some w = some v := fun h => hwv (Option.some.inj h)
      simp only [hne, hwv, ite_false]
      rcases ptOfLabel? w with _ | p <;> rfl

/-- **The lookups agree**: the forward call XORs `L(w)` (or `l` when `w = v`) into the answer,
which is the word of `P`. -/
theorem forCallWord_zAfterEdge (x : QB n W) (hx : x.2.1.isSome) (D : DbReg (regSize n ℓ)) :
    forCallWord x.1 (zAfterEdge (x, D)) D = answerWord x.1 D := by
  unfold forCallWord
  rw [← forCtl_eq_instrFor x hx D]
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · have hq' : queryOfIdx x.1 = none := hq
    simp [forCtl, classicalWord, answerWord, hq, hq', lookupWord]
  have hq' : queryOfIdx x.1 = some (l, α) := hq
  unfold classicalWord answerWord forCtl
  simp only [hq, hq']
  rw [nbZ_zAfterEdge x hx hq]
  unfold sF
  rcases hv : labelInv D l with _ | v
  · simp [lookupWord]
  simp only [Option.bind_some]
  rcases hw : nbC D v α with _ | w
  · simp [lookupWord]
  simp only [Option.map_some, Option.bind_some]
  by_cases hwv : w = v
  · subst hwv
    simp [lookupWord, labelVal_of_labelInv hv, bitsXor_false_left]
  · have hne : ¬ some w = some v := fun h => hwv (Option.some.inj h)
    rcases hp : ptOfLabel? w with _ | p
    · have hw0 := eq_zero_of_ptOfLabel?_eq_none hp
      subst hw0
      simp [lookupWord, hne, hwv, labelVal, ptOfLabel?_zero, labelWord_zero]
    · simp only [hne, hwv, hp, ite_false, Option.map_some, lookupWord, dbFlip, Bool.false_eq_true,
        xor_zero, labelVal]
      unfold ordinaryAnswer
      rcases (D none).lookup p with _ | y
      · rfl
      · rfl

/-- **The record `L(v) = l` survives the forward compression at `w ≠ v`**: changing the label
register only at the compressed point keeps the content of `Z`. -/
theorem zAfterEdge_update (x : QB n W) {E : DbReg (regSize n ℓ)} {p' : Fin (labelMax n)}
    (hF : forCtl (x, E) = some ⟨none, false, p'⟩) {I : Database (labelMax n)}
    (hI : I.erase p' = (E none).erase p') :
    zAfterEdge (x, Function.update E none I) = zAfterEdge (x, E) := by
  rcases hq : queryOf x with _ | ⟨l, α⟩
  · simp [forCtl, hq] at hF
  unfold forCtl at hF
  simp only [hq] at hF
  unfold sF at hF
  rcases hv : labelInv E l with _ | v
  · simp [hv] at hF
  simp only [hv, Option.bind_some] at hF
  rcases hw : nbC E v α with _ | w
  · simp [hw] at hF
  simp only [hw] at hF
  by_cases hwv : some w = some v
  · simp [hwv] at hF
  simp only [hwv, ite_false] at hF
  obtain ⟨q', hq', hqq⟩ := Option.map_eq_some_iff.mp hF
  simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at hqq
  subst hqq
  have hpw : labelOfPt q' = w := labelOfPt_of_ptOfLabel? hq'
  have hP : pinvWord x (Function.update E none I) = pinvWord x E := by
    rw [pinvWord_eq, pinvWord_eq]
    rcases hi : instrInv (ℓ := ℓ) x with _ | ⟨j, inv, q⟩
    · rfl
    obtain rfl := instrInv_reg hi
    have hinv : inv = true ∧ ptOfLabel? l = some q := by
      unfold instrInv at hi
      rcases x with ⟨i, _ | a, ws⟩
      · simp at hi
      simp only [hq] at hi
      rcases hp : ptOfLabel? l with _ | q₀
      · simp [hp] at hi
      simp only [hp, Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
        true_and] at hi
      exact ⟨hi.1.symm, by rw [hi.2]⟩
    obtain ⟨rfl, hlq⟩ := hinv
    unfold labelInv at hv
    rw [hlq] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hyp : y ≠ q' := by
      rintro rfl
      exact hwv (by rw [hpw])
    have hEy : (E none).lookup y = some q := (lookup_inverse _ _ _).mp hy
    have hIy : I.lookup y = some q := by
      have h1 := congrArg (fun J : Database (labelMax n) => J.lookup y) hI
      simp only [lookup_erase, ite_eq_right hyp] at h1
      rw [h1, hEy]
    have hIy' : I.inverse.lookup q = some y := (lookup_inverse _ _ _).mpr hIy
    simp only [lookupWord, dbFlip, ite_true, Function.update_self]
    unfold ordinaryAnswer
    rw [hIy', hy]
  have hC : lookupWord (zEnc n ℓ) (instrEdge x (pinvWord x E)) (Function.update E none I) =
      lookupWord (zEnc n ℓ) (instrEdge x (pinvWord x E)) E :=
    lookupWord_congr _ _ fun j inv e hj => Function.update_of_ne (instrEdge_reg hj) _ _
  unfold zAfterEdge
  simp only
  rw [hP, hC]

end ZComputation

section Intertwining

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem bitsXor_eq_false_iff {w : ℕ} (u v : Bits w) :
    xor u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro h
    funext k
    have hk := congrFun h k
    simp only [BasisLookup.xor] at hk
    revert hk
    cases u k <;> cases v k <;> simp
  · rintro rfl
    funext k
    simp [BasisLookup.xor]

theorem answerXor_apply (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) (x : QB n W)
    (D : DbReg (regSize n ℓ)) :
    answerXor n ℓ W ψ (x, D) = ψ (ansXor x (answerWord x.1 D), D) := by
  rcases x with ⟨i, _ | a, w⟩ <;> rfl

omit [Fintype W] [DecidableEq W] in
theorem instrInv_ansXor (x : QB n W) (c : Word n) :
    instrInv (ℓ := ℓ) (ansXor x c) = instrInv x := by
  rcases x with ⟨i, _ | a, w⟩
  · rfl
  · change instrInv (i, some (xor a c), w) = instrInv (i, some a, w)
    unfold instrInv queryOf
    rcases queryOfIdx i with _ | ⟨l, α⟩ <;> rfl

omit [Fintype W] [DecidableEq W] in
theorem instrEdge_ansXor (x : QB n W) (c : Word n) (zv : ZWord n) :
    instrEdge (ℓ := ℓ) (ansXor x c) zv = instrEdge x zv := by
  rcases x with ⟨i, _ | a, w⟩
  · rfl
  · change instrEdge (i, some (xor a c), w) zv = instrEdge (i, some a, w) zv
    unfold instrEdge queryOf
    rcases queryOfIdx i with _ | ⟨l, α⟩ <;> rfl

omit [Fintype W] [DecidableEq W] in
theorem zAfterEdge_ansXor (x : QB n W) (c : Word n) (D : DbReg (regSize n ℓ)) :
    zAfterEdge (ansXor x c, D) = zAfterEdge (x, D) := by
  unfold zAfterEdge
  simp only [pinvWord_eq, instrInv_ansXor, instrEdge_ansXor]

omit [Fintype W] [DecidableEq W] in
theorem edgeCallCtl_blank {x : QB n W} (hx : x.2.1 = none) (z : ZReg n) :
    edgeCallCtl (ℓ := ℓ) (x, z) = none := by
  rcases x with ⟨i, _ | a, w⟩
  · rfl
  · simp at hx

omit [Fintype W] [DecidableEq W] in
theorem forCallCtl_reg {q : QB n W × ZReg n} {j : Reg ℓ} {inv : Bool} {p : Fin (regSize n ℓ j)}
    (h : forCallCtl q = some ⟨j, inv, p⟩) : j = none := by
  unfold forCallCtl at h
  rcases ha : q.1.2.1 with _ | a
  · simp [ha] at h
  simp only [ha] at h
  rcases instrFor_eq_none_or_label (ℓ := ℓ) q.1.1 q.2 with h' | ⟨p', h'⟩
  · rw [h'] at h
    exact absurd h (by simp)
  · rw [h'] at h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
    rfl

omit [DecidableEq W] in
theorem edgeLookupPerm_involutive
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    Query.linearLift (edgeLookupPerm n ℓ W) (Query.linearLift (edgeLookupPerm n ℓ W) φ) = φ :=
  CompressedQuery.linearLift_involutive _ (fun q => by
    rw [edgeLookupPerm_apply, edgeLookupPerm_apply]
    simp) φ

theorem linearLift_pinvPerm_involutive
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    Query.linearLift (pinvPerm n ℓ W) (Query.linearLift (pinvPerm n ℓ W) φ) = φ :=
  CompressedQuery.linearLift_involutive _ (fun q => by
    simp [pinvPerm, Query.registerBasis, xorPerm, Prod.map]) φ

/-- `P^{inv} I_Z` writes `L⁻¹(l)` into `Z_v`. -/
theorem pinvPerm_zEmb (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Query.linearLift (pinvPerm n ℓ W) (zEmb n W _ ψ) = zWrite zAfterInv ψ := by
  ext ⟨⟨x, zv, zf⟩, D⟩
  rw [linearLift_apply_symm, pinvPerm_symm_apply_pair, zEmb_eq_zWrite, zWrite_apply, zWrite_apply]
  simp only [zAfterInv, zeroZ, Prod.mk.injEq, bitsXor_eq_false_iff]

omit [DecidableEq W] in
/-- The edge lookup after `P^{inv} I_Z` writes `C_b^{±1}(e)` into `Z_f`. -/
theorem edgeLookupPerm_zAfterInv (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Query.linearLift (edgeLookupPerm n ℓ W) (zWrite zAfterInv ψ) = zWrite zAfterEdge ψ := by
  ext ⟨⟨x, zv, zf⟩, D⟩
  rw [linearLift_apply_symm, edgeLookupPerm_symm_apply, zWrite_apply, zWrite_apply]
  simp only [zAfterInv, zAfterEdge, Prod.mk.injEq]
  by_cases hzv : zv = pinvWord x D
  · subst hzv
    simp only [true_and, bitsXor_eq_false_iff]
  · simp [hzv]

omit [DecidableEq W] in
/-- A controlled compression of the algorithm register commutes with writing a fixed `Z`. -/
theorem ctlComp_zWrite_const (c : QB n W → Instr (regSize n ℓ)) (z₀ : ZReg n)
    (φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    ctlComp (QB n W × ZReg n) (fun q => c q.1) (zWrite (fun _ => z₀) φ) =
      zWrite (fun _ => z₀) (ctlComp (QB n W) c φ) := by
  ext ⟨⟨x, z⟩, D⟩
  rw [ctlComp_apply, zWrite_apply, ctlComp_apply]
  by_cases hz : z = z₀
  · simp only [zWrite_apply, hz, ite_true]
  · simp only [zWrite_apply, hz, ite_false]
    exact ctlCoord_zero _ _

/-- Controlled compressions keep the support on a predicate of the workspace. -/
theorem ctlComp_supportedOn_fst {X : Type*} [Fintype X] (c : X → Instr (regSize n ℓ))
    (P : X → Prop) {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => P p.1) ψ) : SupportedOn (fun p => P p.1) (ctlComp X c ψ) :=
  ctlComp_supportedOn c _ (fun _ _ _ _ => Iff.rfl) hψ

theorem edgeComp_supportedOn_fst (P : QB n W → Prop)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => P p.1) ψ) : SupportedOn (fun p => P p.1) (edgeComp n ℓ W ψ) := by
  rw [edgeComp_eq]
  exact basisCtrl_supportedOn _ _ (fun b φ hφ => ctlComp_supportedOn_fst _ P hφ) hψ

theorem forLabelComp_supportedOn_fst (P : QB n W → Prop)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => P p.1) ψ) :
    SupportedOn (fun p => P p.1) (forLabelComp n ℓ W ψ) := by
  rw [forLabelComp_eq]
  exact basisCtrl_supportedOn _ _ (fun b φ hφ => ctlComp_supportedOn_fst _ P hφ) hψ

theorem answerXor_supportedOn_isSome (b : Bool)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome = b) ψ) :
    SupportedOn (fun p => p.1.2.1.isSome = b) (answerXor n ℓ W ψ) := by
  rintro ⟨x, D⟩ hx
  rw [answerXor_apply]
  refine hψ _ ?_
  rcases x with ⟨i, _ | a, w⟩ <;> simpa [ansXor] using hx

theorem answerXor_blank {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome = false) ψ) : answerXor n ℓ W ψ = ψ := by
  ext ⟨⟨i, _ | a, w⟩, D⟩
  · rfl
  · rw [answerXor_apply, hψ _ (by simp [ansXor]), hψ _ (by simp)]

omit [Fintype W] [DecidableEq W] in
theorem onLine_edgeCallCtl {q : QB n W × ZReg n} {D E : DbReg (regSize n ℓ)}
    (h : OnLine (edgeCallCtl (ℓ := ℓ) q) D E) : E none = D none := by
  unfold edgeCallCtl at h
  rcases hq : instrEdge (ℓ := ℓ) q.1 q.2.1 with _ | ⟨j, inv, e⟩
  · rw [hq] at h
    exact congrFun h none
  · rw [hq] at h
    exact h none (instrEdge_reg hq).symm

theorem instrFor_reg {i : Option (Query n)} {z : ZReg n} {j : Reg ℓ} {inv : Bool}
    {p : Fin (regSize n ℓ j)} (h : instrFor i z = some ⟨j, inv, p⟩) : j = none := by
  rcases instrFor_eq_none_or_label (ℓ := ℓ) i z with h' | ⟨p', h'⟩
  · rw [h'] at h
    exact absurd h (by simp)
  · rw [h'] at h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
    rfl

omit [Fintype W] [DecidableEq W] in
theorem forCallCtl_of_isSome {x : QB n W} (hx : x.2.1.isSome) (z : ZReg n) :
    forCallCtl (ℓ := ℓ) (x, z) = instrFor x.1 z := by
  rcases x with ⟨i, _ | a, w⟩
  · simp at hx
  · rfl

/-- The edge compression of the edge call, after `P^{inv} I_Z`, on one block of the queried
basis state and `L⁻¹(l)`. -/
private theorem edgeCall_zAfterInv_block (x₀ : QB n W) (hx₀ : x₀.2.1.isSome) (zv₀ : ZWord n)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1 = x₀ ∧ pinvWord p.1 p.2 = zv₀) ψ) :
    ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite zAfterInv ψ) =
      zWrite zAfterInv (edgeComp n ℓ W ψ) := by
  set γ : Instr (regSize n ℓ) := instrEdge x₀ zv₀ with hγ
  set z₀ : ZReg n := (zv₀, fun _ => false) with hz₀
  have h1 : edgeComp n ℓ W ψ = ctlComp (QB n W) (fun _ => γ) ψ := by
    rw [edgeComp_eq]
    refine basisCtrl_apply_of_supp _ _ fun b hb => ?_
    obtain ⟨hb1, hb2⟩ : b.1 = x₀ ∧ pinvWord b.1 b.2 = zv₀ := by
      by_contra hn
      exact hb (hψ b hn)
    rcases b with ⟨x, D⟩
    simp only at hb1 hb2
    subst hb1
    rw [edgeCtl_eq_instrEdge x hx₀ D, hb2]
  have hblock : SupportedOn (fun p => p.1 = x₀ ∧ pinvWord p.1 p.2 = zv₀)
      (ctlComp (QB n W) (fun _ => γ) ψ) := by
    refine ctlComp_supportedOn _ _ (fun x D E hE => ?_) hψ
    have hED : E none = D none := by
      rcases hi : γ with _ | ⟨j, inv, e⟩
      · rw [hi] at hE
        exact congrFun hE none
      · rw [hi] at hE
        exact hE none (instrEdge_reg (hγ ▸ hi)).symm
    simp only [pinvWord_congr_label x hED]
  have hw : ∀ {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))},
      SupportedOn (fun p => p.1 = x₀ ∧ pinvWord p.1 p.2 = zv₀) φ →
        zWrite zAfterInv φ = zWrite (fun _ => z₀) φ := fun hφ =>
    zWrite_congr (supportedOn_mono (fun p hp => by simp [zAfterInv, hz₀, hp.2]) hφ)
  have h6 : ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite (fun _ => z₀) ψ) =
      ctlComp (QB n W × ZReg n) (fun _ => γ) (zWrite (fun _ => z₀) ψ) := by
    refine ctlComp_congr (supportedOn_mono (fun q hq => ?_) (zWrite_supportedOn _ _ hψ))
    obtain ⟨⟨hq1, -⟩, hq2⟩ := hq
    rcases q with ⟨⟨x, z⟩, D⟩
    simp only at hq1 hq2
    subst hq1 hq2
    rfl
  rw [hw hψ, h6, ctlComp_zWrite_const (fun _ => γ), ← hw hblock, h1]

/-- **The edge compression intertwines `P^{inv} I_Z`** on nonblank answers: `pC' P^{inv} I_Z =
P^{inv} I_Z pC_{edge}`. -/
theorem edgeCall_zAfterInv {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome) ψ) :
    ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite zAfterInv ψ) =
      zWrite zAfterInv (edgeComp n ℓ W ψ) := by
  refine apply_eq_of_blocks (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) ∘L zWrite zAfterInv)
    (zWrite zAfterInv ∘L edgeComp n ℓ W) (fun p => (p.1, pinvWord p.1 p.2)) ψ fun γ => ?_
  rcases γ with ⟨x₀, zv₀⟩
  simp only [ContinuousLinearMap.comp_apply]
  have hb := supportedOn_diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
    (p.1, pinvWord p.1 p.2) = (x₀, zv₀)) ψ
  by_cases hx₀ : x₀.2.1.isSome
  · exact edgeCall_zAfterInv_block x₀ hx₀ zv₀
      (supportedOn_mono (fun p hp => Prod.mk.inj hp) hb)
  · have h0 : diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
        (p.1, pinvWord p.1 p.2) = (x₀, zv₀)) ψ = 0 := by
      ext p
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with h
      · refine hψ p fun hp => hx₀ ?_
        rw [← (Prod.mk.inj h).1]
        exact hp
      · rfl
    rw [h0, map_zero, map_zero, map_zero, map_zero]

/-- The forward compression of the forward call, after the inverse and edge lookups, on one
block of the queried basis state and `Z`. -/
private theorem forCall_zAfterEdge_block (x₀ : QB n W) (hx₀ : x₀.2.1.isSome) (z₀ : ZReg n)
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1 = x₀ ∧ zAfterEdge p = z₀) ψ) :
    ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) (zWrite zAfterEdge ψ) =
      zWrite zAfterEdge (forLabelComp n ℓ W ψ) := by
  set γ : Instr (regSize n ℓ) := instrFor x₀.1 z₀ with hγ
  have h1 : forLabelComp n ℓ W ψ = ctlComp (QB n W) (fun _ => γ) ψ := by
    rw [forLabelComp_eq]
    refine basisCtrl_apply_of_supp _ _ fun b hb => ?_
    obtain ⟨hb1, hb2⟩ : b.1 = x₀ ∧ zAfterEdge b = z₀ := by
      by_contra hn
      exact hb (hψ b hn)
    rcases b with ⟨x, D⟩
    simp only at hb1 hb2
    subst hb1
    rw [forCtl_eq_instrFor x hx₀ D, hb2]
  have hblock : SupportedOn (fun p => p.1 = x₀ ∧ zAfterEdge p = z₀)
      (ctlComp (QB n W) (fun _ => γ) ψ) := by
    rcases instrFor_eq_none_or_label (ℓ := ℓ) x₀.1 z₀ with hn | ⟨p', hp'⟩
    · rw [hγ, hn, ctlComp_none]
      exact hψ
    rw [hγ, hp']
    refine ctlComp_supportedOn_erase none p' _ (fun x E I hI => ?_) hψ
    constructor
    · rintro ⟨rfl, hz⟩
      have hF : forCtl (x, Function.update E none I) = some ⟨none, false, p'⟩ := by
        rw [forCtl_eq_instrFor x hx₀, hz, hp']
      have h' := zAfterEdge_update x hF (I := E none) (by rw [Function.update_self, hI])
      rw [Function.update_idem, Function.update_eq_self] at h'
      exact ⟨rfl, h'.trans hz⟩
    · rintro ⟨rfl, hz⟩
      have hF : forCtl (x, E) = some ⟨none, false, p'⟩ := by
        rw [forCtl_eq_instrFor x hx₀, hz, hp']
      exact ⟨rfl, (zAfterEdge_update x hF hI).trans hz⟩
  have hw : ∀ {φ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))},
      SupportedOn (fun p => p.1 = x₀ ∧ zAfterEdge p = z₀) φ →
        zWrite zAfterEdge φ = zWrite (fun _ => z₀) φ := fun hφ =>
    zWrite_congr (supportedOn_mono (fun p hp => hp.2) hφ)
  have h6 : ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) (zWrite (fun _ => z₀) ψ) =
      ctlComp (QB n W × ZReg n) (fun _ => γ) (zWrite (fun _ => z₀) ψ) := by
    refine ctlComp_congr (supportedOn_mono (fun q hq => ?_) (zWrite_supportedOn _ _ hψ))
    obtain ⟨⟨hq1, -⟩, hq2⟩ := hq
    rcases q with ⟨⟨x, z⟩, D⟩
    simp only at hq1 hq2
    subst hq1 hq2
    exact forCallCtl_of_isSome hx₀ _
  rw [hw hψ, h6, ctlComp_zWrite_const (fun _ => γ), ← hw hblock, h1]

/-- **The forward compression intertwines the lookups** on nonblank answers: `pC'' K = K
pC^{for}_{lab}` with `K` the inverse and edge lookups after `I_Z`. -/
theorem forCall_zAfterEdge {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome) ψ) :
    ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) (zWrite zAfterEdge ψ) =
      zWrite zAfterEdge (forLabelComp n ℓ W ψ) := by
  refine apply_eq_of_blocks (ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) ∘L zWrite zAfterEdge)
    (zWrite zAfterEdge ∘L forLabelComp n ℓ W) (fun p => (p.1, zAfterEdge p)) ψ fun γ => ?_
  rcases γ with ⟨x₀, z₀⟩
  simp only [ContinuousLinearMap.comp_apply]
  have hb := supportedOn_diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
    (p.1, zAfterEdge p) = (x₀, z₀)) ψ
  by_cases hx₀ : x₀.2.1.isSome
  · exact forCall_zAfterEdge_block x₀ hx₀ z₀ (supportedOn_mono (fun p hp => Prod.mk.inj hp) hb)
  · have h0 : diagProj (fun p : QB n W × DbReg (regSize n ℓ) =>
        (p.1, zAfterEdge p) = (x₀, z₀)) ψ = 0 := by
      ext p
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with h
      · refine hψ p fun hp => hx₀ ?_
        rw [← (Prod.mk.inj h).1]
        exact hp
      · rfl
    rw [h0, map_zero, map_zero, map_zero, map_zero]

/-- **The lookup of the forward call is `P`** after the inverse and edge lookups. -/
theorem forXor_zAfterEdge (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Query.linearLift (forXorPerm n ℓ W) (zWrite zAfterEdge ψ) =
      zWrite zAfterEdge (answerXor n ℓ W ψ) := by
  ext ⟨⟨x, z⟩, D⟩
  rw [linearLift_apply_symm, forXorPerm_symm_apply, zWrite_apply, zWrite_apply]
  simp only [zAfterEdge_ansXor]
  split_ifs with hz
  · rw [answerXor_apply]
    rcases x with ⟨i, _ | a, w⟩
    · rfl
    · rw [hz, forCallWord_zAfterEdge _ (by simp) D]
  · rfl

omit [DecidableEq W] in
/-- The edge calls act trivially on blank answers. -/
theorem ordEdge_blank {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun q => q.1.1.2.1.isSome = false) φ) : ordEdge n ℓ W φ = φ := by
  have hc : ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) φ = φ := by
    refine (ctlComp_congr (c₂ := fun _ => none) (supportedOn_mono (fun q hq => ?_) hφ)).trans
      (ctlComp_none φ)
    rcases q with ⟨⟨⟨i, _ | a, w⟩, z⟩, D⟩
    · rfl
    · simp at hq
  have hP : Query.linearLift (edgeLookupPerm n ℓ W) φ = φ := by
    ext ⟨⟨⟨i, _ | a, w⟩, zv, zf⟩, D⟩
    · rw [linearLift_apply_symm, edgeLookupPerm_symm_apply]
      simp [instrEdge, lookupWord]
    · rw [linearLift_apply_symm, hφ _ (by simp [edgeLookupPerm_symm_apply]), hφ _ (by simp)]
  rw [ordEdge_eq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hc, hP, hc]

/-- The forward-label call acts trivially on blank answers. -/
theorem ordFor_blank {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun q => q.1.1.2.1.isSome = false) φ) : ordFor n ℓ W φ = φ := by
  have hc : ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) φ = φ := by
    refine (ctlComp_congr (c₂ := fun _ => none) (supportedOn_mono (fun q hq => ?_) hφ)).trans
      (ctlComp_none φ)
    rcases q with ⟨⟨⟨i, _ | a, w⟩, z⟩, D⟩
    · rfl
    · simp at hq
  have hP : Query.linearLift (forXorPerm n ℓ W) φ = φ := by
    ext ⟨⟨⟨i, _ | a, w⟩, z⟩, D⟩
    · rfl
    · rw [linearLift_apply_symm, hφ _ (by simp [forXorPerm_symm_apply, ansXor]),
        hφ _ (by simp)]
  rw [ordFor_eq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hc, hP, hc]

/-- **The edge compression commutes with the forward-label call** (different registers; the
forward call reads only the label register and `Z`). -/
theorem ordFor_edgeCall_comm (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ordFor n ℓ W (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) φ) =
      ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (ordFor n ℓ W φ) := by
  have hCC : ∀ χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)),
      ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ))
          (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) χ) =
        ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ))
          (ctlComp (QB n W × ZReg n) (forCallCtl (ℓ := ℓ)) χ) := fun χ =>
    ctlComp_comm _ _ (fun w j₁ inv₁ x₁ j₂ inv₂ x₂ h₁ h₂ => by
      rw [forCallCtl_reg h₁]
      exact (instrEdge_reg h₂).symm) χ
  have hXC : ∀ χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)),
      Query.linearLift (forXorPerm n ℓ W) (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) χ) =
        ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ))
          (Query.linearLift (forXorPerm n ℓ W) χ) := fun χ =>
    (ctlComp_linearLift _ _ (fun q D => (ansXor q.1 (forCallWord q.1.1 q.2 D), q.2))
      (fun q D => rfl) (fun q D => instrEdge_ansXor q.1 _ q.2.1) (fun q D E hE => by
        have hED := onLine_edgeCallCtl hE
        simp only [forCallWord]
        rw [lookupWord_congr _ _ fun j inv p hj => by rw [instrFor_reg hj, hED]]) χ).symm
  rw [ordFor_eq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hCC, hXC, hCC]

theorem pinvPerm_zAfterInv (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Query.linearLift (pinvPerm n ℓ W) (zWrite zAfterInv ψ) = zEmb n W _ ψ := by
  rw [← pinvPerm_zEmb, linearLift_pinvPerm_involutive]

omit [DecidableEq W] in
theorem edgeLookupPerm_zAfterEdge (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    Query.linearLift (edgeLookupPerm n ℓ W) (zWrite zAfterEdge ψ) = zWrite zAfterInv ψ := by
  rw [← edgeLookupPerm_zAfterInv, edgeLookupPerm_involutive]

/-- The middle of the bridge identity on nonblank answers. -/
private theorem middle_identity_nonblank {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome) ψ) :
    zSlice zeroZ (Query.linearLift (pinvPerm n ℓ W) (ordEdge n ℓ W (ordFor n ℓ W
        (ordEdge n ℓ W (Query.linearLift (pinvPerm n ℓ W) (zEmb n W _ ψ)))))) =
      edgeComp n ℓ W (forLabelComp n ℓ W (answerXor n ℓ W (forLabelComp n ℓ W
        (edgeComp n ℓ W ψ)))) := by
  have hφ := edgeComp_supportedOn_fst (n := n) (ℓ := ℓ) (fun x : QB n W => x.2.1.isSome) hψ
  have hφ₁ := forLabelComp_supportedOn_fst (fun x : QB n W => x.2.1.isSome) hφ
  have hφ₂ := answerXor_supportedOn_isSome true hφ₁
  have hχ := forLabelComp_supportedOn_fst (fun x : QB n W => x.2.1.isSome) hφ₂
  have e1 : ordEdge n ℓ W (Query.linearLift (pinvPerm n ℓ W) (zEmb n W _ ψ)) =
      ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite zAfterEdge (edgeComp n ℓ W ψ)) := by
    rw [pinvPerm_zEmb, ordEdge_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [edgeCall_zAfterInv hψ, edgeLookupPerm_zAfterInv]
  have e2 : ordFor n ℓ W (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ))
      (zWrite zAfterEdge (edgeComp n ℓ W ψ))) =
      ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite zAfterEdge (forLabelComp n ℓ W
        (answerXor n ℓ W (forLabelComp n ℓ W (edgeComp n ℓ W ψ))))) := by
    rw [ordFor_edgeCall_comm, ordFor_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [forCall_zAfterEdge hφ, forXor_zAfterEdge, forCall_zAfterEdge hφ₂]
  have e3 : ∀ χ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)),
      SupportedOn (fun p => p.1.2.1.isSome) χ →
      ordEdge n ℓ W (ctlComp (QB n W × ZReg n) (edgeCallCtl (ℓ := ℓ)) (zWrite zAfterEdge χ)) =
        zWrite zAfterInv (edgeComp n ℓ W χ) := fun χ hχ' => by
    rw [ordEdge_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [ctlComp_ctlComp, edgeLookupPerm_zAfterEdge, edgeCall_zAfterInv hχ']
  rw [e1, e2, e3 _ hχ, pinvPerm_zAfterInv, zSlice_zeroZ_zEmb]

/-- The middle of the bridge identity on blank answers: both sides are the identity. -/
private theorem middle_identity_blank {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.2.1.isSome = false) ψ) :
    zSlice zeroZ (Query.linearLift (pinvPerm n ℓ W) (ordEdge n ℓ W (ordFor n ℓ W
        (ordEdge n ℓ W (Query.linearLift (pinvPerm n ℓ W) (zEmb n W _ ψ)))))) =
      edgeComp n ℓ W (forLabelComp n ℓ W (answerXor n ℓ W (forLabelComp n ℓ W
        (edgeComp n ℓ W ψ)))) := by
  have hJ : SupportedOn (fun q => q.1.1.2.1.isSome = false) (zWrite (n := n) zAfterInv ψ) :=
    supportedOn_mono (fun q hq => hq.1) (zWrite_supportedOn _ _ hψ)
  have h1 := edgeComp_supportedOn_fst (n := n) (ℓ := ℓ)
    (fun x : QB n W => x.2.1.isSome = false) hψ
  have h2 := forLabelComp_supportedOn_fst (fun x : QB n W => x.2.1.isSome = false) h1
  rw [pinvPerm_zEmb, ordEdge_blank hJ, ordFor_blank hJ, ordEdge_blank hJ, pinvPerm_zAfterInv,
    zSlice_zeroZ_zEmb, answerXor_blank h2, forLabelComp_forLabelComp, edgeComp_edgeComp]

/-- **The middle of the bridge identity**: `I_Z† P^{inv} (cpO_{edge} cpO^{for}_{lab} cpO_{edge})
P^{inv} I_Z = pC_{edge} pC^{for}_{lab} P pC^{for}_{lab} pC_{edge}`. -/
theorem middle_identity (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    zSlice zeroZ (Query.linearLift (pinvPerm n ℓ W) (ordEdge n ℓ W (ordFor n ℓ W
        (ordEdge n ℓ W (Query.linearLift (pinvPerm n ℓ W) (zEmb n W _ ψ)))))) =
      edgeComp n ℓ W (forLabelComp n ℓ W (answerXor n ℓ W (forLabelComp n ℓ W
        (edgeComp n ℓ W ψ)))) := by
  rw [← diagProj_add_diagProj_not (fun p : QB n W × DbReg (regSize n ℓ) => p.1.2.1.isSome) ψ]
  simp only [map_add]
  rw [middle_identity_nonblank (supportedOn_diagProj _ ψ),
    middle_identity_blank (supportedOn_mono (fun p hp => by simpa using hp)
      (supportedOn_diagProj _ ψ))]

end Intertwining

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The ordinary inverse-label call** is `pC^{inv}_{lab} · P^{inv} · pC^{inv}_{lab}` (lifted to
`Z`): the compression of the inverse query is the inverse-label compression, and its lookup is
`P^{inv}`. -/
theorem ordInv_eq :
    ordInv n ℓ W = zLift (invLabelComp n ℓ W) ∘L
      ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
      zLift (invLabelComp n ℓ W) := by
  rw [invLabelComp_eq, zLift_ctlComp]
  ext ψ ⟨⟨x, zv, zf⟩, D⟩
  rw [ordInv_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ctlComp_apply, linearLift_apply_symm,
    pinvPerm_symm_apply_pair, pinvWord_eq]
  rcases instrInv_eq_invCtl_or (ℓ := ℓ) x with h | h
  · rw [h]
  · rw [h]
    simp only [lookupWord, xor_zero]
    exact (ctlCoord_ctlCoord _ _ _).symm

/-- **The bridge identity** ([WT26, (45)] and (40)): after the label calls are made ordinary and
the inner pair of inverse-label compressions is removed, the five-call circuit with ordinary edge
calls is exactly `cpWT` (the edge compressions commute with the forward-label call and cancel, and
the lookups in `Z` agree with the databases, so they uncompute). -/
theorem bridge_identity :
    ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) ∘L zLift (invLabelComp n ℓ W) ∘L
        ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
        (ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W) ∘L
        ((Query.linearLift (pinvPerm n ℓ W)).toContinuousLinearEquiv :
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) ∘L
        zLift (invLabelComp n ℓ W) ∘L zEmb n W (DbReg (regSize n ℓ)) =
      cpWT n ℓ W := by
  ext1 ψ
  have hI := (isSelfAdjoint_of_involutive_norm (invLabelComp n ℓ W)
    (fun v => invLabelComp_invLabelComp v) (fun v => norm_invLabelComp v)).adjoint_eq
  have hE := (isSelfAdjoint_of_involutive_norm (edgeComp n ℓ W)
    (fun v => edgeComp_edgeComp v) (fun v => norm_edgeComp v)).adjoint_eq
  have hF := (isSelfAdjoint_of_involutive_norm (forLabelComp n ℓ W)
    (fun v => forLabelComp_forLabelComp v) (fun v => norm_forLabelComp v)).adjoint_eq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [adjoint_zEmb, zLift_zEmb, zSlice_zeroZ_zLift, middle_identity]
  simp only [cpWT, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hI, hE, hF]

section BasisTools

variable {X : Type*} [Fintype X]

/-- A vector is the sum of its coordinate components. -/
private theorem sum_diagProj_eq_self (ψ : EuclideanSpace ℂ X) :
    ∑ x, diagProj (fun y => y = x) ψ = ψ := by
  ext p
  simp [WithLp.ofLp_sum, diagProj_apply]

private theorem diagProj_eq_zero_of_not {P : X → Prop} {ψ : EuclideanSpace ℂ X}
    (hψ : SupportedOn P ψ) {x : X} (hx : ¬ P x) : diagProj (fun y => y = x) ψ = 0 := by
  ext y
  rw [diagProj_apply, PiLp.zero_apply]
  split_ifs with h
  · subst h
    exact hψ _ hx
  · rfl

private theorem supportedOn_diagProj_eq (ψ : EuclideanSpace ℂ X) (x : X) :
    SupportedOn (fun y => y = x) (diagProj (fun y => y = x) ψ) := fun y hy => by
  rw [diagProj_apply, ite_eq_right hy]

omit [Fintype X] in
/-- **Support transport through basis states**: if `T` maps every vector supported at a basis
state `x` to a vector supported on `R x`, it maps vectors supported on `P` to vectors supported on
the states `R`-reachable from `P`. -/
theorem supportedOn_map_of_basis [Finite X] (T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X)
    (R : X → X → Prop)
    (hT : ∀ x ψ, SupportedOn (fun y => y = x) ψ → SupportedOn (R x) (T ψ))
    {P : X → Prop} {ψ : EuclideanSpace ℂ X} (hψ : SupportedOn P ψ) :
    SupportedOn (fun y => ∃ x, P x ∧ R x y) (T ψ) := by
  have := Fintype.ofFinite X
  rw [← sum_diagProj_eq_self ψ, map_sum]
  refine supportedOn_sum _ _ fun x _ => ?_
  by_cases hx : P x
  · exact supportedOn_mono (fun y h => ⟨x, hx, h⟩) (hT x _ (supportedOn_diagProj_eq ψ x))
  · rw [diagProj_eq_zero_of_not hψ hx, map_zero]
    intro _ _
    rfl

/-- **Sector commutation through basis states**: an operator whose basis transitions keep a
predicate `S` commutes with the projector onto `S`. -/
theorem map_diagProj_of_basis (T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X)
    (R : X → X → Prop)
    (hT : ∀ x ψ, SupportedOn (fun y => y = x) ψ → SupportedOn (R x) (T ψ))
    (S : X → Prop) (hS : ∀ x y, R x y → (S y ↔ S x)) (ψ : EuclideanSpace ℂ X) :
    T (diagProj S ψ) = diagProj S (T ψ) := by
  have h1 : SupportedOn S (T (diagProj S ψ)) := by
    refine supportedOn_mono (fun y ⟨x, hx, hxy⟩ => (hS x y hxy).mpr hx)
      (supportedOn_map_of_basis T R hT (P := S) ?_)
    intro y hy
    rw [diagProj_apply, ite_eq_right hy]
  have h2 : SupportedOn (fun y => ¬ S y) (T (diagProj (fun y => ¬ S y) ψ)) := by
    refine supportedOn_mono (fun y ⟨x, hx, hxy⟩ => fun h => hx ((hS x y hxy).mp h))
      (supportedOn_map_of_basis T R hT (P := fun y => ¬ S y) ?_)
    intro y hy
    rw [diagProj_apply, ite_eq_right hy]
  have hsplit : ψ = diagProj S ψ + diagProj (fun y => ¬ S y) ψ := by
    ext y
    simp only [PiLp.add_apply, diagProj_apply]
    split_ifs <;> simp_all
  conv_rhs => rw [hsplit, map_add, map_add]
  have e1 : diagProj S (T (diagProj S ψ)) = T (diagProj S ψ) :=
    (supportedOn_iff_diagProj _ _).mp h1
  have e2 : diagProj S (T (diagProj (fun y => ¬ S y) ψ)) = 0 := by
    ext y
    rw [diagProj_apply, PiLp.zero_apply]
    split_ifs with h
    · exact h2 y (not_not.mpr h)
    · rfl
  rw [e1, e2, add_zero]

omit [Fintype X] in
/-- **Agreement through basis states**: two operators agreeing on every vector supported at a
basis state of `S` agree on vectors supported on `S`. -/
theorem map_eq_of_basis [Finite X] (T T' : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X)
    (S : X → Prop)
    (h : ∀ x, S x → ∀ ψ, SupportedOn (fun y => y = x) ψ → T ψ = T' ψ)
    {ψ : EuclideanSpace ℂ X} (hψ : SupportedOn S ψ) : T ψ = T' ψ := by
  have := Fintype.ofFinite X
  rw [← sum_diagProj_eq_self ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : S x
  · exact h x hx _ (supportedOn_diagProj_eq ψ x)
  · rw [diagProj_eq_zero_of_not hψ hx, map_zero, map_zero]

/-- A vector supported on `S` is fixed by the projector onto `S`. -/
private theorem diagProj_of_supportedOn {S : X → Prop} {ψ : EuclideanSpace ℂ X}
    (hψ : SupportedOn S ψ) : diagProj S ψ = ψ :=
  (supportedOn_iff_diagProj _ _).mp hψ

end BasisTools

section ZTools

omit [DecidableEq W]

variable {R : Type*} [Fintype R]

private theorem zSlice_apply (z : ZReg n) (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R))
    (p : QB n W × R) : zSlice z ψ p = ψ ((p.1, z), p.2) := rfl

private theorem zLift_apply (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (p : (QB n W × ZReg n) × R) :
    zLift T ψ p = T (zSlice p.1.2 ψ) (p.1.1, p.2) := rfl

theorem zSlice_zLift (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R))
    (z : ZReg n) (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    zSlice z (zLift T ψ) = T (zSlice z ψ) := rfl

theorem zSlice_zEmb (z : ZReg n) (ψ : EuclideanSpace ℂ (QB n W × R)) :
    zSlice z (zEmb n W R ψ) = if z = zeroZ then ψ else 0 := by
  ext p
  rw [zSlice_apply, zEmb_apply]
  split_ifs <;> rfl

/-- Pythagoras over the values of `Z`. -/
theorem norm_sq_eq_sum_zSlice (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖φ‖ ^ 2 = ∑ z, ‖zSlice z φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, zSlice_apply]
  rw [Fintype.sum_prod_type (f := fun p : (QB n W × ZReg n) × R => ‖φ p‖ ^ 2),
    Fintype.sum_prod_type (f := fun q : QB n W × ZReg n => ∑ D, ‖φ (q, D)‖ ^ 2), Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type (f := fun p : QB n W × R => ‖φ ((p.1, z), p.2)‖ ^ 2)]

/-- Slice-wise bounds give a global bound. -/
theorem norm_le_of_zSlice {c : ℝ} (hc : 0 ≤ c) {χ φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)}
    (h : ∀ z, ‖zSlice z χ‖ ≤ c * ‖zSlice z φ‖) : ‖χ‖ ≤ c * ‖φ‖ := by
  have h2 : ‖χ‖ ^ 2 ≤ (c * ‖φ‖) ^ 2 := by
    rw [norm_sq_eq_sum_zSlice, mul_pow, norm_sq_eq_sum_zSlice φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

theorem norm_zSlice_le (z : ZReg n) (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖zSlice z φ‖ ≤ ‖φ‖ := by
  have h : ‖zSlice z φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [norm_sq_eq_sum_zSlice φ]
    exact Finset.single_le_sum (f := fun z => ‖zSlice z φ‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ z)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- `I_Z† ∘ zLift T = T ∘ I_Z†`. -/
theorem adjoint_zEmb_zLift
    (T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R))
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ContinuousLinearMap.adjoint (zEmb n W R) (zLift T φ) =
      T (ContinuousLinearMap.adjoint (zEmb n W R) φ) := by
  rw [adjoint_zEmb]
  rfl

/-- A lifted contraction is a contraction. -/
theorem norm_zLift_le
    {T : EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ (QB n W × R)}
    (hT : ∀ ζ, ‖T ζ‖ ≤ ‖ζ‖) (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖zLift T φ‖ ≤ ‖φ‖ := by
  have h := norm_le_of_zSlice (χ := zLift T φ) (φ := φ) zero_le_one fun z => by
    rw [one_mul, zSlice_zLift]
    exact hT _
  rwa [one_mul] at h

end ZTools

section OnSome

omit [DecidableEq W]

variable {R : Type*} [Fintype R]

/-- Pythagoras for vectors with disjoint supports. -/
theorem norm_add_sq_of_disjoint {X : Type*} [Fintype X] {u v : EuclideanSpace ℂ X}
    (h : ∀ i, u i = 0 ∨ v i = 0) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hi : inner ℂ u v = 0 := by
    simp only [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h i with h | h <;> simp [h]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v hi
  simpa only [sq] using this

private theorem someExt_disjoint (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (p : (QB n W × ZReg n) × R) :
    someExt φ p = 0 ∨ diagProj (fun p => p.1.1.2.1 = none) ψ p = 0 := by
  rcases p with ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩
  · left
    rfl
  · right
    simp [diagProj_apply]

theorem norm_sq_someRestr_add (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖someRestr ψ‖ ^ 2 + ‖diagProj (fun p => p.1.1.2.1 = none) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  conv_rhs => rw [← someExt_someRestr_add ψ]
  rw [norm_add_sq_of_disjoint (someExt_disjoint _ ψ), norm_someExt]

theorem norm_someRestr_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖someRestr ψ‖ ≤ ‖ψ‖ := by
  have h := norm_sq_someRestr_add ψ
  have h2 : ‖someRestr ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [← h]
    have := sq_nonneg ‖diagProj (fun p : (QB n W × ZReg n) × R => p.1.1.2.1 = none) ψ‖
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem onSomeAnswer_sub
    (op op' : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer op ψ - onSomeAnswer op' ψ =
      someExt (op (someRestr ψ) - op' (someRestr ψ)) := by
  rw [onSomeAnswer_apply, onSomeAnswer_apply, map_sub]
  abel

end OnSome

section ConjLift

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R]

theorem norm_conjLift_sub (e : X ≃ Y)
    (op op' : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R))
    (ψ : EuclideanSpace ℂ (X × R)) :
    ‖conjLift e op ψ - conjLift e op' ψ‖ =
      ‖op (Query.linearLift (e.prodCongr (Equiv.refl R)) ψ) -
        op' (Query.linearLift (e.prodCongr (Equiv.refl R)) ψ)‖ := by
  rw [conjLift_apply, conjLift_apply, ← map_sub, LinearIsometryEquiv.norm_map]

end ConjLift

section CallNorms

omit [Fintype W] [DecidableEq W] in
/-- The inverse-label calls query the label register. -/
theorem instrInv_fst {x : QB n W} {i : Σ j : Reg ℓ, Bool × Fin (regSize n ℓ j)}
    (h : instrInv x = some i) : i.1 = none := by
  unfold instrInv at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- The forward-label call queries the label register. -/
theorem instrFor_fst {a : Option (Query n)} {z : ZReg n}
    {i : Σ j : Reg ℓ, Bool × Fin (regSize n ℓ j)} (h : instrFor a z = some i) : i.1 = none := by
  unfold instrFor at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          rfl
        · cases h

omit [DecidableEq W] in
theorem norm_ordInv_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖ordInv n ℓ W ψ‖ ≤ ‖ψ‖ :=
  norm_conjLift_le _ (fun φ => (norm_cpQueryC _ _ φ).le) ψ

theorem norm_ordFor_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖ordFor n ℓ W ψ‖ ≤ ‖ψ‖ := by
  have e : ordFor n ℓ W ψ = onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W)
      (yEnc n ℓ) fun a => instrFor a.1 a.2.2) (Query.linearLift ((classicalPerm n ℓ W).prodCongr
        (Equiv.refl (DbReg (regSize n ℓ)))) ψ) := rfl
  rw [e]
  refine (norm_onSomeAnswer_le (fun φ => (norm_cpQueryC _ _ φ).le) _).trans_eq ?_
  exact LinearIsometryEquiv.norm_map _ _

omit [DecidableEq W] in
/-- **Replacing an inverse-label call** ([WT26, Lemma 2.8] on the label register). -/
theorem norm_exactInv_sub_ordInv_le {t : ℕ} (ht : 4 * (t + 2) ≤ labelMax n)
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) ψ) :
    ‖exactInv n ℓ W ψ - ordInv n ℓ W ψ‖ ≤ 8 / Real.sqrt (labelMax n) * ‖ψ‖ := by
  unfold exactInv ordInv
  rw [norm_conjLift_sub]
  refine (norm_exactQueryC_sub_le _ _ (labelMax n) t ht ?_
    fun j _ hp => hψ j _ hp).trans_eq ?_
  · intro a j inv x h
    have := instrInv_fst h
    subst this
    exact le_rfl
  · rw [LinearIsometryEquiv.norm_map]

/-- **Replacing the forward-label call** ([WT26, Lemma 2.8] on the label register). -/
theorem norm_exactFor_sub_ordFor_le {t : ℕ} (ht : 4 * (t + 2) ≤ labelMax n)
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) ψ) :
    ‖exactFor n ℓ W ψ - ordFor n ℓ W ψ‖ ≤ 8 / Real.sqrt (labelMax n) * ‖ψ‖ := by
  set cl := Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
    with hcl
  have e : exactFor n ℓ W ψ - ordFor n ℓ W ψ =
      onSomeAnswer (exactQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2) (cl ψ) -
      onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2) (cl ψ) := rfl
  have hχ : ∀ j, SupportedOn (fun p => (p.2 j).size ≤ t) (someRestr (cl ψ)) :=
    fun j _ hp => hψ j _ hp
  have hn : ‖cl ψ‖ = ‖ψ‖ := LinearIsometryEquiv.norm_map _ _
  rw [e, onSomeAnswer_sub, norm_someExt]
  refine (norm_exactQueryC_sub_le _ _ (labelMax n) t ht ?_ hχ).trans ?_
  · intro a j inv x h
    have := instrFor_fst h
    subst this
    exact le_rfl
  · refine mul_le_mul_of_nonneg_left ((norm_someRestr_le _).trans hn.le) ?_
    positivity

end CallNorms

section Transitions

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem linearLift_symm_apply_eq (e : X ≃ Y) (ψ : EuclideanSpace ℂ Y) (x : X) :
    (Query.linearLift e).symm ψ x = ψ (e x) := by
  rw [linearLift_symm_eq, linearLift_apply_symm, Equiv.symm_symm]

/-- A basis reindexing moves a vector supported at `x` to one supported at `e x`. -/
theorem supportedOn_linearLift_single (e : X ≃ Y) {x : X} {ψ : EuclideanSpace ℂ X}
    (hψ : SupportedOn (fun y => y = x) ψ) :
    SupportedOn (fun y => y = e x) (Query.linearLift e ψ) := by
  intro y hy
  rw [linearLift_apply_symm]
  refine hψ _ fun h => hy ?_
  rw [← h, Equiv.apply_symm_apply]

/-- Basis transitions of a transported operator. -/
theorem supportedOn_conjLift_single {R : Type*} [Fintype R] (e : X ≃ Y)
    (op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R)) (S : Y × R → Y × R → Prop)
    (hop : ∀ y ψ, SupportedOn (fun p => p = y) ψ → SupportedOn (S y) (op ψ))
    (x : X × R) {ψ : EuclideanSpace ℂ (X × R)} (hψ : SupportedOn (fun p => p = x) ψ) :
    SupportedOn (fun p => S (e x.1, x.2) (e p.1, p.2)) (conjLift e op ψ) := by
  have h := hop _ _ (supportedOn_linearLift_single (e.prodCongr (Equiv.refl R)) hψ)
  intro p hp
  change (Query.linearLift (e.prodCongr (Equiv.refl R))).symm _ p = 0
  rw [linearLift_symm_apply_eq]
  exact h _ hp

section EraseSupport

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ}

/-- Kim's compression at `x` keeps the workspace and the database outside `x`. -/
private theorem supportedOn_compression_erase_ws {Z : Type*} [Fintype Z] {N : ℕ} (x : Fin N)
    (z : Z) (I : Database N) {ψ : EuclideanSpace ℂ (Z × Database N)}
    (hψ : SupportedOn (fun p => p.1 = z ∧ p.2.erase x = I.erase x) ψ) :
    SupportedOn (fun p => p.1 = z ∧ p.2.erase x = I.erase x)
      (CompressedQuery.compression Z x ψ) := by
  have h1 : SupportedOn (fun p => p.1 = z) (CompressedQuery.compression Z x ψ) := by
    have h := compression_diagProj x (fun a => a = z) ψ
    rw [diagProj_of_supportedOn (supportedOn_mono (fun _ h => h.1) hψ)] at h
    rw [h]
    exact supportedOn_diagProj _ _
  exact supportedOn_and h1
    (supportedOn_compression_erase x (fun J => J = I.erase x)
      (supportedOn_mono (fun _ h => h.2) hψ))

omit [Fintype κ] in
private theorem splitW_apply (Z : Type*) (j : κ) (p : Z × DbReg s) :
    splitW s Z j p = ((p.1, fun i : {i // i ≠ j} => p.2 i), p.2 j) := rfl

omit [Fintype κ] in
private theorem splitD_apply {w : ℕ} (Aux : Type*) (j : κ)
    (p : (Aux × BasisLookup.Bits w) × DbReg s) :
    splitD s Aux j p = (((p.1.1, fun i : {i // i ≠ j} => p.2 i), p.1.2), p.2 j) := rfl

omit [Fintype κ] [DecidableEq κ] in
private theorem rest_eq_iff (j : κ) (D D' : DbReg s) :
    ((fun i : {i // i ≠ j} => D' i) = fun i : {i // i ≠ j} => D i) ↔
      ∀ i, i ≠ j → D' i = D i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i.1 i.2

/-- **Basis transitions of the compression on register `j`**: the workspace and the other
registers are kept, and register `j` only changes at the compressed point. -/
theorem supportedOn_compressAt_single (Z : Type*) [Fintype Z] (j : κ) (x : Fin (s j)) (z : Z)
    (D : DbReg s) {ψ : EuclideanSpace ℂ (Z × DbReg s)} (hψ : SupportedOn (fun p => p = (z, D)) ψ) :
    SupportedOn (fun p => p.1 = z ∧ (∀ i, i ≠ j → p.2 i = D i) ∧ (p.2 j).erase x = (D j).erase x)
      (compressAt s Z j x ψ) := by
  have h1 := supportedOn_linearLift_single (splitW s Z j) hψ
  rw [splitW_apply] at h1
  have h2 := supportedOn_compression_erase_ws x (z, fun i : {i // i ≠ j} => D i) (D j)
    (supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, rfl⟩) h1)
  intro p hp
  change (Query.linearLift (splitW s Z j)).symm _ p = 0
  rw [linearLift_symm_apply_eq]
  refine h2 _ fun h => hp ?_
  rw [splitW_apply, Prod.mk.injEq] at h
  exact ⟨h.1.1, (rest_eq_iff j D p.2).mp h.1.2, h.2⟩

/-- **Basis transitions of a forward ordinary query on register `j`**: the workspace and the
other registers are kept, and register `j` only changes at the queried point. -/
theorem supportedOn_cpQueryAt_single {w : ℕ} (Aux : Type*) [Fintype Aux] (j : κ)
    (enc : Encoding (s j) w) (x : Fin (s j)) (a : Aux) (z : BasisLookup.Bits w) (D : DbReg s)
    {ψ : EuclideanSpace ℂ ((Aux × BasisLookup.Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => p = ((a, z), D)) ψ) :
    SupportedOn (fun p => p.1.1 = a ∧ (∀ i, i ≠ j → p.2 i = D i) ∧
      (p.2 j).erase x = (D j).erase x) (cpQueryAt s Aux j enc false x ψ) := by
  have h1 := supportedOn_linearLift_single (splitD s Aux j) hψ
  rw [splitD_apply] at h1
  let Q : ((Aux × RestD s j) × BasisLookup.Bits w) × Database (s j) → Prop :=
    fun p => p.1.1 = (a, fun i : {i // i ≠ j} => D i) ∧ p.2.erase x = (D j).erase x
  have hC : ∀ χ, SupportedOn Q χ →
      SupportedOn Q
        (CompressedQuery.compression ((Aux × RestD s j) × BasisLookup.Bits w) x χ) := by
    intro χ hχ
    have h := compression_diagProj x (fun b : (Aux × RestD s j) × BasisLookup.Bits w =>
      b.1 = (a, fun i : {i // i ≠ j} => D i)) χ
    rw [diagProj_of_supportedOn (supportedOn_mono (fun _ h => h.1) hχ)] at h
    have hw : SupportedOn (fun p : ((Aux × RestD s j) × BasisLookup.Bits w) × Database (s j) =>
        p.1.1 = (a, fun i : {i // i ≠ j} => D i)) (CompressedQuery.compression _ x χ) := by
      rw [h]
      exact supportedOn_diagProj _ _
    exact supportedOn_and hw (supportedOn_compression_erase x (fun J => J = (D j).erase x)
      (supportedOn_mono (fun _ h => h.2) hχ))
  have hL : ∀ χ, SupportedOn Q χ →
      SupportedOn Q (Query.linearLift (lookupBasis (Aux × RestD s j) enc x) χ) :=
    fun χ hχ p hp => hχ _ hp
  have h2 : SupportedOn Q (cpQuery (Aux × RestD s j) enc false x
      (Query.linearLift (splitD s Aux j) ψ)) := by
    simp only [cpQuery, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply]
    exact hC _ (hL _ (hC _ (supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, rfl⟩) h1)))
  intro p hp
  rw [cpQueryAt_apply, linearLift_symm_apply_eq]
  refine h2 _ fun h => hp ?_
  obtain ⟨h1', h2'⟩ := h
  rw [splitD_apply] at h1' h2'
  simp only [Prod.mk.injEq] at h1'
  exact ⟨h1'.1, (rest_eq_iff j D p.2).mp h1'.2, h2'⟩

end EraseSupport

end Transitions

section CallTransitions

omit [Fintype W] [DecidableEq W] in
/-- The forward-label call is a forward query of the label register. -/
theorem instrFor_eq_some {a : Option (Query n)} {z : ZReg n}
    {i : Σ j : Reg ℓ, Bool × Fin (regSize n ℓ j)} (h : instrFor a z = some i) :
    ∃ pt : Fin (labelMax n), i = ⟨none, false, pt⟩ := by
  unfold instrFor at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          exact ⟨_, rfl⟩
        · cases h

omit [DecidableEq W] in
/-- **Basis transitions of the exact edge calls**: they keep the algorithm register and `Z_v`, and
change the databases as the instruction allows. -/
theorem supportedOn_exactEdge_single (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p = ((x, z), D)) ψ) :
    SupportedOn (fun p => p.1.1 = x ∧ p.1.2.1 = z.1 ∧ Near (regSize n ℓ) (instrEdge x z.1) D p.2)
      (exactEdge n ℓ W ψ) := by
  have h := supportedOn_conjLift_single layEdge (exactQueryC (s := regSize n ℓ)
      (Aux := QB n W × ZWord n) (zEnc n ℓ) fun p => instrEdge p.1 p.2)
    (fun y p => p.1.1 = y.1.1 ∧ Near (regSize n ℓ) (instrEdge y.1.1.1 y.1.1.2) y.2 p.2)
    (fun y _ hψ => supportedOn_exactQueryC (zEnc n ℓ) (fun p => instrEdge p.1 p.2) y.1.1 y.2
      (supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, rfl⟩) hψ)) ((x, z), D) hψ
  refine supportedOn_mono ?_ h
  rintro ⟨⟨x', z'⟩, D'⟩ ⟨h1, h2⟩
  simp only [layEdge, Equiv.coe_fn_mk, Prod.mk.injEq] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

omit [DecidableEq W] in
/-- **Basis transitions of the ordinary edge calls**. -/
theorem supportedOn_ordEdge_single (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p = ((x, z), D)) ψ) :
    SupportedOn (fun p => p.1.1 = x ∧ p.1.2.1 = z.1 ∧ Near (regSize n ℓ) (instrEdge x z.1) D p.2)
      (ordEdge n ℓ W ψ) := by
  have h := supportedOn_conjLift_single layEdge (cpQueryC (s := regSize n ℓ)
      (Aux := QB n W × ZWord n) (zEnc n ℓ) fun p => instrEdge p.1 p.2)
    (fun y p => p.1.1 = y.1.1 ∧ Near (regSize n ℓ) (instrEdge y.1.1.1 y.1.1.2) y.2 p.2)
    (fun y _ hψ => supportedOn_cpQueryC (zEnc n ℓ) (fun p => instrEdge p.1 p.2) y.1.1 y.2
      (supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, rfl⟩) hψ)) ((x, z), D) hψ
  refine supportedOn_mono ?_ h
  rintro ⟨⟨x', z'⟩, D'⟩ ⟨h1, h2⟩
  simp only [layEdge, Equiv.coe_fn_mk, Prod.mk.injEq] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

omit [DecidableEq W] in
/-- **Basis transitions of the ordinary inverse-label calls**. -/
theorem supportedOn_ordInv_single (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p = ((x, z), D)) ψ) :
    SupportedOn (fun p => Near (regSize n ℓ) (instrInv x) D p.2) (ordInv n ℓ W ψ) := by
  have h := supportedOn_conjLift_single layInv (cpQueryC (s := regSize n ℓ)
      (Aux := QB n W × ZWord n) (zEnc n ℓ) fun p => instrInv p.1)
    (fun y p => p.1.1 = y.1.1 ∧ Near (regSize n ℓ) (instrInv y.1.1.1) y.2 p.2)
    (fun y _ hψ => supportedOn_cpQueryC (zEnc n ℓ) (fun p => instrInv p.1) y.1.1 y.2
      (supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, rfl⟩) hψ)) ((x, z), D) hψ
  exact supportedOn_mono (fun _ h => h.2) h

omit [DecidableEq W] in
private theorem supportedOn_someExt {R : Type*} [Fintype R]
    {Q : (ForAux n W × Word n) × R → Prop} {φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)}
    (hφ : SupportedOn Q φ) :
    SupportedOn (fun p => ∃ a, p.1.1.2.1 = some a ∧ Q (((p.1.1.1, p.1.1.2.2, p.1.2), a), p.2))
      (someExt φ) := by
  rintro ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩ hp
  · rfl
  · exact hφ _ fun h => hp ⟨a, rfl, h⟩

/-- **Basis transitions of the ordinary forward-label call**: the query index, the answer's
blankness, the workspace and `Z` are kept; the edge registers are kept; the label register only
changes at the queried point. -/
theorem supportedOn_ordFor_single (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p = ((x, z), D)) ψ) :
    SupportedOn (fun p => p.1.1.1 = x.1 ∧ p.1.1.2.2 = x.2.2 ∧
        (p.1.1.2.1 = none ↔ x.2.1 = none) ∧ p.1.2 = z ∧ (∀ r, r ≠ none → p.2 r = D r) ∧
        (instrFor (ℓ := ℓ) x.1 z = none → p.2 none = D none) ∧
        ∀ inv pt, instrFor (ℓ := ℓ) x.1 z = some ⟨none, inv, pt⟩ →
          (p.2 none).erase pt = (D none).erase pt)
      (ordFor n ℓ W ψ) := by
  set e := (classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))) with he
  set χ := Query.linearLift e ψ with hχ
  have e1 : ordFor n ℓ W ψ = someExt (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      (fun a => instrFor a.1 a.2.2) (someRestr χ)) +
        diagProj (fun p => p.1.1.2.1 = none) χ := rfl
  have hχs : SupportedOn (fun p => p = e ((x, z), D)) χ := supportedOn_linearLift_single e hψ
  -- the classical permutation keeps the index, the workspace, `Z` and the answer's blankness
  obtain ⟨i, a, w⟩ := x
  set a' := Equiv.optionCongr (xorPerm (classicalWord (ℓ := ℓ) i z)) a with ha'
  have hep : e (((i, a, w), z), D) = (((i, a', w), z), D) := rfl
  rw [hep] at hχs
  have hblank : (a' = none ↔ a = none) := by
    rw [ha']
    cases a <;> simp
  rw [e1]
  rcases ha : a' with _ | b
  · -- blank answer: the call is the identity
    have h0 : someRestr χ = 0 := by
      ext q
      refine hχs _ fun h => ?_
      rw [ha] at h
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
    rw [h0, map_zero, map_zero, zero_add, diagProj_of_supportedOn]
    · refine supportedOn_mono ?_ hχs
      rintro p rfl
      exact ⟨rfl, rfl, by rw [ha, ← hblank, ha], rfl, fun _ _ => rfl, fun _ => rfl,
        fun _ _ _ => rfl⟩
    · exact supportedOn_mono (fun p hp => by rw [hp]; exact ha) hχs
  · have h0 : diagProj (fun p => p.1.1.2.1 = none) χ = 0 := by
      ext p
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with hp
      · refine hχs _ fun h => ?_
        rw [h, ha] at hp
        cases hp
      · rfl
    rw [h0, add_zero]
    have hr : SupportedOn (fun q => q = (((i, w, z), b), D)) (someRestr χ) := by
      intro q hq
      refine hχs _ fun h => hq ?_
      rw [ha] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
      rcases q with ⟨⟨⟨_, _, _⟩, _⟩, _⟩
      simp_all
    have hsec := cpQueryC_sector (yEnc n ℓ) (fun a : ForAux n W => instrFor (ℓ := ℓ) a.1 a.2.2)
      (i, w, z) (supportedOn_mono (fun q hq => by rw [hq]) hr)
    rw [hsec]
    have hbl : ¬ (a = none) := by
      intro h
      rw [← hblank, ha] at h
      cases h
    rcases hi : instrFor (ℓ := ℓ) i z with _ | ins
    · refine supportedOn_mono ?_ (supportedOn_someExt hr)
      rintro ⟨⟨⟨i', a'', w'⟩, z''⟩, D'⟩ ⟨c, hc, hq⟩
      simp only [Prod.mk.injEq] at hq
      obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hq
      refine ⟨rfl, rfl, ⟨fun h => (Option.some_ne_none c (hc.symm.trans h)).elim,
        fun h => absurd h hbl⟩, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ h => ?_⟩
      cases h
    · obtain ⟨pt, rfl⟩ := instrFor_eq_some hi
      have hq := supportedOn_cpQueryAt_single (ForAux n W) (none : Reg ℓ) (yEnc n ℓ none) pt
        (i, w, z) b D hr
      refine supportedOn_mono ?_ (supportedOn_someExt hq)
      rintro ⟨⟨⟨i', a'', w'⟩, z''⟩, D'⟩ ⟨c, hc, hq1, hq2, hq3⟩
      simp only [Prod.mk.injEq] at hq1
      obtain ⟨rfl, rfl, rfl⟩ := hq1
      refine ⟨rfl, rfl, ⟨fun h => (Option.some_ne_none c (hc.symm.trans h)).elim,
        fun h => absurd h hbl⟩, rfl, hq2, (fun h => by cases h), fun inv pt' h => ?_⟩
      simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
      obtain ⟨-, rfl⟩ := h
      exact hq3

end CallTransitions

section LabelComp

/-- `basisCtrl` on a vector supported at one basis state. -/
theorem basisCtrl_single {B : Type*} [Fintype B]
    (op : B → (EuclideanSpace ℂ B →L[ℂ] EuclideanSpace ℂ B)) (b : B) {χ : EuclideanSpace ℂ B}
    (hχ : SupportedOn (fun c => c = b) χ) : basisCtrl op χ = op b χ := by
  unfold basisCtrl
  rw [sum_apply, Finset.sum_eq_single b]
  · rw [ContinuousLinearMap.comp_apply, diagProj_of_supportedOn hχ]
  · intro c _ hc
    rw [ContinuousLinearMap.comp_apply, diagProj_eq_zero_of_not hχ hc, map_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- A basis reindexing fixing `x` fixes the vectors supported at `x`. -/
theorem linearLift_single_of_fixed {X : Type*} [Fintype X] (e : Equiv.Perm X) {x : X}
    (hx : e x = x) {χ : EuclideanSpace ℂ X} (hχ : SupportedOn (fun y => y = x) χ) :
    Query.linearLift e χ = χ := by
  ext q
  rw [linearLift_apply_symm]
  by_cases hq : q = x
  · subst hq
    rw [(Equiv.symm_apply_eq e).mpr hx.symm]
  · rw [hχ q hq]
    refine hχ _ fun h => hq ?_
    rw [← hx, ← h, Equiv.apply_symm_apply]

omit [Fintype W] [DecidableEq W] in
private theorem flipReg_apply_self (j : Reg ℓ) (D : DbReg (regSize n ℓ)) :
    flipReg (n := n) j D j = (D j).inverse :=
  Function.update_self _ _ _

omit [Fintype W] [DecidableEq W] in
private theorem flipReg_apply_ne {i j : Reg ℓ} (h : i ≠ j) (D : DbReg (regSize n ℓ)) :
    flipReg (n := n) j D i = D i :=
  Function.update_of_ne h _ _

/-- **Basis transitions of the inverse compression of the label register**: the workspace and the
edge registers are kept; the label register gains at most one record. -/
theorem supportedOn_compressReg_inv_single (X : Type*) [Fintype X] (pt : Fin (labelMax n)) (x : X)
    (D : DbReg (regSize n ℓ)) {χ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hχ : SupportedOn (fun p => p = (x, D)) χ) :
    SupportedOn (fun p => p.1 = x ∧ (∀ r, r ≠ none → p.2 r = D r) ∧
      (p.2 none).size ≤ (D none).size + 1) (compressReg X (none : Reg ℓ) true pt χ) := by
  set e := (Equiv.refl X).prodCongr (flipReg (n := n) (ℓ := ℓ) none) with he
  have h1 := supportedOn_linearLift_single e hχ
  have h2 := supportedOn_compressAt_single X (s := regSize n ℓ) (none : Reg ℓ) pt x _ h1
  intro p hp
  change Query.linearLift e (compressAt (regSize n ℓ) X none pt (Query.linearLift e χ)) p = 0
  rw [linearLift_apply_symm]
  refine h2 _ fun h => hp ?_
  obtain ⟨h1', h2', h3'⟩ := h
  change (e.symm p).1 = x at h1'
  change ∀ i, i ≠ none → flipReg none p.2 i = flipReg none D i at h2'
  change (flipReg none p.2 none).erase pt = (flipReg none D none).erase pt at h3'
  rw [flipReg_apply_self, flipReg_apply_self] at h3'
  refine ⟨h1', fun r hr => ?_, ?_⟩
  · have := h2' r hr
    rwa [flipReg_apply_ne hr, flipReg_apply_ne hr] at this
  · calc (p.2 none).size = (p.2 none).inverse.size := (Database.inverse_size _).symm
      _ ≤ ((p.2 none).inverse.erase pt).size + 1 := size_le_size_erase_add_one _ _
      _ = ((D none).inverse.erase pt).size + 1 := by rw [h3']
      _ ≤ (D none).inverse.size + 1 := Nat.add_le_add_right (Database.erase_size_le _ _) 1
      _ = (D none).size + 1 := by rw [Database.inverse_size]

/-- **Basis transitions of `pC^{inv}_{lab}`**. -/
theorem supportedOn_invLabelComp_single (x : QB n W) (D : DbReg (regSize n ℓ))
    {χ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hχ : SupportedOn (fun p => p = (x, D)) χ) :
    SupportedOn (fun p => p.1 = x ∧ (∀ r, r ≠ none → p.2 r = D r) ∧
      (p.2 none).size ≤ (D none).size + 1) (invLabelComp n ℓ W χ) := by
  have triv : SupportedOn (fun p => p.1 = x ∧ (∀ r, r ≠ none → p.2 r = D r) ∧
      (p.2 none).size ≤ (D none).size + 1) χ :=
    supportedOn_mono (fun p hp => by rw [hp]; exact ⟨rfl, fun _ _ => rfl, Nat.le_succ _⟩) hχ
  unfold invLabelComp
  rw [basisCtrl_single _ (x, D) hχ]
  dsimp only
  split
  · split
    · exact supportedOn_compressReg_inv_single (QB n W) _ x D hχ
    · exact triv
  · exact triv

/-- `pC^{inv}_{lab}` is the identity on the queries without a nonzero label. -/
theorem invLabelComp_of_trivial {χ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hχ : SupportedOn (fun p => ∀ l α, queryOf p.1 = some (l, α) → l = 0) χ) :
    invLabelComp n ℓ W χ = χ := by
  refine map_eq_of_basis (invLabelComp n ℓ W) (ContinuousLinearMap.id ℂ _) _
    (fun q hq ζ hζ => ?_) hχ
  unfold invLabelComp
  rw [basisCtrl_single _ q hζ]
  split
  · rename_i l α hlα
    rw [hq l α hlα]
    rfl
  · rfl

/-- **Basis transitions of the lifted `pC^{inv}_{lab}`**: the algorithm register and `Z` are kept,
as are the edge registers; the label register gains at most one record. -/
theorem supportedOn_zLift_invLabelComp_single (x : QB n W) (z : ZReg n) (D : DbReg (regSize n ℓ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p = ((x, z), D)) ψ) :
    SupportedOn (fun p => p.1 = (x, z) ∧ (∀ r, r ≠ none → p.2 r = D r) ∧
      (p.2 none).size ≤ (D none).size + 1) (zLift (invLabelComp n ℓ W) ψ) := by
  intro p hp
  rw [zLift_apply]
  by_cases hz : p.1.2 = z
  · have hs : SupportedOn (fun q => q = (x, D)) (zSlice p.1.2 ψ) := by
      intro q hq
      rw [zSlice_apply, hz]
      refine hψ _ fun h => hq ?_
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 h.2
    refine supportedOn_invLabelComp_single x D hs _ fun h => hp ⟨Prod.ext h.1 hz, h.2⟩
  · have h0 : zSlice p.1.2 ψ = 0 := by
      ext q
      rw [zSlice_apply, PiLp.zero_apply]
      exact hψ _ fun h => hz (congrArg (fun r => r.1.2) h)
    rw [h0, map_zero]
    rfl

/-- The lifted `pC^{inv}_{lab}` is the identity on the queries without a nonzero label. -/
theorem zLift_invLabelComp_of_trivial
    {η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hη : SupportedOn (fun p => ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) η) :
    zLift (invLabelComp n ℓ W) η = η := by
  ext p
  rw [zLift_apply, invLabelComp_of_trivial (fun q hq => hη _ hq)]
  rfl

/-- The lifted `pC^{inv}_{lab}` is an involution. -/
theorem zLift_invLabelComp_zLift_invLabelComp
    (η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    zLift (invLabelComp n ℓ W) (zLift (invLabelComp n ℓ W) η) = η := by
  ext p
  rw [zLift_apply, zSlice_zLift, invLabelComp_invLabelComp]
  rfl

/-- The lifted `pC^{inv}_{lab}` is a contraction. -/
theorem norm_zLift_invLabelComp_le
    (η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖zLift (invLabelComp n ℓ W) η‖ ≤ ‖η‖ :=
  norm_zLift_le (fun ζ => (norm_invLabelComp ζ).le) η

end LabelComp

section TrivialSectors

omit [DecidableEq W] in
/-- The exact edge calls are the identity where no edge is queried. -/
theorem exactEdge_of_none {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => instrEdge (ℓ := ℓ) p.1.1 p.1.2.1 = none) ψ) :
    exactEdge n ℓ W ψ = ψ := by
  refine map_eq_of_basis (exactEdge n ℓ W) (ContinuousLinearMap.id ℂ _) _
    (fun q hq χ hχ => ?_) hψ
  obtain ⟨⟨x, z⟩, D⟩ := q
  change instrEdge (ℓ := ℓ) x z.1 = none at hq
  set L := Query.linearLift (layEdge (n := n) (W := W).prodCongr
    (Equiv.refl (DbReg (regSize n ℓ)))) with hLdef
  have hL : SupportedOn (fun r => r.1.1 = (x, z.1)) (L χ) :=
    supportedOn_mono (fun r hr => by rw [hr]; rfl) (supportedOn_linearLift_single _ hχ)
  have e1 : exactEdge n ℓ W χ = L.symm (exactQueryC (zEnc n ℓ)
      (fun p : QB n W × ZWord n => instrEdge (ℓ := ℓ) p.1 p.2) (L χ)) := rfl
  have e2 : exactOpFor (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
      (instrEdge (ℓ := ℓ) x z.1) (L χ) = L χ := by
    rw [hq]
    rfl
  rw [e1, exactQueryC_sector _ _ (x, z.1) hL]
  change L.symm (exactOpFor (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
      (instrEdge (ℓ := ℓ) x z.1) (L χ)) = χ
  rw [e2, LinearIsometryEquiv.symm_apply_apply]

omit [DecidableEq W] in
/-- The ordinary edge calls are the identity where no edge is queried. -/
theorem ordEdge_of_none {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => instrEdge (ℓ := ℓ) p.1.1 p.1.2.1 = none) ψ) :
    ordEdge n ℓ W ψ = ψ := by
  refine map_eq_of_basis (ordEdge n ℓ W) (ContinuousLinearMap.id ℂ _) _
    (fun q hq χ hχ => ?_) hψ
  obtain ⟨⟨x, z⟩, D⟩ := q
  change instrEdge (ℓ := ℓ) x z.1 = none at hq
  set L := Query.linearLift (layEdge (n := n) (W := W).prodCongr
    (Equiv.refl (DbReg (regSize n ℓ)))) with hLdef
  have hL : SupportedOn (fun r => r.1.1 = (x, z.1)) (L χ) :=
    supportedOn_mono (fun r hr => by rw [hr]; rfl) (supportedOn_linearLift_single _ hχ)
  have e1 : ordEdge n ℓ W χ = L.symm (cpQueryC (zEnc n ℓ)
      (fun p : QB n W × ZWord n => instrEdge (ℓ := ℓ) p.1 p.2) (L χ)) := rfl
  have e2 : cpOpFor (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
      (instrEdge (ℓ := ℓ) x z.1) (L χ) = L χ := by
    rw [hq]
    rfl
  rw [e1, cpQueryC_sector _ _ (x, z.1) hL]
  change L.symm (cpOpFor (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
      (instrEdge (ℓ := ℓ) x z.1) (L χ)) = χ
  rw [e2, LinearIsometryEquiv.symm_apply_apply]

/-- The ordinary forward-label call is the identity on the blank answers and where neither a
forward-label query nor a classical XOR is made. -/
theorem ordFor_of_trivial {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => p.1.1.2.1 = none ∨ (instrFor (ℓ := ℓ) p.1.1.1 p.1.2 = none ∧
      classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false)) ψ) :
    ordFor n ℓ W ψ = ψ := by
  refine map_eq_of_basis (ordFor n ℓ W) (ContinuousLinearMap.id ℂ _) _
    (fun q hq χ hχ => ?_) hψ
  obtain ⟨⟨⟨i, a, w⟩, z⟩, D⟩ := q
  set e := (classicalPerm n ℓ W).prodCongr (Equiv.refl (DbReg (regSize n ℓ))) with he
  have hfix : e (((i, a, w), z), D) = (((i, a, w), z), D) := by
    change (((i, Equiv.optionCongr (xorPerm (classicalWord (ℓ := ℓ) i z)) a, w), z), D) = _
    rcases hq with hq | ⟨_, hq⟩
    · change a = none at hq
      subst hq
      rfl
    · change classicalWord (ℓ := ℓ) i z = fun _ => false at hq
      rw [hq]
      cases a with
      | none => rfl
      | some b =>
        change (((i, some (xor b fun _ => false), w), z), D) = _
        rw [xor_zero]
  have e1 : ordFor n ℓ W χ = someExt (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      (fun a => instrFor a.1 a.2.2) (someRestr (Query.linearLift e χ))) +
        diagProj (fun p => p.1.1.2.1 = none) (Query.linearLift e χ) := rfl
  rw [e1, linearLift_single_of_fixed e hfix hχ]
  have hO : cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      (fun a => instrFor a.1 a.2.2) (someRestr χ) = someRestr χ := by
    rcases ha : a with _ | b
    · have h0 : someRestr χ = 0 := by
        ext r
        refine hχ _ fun h => ?_
        rw [ha] at h
        simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      rw [h0, map_zero]
    · have hr : SupportedOn (fun r => r.1.1 = (i, w, z)) (someRestr χ) := by
        intro r hr
        refine hχ _ fun h => hr ?_
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨⟨h1, -, h3⟩, h4⟩, -⟩ := h
        exact Prod.ext h1 (Prod.ext h3 h4)
      rw [cpQueryC_sector (yEnc n ℓ) (fun a : ForAux n W => instrFor (ℓ := ℓ) a.1 a.2.2)
        (i, w, z) hr]
      rcases hq with hq | ⟨hq, -⟩
      · change a = none at hq
        rw [ha] at hq
        cases hq
      · change instrFor (ℓ := ℓ) i z = none at hq
        change cpOpFor (regSize n ℓ) (ForAux n W) (yEnc n ℓ) (instrFor (ℓ := ℓ) i z)
          (someRestr χ) = someRestr χ
        rw [hq]
        rfl
  rw [hO, someExt_someRestr_add]
  rfl

end TrivialSectors

section Sectors

omit [Fintype W] [DecidableEq W]

theorem decV_of_ne_zero {l : Label n} (hl : l ≠ 0) (zv : ZWord n) :
    decV l zv = if h : 1 ≤ bitsVal zv ∧ bitsVal zv ≤ labelMax n then
      some ⟨bitsVal zv, by omega⟩ else none := by
  unfold decV
  rw [ite_eq_right hl]

/-- Away from the entrance, `Z_v` alone determines the decoded vertex. -/
theorem decV_congr {l l' : Label n} (hl : l ≠ 0) (hl' : l' ≠ 0) (zv : ZWord n) :
    decV l zv = decV l' zv := by
  rw [decV_of_ne_zero hl, decV_of_ne_zero hl']

theorem decV_zero_word {l : Label n} (hl : l ≠ 0) : decV l (fun _ => false) = none := by
  rw [decV_of_ne_zero hl, dite_eq_right]
  intro h
  rw [bitsVal_zero] at h
  omega

theorem ptOfLabel_eq_some {l : Label n} {pt : Fin (labelMax n)} (h : ptOfLabel? l = some pt) :
    l = labelOfPt pt :=
  finSuccEquiv_eq_some.mp h

theorem exists_ptOfLabel {l : Label n} (hl : l ≠ 0) : ∃ pt, ptOfLabel? l = some pt := by
  rcases h : ptOfLabel? l with _ | pt
  · exact absurd (finSuccEquiv_eq_none.mp h) hl
  · exact ⟨pt, rfl⟩

theorem ptOfLabel_ne_zero {l : Label n} {pt : Fin (labelMax n)} (h : ptOfLabel? l = some pt) :
    l ≠ 0 := by
  rw [ptOfLabel_eq_some h]
  exact Fin.succ_ne_zero _

private theorem three_le_treeSize (hn : 1 ≤ n) : 3 ≤ treeSize n := by
  unfold treeSize
  have : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem entrance_loc : (SVert.entrance (n := n)).loc = 0 := by
  unfold SVert.loc SVert.InT1 SVert.entrance
  simp

private theorem entrance_inT1 : (SVert.entrance (n := n)).InT1 := by
  unfold SVert.InT1 SVert.entrance
  have := one_le_treeSize n
  simp only
  omega

/-- The children of the entrance lie in column `1` of `T₁`. -/
private theorem entrance_child (hn : 1 ≤ n) (r : Bool) :
    ((SVert.entrance (n := n)).child r).InT1 ∧
      ((SVert.entrance (n := n)).child r).depth = 1 := by
  have h3 := three_le_treeSize hn
  have hc : ((SVert.entrance (n := n)).child r : ℕ) = 1 + if r then 1 else 0 := by
    unfold SVert.child SVert.atLoc
    rw [entrance_loc]
    have hlt : 2 * 0 + 1 + (if r then 1 else 0) < treeSize n := by split_ifs <;> omega
    rw [dite_eq_left hlt, ite_eq_left entrance_inT1]
  have hin : ((SVert.entrance (n := n)).child r).InT1 := by
    unfold SVert.InT1
    rw [hc]
    split_ifs <;> omega
  refine ⟨hin, ?_⟩
  unfold SVert.depth SVert.loc
  rw [ite_eq_left hin, hc]
  cases r <;> decide

private theorem entrance_depth : (SVert.entrance (n := n)).depth = 0 := by
  unfold SVert.depth
  rw [entrance_loc]
  simp

private theorem labelSV_zero : labelSV? (0 : Label n) = some SVert.entrance := by
  unfold labelSV?
  have := one_le_treeSize n
  rw [dite_eq_left (by simp; omega)]
  rfl

/-- **At the entrance no edge is permuted** when `ℓ + 2 ≤ n`: its edges lie in columns `0` and `1`,
left of the middle columns `[n − ℓ, n + ℓ]`. -/
theorem edgeInstr_zero (hℓ : ℓ + 2 ≤ n) (α : Color) :
    edgeInstr (ℓ := ℓ) (0 : Label n) α = none := by
  unfold edgeInstr
  rw [labelSV_zero]
  dsimp only
  unfold edgeAt
  have hroot : (SVert.entrance (n := n)).IsRoot := entrance_loc
  have hleaf : ¬ (SVert.entrance (n := n)).IsLeaf := by
    unfold SVert.IsLeaf
    rw [entrance_depth]
    omega
  split_ifs with h1
  · rfl
  · obtain ⟨htin, htd⟩ := entrance_child (n := n) (by omega)
      (decide (α = SVert.entrance.parentColor + 2))
    set t := (SVert.entrance (n := n)).child (decide (α = SVert.entrance.parentColor + 2))
    dsimp only
    unfold edgeClassAt
    split_ifs with h2
    · unfold tailClass
      rw [dite_eq_right]
      intro h
      have hcol : t.col = 1 := by
        unfold SVert.col
        rw [ite_eq_left htin, htd]
      omega
    · dsimp only
      rw [dite_eq_right]
      intro h
      unfold edgeSet at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      have := h.2.1
      unfold SVert.IsLeaf at this
      omega

/-- The edge queries query an edge register. -/
theorem edgeInstr_fst {v : Label n} {α : Color} {i : Σ j : Reg ℓ, Bool × Fin (regSize n ℓ j)}
    (h : edgeInstr v α = some i) : ∃ b, i.1 = some b := by
  unfold edgeInstr at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split_ifs at h
        cases h
        exact ⟨_, rfl⟩

end Sectors

section SectorInstr

omit [Fintype W] [DecidableEq W]

/-- **Outside the work sectors no edge is queried** (`ℓ + 2 ≤ n`): the answer is blank, there is no
query, `v = ⊥`, the edge is unpermuted, or the query is at the entrance. -/
theorem instrEdge_eq_none_of_not_work (hℓ : ℓ + 2 ≤ n) (x : QB n W) (z : ZReg n)
    (hp : ∀ b : EdgeClass ℓ, ¬ (x.2.1.isSome ∧ ∃ l α, queryOf x = some (l, α) ∧ l ≠ 0 ∧
      ∃ v, decV l z.1 = some v ∧ ∃ inv y, edgeInstr v α = some ⟨some b, inv, y⟩)) :
    instrEdge (ℓ := ℓ) x z.1 = none := by
  obtain ⟨i, _ | a, w⟩ := x
  · rfl
  · rcases hq : queryOf ((i, some a, w) : QB n W) with _ | ⟨l, α⟩
    · unfold instrEdge
      simp only [hq]
    · rcases hd : decV l z.1 with _ | v
      · unfold instrEdge
        simp only [hq, hd]
      · have he : edgeInstr (ℓ := ℓ) v α = none := by
          by_cases hl : l = 0
          · subst hl
            have : v = 0 := by
              unfold decV at hd
              simp only [↓reduceIte, Option.some.injEq] at hd
              exact hd.symm
            subst this
            exact edgeInstr_zero hℓ α
          · rcases he : edgeInstr (ℓ := ℓ) v α with _ | ⟨j, inv, y⟩
            · rfl
            · obtain ⟨b, hb⟩ := edgeInstr_fst he
              change j = some b at hb
              subst hb
              exact absurd ⟨rfl, l, α, hq, hl, v, hd, inv, y, he⟩ (hp b)
        unfold instrEdge
        simp only [hq, hd, he]

/-- The work sectors of different classes are disjoint. -/
theorem eq_of_work_sectors {x : QB n W} {z : ZReg n} {b c : EdgeClass ℓ}
    (hb : x.2.1.isSome ∧ ∃ l α, queryOf x = some (l, α) ∧ l ≠ 0 ∧
      ∃ v, decV l z.1 = some v ∧ ∃ inv y, edgeInstr v α = some ⟨some b, inv, y⟩)
    (hc : x.2.1.isSome ∧ ∃ l α, queryOf x = some (l, α) ∧ l ≠ 0 ∧
      ∃ v, decV l z.1 = some v ∧ ∃ inv y, edgeInstr v α = some ⟨some c, inv, y⟩) : b = c := by
  obtain ⟨-, l, α, hq, -, v, hd, inv, y, he⟩ := hb
  obtain ⟨-, l', α', hq', -, v', hd', inv', y', he'⟩ := hc
  rw [hq] at hq'
  simp only [Option.some.injEq, Prod.mk.injEq] at hq'
  obtain ⟨rfl, rfl⟩ := hq'
  rw [hd] at hd'
  simp only [Option.some.injEq] at hd'
  subst hd'
  rw [he] at he'
  simp only [Option.some.injEq, Sigma.mk.injEq] at he'
  exact he'.1

/-- **The bad sectors**: away from the entrance, where the answer is blank or `v = ⊥`, no edge is
queried, and the forward-label call queries nothing and XORs nothing. -/
theorem calls_trivial_of_bad_sector (x : QB n W) (z : ZReg n)
    (hG : ¬ (x.2.1.isSome ∧ ∃ l α, queryOf x = some (l, α) ∧ l ≠ 0 ∧ decV l z.1 ≠ none))
    (h0 : ¬ ∀ l α, queryOf x = some (l, α) → l = 0) :
    instrEdge (ℓ := ℓ) x z.1 = none ∧ (x.2.1 = none ∨ (instrFor (ℓ := ℓ) x.1 z = none ∧
      classicalWord (ℓ := ℓ) x.1 z = fun _ => false)) := by
  push Not at h0
  obtain ⟨l, α, hq, hl⟩ := h0
  obtain ⟨i, _ | a, w⟩ := x
  · exact ⟨rfl, Or.inl rfl⟩
  · have hd : decV l z.1 = none := by
      by_contra hd
      exact hG ⟨rfl, l, α, hq, hl, hd⟩
    have hq' : queryOfIdx i = some (l, α) := hq
    have hn : nbZ (ℓ := ℓ) l α z = none := by
      unfold nbZ
      rw [hd]
      rfl
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · unfold instrEdge
      simp only [hq, hd]
    · unfold instrFor
      simp only [hq', hn]
    · unfold classicalWord
      simp only [hq', hn]

/-- The forward-label call never queries the point of the recorded vertex `v` (it queries
`w ≠ v`). -/
theorem instrFor_pt_ne {i : Option (Query n)} {z : ZReg n} {l : Label n} {α : Color}
    {v : Fin (labelMax n)} (hq : queryOfIdx i = some (l, α))
    (hd : decV l z.1 = some (labelOfPt v)) {inv : Bool} {pt : Fin (labelMax n)}
    (h : instrFor (ℓ := ℓ) i z = some ⟨none, inv, pt⟩) : pt ≠ v := by
  unfold instrFor at h
  rw [hq] at h
  dsimp only at h
  unfold nbZ at h
  rw [hd] at h
  dsimp only [Option.bind_some] at h
  rcases hw : nbVia (ℓ := ℓ) (fun b _ _ => decF b z.2) (labelOfPt v) α with _ | w
  · rw [hw] at h
    cases h
  · rw [hw] at h
    dsimp only [Option.map_some] at h
    split_ifs at h with hwv
    rcases hp : ptOfLabel? w with _ | p
    · rw [hp] at h
      cases h
    · rw [hp] at h
      simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
      obtain ⟨-, rfl⟩ := h
      intro hpv
      rw [hpv] at hp
      exact hwv (ptOfLabel_eq_some hp)

/-- The inverse-label instruction on a nonblank answer and a nonzero label `l = pt + 1`. -/
theorem instrInv_of {i : Option (Query n)} {a : Word n} {w : W} {l : Label n} {α : Color}
    (hq : queryOfIdx i = some (l, α)) {pt : Fin (labelMax n)} (hp : ptOfLabel? l = some pt) :
    instrInv (ℓ := ℓ) ((i, some a, w) : QB n W) = some ⟨none, true, pt⟩ := by
  unfold instrInv
  have hq' : queryOf ((i, some a, w) : QB n W) = some (l, α) := hq
  simp only [hq', hp]

end SectorInstr

/-- **The lookup `P^{inv}` on basis states**: it XORs `pinvWord` into `Z_v`. -/
theorem linearLift_pinvPerm_apply
    (χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) (x : QB n W) (z : ZReg n)
    (D : DbReg (regSize n ℓ)) :
    Query.linearLift (pinvPerm n ℓ W) χ ((x, z), D) =
      χ ((x, (BasisLookup.xor z.1 (pinvWord x D), z.2)), D) := rfl

section Records

omit [Fintype W] [DecidableEq W] in
theorem near_size_le {i : Instr (regSize n ℓ)} {D D' : DbReg (regSize n ℓ)}
    (h : Near (regSize n ℓ) i D D') (r : Reg ℓ) : (D' r).size ≤ (D r).size + 1 := by
  rcases i with _ | ⟨j, inv, x⟩
  · change D' = D at h
    rw [h]
    exact Nat.le_succ _
  · obtain ⟨h1, h2, -⟩ := h
    by_cases hr : r = j
    · subst hr
      exact h2
    · rw [h1 r hr]
      exact Nat.le_succ _

omit [Fintype W] [DecidableEq W] in
/-- The edge calls never change the label register. -/
theorem near_instrEdge_label {x : QB n W} {zv : ZWord n} {D D' : DbReg (regSize n ℓ)}
    (h : Near (regSize n ℓ) (instrEdge x zv) D D') : D' none = D none := by
  rcases hi : instrEdge (ℓ := ℓ) x zv with _ | ⟨j, inv, y⟩
  · rw [hi] at h
    change D' = D at h
    rw [h]
  · rw [hi] at h
    have hj : j ≠ none := by
      unfold instrEdge at hi
      split at hi
      · split at hi
        · obtain ⟨b, hb⟩ := edgeInstr_fst hi
          change j = some b at hb
          rw [hb]
          exact Option.some_ne_none b
        · cases hi
      · cases hi
    exact h.1 none (Ne.symm hj)

/-- An operator whose basis transitions add at most one record per register maps states with at
most `t` records per register to states with at most `t + 1`. -/
theorem supportedOn_sizes_succ {X : Type*} [Finite X]
    (T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (R : X × DbReg (regSize n ℓ) → X × DbReg (regSize n ℓ) → Prop)
    (hT : ∀ x ψ, SupportedOn (fun y => y = x) ψ → SupportedOn (R x) (T ψ))
    (hR : ∀ x y, R x y → ∀ j, (y.2 j).size ≤ (x.2 j).size + 1) {t : ℕ}
    {ψ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) (T ψ) :=
  supportedOn_mono (fun y ⟨x, hx, hxy⟩ j => (hR x y hxy j).trans (Nat.add_le_add_right (hx j) 1))
    (supportedOn_map_of_basis T R hT hψ)

omit [DecidableEq W] in
theorem sizes_exactEdge {t : ℕ} {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) (exactEdge n ℓ W ψ) :=
  supportedOn_sizes_succ _ _ (fun q _ h => supportedOn_exactEdge_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h))
    (fun _ _ h => near_size_le h.2.2) hψ

omit [DecidableEq W] in
theorem sizes_ordInv {t : ℕ} {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) (ordInv n ℓ W ψ) :=
  supportedOn_sizes_succ _ _ (fun q _ h => supportedOn_ordInv_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h))
    (fun _ _ h => near_size_le h) hψ

omit [Fintype W] [DecidableEq W] in
/-- The forward-label call changes the label register only at the queried point. -/
private theorem ordFor_label_size {x : QB n W} {z : ZReg n} {D D' : DbReg (regSize n ℓ)}
    (h1 : instrFor (ℓ := ℓ) x.1 z = none → D' none = D none)
    (h2 : ∀ inv pt, instrFor (ℓ := ℓ) x.1 z = some ⟨none, inv, pt⟩ →
      (D' none).erase pt = (D none).erase pt) : (D' none).size ≤ (D none).size + 1 := by
  rcases hi : instrFor (ℓ := ℓ) x.1 z with _ | ins
  · rw [h1 hi]
    exact Nat.le_succ _
  · obtain ⟨pt, rfl⟩ := instrFor_eq_some hi
    calc (D' none).size ≤ ((D' none).erase pt).size + 1 := size_le_size_erase_add_one _ _
      _ = ((D none).erase pt).size + 1 := by rw [h2 false pt hi]
      _ ≤ (D none).size + 1 := Nat.add_le_add_right (Database.erase_size_le _ _) 1

theorem sizes_ordFor {t : ℕ} {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) (ordFor n ℓ W ψ) := by
  refine supportedOn_sizes_succ _ _ (fun q _ h => supportedOn_ordFor_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) ?_ hψ
  rintro x y ⟨-, -, -, -, h1, h2, h3⟩ j
  rcases j with _ | b
  · exact ordFor_label_size h2 h3
  · rw [h1 (some b) (Option.some_ne_none b)]
    exact Nat.le_succ _

theorem sizes_invLabelComp {t : ℕ} {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) (invLabelComp n ℓ W ψ) := by
  refine supportedOn_sizes_succ _ _ (fun q _ h => supportedOn_invLabelComp_single q.1 q.2
    (by rwa [← Prod.mk.eta (p := q)] at h)) ?_ hψ
  rintro x y ⟨-, h1, h2⟩ j
  rcases j with _ | b
  · exact h2
  · rw [h1 (some b) (Option.some_ne_none b)]
    exact Nat.le_succ _

omit [Fintype W] [DecidableEq W] in
theorem size_le_totalSize (D : DbReg (regSize n ℓ)) (j : Reg ℓ) : (D j).size ≤ totalSize D :=
  Finset.single_le_sum (f := fun j => (D j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end Records

section InnerPair

/-- The states on which the inner pair of inverse-label compressions is close to the identity: the
query is a nonzero label `l = pt + 1`, `Z_v` holds the vertex `v + 1` with `L(v) = l`, and every
register holds at most `r` records. -/
def RecordedInv (r : ℕ) (p : (QB n W × ZReg n) × DbReg (regSize n ℓ)) : Prop :=
  ∃ l α pt v, queryOf p.1.1 = some (l, α) ∧ ptOfLabel? l = some pt ∧
    decV l p.1.2.1 = some (labelOfPt v) ∧ (p.2 none).inverse.lookup pt = some v ∧
    ∀ j, (p.2 j).size ≤ r

omit [DecidableEq W] in
theorem recordedInv_exactEdge {r : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (RecordedInv r) ψ) :
    SupportedOn (RecordedInv (r + 1)) (exactEdge n ℓ W ψ) := by
  refine supportedOn_mono ?_ (supportedOn_map_of_basis _ _ (fun q _ h =>
    supportedOn_exactEdge_single q.1.1 q.1.2 q.2
      (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) hψ)
  rintro p ⟨q, ⟨l, α, pt, v, hq, hp, hd, hlk, hs⟩, h1, h2, h3⟩
  refine ⟨l, α, pt, v, by rw [h1]; exact hq, hp, by rw [h2]; exact hd, ?_,
    fun j => (near_size_le h3 j).trans (Nat.add_le_add_right (hs j) 1)⟩
  rw [near_instrEdge_label h3]
  exact hlk

theorem recordedInv_ordFor {r : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (RecordedInv r) ψ) :
    SupportedOn (RecordedInv (r + 1)) (ordFor n ℓ W ψ) := by
  refine supportedOn_mono ?_ (supportedOn_map_of_basis _ _ (fun q _ h =>
    supportedOn_ordFor_single q.1.1 q.1.2 q.2
      (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) hψ)
  rintro p ⟨q, ⟨l, α, pt, v, hq, hp, hd, hlk, hs⟩, h1, -, -, h4, h5, h6, h7⟩
  have hq' : queryOf p.1.1 = some (l, α) := by
    change queryOfIdx p.1.1.1 = _
    rw [h1]
    exact hq
  refine ⟨l, α, pt, v, hq', hp, by rw [h4]; exact hd, ?_, ?_⟩
  · rw [lookup_inverse] at hlk ⊢
    rcases hi : instrFor (ℓ := ℓ) q.1.1.1 q.1.2 with _ | ins
    · rw [h6 hi]
      exact hlk
    · obtain ⟨pw, rfl⟩ := instrFor_eq_some hi
      have hne : v ≠ pw := (instrFor_pt_ne hq hd hi).symm
      have e1 := lookup_erase (p.2 none) pw v
      have e2 := lookup_erase (q.2 none) pw v
      rw [ite_eq_right hne] at e1 e2
      rw [← e1, h7 false pw hi, e2]
      exact hlk
  · intro j
    rcases j with _ | b
    · exact (ordFor_label_size h6 h7).trans (Nat.add_le_add_right (hs none) 1)
    · rw [h5 (some b) (Option.some_ne_none b)]
      exact (hs _).trans (Nat.le_succ _)

/-- `M₀ = cpÔ_{edge} cpO^{for}_{lab} cpÔ_{edge}` is a contraction. -/
theorem norm_M0_le (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ ≤ ‖φ‖ :=
  (norm_exactEdge_le _).trans ((norm_ordFor_le _).trans (norm_exactEdge_le _))

/-- `M₀` keeps the record `L(v) = l` read from `Z_v`, adding at most three records. -/
theorem recordedInv_M0 {r : ℕ} {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (RecordedInv r) ψ) :
    SupportedOn (RecordedInv (r + 3)) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W ψ))) :=
  recordedInv_exactEdge (recordedInv_ordFor (recordedInv_exactEdge hψ))

/-- `M₀` keeps every predicate of the query index. -/
theorem supportedOn_M0_index (P : Option (Query n) → Prop)
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => P p.1.1.1) ψ) :
    SupportedOn (fun p => P p.1.1.1) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W ψ))) := by
  have hE : ∀ χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)),
      SupportedOn (fun p => P p.1.1.1) χ →
        SupportedOn (fun p => P p.1.1.1) (exactEdge n ℓ W χ) := fun χ hχ =>
    supportedOn_mono (fun p hp => by obtain ⟨q, hq, h1, -⟩ := hp; rw [h1]; exact hq)
      (supportedOn_map_of_basis _ _ (fun q _ h => supportedOn_exactEdge_single q.1.1 q.1.2 q.2
        (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) hχ)
  have hF : ∀ χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)),
      SupportedOn (fun p => P p.1.1.1) χ →
        SupportedOn (fun p => P p.1.1.1) (ordFor n ℓ W χ) := fun χ hχ =>
    supportedOn_mono (fun p hp => by obtain ⟨q, hq, h1, -⟩ := hp; rw [h1]; exact hq)
      (supportedOn_map_of_basis _ _ (fun q _ h => supportedOn_ordFor_single q.1.1 q.1.2 q.2
        (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) hχ)
  exact hE _ (hF _ (hE _ hψ))

/-- `M₀` is the identity on the bad sectors. -/
theorem M0_of_bad {η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hη : SupportedOn (fun p => ¬ (p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧
      l ≠ 0 ∧ decV l p.1.2.1 ≠ none) ∧ ¬ ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) η) :
    exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W η)) = η := by
  have h := supportedOn_mono
    (fun p hp => calls_trivial_of_bad_sector (ℓ := ℓ) p.1.1 p.1.2 hp.1 hp.2) hη
  have hE : exactEdge n ℓ W η = η := exactEdge_of_none (supportedOn_mono (fun _ h => h.1) h)
  rw [hE, ordFor_of_trivial (supportedOn_mono (fun _ h => h.2) h), hE]

/-- A nonzero coordinate of a vector supported on `P` satisfies `P`. -/
theorem prop_of_supportedOn_ne_zero {X : Type*} {P : X → Prop} {ψ : EuclideanSpace ℂ X}
    (h : SupportedOn P ψ) {x : X} (hx : ψ x ≠ 0) : P x :=
  by_contra fun hn => hx (h x hn)

/-- Pythagoras over the fibers of a map. -/
theorem norm_sq_sum_fiber {X K : Type*} [Fintype X] [Fintype K] (κ : X → K)
    (f : K → EuclideanSpace ℂ X) (hf : ∀ k, SupportedOn (fun p => κ p = k) (f k)) :
    ‖∑ k, f k‖ ^ 2 = ∑ k, ‖f k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hz : ∀ k, k ≠ κ p → f k p = 0 := fun k hk => hf k p (Ne.symm hk)
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (κ p) (fun k _ hk => hz k hk)
    (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single (κ p)
    (fun k _ hk => by rw [hz k hk, norm_zero, sq, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

private theorem sum_diagProj_fst {X R : Type*} [Fintype X] [Fintype R]
    (ζ : EuclideanSpace ℂ (X × R)) : ∑ x, diagProj (fun q : X × R => q.1 = x) ζ = ζ := by
  ext p
  simp [WithLp.ofLp_sum, diagProj_apply]

private theorem norm_diagProj_le' {X : Type*} [Fintype X] (S : X → Prop)
    (ψ : EuclideanSpace ℂ X) : ‖diagProj S ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagProj_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, sq, zero_mul]
    positivity

/-- On a block with a nonzero label `l = pt + 1`, `pC^{inv}_{lab}` is the inverse compression of the
label register at `pt`. -/
theorem invLabelComp_eq_compressReg {x : QB n W} {l : Label n} {α : Color}
    (hq : queryOf x = some (l, α)) {pt : Fin (labelMax n)} (hp : ptOfLabel? l = some pt)
    {χ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hχ : SupportedOn (fun q => q.1 = x) χ) :
    invLabelComp n ℓ W χ = compressReg (QB n W) (none : Reg ℓ) true pt χ := by
  refine map_eq_of_basis _ _ _ (fun q hqx ζ hζ => ?_) hχ
  unfold invLabelComp
  rw [basisCtrl_single _ q hζ]
  rw [show queryOf q.1 = some (l, α) by rw [hqx]; exact hq]
  dsimp only
  rw [hp]

/-- **[WT26, Proposition 2.6]** for the inverse compression of the label register: if the
preimage `L⁻¹(pt) = v` is fixed on the support,
`‖(F pC_{pt} F − 1) χ‖ ≤ (2/(M − r + 1))^{1/2} ‖χ‖`. -/
theorem norm_compressReg_inv_sub_le {X : Type*} [Fintype X] (pt : Fin (labelMax n)) (r : ℕ)
    (v : Fin (labelMax n)) (χ : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))
    (hχ : ∀ a D, χ (a, D) ≠ 0 → (D none).inverse.lookup pt = some v ∧ (D none).size ≤ r) :
    ‖compressReg X (none : Reg ℓ) true pt χ - χ‖ ≤
      Real.sqrt (2 / ((labelMax n - r + 1 : ℕ) : ℝ)) * ‖χ‖ := by
  set e := (Equiv.refl X).prodCongr (flipReg (n := n) (ℓ := ℓ) none) with he
  have hinv : Function.Involutive e := fun q => by
    change (q.1, flipReg none (flipReg none q.2)) = q
    rw [show flipReg (n := n) (ℓ := ℓ) none (flipReg none q.2) =
      flipReg none ((flipReg none).symm q.2) from rfl, Equiv.apply_symm_apply]
  have hF : ∀ φ, Query.linearLift e (Query.linearLift e φ) = φ :=
    CompressedQuery.linearLift_involutive e hinv
  have e1 : compressReg X (none : Reg ℓ) true pt χ - χ = Query.linearLift e
      (compressAt (regSize n ℓ) X none pt (Query.linearLift e χ) - Query.linearLift e χ) := by
    rw [map_sub, hF]
    rfl
  rw [e1, LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (Query.linearLift e) χ]
  refine norm_compressAt_sub_le (s := regSize n ℓ) (none : Reg ℓ) pt r (fun _ => v) _ ?_
  intro a D hD
  obtain ⟨h1, h2⟩ := hχ a (flipReg none D) hD
  rw [flipReg_apply_self, Database.inverse_inverse] at h1
  rw [flipReg_apply_self, Database.inverse_size] at h2
  exact ⟨h1, h2⟩

/-- **[WT26, Proposition 2.6]** for `pC^{inv}_{lab}` on one value of `Z`: if every component has a
nonzero label `l = pt + 1` with `L⁻¹(l) = v` (the same `v` throughout) and at most `r` label
records, then `‖(pC^{inv}_{lab} − 1) ζ‖ ≤ (2/(M − r + 1))^{1/2} ‖ζ‖`. -/
theorem norm_invLabelComp_sub_le (r : ℕ) (v : Fin (labelMax n))
    (ζ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)))
    (hζ : ∀ x D, ζ (x, D) ≠ 0 → ∃ l α pt, queryOf x = some (l, α) ∧ ptOfLabel? l = some pt ∧
      (D none).inverse.lookup pt = some v ∧ (D none).size ≤ r) :
    ‖invLabelComp n ℓ W ζ - ζ‖ ≤ Real.sqrt (2 / ((labelMax n - r + 1 : ℕ) : ℝ)) * ‖ζ‖ := by
  set c := Real.sqrt (2 / ((labelMax n - r + 1 : ℕ) : ℝ)) with hc
  set ζx := fun x : QB n W => diagProj (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x) ζ
    with hζx
  have hsupp : ∀ x, SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x) (ζx x) :=
    fun x => supportedOn_diagProj _ _
  have hblock : ∀ x, SupportedOn (fun q : QB n W × DbReg (regSize n ℓ) => q.1 = x)
      (invLabelComp n ℓ W (ζx x) - ζx x) := fun x =>
    supportedOn_sub (supportedOn_mono (fun _ hy => by obtain ⟨q, hq, h, -⟩ := hy; exact h.trans hq)
      (supportedOn_map_of_basis _ _ (fun q _ h => supportedOn_invLabelComp_single q.1 q.2
        (by rwa [← Prod.mk.eta (p := q)] at h)) (hsupp x))) (hsupp x)
  have hbound : ∀ x, ‖invLabelComp n ℓ W (ζx x) - ζx x‖ ≤ c * ‖ζx x‖ := by
    intro x
    by_cases hx : ∃ l α pt, queryOf x = some (l, α) ∧ ptOfLabel? l = some pt
    · obtain ⟨l, α, pt, hq, hp⟩ := hx
      rw [invLabelComp_eq_compressReg hq hp (hsupp x)]
      refine norm_compressReg_inv_sub_le pt r v _ fun a D hD => ?_
      have hax : a = x := by
        by_contra h
        exact hD (by simp [hζx, diagProj_apply, h])
      subst hax
      have hD' : ζ (a, D) ≠ 0 := by simpa [hζx, diagProj_apply] using hD
      obtain ⟨l', α', pt', hq', hp', hlk, hs⟩ := hζ a D hD'
      rw [hq] at hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨rfl, -⟩ := hq'
      rw [hp] at hp'
      cases hp'
      exact ⟨hlk, hs⟩
    · have h0 : ζx x = 0 := by
        ext q
        simp only [hζx, diagProj_apply, PiLp.zero_apply]
        split_ifs with hqx
        · by_contra hne
          obtain ⟨l, α, pt, hq, hp, -⟩ := hζ q.1 q.2 hne
          exact hx ⟨l, α, pt, hqx ▸ hq, hp⟩
        · rfl
      rw [h0, map_zero, sub_zero, norm_zero, mul_zero]
  have e1 : invLabelComp n ℓ W ζ - ζ = ∑ x, (invLabelComp n ℓ W (ζx x) - ζx x) := by
    rw [Finset.sum_sub_distrib, ← map_sum, hζx, sum_diagProj_fst]
  have h2 : ‖invLabelComp n ℓ W ζ - ζ‖ ^ 2 ≤ (c * ‖ζ‖) ^ 2 := by
    rw [e1, norm_sq_sum_fiber Prod.fst _ hblock, mul_pow]
    conv_rhs => rw [← sum_diagProj_fst ζ]
    rw [norm_sq_sum_fiber Prod.fst _ hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

/-- **[WT26, Proposition 2.6]** for the lifted `pC^{inv}_{lab}` on the states where `Z_v` records
the preimage of the queried label. -/
theorem norm_zLift_invLabelComp_sub_le (r : ℕ)
    {η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hη : SupportedOn (RecordedInv r) η) :
    ‖zLift (invLabelComp n ℓ W) η - η‖ ≤
      Real.sqrt (2 / ((labelMax n - r + 1 : ℕ) : ℝ)) * ‖η‖ := by
  refine norm_le_of_zSlice (by positivity) fun z => ?_
  rw [map_sub, zSlice_zLift]
  by_cases h : ∃ q, zSlice z η q ≠ 0
  · obtain ⟨q, hq⟩ := h
    obtain ⟨l, α, pt, v, hql, hp, hd, -, -⟩ := prop_of_supportedOn_ne_zero hη hq
    refine norm_invLabelComp_sub_le r v _ fun x D hxD => ?_
    obtain ⟨l', α', pt', v', hql', hp', hd', hlk', hs'⟩ := prop_of_supportedOn_ne_zero hη hxD
    have hvv : labelOfPt v' = labelOfPt v := by
      have e := decV_congr (ptOfLabel_ne_zero hp') (ptOfLabel_ne_zero hp) z.1
      change decV l' z.1 = some (labelOfPt v') at hd'
      change decV l z.1 = some (labelOfPt v) at hd
      rw [e, hd] at hd'
      exact (Option.some.inj hd').symm
    have : v' = v := Fin.succ_injective _ hvv
    subst this
    exact ⟨l', α', pt', hql', hp', hlk', hs' none⟩
  · push Not at h
    have h0 : zSlice z η = 0 := by
      ext q
      exact h q
    rw [h0, map_zero, sub_zero, norm_zero, mul_zero]

end InnerPair

section Assembly

/-- A three-way split of a vector along two predicates. -/
private theorem diagProj_split3 {X : Type*} [Fintype X] (A B : X → Prop)
    (ψ : EuclideanSpace ℂ X) : ψ = diagProj A ψ + diagProj (fun x => ¬ A x ∧ B x) ψ +
      diagProj (fun x => ¬ A x ∧ ¬ B x) ψ := by
  ext x
  simp only [PiLp.add_apply, diagProj_apply]
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

/-- On the queries without a nonzero label, `pC M₀ pC = M₀` (`pC` is the identity there). -/
theorem pC_M0_pC_of_trivial {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) φ) :
    zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) = exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) := by
  have hM : SupportedOn (fun p => ∀ l α, queryOf p.1.1 = some (l, α) → l = 0)
      (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))) :=
    supportedOn_M0_index (fun i => ∀ l α, queryOfIdx i = some (l, α) → l = 0) hφ
  rw [zLift_invLabelComp_of_trivial hφ, zLift_invLabelComp_of_trivial hM]

/-- On the bad sectors, `pC M₀ pC = M₀` (`M₀` is the identity there and `pC² = 1`). -/
theorem pC_M0_pC_of_bad {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (fun p => ¬ (p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧
      l ≠ 0 ∧ decV l p.1.2.1 ≠ none) ∧ ¬ ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) φ) :
    zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) = exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) := by
  have hφ' : SupportedOn (fun p => ¬ (p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧
      l ≠ 0 ∧ decV l p.1.2.1 ≠ none) ∧ ¬ ∀ l α, queryOf p.1.1 = some (l, α) → l = 0)
      (zLift (invLabelComp n ℓ W) φ) :=
    supportedOn_mono (fun y hy => by obtain ⟨q, hq, h, -⟩ := hy; rw [h]; exact hq)
      (supportedOn_map_of_basis _ _ (fun q _ h =>
        supportedOn_zLift_invLabelComp_single q.1.1 q.1.2 q.2
        (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) hφ)
  rw [M0_of_bad hφ', M0_of_bad hφ, zLift_invLabelComp_zLift_invLabelComp]

/-- On states recording `L⁻¹(l)` in `Z_v`, `‖(pC M₀ pC − M₀) φ‖ ≤ 2 (2/(M − r − 2))^{1/2} ‖φ‖`
(Proposition 2.6 before and after `M₀`, which keeps the record). -/
theorem norm_pC_M0_pC_sub_le_of_recorded (r : ℕ)
    {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (RecordedInv r) φ) :
    ‖zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) - exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ ≤
      2 * Real.sqrt (2 / ((labelMax n - (r + 3) + 1 : ℕ) : ℝ)) * ‖φ‖ := by
  have hGr : SupportedOn (RecordedInv (r + 3)) φ := supportedOn_mono
    (fun _ ⟨l, α, pt, v, h1, h2, h3, h4, h5⟩ => ⟨l, α, pt, v, h1, h2, h3, h4,
      fun j => (h5 j).trans (Nat.le_add_right _ _)⟩) hφ
  have e : zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) - exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) =
      zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ - φ)))) +
      (zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))) -
        exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))) := by
    simp only [map_sub]
    abel
  have h1 : ‖zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ - φ))))‖ ≤
      Real.sqrt (2 / ((labelMax n - (r + 3) + 1 : ℕ) : ℝ)) * ‖φ‖ :=
    (norm_zLift_invLabelComp_le _).trans
      ((norm_M0_le _).trans (norm_zLift_invLabelComp_sub_le (r + 3) hGr))
  have h2 : ‖zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))) -
        exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ ≤
      Real.sqrt (2 / ((labelMax n - (r + 3) + 1 : ℕ) : ℝ)) * ‖φ‖ :=
    (norm_zLift_invLabelComp_sub_le (r + 3) (recordedInv_M0 hφ)).trans
      (mul_le_mul_of_nonneg_left (norm_M0_le _) (Real.sqrt_nonneg _))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Removing the inner pair of inverse-label compressions** ([WT26, proof of Lemma 3.8]): if the
good part of `φ` (nonblank answer, nonzero label, `v ≠ ⊥`) records `L⁻¹(l)` in `Z_v`, then
`‖(pC M₀ pC − M₀) φ‖ ≤ 2 (2/(M − r − 2))^{1/2} ‖φ‖`; on the other sectors `pC M₀ pC = M₀`. -/
theorem norm_pC_M0_pC_sub_le (r : ℕ)
    {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hφ : SupportedOn (RecordedInv r) (diagProj (fun p => p.1.1.2.1.isSome ∧
      ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧ decV l p.1.2.1 ≠ none) φ)) :
    ‖zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) - exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))‖ ≤
      2 * Real.sqrt (2 / ((labelMax n - (r + 3) + 1 : ℕ) : ℝ)) * ‖φ‖ := by
  have hsplit := diagProj_split3 (fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) =>
    p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧ decV l p.1.2.1 ≠ none)
    (fun p => ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) φ
  have h0 := pC_M0_pC_of_trivial (supportedOn_mono (fun _ h => h.2)
    (supportedOn_diagProj (fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) =>
      ¬ (p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧ decV l p.1.2.1 ≠ none) ∧
        ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) φ))
  have hB := pC_M0_pC_of_bad (supportedOn_diagProj (fun p : (QB n W × ZReg n) ×
    DbReg (regSize n ℓ) => ¬ (p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧
      decV l p.1.2.1 ≠ none) ∧ ¬ ∀ l α, queryOf p.1.1 = some (l, α) → l = 0) φ)
  rw [← sub_eq_zero] at h0 hB
  set F := zLift (invLabelComp n ℓ W) ∘L (exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W) ∘L
    zLift (invLabelComp n ℓ W) - exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W with hF
  have hFa : ∀ χ, F χ = zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W
      (exactEdge n ℓ W (zLift (invLabelComp n ℓ W) χ)))) -
        exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W χ)) := fun _ => rfl
  rw [← hFa] at h0 hB ⊢
  have e : F φ = F (diagProj (fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) =>
      p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧
        decV l p.1.2.1 ≠ none) φ) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, h0, hB, add_zero, add_zero]
  rw [e, hFa]
  exact (norm_pC_M0_pC_sub_le_of_recorded r hφ).trans
    (mul_le_mul_of_nonneg_left (norm_diagProj_le' _ _) (by positivity))

section Decomposition

private theorem diagProj_idem {X : Type*} [Fintype X] (S : X → Prop) (ψ : EuclideanSpace ℂ X) :
    diagProj S (diagProj S ψ) = diagProj S ψ :=
  diagProj_of_supportedOn (supportedOn_diagProj _ _)

/-- Projectors onto disjoint predicates add up to the projector onto their union. -/
private theorem sum_diagProj_disjoint {X K : Type*} [Fintype X] [Fintype K] (P : K → X → Prop)
    (hP : ∀ b c x, P b x → P c x → b = c) (ψ : EuclideanSpace ℂ X) :
    ∑ b, diagProj (P b) ψ = diagProj (fun x => ∃ b, P b x) ψ := by
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply, diagProj_apply]
  by_cases h : ∃ b, P b x
  · obtain ⟨b, hb⟩ := h
    rw [ite_eq_left ⟨b, hb⟩, Finset.sum_eq_single b]
    · rw [diagProj_apply, ite_eq_left hb]
    · intro c _ hc
      rw [diagProj_apply, ite_eq_right fun h => hc (hP c b x h hb)]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [diagProj_apply, ite_eq_right fun hb => h ⟨b, hb⟩]

variable (S : (QB n W × ZReg n) × DbReg (regSize n ℓ) → Prop)
  (hS : ∀ p q : (QB n W × ZReg n) × DbReg (regSize n ℓ), p.1.1.1 = q.1.1.1 →
    (p.1.1.2.1 = none ↔ q.1.1.2.1 = none) → p.1.2.1 = q.1.2.1 → (S p ↔ S q))

include hS

omit [DecidableEq W] in
theorem exactEdge_diagProj (χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    exactEdge n ℓ W (diagProj S χ) = diagProj S (exactEdge n ℓ W χ) :=
  map_diagProj_of_basis _ _ (fun q _ h => supportedOn_exactEdge_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) S
    (fun _ _ ⟨h1, h2, _⟩ => hS _ _ (by rw [h1]) (by rw [h1]) h2) χ

omit [DecidableEq W] in
theorem ordEdge_diagProj (χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ordEdge n ℓ W (diagProj S χ) = diagProj S (ordEdge n ℓ W χ) :=
  map_diagProj_of_basis _ _ (fun q _ h => supportedOn_ordEdge_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) S
    (fun _ _ ⟨h1, h2, _⟩ => hS _ _ (by rw [h1]) (by rw [h1]) h2) χ

theorem ordFor_diagProj (χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ordFor n ℓ W (diagProj S χ) = diagProj S (ordFor n ℓ W χ) :=
  map_diagProj_of_basis _ _ (fun q _ h => supportedOn_ordFor_single q.1.1 q.1.2 q.2
    (by rwa [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := q.1)] at h)) S
    (fun _ _ ⟨h1, _, h3, h4, _⟩ => hS _ _ h1 h3 (by rw [h4])) χ

/-- The difference of the two edge-call sandwiches keeps every sector of the query index, the
answer's blankness and `Z_v`. -/
theorem edgeSandwich_diagProj
    (χ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    (exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
        ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W) (diagProj S χ) =
      diagProj S ((exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
        ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W) χ) := by
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    exactEdge_diagProj S hS, ordEdge_diagProj S hS, ordFor_diagProj S hS, map_sub]

end Decomposition

/-- **The decomposition into local terms** ([WT26, proof of Lemma 3.8]): for `ℓ + 2 ≤ n`,
`cpÔ_{edge} cpO^{for}_{lab} cpÔ_{edge} − cpO_{edge} cpO^{for}_{lab} cpO_{edge} = ∑_b Δ_b`; outside
the work sectors both edge calls are the identity. -/
theorem sum_deltaOp_apply (hℓ : ℓ + 2 ≤ n)
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ∑ b, deltaOp n W b φ = exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
      ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ)) := by
  set Dop := exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
    ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W with hDop
  change ∑ b, deltaOp n W b φ = Dop φ
  set work : EdgeClass ℓ → (QB n W × ZReg n) × DbReg (regSize n ℓ) → Prop := fun b p =>
    p.1.1.2.1.isSome ∧ ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧
      ∃ v, decV l p.1.2.1 = some v ∧ ∃ inv x, edgeInstr v α = some ⟨some b, inv, x⟩ with hwork
  have hworkS : ∀ b, ∀ p q : (QB n W × ZReg n) × DbReg (regSize n ℓ), p.1.1.1 = q.1.1.1 →
      (p.1.1.2.1 = none ↔ q.1.1.2.1 = none) → p.1.2.1 = q.1.2.1 → (work b p ↔ work b q) := by
    intro b p q h1 h2 h3
    have hb : p.1.1.2.1.isSome = q.1.1.2.1.isSome := by
      rcases hp : p.1.1.2.1 with _ | _ <;> rcases hq : q.1.1.2.1 with _ | _ <;> simp_all
    have hq : queryOf p.1.1 = queryOf q.1.1 := by
      change queryOfIdx p.1.1.1 = queryOfIdx q.1.1.1
      rw [h1]
    simp only [hwork, hb, hq, h3]
  set U : (QB n W × ZReg n) × DbReg (regSize n ℓ) → Prop := fun p => ∃ b, work b p with hU
  have hUS : ∀ p q : (QB n W × ZReg n) × DbReg (regSize n ℓ), p.1.1.1 = q.1.1.1 →
      (p.1.1.2.1 = none ↔ q.1.1.2.1 = none) → p.1.2.1 = q.1.2.1 → (U p ↔ U q) := by
    intro p q h1 h2 h3
    simp only [hU]
    exact exists_congr fun b => hworkS b p q h1 h2 h3
  have hnU : ∀ p q : (QB n W × ZReg n) × DbReg (regSize n ℓ), p.1.1.1 = q.1.1.1 →
      (p.1.1.2.1 = none ↔ q.1.1.2.1 = none) → p.1.2.1 = q.1.2.1 → (¬ U p ↔ ¬ U q) :=
    fun p q h1 h2 h3 => not_congr (hUS p q h1 h2 h3)
  -- `Δ_b φ = Π^{work}_b (D φ)`
  have hb : ∀ b, deltaOp n W b φ = diagProj (work b) (Dop φ) := by
    intro b
    change diagProj (work b) (Dop (diagProj (work b) φ)) = _
    rw [edgeSandwich_diagProj (work b) (hworkS b), diagProj_idem]
  -- outside the work sectors the edge calls are the identity
  have hzero : Dop (diagProj (fun p => ¬ U p) φ) = 0 := by
    set χ := diagProj (fun p => ¬ U p) φ
    have hχ : SupportedOn (fun p => ¬ U p) χ := supportedOn_diagProj _ _
    have hnone : ∀ η : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)),
        SupportedOn (fun p => ¬ U p) η →
          SupportedOn (fun p => instrEdge (ℓ := ℓ) p.1.1 p.1.2.1 = none) η := fun η hη =>
      supportedOn_mono (fun p hp => instrEdge_eq_none_of_not_work hℓ p.1.1 p.1.2
        fun b hb => hp ⟨b, hb⟩) hη
    have hF : SupportedOn (fun p => ¬ U p) (ordFor n ℓ W χ) := by
      rw [← diagProj_of_supportedOn hχ, ordFor_diagProj _ hnU]
      exact supportedOn_diagProj _ _
    change exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W χ)) -
      ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W χ)) = 0
    rw [exactEdge_of_none (hnone _ hχ), ordEdge_of_none (hnone _ hχ),
      exactEdge_of_none (hnone _ hF), ordEdge_of_none (hnone _ hF), sub_self]
  have hsplit : φ = diagProj U φ + diagProj (fun p => ¬ U p) φ := by
    ext p
    simp only [PiLp.add_apply, diagProj_apply]
    by_cases h : U p
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left h, zero_add]
  simp only [hb]
  rw [sum_diagProj_disjoint work (fun b c p hb hc => eq_of_work_sectors hb hc), ← hU,
    ← edgeSandwich_diagProj U hUS]
  conv_rhs => rw [hsplit, map_add, hzero, add_zero]

end Assembly

section Lemma38

/-- **The three label replacements** ([WT26, Lemma 2.8] three times): on states with at most `t`
records per register and `4(t + 6) ≤ M`, replacing the two exact inverse-label calls and the exact
forward-label call of `cpWT^°` by ordinary ones costs at most `24/√M`. -/
theorem norm_three_label_replacements {t : ℕ} (ht : 4 * (t + 6) ≤ labelMax n)
    {ξ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hξ : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ξ) :
    ‖exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W (exactInv n ℓ W ξ)))) -
        ordInv n ℓ W (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W (ordInv n ℓ W ξ))))‖ ≤
      24 / Real.sqrt (labelMax n) * ‖ξ‖ := by
  set a := ordInv n ℓ W ξ with ha
  set b := exactEdge n ℓ W a with hb
  set d := exactEdge n ℓ W (ordFor n ℓ W b) with hd
  have ha' : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1) a := sizes_ordInv hξ
  have hb' : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1 + 1) b := sizes_exactEdge ha'
  have hd' : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t + 1 + 1 + 1 + 1) d :=
    sizes_exactEdge (sizes_ordFor hb')
  have hna : ‖a‖ ≤ ‖ξ‖ := norm_ordInv_le _
  have hnb : ‖b‖ ≤ ‖ξ‖ := (norm_exactEdge_le _).trans hna
  have hnd : ‖d‖ ≤ ‖ξ‖ := (norm_exactEdge_le _).trans ((norm_ordFor_le _).trans hnb)
  have e : exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
      (exactInv n ℓ W ξ)))) - ordInv n ℓ W d =
      exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
        (exactInv n ℓ W ξ - a)))) +
      exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W b - ordFor n ℓ W b)) +
      (exactInv n ℓ W d - ordInv n ℓ W d) := by
    simp only [map_sub]
    abel
  rw [e]
  have h1 : ‖exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
      (exactInv n ℓ W ξ - a))))‖ ≤ 8 / Real.sqrt (labelMax n) * ‖ξ‖ :=
    (norm_exactInv_le _).trans ((norm_exactEdge_le _).trans ((norm_exactFor_le _).trans
      ((norm_exactEdge_le _).trans (norm_exactInv_sub_ordInv_le (t := t) (by omega)
        fun j => supportedOn_mono (fun _ hp => hp j) hξ))))
  have h2 : ‖exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W b - ordFor n ℓ W b))‖ ≤
      8 / Real.sqrt (labelMax n) * ‖ξ‖ :=
    (norm_exactInv_le _).trans ((norm_exactEdge_le _).trans
      ((norm_exactFor_sub_ordFor_le (t := t + 1 + 1) (by omega)
        fun j => supportedOn_mono (fun _ hp => hp j) hb').trans
        (mul_le_mul_of_nonneg_left hnb (by positivity))))
  have h3 : ‖exactInv n ℓ W d - ordInv n ℓ W d‖ ≤ 8 / Real.sqrt (labelMax n) * ‖ξ‖ :=
    (norm_exactInv_sub_ordInv_le (t := t + 1 + 1 + 1 + 1) (by omega)
      fun j => supportedOn_mono (fun _ hp => hp j) hd').trans
      (mul_le_mul_of_nonneg_left hnd (by positivity))
  calc _ ≤ _ := norm_add₃_le
    _ ≤ 8 / Real.sqrt (labelMax n) * ‖ξ‖ + 8 / Real.sqrt (labelMax n) * ‖ξ‖ +
        8 / Real.sqrt (labelMax n) * ‖ξ‖ := add_le_add_three h1 h2 h3
    _ = 24 / Real.sqrt (labelMax n) * ‖ξ‖ := by ring

/-- **The state after `pC^{inv}_{lab}` and `P^{inv}`**: on the good sectors (nonblank answer,
nonzero label, `v ≠ ⊥`) `Z_v` holds `L⁻¹(l)`, read off the databases by `P^{inv}`. -/
theorem recordedInv_pinv {r : ℕ} {ψ' : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ' : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ r) ψ') :
    SupportedOn (RecordedInv r) (diagProj (fun p => p.1.1.2.1.isSome ∧
      ∃ l α, queryOf p.1.1 = some (l, α) ∧ l ≠ 0 ∧ decV l p.1.2.1 ≠ none)
      (Query.linearLift (pinvPerm n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ'))) := by
  rintro ⟨⟨⟨i, a, w⟩, z⟩, D⟩ hp
  rw [diagProj_apply]
  split_ifs with hG
  swap
  · rfl
  rw [linearLift_pinvPerm_apply, zEmb_apply]
  split_ifs with hz
  swap
  · rfl
  by_contra hne
  apply hp
  obtain ⟨hsome, l, α, hq, hl, hd⟩ := hG
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨pt, hpt⟩ := exists_ptOfLabel hl
  have hq' : queryOfIdx i = some (l, α) := hq
  have hw : pinvWord (ℓ := ℓ) ((i, some b, w) : QB n W) D =
      ordinaryAnswer (zEnc n ℓ none) (D none).inverse pt := by
    unfold pinvWord
    rw [instrInv_of hq' hpt]
    rfl
  have hz1 : z.1 = pinvWord (ℓ := ℓ) ((i, some b, w) : QB n W) D := by
    have h1 := congrArg Prod.fst hz
    change BasisLookup.xor z.1 (pinvWord ((i, some b, w) : QB n W) D) = fun _ => false at h1
    rw [← BasisLookup.xor_twice z.1 (pinvWord ((i, some b, w) : QB n W) D), h1]
    funext k
    change Bool.xor false _ = _
    rw [Bool.false_xor]
  rw [hw] at hz1
  rcases hlk : (D none).inverse.lookup pt with _ | v
  · exfalso
    apply hd
    rw [hz1]
    unfold ordinaryAnswer
    rw [hlk]
    exact decV_zero_word hl
  · have hz1' : z.1 = zEnc n ℓ none v := by
      rw [hz1]
      unfold ordinaryAnswer
      rw [hlk]
    exact ⟨l, α, pt, v, hq, hpt, by rw [hz1']; exact decV_zEnc hl v, hlk,
      prop_of_supportedOn_ne_zero hψ' hne⟩

theorem sqrt_labelMax (n : ℕ) : Real.sqrt (labelMax n) = 2 ^ n := by
  unfold labelMax
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]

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
  -- the record counts of the input
  have hψt : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t) ψ :=
    supportedOn_mono (fun p hp j => (size_le_totalSize p.2 j).trans hp) hψ
  have hξt : SupportedOn (fun p => ∀ j, (p.2 j).size ≤ t)
      (zEmb n W (DbReg (regSize n ℓ)) ψ) := fun p hp => by
    rw [zEmb_apply]
    split_ifs
    · exact hψt _ hp
    · rfl
  have hψ' := sizes_invLabelComp hψt
  -- `φ = P^{inv} pC^{inv}_{lab} I_Z ψ`
  have hpCξ : zLift (invLabelComp n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ) =
      zEmb n W (DbReg (regSize n ℓ)) (invLabelComp n ℓ W ψ) := zLift_zEmb _ _
  set φ := Query.linearLift (pinvPerm n ℓ W)
    (zLift (invLabelComp n ℓ W) (zEmb n W (DbReg (regSize n ℓ)) ψ)) with hφ
  have hφG := recordedInv_pinv hψ'
  rw [← hpCξ] at hφG
  -- rewrite the three terms
  have e1 : exactWT n ℓ W ψ = ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ)))
      (exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
        (exactInv n ℓ W (zEmb n W (DbReg (regSize n ℓ)) ψ)))))) := rfl
  have e2 : cpWT n ℓ W ψ = ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ)))
      (zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
        (ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ))))) := by
    rw [← bridge_identity]
    rfl
  have e3 : invLabelComp n ℓ W (∑ b, Tdiff n W b (invLabelComp n ℓ W ψ)) =
      ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ)))
        (zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
          (∑ b, deltaOp n W b φ))) := by
    have hT : ∀ b, Tdiff n W b (invLabelComp n ℓ W ψ) =
        ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ)))
          (Query.linearLift (pinvPerm n ℓ W) (deltaOp n W b φ)) := by
      intro b
      rw [hφ, hpCξ]
      rfl
    simp only [hT, ← map_sum]
    rw [adjoint_zEmb_zLift]
  have eO : ∀ χ, ordInv n ℓ W χ =
      zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
        (zLift (invLabelComp n ℓ W) χ)) := fun χ => by
    rw [ordInv_eq]
    rfl
  rw [e1, e2, e3, sum_deltaOp_apply hℓ, ← map_sub, ← map_sub]
  -- the inner difference
  set ξ := zEmb n W (DbReg (regSize n ℓ)) ψ with hξ
  have hO1 : ordInv n ℓ W ξ = zLift (invLabelComp n ℓ W) φ := eO ξ
  have e4 : exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
      (exactInv n ℓ W ξ)))) -
      zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
        (ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ)))) -
      zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
        (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)) -
          ordEdge n ℓ W (ordFor n ℓ W (ordEdge n ℓ W φ)))) =
      (exactInv n ℓ W (exactEdge n ℓ W (exactFor n ℓ W (exactEdge n ℓ W
        (exactInv n ℓ W ξ)))) -
        ordInv n ℓ W (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W (ordInv n ℓ W ξ))))) +
      zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
        (zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
          (zLift (invLabelComp n ℓ W) φ)))) -
          exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ)))) := by
    rw [hO1, eO]
    simp only [map_sub]
    abel
  rw [e4]
  -- the two estimates
  have hA := norm_three_label_replacements ht hξt
  have hB : ‖zLift (invLabelComp n ℓ W) (Query.linearLift (pinvPerm n ℓ W)
      (zLift (invLabelComp n ℓ W) (exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W
        (zLift (invLabelComp n ℓ W) φ)))) -
        exactEdge n ℓ W (ordFor n ℓ W (exactEdge n ℓ W φ))))‖ ≤
      2 * Real.sqrt (2 / ((labelMax n - (t + 1 + 3) + 1 : ℕ) : ℝ)) * ‖ψ‖ := by
    refine (norm_zLift_invLabelComp_le _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (norm_pC_M0_pC_sub_le (t + 1) hφG).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_zLift_invLabelComp_le _).trans (norm_zEmb _).le
  -- the constants: `√M = 2^n` and `2 (2/(M − t − 3))^{1/2} ≤ 6/2^n`
  have hM := sqrt_labelMax n
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hc : Real.sqrt (2 / ((labelMax n - (t + 1 + 3) + 1 : ℕ) : ℝ)) ≤ 3 / 2 ^ n := by
    rw [show (3 : ℝ) / 2 ^ n = Real.sqrt ((3 / 2 ^ n) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have hX : (0 : ℝ) < ((labelMax n - (t + 1 + 3) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    have hnat : 2 * labelMax n ≤ 9 * (labelMax n - (t + 1 + 3) + 1) := by omega
    have hreal : (2 : ℝ) * (labelMax n : ℝ) ≤ 9 * ((labelMax n - (t + 1 + 3) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hL : ((labelMax n : ℕ) : ℝ) = (2 ^ n) ^ 2 := by
      rw [← hM, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [div_pow, ← hL, div_le_div_iff₀ hX (by rw [hL]; positivity)]
    linarith
  refine (norm_adjoint_zEmb_le _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_zEmb] at hA
  rw [hM] at hA
  calc _ ≤ 24 / 2 ^ n * ‖ψ‖ + 2 * Real.sqrt (2 / ((labelMax n - (t + 1 + 3) + 1 : ℕ) : ℝ)) *
        ‖ψ‖ := add_le_add hA hB
    _ ≤ 24 / 2 ^ n * ‖ψ‖ + 2 * (3 / 2 ^ n) * ‖ψ‖ := by gcongr
    _ = 30 / 2 ^ n * ‖ψ‖ := by ring
end Lemma38


section Entries

variable {α β γ : Type*}

/-- Expansion of a vector in the standard basis. -/
private theorem eq_sum_single [Fintype β] [DecidableEq β] (v : EuclideanSpace ℂ β) :
    v = ∑ b, v b • EuclideanSpace.single b (1 : ℂ) := by
  ext j
  simp [WithLp.ofLp_sum, Pi.single_apply]

/-- Matrix entries of a composite. -/
theorem comp_single_apply [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ γ)
    (T : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β) (a : α) (c : γ) :
    (S ∘L T) (EuclideanSpace.single a 1) c =
      ∑ b, S (EuclideanSpace.single b 1) c * T (EuclideanSpace.single a 1) b := by
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_sum_single (T (EuclideanSpace.single a 1))]
  simp [map_sum, map_smul, WithLp.ofLp_sum, mul_comm]

/-- A basis reindexing maps basis vectors to basis vectors. -/
theorem linearLift_single [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (a : α) :
    Query.linearLift e (EuclideanSpace.single a (1 : ℂ)) = EuclideanSpace.single (e a) 1 := by
  ext b
  rw [linearLift_apply_symm]
  simp only [PiLp.single_apply, Equiv.symm_apply_eq]

/-- Coordinates of the inverse of a basis reindexing. -/
private theorem linearLift_symm_apply' [Fintype α] [Fintype β] (e : α ≃ β) (v : EuclideanSpace ℂ β)
    (a : α) :
    (Query.linearLift e).symm v a = v (e a) := by
  rw [linearLift_symm_eq, linearLift_apply_symm, Equiv.symm_symm]

/-- Coordinates of an adjoint. -/
theorem adjoint_apply_eq_inner [Fintype α] [Fintype β] [DecidableEq α]
    (B : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β) (v : EuclideanSpace ℂ β) (a : α) :
    ContinuousLinearMap.adjoint B v a = inner ℂ (B (EuclideanSpace.single a 1)) v := by
  rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left]
  simp

/-- A diagonal projector on a basis vector. -/
theorem diagProj_single [Fintype α] [DecidableEq α] (p : α → Prop) (a : α) :
    diagProj p (EuclideanSpace.single a (1 : ℂ)) =
      if p a then EuclideanSpace.single a 1 else 0 := by
  ext b
  rw [diagProj_apply]
  by_cases hb : b = a
  · subst hb
    split_ifs <;> simp
  · split_ifs <;> simp [hb]

end Entries

section Databases

variable {N : ℕ}

/-- Databases with the same lookups are equal. -/
theorem db_eq_of_lookup {A B : Database N} (h : ∀ x, A.lookup x = B.lookup x) : A = B := by
  apply Database.ext
  ext ⟨x, y⟩
  rw [← Database.lookup_eq_some, ← Database.lookup_eq_some, h]

/-- The values of `A` at the points outside `S`. -/
def outLabelsDb (S : Finset (Fin N)) (A : Database N) : Finset (Fin N) :=
  (A.edges.filter fun e => e.1 ∉ S).image Prod.snd

/-- The records of `A` on `S` and those of `B` off `S` use different values. -/
def GlueValid (S : Finset (Fin N)) (A B : Database N) : Prop :=
  ∀ e ∈ A.edges, ∀ f ∈ B.edges, e.1 ∈ S → f.1 ∉ S → e.2 ≠ f.2

/-- The database with the records of `A` on `S` and those of `B` off `S` (when they use
different values; `A` otherwise). -/
def glueDb (S : Finset (Fin N)) (A B : Database N) : Database N :=
  if h : GlueValid S A B then
    { edges := A.edges.filter (fun e => e.1 ∈ S) ∪ B.edges.filter (fun e => e.1 ∉ S)
      functional := by
        intro e f he hf hef
        simp only [Finset.mem_union, Finset.mem_filter] at he hf
        rcases he with ⟨he, heS⟩ | ⟨he, heS⟩ <;> rcases hf with ⟨hf, hfS⟩ | ⟨hf, hfS⟩
        · exact A.functional he hf hef
        · exact absurd (hef ▸ heS) hfS
        · exact absurd (hef ▸ hfS) heS
        · exact B.functional he hf hef
      injective := by
        intro e f he hf hef
        simp only [Finset.mem_union, Finset.mem_filter] at he hf
        rcases he with ⟨he, heS⟩ | ⟨he, heS⟩ <;> rcases hf with ⟨hf, hfS⟩ | ⟨hf, hfS⟩
        · exact A.injective he hf hef
        · exact absurd hef (h e he f hf heS hfS)
        · exact absurd hef.symm (h f hf e he hfS heS)
        · exact B.injective he hf hef }
  else A

theorem glueDb_lookup {S : Finset (Fin N)} {A B : Database N} (h : GlueValid S A B)
    (x : Fin N) : (glueDb S A B).lookup x = if x ∈ S then A.lookup x else B.lookup x := by
  apply Option.ext
  intro y
  rw [Database.lookup_eq_some]
  unfold glueDb
  simp only [h, ↓reduceDIte, Finset.mem_union, Finset.mem_filter]
  by_cases hx : x ∈ S <;> simp [hx, Database.lookup_eq_some]

theorem glueValid_of_outLabelsDb {S : Finset (Fin N)} {A B : Database N}
    (h : outLabelsDb S A = outLabelsDb S B) : GlueValid S A B := by
  intro e he f hf heS hfS hef
  have hf' : f.2 ∈ outLabelsDb S A := by
    rw [h]
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hfS⟩, rfl⟩
  obtain ⟨g, hg, hg2⟩ := Finset.mem_image.mp hf'
  rw [Finset.mem_filter] at hg
  exact hg.2 (A.injective he hg.1 (hef.trans hg2.symm) ▸ heS)

end Databases

section Split

variable {n ℓ : ℕ}

theorem sameOut_refl (b : EdgeClass ℓ) (I : DbReg (regSize n ℓ)) : SameOut b I I :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem sameOut_symm {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)} (h : SameOut b I J) :
    SameOut b J I :=
  ⟨fun c hc => (h.1 c hc).symm, fun x hx => (h.2 x hx).symm⟩

theorem sameOut_trans {b : EdgeClass ℓ} {I J K : DbReg (regSize n ℓ)} (h1 : SameOut b I J)
    (h2 : SameOut b J K) : SameOut b I K :=
  ⟨fun c hc => (h1.1 c hc).trans (h2.1 c hc), fun x hx => (h1.2 x hx).trans (h2.2 x hx)⟩

theorem sameIn_symm {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)} (h : SameIn b I J) :
    SameIn b J I :=
  ⟨h.1.symm, fun x hx => (h.2 x hx).symm⟩

theorem sameIn_trans {b : EdgeClass ℓ} {I J K : DbReg (regSize n ℓ)} (h1 : SameIn b I J)
    (h2 : SameIn b J K) : SameIn b I K :=
  ⟨h1.1.trans h2.1, fun x hx => (h1.2 x hx).trans (h2.2 x hx)⟩

/-- `I_b` and `I_{¬b}` determine `I`. -/
theorem eq_of_sameIn_sameOut {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)} (h1 : SameIn b I J)
    (h2 : SameOut b I J) : I = J := by
  funext j
  cases j with
  | none =>
    exact db_eq_of_lookup fun x => by
      by_cases hx : x ∈ classPts (n := n) b
      · exact h1.2 x hx
      · exact h2.2 x hx
  | some c =>
    by_cases hc : c = b
    · subst hc
      exact h1.1
    · exact h2.1 c hc

/-- Equality is decided by the inside parts when the outside parts agree. -/
theorem eq_iff_of_same {b : EdgeClass ℓ} {K L K' L' : DbReg (regSize n ℓ)} (hI : SameIn b K L)
    (hJ : SameIn b K' L') (h : SameOut b K K') (h' : SameOut b L L') : K' = K ↔ L' = L := by
  constructor
  · intro e
    subst e
    exact eq_of_sameIn_sameOut (sameIn_trans (sameIn_symm hJ) hI) (sameOut_symm h')
  · intro e
    subst e
    exact eq_of_sameIn_sameOut (sameIn_trans hJ (sameIn_symm hI)) (sameOut_symm h)

/-- The labels used outside `V_class(b)` only depend on `I_{¬b}`. -/
theorem outLabels_eq_of_sameOut {b : EdgeClass ℓ} {I J : DbReg (regSize n ℓ)}
    (h : SameOut b I J) : outLabels b I = outLabels b J := by
  unfold outLabels
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hx⟩
    refine ⟨?_, hx⟩
    rw [← Database.lookup_eq_some] at he ⊢
    rw [← h.2 x hx]
    exact he
  · rintro ⟨he, hx⟩
    refine ⟨?_, hx⟩
    rw [← Database.lookup_eq_some] at he ⊢
    rw [h.2 x hx]
    exact he

/-- The registers with `I_b` from `A` and `I_{¬b}` from `B`. -/
def glueReg (b : EdgeClass ℓ) (A B : DbReg (regSize n ℓ)) : DbReg (regSize n ℓ) := fun j =>
  match j with
  | none => glueDb (classPts (n := n) b) (A none) (B none)
  | some c => if c = b then A (some c) else B (some c)

theorem sameIn_glueReg {b : EdgeClass ℓ} {A B : DbReg (regSize n ℓ)}
    (hv : outLabels b A = outLabels b B) : SameIn b A (glueReg b A B) := by
  refine ⟨?_, fun x hx => ?_⟩
  · change A (some b) = if b = b then A (some b) else B (some b)
    rw [ite_eq_left rfl]
  · change (A none).lookup x = (glueDb (classPts (n := n) b) (A none) (B none)).lookup x
    rw [glueDb_lookup (glueValid_of_outLabelsDb hv), ite_eq_left hx]

theorem sameOut_glueReg {b : EdgeClass ℓ} {A B : DbReg (regSize n ℓ)}
    (hv : outLabels b A = outLabels b B) : SameOut b B (glueReg b A B) := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · change B (some c) = if c = b then A (some c) else B (some c)
    rw [ite_eq_right hc]
  · change (B none).lookup x = (glueDb (classPts (n := n) b) (A none) (B none)).lookup x
    rw [glueDb_lookup (glueValid_of_outLabelsDb hv), ite_eq_right hx]

/-- The reindexing of the intermediate databases in a composite. -/
theorem glueReg_facts {b : EdgeClass ℓ} {K L K' : DbReg (regSize n ℓ)} (hK : SameOut b K K')
    (hout : outLabels b K = outLabels b L) :
    SameIn b K' (glueReg b K' L) ∧ SameOut b L (glueReg b K' L) ∧
      glueReg b (glueReg b K' L) K = K' := by
  have hv : outLabels b K' = outLabels b L := (outLabels_eq_of_sameOut hK).symm.trans hout
  have h1 := sameIn_glueReg hv
  have h2 := sameOut_glueReg hv
  have hv' : outLabels b (glueReg b K' L) = outLabels b K :=
    (outLabels_eq_of_sameOut h2).symm.trans hout.symm
  refine ⟨h1, h2, (eq_of_sameIn_sameOut (b := b) ?_ ?_).symm⟩
  · exact sameIn_trans h1 (sameIn_glueReg hv')
  · exact sameOut_trans (sameOut_symm hK) (sameOut_glueReg hv')

end Split

section Locality

variable {n ℓ : ℕ}

/-- **Local columns**: the columns `c K` (one for each database state `K` of the source) vanish
off the output sector `sy` and unless `K'_{¬b} = K_{¬b}`, and their entries only depend on `K_b`,
`K'_b` and the labels used by `K` outside `b`. -/
structure ColsLocal (b : EdgeClass ℓ) {Y : Type*} (sy : Y → Prop)
    (c : DbReg (regSize n ℓ) → EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))) : Prop where
  sector : ∀ K y K', ¬ sy y → c K (y, K') = 0
  out : ∀ K y K', ¬ SameOut b K K' → c K (y, K') = 0
  congr : ∀ K L y K' L', SameIn b K L → SameIn b K' L' → SameOut b K K' → SameOut b L L' →
    outLabels b K = outLabels b L → c K (y, K') = c L (y, L')

/-- **Locality of an operator for class `b`** on the source sector `sx`, with values in the
sector `sy`. -/
def LocalOn (b : EdgeClass ℓ) {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq (X × DbReg (regSize n ℓ))] (sx : X → Prop) (sy : Y → Prop)
    (T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))) : Prop :=
  ∀ x, sx x → ColsLocal b sy fun K => T (EuclideanSpace.single (x, K) 1)

variable {b : EdgeClass ℓ} {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq (X × DbReg (regSize n ℓ))]

/-- Locality is closed under composition. -/
theorem LocalOn.comp [DecidableEq (Y × DbReg (regSize n ℓ))] {sx : X → Prop} {sy : Y → Prop}
    {sz : Z → Prop}
    {S : EuclideanSpace ℂ (Y × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Z × DbReg (regSize n ℓ))}
    {T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))}
    (hS : LocalOn b sy sz S) (hT : LocalOn b sx sy T) : LocalOn b sx sz (S ∘L T) := by
  intro x hx
  have hTx := hT x hx
  have hent : ∀ K z K'', (S ∘L T) (EuclideanSpace.single (x, K) 1) (z, K'') =
      ∑ y, ∑ K', S (EuclideanSpace.single (y, K') 1) (z, K'') *
        T (EuclideanSpace.single (x, K) 1) (y, K') := by
    intro K z K''
    rw [comp_single_apply, Fintype.sum_prod_type]
  refine ⟨fun K z K'' hz => ?_, fun K z K'' hK => ?_, fun K L z K'' L'' hKL hKL'' hK hL hout => ?_⟩
  · rw [hent]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun K' _ => ?_
    by_cases hy : sy y
    · rw [(hS y hy).sector K' z K'' hz, zero_mul]
    · rw [hTx.sector K y K' hy, mul_zero]
  · rw [hent]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun K' _ => ?_
    by_cases hy : sy y
    · by_cases h1 : SameOut b K K'
      · rw [(hS y hy).out K' z K'' (fun h2 => hK (sameOut_trans h1 h2)), zero_mul]
      · rw [hTx.out K y K' h1, mul_zero]
    · rw [hTx.sector K y K' hy, mul_zero]
  · rw [hent, hent]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : sy y
    · have e1 := Finset.sum_filter_of_ne (s := Finset.univ) (p := fun K' => SameOut b K K')
        (f := fun K' => S (EuclideanSpace.single (y, K') 1) (z, K'') *
          T (EuclideanSpace.single (x, K) 1) (y, K')) (fun K' _ hne => by
          by_contra h
          exact hne (by rw [hTx.out K y K' h, mul_zero]))
      have e2 := Finset.sum_filter_of_ne (s := Finset.univ) (p := fun L' => SameOut b L L')
        (f := fun L' => S (EuclideanSpace.single (y, L') 1) (z, L'') *
          T (EuclideanSpace.single (x, L) 1) (y, L')) (fun L' _ hne => by
          by_contra h
          exact hne (by rw [hTx.out L y L' h, mul_zero]))
      rw [← e1, ← e2]
      refine Finset.sum_nbij' (fun K' => glueReg b K' L) (fun L' => glueReg b L' K) ?_ ?_ ?_ ?_ ?_
      · intro K' hK'
        rw [Finset.mem_filter] at hK' ⊢
        exact ⟨Finset.mem_univ _, (glueReg_facts hK'.2 hout).2.1⟩
      · intro L' hL'
        rw [Finset.mem_filter] at hL' ⊢
        exact ⟨Finset.mem_univ _, (glueReg_facts hL'.2 hout.symm).2.1⟩
      · intro K' hK'
        rw [Finset.mem_filter] at hK'
        exact (glueReg_facts hK'.2 hout).2.2
      · intro L' hL'
        rw [Finset.mem_filter] at hL'
        exact (glueReg_facts hL'.2 hout.symm).2.2
      · intro K' hK'
        rw [Finset.mem_filter] at hK'
        obtain ⟨g1, g2, -⟩ := glueReg_facts hK'.2 hout
        have hout' : outLabels b K' = outLabels b (glueReg b K' L) :=
          (outLabels_eq_of_sameOut hK'.2).symm.trans (hout.trans (outLabels_eq_of_sameOut g2))
        rw [hTx.congr K L y K' _ hKL g1 hK'.2 g2 hout,
          (hS y hy).congr K' _ z K'' L'' g1 hKL'' (sameOut_trans (sameOut_symm hK'.2) hK)
            (sameOut_trans (sameOut_symm g2) hL) hout']
    · refine Finset.sum_congr rfl fun K' _ => ?_
      rw [hTx.sector K y K' hy, hTx.sector L y _ hy, mul_zero, mul_zero]

/-- Locality is closed under sums. -/
theorem LocalOn.add {sx : X → Prop} {sy : Y → Prop}
    {S T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))}
    (hS : LocalOn b sx sy S) (hT : LocalOn b sx sy T) : LocalOn b sx sy (S + T) := by
  intro x hx
  refine ⟨fun K y K' hy => ?_, fun K y K' hK => ?_, fun K L y K' L' h1 h2 h3 h4 h5 => ?_⟩
  · simp [(hS x hx).sector K y K' hy, (hT x hx).sector K y K' hy]
  · simp [(hS x hx).out K y K' hK, (hT x hx).out K y K' hK]
  · simp [(hS x hx).congr K L y K' L' h1 h2 h3 h4 h5, (hT x hx).congr K L y K' L' h1 h2 h3 h4 h5]

/-- Locality is closed under differences. -/
theorem LocalOn.sub {sx : X → Prop} {sy : Y → Prop}
    {S T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))}
    (hS : LocalOn b sx sy S) (hT : LocalOn b sx sy T) : LocalOn b sx sy (S - T) := by
  intro x hx
  refine ⟨fun K y K' hy => ?_, fun K y K' hK => ?_, fun K L y K' L' h1 h2 h3 h4 h5 => ?_⟩
  · simp [(hS x hx).sector K y K' hy, (hT x hx).sector K y K' hy]
  · simp [(hS x hx).out K y K' hK, (hT x hx).out K y K' hK]
  · simp [(hS x hx).congr K L y K' L' h1 h2 h3 h4 h5, (hT x hx).congr K L y K' L' h1 h2 h3 h4 h5]

/-- **Operators acting on the workspace** (controlled by `I_b` at most) are local. -/
theorem localOn_of_diag {sx : X → Prop} {sy : Y → Prop}
    {T : EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))}
    (g : Y → X → DbReg (regSize n ℓ) → ℂ)
    (hT : ∀ x K y K', T (EuclideanSpace.single (x, K) 1) (y, K') = if K' = K then g y x K else 0)
    (hs : ∀ x y K, sx x → g y x K ≠ 0 → sy y)
    (hg : ∀ x y K L, sx x → SameIn b K L → g y x K = g y x L) : LocalOn b sx sy T := by
  intro x hx
  refine ⟨fun K y K' hy => ?_, fun K y K' hK => ?_, fun K L y K' L' h1 h2 h3 h4 _ => ?_⟩
  · rw [hT]
    split_ifs
    · by_contra h
      exact hy (hs x y K hx h)
    · rfl
  · rw [hT, ite_eq_right]
    intro e
    rw [e] at hK
    exact hK (sameOut_refl b K)
  · rw [hT, hT]
    by_cases e : K' = K
    · rw [ite_eq_left e, ite_eq_left ((eq_iff_of_same h1 h2 h3 h4).mp e), hg x y K L hx h1]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e ((eq_iff_of_same h1 h2 h3 h4).mpr e'))]

end Locality

section Slices

variable {A Y Y' R R' : Type*}

private theorem auxSlice_single [DecidableEq A] [DecidableEq ((A × Y) × R)]
    [DecidableEq (Y × R)] (a a' : A) (y : Y) (r : R) :
    auxSlice (EuclideanSpace.single ((a, y), r) (1 : ℂ)) a' =
      if a' = a then EuclideanSpace.single (y, r) 1 else 0 := by
  ext ⟨y'', r''⟩
  by_cases ha : a' = a
  · subst ha
    simp [auxSlice, PiLp.single_apply]
  · simp [auxSlice, ha]

/-- Entries of an operator acting slice by slice on the auxiliary register `A`. -/
theorem single_apply_of_auxSlice [DecidableEq A]
    [DecidableEq ((A × Y) × R)] [DecidableEq (Y × R)]
    (U : EuclideanSpace ℂ ((A × Y) × R) → EuclideanSpace ℂ ((A × Y') × R'))
    (G : EuclideanSpace ℂ (Y × R) → EuclideanSpace ℂ (Y' × R')) (hG0 : G 0 = 0)
    (hU : ∀ ψ a, auxSlice (U ψ) a = G (auxSlice ψ a)) (a a' : A) (y : Y) (y' : Y') (r : R)
    (r' : R') :
    U (EuclideanSpace.single ((a, y), r) 1) ((a', y'), r') =
      if a' = a then G (EuclideanSpace.single (y, r) 1) (y', r') else 0 := by
  have h := congrArg (fun φ : EuclideanSpace ℂ (Y' × R') => φ (y', r'))
    (hU (EuclideanSpace.single ((a, y), r) 1) a')
  rw [auxSlice_single] at h
  change U (EuclideanSpace.single ((a, y), r) 1) ((a', y'), r') = _ at h
  rw [h]
  split_ifs
  · rfl
  · rw [hG0]
    rfl

private theorem auxSlice_add (ψ φ : EuclideanSpace ℂ ((A × Y) × R)) (a : A) :
    auxSlice (ψ + φ) a = auxSlice ψ a + auxSlice φ a :=
  rfl

private theorem auxSlice_sub (ψ φ : EuclideanSpace ℂ ((A × Y) × R)) (a : A) :
    auxSlice (ψ - φ) a = auxSlice ψ a - auxSlice φ a :=
  rfl

/-- `I_s†` acts slice by slice on the workspace. -/
theorem auxSlice_adjoint_iso [Fintype A] [Fintype Y] {s : ℕ}
    (ψ : EuclideanSpace ℂ ((A × Y) × Database s)) (a : A) :
    auxSlice (ContinuousLinearMap.adjoint (iso (A × Y) s).toContinuousLinearMap ψ) a =
      ContinuousLinearMap.adjoint
        (HiddenIsometry.onOracle Y (PolarEmbedding.candidate s)).toContinuousLinearMap
        (auxSlice ψ a) := by
  ext ⟨y, π⟩
  change (ContinuousLinearMap.adjoint (iso (A × Y) s).toContinuousLinearMap ψ) ((a, y), π) =
    _
  rw [adjoint_apply_eq_inner, adjoint_apply_eq_inner]
  simp only [LinearIsometry.coe_toContinuousLinearMap]
  have hI : ∀ a' y' D, iso (A × Y) s (EuclideanSpace.single ((a, y), π) 1) ((a', y'), D) =
      if a' = a then HiddenIsometry.onOracle Y (PolarEmbedding.candidate s)
        (EuclideanSpace.single (y, π) 1) (y', D) else 0 :=
    fun a' y' D => single_apply_of_auxSlice (iso (A × Y) s) _ (map_zero _)
      (fun ψ a => auxSlice_iso ψ a) a a' y y' π D
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, hI]
  rw [Finset.sum_eq_single a]
  · simp [auxSlice]
  · intro a' _ ha'
    simp [ha']
  · simp

end Slices

section ExactSlice

variable {s w : ℕ}

/-- The slice action of the exact compressed query, on the answer and oracle registers. -/
def exactSlice (enc : Encoding s w) (inv : Bool) (x : Fin s)
    (φ : EuclideanSpace ℂ (Bits w × Database s)) : EuclideanSpace ℂ (Bits w × Database s) :=
  let I := HiddenIsometry.onOracle (Bits w) (PolarEmbedding.candidate s)
  let J := ContinuousLinearMap.adjoint I.toContinuousLinearMap
  let C := if inv then CompressedQuery.inverseOrdinary enc x else CompressedQuery.ordinary enc x
  I (Query.exactOrdinary enc inv x (J φ)) + (C (φ - I (J φ)) - I (J (C (φ - I (J φ)))))

theorem exactSlice_zero (enc : Encoding s w) (inv : Bool) (x : Fin s) :
    exactSlice enc inv x 0 = 0 := by
  cases inv <;> simp [exactSlice]

theorem auxSlice_exactCpQuery {Aux : Type*} [Fintype Aux] (enc : Encoding s w) (inv : Bool)
    (x : Fin s) (ψ : EuclideanSpace ℂ ((Aux × Bits w) × Database s)) (a : Aux) :
    auxSlice (exactCpQuery Aux enc inv x ψ) a = exactSlice enc inv x (auxSlice ψ a) := by
  rw [exactCpQuery_apply]
  simp only [auxSlice_add, auxSlice_sub, auxSlice_iso, auxSlice_permQuery, auxSlice_cpQuery,
    auxSlice_adjoint_iso, exactSlice]

end ExactSlice

section CompressionEntries

variable {N : ℕ}

/-- The amplitude `1/√k` of a uniform state on `k` points. -/
def ampC (k : ℕ) : ℂ := ((Real.sqrt k)⁻¹ : ℝ)

/-- The entries of the compression in a block with `k` fresh values. -/
def pcCoef (o o' : Option (Fin N)) (k : ℕ) : ℂ :=
  match o, o' with
  | none, none => 0
  | none, some _ => ampC k
  | some _, none => ampC k
  | some y, some y' => (if y' = y then 1 else 0) - ampC k * ampC k

theorem erase_eq_iff (A B : Database N) (x : Fin N) :
    A.erase x = B.erase x ↔ ∀ y, y ≠ x → A.lookup y = B.lookup y := by
  constructor
  · intro h y hy
    have := congrArg (fun D : Database N => D.lookup y) h
    simpa [lookup_erase, hy] using this
  · intro h
    apply db_eq_of_lookup
    intro y
    rw [lookup_erase, lookup_erase]
    split_ifs with hy
    · rfl
    · exact h y hy

theorem eq_of_erase_lookup {A B : Database N} {x : Fin N} (h1 : A.erase x = B.erase x)
    (h2 : A.lookup x = B.lookup x) : A = B := by
  apply db_eq_of_lookup
  intro y
  by_cases hy : y = x
  · subst hy
    exact h2
  · exact (erase_eq_iff A B x).mp h1 y hy

/-- **The entries of the compression** `pC_x`: it keeps `D` off `x`, and its entries only depend
on the values at `x` and on the number of fresh values. -/
theorem pC_single_apply [DecidableEq (Database N)] (x : Fin N) (D D' : Database N) :
    Compression.pC x (EuclideanSpace.single D 1) D' =
      if D'.erase x = D.erase x then
        pcCoef (D.lookup x) (D'.lookup x) (N - (D.erase x).size) else 0 := by
  obtain ⟨⟨J', o'⟩, rfl⟩ := CompressionIndex.decode_surjective x D'
  rw [CompressionIndex.erase_decode, CompressionIndex.lookup_decode,
    ← Compression.coordinates_apply, Compression.coordinates_pC]
  by_cases hJ : J'.val = D.erase x
  · rw [ite_eq_left hJ]
    have hiff : ∀ o : Option (CompressionIndex.Fresh J'.val),
        CompressionIndex.decode x ⟨J', o⟩ = D ↔ o.map Subtype.val = D.lookup x := by
      intro o
      constructor
      · intro h
        rw [← h, CompressionIndex.lookup_decode]
      · intro h
        apply eq_of_erase_lookup
        · rw [CompressionIndex.erase_decode, hJ]
        · rw [CompressionIndex.lookup_decode, h]
    have := CompressionIndex.fresh_nonempty J'
    change _ = pcCoef (D.lookup x) (o'.map Subtype.val) _
    have hk : ampC (N - (D.erase x).size) =
        (UniformState.amplitude (CompressionIndex.Fresh J'.val) : ℂ) := by
      rw [UniformState.amplitude, CompressionIndex.card_fresh, hJ, ampC]
    cases hDx : D.lookup x with
    | none =>
      have hv : Compression.coordinates x (EuclideanSpace.single D 1) J' =
          UniformState.emptyKet _ := by
        ext o
        rw [Compression.coordinates_apply, PiLp.single_apply]
        cases o with
        | none => rw [ite_eq_left ((hiff none).mpr (by rw [hDx]; rfl)), UniformState.emptyKet_none]
        | some a =>
          rw [UniformState.emptyKet_some, ite_eq_right]
          intro h
          have := (hiff (some a)).mp h
          rw [hDx] at this
          simp at this
      rw [hv, CompressionBlock.compression_empty]
      cases o' <;> simp [pcCoef, hk]
    | some y =>
      have hy : y ∉ J'.val.image := by
        rw [hJ]
        exact Database.erased_value_fresh D x y ((Database.lookup_eq_some D x y).mp hDx)
      have hv : Compression.coordinates x (EuclideanSpace.single D 1) J' =
          EuclideanSpace.single (some ⟨y, hy⟩) 1 := by
        ext o
        rw [Compression.coordinates_apply, PiLp.single_apply, PiLp.single_apply]
        congr 1
        apply propext
        rw [hiff, hDx]
        cases o with
        | none => simp
        | some a => simp [Subtype.ext_iff]
      rw [hv]
      cases o' with
      | none =>
        rw [CompressionBlock.compression_apply_none]
        simp [EuclideanSpace.inner_single_right, pcCoef, hk]
      | some a =>
        rw [CompressionBlock.compression_apply_some]
        simp [EuclideanSpace.inner_single_right, pcCoef, PiLp.single_apply, Subtype.ext_iff, hk,
          sub_eq_add_neg]
  · rw [ite_eq_right hJ]
    have hv : Compression.coordinates x (EuclideanSpace.single D 1) J' = 0 := by
      ext o
      rw [Compression.coordinates_apply, PiLp.single_apply, ite_eq_right]
      · rfl
      · intro h
        apply hJ
        rw [← h, CompressionIndex.erase_decode]
    rw [hv, map_zero]
    rfl

end CompressionEntries

section OneReg

variable {κ : Type*} [DecidableEq κ] {s : κ → ℕ} {Aux : Type*} {w : ℕ}

variable [Fintype κ] [Fintype Aux]

/-- An operator on register `j` (the other registers in the workspace), on all registers. -/
def atReg (j : κ)
    (U : EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)) →L[ℂ]
      EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j))) :
    EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) :=
  ((Query.linearLift (splitD s Aux j (w := w))).symm.toContinuousLinearEquiv :
      EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)) →L[ℂ] _) ∘L U ∘L
    ((Query.linearLift (splitD s Aux j (w := w))).toContinuousLinearEquiv :
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ] _)

theorem atReg_single_apply (j : κ) [DecidableEq ((Aux × Bits w) × DbReg s)]
    [DecidableEq (((Aux × RestD s j) × Bits w) × Database (s j))]
    (U : EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)) →L[ℂ]
      EuclideanSpace ℂ (((Aux × RestD s j) × Bits w) × Database (s j)))
    (q q' : (Aux × Bits w) × DbReg s) :
    atReg j U (EuclideanSpace.single q 1) q' =
      U (EuclideanSpace.single (splitD s Aux j q) 1) (splitD s Aux j q') := by
  simp only [atReg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [linearLift_symm_apply', linearLift_single]

/-- The ordinary forward query of register `j` is `pC · P · pC` on that register. -/
theorem cpQueryAt_false_eq (j : κ) (enc : Encoding (s j) w) (x : Fin (s j)) :
    ((cpQueryAt s Aux j enc false x).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((Aux × Bits w) × DbReg s) →L[ℂ] _) =
      atReg j (CompressedQuery.compression ((Aux × RestD s j) × Bits w) x).toContinuousLinearEquiv
        ∘L atReg j (Query.linearLift (lookupBasis (Aux × RestD s j) enc x)).toContinuousLinearEquiv
        ∘L atReg j
          (CompressedQuery.compression ((Aux × RestD s j) × Bits w) x).toContinuousLinearEquiv := by
  ext1 ψ
  simp only [atReg, cpQueryAt, cpQuery, Bool.false_eq_true, ↓reduceIte,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem compression_single_apply {Y : Type*} [Fintype Y] {N : ℕ} [DecidableEq (Y × Database N)]
    [DecidableEq (Database N)] (x : Fin N) (y y' : Y) (D D' : Database N) :
    CompressedQuery.compression Y x (EuclideanSpace.single (y, D) 1) (y', D') =
      if y' = y then Compression.pC x (EuclideanSpace.single D 1) D' else 0 := by
  rw [CompressedQuery.compression_apply]
  by_cases hy : y' = y
  · subst hy
    rw [ite_eq_left rfl]
    have : (WithLp.toLp 2 fun J => (EuclideanSpace.single (y', D) (1 : ℂ)) (y', J) :
        EuclideanSpace ℂ (Database N)) = EuclideanSpace.single D 1 := by
      ext J
      simp [PiLp.single_apply]
    rw [this]
  · rw [ite_eq_right hy]
    have : (WithLp.toLp 2 fun J => (EuclideanSpace.single (y, D) (1 : ℂ)) (y', J) :
        EuclideanSpace ℂ (Database N)) = 0 := by
      ext J
      simp [hy]
    rw [this, map_zero]
    rfl

theorem lookupBasis_single_apply {N : ℕ} [DecidableEq ((Aux × Bits w) × Database N)]
    (enc : Encoding N w) (x : Fin N) (a a' : Aux) (z z' : Bits w) (D D' : Database N) :
    Query.linearLift (lookupBasis Aux enc x) (EuclideanSpace.single ((a, z), D) 1) ((a', z'), D') =
      if (a' = a ∧ z' = BasisLookup.xor z (ordinaryAnswer enc D x)) ∧ D' = D then 1 else 0 := by
  rw [linearLift_single, PiLp.single_apply]
  have : (lookupBasis Aux enc x) ((a, z), D) =
      ((a, BasisLookup.xor z (ordinaryAnswer enc D x)), D) := rfl
  rw [this]
  simp only [Prod.mk.injEq]

theorem exactQueryAt_single_apply (j : κ) [DecidableEq ((Aux × Bits w) × DbReg s)]
    [DecidableEq Aux] [DecidableEq (Bits w × Database (s j))]
    (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j)) (a a' : Aux) (z z' : Bits w)
    (D D' : DbReg s) :
    exactQueryAt s Aux j enc inv x (EuclideanSpace.single ((a, z), D) 1) ((a', z'), D') =
      if a' = a ∧ ∀ i, i ≠ j → D' i = D i then
        exactSlice enc inv x (EuclideanSpace.single (z, D j) 1) (z', D' j) else 0 := by
  rw [exactQueryAt_apply, linearLift_symm_apply', linearLift_single, splitD_apply, splitD_apply,
    single_apply_of_auxSlice (exactCpQuery (Aux × RestD s j) enc inv x) (exactSlice enc inv x)
      (exactSlice_zero enc inv x) (auxSlice_exactCpQuery enc inv x)]
  simp only [Prod.mk.injEq, rest_eq_iff]

theorem cpQueryAt_single_apply (j : κ) [DecidableEq ((Aux × Bits w) × DbReg s)]
    [DecidableEq Aux] [DecidableEq (Bits w × Database (s j))]
    (enc : Encoding (s j) w) (inv : Bool) (x : Fin (s j)) (a a' : Aux) (z z' : Bits w)
    (D D' : DbReg s) :
    cpQueryAt s Aux j enc inv x (EuclideanSpace.single ((a, z), D) 1) ((a', z'), D') =
      if a' = a ∧ ∀ i, i ≠ j → D' i = D i then
        (if inv then CompressedQuery.inverseOrdinary enc x else CompressedQuery.ordinary enc x)
          (EuclideanSpace.single (z, D j) 1) (z', D' j) else 0 := by
  rw [cpQueryAt_apply, linearLift_symm_apply', linearLift_single, splitD_apply, splitD_apply,
    single_apply_of_auxSlice (cpQuery (Aux × RestD s j) enc inv x)
      (fun φ => (if inv then CompressedQuery.inverseOrdinary enc x
        else CompressedQuery.ordinary enc x) φ) (by cases inv <;> simp)
      (auxSlice_cpQuery enc inv x)]
  simp only [Prod.mk.injEq, rest_eq_iff]

end OneReg

section RegLocality

variable {n ℓ : ℕ} {b : EdgeClass ℓ}

private theorem restSome_iff {K K' : DbReg (regSize n ℓ)} (h : SameOut b K K') :
    (∀ i, i ≠ some b → K' i = K i) ↔
      ∀ y ∈ classPts (n := n) b, (K' none).lookup y = (K none).lookup y := by
  constructor
  · intro hr y _
    rw [hr none (by simp)]
  · intro hy i hi
    cases i with
    | none =>
      exact db_eq_of_lookup fun y => by
        by_cases hyS : y ∈ classPts (n := n) b
        · exact hy y hyS
        · exact (h.2 y hyS).symm
    | some c => exact (h.1 c (fun e => hi (by rw [e]))).symm

private theorem restNone_iff {K K' : DbReg (regSize n ℓ)} (h : SameOut b K K') :
    (∀ i, i ≠ (none : Reg ℓ) → K' i = K i) ↔ K' (some b) = K (some b) := by
  constructor
  · intro hr
    exact hr (some b) (by simp)
  · intro hb i hi
    cases i with
    | none => exact absurd rfl hi
    | some c =>
      by_cases hc : c = b
      · subst hc
        exact hb
      · exact (h.1 c hc).symm

private theorem eraseNone_iff {K K' : DbReg (regSize n ℓ)} {p : Fin (labelMax n)}
    (h : SameOut b K K') :
    (K' none).erase p = (K none).erase p ↔
      ∀ y ∈ classPts (n := n) b, y ≠ p → (K' none).lookup y = (K none).lookup y := by
  rw [erase_eq_iff]
  constructor
  · intro hy y _ hyp
    exact hy y hyp
  · intro hy y hyp
    by_cases hyS : y ∈ classPts (n := n) b
    · exact hy y hyS hyp
    · exact (h.2 y hyS).symm

private theorem size_erase_eq_card_add {N : ℕ} {S : Finset (Fin N)} {p : Fin N} (hp : p ∈ S)
    (D : Database N) :
    (D.erase p).size = (D.edges.filter fun e => e.1 ∈ S ∧ e.1 ≠ p).card +
      (outLabelsDb S D).card := by
  rw [Database.size_eq_card_edges]
  have h1 : (D.erase p).edges = (D.edges.filter fun e => e.1 ∈ S ∧ e.1 ≠ p) ∪
      D.edges.filter fun e => e.1 ∉ S := by
    ext ⟨x, y⟩
    simp only [Database.mem_erase, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ S
    · simp [hx]
    · have : x ≠ p := fun e => hx (e ▸ hp)
      simp [hx, this]
  rw [h1, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun e _ h1 h2 => h2 h1.1)]
  congr 1
  rw [outLabelsDb, Finset.card_image_of_injOn]
  intro e he f hf h
  exact Prod.ext (D.injective (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h) h

theorem size_erase_eq {N : ℕ} {S : Finset (Fin N)} {p : Fin N} (hp : p ∈ S) {D E : Database N}
    (hin : ∀ y ∈ S, D.lookup y = E.lookup y) (hout : outLabelsDb S D = outLabelsDb S E) :
    (D.erase p).size = (E.erase p).size := by
  rw [size_erase_eq_card_add hp, size_erase_eq_card_add hp, hout]
  congr 2
  ext ⟨x, y⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hx, hxp⟩
    refine ⟨?_, hx, hxp⟩
    rw [← Database.lookup_eq_some] at he ⊢
    rw [← hin x hx]
    exact he
  · rintro ⟨he, hx, hxp⟩
    refine ⟨?_, hx, hxp⟩
    rw [← Database.lookup_eq_some] at he ⊢
    rw [hin x hx]
    exact he

variable {Aux : Type*} [Fintype Aux] {w : ℕ} [DecidableEq ((Aux × Bits w) × DbReg (regSize n ℓ))]

/-- Operators of register `b` controlled by the workspace are local. -/
theorem localOn_of_someReg (P : Aux → Prop)
    {T : EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ))}
    (F : Bits w → Database (regSize n ℓ (some b)) → Bits w → Database (regSize n ℓ (some b)) → ℂ)
    (hT : ∀ a z K a' z' K', T (EuclideanSpace.single ((a, z), K) 1) ((a', z'), K') =
      if a' = a ∧ ∀ i, i ≠ some b → K' i = K i then F z (K (some b)) z' (K' (some b)) else 0) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1) T := by
  rintro ⟨a, z⟩ ha
  refine ⟨fun K y K' hy => ?_, fun K y K' hK => ?_, fun K L y K' L' h1 h2 h3 h4 _ => ?_⟩
  · obtain ⟨a', z'⟩ := y
    rw [hT, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hy ha
  · obtain ⟨a', z'⟩ := y
    rw [hT, ite_eq_right]
    rintro ⟨-, hr⟩
    apply hK
    refine ⟨fun c hc => (hr (some c) (fun e => hc (Option.some.inj e))).symm, fun x _ => ?_⟩
    rw [hr none (by simp)]
  · obtain ⟨a', z'⟩ := y
    rw [hT, hT]
    have e : (∀ i, i ≠ some b → K' i = K i) ↔ (∀ i, i ≠ some b → L' i = L i) := by
      rw [restSome_iff h3, restSome_iff h4]
      constructor
      · intro hy y hyS
        rw [← h2.2 y hyS, ← h1.2 y hyS]
        exact hy y hyS
      · intro hy y hyS
        rw [h2.2 y hyS, h1.2 y hyS]
        exact hy y hyS
    by_cases hc : a' = a ∧ ∀ i, i ≠ some b → K' i = K i
    · have hc' : a' = a ∧ ∀ i, i ≠ some b → L' i = L i := ⟨hc.1, e.mp hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc', h1.1, h2.1]
    · have hc' : ¬ (a' = a ∧ ∀ i, i ≠ some b → L' i = L i) := fun hc' => hc ⟨hc'.1, e.mpr hc'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc']

theorem localOn_exactQueryAt (P : Aux → Prop) (enc : Encoding (regSize n ℓ (some b)) w)
    (inv : Bool) (x : Fin (regSize n ℓ (some b))) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1)
      (exactQueryAt (regSize n ℓ) Aux (some b) enc inv x) :=
  localOn_of_someReg P
    (fun z D z' D' => exactSlice enc inv x (EuclideanSpace.single (z, D) 1) (z', D'))
    (fun a z K a' z' K' => exactQueryAt_single_apply (some b) enc inv x a a' z z' K K')

theorem localOn_cpQueryAt_some (P : Aux → Prop) (enc : Encoding (regSize n ℓ (some b)) w)
    (inv : Bool) (x : Fin (regSize n ℓ (some b))) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1)
      ((cpQueryAt (regSize n ℓ) Aux (some b) enc inv x).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ)) →L[ℂ]
          EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ))) :=
  localOn_of_someReg P
    (fun z D z' D' => (if inv then CompressedQuery.inverseOrdinary enc x
      else CompressedQuery.ordinary enc x) (EuclideanSpace.single (z, D) 1) (z', D'))
    (fun a z K a' z' K' => cpQueryAt_single_apply (some b) enc inv x a a' z z' K K')

theorem localOn_atNone_compression (P : Aux → Prop) {p : Fin (regSize n ℓ none)}
    (hp : p ∈ classPts (n := n) b) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1)
      (atReg (s := regSize n ℓ) (Aux := Aux) (w := w) none (CompressedQuery.compression
        ((Aux × RestD (regSize n ℓ) none) × Bits w) p).toContinuousLinearEquiv) := by
  have hent : ∀ a z K a' z' K', atReg (s := regSize n ℓ) (Aux := Aux) (w := w) none
      (CompressedQuery.compression
        ((Aux × RestD (regSize n ℓ) none) × Bits w) p).toContinuousLinearEquiv
        (EuclideanSpace.single ((a, z), K) 1) ((a', z'), K') =
      if (a' = a ∧ ∀ i, i ≠ none → K' i = K i) ∧ z' = z then
        (if (K' none).erase p = (K none).erase p then
          pcCoef ((K none).lookup p) ((K' none).lookup p) (labelMax n - ((K none).erase p).size)
          else 0) else 0 := by
    intro a z K a' z' K'
    rw [atReg_single_apply, splitD_apply, splitD_apply]
    change CompressedQuery.compression _ p _ _ = _
    rw [compression_single_apply, pC_single_apply]
    simp only [Prod.mk.injEq, rest_eq_iff]
  rintro ⟨a, z⟩ ha
  refine ⟨fun K y K' hy => ?_, fun K y K' hK => ?_, fun K L y K' L' h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨a', z'⟩ := y
    rw [hent, ite_eq_right]
    rintro ⟨⟨rfl, -⟩, -⟩
    exact hy ha
  · obtain ⟨a', z'⟩ := y
    rw [hent]
    by_cases hc : (a' = a ∧ ∀ i, i ≠ none → K' i = K i) ∧ z' = z
    · rw [ite_eq_left hc, ite_eq_right]
      intro he
      apply hK
      refine ⟨fun c _ => (hc.1.2 (some c) (by simp)).symm, fun x hx => ?_⟩
      exact ((erase_eq_iff _ _ p).mp he x (fun e => hx (e ▸ hp))).symm
    · rw [ite_eq_right hc]
  · obtain ⟨a', z'⟩ := y
    rw [hent, hent]
    have e1 : (∀ i, i ≠ none → K' i = K i) ↔ (∀ i, i ≠ none → L' i = L i) := by
      rw [restNone_iff h3, restNone_iff h4, ← h1.1, ← h2.1]
    have e2 : (K' none).erase p = (K none).erase p ↔ (L' none).erase p = (L none).erase p := by
      rw [eraseNone_iff h3, eraseNone_iff h4]
      constructor
      · intro hy y hyS hyp
        rw [← h2.2 y hyS, ← h1.2 y hyS]
        exact hy y hyS hyp
      · intro hy y hyS hyp
        rw [h2.2 y hyS, h1.2 y hyS]
        exact hy y hyS hyp
    have e3 : ((K none).erase p).size = ((L none).erase p).size := size_erase_eq hp h1.2 h5
    by_cases hc : (a' = a ∧ ∀ i, i ≠ none → K' i = K i) ∧ z' = z
    · have hc' : (a' = a ∧ ∀ i, i ≠ none → L' i = L i) ∧ z' = z :=
        ⟨⟨hc.1.1, e1.mp hc.1.2⟩, hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc']
      by_cases he : (K' none).erase p = (K none).erase p
      · rw [ite_eq_left he, ite_eq_left (e2.mp he), h1.2 p hp, h2.2 p hp, e3]
      · have he' : ¬ (L' none).erase p = (L none).erase p := fun he' => he (e2.mpr he')
        rw [ite_eq_right he, ite_eq_right he']
    · have hc' : ¬ ((a' = a ∧ ∀ i, i ≠ none → L' i = L i) ∧ z' = z) :=
        fun hc' => hc ⟨⟨hc'.1.1, e1.mpr hc'.1.2⟩, hc'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc']

theorem localOn_atNone_lookup (P : Aux → Prop) (enc : Encoding (regSize n ℓ none) w)
    {p : Fin (regSize n ℓ none)} (hp : p ∈ classPts (n := n) b) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1)
      (atReg (s := regSize n ℓ) (Aux := Aux) (w := w) none (Query.linearLift
        (lookupBasis (Aux × RestD (regSize n ℓ) none) enc p)).toContinuousLinearEquiv) := by
  refine localOn_of_diag (fun y x K => if y.1 = x.1 ∧
    y.2 = BasisLookup.xor x.2 (ordinaryAnswer enc (K none) p) then 1 else 0) ?_ ?_ ?_
  · rintro ⟨a, z⟩ K ⟨a', z'⟩ K'
    rw [atReg_single_apply, splitD_apply, splitD_apply]
    change Query.linearLift _ _ _ = _
    rw [lookupBasis_single_apply]
    by_cases hK : K' = K
    · subst hK
      simp
    · rw [ite_eq_right hK, ite_eq_right]
      rintro ⟨⟨hr, -⟩, hn⟩
      apply hK
      funext i
      cases i with
      | none => exact hn
      | some c => exact congrFun (Prod.mk.inj hr).2 ⟨some c, by simp⟩
  · rintro ⟨a, z⟩ ⟨a', z'⟩ K ha hg
    by_cases hc : a' = a
    · subst hc
      exact ha
    · exact absurd (by simp [hc]) hg
  · rintro x y K L _ h1
    have : ordinaryAnswer enc (K none) p = ordinaryAnswer enc (L none) p := by
      unfold ordinaryAnswer
      rw [h1.2 p hp]
    simp only [this]

theorem localOn_cpQueryAt_none (P : Aux → Prop) (enc : Encoding (regSize n ℓ none) w)
    {p : Fin (regSize n ℓ none)} (hp : p ∈ classPts (n := n) b) :
    LocalOn b (fun q : Aux × Bits w => P q.1) (fun q => P q.1)
      ((cpQueryAt (regSize n ℓ) Aux none enc false p).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ)) →L[ℂ]
          EuclideanSpace ℂ ((Aux × Bits w) × DbReg (regSize n ℓ))) := by
  rw [cpQueryAt_false_eq]
  exact (localOn_atNone_compression P hp).comp
    ((localOn_atNone_lookup P enc hp).comp (localOn_atNone_compression P hp))

end RegLocality

section Geometry

variable {n ℓ : ℕ}

private theorem geo_treeSize_eq (n : ℕ) : treeSize n = 2 * 2 ^ n - 1 := by
  unfold treeSize
  rw [pow_succ]
  ring_nf

private theorem geo_loc_of_InT1 {v : SVert n} (h : v.InT1) : v.loc = v := by
  simp [SVert.loc, h]

private theorem geo_loc_of_not_InT1 {v : SVert n} (h : ¬ v.InT1) : v.loc = v - treeSize n := by
  simp [SVert.loc, h]

private theorem geo_loc_lt (v : SVert n) : v.loc < treeSize n := by
  have := v.2
  by_cases h : v.InT1
  · rw [geo_loc_of_InT1 h]
    exact h
  · rw [geo_loc_of_not_InT1 h]
    simp only [SVert.InT1] at h
    omega

private theorem geo_ext {v w : SVert n} (h1 : v.InT1 ↔ w.InT1) (h2 : v.loc = w.loc) : v = w := by
  have hv := v.2
  have hw := w.2
  apply Fin.ext
  by_cases hv1 : v.InT1
  · have hw1 := h1.1 hv1
    rw [geo_loc_of_InT1 hv1, geo_loc_of_InT1 hw1] at h2
    exact h2
  · have hw1 : ¬ w.InT1 := fun h => hv1 (h1.2 h)
    rw [geo_loc_of_not_InT1 hv1, geo_loc_of_not_InT1 hw1] at h2
    simp only [SVert.InT1] at hv1 hw1
    omega

private theorem geo_atLoc (v : SVert n) {u : ℕ} (hu : u < treeSize n) :
    ((v.atLoc u).InT1 ↔ v.InT1) ∧ (v.atLoc u).loc = u := by
  by_cases h : v.InT1
  · have e : v.atLoc u = ⟨u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : (v.atLoc u).InT1 := by
      rw [e]
      exact hu
    refine ⟨iff_of_true h' h, ?_⟩
    rw [geo_loc_of_InT1 h', e]
  · have e : v.atLoc u = ⟨treeSize n + u, by omega⟩ := by simp [SVert.atLoc, hu, h]
    have h' : ¬ (v.atLoc u).InT1 := by
      rw [e]
      simp [SVert.InT1]
    refine ⟨iff_of_false h' h, ?_⟩
    rw [geo_loc_of_not_InT1 h', e]
    simp

private theorem geo_swapSide_InT1 (v : SVert n) : v.swapSide.InT1 ↔ ¬ v.InT1 := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    rw [e]
    simp only [SVert.InT1] at h ⊢
    omega
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    rw [e]
    simp only [SVert.InT1] at h ⊢
    omega

private theorem geo_swapSide_loc (v : SVert n) : v.swapSide.loc = v.loc := by
  have := v.2
  by_cases h : v.InT1
  · have e : v.swapSide = ⟨v + treeSize n, by unfold SVert.InT1 at h; omega⟩ := by
      simp [SVert.swapSide, h]
    have h' : ¬ v.swapSide.InT1 := by
      rw [geo_swapSide_InT1]
      exact not_not.2 h
    rw [geo_loc_of_not_InT1 h', geo_loc_of_InT1 h, e]
    simp
  · have e : v.swapSide = ⟨v - treeSize n, by omega⟩ := by simp [SVert.swapSide, h]
    have h' : v.swapSide.InT1 := by
      rw [geo_swapSide_InT1]
      exact h
    rw [geo_loc_of_InT1 h', geo_loc_of_not_InT1 h, e]

private theorem geo_swapSide_swapSide (v : SVert n) : v.swapSide.swapSide = v :=
  geo_ext (by rw [geo_swapSide_InT1, geo_swapSide_InT1, not_not])
    (by rw [geo_swapSide_loc, geo_swapSide_loc])

private theorem geo_swapSide_parentColor (v : SVert n) :
    v.swapSide.parentColor = v.parentColor := by
  simp only [SVert.parentColor, geo_swapSide_loc]

private theorem geo_not_leaf_iff (v : SVert n) : ¬ v.IsLeaf ↔ 2 * v.loc + 2 < treeSize n := by
  have hl := geo_loc_lt v
  have ht := geo_treeSize_eq n
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  have hle : v.depth < n + 1 := by
    unfold SVert.depth
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)
  unfold SVert.IsLeaf
  constructor
  · intro h
    have hd : v.depth < n := by omega
    unfold SVert.depth at hd
    have := Nat.lt_pow_of_log_lt (by norm_num) hd
    omega
  · intro h hd
    have : Nat.log 2 (v.loc + 1) < n := by
      apply Nat.log_lt_of_lt_pow (by omega)
      omega
    unfold SVert.depth at hd
    omega

private theorem geo_locColor_left (u : ℕ) : locColor (2 * u + 1) = locColor u + 1 := by
  rw [locColor.eq_2]
  have h1 : 2 * u / 2 = u := by omega
  have h2 : 2 * u % 2 = 0 := by omega
  rw [h1, h2]
  simp

private theorem geo_locColor_right (u : ℕ) : locColor (2 * u + 2) = locColor u + 2 := by
  rw [locColor.eq_2]
  have h1 : (2 * u + 1) / 2 = u := by omega
  have h2 : (2 * u + 1) % 2 = 1 := by omega
  rw [h1, h2]
  simp

private theorem geo_color_facts (x : Color) :
    ∀ a : Color, a ≠ x → a ≠ x + 2 → a = x + 1 := by
  revert x
  decide

private theorem geo_child {v : SVert n} (hl : ¬ v.IsLeaf) (r : Bool) :
    ((v.child r).InT1 ↔ v.InT1) ∧ (v.child r).loc = 2 * v.loc + 1 + (if r then 1 else 0) := by
  have h := (geo_not_leaf_iff v).1 hl
  exact geo_atLoc v (by split_ifs <;> omega)

private theorem geo_parent?_of {u v : SVert n} (h0 : u.loc ≠ 0) (h1 : v.InT1 ↔ u.InT1)
    (h2 : v.loc = (u.loc - 1) / 2) : u.parent? = some v := by
  unfold SVert.parent?
  have hl := geo_loc_lt u
  have ha := geo_atLoc u (u := (u.loc - 1) / 2) (by omega)
  simp only [h0, ↓reduceIte, Option.some.injEq]
  exact geo_ext (ha.1.trans h1.symm) (ha.2.trans h2.symm)

/-- The template edge of color `α` at `s` has tail `s`, or `s` is its head. -/
theorem edgeAt_spec {s t : SVert n} {α : Color} {isHead : Bool}
    (h : edgeAt s α = some (t, isHead)) :
    (isHead = false ∧ t = s) ∨ (isHead = true ∧ edgeHead t α = s) := by
  unfold edgeAt at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.symm, h.1.symm⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.symm, h.1.symm⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine Or.inr ⟨rfl, ?_⟩
    unfold edgeHead
    rw [geo_swapSide_parentColor, ite_eq_right h1, geo_swapSide_swapSide]
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine Or.inr ⟨rfl, ?_⟩
    obtain ⟨hc1, hc2⟩ := geo_child h3 (decide (α = s.parentColor + 2))
    have hα : α = (s.child (decide (α = s.parentColor + 2))).parentColor := by
      change α = locColor (s.child (decide (α = s.parentColor + 2))).loc
      rw [hc2]
      by_cases hr : α = s.parentColor + 2
      · simp only [hr, decide_true, ↓reduceIte]
        rw [geo_locColor_right]
        rfl
      · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [geo_locColor_left]
        exact geo_color_facts _ α h1 hr
    unfold edgeHead
    rw [ite_eq_left hα, geo_parent?_of (by rw [hc2]; split_ifs <;> omega) hc1.symm
      (by rw [hc2]; split_ifs <;> omega)]
    rfl

theorem classColor_of_edgeClassAt {t : SVert n} {α : Color} {b : EdgeClass ℓ}
    (h : edgeClassAt (ℓ := ℓ) t α = some b) : classColor b = α := by
  unfold edgeClassAt at h
  split_ifs at h with hα
  · unfold tailClass at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact hα.symm
  · simp only [Option.some.injEq] at h
    subst h
    rfl

/-- The data of an edge instruction of class `b`. -/
theorem edgeInstr_spec {v : Label n} {α : Color} {b : EdgeClass ℓ} {inv : Bool}
    {x : Fin (regSize n ℓ (some b))} (h : edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, x⟩) :
    ∃ s t, labelSV? v = some s ∧ edgeAt s α = some (t, inv) ∧
      edgeClassAt (ℓ := ℓ) t α = some b ∧
        ∃ ht : t ∈ edgeSet n ℓ b, x = (edgeEquiv n ℓ b).symm ⟨t, ht⟩ := by
  unfold edgeInstr at h
  split at h
  · simp at h
  · rename_i s hs
    split at h
    · simp at h
    · rename_i t isHead he
      split at h
      · simp at h
      · rename_i b' hb
        split_ifs at h with ht
        simp only [Option.some.injEq, Sigma.mk.injEq] at h
        obtain ⟨hbb, hrest⟩ := h
        subst hbb
        simp only [heq_eq_eq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨s, t, hs, he, hb, ht, rfl⟩

theorem mem_classPts_iff {b : EdgeClass ℓ} (x : Fin (labelMax n)) :
    x ∈ classPts (n := n) b ↔ ∃ t ∈ edgeSet n ℓ b,
      svLabel t = labelOfPt x ∨ svLabel (edgeHead t (classColor b)) = labelOfPt x := by
  simp [classPts]

/-- **[G1]** A vertex whose edge of color `α` lies in `E_b` is in `V_class(b)`. -/
theorem mem_classPts_of_edgeInstr {u : Fin (labelMax n)} {α : Color} {b : EdgeClass ℓ}
    {inv : Bool} {x : Fin (regSize n ℓ (some b))}
    (h : edgeInstr (ℓ := ℓ) (labelOfPt u) α = some ⟨some b, inv, x⟩) :
    u ∈ classPts (n := n) b := by
  obtain ⟨s, t, hs, he, hb, ht, -⟩ := edgeInstr_spec h
  rw [mem_classPts_iff]
  refine ⟨t, ht, ?_⟩
  rw [classColor_of_edgeClassAt hb, ← svLabel_of_labelSV? hs]
  rcases edgeAt_spec he with ⟨-, rfl⟩ | ⟨-, hh⟩
  · exact Or.inl rfl
  · exact Or.inr (by rw [hh])

/-- The neighbor across an edge of class `b`, with supplied edge values. -/
theorem nbVia_of_edgeInstr {v : Label n} {α : Color} {b : EdgeClass ℓ} {inv : Bool}
    {x : Fin (regSize n ℓ (some b))} (h : edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, x⟩)
    (look : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b)))) :
    nbVia look v α = (look b inv x).map fun f =>
      svLabel (if inv then (edgeEquiv n ℓ b f).1 else edgeHead (edgeEquiv n ℓ b f).1 α) := by
  obtain ⟨s, t, hs, he, hb, ht, rfl⟩ := edgeInstr_spec h
  unfold nbVia
  simp only [hs, he, hb, ht, dite_true]

/-- **[G2]** The neighbor across an edge of class `b` is in `V_class(b)`. -/
theorem mem_classPts_of_nbVia {v w : Label n} {α : Color} {b : EdgeClass ℓ} {inv : Bool}
    {x : Fin (regSize n ℓ (some b))} (h : edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, x⟩)
    {look : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b)))} (hw : nbVia look v α = some w)
    {p : Fin (labelMax n)} (hp : labelOfPt p = w) : p ∈ classPts (n := n) b := by
  obtain ⟨s, t, hs, he, hb, ht, -⟩ := edgeInstr_spec h
  rw [nbVia_of_edgeInstr h, Option.map_eq_some_iff] at hw
  obtain ⟨f, -, hf⟩ := hw
  rw [mem_classPts_iff, classColor_of_edgeClassAt hb]
  refine ⟨(edgeEquiv n ℓ b f).1, (edgeEquiv n ℓ b f).2, ?_⟩
  rw [hp, ← hf]
  cases inv
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem exists_ptOfLabel? {l : Label n} (h : l ≠ 0) : ∃ p, ptOfLabel? l = some p := by
  obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.mpr h
  exact ⟨p, ptOfLabel?_labelOfPt p⟩

end Geometry

section WorkOps

variable {n ℓ : ℕ} {b : EdgeClass ℓ} {X Y : Type*} [Fintype X] [Fintype Y]
  [DecidableEq (X × DbReg (regSize n ℓ))]

/-- A basis vector is supported on its sector. -/
private theorem supportedOn_single_sector {A Z R : Type*} [DecidableEq ((A × Z) × R)] (a : A)
    (z : Z) (r : R) :
    SupportedOn (fun p : (A × Z) × R => p.1.1 = a) (EuclideanSpace.single ((a, z), r) (1 : ℂ)) := by
  intro p hp
  rw [PiLp.single_apply, ite_eq_right]
  rintro rfl
  exact hp rfl

/-- A basis reindexing of the workspace is local. -/
theorem localOn_linearLift (e : X ≃ Y)
    {sx : X → Prop} {sy : Y → Prop} (he : ∀ x, sx x → sy (e x)) :
    LocalOn b sx sy ((Query.linearLift (e.prodCongr (Equiv.refl (DbReg (regSize n ℓ))))
      ).toContinuousLinearEquiv :
        EuclideanSpace ℂ (X × DbReg (regSize n ℓ)) →L[ℂ]
          EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))) := by
  refine localOn_of_diag (fun y x _ => if y = e x then 1 else 0) ?_ ?_ ?_
  · intro x K y K'
    change Query.linearLift _ _ _ = _
    rw [linearLift_single, PiLp.single_apply]
    by_cases hK : K' = K
    · subst hK
      simp
    · rw [ite_eq_right hK, ite_eq_right]
      intro h
      exact hK (Prod.mk.inj h).2
  · intro x y K hx hg
    by_cases hy : y = e x
    · rw [hy]
      exact he x hx
    · exact absurd (by simp [hy]) hg
  · intros
    rfl

/-- A diagonal projector of the workspace is local. -/
theorem localOn_diagProj_fst (p : X → Prop) (s : X → Prop) :
    LocalOn b s s (diagProj fun q : X × DbReg (regSize n ℓ) => p q.1) := by
  refine localOn_of_diag (fun y x _ => if y = x ∧ p x then 1 else 0) ?_ ?_ ?_
  · intro x K y K'
    rw [diagProj_single]
    by_cases hp : p x
    · rw [ite_eq_left hp, PiLp.single_apply]
      by_cases hK : K' = K
      · subst hK
        simp [hp]
      · rw [ite_eq_right hK, ite_eq_right]
        intro h
        exact hK (Prod.mk.inj h).2
    · rw [ite_eq_right hp]
      simp [hp]
  · intro x y K hx hg
    by_cases hy : y = x
    · rw [hy]
      exact hx
    · exact absurd (by simp [hy]) hg
  · intros
    rfl

/-- The identity is local. -/
theorem localOn_id (s : X → Prop) :
    LocalOn b s s (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (X × DbReg (regSize n ℓ)))) := by
  refine localOn_of_diag (fun y x _ => if y = x then 1 else 0) ?_ ?_ ?_
  · intro x K y K'
    rw [ContinuousLinearMap.id_apply, PiLp.single_apply]
    by_cases hK : K' = K
    · subst hK
      simp
    · rw [ite_eq_right hK, ite_eq_right]
      intro h
      exact hK (Prod.mk.inj h).2
  · intro x y K hx hg
    by_cases hy : y = x
    · rw [hy]
      exact hx
    · exact absurd (by simp [hy]) hg
  · intros
    rfl

/-- Conjugating a local operator by a reindexing of the workspace. -/
theorem localOn_conjLift [DecidableEq (Y × DbReg (regSize n ℓ))] (e : X ≃ Y) {s : Y → Prop}
    {op : EuclideanSpace ℂ (Y × DbReg (regSize n ℓ)) →L[ℂ]
      EuclideanSpace ℂ (Y × DbReg (regSize n ℓ))} (h : LocalOn b s s op) :
    LocalOn b (fun x => s (e x)) (fun x => s (e x)) (conjLift e op) := by
  unfold conjLift
  have h1 := localOn_linearLift (n := n) (b := b) e (sx := fun x => s (e x)) (sy := s)
    (fun _ hx => hx)
  have h2 := localOn_linearLift (n := n) (b := b) e.symm (sx := s) (sy := fun x => s (e x))
    (fun y hy => by simp only [Equiv.apply_symm_apply]; exact hy)
  rw [linearLift_symm_eq, Equiv.prodCongr_symm, Equiv.refl_symm]
  exact h2.comp (h.comp h1)

end WorkOps

section CallLocality

variable {n ℓ : ℕ} {W : Type}

/-- The test of `Π^{work}_b`, read from the algorithm register and `Z_v`. -/
def workPredE (b : EdgeClass ℓ) (q : QB n W × ZWord n) : Prop :=
  q.1.2.1.isSome ∧ ∃ l α, queryOf q.1 = some (l, α) ∧ l ≠ 0 ∧
    ∃ v, decV l q.2 = some v ∧ ∃ inv x, edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, x⟩

/-- The test of `Π^{work}_b` on the algorithm and intermediate registers. -/
def workPred (b : EdgeClass ℓ) (q : QB n W × ZReg n) : Prop := workPredE b (q.1, q.2.1)

/-- The test of `Π^{work}_b` on the workspace of the forward-label call. -/
def forPred (b : EdgeClass ℓ) (a : ForAux n W) : Prop :=
  ∃ l α, queryOfIdx a.1 = some (l, α) ∧ l ≠ 0 ∧
    ∃ v, decV l a.2.2.1 = some v ∧ ∃ inv x, edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, x⟩

variable {b : EdgeClass ℓ}

theorem workProj_eq [Fintype W] [DecidableEq W] (b : EdgeClass ℓ) :
    workProj n W b = diagProj fun p => workPred b p.1 :=
  rfl

theorem instrEdge_of_workPredE {q : QB n W × ZWord n} (h : workPredE b q) :
    ∃ inv pt, instrEdge (ℓ := ℓ) q.1 q.2 = some ⟨some b, inv, pt⟩ := by
  obtain ⟨hsome, l, α, hq, -, v, hv, inv, pt, he⟩ := h
  obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨inv, pt, ?_⟩
  unfold instrEdge
  rw [hans, hq]
  simp only [hv, he]

theorem instrFor_cases {a : ForAux n W} (h : forPred b a) :
    instrFor (ℓ := ℓ) a.1 a.2.2 = none ∨
      ∃ p ∈ classPts (n := n) b, instrFor (ℓ := ℓ) a.1 a.2.2 = some ⟨none, false, p⟩ := by
  obtain ⟨l, α, hq, -, v, hv, inv, pt, he⟩ := h
  unfold instrFor
  rw [hq]
  simp only
  unfold nbZ
  rw [hv]
  simp only [Option.bind_some]
  cases hw : nbVia (ℓ := ℓ) (fun b _ _ => decF b a.2.2.2) v α with
  | none => exact Or.inl rfl
  | some w =>
    simp only [Option.map_some]
    by_cases hwv : w = v
    · exact Or.inl (by simp [hwv])
    · cases hp : ptOfLabel? w with
      | none => exact Or.inl (by simp [hwv])
      | some p =>
        exact Or.inr ⟨p, mem_classPts_of_nbVia he hw (labelOfPt_of_ptOfLabel? hp),
          by simp [hwv]⟩

theorem localOn_exactEdgeCore [Fintype W]
    [DecidableEq (((QB n W × ZWord n) × ZWord n) × DbReg (regSize n ℓ))] :
    LocalOn b (fun q : (QB n W × ZWord n) × ZWord n => workPredE b q.1)
      (fun q => workPredE b q.1)
      (exactQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
        fun p => instrEdge p.1 p.2) := by
  rintro ⟨a, zf⟩ ha
  obtain ⟨inv, pt, hi⟩ := instrEdge_of_workPredE ha
  have hc : (fun K => exactQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
      (fun p => instrEdge p.1 p.2) (EuclideanSpace.single ((a, zf), K) 1)) =
      fun K => exactQueryAt (regSize n ℓ) (QB n W × ZWord n) (some b) (zEnc n ℓ (some b)) inv pt
        (EuclideanSpace.single ((a, zf), K) 1) := by
    funext K
    rw [exactQueryC_sector _ _ a (supportedOn_single_sector a zf K)]
    simp only [hi]
    rfl
  have key := localOn_exactQueryAt (b := b) (fun a => workPredE b a) (zEnc n ℓ (some b)) inv pt
    (a, zf) ha
  rw [← hc] at key
  exact key

theorem localOn_ordEdgeCore [Fintype W]
    [DecidableEq (((QB n W × ZWord n) × ZWord n) × DbReg (regSize n ℓ))] :
    LocalOn b (fun q : (QB n W × ZWord n) × ZWord n => workPredE b q.1)
      (fun q => workPredE b q.1)
      (cpQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
        fun p => instrEdge p.1 p.2) := by
  rintro ⟨a, zf⟩ ha
  obtain ⟨inv, pt, hi⟩ := instrEdge_of_workPredE ha
  have hc : (fun K => cpQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
      (fun p => instrEdge p.1 p.2) (EuclideanSpace.single ((a, zf), K) 1)) =
      fun K => ((cpQueryAt (regSize n ℓ) (QB n W × ZWord n) (some b) (zEnc n ℓ (some b)) inv pt
        ).toContinuousLinearEquiv : EuclideanSpace ℂ (((QB n W × ZWord n) × ZWord n) ×
          DbReg (regSize n ℓ)) →L[ℂ] EuclideanSpace ℂ (((QB n W × ZWord n) × ZWord n) ×
            DbReg (regSize n ℓ))) (EuclideanSpace.single ((a, zf), K) 1) := by
    funext K
    rw [cpQueryC_sector _ _ a (supportedOn_single_sector a zf K)]
    simp only [hi]
    rfl
  have key := localOn_cpQueryAt_some (b := b) (fun a => workPredE b a) (zEnc n ℓ (some b)) inv
    pt (a, zf) ha
  rw [← hc] at key
  exact key

theorem localOn_forCore [Fintype W] [DecidableEq ((ForAux n W × Word n) × DbReg (regSize n ℓ))] :
    LocalOn b (fun q : ForAux n W × Word n => forPred b q.1) (fun q => forPred b q.1)
      (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2) := by
  rintro ⟨a, ans⟩ ha
  have hc : (fun K => cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      (fun a => instrFor a.1 a.2.2) (EuclideanSpace.single ((a, ans), K) 1)) =
      fun K => cpOpFor (regSize n ℓ) (ForAux n W) (yEnc n ℓ) (instrFor (ℓ := ℓ) a.1 a.2.2)
        (EuclideanSpace.single ((a, ans), K) 1) := by
    funext K
    rw [cpQueryC_sector _ _ a (supportedOn_single_sector a ans K)]
  rw [hc]
  rcases instrFor_cases ha with hi | ⟨p, hp, hi⟩
  · rw [hi]
    exact localOn_id (fun q : ForAux n W × Word n => forPred b q.1) (a, ans) ha
  · rw [hi]
    exact localOn_cpQueryAt_none (fun a => forPred b a) (yEnc n ℓ none) hp (a, ans) ha

end CallLocality

section Calls

variable {n ℓ : ℕ} {W : Type} [Fintype W] {b : EdgeClass ℓ}

theorem localOn_exactEdge [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] :
    LocalOn b (workPred b) (workPred b) (exactEdge n ℓ W) :=
  localOn_conjLift layEdge localOn_exactEdgeCore

theorem localOn_ordEdge [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] :
    LocalOn b (workPred b) (workPred b) (ordEdge n ℓ W) :=
  localOn_conjLift layEdge localOn_ordEdgeCore

theorem localOn_someRestr [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] :
    LocalOn b (workPred b) (fun q : ForAux n W × Word n => forPred b q.1)
      (someRestr (n := n) (W := W) (R := DbReg (regSize n ℓ))) := by
  refine localOn_of_diag (fun y x _ => if ((y.1.1, some y.2, y.1.2.1), y.1.2.2) = x then 1 else 0)
    ?_ ?_ ?_
  · intro x K y K'
    change (EuclideanSpace.single (x, K) (1 : ℂ)) (((y.1.1, some y.2, y.1.2.1), y.1.2.2), K') = _
    rw [PiLp.single_apply]
    by_cases hK : K' = K
    · subst hK
      simp
    · rw [ite_eq_right hK, ite_eq_right]
      intro h
      exact hK (Prod.mk.inj h).2
  · rintro x ⟨⟨i, w, z⟩, ans⟩ K hx hg
    by_cases hy : ((i, some ans, w), z) = x
    · subst hy
      exact hx.2
    · exact absurd (by simp only [hy]; simp) hg
  · intros
    rfl

theorem localOn_someExt [DecidableEq ((ForAux n W × Word n) × DbReg (regSize n ℓ))] :
    LocalOn b (fun q : ForAux n W × Word n => forPred b q.1) (workPred b)
      (someExt (n := n) (W := W) (R := DbReg (regSize n ℓ))) := by
  refine localOn_of_diag (fun y q _ => if y = ((q.1.1, some q.2, q.1.2.1), q.1.2.2) then 1 else 0)
    ?_ ?_ ?_
  · rintro ⟨⟨i, w, z⟩, ans⟩ K ⟨⟨i', ans', w'⟩, z'⟩ K'
    cases ans' with
    | none =>
      change (0 : ℂ) = _
      by_cases hK : K' = K
      · rw [ite_eq_left hK, ite_eq_right]
        simp
      · rw [ite_eq_right hK]
    | some a' =>
      change (EuclideanSpace.single (((i, w, z), ans), K) (1 : ℂ)) (((i', w', z'), a'), K') = _
      rw [PiLp.single_apply]
      by_cases hK : K' = K
      · subst hK
        simp only [Prod.mk.injEq, and_true, ite_true, Option.some.injEq]
        split_ifs <;> first | rfl | (exfalso; tauto)
      · rw [ite_eq_right hK, ite_eq_right]
        intro h
        exact hK (Prod.mk.inj h).2
  · rintro ⟨⟨i, w, z⟩, ans⟩ y K hx hg
    by_cases hy : y = ((i, some ans, w), z)
    · subst hy
      exact ⟨rfl, hx⟩
    · exact absurd (by simp only [hy]; simp) hg
  · intros
    rfl

theorem workPred_classicalPerm {x : QB n W × ZReg n} (hx : workPred b x) :
    workPred b (classicalPerm n ℓ W x) := by
  obtain ⟨⟨i, ans, w⟩, z⟩ := x
  obtain ⟨hs, hrest⟩ := hx
  refine ⟨?_, hrest⟩
  change (Equiv.optionCongr (xorPerm (classicalWord (ℓ := ℓ) i z)) ans).isSome = true
  rw [Equiv.optionCongr_apply, Option.isSome_map]
  exact hs

theorem localOn_ordFor [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] :
    LocalOn b (workPred b) (workPred b) (ordFor n ℓ W) := by
  have h1 : LocalOn b (workPred b) (workPred b)
      ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
        (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
            EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :=
    localOn_linearLift _ fun _ hx => workPred_classicalPerm hx
  have h2 : LocalOn b (workPred b) (workPred b)
      (diagProj fun p : (QB n W × ZReg n) × DbReg (regSize n ℓ) => p.1.1.2.1 = none) :=
    localOn_diagProj_fst (fun x : QB n W × ZReg n => x.1.2.1 = none) _
  have h3 : LocalOn b (workPred b) (workPred b)
      (onSomeAnswer (n := n) (W := W) (R := DbReg (regSize n ℓ))
        (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
          fun a => instrFor a.1 a.2.2)) :=
    (localOn_someExt.comp (localOn_forCore.comp localOn_someRestr)).add h2
  exact h3.comp h1

/-- The middle operator of `Δ_b` is local on the work sectors. -/
theorem localOn_middle : LocalOn b (workPred b) (workPred b)
    (exactEdge n ℓ W ∘L ordFor n ℓ W ∘L exactEdge n ℓ W -
      ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W) :=
  (localOn_exactEdge.comp (localOn_ordFor.comp localOn_exactEdge)).sub
    (localOn_ordEdge.comp (localOn_ordFor.comp localOn_ordEdge))

/-- **`Δ_b` is local.** -/
theorem localOn_deltaOp : LocalOn b (workPred b) (workPred b) (deltaOp n W b) := by
  unfold deltaOp
  rw [workProj_eq]
  exact (localOn_diagProj_fst _ _).comp (localOn_middle.comp (localOn_diagProj_fst _ _))

end Calls

section TdiffEntries

variable {n ℓ : ℕ} {W : Type}

private theorem loc_sum_testBit (m k : ℕ) :
    ∑ i ∈ Finset.range k, (if m.testBit i then 2 ^ i else 0) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

theorem decV_zeroWord {l : Label n} (hl : l ≠ 0) : decV l (fun _ => false) = none := by
  unfold decV
  simp [hl, bitsVal]

theorem decV_zEnc_ne {l : Label n} (hl : l ≠ 0) (u : Fin (labelMax n)) :
    decV l (zEnc n ℓ none u) = some (labelOfPt u) := by
  have hu := u.2
  have h1 : labelMax n < 2 ^ (2 * n + 2) := regSize_lt (n := n) (ℓ := ℓ) none
  have hb : bitsVal (zEnc n ℓ none u) = u + 1 := bitsVal_natBits (by
    change (u : ℕ) + 1 < 2 ^ (2 * n + 2)
    omega)
  unfold decV
  rw [ite_eq_right hl, dite_eq_left (by rw [hb]; omega)]
  congr 1
  apply Fin.ext
  simp [hb, labelOfPt]

private theorem xor_zero_left {w : ℕ} (a : Bits w) : BasisLookup.xor (fun _ => false) a = a := by
  funext i
  simp [BasisLookup.xor]

private theorem pinvWord_eq_of {a : QB n W} {ans : Word n} {l : Label n} {α : Color}
    {p : Fin (labelMax n)} (hans : a.2.1 = some ans) (hq : queryOf a = some (l, α))
    (hp : ptOfLabel? l = some p) (D : DbReg (regSize n ℓ)) :
    pinvWord a D = ordinaryAnswer (zEnc n ℓ none) (D none).inverse p := by
  unfold pinvWord instrInv
  rw [hans, hq]
  simp only [hp]
  rfl

/-- On the work sectors, `P^{inv}` only reads `I_b`. -/
theorem pinvWord_congr {b : EdgeClass ℓ} {a : QB n W} {I I' : DbReg (regSize n ℓ)}
    (hW : workPredE b (a, pinvWord a I)) (hI : SameIn b I I') : pinvWord a I' = pinvWord a I := by
  obtain ⟨hs, l, α, hq, hl, v, hv, inv, x, he⟩ := hW
  obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨p, hp⟩ := exists_ptOfLabel? hl
  change decV l (pinvWord a I) = some v at hv
  rw [pinvWord_eq_of hans hq hp] at hv ⊢
  rw [pinvWord_eq_of hans hq hp]
  cases hu : (I none).inverse.lookup p with
  | none =>
    simp only [ordinaryAnswer, hu] at hv
    rw [decV_zeroWord hl] at hv
    exact absurd hv (by simp)
  | some u =>
    simp only [ordinaryAnswer, hu] at hv
    rw [decV_zEnc_ne hl u] at hv
    cases hv
    have hu' : u ∈ classPts (n := n) b := mem_classPts_of_edgeInstr he
    have h1 : (I none).lookup u = some p := (lookup_inverse _ u p).mp hu
    have h2 : (I' none).inverse.lookup p = some u :=
      (lookup_inverse _ u p).mpr (by rw [← hI.2 u hu']; exact h1)
    simp only [ordinaryAnswer, h2, hu]

variable [Fintype W]

theorem zEmb_single_db [DecidableEq (QB n W × DbReg (regSize n ℓ))]
    [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] (a : QB n W)
    (I : DbReg (regSize n ℓ)) :
    zEmb n W (DbReg (regSize n ℓ)) (EuclideanSpace.single (a, I) 1) =
      EuclideanSpace.single ((a, zeroZ), I) 1 := by
  ext ⟨⟨a', z⟩, J⟩
  change (if z = zeroZ then (EuclideanSpace.single (a, I) (1 : ℂ)) (a', J) else 0) = _
  rw [PiLp.single_apply, PiLp.single_apply]
  by_cases hz : z = zeroZ
  · subst hz
    simp
  · simp [hz]

theorem adjoint_zEmb_apply_db
    (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) (a : QB n W)
    (J : DbReg (regSize n ℓ)) :
    ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) φ (a, J) = φ ((a, zeroZ), J) := by
  rw [adjoint_apply_eq_inner, zEmb_single_db, EuclideanSpace.inner_single_left]
  simp

variable [DecidableEq W]

/-- **The entries of `T_b`** are entries of `Δ_b`, between the states written by `P^{inv}`. -/
theorem Tdiff_single_apply [DecidableEq (QB n W × DbReg (regSize n ℓ))]
    [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))] (b : EdgeClass ℓ) (a a' : QB n W)
    (I J : DbReg (regSize n ℓ)) :
    Tdiff n W b (EuclideanSpace.single (a, I) 1) (a', J) =
      deltaOp n W b (EuclideanSpace.single ((a, (pinvWord a I, fun _ => false)), I) 1)
        ((a', (pinvWord a' J, fun _ => false)), J) := by
  unfold Tdiff
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [adjoint_zEmb_apply_db, zEmb_single_db, linearLift_single, linearLift_apply_symm]
  have e1 : pinvPerm n ℓ W ((a, zeroZ), I) = ((a, (pinvWord a I, fun _ => false)), I) := by
    change ((a, (BasisLookup.xor (fun _ => false) (pinvWord a I), fun _ => false)), I) = _
    rw [xor_zero_left]
  have e2 : (pinvPerm n ℓ W).symm ((a', zeroZ), J) =
      ((a', (pinvWord a' J, fun _ => false)), J) := by
    change ((a', (BasisLookup.xor (fun _ => false) (pinvWord a' J), fun _ => false)), J) = _
    rw [xor_zero_left]
  rw [e1, e2]

theorem deltaOp_single_of_not [DecidableEq ((QB n W × ZReg n) × DbReg (regSize n ℓ))]
    {b : EdgeClass ℓ} {q : QB n W × ZReg n} (hq : ¬ workPred b q) (K : DbReg (regSize n ℓ)) :
    deltaOp n W b (EuclideanSpace.single (q, K) 1) = 0 := by
  unfold deltaOp
  rw [workProj_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    diagProj_single, ite_eq_right hq, map_zero, map_zero]

theorem deltaOp_apply_of_not {b : EdgeClass ℓ} {q : QB n W × ZReg n} (hq : ¬ workPred b q)
    (v : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) (K : DbReg (regSize n ℓ)) :
    deltaOp n W b v (q, K) = 0 := by
  unfold deltaOp
  rw [workProj_eq, ContinuousLinearMap.comp_apply, diagProj_apply, ite_eq_right hq]

end TdiffEntries

/-- **[WT26, Lemma 3.8]**, locality: `⟨a', J|T_b|a, I⟩ = 0` unless `J_{¬b} = I_{¬b}` (for
`n ≥ 2`, where structural indices and labels agree). -/
theorem Tdiff_inner_eq_zero (hn : 2 ≤ n) (b : EdgeClass ℓ) (a a' : QB n W)
    {I J : DbReg (regSize n ℓ)}
    (h : ¬ SameOut b I J) :
    inner ℂ (EuclideanSpace.single (a', J) (1 : ℂ))
      (Tdiff n W b (EuclideanSpace.single (a, I) 1)) = 0 := by
  -- the proof does not need `n ≥ 2`
  have _ := hn
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, Tdiff_single_apply]
  by_cases hW : workPred b (a, (pinvWord a I, fun _ => false))
  · exact (localOn_deltaOp _ hW).out I _ J h
  · rw [deltaOp_single_of_not hW]
    rfl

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
  -- the proof does not need `n ≥ 2`
  have _ := hn
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    one_mul, Tdiff_single_apply, Tdiff_single_apply]
  by_cases hs : workPred b (a, (pinvWord a I, fun _ => false)) ∨
      workPred b (a, (pinvWord a I', fun _ => false))
  · have es : pinvWord a I' = pinvWord a I := by
      rcases hs with hs | hs
      · exact pinvWord_congr hs hI
      · exact (pinvWord_congr hs (sameIn_symm hI)).symm
    have hs' : workPred b (a, (pinvWord a I, fun _ => false)) := by
      rcases hs with hs | hs
      · exact hs
      · rwa [es] at hs
    by_cases ht : workPred b (a', (pinvWord a' J, fun _ => false)) ∨
        workPred b (a', (pinvWord a' J', fun _ => false))
    · have et : pinvWord a' J' = pinvWord a' J := by
        rcases ht with ht | ht
        · exact pinvWord_congr ht hJ
        · exact (pinvWord_congr ht (sameIn_symm hJ)).symm
      rw [es, et]
      exact (localOn_deltaOp _ hs').congr I I' _ J J' hI hJ h h' hout
    · rw [not_or] at ht
      rw [deltaOp_apply_of_not ht.1, deltaOp_apply_of_not ht.2]
  · rw [not_or] at hs
    rw [deltaOp_single_of_not hs.1, deltaOp_single_of_not hs.2]
    rfl

end QuantumQueryProblems.WeldedTrees.Compressed
