import QuantumQueryProblems.WeldedTrees.PermOracle.Registers

/-!
# Simultaneous assignment tests ([WT26, Lemma 3.11], P4)

A family of `m` assignment tests against the permutation registers of `PermOracle.Registers`.
Test `i` names a register `reg` (several tests may name the same register), a direction `inv`, a
point `pt` and a set `vals`: on permutations it holds when `π_reg^{±1}(pt) ∈ vals`, on databases
when `D_reg^{±1}(pt)` is defined and lies in `vals`. A forward test with point `x_j` and set `Y_j`
is the projector `∑_{y ∈ Y_j} Π_{⪰{(x_j, y)}}` of [WT26]; an inverse test with point `y_j` and set
`X_j` is the inverse assignment test `∑_{x ∈ X_j} Π_{⪰{(x, y_j)}}`. The tests may depend on a
control register `C` (the paper's "projectors controlled by an additional register"), and the
number `m` of tests is the same for every control value.

* `testProjP tests` and `testProjD tests`: the projectors `Π_{x→Y,P}` and `Π_{x→Y,I}` (the product
  of the tests, in each control sector).
* `lemma_3_11` (**[WT26, Lemma 3.11]**): if, in every control sector, the registers tested there
  are at level at most `t`, `4(t + m + 4) ≤ s₀`, every tested register has size at least `s₀`,
  and `∑_i |vals_i| ≤ Y` in every control sector, then
  `‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + 10 (Y / s₀)^{1/2} ‖ξ‖`. The constant `10` is explicit (the
  paper writes `C`); the error keeps the square-root dependence on the total tested set size.

Proof (the paper's route, with explicit constants):
* `norm_assignProj_iso_sub_le` ([WT26, (46)] for one register): on `H_{s,≤r}` with `4(r+1) ≤ s`,
  `‖[D^{±1}(x) = y] I_s χ − I_s [π^{±1}(x) = y] χ‖ ≤ (4/√s + 2 (2/(s − r))^{1/2}) ‖χ‖`. An answer
  register with an encoding that avoids the zero word turns the queries into the assignment
  projectors; (18) gives `4/√s`, and the compression `pC [D(x) = y] pC` differs from
  `[D(x) = y]` by at most `2 (2/(s − r))^{1/2}` on sizes `≤ r` (Proposition 2.6 and duality).
* `norm_assignProjAt_prodIso_sub_le`: the same for register `j` of `I_P`, through the split
  `prodIso_split`.
* Level bookkeeping: a single-value test is `Π_{⪰I,P_j}` for a one-record database (`assignDb`),
  so the `m` tests raise the level of every tested register by at most `m`; the pieces
  `η_{i,y}` are at level at most `r = t + m + 1`, and `2r ≤ s_j` makes the (46) constant at most
  `8/√s₀`.
* The squared union bound for commuting diagonal projectors (`norm_sq_sub_diagProj_forall_le`),
  Cauchy–Schwarz over the values of each test, Pythagoras over the control sectors, and
  `‖η‖² = ⟨I_P η, I_P ξ⟩` give the bound with constant `8 ≤ 10`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.PermOracle

open QuantumOracle

attribute [local instance] Classical.propDecidable

section OneRegister

variable {W : Type*} [Fintype W] {s : ℕ}

section Diag

variable {X : Type*} [Fintype X]

/-- A diagonal projector is a contraction. -/
theorem norm_diagProj_le (p : X → Prop) (ψ : EuclideanSpace ℂ X) : ‖diagProj p ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagProj_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, sq, zero_mul]
    positivity

/-- A diagonal projector is self-adjoint. -/
theorem inner_diagProj_left (p : X → Prop) (u v : EuclideanSpace ℂ X) :
    inner ℂ (diagProj p u) v = inner ℂ u (diagProj p v) := by
  simp only [PiLp.inner_apply, diagProj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Vectors with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_disjoint {u v : EuclideanSpace ℂ X} (h : ∀ i, u i = 0 ∨ v i = 0) :
    inner ℂ u v = 0 := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with h | h <;> simp [h]

end Diag

/-- The compression is self-adjoint (a self-inverse isometry). -/
theorem inner_compression_left (x : Fin s) (u v : EuclideanSpace ℂ (W × Database s)) :
    inner ℂ (CompressedQuery.compression W x u) v =
      inner ℂ u (CompressedQuery.compression W x v) := by
  calc inner ℂ (CompressedQuery.compression W x u) v
      = inner ℂ (CompressedQuery.compression W x u)
          (CompressedQuery.compression W x (CompressedQuery.compression W x v)) := by
        rw [CompressedQuery.compression_involutive]
    _ = inner ℂ u (CompressedQuery.compression W x v) :=
        LinearIsometryEquiv.inner_map_map _ _ _

/-- The compression raises the database size by at most one. -/
theorem supportedOn_compression_succ (x : Fin s) {r : ℕ} {ζ : EuclideanSpace ℂ (W × Database s)}
    (hζ : SupportedOn (fun p => p.2.size ≤ r) ζ) :
    SupportedOn (fun p => p.2.size ≤ r + 1) (CompressedQuery.compression W x ζ) := by
  have h := BlockSupport.supported_succ_of_preservesBlocks
    (CompressedSupport.compression_preservesBlocks W x) (t := r) (ψ := ζ)
    (fun a I hI => hζ (a, I) (not_le.mpr hI))
  rintro ⟨a, I⟩ hI
  exact h a I (not_le.mp hI)

/-- The compression lowers the database size by at most one. -/
theorem supportedOn_compression_gt (x : Fin s) {r : ℕ} {ψ : EuclideanSpace ℂ (W × Database s)}
    (hψ : SupportedOn (fun p => r + 1 < p.2.size) ψ) :
    SupportedOn (fun p => r < p.2.size) (CompressedQuery.compression W x ψ) := by
  rintro ⟨a, I⟩ hI
  refine CompressedSupport.compression_preservesBlocks W x (I.erase x) ψ ?_ a I rfl
  intro b K hK
  apply hψ (b, K)
  have := BlockSupport.size_le_of_same_erase x K I hK
  simp only [not_lt] at hI ⊢
  omega

/-- The compression part of (46): for `ζ` on databases of size at most `r < s` and the assignment
projector `Q = [D(x) = y]`, `‖Q ζ − pC Q pC ζ‖ ≤ 2 (2/(s − r))^{1/2} ‖ζ‖` (Proposition 2.6 for
`(pC − 1) Q pC ζ`, and for `Q (pC − 1) ζ` by duality). -/
theorem norm_diagProj_sub_compression_le (x y : Fin s) {r : ℕ} (hr : r + 1 ≤ s)
    {ζ : EuclideanSpace ℂ (W × Database s)} (hζ : SupportedOn (fun p => p.2.size ≤ r) ζ) :
    ‖diagProj (fun p : W × Database s => p.2.lookup x = some y) ζ -
        CompressedQuery.compression W x
          (diagProj (fun p : W × Database s => p.2.lookup x = some y)
            (CompressedQuery.compression W x ζ))‖ ≤
      2 * Real.sqrt (2 / ((s - r : ℕ) : ℝ)) * ‖ζ‖ := by
  set C := CompressedQuery.compression W x with hC
  set Q := diagProj (fun p : W × Database s => p.2.lookup x = some y) with hQ
  set c := Real.sqrt (2 / ((s - r : ℕ) : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hidx : s - (r + 1) + 1 = s - r := by omega
  -- Proposition 2.6 for vectors supported on `D(x) = y` and sizes `≤ r + 1`
  have hprop (φ : EuclideanSpace ℂ (W × Database s))
      (hφ : SupportedOn (fun p => p.2.size ≤ r + 1) φ) : ‖C (Q φ) - Q φ‖ ≤ c * ‖φ‖ := by
    have h := norm_compression_sub_le x (r + 1) (fun _ => y) (Q φ) (by
      intro a I hne
      rw [hQ, diagProj_apply] at hne
      split_ifs at hne with hI
      · exact ⟨hI, not_not.mp (mt (hφ (a, I)) hne)⟩
      · exact absurd rfl hne)
    rw [hidx, ← hc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_diagProj_le _ _) hc0)
  -- first term: `(pC − 1) Q pC ζ`
  have h1 : ‖C (Q (C ζ)) - Q (C ζ)‖ ≤ c * ‖ζ‖ := by
    have h := hprop (C ζ) (supportedOn_compression_succ x hζ)
    rwa [LinearIsometryEquiv.norm_map] at h
  -- second term: `Q (pC − 1) ζ`, by duality
  have h2 : ‖Q (C ζ - ζ)‖ ≤ c * ‖ζ‖ := by
    set ω := Q (C ζ - ζ) with hω
    set ω' := diagProj (fun p : W × Database s => p.2.size ≤ r + 1) ω with hω'
    set d := ω - ω' with hd
    have hdsupp : SupportedOn (fun p => r + 1 < p.2.size) (Q d) := by
      rintro ⟨a, I⟩ hI
      rw [not_lt] at hI
      simp only [hQ, hd, hω', diagProj_apply, PiLp.sub_apply, hI, ↓reduceIte, sub_self, ite_self]
    have hzero : inner ℂ (C (Q d) - Q d) ζ = 0 := by
      refine inner_eq_zero_of_disjoint fun ⟨a, I⟩ => ?_
      by_cases hI : I.size ≤ r
      · left
        have hlt : ¬ r < I.size := not_lt.mpr hI
        rw [PiLp.sub_apply, supportedOn_compression_gt x hdsupp (a, I) hlt,
          hdsupp (a, I) (fun h => hlt ((Nat.lt_succ_self r).trans h)), sub_zero]
      · exact Or.inr (hζ (a, I) hI)
    have hkey : ‖ω‖ ^ 2 = RCLike.re (inner ℂ (C (Q ω') - Q ω') ζ) := by
      have hsplit : C (Q ω) - Q ω = (C (Q ω') - Q ω') + (C (Q d) - Q d) := by
        have : ω = ω' + d := by rw [hd]; abel
        rw [this, map_add, map_add]
        abel
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      congr 1
      calc inner ℂ ω ω = inner ℂ ω (Q (C ζ - ζ)) := by rw [← hω]
        _ = inner ℂ (Q ω) (C ζ - ζ) := (inner_diagProj_left _ _ _).symm
        _ = inner ℂ (Q ω) (C ζ) - inner ℂ (Q ω) ζ := inner_sub_right _ _ _
        _ = inner ℂ (C (Q ω)) ζ - inner ℂ (Q ω) ζ := by
          rw [hC, inner_compression_left]
        _ = inner ℂ (C (Q ω) - Q ω) ζ := (inner_sub_left _ _ _).symm
        _ = inner ℂ (C (Q ω') - Q ω') ζ := by
          rw [hsplit, inner_add_left, hzero, add_zero]
    have hbound : ‖C (Q ω') - Q ω'‖ ≤ c * ‖ω‖ := by
      refine (hprop ω' ?_).trans (mul_le_mul_of_nonneg_left (norm_diagProj_le _ _) hc0)
      rintro ⟨a, I⟩ hI
      simp only [hω', diagProj_apply, hI, ↓reduceIte]
    have hsq : ‖ω‖ * ‖ω‖ ≤ ‖ω‖ * (c * ‖ζ‖) := by
      calc ‖ω‖ * ‖ω‖ = ‖ω‖ ^ 2 := (sq _).symm
        _ = RCLike.re (inner ℂ (C (Q ω') - Q ω') ζ) := hkey
        _ ≤ ‖C (Q ω') - Q ω'‖ * ‖ζ‖ := re_inner_le_norm _ _
        _ ≤ c * ‖ω‖ * ‖ζ‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = ‖ω‖ * (c * ‖ζ‖) := by ring
    rcases (norm_nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_left hsq hpos
  calc ‖Q ζ - C (Q (C ζ))‖ = ‖(C (Q (C ζ)) - Q (C ζ)) + Q (C ζ - ζ)‖ := by
        rw [map_sub, ← norm_neg]
        congr 1
        abel
    _ ≤ ‖C (Q (C ζ)) - Q (C ζ)‖ + ‖Q (C ζ - ζ)‖ := norm_add_le _ _
    _ ≤ c * ‖ζ‖ + c * ‖ζ‖ := add_le_add h1 h2
    _ = 2 * c * ‖ζ‖ := by ring

section Answer

variable {A R : Type*} [Fintype A] [Fintype R] {w : ℕ}

/-- The one-hot encoding `i ↦ e_i` of `Fin s` into `s`-bit strings: injective, and never the zero
string. -/
private def oneHot (s : ℕ) : BasisLookup.Encoding s s :=
  ⟨fun i k => decide (k = i), fun i j h => by simpa using congrFun h i⟩

private theorem oneHot_apply (i k : Fin s) : oneHot s i k = decide (k = i) := rfl

private theorem oneHot_ne_zero (y : Fin s) : oneHot s y ≠ fun _ => false := by
  intro h
  have h' := congrFun h y
  simp only [oneHot_apply, decide_true, Bool.true_eq_false] at h'

/-- `ψ ↦ ψ ⊗ |0⟩`: adjoins an answer register in the zero string. -/
private def withZeroAnswer (ψ : EuclideanSpace ℂ (A × R)) :
    EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R) :=
  WithLp.toLp 2 fun p => if p.1.2 = (fun _ => false) then ψ (p.1.1, p.2) else 0

/-- `⟨z| ⊗ 1`: the coordinate `z` of the answer register. -/
private def answerCoord (z : BasisLookup.Bits w) :
    EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R) →ₗ[ℂ] EuclideanSpace ℂ (A × R) where
  toFun ψ := WithLp.toLp 2 fun p => ψ ((p.1, z), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype A] [Fintype R] in
private theorem withZeroAnswer_apply (ψ : EuclideanSpace ℂ (A × R)) (a : A)
    (b : BasisLookup.Bits w) (o : R) :
    withZeroAnswer ψ ((a, b), o) = if b = (fun _ => false) then ψ (a, o) else 0 := rfl

omit [Fintype A] [Fintype R] in
private theorem answerCoord_apply (z : BasisLookup.Bits w)
    (ψ : EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R)) (a : A) (o : R) :
    answerCoord z ψ (a, o) = ψ ((a, z), o) := rfl

private theorem norm_withZeroAnswer (ψ : EuclideanSpace ℂ (A × R)) :
    ‖(withZeroAnswer ψ : EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R))‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (fun _ => false) fun b hb => ?_]
  · simp only [withZeroAnswer_apply, ↓reduceIte]
  · simp only [withZeroAnswer_apply, hb, ↓reduceIte, norm_zero]
    simp

private theorem norm_answerCoord_le (z : BasisLookup.Bits w)
    (ψ : EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R)) : ‖answerCoord z ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [answerCoord_apply]
  exact Finset.single_le_sum (f := fun b => ∑ o : R, ‖ψ ((a, b), o)‖ ^ 2)
    (fun b _ => Finset.sum_nonneg fun o _ => by positivity) (Finset.mem_univ z)

private theorem xor_eq_zero_iff (u v : BasisLookup.Bits w) :
    BasisLookup.xor u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [BasisLookup.xor] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl
    funext i
    simp [BasisLookup.xor]

omit [Fintype A] [Fintype R] in
private theorem slice_withZeroAnswer (ψ : EuclideanSpace ℂ (A × R)) (a : A)
    (b : BasisLookup.Bits w) :
    WorkspaceKnowledge.slice (withZeroAnswer ψ) (a, b) =
      if b = (fun _ => false) then WorkspaceKnowledge.slice ψ a else 0 := by
  ext o
  by_cases hb : b = fun _ => false <;>
    simp [WorkspaceKnowledge.slice_apply, withZeroAnswer_apply, hb]

omit [Fintype A] [Fintype R] in
/-- `ψ ⊗ |0⟩` keeps the oracle register in `K`. -/
private theorem supported_withZeroAnswer {K : Submodule ℂ (EuclideanSpace ℂ R)}
    {ψ : EuclideanSpace ℂ (A × R)} (hψ : WorkspaceKnowledge.Supported K ψ) :
    WorkspaceKnowledge.Supported K
      (withZeroAnswer ψ : EuclideanSpace ℂ ((A × BasisLookup.Bits w) × R)) := by
  rintro ⟨a, b⟩
  rw [slice_withZeroAnswer]
  split_ifs
  · exact hψ a
  · exact K.zero_mem

end Answer

section Commute

variable {w : ℕ}

private theorem answerCoord_iso (z : BasisLookup.Bits w)
    (ψ : EuclideanSpace ℂ ((W × BasisLookup.Bits w) × Equiv.Perm (Fin s))) :
    answerCoord z (iso (W × BasisLookup.Bits w) s ψ) = iso W s (answerCoord z ψ) := rfl

private theorem iso_withZeroAnswer (χ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))) :
    iso (W × BasisLookup.Bits w) s (withZeroAnswer χ) = withZeroAnswer (iso W s χ) := by
  ext ⟨⟨a, b⟩, D⟩
  rw [withZeroAnswer_apply]
  change PolarEmbedding.candidate s (WorkspaceKnowledge.slice (withZeroAnswer χ) (a, b)) D = _
  rw [slice_withZeroAnswer]
  by_cases hb : b = fun _ => false
  · simp only [hb, ↓reduceIte]
    rfl
  · simp only [hb, ↓reduceIte, map_zero, PiLp.zero_apply]

private theorem answerCoord_compression (z : BasisLookup.Bits w) (x : Fin s)
    (ψ : EuclideanSpace ℂ ((W × BasisLookup.Bits w) × Database s)) :
    answerCoord z (CompressedQuery.compression (W × BasisLookup.Bits w) x ψ) =
      CompressedQuery.compression W x (answerCoord z ψ) := by
  ext ⟨a, I⟩
  simp only [answerCoord_apply, CompressedQuery.compression_apply]

private theorem compression_withZeroAnswer (x : Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s)) :
    CompressedQuery.compression (W × BasisLookup.Bits w) x (withZeroAnswer ζ) =
      withZeroAnswer (CompressedQuery.compression W x ζ) := by
  ext ⟨⟨a, b⟩, I⟩
  simp only [withZeroAnswer_apply, CompressedQuery.compression_apply]
  by_cases hb : b = fun _ => false
  · simp only [hb, ↓reduceIte]
  · simp only [hb, ↓reduceIte]
    have h0 : (WithLp.toLp 2 fun _ => (0 : ℂ) : EuclideanSpace ℂ (Database s)) = 0 := rfl
    rw [h0, map_zero, PiLp.zero_apply]

private theorem flip_apply {Y : Type*} [Fintype Y] (ψ : EuclideanSpace ℂ (Y × Database s))
    (a : Y) (I : Database s) : CompressedQuery.flip Y ψ (a, I) = ψ (a, I.inverse) := rfl

private theorem answerCoord_flip (z : BasisLookup.Bits w)
    (ψ : EuclideanSpace ℂ ((W × BasisLookup.Bits w) × Database s)) :
    answerCoord z (CompressedQuery.flip (W × BasisLookup.Bits w) ψ) =
      CompressedQuery.flip W (answerCoord z ψ) := rfl

private theorem flip_withZeroAnswer (ζ : EuclideanSpace ℂ (W × Database s)) :
    CompressedQuery.flip (W × BasisLookup.Bits w) (withZeroAnswer ζ) =
      withZeroAnswer (CompressedQuery.flip W ζ) := rfl

/-- The extended lookup with the one-hot encoding, read at the answer `e_y`, is the assignment
projector `[D(x) = y]`: an undefined point XORs the zero string, which is never `e_y`. -/
private theorem answerCoord_lookup_withZeroAnswer (x y : Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s)) :
    answerCoord (oneHot s y) (Query.linearLift (lookupBasis W (oneHot s) x) (withZeroAnswer ζ)) =
      diagProj (fun p : W × Database s => p.2.lookup x = some y) ζ := by
  ext ⟨a, I⟩
  rw [answerCoord_apply, diagProj_apply]
  change withZeroAnswer ζ ((a, BasisLookup.xor (oneHot s y)
    (BasisLookup.ordinaryAnswer (oneHot s) I x)), I) = _
  simp only [withZeroAnswer_apply, xor_eq_zero_iff]
  unfold BasisLookup.ordinaryAnswer
  cases I.lookup x with
  | none => simp [oneHot_ne_zero]
  | some y' => simp [(oneHot s).injective.eq_iff, eq_comm]

/-- The standard query with the one-hot encoding, read at the answer `e_y`, is the assignment
projector `[π^{±1}(x) = y]`. -/
private theorem answerCoord_permQuery_withZeroAnswer (inv : Bool) (x y : Fin s)
    (χ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))) :
    answerCoord (oneHot s y) (permQuery W (oneHot s) inv x (withZeroAnswer χ)) =
      diagProj (fun p : W × Equiv.Perm (Fin s) => Query.permutationAnswer inv p.2 x = y) χ := by
  ext ⟨a, π⟩
  rw [answerCoord_apply, diagProj_apply]
  change withZeroAnswer χ ((a, BasisLookup.xor (oneHot s y)
    (oneHot s (Query.permutationAnswer inv π x))), π) = _
  simp only [withZeroAnswer_apply, xor_eq_zero_iff, (oneHot s).injective.eq_iff, @eq_comm _ y]

private theorem answerCoord_cpQuery_false (x y : Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s)) :
    answerCoord (oneHot s y) (cpQuery W (oneHot s) false x (withZeroAnswer ζ)) =
      CompressedQuery.compression W x (diagProj (fun p : W × Database s => p.2.lookup x = some y)
        (CompressedQuery.compression W x ζ)) := by
  simp only [cpQuery, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.trans_apply]
  rw [compression_withZeroAnswer, answerCoord_compression, answerCoord_lookup_withZeroAnswer]

private theorem answerCoord_cpQuery_true (x y : Fin s)
    (ζ : EuclideanSpace ℂ (W × Database s)) :
    answerCoord (oneHot s y) (cpQuery W (oneHot s) true x (withZeroAnswer ζ)) =
      CompressedQuery.flip W (CompressedQuery.compression W x
        (diagProj (fun p : W × Database s => p.2.lookup x = some y)
          (CompressedQuery.compression W x (CompressedQuery.flip W ζ)))) := by
  simp only [cpQuery, ↓reduceIte, LinearIsometryEquiv.trans_apply]
  rw [flip_withZeroAnswer, compression_withZeroAnswer, answerCoord_flip, answerCoord_compression,
    answerCoord_lookup_withZeroAnswer]

/-- `[D⁻¹(x) = y] = F [D(x) = y] F`. -/
theorem diagProj_inverse_lookup (x y : Fin s) (ψ : EuclideanSpace ℂ (W × Database s)) :
    diagProj (fun p : W × Database s => p.2.inverse.lookup x = some y) ψ =
      CompressedQuery.flip W (diagProj (fun p : W × Database s => p.2.lookup x = some y)
        (CompressedQuery.flip W ψ)) := by
  ext ⟨a, I⟩
  simp only [diagProj_apply, flip_apply, Database.inverse_inverse]
  split_ifs <;> rfl

end Commute

/-- **[WT26, (46)] for one register**: on `H_{s,≤r}`
with any workspace and `4(r + 1) ≤ s`, the database assignment projector
`[D^{±1}(x) = y]` after `I_s` differs from `I_s` after the permutation assignment projector
`[π^{±1}(x) = y]` by at most `(4/√s + 2 (2/(s − r))^{1/2}) ‖χ‖`. -/
theorem norm_assignProj_iso_sub_le (inv : Bool) (x y : Fin s) {r : ℕ} (hr : 4 * (r + 1) ≤ s)
    {χ : EuclideanSpace ℂ (W × Equiv.Perm (Fin s))}
    (hχ : WorkspaceKnowledge.Supported (levelLE s r) χ) :
    ‖diagProj (fun p : W × Database s => (if inv then p.2.inverse else p.2).lookup x = some y)
          (iso W s χ) -
        iso W s (diagProj (fun p : W × Equiv.Perm (Fin s) =>
          Query.permutationAnswer inv p.2 x = y) χ)‖ ≤
      (4 / Real.sqrt s + 2 * Real.sqrt (2 / ((s - r : ℕ) : ℝ))) * ‖χ‖ := by
  have hr1 : r + 1 ≤ s := by omega
  have hζ : SupportedOn (fun p => p.2.size ≤ r) (iso W s χ) := supportedOn_iso_of_level hχ
  have hnorm : ‖iso W s χ‖ = ‖χ‖ := (iso W s).norm_map χ
  -- (18) for `χ ⊗ |0⟩`, with the one-hot encoding
  have h18 := norm_cpQuery_iso_sub_le (oneHot s) inv x hr (supported_withZeroAnswer (w := s) hχ)
  -- the compression part, read at the answer `e_y`
  have hcomp : ‖diagProj (fun p : W × Database s =>
        (if inv then p.2.inverse else p.2).lookup x = some y) (iso W s χ) -
      answerCoord (oneHot s y) (cpQuery W (oneHot s) inv x
        (iso (W × BasisLookup.Bits s) s (withZeroAnswer χ)))‖ ≤
      2 * Real.sqrt (2 / ((s - r : ℕ) : ℝ)) * ‖χ‖ := by
    rw [iso_withZeroAnswer, ← hnorm]
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [answerCoord_cpQuery_false]
      exact norm_diagProj_sub_compression_le x y hr1 hζ
    · simp only [↓reduceIte]
      rw [answerCoord_cpQuery_true, diagProj_inverse_lookup, ← map_sub,
        LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (CompressedQuery.flip W)
          (iso W s χ)]
      refine norm_diagProj_sub_compression_le x y hr1 ?_
      rintro ⟨a, I⟩ hI
      rw [flip_apply]
      exact hζ (a, I.inverse) (by simpa only [Database.inverse_size] using hI)
  -- the standard query part, read at the answer `e_y`
  have hperm : iso W s (diagProj (fun p : W × Equiv.Perm (Fin s) =>
        Query.permutationAnswer inv p.2 x = y) χ) =
      answerCoord (oneHot s y) (iso (W × BasisLookup.Bits s) s
        (permQuery W (oneHot s) inv x (withZeroAnswer χ))) := by
    rw [answerCoord_iso, answerCoord_permQuery_withZeroAnswer]
  rw [hperm]
  calc _ = ‖(diagProj (fun p : W × Database s =>
          (if inv then p.2.inverse else p.2).lookup x = some y) (iso W s χ) -
        answerCoord (oneHot s y) (cpQuery W (oneHot s) inv x
          (iso (W × BasisLookup.Bits s) s (withZeroAnswer χ)))) +
        answerCoord (oneHot s y) (cpQuery W (oneHot s) inv x
          (iso (W × BasisLookup.Bits s) s (withZeroAnswer χ)) -
          iso (W × BasisLookup.Bits s) s (permQuery W (oneHot s) inv x (withZeroAnswer χ)))‖ := by
        rw [map_sub]
        congr 1
        abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt (2 / ((s - r : ℕ) : ℝ)) * ‖χ‖ +
        4 / Real.sqrt s * ‖(withZeroAnswer χ :
          EuclideanSpace ℂ ((W × BasisLookup.Bits s) × Equiv.Perm (Fin s)))‖ :=
        add_le_add hcomp ((norm_answerCoord_le _ _).trans h18)
    _ = _ := by
        rw [norm_withZeroAnswer]
        ring

end OneRegister

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℕ)

/-- An assignment test against register `reg`: in direction `inv = false` it asks
`π_reg(pt) ∈ vals`, in direction `inv = true` it asks `π_reg⁻¹(pt) ∈ vals`. -/
structure AssignTest where
  /-- The tested register. -/
  reg : κ
  /-- The direction: `false` tests `π(pt)`, `true` tests `π⁻¹(pt)`. -/
  inv : Bool
  /-- The tested point. -/
  pt : Fin (s reg)
  /-- The accepted values. -/
  vals : Finset (Fin (s reg))

variable {s}

/-- The test holds for permutation registers `π`. -/
def AssignTest.HoldsP (T : AssignTest s) (π : PermReg s) : Prop :=
  Query.permutationAnswer T.inv (π T.reg) T.pt ∈ T.vals

/-- The test holds for database registers `D`: the tested value is recorded and accepted. -/
def AssignTest.HoldsD (T : AssignTest s) (D : DbReg s) : Prop :=
  ∃ y ∈ T.vals, (if T.inv then (D T.reg).inverse else D T.reg).lookup T.pt = some y

variable {C A : Type*} [Fintype C] [Fintype A] {m : ℕ}

/-- `Π_{x→Y,P}`: in the control sector `c`, the projector onto the permutations passing all tests
`tests c i`. -/
def testProjP (tests : C → Fin m → AssignTest s) :
    EuclideanSpace ℂ ((C × A) × PermReg s) →L[ℂ] EuclideanSpace ℂ ((C × A) × PermReg s) :=
  diagProj fun p => ∀ i, (tests p.1.1 i).HoldsP p.2

/-- `Π_{x→Y,I}`: in the control sector `c`, the projector onto the databases passing all tests
`tests c i`. -/
def testProjD (tests : C → Fin m → AssignTest s) :
    EuclideanSpace ℂ ((C × A) × DbReg s) →L[ℂ] EuclideanSpace ℂ ((C × A) × DbReg s) :=
  diagProj fun p => ∀ i, (tests p.1.1 i).HoldsD p.2

section Diag

variable {X : Type*} [Fintype X]

private theorem diagProj_diagProj (p q : X → Prop) (ψ : EuclideanSpace ℂ X) :
    diagProj p (diagProj q ψ) = diagProj (fun x => p x ∧ q x) ψ := by
  ext x
  simp only [diagProj_apply]
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

private theorem diagProj_congr {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    diagProj p = diagProj q :=
  congrArg diagProj (funext fun x => propext (h x))

private theorem diagProj_of_imp {p q : X → Prop} (h : ∀ x, q x → p x)
    (ψ : EuclideanSpace ℂ X) : diagProj p (diagProj q ψ) = diagProj q ψ := by
  ext x
  simp only [diagProj_apply]
  by_cases hq : q x
  · simp [hq, h x hq]
  · simp [hq]

/-- Pythagoras over the values of a coordinate function `f`. -/
private theorem norm_sq_eq_sum_diagProj {Y : Type*} [Fintype Y] (f : X → Y)
    (ψ : EuclideanSpace ℂ X) : ‖ψ‖ ^ 2 = ∑ y, ‖diagProj (fun x => f x = y) ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, diagProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

private theorem sum_norm_sq_diagProj_eq_le {Y : Type*} (f : X → Y) (V : Finset Y)
    (ψ : EuclideanSpace ℂ X) : ∑ y ∈ V, ‖diagProj (fun x => f x = y) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, diagProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

private theorem diagProj_mem_eq_sum {Y : Type*} (f : X → Y) (V : Finset Y)
    (ψ : EuclideanSpace ℂ X) :
    diagProj (fun x => f x ∈ V) ψ = ∑ y ∈ V, diagProj (fun x => f x = y) ψ := by
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [diagProj_apply]
  rw [Finset.sum_ite_eq]

private theorem norm_sub_diagProj_le_of_imp {p q : X → Prop} (h : ∀ x, q x → p x)
    (w : EuclideanSpace ℂ X) : ‖w - diagProj p w‖ ≤ ‖w - diagProj q w‖ := by
  have h2 : ‖w - diagProj p w‖ ^ 2 ≤ ‖w - diagProj q w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [PiLp.sub_apply, diagProj_apply]
    by_cases hp : p x
    · simp [hp]
    · have hq : ¬ q x := fun hq => hp (h x hq)
      simp [hp, hq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

private theorem diagProj_linearLift {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : β → Prop) (ψ : EuclideanSpace ℂ α) :
    diagProj p (Query.linearLift e ψ) = Query.linearLift e (diagProj (fun a => p (e a)) ψ) := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [Query.linearLift_apply, diagProj_apply, diagProj_apply, Query.linearLift_apply]

/-- The squared union bound for commuting diagonal projectors:
`‖v − Π_{∀ j, p j} v‖² ≤ ∑_j ‖v − Π_{p j} v‖²`. -/
theorem norm_sq_sub_diagProj_forall_le {J : Type*} [Fintype J] (p : J → X → Prop)
    (v : EuclideanSpace ℂ X) :
    ‖v - diagProj (fun x => ∀ j, p j x) v‖ ^ 2 ≤ ∑ j, ‖v - diagProj (p j) v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, diagProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hall : ∀ j, p j x
  · simp [hall]
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    simp only [hall, ite_false, sub_zero]
    have h := Finset.single_le_sum (f := fun k : J => ‖v x - if p k x then v x else 0‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    simpa only [hj, ite_false, sub_zero] using h

end Diag

private theorem linearLift_symm {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Query.linearLift e).symm = Query.linearLift e.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm e

/-- The constant of (46) at a level `r` with `2r ≤ S` is at most `8/√s₀` when `0 < s₀ ≤ S`. -/
private theorem assign_const_le {S r s₀ : ℕ} (hs₀ : 0 < s₀) (hS : s₀ ≤ S) (hr : 2 * r ≤ S) :
    4 / Real.sqrt S + 2 * Real.sqrt (2 / ((S - r : ℕ) : ℝ)) ≤ 8 / Real.sqrt s₀ := by
  have hs₀R : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  have hSR : (0 : ℝ) < S := by exact_mod_cast (lt_of_lt_of_le hs₀ hS)
  have hrR : (2 : ℝ) * r ≤ S := by exact_mod_cast hr
  have hcast : ((S - r : ℕ) : ℝ) = S - r := Nat.cast_sub (by omega)
  have h1 : 2 / ((S - r : ℕ) : ℝ) ≤ 4 / S := by
    rw [hcast, div_le_div_iff₀ (by linarith) hSR]
    linarith
  have h2 : Real.sqrt (2 / ((S - r : ℕ) : ℝ)) ≤ 2 / Real.sqrt S := by
    calc Real.sqrt (2 / ((S - r : ℕ) : ℝ)) ≤ Real.sqrt (4 / S) := Real.sqrt_le_sqrt h1
      _ = 2 / Real.sqrt S := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : 8 / Real.sqrt S ≤ 8 / Real.sqrt s₀ :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hs₀R)
      (Real.sqrt_le_sqrt (by exact_mod_cast hS))
  calc 4 / Real.sqrt S + 2 * Real.sqrt (2 / ((S - r : ℕ) : ℝ))
      ≤ 4 / Real.sqrt S + 2 * (2 / Real.sqrt S) := by gcongr
    _ = 8 / Real.sqrt S := by ring
    _ ≤ 8 / Real.sqrt s₀ := h3

/-- The one-record database of a single-value assignment test: `{x ↦ y}` in the forward
direction, `{y ↦ x}` in the inverse direction. -/
def assignDb {n : ℕ} (inv : Bool) (x y : Fin n) : Database n :=
  if inv then Database.empty.set y x else Database.empty.set x y

/-- A permutation extends `assignDb inv x y` iff `π^{±1}(x) = y`. -/
theorem extends_assignDb_iff {n : ℕ} (inv : Bool) (x y : Fin n) (π : Equiv.Perm (Fin n)) :
    PermutationExtensions.Extends (assignDb inv x y) π ↔ Query.permutationAnswer inv π x = y := by
  cases inv
  · simp [assignDb, PermutationExtensions.Extends, Query.permutationAnswer]
  · simp only [assignDb, PermutationExtensions.Extends, Query.permutationAnswer]
    simp only [↓reduceIte, Database.mem_set, Database.empty_edges, Finset.notMem_empty, ne_eq,
      false_and, or_false, and_imp, forall_eq_apply_imp_iff, forall_eq]
    rw [Equiv.symm_apply_eq, eq_comm]

/-- `assignDb inv x y` has (at most) one record. -/
theorem assignDb_size_le {n : ℕ} (inv : Bool) (x y : Fin n) : (assignDb inv x y).size ≤ 1 := by
  cases inv
  · simpa [assignDb] using Database.set_size_le (Database.empty : Database n) x y
  · simpa [assignDb] using Database.set_size_le (Database.empty : Database n) y x

section Registers

variable {W : Type*} [Fintype W]

/-- `I_P` commutes with diagonal projectors that read only the workspace. -/
theorem prodIso_diagProj_workspace (q : W → Prop) (ψ : EuclideanSpace ℂ (W × PermReg s)) :
    prodIso s W (diagProj (fun p => q p.1) ψ) = diagProj (fun p => q p.1) (prodIso s W ψ) := by
  ext p
  change (prodMap s W _).ofLp p = _
  rw [diagProj_apply]
  change (prodMap s W _).ofLp p = if q p.1 then (prodMap s W ψ).ofLp p else 0
  simp only [prodMap, LinearMap.coe_mk, AddHom.coe_mk, diagProj_apply]
  by_cases hq : q p.1 <;> simp [hq]

omit [Fintype κ] [Fintype W] in
private theorem sliceAt_add (j : κ) (ψ φ : EuclideanSpace ℂ (W × PermReg s)) (a : W)
    (ρ : RestP s j) :
    sliceAt s W j (ψ + φ) a ρ = sliceAt s W j ψ a ρ + sliceAt s W j φ a ρ := by
  ext π
  simp [sliceAt]

omit [Fintype κ] [Fintype W] in
private theorem supportedAt_add {j : κ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ φ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W j K ψ)
    (hφ : SupportedAt s W j K φ) : SupportedAt s W j K (ψ + φ) := fun a ρ => by
  rw [sliceAt_add]
  exact K.add_mem (hψ a ρ) (hφ a ρ)

omit [Fintype κ] [Fintype W] in
private theorem supportedAt_zero (j : κ)
    (K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))) :
    SupportedAt s W j K 0 := fun a ρ => by
  have h : sliceAt s W j (0 : EuclideanSpace ℂ (W × PermReg s)) a ρ = 0 := by
    ext π
    simp [sliceAt]
  rw [h]
  exact K.zero_mem

omit [Fintype κ] [Fintype W] in
private theorem supportedAt_sum {ι : Type*} (j : κ)
    {K : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))} (S : Finset ι)
    (f : ι → EuclideanSpace ℂ (W × PermReg s)) (hf : ∀ i ∈ S, SupportedAt s W j K (f i)) :
    SupportedAt s W j K (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using supportedAt_zero j K
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact supportedAt_add (hf k (Finset.mem_insert_self k S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype κ] [Fintype W] in
private theorem supportedAt_mono {j : κ}
    {K K' : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin (s j))))}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W j K ψ) (hK : K ≤ K') :
    SupportedAt s W j K' ψ := fun a ρ => hK (hψ a ρ)

omit [Fintype κ] [Fintype W] in
private theorem splitW_symm_apply_self (j : κ) (a : (W × RestD s j) × Database (s j)) :
    ((splitW s W j).symm a).2 j = a.2 := by
  change (Equiv.piSplitAt j fun i => Database (s i)).symm (a.2, a.1.2) j = a.2
  simp [Equiv.piSplitAt_symm_apply]

/-! ### Multi-register (46) -/

/-- **(46) of [WT26] on register `j` of `I_P`**: on vectors whose register `j` is at level at
most `r`, with `4(r + 1) ≤ s_j`, the database assignment projector `[D_j^{±1}(x) = y]` after
`I_P` differs from `I_P` after the permutation assignment projector `[π_j^{±1}(x) = y]` by at
most `(4/√s_j + 2 (2/(s_j − r))^{1/2}) ‖φ‖`. -/
theorem norm_assignProjAt_prodIso_sub_le (j : κ) (inv : Bool) (x y : Fin (s j)) {r : ℕ}
    (hr : 4 * (r + 1) ≤ s j) {φ : EuclideanSpace ℂ (W × PermReg s)}
    (hφ : SupportedAt s W j (levelLE (s j) r) φ) :
    ‖diagProj (fun p : W × DbReg s => (if inv then (p.2 j).inverse else p.2 j).lookup x = some y)
          (prodIso s W φ) -
        prodIso s W (diagProj (fun p : W × PermReg s =>
          Query.permutationAnswer inv (p.2 j) x = y) φ)‖ ≤
      (4 / Real.sqrt (s j) + 2 * Real.sqrt (2 / ((s j - r : ℕ) : ℝ))) * ‖φ‖ := by
  set χ := restIso s W j (Query.linearLift (splitPW s W j) φ) with hχdef
  have hχ : WorkspaceKnowledge.Supported (levelLE (s j) r) χ :=
    supported_restIso j ((supportedAt_iff_supported_split s W j _ φ).mp hφ)
  have hnorm : ‖χ‖ = ‖φ‖ := by
    rw [hχdef, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  have hP : Query.linearLift (splitPW s W j)
      (diagProj (fun p : W × PermReg s => Query.permutationAnswer inv (p.2 j) x = y) φ) =
      diagProj (fun q : (W × RestP s j) × Equiv.Perm (Fin (s j)) =>
        Query.permutationAnswer inv q.2 x = y) (Query.linearLift (splitPW s W j) φ) := by
    rw [diagProj_linearLift]
    rfl
  have hR := restIso_diagProj j (fun _ π => Query.permutationAnswer inv π x = y)
    (Query.linearLift (splitPW s W j) φ)
  rw [prodIso_split s W j φ, prodIso_split s W j, hP, hR, ← hχdef, linearLift_symm,
    diagProj_linearLift, ← map_sub, LinearIsometryEquiv.norm_map, ← hnorm]
  simp only [splitW_symm_apply_self]
  exact norm_assignProj_iso_sub_le inv x y hr hχ

/-! ### Level bookkeeping for the test projectors -/

private theorem assignProjP_eq_extendsProjPAt (j : κ) (inv : Bool) (x y : Fin (s j)) :
    diagProj (fun p : W × PermReg s => Query.permutationAnswer inv (p.2 j) x = y) =
      extendsProjPAt s W j (assignDb inv x y) := by
  unfold extendsProjPAt
  exact diagProj_congr fun p => (extends_assignDb_iff inv x y (p.2 j)).symm

/-- A single-value assignment test `[π_j^{±1}(x) = y]` raises the level of every register by at
most one ([WT26, Observation 2.7] with the one-record database `assignDb inv x y`). -/
theorem supportedAt_assignProjP {i j : κ} (inv : Bool) (x y : Fin (s j)) {r : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i (levelLE (s i) r) ψ) :
    SupportedAt s W i (levelLE (s i) (r + 1))
      (diagProj (fun p : W × PermReg s => Query.permutationAnswer inv (p.2 j) x = y) ψ) := by
  rw [assignProjP_eq_extendsProjPAt]
  by_cases hij : i = j
  · subst hij
    exact supportedAt_mono (supportedAt_extendsProjPAt_self i _ hψ)
      (levelLE_mono (Nat.add_le_add_left (assignDb_size_le inv x y) r))
  · exact supportedAt_extendsProjPAt_ne hij _ (supportedAt_mono hψ (levelLE_mono (Nat.le_succ r)))

private theorem holdsP_proj_eq_sum (T : AssignTest s) (ψ : EuclideanSpace ℂ (W × PermReg s)) :
    diagProj (fun p : W × PermReg s => T.HoldsP p.2) ψ =
      ∑ y ∈ T.vals, diagProj (fun p : W × PermReg s =>
        Query.permutationAnswer T.inv (p.2 T.reg) T.pt = y) ψ :=
  diagProj_mem_eq_sum (fun p : W × PermReg s => Query.permutationAnswer T.inv (p.2 T.reg) T.pt)
    T.vals ψ

/-- An assignment test (with a set of accepted values) raises the level of every register by at
most one. -/
theorem supportedAt_holdsP_proj (i : κ) (T : AssignTest s) {r : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i (levelLE (s i) r) ψ) :
    SupportedAt s W i (levelLE (s i) (r + 1))
      (diagProj (fun p : W × PermReg s => T.HoldsP p.2) ψ) := by
  rw [holdsP_proj_eq_sum]
  exact supportedAt_sum i _ _ fun y _ => supportedAt_assignProjP _ _ _ hψ

private theorem supportedAt_testsP_finset (i : κ) (T : Fin m → AssignTest s) {r : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i (levelLE (s i) r) ψ)
    (S : Finset (Fin m)) :
    SupportedAt s W i (levelLE (s i) (r + S.card))
      (diagProj (fun p : W × PermReg s => ∀ k ∈ S, (T k).HoldsP p.2) ψ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : diagProj (fun p : W × PermReg s => ∀ k ∈ (∅ : Finset (Fin m)), (T k).HoldsP p.2) ψ =
        ψ := by
      ext p
      simp [diagProj_apply]
    rw [h]
    simpa using hψ
  | insert k S hk ih =>
    have h : diagProj (fun p : W × PermReg s => ∀ k' ∈ insert k S, (T k').HoldsP p.2) ψ =
        diagProj (fun p : W × PermReg s => (T k).HoldsP p.2)
          (diagProj (fun p : W × PermReg s => ∀ k' ∈ S, (T k').HoldsP p.2) ψ) := by
      rw [diagProj_diagProj, diagProj_congr fun p => Finset.forall_mem_insert _ _ _]
    rw [h, Finset.card_insert_of_notMem hk, ← add_assoc]
    exact supportedAt_holdsP_proj i (T k) ih

/-- `m` assignment tests raise the level of every register by at most `m`. -/
theorem supportedAt_testsP (i : κ) (T : Fin m → AssignTest s) {r : ℕ}
    {ψ : EuclideanSpace ℂ (W × PermReg s)} (hψ : SupportedAt s W i (levelLE (s i) r) ψ) :
    SupportedAt s W i (levelLE (s i) (r + m))
      (diagProj (fun p : W × PermReg s => ∀ k, (T k).HoldsP p.2) ψ) := by
  have h := supportedAt_testsP_finset i T hψ Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  simpa using h

/-! ### One test, one control sector -/

/-- One assignment test after `I_P`: if `η` passes the test `T` on permutations and its tested
register is at level at most `r`, with `4(r + 2) ≤ s₀ ≤ s_reg`, then the part of `I_P η` failing
the test on databases has squared norm at most `(64/s₀) |vals| ‖η‖²`. -/
theorem norm_sq_sub_holdsD_proj_le (T : AssignTest s) {r s₀ : ℕ} (hr : 4 * (r + 2) ≤ s₀)
    (hreg : s₀ ≤ s T.reg) {η : EuclideanSpace ℂ (W × PermReg s)}
    (hηT : diagProj (fun p : W × PermReg s => T.HoldsP p.2) η = η)
    (hη : SupportedAt s W T.reg (levelLE (s T.reg) r) η) :
    ‖prodIso s W η - diagProj (fun p : W × DbReg s => T.HoldsD p.2) (prodIso s W η)‖ ^ 2 ≤
      64 / s₀ * T.vals.card * ‖η‖ ^ 2 := by
  set P : Fin (s T.reg) →
      EuclideanSpace ℂ (W × PermReg s) →L[ℂ] EuclideanSpace ℂ (W × PermReg s) :=
    fun y => diagProj (fun p : W × PermReg s => Query.permutationAnswer T.inv (p.2 T.reg) T.pt = y)
  set QD := diagProj (fun p : W × DbReg s => T.HoldsD p.2)
  have hs₀ : 0 < s₀ := by omega
  have hs₀R : (0 : ℝ) < s₀ := by exact_mod_cast hs₀
  -- each accepted value `y` contributes at most `(8/√s₀) ‖P y η‖`
  have hy : ∀ y ∈ T.vals, ‖prodIso s W (P y η) - QD (prodIso s W (P y η))‖ ≤
      8 / Real.sqrt s₀ * ‖P y η‖ := by
    intro y hyT
    set Qy := diagProj (fun p : W × DbReg s =>
      (if T.inv then (p.2 T.reg).inverse else p.2 T.reg).lookup T.pt = some y)
    have hPP : P y (P y η) = P y η := diagProj_of_imp (fun _ h => h) η
    have hlev : SupportedAt s W T.reg (levelLE (s T.reg) (r + 1)) (P y η) :=
      supportedAt_assignProjP T.inv T.pt y hη
    calc ‖prodIso s W (P y η) - QD (prodIso s W (P y η))‖
        ≤ ‖prodIso s W (P y η) - Qy (prodIso s W (P y η))‖ :=
          norm_sub_diagProj_le_of_imp (fun p hp => ⟨y, hyT, hp⟩) _
      _ = ‖Qy (prodIso s W (P y η)) - prodIso s W (P y (P y η))‖ := by
          rw [hPP, norm_sub_rev]
      _ ≤ (4 / Real.sqrt (s T.reg) + 2 * Real.sqrt (2 / ((s T.reg - (r + 1) : ℕ) : ℝ))) *
            ‖P y η‖ :=
          norm_assignProjAt_prodIso_sub_le T.reg T.inv T.pt y (by omega) hlev
      _ ≤ 8 / Real.sqrt s₀ * ‖P y η‖ :=
          mul_le_mul_of_nonneg_right (assign_const_le hs₀ hreg (by omega)) (norm_nonneg _)
  -- `η = ∑_{y ∈ vals} P y η`
  have hsum : prodIso s W η - QD (prodIso s W η) =
      ∑ y ∈ T.vals, (prodIso s W (P y η) - QD (prodIso s W (P y η))) := by
    conv_lhs => rw [← hηT, holdsP_proj_eq_sum, map_sum, map_sum]
    rw [Finset.sum_sub_distrib]
  have hnorm : ‖prodIso s W η - QD (prodIso s W η)‖ ≤
      8 / Real.sqrt s₀ * ∑ y ∈ T.vals, ‖P y η‖ := by
    rw [hsum, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hy)
  -- Cauchy–Schwarz over the orthogonal `P y η`
  have hcs : (∑ y ∈ T.vals, ‖P y η‖) ^ 2 ≤ T.vals.card * ‖η‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      (sum_norm_sq_diagProj_eq_le _ T.vals η) (Nat.cast_nonneg _))
  calc ‖prodIso s W η - QD (prodIso s W η)‖ ^ 2
      ≤ (8 / Real.sqrt s₀ * ∑ y ∈ T.vals, ‖P y η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 64 / s₀ * (∑ y ∈ T.vals, ‖P y η‖) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hs₀R.le]
        norm_num
    _ ≤ 64 / s₀ * (T.vals.card * ‖η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 64 / s₀ * T.vals.card * ‖η‖ ^ 2 := by ring

/-- **Lemma 3.11 in one control sector**: for fixed tests whose registers are at level at most
`t` in `ξ`, with `4(t + m + 4) ≤ s₀ ≤ s_reg`, the part of `I_P Π_{x→Y,P} ξ` failing the database
tests has squared norm at most `(64/s₀) (∑_i |vals_i|) ‖Π_{x→Y,P} ξ‖²`. -/
theorem norm_sq_sub_testsD_proj_le (T : Fin m → AssignTest s) {t s₀ : ℕ}
    (hs₀ : 4 * (t + m + 4) ≤ s₀) (hreg : ∀ i, s₀ ≤ s (T i).reg)
    {ξ : EuclideanSpace ℂ (W × PermReg s)}
    (hξ : ∀ i, SupportedAt s W (T i).reg (levelLE (s (T i).reg) t) ξ) :
    ‖prodIso s W (diagProj (fun p : W × PermReg s => ∀ k, (T k).HoldsP p.2) ξ) -
        diagProj (fun p : W × DbReg s => ∀ k, (T k).HoldsD p.2)
          (prodIso s W (diagProj (fun p : W × PermReg s => ∀ k, (T k).HoldsP p.2) ξ))‖ ^ 2 ≤
      64 / s₀ * (∑ i, ((T i).vals.card : ℝ)) *
        ‖diagProj (fun p : W × PermReg s => ∀ k, (T k).HoldsP p.2) ξ‖ ^ 2 := by
  refine (norm_sq_sub_diagProj_forall_le (fun k (p : W × DbReg s) => (T k).HoldsD p.2)
    (prodIso s W (diagProj (fun p : W × PermReg s => ∀ k, (T k).HoldsP p.2) ξ))).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact norm_sq_sub_holdsD_proj_le (T i) (r := t + m) (by omega) (hreg i)
    (diagProj_of_imp (fun _ h => h i) ξ) (supportedAt_testsP (T i).reg T (hξ i))

end Registers

/-! ### Control sectors and the final assembly -/

/-- In the control sector `c`, `Π_{x→Y,P}` is the product of the tests `tests c i`. -/
theorem sector_testProjP (tests : C → Fin m → AssignTest s) (c : C)
    (ξ : EuclideanSpace ℂ ((C × A) × PermReg s)) :
    diagProj (fun p : (C × A) × PermReg s => p.1.1 = c) (testProjP tests ξ) =
      diagProj (fun p : (C × A) × PermReg s => ∀ k, (tests c k).HoldsP p.2)
        (diagProj (fun p : (C × A) × PermReg s => p.1.1 = c) ξ) := by
  unfold testProjP
  rw [diagProj_diagProj, diagProj_diagProj]
  refine congrArg (fun T => T ξ) (diagProj_congr fun p => ?_)
  constructor
  · rintro ⟨hc, h⟩
    subst hc
    exact ⟨h, rfl⟩
  · rintro ⟨h, hc⟩
    subst hc
    exact ⟨rfl, h⟩

/-- In the control sector `c`, `Π_{x→Y,I}` is the product of the tests `tests c i`. -/
theorem sector_testProjD (tests : C → Fin m → AssignTest s) (c : C)
    (ψ : EuclideanSpace ℂ ((C × A) × DbReg s)) :
    diagProj (fun p : (C × A) × DbReg s => p.1.1 = c) (testProjD tests ψ) =
      diagProj (fun p : (C × A) × DbReg s => ∀ k, (tests c k).HoldsD p.2)
        (diagProj (fun p : (C × A) × DbReg s => p.1.1 = c) ψ) := by
  unfold testProjD
  rw [diagProj_diagProj, diagProj_diagProj]
  refine congrArg (fun T => T ψ) (diagProj_congr fun p => ?_)
  constructor
  · rintro ⟨hc, h⟩
    subst hc
    exact ⟨h, rfl⟩
  · rintro ⟨h, hc⟩
    subst hc
    exact ⟨rfl, h⟩

/-- The squared error of Lemma 3.11, summed over the control sectors:
`‖(1 − Π_{x→Y,I}) I_P Π_{x→Y,P} ξ‖² ≤ (64 Y/s₀) ‖Π_{x→Y,P} ξ‖²`. -/
theorem norm_sq_sub_testProjD_le (tests : C → Fin m → AssignTest s) (t s₀ Y : ℕ)
    (hs₀ : 4 * (t + m + 4) ≤ s₀) (hreg : ∀ c i, s₀ ≤ s (tests c i).reg)
    (hY : ∀ c, ∑ i, (tests c i).vals.card ≤ Y)
    (ξ : EuclideanSpace ℂ ((C × A) × PermReg s))
    (hξ : ∀ c i, SupportedAt s (C × A) (tests c i).reg (levelLE (s (tests c i).reg) t)
      (diagProj (fun p => p.1.1 = c) ξ)) :
    ‖prodIso s (C × A) (testProjP tests ξ) -
        testProjD tests (prodIso s (C × A) (testProjP tests ξ))‖ ^ 2 ≤
      64 * Y / s₀ * ‖testProjP tests ξ‖ ^ 2 := by
  rw [norm_sq_eq_sum_diagProj (fun p : (C × A) × DbReg s => p.1.1),
    norm_sq_eq_sum_diagProj (fun p : (C × A) × PermReg s => p.1.1) (testProjP tests ξ),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hI := prodIso_diagProj_workspace (s := s) (fun a : C × A => a.1 = c) (testProjP tests ξ)
  beta_reduce at hI
  rw [map_sub, sector_testProjD, ← hI, sector_testProjP]
  have hYc : (∑ i, ((tests c i).vals.card : ℝ)) ≤ Y := by exact_mod_cast hY c
  calc _ ≤ 64 / s₀ * (∑ i, ((tests c i).vals.card : ℝ)) *
        ‖diagProj (fun p : (C × A) × PermReg s => ∀ k, (tests c k).HoldsP p.2)
          (diagProj (fun p : (C × A) × PermReg s => p.1.1 = c) ξ)‖ ^ 2 :=
        norm_sq_sub_testsD_proj_le (tests c) hs₀ (hreg c) (hξ c)
    _ ≤ 64 / s₀ * Y *
        ‖diagProj (fun p : (C × A) × PermReg s => ∀ k, (tests c k).HoldsP p.2)
          (diagProj (fun p : (C × A) × PermReg s => p.1.1 = c) ξ)‖ ^ 2 := by
        gcongr
    _ = _ := by ring

/-- **[WT26, Lemma 3.11]**, with coherent control and inverse tests: in every control sector `c`,
let the registers tested there be at level at most `t` (in the sector `c` of `ξ`), let
`4(t + m + 4) ≤ s₀ ≤ s_reg` for every tested register, and `∑_i |vals_i| ≤ Y` in every control
sector. Then
`‖Π_{x→Y,P} ξ‖ ≤ ‖Π_{x→Y,I} I_P ξ‖ + 10 (Y / s₀)^{1/2} ‖ξ‖`. -/
theorem lemma_3_11 (tests : C → Fin m → AssignTest s) (t s₀ Y : ℕ)
    (hs₀ : 4 * (t + m + 4) ≤ s₀) (hreg : ∀ c i, s₀ ≤ s (tests c i).reg)
    (hY : ∀ c, ∑ i, (tests c i).vals.card ≤ Y)
    (ξ : EuclideanSpace ℂ ((C × A) × PermReg s))
    (hξ : ∀ c i, SupportedAt s (C × A) (tests c i).reg (levelLE (s (tests c i).reg) t)
      (diagProj (fun p => p.1.1 = c) ξ)) :
    ‖testProjP tests ξ‖ ≤
      ‖testProjD tests (prodIso s (C × A) ξ)‖ + 10 * Real.sqrt ((Y : ℝ) / s₀) * ‖ξ‖ := by
  have hsq := norm_sq_sub_testProjD_le tests t s₀ Y hs₀ hreg hY ξ hξ
  set η := testProjP tests ξ
  set v := prodIso s (C × A) η with hvdef
  set w := prodIso s (C × A) ξ with hwdef
  set R := Real.sqrt ((Y : ℝ) / s₀) with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  -- the error term: `‖(1 − Π_{x→Y,I}) I_P η‖ ≤ 8 (Y/s₀)^{1/2} ‖η‖`
  have hkey : ‖v - testProjD tests v‖ ≤ 8 * R * ‖η‖ := by
    have hrhs : (8 * R * ‖η‖) ^ 2 = 64 * Y / s₀ * ‖η‖ ^ 2 := by
      rw [mul_pow, mul_pow, hRdef, Real.sq_sqrt (by positivity)]
      ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
      (hsq.trans hrhs.ge)
  -- `‖η‖² = ⟨η, ξ⟩ = ⟨I_P η, I_P ξ⟩`
  have hηη : inner ℂ η ξ = inner ℂ η η := by
    have hPP : testProjP tests η = η := diagProj_of_imp (fun _ h => h) ξ
    calc inner ℂ η ξ = inner ℂ (testProjP tests η) ξ := by rw [hPP]
      _ = inner ℂ η η := inner_diagProj_left _ _ _
  have hnormsq : ‖η‖ ^ 2 = RCLike.re (inner ℂ v w) := by
    rw [hvdef, hwdef, LinearIsometry.inner_map_map, hηη, inner_self_eq_norm_sq]
  -- `⟨I_P η, I_P ξ⟩ = ⟨I_P η, Π_{x→Y,I} I_P ξ⟩ + ⟨(1 − Π_{x→Y,I}) I_P η, I_P ξ⟩`
  have hsplit : inner ℂ v w = inner ℂ v (testProjD tests w) +
      inner ℂ (v - testProjD tests v) w := by
    have hQ : inner ℂ (testProjD tests v) w = inner ℂ v (testProjD tests w) :=
      inner_diagProj_left _ _ _
    rw [inner_sub_left, hQ]
    ring
  have h1 := re_inner_le_norm (𝕜 := ℂ) v (testProjD tests w)
  have h2 := re_inner_le_norm (𝕜 := ℂ) (v - testProjD tests v) w
  have hv : ‖v‖ = ‖η‖ := LinearIsometry.norm_map _ _
  have hw : ‖w‖ = ‖ξ‖ := LinearIsometry.norm_map _ _
  rw [hv] at h1
  rw [hw] at h2
  have h3 : ‖v - testProjD tests v‖ * ‖ξ‖ ≤ 8 * R * ‖η‖ * ‖ξ‖ :=
    mul_le_mul_of_nonneg_right hkey (norm_nonneg _)
  have h4 : 8 * R * ‖η‖ * ‖ξ‖ ≤ 10 * R * ‖η‖ * ‖ξ‖ := by
    have := mul_nonneg (mul_nonneg hR (norm_nonneg η)) (norm_nonneg ξ)
    nlinarith
  have hmain : ‖η‖ * ‖η‖ ≤ ‖η‖ * (‖testProjD tests w‖ + 10 * R * ‖ξ‖) := by
    rw [← pow_two, hnormsq, hsplit, map_add]
    nlinarith
  rcases (norm_nonneg η).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left hmain hpos

end QuantumQueryProblems.WeldedTrees.PermOracle
