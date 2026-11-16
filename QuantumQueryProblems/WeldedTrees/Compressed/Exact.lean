import QuantumQueryProblems.WeldedTrees.Compressed.Ordinary

/-!
# The five-call oracle and the exact compressed welded trees oracle (WT2)

[WT26, Section 3.2, after Definition 3.4]: the intermediate oracle `O°_{wt}`, which writes its
computation into an intermediate register `Z = (Z_v, Z_f)` and invokes the permutations as
`σ_label⁻¹ · σ_b · σ_label · σ_b · σ_label⁻¹`; Observation 3.5; its ordinary and exact compressed
versions `cpWT°`, `cpWT^°`; the exact oracle `cpWT^ = I_Z† · cpWT^° · I_Z` (Definition 3.6); and
Observation 3.7.

**The calls.** Each call is a coherently controlled permutation query of `PermOracle` (its
instruction read from the workspace: the algorithm register and the rest of `Z`), XORing its
answer into one register:
1. and 5. `σ_label⁻¹(l)` into `Z_v` (`instrInv`), for a query `l ∈ [M]`; at `l = 0` the calls are
   skipped and `v = 0` (the entrance);
2. and 4. `σ_b^{±1}(e)` into `Z_f` (`instrEdge`), for `e = e_α(v)` in a permuted class `b`, `v`
   decoded from `Z_v` (`decV`); skipped if `v = ⊥` (the zero word at `l ≠ 0`), and for unpermuted
   edges, missing colors and indices that are not vertices;
3. `σ_label(w)` into the answer word (`instrFor`), for the neighbor `w = Nb(v, α, f)` computed from
   `Z` (`nbZ`), when `w ∉ {⊥, v, 0}`; when `w = v` the queried label `l` is XORed directly
   (`classicalPerm`), and for `w ∈ {0, ⊥}` nothing is done.
No call queries anything on the idle index, at addresses above `M`, or with a blank answer, where
`O^{(wt)}` is the identity. The answer word of call 3 is the algorithm's answer register, which may
be blank; `onSomeAnswer` applies the call on the nonblank answers and fixes the blank one.

The standard calls (`permQueryC`), the ordinary compressed calls (`cpQueryC`) and the exact ones
(`exactQueryC`, which uses the isometry of the queried register only) give `stdCircuit` (`O°_{wt}`),
`ordCircuit` (`cpWT°`) and `exactCircuit` (`cpWT^°`); `exactWT` is `I_Z† · cpWT^° · I_Z`.

## Main statements

* `stdCircuit_zEmb` (**[WT26, Observation 3.5]**): with `Z = |0, 0⟩`, `O°_{wt}` returns `Z` to
  `|0, 0⟩` and acts as `O^{(wt)}`.
* `exactCircuit_prodIso`, `exactWT_prodIso` (**[WT26, Observation 3.7, (42)]**):
  `cpWT^° I_P = I_P O°_{wt}` and `cpWT^ I_P = I_P O^{(wt)}`.
* `isSelfAdjoint_exactWT`, `norm_exactWT_le`, `supportedOn_exactWT`: `cpWT^` is a self-adjoint
  contraction that adds or removes at most five records.
* `exactRun_eq`, `stdRun_apply`: the run of an algorithm with `cpWT^` from empty databases is `I_P`
  applied to the purified standard run, whose permutation-register slices are the word-oracle runs
  `wordState A (oracleInput σ)` weighted by the uniform amplitude.
* `exactRun_supportedOn` (**[WT26, Observation 3.7]**): after `q` queries the databases satisfy
  `|L| ≤ 2q` and `|C| ≤ q`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Compressed

open QuantumQueryComplexity QuantumOracle BasisLookup PermOracle

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-- **The intermediate register** `Z = (Z_v, Z_f)` [WT26, Section 3.2]. -/
abbrev ZReg (n : ℕ) : Type := ZWord n × ZWord n

/-- The register `Z = |0, 0⟩`. -/
def zeroZ : ZReg n := (fun _ => false, fun _ => false)

/-- **Decoding `Z_v`**: `v = 0` (the entrance) for the query `l = 0`; otherwise the structural index
`x + 1` encoded by `zEnc` (value in `[1, M]`), and `⊥` for the zero word or a non-codeword. -/
def decV (l : Label n) (zv : ZWord n) : Option (Label n) :=
  if l = 0 then some 0
  else if h : 1 ≤ bitsVal zv ∧ bitsVal zv ≤ labelMax n then some ⟨bitsVal zv, by omega⟩
  else none

/-- **Decoding `Z_f` in class `b`**: the point `x` encoded by `zEnc` (value `x + 1`), `⊥`
otherwise. -/
def decF (b : EdgeClass ℓ) (zf : ZWord n) : Option (Fin (regSize n ℓ (some b))) :=
  if h : 1 ≤ bitsVal zf ∧ bitsVal zf ≤ regSize n ℓ (some b) then some ⟨bitsVal zf - 1, by omega⟩
  else none

/-- **The vertex and its neighbor computed from `Z`** ([WT26, step 3]): `v` decoded from `Z_v` and
`w = Nb(v, α, f)` with the edge value `f` decoded from `Z_f`; `none` if `v` or `w` is `⊥`. -/
def nbZ (l : Label n) (α : Color) (z : ZReg n) : Option (Label n × Label n) :=
  (decV l z.1).bind fun v =>
    (nbVia (ℓ := ℓ) (fun b _ _ => decF b z.2) v α).map fun w => (v, w)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Instruction of the inverse-label calls** (1st and 5th): query `σ_label⁻¹(l)` for a query
`l ∈ [M]` with a nonblank answer register; no query otherwise. -/
def instrInv (x : QB n W) : Instr (regSize n ℓ) :=
  match x.2.1, queryOf x with
  | some _, some (l, _) =>
    match ptOfLabel? l with
    | some p => some ⟨none, true, p⟩
    | none => none
  | _, _ => none

/-- **Instruction of the edge calls** (2nd and 4th): with `v` decoded from `Z_v`, the edge query
`edgeInstr v α`; no query if `v = ⊥`, on the idle index, at addresses above `M`, or with a blank
answer. -/
def instrEdge (x : QB n W) (zv : ZWord n) : Instr (regSize n ℓ) :=
  match x.2.1, queryOf x with
  | some _, some (l, α) =>
    match decV l zv with
    | some v => edgeInstr v α
    | none => none
  | _, _ => none

/-- **Instruction of the forward-label call** (3rd): query `σ_label(w)` for `w = Nb(v, α, f)` when
`w ∉ {⊥, v, 0}`; no query otherwise. -/
def instrFor (i : Option (Query n)) (z : ZReg n) : Instr (regSize n ℓ) :=
  match queryOfIdx i with
  | none => none
  | some (l, α) =>
    match nbZ (ℓ := ℓ) l α z with
    | none => none
    | some (v, w) =>
      if w = v then none
      else
        match ptOfLabel? w with
        | some p => some ⟨none, false, p⟩
        | none => none

/-- The word XORed by the classical part of the 3rd step: the queried label `l` when `w = v`
([WT26]: "when `w = v`, XOR the original label `l` directly"), the zero word otherwise. -/
def classicalWord (i : Option (Query n)) (z : ZReg n) : Word n :=
  match queryOfIdx i with
  | none => fun _ => false
  | some (l, α) =>
    match nbZ (ℓ := ℓ) l α z with
    | some (v, w) => if w = v then labelWord l else fun _ => false
    | none => fun _ => false

/-- The classical part of the 3rd step, as a permutation of the algorithm and intermediate
registers (the blank answer is fixed). -/
def classicalPerm (n ℓ : ℕ) (W : Type) [Fintype W] [DecidableEq W] :
    Equiv.Perm (QB n W × ZReg n) :=
  Query.registerBasis fun z =>
    Equiv.prodShear (Equiv.refl (Option (Query n))) fun i =>
      Equiv.prodCongr (Equiv.optionCongr (xorPerm (classicalWord (ℓ := ℓ) i z))) (Equiv.refl W)

/-! ### Register layouts -/

/-- The inverse-label calls write into `Z_v`: `(x, (z_v, z_f)) ↦ ((x, z_f), z_v)`. -/
def layInv : QB n W × ZReg n ≃ (QB n W × ZWord n) × ZWord n where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge calls write into `Z_f`: `(x, (z_v, z_f)) ↦ ((x, z_v), z_f)`. -/
def layEdge : QB n W × ZReg n ≃ (QB n W × ZWord n) × ZWord n where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- An operator on `Y × R` transported to `X × R` along `e : X ≃ Y`. -/
def conjLift {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R] (e : X ≃ Y)
    (op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R)) :
    EuclideanSpace ℂ (X × R) →L[ℂ] EuclideanSpace ℂ (X × R) :=
  ((Query.linearLift (e.prodCongr (Equiv.refl R))).symm.toContinuousLinearEquiv :
      EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (X × R)) ∘L op ∘L
    ((Query.linearLift (e.prodCongr (Equiv.refl R))).toContinuousLinearEquiv :
      EuclideanSpace ℂ (X × R) →L[ℂ] EuclideanSpace ℂ (Y × R))

/-- The workspace of the forward-label call on a nonblank answer: the algorithm index, the
algorithm workspace and `Z`. -/
abbrev ForAux (n : ℕ) (W : Type) : Type := Option (Query n) × W × ZReg n

/-- The nonblank part: `(((i, w, z), a), r) ↦ (((i, some a, w), z), r)` read backwards. -/
def someRestr {R : Type*} [Fintype R] :
    EuclideanSpace ℂ ((QB n W × ZReg n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun q =>
        ψ (((q.1.1.1, some q.1.2, q.1.1.2.1), q.1.1.2.2), q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Extension by zero from the nonblank answers. -/
def someExt {R : Type*} [Fintype R] :
    EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((QB n W × ZReg n) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun p =>
        match p.1.1.2.1 with
        | some a => φ (((p.1.1.1, p.1.1.2.2, p.1.2), a), p.2)
        | none => 0
      map_add' := fun φ χ => by
        ext p
        rcases p with ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩ <;> simp
      map_smul' := fun c φ => by
        ext p
        rcases p with ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩ <;> simp }

/-- **An operator on the nonblank answers**: `op` acts on the basis states whose answer register
holds a word `a`, with `a` as its answer word and the algorithm index, workspace and `Z` as its
workspace; the blank answer is fixed. -/
def onSomeAnswer {R : Type*} [Fintype R]
    (op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    EuclideanSpace ℂ ((QB n W × ZReg n) × R) →L[ℂ] EuclideanSpace ℂ ((QB n W × ZReg n) × R) :=
  someExt ∘L op ∘L someRestr + diagProj fun p => p.1.1.2.1 = none

/-! ### The calls and the circuits -/

section Calls

variable (n ℓ W)

/-- The 1st and 5th standard calls: `σ_label⁻¹(l)` into `Z_v`. -/
def stdInv : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) :=
  conjLift layInv ((permQueryC (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrInv p.1).toContinuousLinearEquiv)

/-- The 2nd and 4th standard calls: `σ_b^{±1}(e)` into `Z_f`. -/
def stdEdge : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) :=
  conjLift layEdge ((permQueryC (regSize n ℓ) (QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrEdge p.1 p.2).toContinuousLinearEquiv)

/-- The 3rd standard call: `σ_label(w)` into the answer word, and the classical part. -/
def stdFor : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) :=
  onSomeAnswer ((permQueryC (regSize n ℓ) (ForAux n W) (yEnc n ℓ)
      fun a => instrFor a.1 a.2.2).toContinuousLinearEquiv) ∘L
    ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
      (Equiv.refl (PermReg (regSize n ℓ))))).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ] _)

/-- **The intermediate oracle** `O°_{wt}` [WT26, Section 3.2]: the five standard calls. -/
def stdCircuit : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) :=
  stdInv n ℓ W ∘L stdEdge n ℓ W ∘L stdFor n ℓ W ∘L stdEdge n ℓ W ∘L stdInv n ℓ W

/-- The 1st and 5th ordinary compressed calls. -/
def ordInv : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  conjLift layInv (cpQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrInv p.1)

/-- The 2nd and 4th ordinary compressed calls (`cpO_{edge} = pC' · P_{edge} · pC'`). -/
def ordEdge : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  conjLift layEdge (cpQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrEdge p.1 p.2)

/-- The 3rd ordinary compressed call, with the classical part. -/
def ordFor : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  onSomeAnswer (cpQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      fun a => instrFor a.1 a.2.2) ∘L
    ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
      (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _)

/-- **The compressed intermediate oracle** `cpWT° = cpO^{inv}_{lab} · cpO_{edge} · cpO^{for}_{lab} ·
cpO_{edge} · cpO^{inv}_{lab}` [WT26, after Observation 3.5]. -/
def ordCircuit : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  ordInv n ℓ W ∘L ordEdge n ℓ W ∘L ordFor n ℓ W ∘L ordEdge n ℓ W ∘L ordInv n ℓ W

/-- The 1st and 5th exact calls. -/
def exactInv : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  conjLift layInv (exactQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrInv p.1)

/-- The 2nd and 4th exact calls. -/
def exactEdge : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  conjLift layEdge (exactQueryC (s := regSize n ℓ) (Aux := QB n W × ZWord n) (zEnc n ℓ)
    fun p => instrEdge p.1 p.2)

/-- The 3rd exact call, with the classical part. -/
def exactFor : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  onSomeAnswer (exactQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
      fun a => instrFor a.1 a.2.2) ∘L
    ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
      (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _)

/-- **`cpWT^°`** [WT26, Definition 3.6]: `cpWT°` with each permutation query replaced by its exact
query (Lemma 2.8, on the queried register only). -/
def exactCircuit : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) :=
  exactInv n ℓ W ∘L exactEdge n ℓ W ∘L exactFor n ℓ W ∘L exactEdge n ℓ W ∘L exactInv n ℓ W

/-- **The isometry `I_Z`** [WT26, Definition 3.6]: `|ψ⟩ ↦ |ψ⟩|0, 0⟩_Z`. -/
def zEmb (R : Type*) [Fintype R] :
    EuclideanSpace ℂ (QB n W × R) →L[ℂ] EuclideanSpace ℂ ((QB n W × ZReg n) × R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun p => if p.1.2 = zeroZ then ψ (p.1.1, p.2) else 0
      map_add' := fun ψ φ => by
        ext p
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c ψ => by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- **The exact compressed welded trees oracle** `cpWT^ = I_Z† · cpWT^° · I_Z` [WT26,
Definition 3.6]. -/
def exactWT : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) →L[ℂ]
    EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ)) :=
  ContinuousLinearMap.adjoint (zEmb n W (DbReg (regSize n ℓ))) ∘L exactCircuit n ℓ W ∘L
    zEmb n W (DbReg (regSize n ℓ))

end Calls

/-! ### Observations 3.5 and 3.7 -/

/-- **[WT26, Observation 3.5]**: running `O°_{wt}` with `Z = |0, 0⟩` returns `Z` to `|0, 0⟩` and
acts as `O^{(wt)}`. -/
theorem stdCircuit_zEmb (ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))) :
    stdCircuit n ℓ W (zEmb n W _ ψ) = zEmb n W _ (owt n ℓ W ψ) := by
  sorry

/-- **[WT26, Observation 3.7]**, intermediate form: `cpWT^° I_P = I_P O°_{wt}` (each exact call
intertwines `I_P`, which does not act on `Z`). -/
theorem exactCircuit_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    exactCircuit n ℓ W (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n) (stdCircuit n ℓ W ψ) := by
  sorry

/-- **[WT26, Observation 3.7, (42)]**: `cpWT^ I_P = I_P O^{(wt)}`. -/
theorem exactWT_prodIso (ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))) :
    exactWT n ℓ W (prodIso (regSize n ℓ) (QB n W) ψ) =
      prodIso (regSize n ℓ) (QB n W) (owt n ℓ W ψ) := by
  sorry

/-- `cpWT^` is self-adjoint. -/
theorem isSelfAdjoint_exactWT : IsSelfAdjoint (exactWT n ℓ W) := by
  sorry

/-- `cpWT^` is a contraction. -/
theorem norm_exactWT_le (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    ‖exactWT n ℓ W ψ‖ ≤ ‖ψ‖ := by
  sorry

/-- `cpWT^` adds or removes at most five records. -/
theorem supportedOn_exactWT {t : ℕ} {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 5) (exactWT n ℓ W ψ) := by
  sorry

/-! ### Runs of an algorithm -/

variable {O : Type}

/-- **The run of an algorithm with `cpWT^`** [WT26, Algorithm 3.10]: the databases start empty;
each query applies `cpWT^`, followed by the algorithm's next unitary. -/
def exactRun (A : QAlg (Query n) (Word n) O W) :
    ℕ → EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))
  | 0 => algStep (A.step 0)
      (WorkspaceKnowledge.productState (WithLp.toLp 2 A.init)
        (EuclideanSpace.single (emptyD (regSize n ℓ)) 1))
  | t + 1 => algStep (A.step (t + 1)) (exactWT n ℓ W (exactRun A t))

/-- **The purified standard run**: the permutation registers start in the uniform state
`⨂_j |T_⊥⟩`; each query applies `O^{(wt)}`. -/
def stdRun (A : QAlg (Query n) (Word n) O W) :
    ℕ → EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))
  | 0 => algStep (A.step 0)
      (WorkspaceKnowledge.productState (WithLp.toLp 2 A.init) (uniformP (regSize n ℓ)))
  | t + 1 => algStep (A.step (t + 1)) (owt n ℓ W (stdRun A t))

/-- **The exact compressed run is `I_P` of the purified standard run** ([WT26, (42)] and
`I_P ⨂_j |T_⊥⟩ = |⊥⟩`). -/
theorem exactRun_eq (A : QAlg (Query n) (Word n) O W) (t : ℕ) :
    exactRun (ℓ := ℓ) A t = prodIso (regSize n ℓ) (QB n W) (stdRun A t) := by
  sorry

/-- **The purified standard run, slice by slice**: on the register state `π` it is the word-oracle
run on the input `toInput π`, weighted by the uniform amplitude. -/
theorem stdRun_apply (A : QAlg (Query n) (Word n) O W) (t : ℕ) (x : QB n W)
    (π : PermReg (regSize n ℓ)) :
    stdRun A t (x, π) = uniformP (regSize n ℓ) π * wordState A (oracleInput (toInput π)) t x := by
  sorry

/-- **[WT26, Observation 3.7]**, reachable records: after `q` queries with `cpWT^` from empty
databases, the state is supported on databases with `|L| ≤ 2q` and `|C| = ∑_b |C_b| ≤ q`. -/
theorem exactRun_supportedOn (A : QAlg (Query n) (Word n) O W) (q : ℕ) :
    SupportedOn (fun p => (p.2 none).size ≤ 2 * q ∧ edgeSize p.2 ≤ q)
      (exactRun (ℓ := ℓ) A q) := by
  sorry

end QuantumQueryProblems.WeldedTrees.Compressed
