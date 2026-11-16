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

/-- XOR into the zero word. -/
private theorem bitsXor_zero_left {w : ℕ} (a : Bits w) :
    BasisLookup.xor (fun _ => false) a = a := by
  funext i
  simp [BasisLookup.xor]

/-- XOR of bit strings is associative. -/
private theorem bitsXor_assoc {w : ℕ} (a b c : Bits w) :
    BasisLookup.xor (BasisLookup.xor a b) c = BasisLookup.xor a (BasisLookup.xor b c) := by
  funext i
  simp [BasisLookup.xor]

/-- The bits of `m` below position `k` sum to `m % 2^k`. -/
private theorem sum_testBit_range (m k : ℕ) :
    ∑ i ∈ Finset.range k, (if m.testBit i then 2 ^ i else 0) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- The value of the binary expansion of `k < 2^w` is `k`. -/
theorem bitsVal_natBits {w k : ℕ} (hk : k < 2 ^ w) : bitsVal (natBits w k) = k := by
  unfold bitsVal natBits
  rw [Fin.sum_univ_eq_sum_range (fun i => if k.testBit i then 2 ^ i else 0), sum_testBit_range,
    Nat.mod_eq_of_lt hk]

/-- The entrance label has no label-register point. -/
theorem ptOfLabel?_zero : ptOfLabel? (0 : Label n) = none :=
  finSuccEquiv_zero

/-- The label-register point of the label `p + 1` is `p`. -/
theorem ptOfLabel?_succ (p : Fin (labelMax n)) : ptOfLabel? (p.succ : Label n) = some p :=
  finSuccEquiv_succ p

/-- `(labelPermOf π)⁻¹` sends `p + 1` to `π⁻¹(p) + 1`. -/
theorem labelPermOf_symm_succ (π : Equiv.Perm (Fin (labelMax n))) (p : Fin (labelMax n)) :
    (labelPermOf π).1.symm p.succ = (π.symm p).succ := by
  rw [Equiv.symm_apply_eq, labelPermOf_succ, Equiv.apply_symm_apply]

/-- `(labelPermOf π)⁻¹` fixes the entrance label. -/
theorem labelPermOf_symm_zero (π : Equiv.Perm (Fin (labelMax n))) :
    (labelPermOf π).1.symm 0 = 0 := by
  rw [Equiv.symm_apply_eq]
  exact (labelPermOf π).2.symm

/-- `decV` at the entrance query. -/
theorem decV_zero (zv : ZWord n) : decV (0 : Label n) zv = some 0 := by
  simp [decV]

/-- `decV` decodes the `zEnc` codeword of a label-register point. -/
theorem decV_zEnc {l : Label n} (hl : l ≠ 0) (x : Fin (labelMax n)) :
    decV l (zEnc n ℓ none x) = some x.succ := by
  have hv : bitsVal (zEnc n ℓ none x) = (x : ℕ) + 1 :=
    bitsVal_natBits ((Nat.succ_le_of_lt x.2).trans_lt ((regSize_lt (n := n) (ℓ := ℓ) none)))
  have h1 : 1 ≤ bitsVal (zEnc n ℓ none x) ∧ bitsVal (zEnc n ℓ none x) ≤ labelMax n := by
    rw [hv]
    exact ⟨Nat.succ_pos _, x.2⟩
  rw [decV, ite_eq_right hl, dite_eq_left h1]
  congr 1
  ext
  simp [hv]

/-- `decF` decodes the `zEnc` codeword of an edge-register point. -/
theorem decF_zEnc (b : EdgeClass ℓ) (f : Fin (regSize n ℓ (some b))) :
    decF b (zEnc n ℓ (some b) f) = some f := by
  have hv : bitsVal (zEnc n ℓ (some b) f) = (f : ℕ) + 1 :=
    bitsVal_natBits ((Nat.succ_le_of_lt f.2).trans_lt (regSize_lt (some b)))
  have h1 : 1 ≤ bitsVal (zEnc n ℓ (some b) f) ∧
      bitsVal (zEnc n ℓ (some b) f) ≤ regSize n ℓ (some b) := by
    rw [hv]
    exact ⟨Nat.succ_pos _, f.2⟩
  rw [decF, dite_eq_left h1]
  congr 1
  ext
  simp [hv]

/-- **Locality of `nbVia`**: the partial neighbor map reads the supplied edge values only at the
class, direction and point of the edge query `edgeInstr v α`. -/
theorem nbVia_congr
    (look look' : (b : EdgeClass ℓ) → Bool → Fin (regSize n ℓ (some b)) →
      Option (Fin (regSize n ℓ (some b))))
    (v : Label n) (α : Color)
    (h : ∀ b inv e, edgeInstr (ℓ := ℓ) v α = some ⟨some b, inv, e⟩ →
      look b inv e = look' b inv e) :
    nbVia look v α = nbVia look' v α := by
  unfold nbVia
  unfold edgeInstr at h
  rcases hs : labelSV? v with _ | s
  · rfl
  · simp only [hs] at h ⊢
    rcases he : edgeAt s α with _ | ⟨t, isHead⟩
    · rfl
    · simp only [he] at h ⊢
      rcases hc : edgeClassAt (ℓ := ℓ) t α with _ | b
      · rfl
      · simp only [hc] at h ⊢
        by_cases ht : t ∈ edgeSet n ℓ b
        · simp only [ht, dite_eq_left] at h ⊢
          rw [h b isHead _ rfl]
        · simp only [ht, dite_eq_right, not_false_eq_true]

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

omit [DecidableEq W] in
/-- The 1st and 5th standard calls on a basis state: XOR the `zEnc` code of the answer to
`instrInv` into `Z_v`. -/
theorem stdInv_single (x : QB n W) (z : ZReg n) (π : PermReg (regSize n ℓ)) :
    stdInv n ℓ W (EuclideanSpace.single ((x, z), π) 1) =
      EuclideanSpace.single
        ((x, (BasisLookup.xor z.1 (instrAnswer (zEnc n ℓ) (instrInv x) π), z.2)), π) 1 := by
  simp only [stdInv, conjLift, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [Query.linearLift_single, permQueryC, Query.linearLift_single, linearLift_symm_eq,
    Query.linearLift_single]
  rfl

omit [DecidableEq W] in
/-- The 2nd and 4th standard calls on a basis state: XOR the `zEnc` code of the answer to
`instrEdge` (read from the query and `Z_v`) into `Z_f`. -/
theorem stdEdge_single (x : QB n W) (z : ZReg n) (π : PermReg (regSize n ℓ)) :
    stdEdge n ℓ W (EuclideanSpace.single ((x, z), π) 1) =
      EuclideanSpace.single
        ((x, (z.1, BasisLookup.xor z.2 (instrAnswer (zEnc n ℓ) (instrEdge x z.1) π))), π) 1 := by
  simp only [stdEdge, conjLift, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [Query.linearLift_single, permQueryC, Query.linearLift_single, linearLift_symm_eq,
    Query.linearLift_single]
  rfl

omit [DecidableEq W] in
private theorem someRestr_apply {R : Type*} [Fintype R]
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (q : (ForAux n W × Word n) × R) :
    someRestr ψ q = ψ (((q.1.1.1, some q.1.2, q.1.1.2.1), q.1.1.2.2), q.2) :=
  rfl

omit [DecidableEq W] in
private theorem someExt_apply {R : Type*} [Fintype R]
    (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) (i : Option (Query n))
    (t : Option (Word n)) (w : W) (z : ZReg n) (r : R) :
    someExt φ (((i, t, w), z), r) = match t with
      | some a => φ (((i, w, z), a), r)
      | none => 0 :=
  rfl

omit [DecidableEq W] in
private theorem someRestr_single_none {R : Type*} [Fintype R] [DecidableEq R] (i : Option (Query n))
    (w : W) (z : ZReg n) (r : R) :
    someRestr (EuclideanSpace.single (((i, none, w), z), r) 1) = 0 := by
  ext q
  simp [someRestr_apply]

omit [DecidableEq W] in
private theorem someRestr_single_some {R : Type*} [Fintype R] [DecidableEq R] (i : Option (Query n))
    (a : Word n) (w : W) (z : ZReg n) (r : R) :
    someRestr (EuclideanSpace.single (((i, some a, w), z), r) 1) =
      EuclideanSpace.single ((((i, w, z), a), r) : (ForAux n W × Word n) × R) 1 := by
  ext ⟨⟨⟨i', w', z'⟩, a'⟩, r'⟩
  simp only [someRestr_apply, PiLp.single_apply, Prod.mk.injEq, Option.some.injEq]
  exact if_congr (by tauto) rfl rfl

omit [DecidableEq W] in
private theorem someExt_single {R : Type*} [Fintype R] [DecidableEq R] (i : Option (Query n))
    (a : Word n) (w : W) (z : ZReg n) (r : R) :
    someExt (EuclideanSpace.single ((((i, w, z), a), r) : (ForAux n W × Word n) × R) 1) =
      EuclideanSpace.single (((i, some a, w), z), r) 1 := by
  ext ⟨⟨⟨i', _ | a', w'⟩, z'⟩, r'⟩
  · simp [someExt_apply]
  · simp only [someExt_apply, PiLp.single_apply, Prod.mk.injEq, Option.some.injEq]
    exact if_congr (by tauto) rfl rfl

omit [DecidableEq W] in
/-- `onSomeAnswer` fixes a basis state with a blank answer. -/
theorem onSomeAnswer_single_none {R : Type*} [Fintype R] [DecidableEq R]
    (op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (i : Option (Query n)) (w : W) (z : ZReg n) (r : R) :
    onSomeAnswer op (EuclideanSpace.single (((i, none, w), z), r) 1) =
      EuclideanSpace.single (((i, none, w), z), r) 1 := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply,
    someRestr_single_none, map_zero, zero_add]
  ext p
  by_cases hp : p = (((i, none, w), z), r)
  · subst hp
    simp [diagProj_apply]
  · simp [diagProj_apply, hp]

omit [DecidableEq W] in
/-- `onSomeAnswer` of a basis permutation `f` on a basis state with a nonblank answer: `f` acts
on the rearranged basis state. -/
theorem onSomeAnswer_single_some {R : Type*} [Fintype R] [DecidableEq R]
    (f : Equiv.Perm ((ForAux n W × Word n) × R))
    (i : Option (Query n)) (a : Word n) (w : W) (z : ZReg n) (r : R) :
    onSomeAnswer ((Query.linearLift f).toContinuousLinearEquiv :
        EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ] _)
      (EuclideanSpace.single (((i, some a, w), z), r) 1) =
      EuclideanSpace.single ((((f (((i, w, z), a), r)).1.1.1, some (f (((i, w, z), a), r)).1.2,
        (f (((i, w, z), a), r)).1.1.2.1), (f (((i, w, z), a), r)).1.1.2.2),
          (f (((i, w, z), a), r)).2) 1 := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply,
    someRestr_single_some, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Query.linearLift_single]
  have h0 : diagProj (fun p : (QB n W × ZReg n) × R => p.1.1.2.1 = none)
      (EuclideanSpace.single (((i, some a, w), z), r) 1) = 0 := by
    ext p
    by_cases hp : p = (((i, some a, w), z), r)
    · subst hp
      simp [diagProj_apply]
    · simp [diagProj_apply, hp]
  rw [h0, add_zero]
  obtain ⟨⟨⟨i', w', z'⟩, a'⟩, r'⟩ := f (((i, w, z), a), r)
  exact someExt_single i' a' w' z' r'

/-- The classical part of the 3rd call on a basis state. -/
theorem classicalPerm_apply (i : Option (Query n)) (t : Option (Word n)) (w : W) (z : ZReg n) :
    classicalPerm n ℓ W ((i, t, w), z) =
      ((i, t.map fun a => BasisLookup.xor a (classicalWord (ℓ := ℓ) i z), w), z) := by
  cases t <;> rfl

omit [DecidableEq W] in
/-- A register-controlled XOR on a basis state. -/
private theorem registerBasis_shear_apply {Aux R : Type*} {m : ℕ} (g : Aux → R → Bits m)
    (a : Aux) (y : Bits m) (r : R) :
    Query.registerBasis (fun r => Equiv.prodShear (Equiv.refl Aux) fun a => xorPerm (g a r))
      ((a, y), r) = ((a, BasisLookup.xor y (g a r)), r) :=
  rfl

/-- The 3rd standard call fixes a basis state with a blank answer. -/
theorem stdFor_single_none (i : Option (Query n)) (w : W) (z : ZReg n)
    (π : PermReg (regSize n ℓ)) :
    stdFor n ℓ W (EuclideanSpace.single (((i, none, w), z), π) 1) =
      EuclideanSpace.single (((i, none, w), z), π) 1 := by
  simp only [stdFor, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Query.linearLift_single]
  rw [Equiv.prodCongr_apply, Prod.map_apply, classicalPerm_apply, Equiv.refl_apply, Option.map_none,
    onSomeAnswer_single_none]

/-- The 3rd standard call on a basis state with a nonblank answer: XOR `classicalWord`, then the
`yEnc` code of the answer to `instrFor`. -/
theorem stdFor_single_some (i : Option (Query n)) (a : Word n) (w : W) (z : ZReg n)
    (π : PermReg (regSize n ℓ)) :
    stdFor n ℓ W (EuclideanSpace.single (((i, some a, w), z), π) 1) =
      EuclideanSpace.single (((i, some (BasisLookup.xor
        (BasisLookup.xor a (classicalWord (ℓ := ℓ) i z))
        (instrAnswer (yEnc n ℓ) (instrFor i z) π)), w), z), π) 1 := by
  simp only [stdFor, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Query.linearLift_single]
  rw [Equiv.prodCongr_apply, Prod.map_apply, classicalPerm_apply, Equiv.refl_apply, Option.map_some,
    permQueryC, onSomeAnswer_single_some, registerBasis_shear_apply]

omit [DecidableEq W] in
private theorem zEmb_apply {R : Type*} [Fintype R] (ψ : EuclideanSpace ℂ (QB n W × R)) (x : QB n W)
    (z : ZReg n) (r : R) :
    zEmb n W R ψ ((x, z), r) = if z = zeroZ then ψ (x, r) else 0 :=
  rfl

omit [DecidableEq W] in
/-- `I_Z` on a basis state. -/
theorem zEmb_single {R : Type*} [Fintype R] [DecidableEq R] (x : QB n W) (r : R) :
    zEmb n W R (EuclideanSpace.single (x, r) 1) = EuclideanSpace.single ((x, zeroZ), r) 1 := by
  ext ⟨⟨x', z'⟩, r'⟩
  rw [zEmb_apply]
  by_cases hz : z' = zeroZ
  · subst hz
    simp
  · simp [hz]

/-- `O^{(wt)}` with the permutations in registers on a basis state. -/
theorem owt_single (x : QB n W) (π : PermReg (regSize n ℓ)) :
    owt n ℓ W (EuclideanSpace.single (x, π) 1) =
      EuclideanSpace.single (wordOracleMap (oracleInput (toInput π)) x, π) 1 := by
  rw [owt, Query.linearLift_single]
  rfl

omit [DecidableEq W] in
/-- The 4th and 5th calls undo the 1st and 2nd when their instructions agree. -/
theorem stdInv_stdEdge_restore (x x' : QB n W) (π : PermReg (regSize n ℓ))
    (hInv : instrInv (ℓ := ℓ) x' = instrInv x)
    (hEdge : ∀ zv, instrEdge (ℓ := ℓ) x' zv = instrEdge x zv) :
    stdInv n ℓ W (stdEdge n ℓ W (EuclideanSpace.single ((x',
      (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ) (instrInv x) π),
        BasisLookup.xor zeroZ.2 (instrAnswer (zEnc n ℓ)
          (instrEdge x (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ) (instrInv x) π))) π))),
        π) 1)) =
      EuclideanSpace.single ((x', zeroZ), π) 1 := by
  rw [stdEdge_single, stdInv_single]
  dsimp only
  rw [hEdge, hInv, xor_twice, xor_twice]

omit [Fintype W] [DecidableEq W] in
/-- The inverse-label instruction at a nonzero label `p + 1`: query `π_label⁻¹(p)`. -/
theorem instrInv_of_label_succ {u : Word n} {p : Fin (labelMax n)}
    (hu : wordLabel? u = some p.succ) (α : Color) (a : Word n) (w : W) :
    instrInv (ℓ := ℓ) ((some (u, α), some a, w) : QB n W) = some ⟨none, true, p⟩ := by
  simp only [instrInv, queryOf, queryOfIdx, hu, Option.map_some, ptOfLabel?_succ]

omit [Fintype W] [DecidableEq W] in
/-- The edge instruction once `Z_v` decodes to `v`. -/
theorem instrEdge_of_decV {u : Word n} {l : Label n} (hu : wordLabel? u = some l) (α : Color)
    (a : Word n) (w : W) {zv : ZWord n} {v : Label n} (hv : decV l zv = some v) :
    instrEdge (ℓ := ℓ) ((some (u, α), some a, w) : QB n W) zv = edgeInstr v α := by
  simp only [instrEdge, queryOf, queryOfIdx, hu, Option.map_some, hv]

omit [Fintype W] [DecidableEq W] in
/-- **Step 1**: after the 1st call, `Z_v` decodes to `σ_label⁻¹(l)`. -/
theorem decV_firstCall {u : Word n} {l : Label n} (hu : wordLabel? u = some l) (α : Color)
    (a : Word n) (w : W) (π : PermReg (regSize n ℓ)) :
    decV l (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ)
      (instrInv ((some (u, α), some a, w) : QB n W)) π)) = some ((toInput π).1.1.symm l) := by
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨p, rfl⟩
  · rw [decV_zero]
    exact congrArg some (labelPermOf_symm_zero (π none)).symm
  · rw [instrInv_of_label_succ hu]
    change decV p.succ (BasisLookup.xor (fun _ => false) (zEnc n ℓ none ((π none).symm p))) = _
    rw [bitsXor_zero_left, decV_zEnc (Fin.succ_ne_zero p)]
    exact congrArg some (labelPermOf_symm_succ (π none) p).symm

omit [Fintype W] [DecidableEq W] in
/-- **Steps 1–2**: after the 1st and 2nd calls, `Z` gives `v = σ_label⁻¹(l)` and its neighbor
`Nb_σ(v, α)`. -/
theorem nbZ_secondCall {u : Word n} {l : Label n} (hu : wordLabel? u = some l) (α : Color)
    (a : Word n) (w : W) (π : PermReg (regSize n ℓ)) :
    nbZ (ℓ := ℓ) l α
      (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ)
        (instrInv ((some (u, α), some a, w) : QB n W)) π),
       BasisLookup.xor zeroZ.2 (instrAnswer (zEnc n ℓ)
        (instrEdge ((some (u, α), some a, w) : QB n W) (BasisLookup.xor zeroZ.1
          (instrAnswer (zEnc n ℓ) (instrInv ((some (u, α), some a, w) : QB n W)) π))) π)) =
      some ((toInput π).1.1.symm l, nbIdx (toInput π).2 ((toInput π).1.1.symm l) α) := by
  have hv := decV_firstCall (ℓ := ℓ) hu α a w π
  rw [nbZ, hv, Option.bind_some]
  dsimp only
  rw [instrEdge_of_decV hu α a w hv]
  rw [nbVia_congr _ (fun b inv e => some (Query.permutationAnswer inv (π (some b)) e)), nbVia_perm]
  · rfl
  · intro b inv e he
    rw [he]
    change decF b (BasisLookup.xor (fun _ => false)
      (zEnc n ℓ (some b) (Query.permutationAnswer inv (π (some b)) e))) = _
    rw [bitsXor_zero_left, decF_zEnc]

omit [Fintype W] [DecidableEq W] in
/-- **Step 3**: with `Z` giving `v = σ_label⁻¹(l)` and `w' = Nb_σ(v, α)`, the classical part and
the forward-label call together XOR `labelWord (σ_label(w'))`. -/
theorem forWord_of_nbZ {u : Word n} {l : Label n} (hu : wordLabel? u = some l) (α : Color)
    (z : ZReg n) (π : PermReg (regSize n ℓ)) {v w' : Label n}
    (hz : nbZ (ℓ := ℓ) l α z = some (v, w')) (hv : (toInput π).1.1 v = l) :
    BasisLookup.xor (classicalWord (ℓ := ℓ) (some (u, α)) z)
        (instrAnswer (yEnc n ℓ) (instrFor (some (u, α)) z) π) =
      labelWord ((toInput π).1.1 w') := by
  by_cases hw : w' = v
  · have hc : classicalWord (ℓ := ℓ) (some (u, α)) z = labelWord l := by
      simp only [classicalWord, queryOfIdx, hu, Option.map_some, hz, hw, ↓reduceIte]
    have hf : instrFor (ℓ := ℓ) (some (u, α)) z = none := by
      simp only [instrFor, queryOfIdx, hu, Option.map_some, hz, hw, ↓reduceIte]
    rw [hc, hf, hw, hv]
    exact xor_zero _
  · have hc : classicalWord (ℓ := ℓ) (some (u, α)) z = fun _ => false := by
      simp only [classicalWord, queryOfIdx, hu, Option.map_some, hz, hw, ↓reduceIte]
    rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨p, rfl⟩
    · have hf : instrFor (ℓ := ℓ) (some (u, α)) z = none := by
        simp only [instrFor, queryOfIdx, hu, Option.map_some, hz, hw, ↓reduceIte,
          ptOfLabel?_zero]
      rw [hc, hf, (toInput π).1.2]
      funext i
      simp [BasisLookup.xor, labelWord, instrAnswer]
    · have hf : instrFor (ℓ := ℓ) (some (u, α)) z = some ⟨none, false, p⟩ := by
        simp only [instrFor, queryOfIdx, hu, Option.map_some, hz, hw, ↓reduceIte,
          ptOfLabel?_succ]
      rw [hc, hf, bitsXor_zero_left]
      change yEnc n ℓ none (π none p) = labelWord ((labelPermOf (π none)).1 p.succ)
      rw [labelPermOf_succ]
      rfl

omit [Fintype W] [DecidableEq W] in
/-- **The answer after the five calls** on a nonblank answer `a`: the 3rd call XORs `F_σ(l, α)`
(nothing for the idle index or an address above `M`). -/
theorem answer_fiveCalls (i : Option (Query n)) (a : Word n) (w : W)
    (π : PermReg (regSize n ℓ)) :
    ((i, some (BasisLookup.xor (BasisLookup.xor a (classicalWord (ℓ := ℓ) i
        (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ) (instrInv ((i, some a, w) : QB n W)) π),
         BasisLookup.xor zeroZ.2 (instrAnswer (zEnc n ℓ)
          (instrEdge ((i, some a, w) : QB n W) (BasisLookup.xor zeroZ.1
            (instrAnswer (zEnc n ℓ) (instrInv ((i, some a, w) : QB n W)) π))) π))))
      (instrAnswer (yEnc n ℓ) (instrFor i
        (BasisLookup.xor zeroZ.1 (instrAnswer (zEnc n ℓ) (instrInv ((i, some a, w) : QB n W)) π),
         BasisLookup.xor zeroZ.2 (instrAnswer (zEnc n ℓ)
          (instrEdge ((i, some a, w) : QB n W) (BasisLookup.xor zeroZ.1
            (instrAnswer (zEnc n ℓ) (instrInv ((i, some a, w) : QB n W)) π))) π))) π)), w) :
        QB n W) =
      wordOracleMap (oracleInput (toInput π)) (i, some a, w) := by
  rcases i with _ | ⟨u, α⟩
  · change ((none, some (BasisLookup.xor (BasisLookup.xor a (fun _ => false)) (fun _ => false)),
      w) : QB n W) = (none, some a, w)
    rw [xor_zero, xor_zero]
  · change ((some (u, α), some _, w) : QB n W) =
      (some (u, α), some (hotXor a (oracleInput (toInput π) (u, α))), w)
    rw [bitsXor_assoc]
    rcases hu : wordLabel? u with _ | l
    · have hc : ∀ z, classicalWord (ℓ := ℓ) (some (u, α)) z = fun _ => false := fun z => by
        simp only [classicalWord, queryOfIdx, hu, Option.map_none]
      have hf : ∀ z, instrFor (ℓ := ℓ) (some (u, α)) z = none := fun z => by
        simp only [instrFor, queryOfIdx, hu, Option.map_none]
      have ho : oracleInput (toInput π) (u, α) = hotZero := by
        simp only [oracleInput, oracleOf, hu]
      rw [hc, hf, ho]
      rfl
    · rw [forWord_of_nbZ hu α _ π (nbZ_secondCall hu α a w π) (Equiv.apply_symm_apply _ _)]
      have ho : oracleInput (toInput π) (u, α) = labelWord (nbLabel (toInput π) l α) := by
        simp only [oracleInput, oracleOf, hu]
      rw [ho]
      rfl

omit [Fintype W] [DecidableEq W] in
/-- The inverse-label instruction does not read the nonblank answer word. -/
theorem instrInv_some_congr (i : Option (Query n)) (a a' : Word n) (w : W) :
    instrInv (ℓ := ℓ) ((i, some a', w) : QB n W) = instrInv (i, some a, w) := by
  unfold instrInv queryOf
  rcases queryOfIdx i with _ | ⟨l, α⟩ <;> rfl

omit [Fintype W] [DecidableEq W] in
/-- The edge instruction does not read the nonblank answer word. -/
theorem instrEdge_some_congr (i : Option (Query n)) (a a' : Word n) (w : W) (zv : ZWord n) :
    instrEdge (ℓ := ℓ) ((i, some a', w) : QB n W) zv = instrEdge (i, some a, w) zv := by
  unfold instrEdge queryOf
  rcases queryOfIdx i with _ | ⟨l, α⟩ <;> rfl

/-- **The five calls on a basis state with `Z = |0, 0⟩`**: `Z` returns to `|0, 0⟩` and the
algorithm register undergoes `O^{(wt)}`. -/
theorem stdCircuit_single (x : QB n W) (π : PermReg (regSize n ℓ)) :
    stdCircuit n ℓ W (EuclideanSpace.single ((x, zeroZ), π) 1) =
      EuclideanSpace.single ((wordOracleMap (oracleInput (toInput π)) x, zeroZ), π) 1 := by
  obtain ⟨i, _ | a, w⟩ := x
  · simp only [stdCircuit, ContinuousLinearMap.comp_apply]
    rw [stdInv_single, stdEdge_single, stdFor_single_none,
      stdInv_stdEdge_restore _ _ _ rfl fun _ => rfl]
    cases i <;> rfl
  · simp only [stdCircuit, ContinuousLinearMap.comp_apply]
    rw [stdInv_single, stdEdge_single, stdFor_single_some, stdInv_stdEdge_restore]
    · rw [answer_fiveCalls]
    · exact instrInv_some_congr i a _ w
    · exact instrEdge_some_congr i a _ w

/-- **[WT26, Observation 3.5]**: running `O°_{wt}` with `Z = |0, 0⟩` returns `Z` to `|0, 0⟩` and
acts as `O^{(wt)}`. -/
theorem stdCircuit_zEmb (ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))) :
    stdCircuit n ℓ W (zEmb n W _ ψ) = zEmb n W _ (owt n ℓ W ψ) := by
  rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr ψ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨x, π⟩ := b
  rw [zEmb_single, stdCircuit_single, owt_single, zEmb_single]

section Naturality

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ}

/-- `I_P` is natural in the workspace: it commutes with reindexing the workspace. -/
theorem prodIso_linearLift_prodCongr {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (ψ : EuclideanSpace ℂ (X × PermReg s)) :
    prodIso s Y (Query.linearLift (e.prodCongr (Equiv.refl (PermReg s))) ψ) =
      Query.linearLift (e.prodCongr (Equiv.refl (DbReg s))) (prodIso s X ψ) :=
  rfl

/-- `I_P` commutes with the inverse of a workspace reindexing. -/
theorem prodIso_linearLift_prodCongr_symm {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (ψ : EuclideanSpace ℂ (Y × PermReg s)) :
    prodIso s X ((Query.linearLift (e.prodCongr (Equiv.refl (PermReg s)))).symm ψ) =
      (Query.linearLift (e.prodCongr (Equiv.refl (DbReg s)))).symm (prodIso s Y ψ) := by
  rw [linearLift_symm_eq, linearLift_symm_eq, Equiv.prodCongr_symm, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.refl_symm]
  rfl

/-- A transported operator intertwines `I_P` if the original one does. -/
theorem conjLift_prodIso {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {opD : EuclideanSpace ℂ (Y × DbReg s) →L[ℂ] EuclideanSpace ℂ (Y × DbReg s)}
    {opP : EuclideanSpace ℂ (Y × PermReg s) →L[ℂ] EuclideanSpace ℂ (Y × PermReg s)}
    (h : ∀ φ, opD (prodIso s Y φ) = prodIso s Y (opP φ)) (ψ : EuclideanSpace ℂ (X × PermReg s)) :
    conjLift e opD (prodIso s X ψ) = prodIso s X (conjLift e opP ψ) := by
  change (Query.linearLift (e.prodCongr (Equiv.refl (DbReg s)))).symm
      (opD (Query.linearLift (e.prodCongr (Equiv.refl (DbReg s))) (prodIso s X ψ))) =
    prodIso s X ((Query.linearLift (e.prodCongr (Equiv.refl (PermReg s)))).symm
      (opP (Query.linearLift (e.prodCongr (Equiv.refl (PermReg s))) ψ)))
  rw [← prodIso_linearLift_prodCongr, h, prodIso_linearLift_prodCongr_symm]

omit [DecidableEq W] in
/-- `I_P` commutes with the restriction to the nonblank answers. -/
theorem someRestr_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg s)) :
    someRestr (prodIso s (QB n W × ZReg n) ψ) = prodIso s (ForAux n W × Word n) (someRestr ψ) :=
  rfl

omit [DecidableEq W] in
/-- `I_P` commutes with the extension by zero from the nonblank answers. -/
theorem someExt_prodIso (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × PermReg s)) :
    someExt (prodIso s (ForAux n W × Word n) φ) = prodIso s (QB n W × ZReg n) (someExt φ) := by
  ext ⟨⟨⟨i, _ | a, w⟩, z⟩, D⟩
  · change (0 : ℂ) = ∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) * 0
    simp
  · rfl

omit [DecidableEq W] in
/-- `I_P` keeps the blank-answer projector. -/
theorem diagProj_blank_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg s)) :
    diagProj (fun p : (QB n W × ZReg n) × DbReg s => p.1.1.2.1 = none)
        (prodIso s (QB n W × ZReg n) ψ) =
      prodIso s (QB n W × ZReg n) (diagProj (fun p => p.1.1.2.1 = none) ψ) :=
  (prodIso_diagProj (fun x : QB n W × ZReg n => x.1.2.1 = none) ψ).symm

omit [DecidableEq W] in
/-- `onSomeAnswer` of an operator intertwining `I_P` intertwines `I_P`. -/
theorem onSomeAnswer_prodIso
    {opD : EuclideanSpace ℂ ((ForAux n W × Word n) × DbReg s) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × DbReg s)}
    {opP : EuclideanSpace ℂ ((ForAux n W × Word n) × PermReg s) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × PermReg s)}
    (h : ∀ φ, opD (prodIso s (ForAux n W × Word n) φ) = prodIso s (ForAux n W × Word n) (opP φ))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg s)) :
    onSomeAnswer opD (prodIso s (QB n W × ZReg n) ψ) =
      prodIso s (QB n W × ZReg n) (onSomeAnswer opP ψ) := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply]
  rw [someRestr_prodIso, h, someExt_prodIso, diagProj_blank_prodIso, map_add]

omit [DecidableEq W] in
/-- `I_P` commutes with `I_Z` (both act on different registers). -/
theorem zEmb_prodIso (ψ : EuclideanSpace ℂ (QB n W × PermReg s)) :
    zEmb n W (DbReg s) (prodIso s (QB n W) ψ) =
      prodIso s (QB n W × ZReg n) (zEmb n W (PermReg s) ψ) := by
  ext ⟨⟨x, z⟩, D⟩
  change (if z = zeroZ then _ else 0) = ∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) *
    (if z = zeroZ then ψ (x, π) else 0)
  by_cases hz : z = zeroZ
  · simp only [hz, ↓reduceIte]
    rfl
  · simp [hz]

/-- `I_P` commutes with an algorithm step (which acts on the workspace only). -/
theorem prodIso_algStep {X : Type*} [Fintype X] (U : Matrix X X ℂ)
    (ψ : EuclideanSpace ℂ (X × PermReg s)) :
    prodIso s X (algStep U ψ) = algStep U (prodIso s X ψ) := by
  ext ⟨x, D⟩
  change ∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) * ∑ y, U x y * ψ (y, π) =
    ∑ y, U x y * ∑ π : PermReg s, (∏ j, kernel s j (D j) (π j)) * ψ (y, π)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Naturality

section Embeddings

variable {R : Type*} [Fintype R]

omit [DecidableEq W] in
/-- Coordinates of the extension by zero at a nonblank answer. -/
theorem someExt_apply_some (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) (i : Option (Query n))
    (a : Word n) (w : W) (z : ZReg n) (r : R) :
    someExt φ (((i, some a, w), z), r) = φ (((i, w, z), a), r) :=
  rfl

omit [DecidableEq W] in
/-- Coordinates of the extension by zero at the blank answer. -/
theorem someExt_apply_none (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) (i : Option (Query n))
    (w : W) (z : ZReg n) (r : R) :
    someExt φ (((i, none, w), z), r) = 0 :=
  rfl

omit [DecidableEq W] in
/-- **The adjoint of `I_Z`** reads the slice `Z = |0, 0⟩`. -/
theorem adjoint_zEmb_apply (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) (x : QB n W) (r : R) :
    ContinuousLinearMap.adjoint (zEmb n W R) φ (x, r) = φ ((x, zeroZ), r) := by
  have h := EuclideanSpace.inner_single_left (x, r) (1 : ℂ)
    (ContinuousLinearMap.adjoint (zEmb n W R) φ)
  rw [ContinuousLinearMap.adjoint_inner_right, zEmb_single, EuclideanSpace.inner_single_left]
    at h
  simpa using h.symm

omit [DecidableEq W] in
/-- `I_Z† I_Z = 1`. -/
theorem adjoint_zEmb_zEmb (ψ : EuclideanSpace ℂ (QB n W × R)) :
    ContinuousLinearMap.adjoint (zEmb n W R) (zEmb n W R ψ) = ψ := by
  ext ⟨x, r⟩
  rw [adjoint_zEmb_apply]
  change (if zeroZ = zeroZ then ψ (x, r) else 0) = ψ (x, r)
  simp

omit [DecidableEq W] in
/-- `I_Z` is an isometry. -/
theorem norm_zEmb (ψ : EuclideanSpace ℂ (QB n W × R)) : ‖zEmb n W R ψ‖ = ‖ψ‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (zEmb n W R)).mpr ?_ ψ
  ext1 φ
  exact adjoint_zEmb_zEmb φ

omit [DecidableEq W] in
/-- `I_Z†` is a contraction. -/
theorem norm_adjoint_zEmb_le (φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖ContinuousLinearMap.adjoint (zEmb n W R) φ‖ ≤ ‖φ‖ := by
  have h : ‖zEmb n W R‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [norm_zEmb, one_mul]
  refine ContinuousLinearMap.le_of_opNorm_le _ ?_ φ |>.trans_eq (one_mul _)
  rwa [LinearIsometryEquiv.norm_map]

omit [DecidableEq W] in
/-- **The adjoint of the extension by zero is the restriction** to the nonblank answers. -/
theorem adjoint_someExt :
    ContinuousLinearMap.adjoint (someExt (n := n) (W := W) (R := R)) = someRestr := by
  ext1 φ
  ext ⟨⟨u, a⟩, r⟩
  have h := EuclideanSpace.inner_single_left ((u, a), r) (1 : ℂ)
    (ContinuousLinearMap.adjoint (someExt (n := n) (W := W) (R := R)) φ)
  rw [ContinuousLinearMap.adjoint_inner_right, someExt_single, EuclideanSpace.inner_single_left]
    at h
  simp only [map_one, one_mul] at h
  exact h.symm

omit [DecidableEq W] in
/-- The extension by zero is the adjoint of the restriction. -/
theorem someExt_eq_adjoint :
    (someExt (n := n) (W := W) (R := R)) = ContinuousLinearMap.adjoint someRestr := by
  rw [← adjoint_someExt, ContinuousLinearMap.adjoint_adjoint]

omit [DecidableEq W] in
/-- Restricting an extension by zero gives back the original state. -/
theorem someRestr_someExt (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    someRestr (someExt φ) = φ :=
  rfl

omit [DecidableEq W] in
/-- The extension by zero is an isometry. -/
theorem norm_someExt (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    ‖someExt (n := n) (W := W) φ‖ = ‖φ‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self someExt).mpr ?_ φ
  ext1 χ
  rw [adjoint_someExt]
  rfl

omit [DecidableEq W] in
/-- A state is its nonblank part plus its blank part. -/
theorem someExt_someRestr_add (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    someExt (someRestr ψ) + diagProj (fun p => p.1.1.2.1 = none) ψ = ψ := by
  ext ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩ <;> rw [PiLp.add_apply, diagProj_apply]
  · change (0 : ℂ) + _ = _
    simp
  · change ψ _ + _ = _
    simp

omit [DecidableEq W] in
/-- The blank part has no nonblank component. -/
theorem someRestr_diagProj_blank (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    someRestr (diagProj (fun p => p.1.1.2.1 = none) ψ) = 0 := by
  ext q
  rw [PiLp.zero_apply, someRestr_apply, diagProj_apply]
  simp

omit [DecidableEq W] in
/-- The nonblank and blank parts are orthogonal. -/
theorem inner_someExt_diagProj_blank (u : EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (v : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    inner ℂ (someExt u) (diagProj (fun p => p.1.1.2.1 = none) v) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_someExt, someRestr_diagProj_blank,
    inner_zero_right]

omit [DecidableEq W] in
/-- Pythagoras for the nonblank and blank parts. -/
theorem norm_sq_someExt_add_diagProj (u : EuclideanSpace ℂ ((ForAux n W × Word n) × R))
    (v : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    ‖someExt u + diagProj (fun p => p.1.1.2.1 = none) v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖diagProj (fun p => p.1.1.2.1 = none) v‖ ^ 2 := by
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_someExt_diagProj_blank u v), norm_someExt]

omit [DecidableEq W] in
/-- `onSomeAnswer` of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_onSomeAnswer
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)} (h : IsSelfAdjoint op) :
    IsSelfAdjoint (onSomeAnswer op) := by
  rw [onSomeAnswer, someExt_eq_adjoint]
  exact (h.adjoint_conj someRestr).add (isSelfAdjoint_diagProj _)

omit [DecidableEq W] in
/-- `onSomeAnswer` of a contraction is a contraction. -/
theorem norm_onSomeAnswer_le
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)} (h : ∀ φ, ‖op φ‖ ≤ ‖φ‖)
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) : ‖onSomeAnswer op ψ‖ ≤ ‖ψ‖ := by
  have h2 : ‖onSomeAnswer op ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    conv_rhs => rw [← someExt_someRestr_add ψ]
    simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply]
    rw [norm_sq_someExt_add_diagProj, norm_sq_someExt_add_diagProj]
    gcongr
    exact h _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

omit [DecidableEq W] in
/-- `I_Z` keeps every predicate of the register `R`. -/
theorem supportedOn_zEmb {Q : R → Prop} {ψ : EuclideanSpace ℂ (QB n W × R)}
    (hψ : SupportedOn (fun p => Q p.2) ψ) :
    SupportedOn (fun p => Q p.2) (zEmb n W R ψ) := by
  intro p hp
  change (if p.1.2 = zeroZ then ψ (p.1.1, p.2) else 0) = 0
  split_ifs
  · exact hψ _ hp
  · rfl

omit [DecidableEq W] in
/-- `I_Z†` keeps every predicate of the register `R`. -/
theorem supportedOn_adjoint_zEmb {Q : R → Prop} {φ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)}
    (hφ : SupportedOn (fun p => Q p.2) φ) :
    SupportedOn (fun p => Q p.2) (ContinuousLinearMap.adjoint (zEmb n W R) φ) := by
  rintro ⟨x, r⟩ hp
  rw [adjoint_zEmb_apply]
  exact hφ _ hp

end Embeddings

section OnSomeAnswer

variable {R : Type*} [Fintype R]

omit [DecidableEq W] in
/-- The restriction to the nonblank answers carries a predicate of the forward-call workspace. -/
theorem someRestr_diagProj (P : ForAux n W → Prop) (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    someRestr (diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun q => P q.1.1) (someRestr ψ) := by
  ext q
  rw [someRestr_apply, diagProj_apply, diagProj_apply, someRestr_apply]

omit [DecidableEq W] in
/-- The extension by zero carries a predicate of the forward-call workspace. -/
theorem someExt_diagProj (P : ForAux n W → Prop)
    (φ : EuclideanSpace ℂ ((ForAux n W × Word n) × R)) :
    someExt (diagProj (fun q => P q.1.1) φ) =
      diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) (someExt φ) := by
  ext ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩
  · rw [someExt_apply_none, diagProj_apply, someExt_apply_none]
    simp
  · rw [someExt_apply_some, diagProj_apply, diagProj_apply, someExt_apply_some]

omit [DecidableEq W] in
/-- `onSomeAnswer` of an operator keeping a predicate of the forward-call workspace keeps it. -/
theorem onSomeAnswer_diagProj (P : ForAux n W → Prop)
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)}
    (hop : ∀ φ, op (diagProj (fun q => P q.1.1) φ) = diagProj (fun q => P q.1.1) (op φ))
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer op (diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) (onSomeAnswer op ψ) := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply]
  rw [someRestr_diagProj, hop, someExt_diagProj, map_add]
  congr 1
  ext p
  simp only [diagProj_apply]
  split_ifs <;> rfl

omit [DecidableEq W] in
/-- `onSomeAnswer` of an operator that is the identity on a predicate of the forward-call workspace
is the identity there. -/
theorem onSomeAnswer_diagProj_of_id (P : ForAux n W → Prop)
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)}
    (hop : ∀ φ, op (diagProj (fun q => P q.1.1) φ) = diagProj (fun q => P q.1.1) φ)
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    onSomeAnswer op (diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) ψ := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply]
  rw [someRestr_diagProj, hop, someExt_diagProj]
  conv_rhs => rw [← someExt_someRestr_add ψ, map_add]
  congr 1
  ext p
  simp only [diagProj_apply]
  split_ifs <;> rfl

omit [DecidableEq W] in
/-- `onSomeAnswer` keeps the support on a predicate of the register `R` if the operator does. -/
theorem supportedOn_onSomeAnswer {Q₁ Q₂ : R → Prop} (hQ : ∀ r, Q₁ r → Q₂ r)
    {op : EuclideanSpace ℂ ((ForAux n W × Word n) × R) →L[ℂ]
      EuclideanSpace ℂ ((ForAux n W × Word n) × R)}
    (hop : ∀ φ, SupportedOn (fun q => Q₁ q.2) φ → SupportedOn (fun q => Q₂ q.2) (op φ))
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)} (hψ : SupportedOn (fun p => Q₁ p.2) ψ) :
    SupportedOn (fun p => Q₂ p.2) (onSomeAnswer op ψ) := by
  simp only [onSomeAnswer, add_apply, ContinuousLinearMap.comp_apply]
  refine supportedOn_add ?_ ?_
  · have h1 : SupportedOn (fun q => Q₁ q.2) (someRestr ψ) := fun q hq => hψ _ hq
    have h2 := hop _ h1
    rintro ⟨⟨⟨i, _ | a, w⟩, z⟩, r⟩ hr
    · rfl
    · exact h2 _ hr
  · intro p hp
    rw [diagProj_apply]
    split_ifs
    · exact hψ p fun h => hp (hQ _ h)
    · rfl

end OnSomeAnswer

section ConjLift

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R]

/-- Unfolding `conjLift`. -/
theorem conjLift_apply (e : X ≃ Y)
    (op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R))
    (ψ : EuclideanSpace ℂ (X × R)) :
    conjLift e op ψ = (Query.linearLift (e.prodCongr (Equiv.refl R))).symm
      (op (Query.linearLift (e.prodCongr (Equiv.refl R)) ψ)) :=
  rfl

/-- A transported self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_conjLift (e : X ≃ Y)
    {op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R)} (h : IsSelfAdjoint op) :
    IsSelfAdjoint (conjLift e op) := by
  have h' := h.adjoint_conj
    ((Query.linearLift (e.prodCongr (Equiv.refl R))).toContinuousLinearEquiv :
      EuclideanSpace ℂ (X × R) →L[ℂ] EuclideanSpace ℂ (Y × R))
  rw [LinearIsometryEquiv.adjoint_eq_symm] at h'
  exact h'

/-- A transported contraction is a contraction. -/
theorem norm_conjLift_le (e : X ≃ Y)
    {op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R)} (h : ∀ φ, ‖op φ‖ ≤ ‖φ‖)
    (ψ : EuclideanSpace ℂ (X × R)) : ‖conjLift e op ψ‖ ≤ ‖ψ‖ := by
  rw [conjLift_apply, LinearIsometryEquiv.norm_map]
  exact (h _).trans_eq (LinearIsometryEquiv.norm_map _ _)

/-- A workspace reindexing keeps every predicate of the register `R`. -/
theorem supportedOn_linearLift_prodCongr (e : X ≃ Y) {Q : R → Prop}
    {ψ : EuclideanSpace ℂ (X × R)} (hψ : SupportedOn (fun p => Q p.2) ψ) :
    SupportedOn (fun p => Q p.2) (Query.linearLift (e.prodCongr (Equiv.refl R)) ψ) :=
  fun _ hp => hψ _ hp

/-- The inverse of a workspace reindexing keeps every predicate of the register `R`. -/
theorem supportedOn_linearLift_prodCongr_symm (e : X ≃ Y) {Q : R → Prop}
    {ψ : EuclideanSpace ℂ (Y × R)} (hψ : SupportedOn (fun p => Q p.2) ψ) :
    SupportedOn (fun p => Q p.2) ((Query.linearLift (e.prodCongr (Equiv.refl R))).symm ψ) := by
  rw [linearLift_symm_eq]
  exact fun _ hp => hψ _ hp

/-- A transported operator maps support on `Q₁` of the register `R` to support on `Q₂` if the
original one does. -/
theorem supportedOn_conjLift (e : X ≃ Y)
    {op : EuclideanSpace ℂ (Y × R) →L[ℂ] EuclideanSpace ℂ (Y × R)} {Q₁ Q₂ : R → Prop}
    (h : ∀ φ, SupportedOn (fun p => Q₁ p.2) φ → SupportedOn (fun p => Q₂ p.2) (op φ))
    {ψ : EuclideanSpace ℂ (X × R)} (hψ : SupportedOn (fun p => Q₁ p.2) ψ) :
    SupportedOn (fun p => Q₂ p.2) (conjLift e op ψ) := by
  rw [conjLift_apply]
  exact supportedOn_linearLift_prodCongr_symm e (h _ (supportedOn_linearLift_prodCongr e hψ))

end ConjLift

section Controlled

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {Aux : Type*} [Fintype Aux] {w : ℕ}
  (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s)

/-- The coordinate of the exact query selected by an instruction at a basis state in the sector
`a` only depends on the sector `a` of the input. -/
private theorem exactOpFor_apply_sector (i : Instr s)
    (ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) (p : (Aux × Bits w) × DbReg s) :
    exactOpFor s Aux encode i ψ p =
      exactOpFor s Aux encode i (diagProj (fun p' => p'.1.1 = p.1.1) ψ) p := by
  rw [exactOpFor_diagProj, diagProj_apply]
  simp

/-- The sector `a` of the part on a predicate `P` of `Aux`. -/
private theorem diagProj_sector_diagProj (P : Aux → Prop) (a : Aux)
    (φ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    diagProj (fun p => p.1.1 = a) (diagProj (fun p => P p.1.1) φ) =
      if P a then diagProj (fun p => p.1.1 = a) φ else 0 := by
  ext p
  by_cases ha : p.1.1 = a <;> by_cases hP : P a <;> simp [diagProj_apply, ha, hP]

/-- The controlled exact query keeps every predicate of the workspace `Aux`. -/
theorem exactQueryC_diagProj (P : Aux → Prop) (φ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    exactQueryC encode q (diagProj (fun p => P p.1.1) φ) =
      diagProj (fun p => P p.1.1) (exactQueryC encode q φ) := by
  ext p
  rw [exactQueryC, controlled_apply, exactOpFor_apply_sector, diagProj_sector_diagProj,
    diagProj_apply, controlled_apply]
  by_cases hP : P p.1.1
  · simp only [hP, ↓reduceIte]
    rw [← exactOpFor_apply_sector]
  · simp [hP]

/-- The controlled exact query is the identity on the workspace states without a query. -/
theorem exactQueryC_diagProj_of_none (P : Aux → Prop) (hP : ∀ a, P a → q a = none)
    (φ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)) :
    exactQueryC encode q (diagProj (fun p => P p.1.1) φ) = diagProj (fun p => P p.1.1) φ := by
  ext p
  rw [exactQueryC, controlled_apply, exactOpFor_apply_sector, diagProj_sector_diagProj]
  by_cases h : P p.1.1
  · simp only [h, ↓reduceIte, hP _ h]
    change diagProj (fun p' => p'.1.1 = p.1.1) φ p = diagProj (fun p => P p.1.1) φ p
    simp [diagProj_apply, h]
  · simp [h, diagProj_apply]

omit [DecidableEq κ] in
/-- The total size grows by at most one under a query instruction. -/
theorem sum_size_le_of_near {i : Instr s} {D D' : DbReg s} (h : Near s i D D') :
    ∑ j, (D' j).size ≤ ∑ j, (D j).size + 1 := by
  rcases i with _ | ⟨j, inv, x⟩
  · change D' = D at h
    rw [h]
    omega
  · obtain ⟨hne, hj, -⟩ := h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi => by rw [hne i (Finset.ne_of_mem_erase hi)]]
    omega

end Controlled

section Fibers

variable {X Y : Type*} [Finite X] [Finite Y]

/-- To bound the support of `T ψ` it suffices to bound it on each fiber `f = y` allowed by the
support of `ψ`. -/
theorem supportedOn_of_fibers (T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X) (f : X → Y)
    {P : Y → Prop} {Q : X → Prop}
    (hT : ∀ y, P y → ∀ φ, SupportedOn (fun x => f x = y) φ → SupportedOn Q (T φ))
    {ψ : EuclideanSpace ℂ X} (hψ : SupportedOn (fun x => P (f x)) ψ) : SupportedOn Q (T ψ) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hdec : ψ = ∑ y, diagProj (fun x => f x = y) ψ := by
    ext x
    simp [WithLp.ofLp_sum, diagProj_apply]
  rw [hdec, map_sum]
  refine supportedOn_sum _ _ fun y _ => ?_
  by_cases hy : P y
  · exact hT y hy _ fun x hx => by rw [diagProj_apply]; simp [hx]
  · have h0 : diagProj (fun x => f x = y) ψ = 0 := by
      ext x
      rw [diagProj_apply, PiLp.zero_apply]
      split_ifs with hx
      · exact hψ x fun h => hy (hx ▸ h)
      · rfl
    rw [h0, map_zero]
    exact fun _ _ => rfl

end Fibers

section ControlledSupport

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℕ} {Aux : Type*} [Fintype Aux] {w : ℕ}
  (encode : ∀ j, Encoding (s j) w) (q : Aux → Instr s)

/-- The controlled exact query adds or removes at most one record in total. -/
theorem supportedOn_exactQueryC_sum_size {t : ℕ}
    {ψ : EuclideanSpace ℂ ((Aux × Bits w) × DbReg s)}
    (hψ : SupportedOn (fun p => ∑ j, (p.2 j).size ≤ t) ψ) :
    SupportedOn (fun p => ∑ j, (p.2 j).size ≤ t + 1) (exactQueryC encode q ψ) := by
  refine supportedOn_of_fibers (exactQueryC encode q) (fun p => (p.1.1, p.2))
    (P := fun y => ∑ j, (y.2 j).size ≤ t) (fun y hy φ hφ => ?_) hψ
  have hφ' : SupportedOn (fun p => p.1.1 = y.1 ∧ p.2 = y.2) φ :=
    supportedOn_mono (fun _ hp => ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩) hφ
  exact supportedOn_mono (fun p hp => (sum_size_le_of_near hp.2).trans (by omega))
    (supportedOn_exactQueryC encode q y.1 y.2 hφ')

end ControlledSupport

section Classical

variable {R : Type*} [Fintype R]

/-- Coordinates of the classical part of the 3rd step. -/
theorem linearLift_classicalPerm_apply (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R))
    (i : Option (Query n)) (a : Option (Word n)) (w : W) (z : ZReg n) (r : R) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R)) ψ (((i, a, w), z), r) =
      ψ (((i, a.map fun b => xor b (classicalWord (ℓ := ℓ) i z), w), z), r) :=
  rfl

/-- The classical part keeps every predicate of the forward-call workspace. -/
theorem linearLift_classicalPerm_diagProj (P : ForAux n W → Prop)
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R))
        (diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2)) ψ) =
      diagProj (fun p => P (p.1.1.1, p.1.1.2.2, p.1.2))
        (Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R)) ψ) := by
  ext ⟨⟨⟨i, a, w⟩, z⟩, r⟩
  rw [linearLift_classicalPerm_apply, diagProj_apply, diagProj_apply,
    linearLift_classicalPerm_apply]

/-- The classical part is the identity where its word is zero. -/
theorem linearLift_classicalPerm_diagProj_zero (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R))
        (diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ) =
      diagProj (fun p => classicalWord (ℓ := ℓ) p.1.1.1 p.1.2 = fun _ => false) ψ := by
  ext ⟨⟨⟨i, a, w⟩, z⟩, r⟩
  rw [linearLift_classicalPerm_apply, diagProj_apply, diagProj_apply]
  by_cases h : classicalWord (ℓ := ℓ) i z = fun _ => false <;> simp [h]

/-- The classical part is an involution. -/
theorem linearLift_classicalPerm_involutive (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × R)) :
    Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R))
        (Query.linearLift ((classicalPerm n ℓ W).prodCongr (Equiv.refl R)) ψ) = ψ := by
  ext ⟨⟨⟨i, a, w⟩, z⟩, r⟩
  rw [linearLift_classicalPerm_apply, linearLift_classicalPerm_apply]
  rcases a with _ | a
  · rfl
  · simp

/-- Where the classical word is nonzero (`w = v`), the forward-label call makes no query. -/
theorem instrFor_eq_none_of_classicalWord_ne {i : Option (Query n)} {z : ZReg n}
    (h : classicalWord (ℓ := ℓ) i z ≠ fun _ => false) : instrFor (ℓ := ℓ) i z = none := by
  unfold classicalWord at h
  unfold instrFor
  rcases hq : queryOfIdx i with _ | ⟨l, α⟩
  · rfl
  · rw [hq] at h
    dsimp only at h ⊢
    rcases hn : nbZ (ℓ := ℓ) l α z with _ | ⟨v, u⟩
    · rfl
    · rw [hn] at h
      dsimp only at h ⊢
      by_cases hu : u = v
      · simp [hu]
      · simp [hu] at h

end Classical

section Sectors

variable {X : Type*} [Fintype X]

/-- A state is the sum of its parts on `P` and on `¬P`. -/
theorem diagProj_add_diagProj_not (P : X → Prop) (ψ : EuclideanSpace ℂ X) :
    diagProj P ψ + diagProj (fun x => ¬P x) ψ = ψ := by
  ext x
  rw [PiLp.add_apply, diagProj_apply, diagProj_apply]
  by_cases h : P x <;> simp [h]

omit [Fintype X] in
/-- Two operators commute if both keep a splitting `ψ = S ψ + S' ψ`, the first is the identity on
the range of `S'` and the second on the range of `S`. -/
private theorem commute_of_splitting {A B S S' : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X}
    (hsum : ∀ ψ, S ψ + S' ψ = ψ) (hA : ∀ φ, A (S φ) = S (A φ)) (hA' : ∀ φ, A (S' φ) = S' φ)
    (hB : ∀ φ, B (S φ) = S φ) (hB' : ∀ φ, B (S' φ) = S' (B φ)) : Commute A B := by
  ext1 ψ
  change A (B ψ) = B (A ψ)
  calc A (B ψ) = A (B (S ψ + S' ψ)) := by rw [hsum]
    _ = S (A ψ) + S' (B ψ) := by rw [map_add, map_add, hB, hB', hA', hA]
    _ = B (A (S ψ + S' ψ)) := by rw [map_add, map_add, hA, hA', hB, hB']
    _ = B (A ψ) := by rw [hsum]

end Sectors

omit [DecidableEq W] in
/-- The 1st and 5th exact calls intertwine `I_P` with the standard calls. -/
theorem exactInv_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    exactInv n ℓ W (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n) (stdInv n ℓ W ψ) := by
  refine conjLift_prodIso layInv (fun φ => ?_) ψ
  exact exactQueryC_prodIso _ _ φ

omit [DecidableEq W] in
/-- The 2nd and 4th exact calls intertwine `I_P` with the standard calls. -/
theorem exactEdge_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    exactEdge n ℓ W (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n) (stdEdge n ℓ W ψ) := by
  refine conjLift_prodIso layEdge (fun φ => ?_) ψ
  exact exactQueryC_prodIso _ _ φ

/-- The classical part commutes with `I_P`. -/
theorem linearLift_classicalPerm_prodIso
    (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
        (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _)
        (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n)
        (((Query.linearLift ((classicalPerm n ℓ W).prodCongr
          (Equiv.refl (PermReg (regSize n ℓ))))).toContinuousLinearEquiv :
            EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ)) →L[ℂ] _) ψ) :=
  rfl

/-- The 3rd exact call intertwines `I_P` with the standard call. -/
theorem exactFor_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    exactFor n ℓ W (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n) (stdFor n ℓ W ψ) := by
  simp only [exactFor, stdFor, ContinuousLinearMap.comp_apply]
  rw [linearLift_classicalPerm_prodIso]
  refine onSomeAnswer_prodIso (fun φ => ?_) _
  exact exactQueryC_prodIso _ _ φ

omit [DecidableEq W] in
/-- The 1st and 5th exact calls are self-adjoint. -/
theorem isSelfAdjoint_exactInv : IsSelfAdjoint (exactInv n ℓ W) :=
  isSelfAdjoint_conjLift layInv (isSelfAdjoint_exactQueryC _ _)

omit [DecidableEq W] in
/-- The 2nd and 4th exact calls are self-adjoint. -/
theorem isSelfAdjoint_exactEdge : IsSelfAdjoint (exactEdge n ℓ W) :=
  isSelfAdjoint_conjLift layEdge (isSelfAdjoint_exactQueryC _ _)

/-- The query part and the classical part of the 3rd exact call commute: both keep the sectors
`{w = v}` and `{w ≠ v}`, the query part is the identity on the first and the classical part on the
second. -/
theorem commute_exactFor_parts :
    Commute (onSomeAnswer (exactQueryC (s := regSize n ℓ) (Aux := ForAux n W) (yEnc n ℓ)
        fun a => instrFor a.1 a.2.2))
      ((Query.linearLift ((classicalPerm n ℓ W).prodCongr
        (Equiv.refl (DbReg (regSize n ℓ))))).toContinuousLinearEquiv :
          EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ)) →L[ℂ] _) := by
  let P : ForAux n W → Prop := fun a => classicalWord (ℓ := ℓ) a.1 a.2.2 = fun _ => false
  apply commute_of_splitting (S := diagProj fun p => P (p.1.1.1, p.1.1.2.2, p.1.2))
    (S' := diagProj fun p => ¬P (p.1.1.1, p.1.1.2.2, p.1.2))
  · exact diagProj_add_diagProj_not _
  · intro φ
    exact onSomeAnswer_diagProj P (fun χ => exactQueryC_diagProj _ _ P χ) φ
  · intro φ
    exact onSomeAnswer_diagProj_of_id (fun a => ¬P a) (fun χ => exactQueryC_diagProj_of_none _ _
      (fun a => ¬P a) (fun _ ha => instrFor_eq_none_of_classicalWord_ne ha) χ) φ
  · intro φ
    exact linearLift_classicalPerm_diagProj_zero φ
  · intro φ
    exact linearLift_classicalPerm_diagProj (fun a => ¬P a) φ

/-- The 3rd exact call is self-adjoint. -/
theorem isSelfAdjoint_exactFor : IsSelfAdjoint (exactFor n ℓ W) :=
  ((isSelfAdjoint_onSomeAnswer (isSelfAdjoint_exactQueryC _ _)).commute_iff
    (isSelfAdjoint_of_involutive _ linearLift_classicalPerm_involutive)).mp
    commute_exactFor_parts

/-- `cpWT^°` is self-adjoint (a palindrome of self-adjoint calls). -/
theorem isSelfAdjoint_exactCircuit : IsSelfAdjoint (exactCircuit n ℓ W) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', exactCircuit]
  simp only [ContinuousLinearMap.adjoint_comp, isSelfAdjoint_exactInv.adjoint_eq,
    isSelfAdjoint_exactEdge.adjoint_eq, isSelfAdjoint_exactFor.adjoint_eq,
    ContinuousLinearMap.comp_assoc]

omit [DecidableEq W] in
/-- The 1st and 5th exact calls are contractions. -/
theorem norm_exactInv_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖exactInv n ℓ W ψ‖ ≤ ‖ψ‖ :=
  norm_conjLift_le layInv (norm_exactQueryC_le _ _) ψ

omit [DecidableEq W] in
/-- The 2nd and 4th exact calls are contractions. -/
theorem norm_exactEdge_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖exactEdge n ℓ W ψ‖ ≤ ‖ψ‖ :=
  norm_conjLift_le layEdge (norm_exactQueryC_le _ _) ψ

/-- The 3rd exact call is a contraction. -/
theorem norm_exactFor_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖exactFor n ℓ W ψ‖ ≤ ‖ψ‖ := by
  simp only [exactFor, ContinuousLinearMap.comp_apply]
  exact (norm_onSomeAnswer_le (norm_exactQueryC_le _ _) _).trans_eq
    (LinearIsometryEquiv.norm_map _ ψ)

/-- `cpWT^°` is a contraction. -/
theorem norm_exactCircuit_le (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))) :
    ‖exactCircuit n ℓ W ψ‖ ≤ ‖ψ‖ := by
  simp only [exactCircuit, ContinuousLinearMap.comp_apply]
  exact (norm_exactInv_le _).trans <| (norm_exactEdge_le _).trans <| (norm_exactFor_le _).trans <|
    (norm_exactEdge_le _).trans (norm_exactInv_le _)

omit [DecidableEq W] in
/-- The 1st and 5th exact calls add or remove at most one record. -/
theorem supportedOn_exactInv {t : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (exactInv n ℓ W ψ) :=
  supportedOn_conjLift layInv (Q₁ := fun D => totalSize D ≤ t) (Q₂ := fun D => totalSize D ≤ t + 1)
    (fun _ hφ => supportedOn_exactQueryC_sum_size _ _ hφ) hψ

omit [DecidableEq W] in
/-- The 2nd and 4th exact calls add or remove at most one record. -/
theorem supportedOn_exactEdge {t : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (exactEdge n ℓ W ψ) :=
  supportedOn_conjLift layEdge (Q₁ := fun D => totalSize D ≤ t)
    (Q₂ := fun D => totalSize D ≤ t + 1) (fun _ hφ => supportedOn_exactQueryC_sum_size _ _ hφ) hψ

/-- The 3rd exact call adds or removes at most one record. -/
theorem supportedOn_exactFor {t : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 1) (exactFor n ℓ W ψ) := by
  simp only [exactFor, ContinuousLinearMap.comp_apply]
  exact supportedOn_onSomeAnswer (Q₁ := fun D => totalSize D ≤ t)
    (Q₂ := fun D => totalSize D ≤ t + 1) (fun _ h => h.trans (Nat.le_succ t))
    (fun _ hφ => supportedOn_exactQueryC_sum_size _ _ hφ)
    (supportedOn_linearLift_prodCongr (Q := fun D => totalSize D ≤ t) (classicalPerm n ℓ W) hψ)

/-- `cpWT^°` adds or removes at most five records. -/
theorem supportedOn_exactCircuit {t : ℕ}
    {ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 5) (exactCircuit n ℓ W ψ) := by
  simp only [exactCircuit, ContinuousLinearMap.comp_apply]
  exact supportedOn_exactInv (supportedOn_exactEdge (supportedOn_exactFor
    (supportedOn_exactEdge (supportedOn_exactInv hψ))))

/-- **[WT26, Observation 3.7]**, intermediate form: `cpWT^° I_P = I_P O°_{wt}` (each exact call
intertwines `I_P`, which does not act on `Z`). -/
theorem exactCircuit_prodIso (ψ : EuclideanSpace ℂ ((QB n W × ZReg n) × PermReg (regSize n ℓ))) :
    exactCircuit n ℓ W (prodIso (regSize n ℓ) (QB n W × ZReg n) ψ) =
      prodIso (regSize n ℓ) (QB n W × ZReg n) (stdCircuit n ℓ W ψ) := by
  simp only [exactCircuit, stdCircuit, ContinuousLinearMap.comp_apply]
  rw [exactInv_prodIso, exactEdge_prodIso, exactFor_prodIso, exactEdge_prodIso, exactInv_prodIso]

/-- **[WT26, Observation 3.7, (42)]**: `cpWT^ I_P = I_P O^{(wt)}`. -/
theorem exactWT_prodIso (ψ : EuclideanSpace ℂ (QB n W × PermReg (regSize n ℓ))) :
    exactWT n ℓ W (prodIso (regSize n ℓ) (QB n W) ψ) =
      prodIso (regSize n ℓ) (QB n W) (owt n ℓ W ψ) := by
  simp only [exactWT, ContinuousLinearMap.comp_apply]
  rw [zEmb_prodIso, exactCircuit_prodIso, stdCircuit_zEmb, ← zEmb_prodIso, adjoint_zEmb_zEmb]

/-- `cpWT^` is self-adjoint. -/
theorem isSelfAdjoint_exactWT : IsSelfAdjoint (exactWT n ℓ W) :=
  isSelfAdjoint_exactCircuit.adjoint_conj _

/-- `cpWT^` is a contraction. -/
theorem norm_exactWT_le (ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))) :
    ‖exactWT n ℓ W ψ‖ ≤ ‖ψ‖ := by
  simp only [exactWT, ContinuousLinearMap.comp_apply]
  exact (norm_adjoint_zEmb_le _).trans <| (norm_exactCircuit_le _).trans_eq (norm_zEmb ψ)

/-- `cpWT^` adds or removes at most five records. -/
theorem supportedOn_exactWT {t : ℕ} {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : SupportedOn (fun p => totalSize p.2 ≤ t) ψ) :
    SupportedOn (fun p => totalSize p.2 ≤ t + 5) (exactWT n ℓ W ψ) := by
  simp only [exactWT, ContinuousLinearMap.comp_apply]
  exact supportedOn_adjoint_zEmb (Q := fun D => totalSize D ≤ t + 5)
    (supportedOn_exactCircuit (supportedOn_zEmb (Q := fun D => totalSize D ≤ t) hψ))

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
  induction t with
  | zero =>
    rw [exactRun, stdRun, prodIso_algStep, prodIso_productState_uniform]
  | succ t ih =>
    rw [exactRun, stdRun, prodIso_algStep, ih, exactWT_prodIso]

/-- **The purified standard run, slice by slice**: on the register state `π` it is the word-oracle
run on the input `toInput π`, weighted by the uniform amplitude. -/
theorem stdRun_apply (A : QAlg (Query n) (Word n) O W) (t : ℕ) (x : QB n W)
    (π : PermReg (regSize n ℓ)) :
    stdRun A t (x, π) = uniformP (regSize n ℓ) π * wordState A (oracleInput (toInput π)) t x := by
  induction t generalizing x with
  | zero =>
    change ∑ y, A.step 0 x y * (A.init y * uniformP (regSize n ℓ) π) =
      uniformP (regSize n ℓ) π * Matrix.mulVec (A.step 0) A.init x
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  | succ t ih =>
    change ∑ y, A.step (t + 1) x y *
        stdRun A t ((wordOraclePerm (oracleInput (toInput π))).symm y, π) =
      uniformP (regSize n ℓ) π * Matrix.mulVec (A.step (t + 1)) (Matrix.mulVec
        (wordOracleMat (oracleInput (toInput π))) (wordState A (oracleInput (toInput π)) t)) x
    rw [wordOracleMat, qPerm_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih, Function.comp_apply, Equiv.Perm.inv_def]
    ring

section ExtSpan

variable {κ : Type*} [Fintype κ] (s : κ → ℕ)

/-- The indicator `1[π ⪰ D]` of the permutation register states extending the databases `D` in
every register. -/
def extInd (D : DbReg s) : PermReg s → ℂ :=
  fun π => if ∀ j, PermutationExtensions.Extends (D j) (π j) then 1 else 0

/-- The span of the extension indicators `1[π ⪰ D]` with at most `r` records in the registers of
`B`: the functions of the permutation registers tested by sums of extension projectors with at
most `r` constraints in `B`. -/
def extSpan (B : Finset κ) (r : ℕ) : Submodule ℂ (PermReg s → ℂ) :=
  Submodule.span ℂ {f | ∃ D : DbReg s, ∑ j ∈ B, (D j).size ≤ r ∧ f = extInd s D}

/-- A function of the permutation registers whose level sets are tested by extension conditions
with at most `r` records in `B`: every level-set indicator lies in `extSpan s B r`. -/
def ExtMeasurable (B : Finset κ) (r : ℕ) {Z : Type*} (g : PermReg s → Z) : Prop :=
  ∀ z, (fun π => if g π = z then (1 : ℂ) else 0) ∈ extSpan s B r

variable {s}

/-- The constant function `1` is the extension test with no constraints. -/
theorem one_mem_extSpan (B : Finset κ) (r : ℕ) : (1 : PermReg s → ℂ) ∈ extSpan s B r := by
  refine Submodule.subset_span ⟨emptyD s, by simp [emptyD], ?_⟩
  funext π
  simp [extInd, emptyD]

/-- The product of two extension indicators is `0` or the extension indicator of the union of
the constraints, whose records add up. -/
theorem extInd_mul_mem (B : Finset κ) {r r' : ℕ} (D E : DbReg s)
    (hD : ∑ j ∈ B, (D j).size ≤ r) (hE : ∑ j ∈ B, (E j).size ≤ r') :
    extInd s D * extInd s E ∈ extSpan s B (r + r') := by
  by_cases hcommon : ∃ π : PermReg s, (∀ j, PermutationExtensions.Extends (D j) (π j)) ∧
      (∀ j, PermutationExtensions.Extends (E j) (π j))
  · obtain ⟨π, hπD, hπE⟩ := hcommon
    let F : DbReg s := fun j => CommonDatabases.restrict (π j) ((D j).domain ∪ (E j).domain)
    have hF (ρ : PermReg s) :
        (∀ j, PermutationExtensions.Extends (F j) (ρ j)) ↔
          (∀ j, PermutationExtensions.Extends (D j) (ρ j)) ∧
            (∀ j, PermutationExtensions.Extends (E j) (ρ j)) := by
      have hj (j : κ) : PermutationExtensions.Extends (F j) (ρ j) ↔
          PermutationExtensions.Extends (D j) (ρ j) ∧
            PermutationExtensions.Extends (E j) (ρ j) := by
        unfold PermutationExtensions.Extends
        change (∀ x y, (x, y) ∈
          (CommonDatabases.restrict (π j) ((D j).domain ∪ (E j).domain)).edges → ρ j x = y) ↔ _
        rw [edges_restrict_union (D j) (E j) (π j) (hπD j) (hπE j)]
        simp only [Finset.mem_union, or_imp, forall_and]
      simp_rw [hj]
      exact forall_and
    have hcost : ∑ j ∈ B, (F j).size ≤ r + r' := by
      calc
        _ ≤ ∑ j ∈ B, ((D j).size + (E j).size) := by
          apply Finset.sum_le_sum
          intro j _
          change (CommonDatabases.restrict (π j) ((D j).domain ∪ (E j).domain)).size ≤ _
          rw [CommonDatabases.size_restrict]
          exact Finset.card_union_le (D j).domain (E j).domain
        _ = (∑ j ∈ B, (D j).size) + ∑ j ∈ B, (E j).size := Finset.sum_add_distrib
        _ ≤ r + r' := Nat.add_le_add hD hE
    refine Submodule.subset_span ⟨F, hcost, ?_⟩
    funext ρ
    by_cases hd : ∀ j, PermutationExtensions.Extends (D j) (ρ j) <;>
      by_cases he : ∀ j, PermutationExtensions.Extends (E j) (ρ j) <;>
      simp [extInd, hF, hd, he]
  · convert (extSpan s B (r + r')).zero_mem using 1
    funext ρ
    by_cases hd : ∀ j, PermutationExtensions.Extends (D j) (ρ j)
    · have he : ¬ ∀ j, PermutationExtensions.Extends (E j) (ρ j) :=
        fun he => hcommon ⟨ρ, hd, he⟩
      simp [extInd, hd, he]
    · simp [extInd, hd]

/-- Extension tests multiply with added records. -/
theorem mul_mem_extSpan {B : Finset κ} {r r' : ℕ} {f g : PermReg s → ℂ}
    (hf : f ∈ extSpan s B r) (hg : g ∈ extSpan s B r') : f * g ∈ extSpan s B (r + r') := by
  have hle : extSpan s B r * extSpan s B r' ≤ extSpan s B (r + r') := by
    unfold extSpan
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, ⟨D, hD, rfl⟩, g, ⟨E, hE, rfl⟩, rfl⟩
    exact extInd_mul_mem B D E hD hE
  exact hle (Submodule.mul_mem_mul hf hg)

/-- [WT26, Observation 2.7] for sums of extension projectors: multiplying a vector of joint level
`≤ t` pointwise by an extension test with at most `r` records in `B` gives joint level
`≤ t + r`. -/
theorem mul_mem_jointLevelLE {B : Finset κ} {r t : ℕ} {f : PermReg s → ℂ}
    (hf : f ∈ extSpan s B r) {v : EuclideanSpace ℂ (PermReg s)} (hv : v ∈ jointLevelLE s B t) :
    (WithLp.toLp 2 fun π => f π * v π : EuclideanSpace ℂ (PermReg s)) ∈
      jointLevelLE s B (t + r) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨D, hD, rfl⟩ := hf
    have hgrowth : jointLevelLE s B t ≤ (jointLevelLE s B (t + r)).comap
        (diagProj fun π : PermReg s =>
          ∀ j, PermutationExtensions.Extends (D j) (π j)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨E, hE, rfl⟩
      exact diagProj_extends_tensorT_mem B D E hE hD
    have hmem := hgrowth hv
    rw [Submodule.mem_comap] at hmem
    convert hmem using 1
    ext π
    simp [extInd, diagProj_apply]
  | zero =>
    convert (jointLevelLE s B (t + r)).zero_mem using 1
    ext π
    simp
  | add f g _ _ hf hg =>
    convert (jointLevelLE s B (t + r)).add_mem hf hg using 1
    ext π
    simp [add_mul]
  | smul c f _ hf =>
    convert (jointLevelLE s B (t + r)).smul_mem c hf using 1
    ext π
    simp [mul_assoc]

/-- A constant needs no test. -/
theorem extMeasurable_const (B : Finset κ) (r : ℕ) {Z : Type*} (c : Z) :
    ExtMeasurable s B r (fun _ : PermReg s => c) := by
  intro z
  by_cases h : c = z
  · convert one_mem_extSpan (s := s) B r using 1
    funext π
    simp [h]
  · convert (extSpan s B r).zero_mem using 1
    funext π
    simp [h]

/-- **Tests compose**: if `g` is tested with `r` records and each `k z` with `r'` records, then
`π ↦ k (g π) π` is tested with `r + r'` records. -/
theorem ExtMeasurable.bind {B : Finset κ} {r r' : ℕ} {Z U : Type*} [Finite Z]
    {g : PermReg s → Z} {k : Z → PermReg s → U} (hg : ExtMeasurable s B r g)
    (hk : ∀ z, ExtMeasurable s B r' (k z)) :
    ExtMeasurable s B (r + r') (fun π => k (g π) π) := by
  intro u
  have := Fintype.ofFinite Z
  have h : (fun π => if k (g π) π = u then (1 : ℂ) else 0) =
      ∑ z, (fun π => if g π = z then (1 : ℂ) else 0) *
        (fun π => if k z π = u then (1 : ℂ) else 0) := by
    funext π
    rw [Finset.sum_apply, Finset.sum_eq_single (g π)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [h]
  exact Submodule.sum_mem _ fun z _ => mul_mem_extSpan (hg z) (hk z u)

/-- A function of a tested function is tested with the same records. -/
theorem ExtMeasurable.comp {B : Finset κ} {r : ℕ} {Z U : Type*} [Finite Z]
    {g : PermReg s → Z} (hg : ExtMeasurable s B r g) (h : Z → U) :
    ExtMeasurable s B r (fun π => h (g π)) := by
  simpa using hg.bind (r' := 0) fun z => extMeasurable_const B 0 (h z)

/-- One query answer `σ_j^{±1}(x)` is tested by one record in register `j`. -/
theorem extMeasurable_permutationAnswer {B : Finset κ} {r : ℕ} (j : κ) (inv : Bool)
    (x : Fin (s j)) (hr : j ∈ B → 1 ≤ r) :
    ExtMeasurable s B r (fun π : PermReg s => Query.permutationAnswer inv (π j) x) := by
  intro y
  refine Submodule.subset_span ⟨Function.update (emptyD s) j
    (if inv then Database.empty.set y x else Database.empty.set x y), ?_, ?_⟩
  · by_cases hj : j ∈ B
    · exact (sum_size_update_le B j _).trans ((size_answerRecord inv x y).trans (hr hj))
    · have h0 : ∑ i ∈ B, (Function.update (emptyD s) j
          (if inv then Database.empty.set y x else Database.empty.set x y) i).size = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
          simp [emptyD]
      omega
  · funext π
    simp only [extInd, forall_extends_update, extends_answerRecord]
    split_ifs <;> rfl

end ExtSpan

section Levels

variable {κ : Type*} [Fintype κ] {s : κ → ℕ}

/-- An operator that, on each workspace basis state `x`, reads its input at the workspace state
`G x π` (a function of the permutation registers tested with `r` records in `B`) raises the
joint level of `B` by at most `r`. -/
theorem supported_joint_of_apply_eq {X : Type*} [Finite X] {B : Finset κ} {r t : ℕ}
    (G : X → PermReg s → X) (hG : ∀ x, ExtMeasurable s B r (G x))
    {ψ φ : EuclideanSpace ℂ (X × PermReg s)} (hφ : ∀ x π, φ (x, π) = ψ (G x π, π))
    (hψ : WorkspaceKnowledge.Supported (jointLevelLE s B t) ψ) :
    WorkspaceKnowledge.Supported (jointLevelLE s B (t + r)) φ := by
  intro x
  have := Fintype.ofFinite X
  have h : WorkspaceKnowledge.slice φ x = ∑ x', (WithLp.toLp 2 fun π =>
      (if G x π = x' then (1 : ℂ) else 0) * WorkspaceKnowledge.slice ψ x' π :
        EuclideanSpace ℂ (PermReg s)) := by
    ext π
    simp [hφ, ite_mul]
  rw [h]
  exact Submodule.sum_mem _ fun x' _ => mul_mem_jointLevelLE (hG x x') (hψ x')

end Levels

/-- An algorithm step `U ⊗ 1` keeps every register subspace (`Supported K`). -/
theorem supported_algStep {X R : Type*} [Fintype X] [Fintype R]
    {K : Submodule ℂ (EuclideanSpace ℂ R)} (U : Matrix X X ℂ) {ψ : EuclideanSpace ℂ (X × R)}
    (hψ : WorkspaceKnowledge.Supported K ψ) :
    WorkspaceKnowledge.Supported K (algStep U ψ) := by
  intro a
  have h : WorkspaceKnowledge.slice (algStep U ψ) a =
      ∑ x, U a x • WorkspaceKnowledge.slice ψ x := by
    ext o
    simp [algStep]
  rw [h]
  exact K.sum_mem fun x _ => K.smul_mem _ (hψ x)

/-- `σ_label⁻¹(l)` is tested by one label record. -/
theorem extMeasurable_labelInv {B : Finset (Reg ℓ)} {r : ℕ} (hr : none ∈ B → 1 ≤ r)
    (l : Label n) :
    ExtMeasurable (regSize n ℓ) B r (fun π => (toInput π).1.1.symm l) := by
  change ExtMeasurable (regSize n ℓ) B r (fun π : PermReg (regSize n ℓ) =>
    (finSuccEquiv (labelMax n)).symm ((finSuccEquiv (labelMax n) l).map (π none).symm))
  cases finSuccEquiv (labelMax n) l with
  | none =>
    simp only [Option.map_none]
    exact extMeasurable_const B r _
  | some x =>
    simp only [Option.map_some]
    exact (extMeasurable_permutationAnswer (s := regSize n ℓ) none true x hr).comp
      fun y => (finSuccEquiv (labelMax n)).symm (some y)

/-- `σ_label(w)` is tested by one label record. -/
theorem extMeasurable_labelFwd {B : Finset (Reg ℓ)} {r : ℕ} (hr : none ∈ B → 1 ≤ r)
    (w : Label n) :
    ExtMeasurable (regSize n ℓ) B r (fun π => (toInput π).1.1 w) := by
  change ExtMeasurable (regSize n ℓ) B r (fun π : PermReg (regSize n ℓ) =>
    (finSuccEquiv (labelMax n)).symm ((finSuccEquiv (labelMax n) w).map (π none)))
  cases finSuccEquiv (labelMax n) w with
  | none =>
    simp only [Option.map_none]
    exact extMeasurable_const B r _
  | some x =>
    simp only [Option.map_some]
    exact (extMeasurable_permutationAnswer (s := regSize n ℓ) none false x hr).comp
      fun y => (finSuccEquiv (labelMax n)).symm (some y)

/-- `σ_b(v)` (with `v` itself off `E_b`) is tested by one record in register `b`. -/
theorem extMeasurable_permApply {B : Finset (Reg ℓ)} {r : ℕ} (hr : ∀ b, some b ∈ B → 1 ≤ r)
    (b : EdgeClass ℓ) (v : SVert n) :
    ExtMeasurable (regSize n ℓ) B r (fun π => permApply (toInput π).2 b v) := by
  by_cases h : v ∈ edgeSet n ℓ b
  · have he : (fun π : PermReg (regSize n ℓ) => permApply (toInput π).2 b v) = fun π =>
        (edgeEquiv n ℓ b (Query.permutationAnswer false (π (some b))
          ((edgeEquiv n ℓ b).symm ⟨v, h⟩))).1 := by
      funext π
      simp only [permApply, h, ↓reduceDIte]
      rfl
    rw [he]
    exact (extMeasurable_permutationAnswer (s := regSize n ℓ) (some b) false _ (hr b)).comp
      fun f => (edgeEquiv n ℓ b f).1
  · simp only [permApply, h, ↓reduceDIte]
    exact extMeasurable_const B r v

/-- `σ_b⁻¹(v)` (with `v` itself off `E_b`) is tested by one record in register `b`. -/
theorem extMeasurable_permApplyInv {B : Finset (Reg ℓ)} {r : ℕ}
    (hr : ∀ b, some b ∈ B → 1 ≤ r) (b : EdgeClass ℓ) (v : SVert n) :
    ExtMeasurable (regSize n ℓ) B r (fun π => permApplyInv (toInput π).2 b v) := by
  by_cases h : v ∈ edgeSet n ℓ b
  · have he : (fun π : PermReg (regSize n ℓ) => permApplyInv (toInput π).2 b v) = fun π =>
        (edgeEquiv n ℓ b (Query.permutationAnswer true (π (some b))
          ((edgeEquiv n ℓ b).symm ⟨v, h⟩))).1 := by
      funext π
      simp only [permApplyInv, h, ↓reduceDIte]
      rfl
    rw [he]
    exact (extMeasurable_permutationAnswer (s := regSize n ℓ) (some b) true _ (hr b)).comp
      fun f => (edgeEquiv n ℓ b f).1
  · simp only [permApplyInv, h, ↓reduceDIte]
    exact extMeasurable_const B r v

/-- The neighbor function `Nb_σ(v, α)` on structural vertices reads one edge value, so it is
tested by one edge record. -/
theorem extMeasurable_nbSV {B : Finset (Reg ℓ)} {r : ℕ} (hr : ∀ b, some b ∈ B → 1 ≤ r)
    (v : SVert n) (α : Color) :
    ExtMeasurable (regSize n ℓ) B r (fun π => nbSV (toInput π).2 v α) := by
  unfold nbSV
  by_cases hα : α = v.parentColor
  · simp only [hα, ↓reduceIte]
    cases v.parent? with
    | none => exact extMeasurable_const B r v
    | some p =>
      dsimp only
      cases tailClass n ℓ v with
      | none => exact extMeasurable_const B r p
      | some b => exact (extMeasurable_permApply hr b v).comp fun u => (u.parent?).getD v
  · simp only [hα, ↓reduceIte]
    by_cases hleaf : v.IsLeaf
    · by_cases h1 : v.InT1
      · simp only [hleaf, h1, ↓reduceIte]
        exact (extMeasurable_permApply hr _ v).comp SVert.swapSide
      · simp only [hleaf, h1, ↓reduceIte]
        exact extMeasurable_permApplyInv hr _ _
    · simp only [hleaf, ↓reduceIte]
      cases tailClass n ℓ (v.child (decide (α = v.parentColor + 2))) with
      | none => exact extMeasurable_const B r _
      | some b => exact extMeasurable_permApplyInv hr b _

/-- `Nb_σ(v, α)` on structural indices is tested by one edge record. -/
theorem extMeasurable_nbIdx {B : Finset (Reg ℓ)} {r : ℕ} (hr : ∀ b, some b ∈ B → 1 ≤ r)
    (v : Label n) (α : Color) :
    ExtMeasurable (regSize n ℓ) B r
      (fun π : PermReg (regSize n ℓ) => nbIdx (toInput π).2 v α) := by
  unfold nbIdx
  cases labelSV? v with
  | none => exact extMeasurable_const B r v
  | some sv =>
    dsimp only
    exact (extMeasurable_nbSV hr sv α).comp svLabel

/-- **The oracle answer** `F_σ(l, α) = σ_label(Nb_σ(σ_label⁻¹(l), α))` is tested by two label
records and one edge record. -/
theorem extMeasurable_nbLabel {B : Finset (Reg ℓ)} {rL rE : ℕ} (hL : none ∈ B → 1 ≤ rL)
    (hE : ∀ b, some b ∈ B → 1 ≤ rE) (l : Label n) (α : Color) :
    ExtMeasurable (regSize n ℓ) B (rL + rE + rL) (fun π => nbLabel (toInput π) l α) :=
  ((extMeasurable_labelInv hL l).bind fun v => extMeasurable_nbIdx hE v α).bind fun w =>
    extMeasurable_labelFwd hL w

omit [Fintype W] [DecidableEq W] in
/-- On each algorithm basis state, the output of `O^{(wt)}` is tested by two label records and
one edge record. -/
theorem extMeasurable_wordOracleMap {B : Finset (Reg ℓ)} {rL rE : ℕ} (hL : none ∈ B → 1 ≤ rL)
    (hE : ∀ b, some b ∈ B → 1 ≤ rE) (x : QB n W) :
    ExtMeasurable (regSize n ℓ) B (rL + rE + rL)
      (fun π => wordOracleMap (oracleInput (toInput π)) x) := by
  obtain ⟨_ | ⟨w, α⟩, a, y⟩ := x
  · exact extMeasurable_const B _ ((none, a, y) : QB n W)
  · change ExtMeasurable (regSize n ℓ) B (rL + rE + rL)
      (fun π => ((some (w, α), optHotXor a (oracleInput (toInput π) (w, α)), y) : QB n W))
    refine ExtMeasurable.comp ?_ fun z => ((some (w, α), optHotXor a z, y) : QB n W)
    unfold oracleInput oracleOf
    dsimp only
    cases wordLabel? w with
    | none => exact extMeasurable_const B _ _
    | some l => exact (extMeasurable_nbLabel hL hE l α).comp labelWord

/-- **Joint levels of the purified standard run**: if `O^{(wt)}` is tested with `r` records in
`B`, the run after `t` queries has joint level `≤ r t` in `B`. -/
theorem supported_stdRun {B : Finset (Reg ℓ)} {r : ℕ}
    (hG : ∀ x : QB n W, ExtMeasurable (regSize n ℓ) B r
      (fun π => wordOracleMap (oracleInput (toInput π)) x))
    (A : QAlg (Query n) (Word n) O W) (t : ℕ) :
    WorkspaceKnowledge.Supported (jointLevelLE (regSize n ℓ) B (r * t)) (stdRun A t) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero]
    exact supported_algStep _ (supported_productState_uniform B _)
  | succ t ih =>
    rw [Nat.mul_succ]
    exact supported_algStep _ (supported_joint_of_apply_eq _ hG (fun x π => rfl) ih)

/-- **[WT26, Observation 3.7]**, reachable records: after `q` queries with `cpWT^` from empty
databases, the state is supported on databases with `|L| ≤ 2q` and `|C| = ∑_b |C_b| ≤ q`. -/
theorem exactRun_supportedOn (A : QAlg (Query n) (Word n) O W) (q : ℕ) :
    SupportedOn (fun p => (p.2 none).size ≤ 2 * q ∧ edgeSize p.2 ≤ q)
      (exactRun (ℓ := ℓ) A q) := by
  have hL := supportedOn_prodIso_joint {none} (supported_stdRun (ℓ := ℓ) (B := {none})
    (fun x => extMeasurable_wordOracleMap (rL := 1) (rE := 0) (fun _ => le_rfl)
      (fun b hb => by simp at hb) x) A q)
  have hE := supportedOn_prodIso_joint (Finset.univ.map Function.Embedding.some)
    (supported_stdRun (ℓ := ℓ) (fun x => extMeasurable_wordOracleMap (rL := 0) (rE := 1)
      (fun h => by simp at h) (fun _ _ => le_rfl) x) A q)
  rw [exactRun_eq]
  intro p hp
  by_cases h1 : (p.2 none).size ≤ 2 * q
  · refine hE p fun h2 => hp ⟨h1, ?_⟩
    dsimp only at h2
    rw [Finset.sum_map] at h2
    change edgeSize p.2 ≤ (0 + 1 + 0) * q at h2
    simpa using h2
  · exact hL p (by simpa using h1)

end QuantumQueryProblems.WeldedTrees.Compressed
