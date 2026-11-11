import QuantumQueryComplexity.Quantum.PromiseOr
import QuantumQueryComplexity.Quantum.Amplitude.CoherentPrep
import QuantumQueryProblems.GraphCollision.Basic
import QuantumQueryComplexity.Quantum.Amplitude.Amplification
import QuantumQueryComplexity.Quantum.Program

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cover test: a cover of small marked volume

[CGKLPZ26, Lemma 2.7 and Algorithm 11]. `U` is a known vertex cover of the known graph `G` on
`n` vertices. The test accepts every positive input and rejects every negative input with
marked volume `vol(G, U, x) ≤ b`, each with error `ε`, using

    coverBudget n |U| b ε = ⌈10⁶ (√|U| + √b) (1 + ln(n + 1))² (1 + ln(1/ε))⌉

queries (`exists_coverTest`). An empty cover means no edge and no queries.

Construction (one base test of error at most `1/6`, then the median of independent runs):
* group the vertices of `U` of positive degree by `2^g ≤ deg < 2^{g+1}`; there are at most
  `Γ = ⌊log₂ n⌋ + 1` groups;
* for each nonempty group, estimate its marked count by `r̂` (`exists_count`, error `1/(10Γ)`).
  Accept if `r̂ · 2^g > 2b`; on a negative input within the bound a good estimate has
  `r̂ 2^g ≤ 2 r 2^g ≤ 2 vol ≤ 2b`. Skip the group if `r̂ = 0`;
* otherwise (then `1 ≤ r̂ ≤ min(|U_g|, 2b/2^g)`) run the verified amplified trial
  (`AmpSetup.amplified`, `cov_groupTest`) three times. The trial
  prepares a uniform marked group vertex `u` (`exists_coherentPrep_blank`, precision
  `1/(8√(2r̂))`), then searches `N(u)` coherently with a clock-randomized Grover base. It
  succeeds with probability at least `9/(128 r̂)` if some marked group vertex has a marked
  neighbour. The trial accepts only a verified marked edge, so it never accepts a negative
  input. The base test errs with probability at most `1/10 + 1/27 < 1/6` on positive inputs
  and `1/10` on negative inputs;
* the median of `2j + 1` base tests, `j = ⌈ln(1/ε)/ln(3/2)⌉` (`Realizes.median`), errs with
  probability at most `(2/3)^j/3 ≤ ε`, and `2j + 1 ≤ 5(1 + ln(1/ε))`. For `ε ≥ 1` any law
  will do.

A collision has an endpoint in the cover, hence in some group. Per group the cost is
`Õ(√|U_g| + √(r̂ 2^g)) ≤ Õ(√|U| + √b)`. The base test is bounded by
`2·10⁵ (√|U| + √b) (1 + ln(n + 1))²` (`cov_base_le`); a numerical evaluation of its exact budget
gives a ratio of at most about `6.2·10³`. With the median factor `5`, the constant is `10⁶`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the cover test**: `⌈10⁶ (√u + √b) (1 + ln(n + 1))² (1 + ln(1/ε))⌉`. -/
noncomputable def coverBudget (n u b : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 6 * (Real.sqrt u + Real.sqrt b) * (1 + Real.log (n + 1)) ^ 2 *
      (1 + Real.log (1 / ε))⌉₊

/-! ## One amplified group trial, and the budget of the base test -/

/-- The preparation precision of a trial: `1/(8√(2r̂))`. -/
private noncomputable def covEta (rh : ℕ) : ℝ := 1 / (8 * Real.sqrt (2 * rh))

/-- The amplification iterations of a group: `⌈1/√p₀⌉`, `p₀ = 9/(128 r̂)`. -/
private noncomputable def covIters (rh : ℕ) : ℕ := ampIterations (9 / (128 * rh))

/-- **The budget of one amplified group trial** (`AmpSetup.amplifiedBudget_le`,
`4m(2S + C)`): preparation `S ≤ prepBudget u_g r̂ (covEta r̂) + 2⌈√(2^{g+1})⌉` (coherent
preparation of a marked group vertex, then a coherent search of its neighbours) and marker
`C ≤ 8`. -/
private noncomputable def covGroupBudget (ug g rh : ℕ) : ℕ :=
  4 * (covIters rh *
    (2 * (prepBudget ug rh (covEta rh) + 2 * ⌈Real.sqrt (2 ^ (g + 1))⌉₊) + 8))

/-- The degree group `g` of `U`: vertices with `2^g ≤ deg < 2^{g+1}`. -/
private noncomputable def covGroup (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (g : ℕ) :
    Finset V :=
  U.filter fun u => 2 ^ g ≤ G.degree u ∧ G.degree u < 2 ^ (g + 1)

/-- The number of degree groups on `n` vertices: `⌊log₂ n⌋ + 1`. -/
private def covGammas (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- **The budget of one base test**, for group sizes `ug g`: per nonempty group, counting with
error `1/(10Γ)` and three amplified trials for the worst estimate `1 ≤ r̂ ≤ min(u_g, 2b/2^g)`
(the count estimate never exceeds the group size). -/
private noncomputable def covBaseBudget (n : ℕ) (ug : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (covGammas n),
    if ug g = 0 then 0 else
      labelCountBudget (ug g) (1 / (10 * covGammas n)) +
        3 * ((Finset.Icc 1 (min (ug g) (2 * b / 2 ^ g))).sup fun rh =>
          covGroupBudget (ug g) g rh)

/-! ## Block-diagonal (controlled) matrices read through a basis split -/

section Ctrl

variable {H S C : Type} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S] [Fintype C]
  [DecidableEq C]

/-- The block-diagonal matrix with block `F c` on the control value `c`, read through
`e : H ≃ S × C`. -/
private def cg_ctrl (e : H ≃ S × C) (F : C → Matrix S S ℂ) : Matrix H H ℂ :=
  (Matrix.blockDiagonal F).submatrix e e

/-- Entries of a controlled matrix. -/
private lemma cg_ctrl_apply (e : H ≃ S × C) (F : C → Matrix S S ℂ) (p q : H) :
    cg_ctrl e F p q = if (e p).2 = (e q).2 then F (e p).2 (e p).1 (e q).1 else 0 := by
  simp [cg_ctrl, Matrix.blockDiagonal_apply]

/-- Controlled matrices multiply blockwise. -/
private lemma cg_ctrl_mul (e : H ≃ S × C) (F F' : C → Matrix S S ℂ) :
    cg_ctrl e F * cg_ctrl e F' = cg_ctrl e (fun c => F c * F' c) := by
  rw [cg_ctrl, cg_ctrl, cg_ctrl, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

/-- The adjoint of a controlled matrix is blockwise. -/
private lemma cg_ctrl_conjTranspose (e : H ≃ S × C) (F : C → Matrix S S ℂ) :
    (cg_ctrl e F)ᴴ = cg_ctrl e (fun c => (F c)ᴴ) := by
  rw [cg_ctrl, cg_ctrl, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

/-- The identity blocks give the identity. -/
private lemma cg_ctrl_one (e : H ≃ S × C) : cg_ctrl e (fun _ => (1 : Matrix S S ℂ)) = 1 := by
  rw [cg_ctrl]
  exact (congrArg (fun M => Matrix.submatrix M e e) Matrix.blockDiagonal_one).trans
    (Matrix.submatrix_one_equiv e)

/-- Unitary blocks give a unitary. -/
private lemma cg_ctrl_mem (e : H ≃ S × C) {F : C → Matrix S S ℂ}
    (hF : ∀ c, F c ∈ Matrix.unitaryGroup S ℂ) : cg_ctrl e F ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cg_ctrl_conjTranspose,
    cg_ctrl_mul]
  have : (fun c => (F c)ᴴ * F c) = fun _ => (1 : Matrix S S ℂ) :=
    funext fun c => conjTranspose_mul_self_of_unitary (hF c)
  rw [this, cg_ctrl_one]

/-- **A controlled matrix acts on each control sector by its block.** -/
private lemma cg_ctrl_mulVec (e : H ≃ S × C) (F : C → Matrix S S ℂ) (φ : H → ℂ) (s : S)
    (c : C) :
    (cg_ctrl e F *ᵥ φ) (e.symm (s, c)) = (F c *ᵥ fun s' => φ (e.symm (s', c))) s := by
  simp only [Matrix.mulVec, dotProduct, cg_ctrl_apply, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Ne.symm hc']
  · simp

/-- A diagonal matrix is controlled, with diagonal blocks. -/
private lemma cg_diag_eq_ctrl (e : H ≃ S × C) (d : H → ℂ) :
    Matrix.diagonal d = cg_ctrl e (fun c => Matrix.diagonal fun s => d (e.symm (s, c))) := by
  ext p q
  rw [cg_ctrl_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have : e p ≠ e q := fun h => hpq (e.injective h)
    simp only [hpq, ↓reduceIte]
    by_cases h2 : (e p).2 = (e q).2
    · have h1 : (e p).1 ≠ (e q).1 := fun h1 => this (Prod.ext h1 h2)
      simp [h2, h1]
    · simp [h2]

end Ctrl

/-! ## Diagonal sign gates and the query sandwich -/

section Sandwich

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Two matrices agreeing on every vector are equal. -/
private lemma cg_mat_ext {H : Type} [Fintype H] [DecidableEq H] {M N : Matrix H H ℂ}
    (h : ∀ ψ : H → ℂ, M *ᵥ ψ = N *ᵥ ψ) : M = N :=
  matrix_ext_of_mulVec_qBasis fun _ => h _

/-- The diagonal sign gate: `−1` where `f` holds, `1` elsewhere. -/
private def cg_sign {H : Type} [Fintype H] [DecidableEq H] (f : H → Bool) : Matrix H H ℂ :=
  Matrix.diagonal fun h => if f h then -1 else 1

/-- A sign gate is unitary. -/
private lemma cg_sign_mem {H : Type} [Fintype H] [DecidableEq H] (f : H → Bool) :
    cg_sign f ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cg_sign,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext h
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The permutation matrix of an involution of the basis. -/
private def cg_perm (π : QBasis V Bool W → QBasis V Bool W) (hπ : Function.Involutive π) :
    Matrix (QBasis V Bool W) (QBasis V Bool W) ℂ :=
  qPerm (Function.Involutive.toPerm π hπ)

/-- The permutation matrix of an involution is unitary. -/
private lemma cg_perm_mem (π : QBasis V Bool W → QBasis V Bool W) (hπ : Function.Involutive π) :
    cg_perm π hπ ∈ Matrix.unitaryGroup (QBasis V Bool W) ℂ :=
  qPerm_mem_unitaryGroup _

/-- The permutation matrix of an involution, on vectors. -/
private lemma cg_perm_mulVec (π : QBasis V Bool W → QBasis V Bool W)
    (hπ : Function.Involutive π) (ψ : QBasis V Bool W → ℂ) (p : QBasis V Bool W) :
    (cg_perm π hπ *ᵥ ψ) p = ψ (π p) := by
  rw [cg_perm, qPerm_mulVec_apply]
  rfl

/-- **The query sandwich**: permute, query, run `R`, query, permute back. Two more queries. -/
private noncomputable def cg_sand (π : QBasis V Bool W → QBasis V Bool W)
    (hπ : Function.Involutive π) (R : QRoutine V Bool W) : QRoutine V Bool W :=
  ((((QRoutine.ofUnitary (cg_perm π hπ) (cg_perm_mem π hπ)).comp QRoutine.query).comp R).comp
    QRoutine.query).comp (QRoutine.ofUnitary (cg_perm π hπ) (cg_perm_mem π hπ))

/-- The sandwich makes two more queries. -/
private lemma cg_sand_len (π : QBasis V Bool W → QBasis V Bool W)
    (hπ : Function.Involutive π) (R : QRoutine V Bool W) :
    (cg_sand π hπ R).len = R.len + 2 := by
  simp only [cg_sand, QRoutine.comp_len, QRoutine.ofUnitary_len, QRoutine.query_len]
  omega

/-- **A sandwiched diagonal is diagonal**, read at the queried state. -/
private lemma cg_sand_run (π : QBasis V Bool W → QBasis V Bool W)
    (hπ : Function.Involutive π) (R : QRoutine V Bool W) (x : V → Bool)
    {d : QBasis V Bool W → ℂ} (hR : R.run x = Matrix.diagonal d) :
    (cg_sand π hπ R).run x = Matrix.diagonal fun p => d (oracleMap x (π p)) := by
  refine cg_mat_ext fun ψ => ?_
  funext p
  simp only [cg_sand, QRoutine.comp_run, QRoutine.query_run, QRoutine.ofUnitary_run,
    ← Matrix.mulVec_mulVec, cg_perm_mulVec, oracleMat_mulVec_apply, hR, Matrix.mulVec_diagonal,
    oracleMap_involutive x _, hπ _]

end Sandwich

/-! ## The workspace of a group trial -/

/-- The workspace: label `u`, clock, neighbour `v`, dilution bit, answer scratch. -/
private abbrev cg_W (V : Type) (L : ℕ) : Type := Option V × Fin L × Option V × Bool × Option Bool

/-- The search register: neighbour slot and dilution bit. -/
private abbrev cg_Sys (V : Type) : Type := Option V × Bool

/-- The control registers: clock, query index, answer, label, answer scratch. -/
private abbrev cg_Ctl (V : Type) (L : ℕ) : Type :=
  Fin L × Option V × Option Bool × Option V × Option Bool

/-- The environment of the label preparation: clock, neighbour, bit, answer scratch. -/
private abbrev cg_D (V : Type) (L : ℕ) : Type := Fin L × Option V × Bool × Option Bool

/-- The split into the search register and the controls. -/
private def cg_eS (V : Type) (L : ℕ) : QBasis V Bool (cg_W V L) ≃ cg_Sys V × cg_Ctl V L where
  toFun p := ((p.2.2.2.2.1, p.2.2.2.2.2.1), (p.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.2.2.2))
  invFun q := (q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.1, q.1.1, q.1.2, q.2.2.2.2.2)
  left_inv := by rintro ⟨k, t, u, c, v, b, a⟩; rfl
  right_inv := by rintro ⟨⟨v, b⟩, ⟨c, k, t, u, a⟩⟩; rfl

/-- The split into the label register (with the query registers) and the rest. -/
private def cg_eK (V : Type) (L : ℕ) :
    QBasis V Bool (cg_W V L) ≃ QBasis V Bool (Option V) × cg_D V L where
  toFun p := ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  invFun q := (q.1.1, q.1.2.1, q.1.2.2, q.2)
  left_inv := by rintro ⟨k, t, u, r⟩; rfl
  right_inv := by rintro ⟨⟨k, t, u⟩, r⟩; rfl

/-- The label split is oracle-compatible. -/
private lemma cg_eK_compat (L : ℕ) : OracleCompat (cg_eK V L) := by
  rintro a ⟨_ | i, t, u, r⟩ <;> rfl

/-- Swap the query index and the label. -/
private def cg_πu (L : ℕ) (p : QBasis V Bool (cg_W V L)) : QBasis V Bool (cg_W V L) :=
  (p.2.2.1, p.2.1, p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2)

/-- Swap the query index and the neighbour. -/
private def cg_πv (L : ℕ) (p : QBasis V Bool (cg_W V L)) : QBasis V Bool (cg_W V L) :=
  (p.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2)

/-- Swap the query index with the neighbour and the answer with the answer scratch. -/
private def cg_τ (L : ℕ) (p : QBasis V Bool (cg_W V L)) : QBasis V Bool (cg_W V L) :=
  (p.2.2.2.2.1, p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.2.2.2.2.1, p.2.1)

/-- `cg_πu` is an involution. -/
private lemma cg_πu_inv (L : ℕ) : Function.Involutive (cg_πu (V := V) L) := fun _ => rfl

/-- `cg_πv` is an involution. -/
private lemma cg_πv_inv (L : ℕ) : Function.Involutive (cg_πv (V := V) L) := fun _ => rfl

/-- `cg_τ` is an involution. -/
private lemma cg_τ_inv (L : ℕ) : Function.Involutive (cg_τ (V := V) L) := fun _ => rfl

/-- The good outcomes: a marked edge `(u, v)` with the dilution bit set. -/
private def cg_ok (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    Option V × Option V × Bool → Bool
  | (some u, some v, true) => decide (G.Adj u v) && x u && x v
  | _ => false

/-- The phase of the final marker, read after the four queries. -/
private def cg_phF (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    QBasis V Bool (cg_W V L) → Bool
  | (some v, some true, _, _, some u, true, some true) => decide (G.Adj u v)
  | _ => false

/-- The phase of the `n`-th search marker, read after its query. -/
private def cg_phS (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) :
    QBasis V Bool (cg_W V L) → Bool
  | (some v, some true, some u, c, _, true, _) => decide (n < c.val) && decide (G.Adj u v)
  | _ => false

/-- **The final marker**: label into the index, query, move the answer to the scratch and the
neighbour into the index, query, phase, and undo. Four queries. -/
private noncomputable def cg_markR (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    QRoutine V Bool (cg_W V L) :=
  cg_sand (cg_πu L) (cg_πu_inv L) (cg_sand (cg_τ L) (cg_τ_inv L)
    (QRoutine.ofUnitary (cg_sign (cg_phF G L)) (cg_sign_mem _)))

/-- The final marker makes four queries. -/
private lemma cg_markR_len (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    (cg_markR G L).len = 4 := by
  rw [cg_markR, cg_sand_len, cg_sand_len, QRoutine.ofUnitary_len]

/-- The final marker is diagonal. -/
private lemma cg_markR_run (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool) :
    (cg_markR G L).run x = cg_sign fun p =>
      cg_phF G L (oracleMap x (cg_τ L (oracleMap x (cg_πu L p)))) := by
  have h0 : (QRoutine.ofUnitary (cg_sign (cg_phF G L)) (cg_sign_mem _)).run x
      = Matrix.diagonal fun q => if cg_phF G L q then -1 else 1 := rfl
  rw [cg_markR, cg_sand_run _ _ _ x (cg_sand_run _ _ _ x h0)]
  rfl

/-- On clean basis states the final marker phases exactly the good outcomes. -/
private lemma cg_phF_clean (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool)
    (u : Option V) (c : Fin L) (v : Option V) (b : Bool) :
    cg_phF G L (oracleMap x (cg_τ L (oracleMap x (cg_πu L (none, none, u, c, v, b, none)))))
      = cg_ok G x (u, v, b) := by
  rcases u with _ | u <;> rcases v with _ | v <;> cases b <;>
    simp [cg_phF, cg_ok, cg_τ, cg_πu]
  cases x u <;> cases x v <;> simp


/-- **The `n`-th search marker**: neighbour into the index, query, phase on a marked
neighbour with the bit set and the clock above `n`, query, back. Two queries. -/
private noncomputable def cg_smarkR (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) :
    QRoutine V Bool (cg_W V L) :=
  cg_sand (cg_πv L) (cg_πv_inv L) (QRoutine.ofUnitary (cg_sign (cg_phS G L n)) (cg_sign_mem _))

/-- A search marker makes two queries. -/
private lemma cg_smarkR_len (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) :
    (cg_smarkR G L n).len = 2 := by
  rw [cg_smarkR, cg_sand_len, QRoutine.ofUnitary_len]

/-- A search marker is diagonal. -/
private lemma cg_smarkR_run (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) (x : V → Bool) :
    (cg_smarkR G L n).run x = cg_sign fun p => cg_phS G L n (oracleMap x (cg_πv L p)) := by
  have h0 : (QRoutine.ofUnitary (cg_sign (cg_phS G L n)) (cg_sign_mem _)).run x
      = Matrix.diagonal fun q => if cg_phS G L n q then -1 else 1 := rfl
  rw [cg_smarkR, cg_sand_run _ _ _ x h0]
  rfl

/-! ## The search register -/

/-- The uniform superposition over the neighbours of `u`, times `|+⟩` on the bit. -/
private noncomputable def cg_s (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    cg_Sys V → ℂ := fun s =>
  match s.1 with
  | some v => if G.Adj u v then ((1 / Real.sqrt (2 * G.degree u) : ℝ) : ℂ) else 0
  | none => 0

/-- The blank search register. -/
private def cg_δ : cg_Sys V → ℂ := qBasis (none, false)

/-- `(|blank⟩ + s_u)/√2`, whose reflection maps `|blank⟩` to `s_u`. -/
private noncomputable def cg_w (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    cg_Sys V → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (cg_δ + cg_s G u)

/-- The inner product with a basis vector reads a coordinate. -/
private lemma cg_qInner_qBasis {H : Type} [Fintype H] [DecidableEq H] (h : H) (φ : H → ℂ) :
    qInner (qBasis h) φ = φ h := by
  rw [qInner_def, Finset.sum_eq_single h]
  · simp
  · intro q _ hq
    simp [qBasis_apply, hq]
  · simp

/-- `s_u` is a unit vector when `u` has a neighbour. -/
private lemma cg_isQState_s (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (hu : 0 < G.degree u) : IsQState (cg_s G u) := by
  have hd : (0 : ℝ) < G.degree u := by exact_mod_cast hu
  have hcard : (univ.filter fun v => G.Adj u v).card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rw [IsQState, qNormSq_def, Fintype.sum_prod_type, Fintype.sum_option]
  have h0 : ∀ b, cg_s G u (none, b) = 0 := fun _ => rfl
  have h1 : ∀ v b, Complex.normSq (cg_s G u (some v, b))
      = if G.Adj u v then 1 / (2 * (G.degree u : ℝ)) else 0 := by
    intro v b
    change Complex.normSq (if G.Adj u v then _ else 0) = _
    split_ifs
    · rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    · simp
  simp only [h0, h1, map_zero, Finset.sum_const_zero, zero_add, Fintype.sum_bool, ← two_mul]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard,
    nsmul_eq_mul]
  field_simp

/-- `|blank⟩` is orthogonal to `s_u`. -/
private lemma cg_qInner_δ_s (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    qInner cg_δ (cg_s G u) = 0 := by
  rw [cg_δ, cg_qInner_qBasis]
  rfl

/-- `(1/√2)² = 1/2`. -/
private lemma cg_half : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- `(|blank⟩ + s_u)/√2` is a unit vector. -/
private lemma cg_isQState_w (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (hu : 0 < G.degree u) : IsQState (cg_w G u) := by
  rw [IsQState, cg_w, qNormSq_smul, qNormSq_add, cg_δ, qNormSq_qBasis, ← cg_δ,
    cg_isQState_s G hu, cg_qInner_δ_s, Complex.normSq_ofReal, Complex.zero_re,
    div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The reflection about `(|blank⟩ + s_u)/√2` maps `|blank⟩` to `s_u`. -/
private lemma cg_w_refl (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    stateRefl (cg_w G u) *ᵥ cg_δ = cg_s G u := by
  rw [stateRefl_mulVec, cg_w, qInner_smul_left, qInner_add_left, cg_δ, qInner_self,
    qNormSq_qBasis, ← cg_δ, ← qInner_conj, cg_qInner_δ_s, star_zero, add_zero, smul_smul]
  have hc : 2 * (star ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one, mul_one, mul_assoc, cg_half]
    norm_num
  rw [hc, one_smul]
  abel

/-! ## The search routine -/

/-- The preparation block: on a label `u` with a neighbour, `|blank⟩ ↦ s_u`. -/
private noncomputable def cg_FB (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    cg_Ctl V L → Matrix (cg_Sys V) (cg_Sys V) ℂ := fun c =>
  match c.2.2.2.1 with
  | some u => if 0 < G.degree u then stateRefl (cg_w G u) else 1
  | none => 1

/-- The diffusion block of iteration `n`: the reflection about `s_u` on clock values `> n`. -/
private noncomputable def cg_FD (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) :
    cg_Ctl V L → Matrix (cg_Sys V) (cg_Sys V) ℂ := fun c =>
  match c.2.2.2.1 with
  | some u => if 0 < G.degree u ∧ n < c.1.val then stateRefl (cg_s G u) else 1
  | none => 1

/-- The preparation blocks are unitary. -/
private lemma cg_FB_mem (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (c : cg_Ctl V L) :
    cg_FB G L c ∈ Matrix.unitaryGroup (cg_Sys V) ℂ := by
  obtain ⟨cl, k, t, _ | u, a⟩ := c
  · exact one_mem_qUnitary
  · change (if 0 < G.degree u then stateRefl (cg_w G u) else 1) ∈ _
    split_ifs with h
    · exact stateRefl_mem_unitaryGroup (cg_isQState_w G h)
    · exact one_mem_qUnitary

/-- The diffusion blocks are unitary. -/
private lemma cg_FD_mem (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) (c : cg_Ctl V L) :
    cg_FD G L n c ∈ Matrix.unitaryGroup (cg_Sys V) ℂ := by
  obtain ⟨cl, k, t, _ | u, a⟩ := c
  · exact one_mem_qUnitary
  · change (if 0 < G.degree u ∧ n < cl.val then stateRefl (cg_s G u) else 1) ∈ _
    split_ifs with h
    · exact stateRefl_mem_unitaryGroup (cg_isQState_s G h.1)
    · exact one_mem_qUnitary

/-- **The coherent neighbour search** after `n` iterations: the preparation block, then `n`
clock-controlled Grover iterations (marker, then diffusion). -/
private noncomputable def cg_searchR (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    ℕ → QRoutine V Bool (cg_W V L)
  | 0 => QRoutine.ofUnitary (cg_ctrl (cg_eS V L) (cg_FB G L)) (cg_ctrl_mem _ (cg_FB_mem G L))
  | n + 1 => ((cg_searchR G L n).comp (cg_smarkR G L n)).comp
      (QRoutine.ofUnitary (cg_ctrl (cg_eS V L) (cg_FD G L n)) (cg_ctrl_mem _ (cg_FD_mem G L n)))

/-- The search makes two queries per iteration. -/
private lemma cg_searchR_len (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) :
    (cg_searchR G L n).len = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [cg_searchR, QRoutine.comp_len, QRoutine.comp_len, ih, cg_smarkR_len,
        QRoutine.ofUnitary_len]
      ring

/-- The diagonal block of the `n`-th search marker on the control `c`. -/
private noncomputable def cg_dS (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool)
    (n : ℕ) (c : cg_Ctl V L) : Matrix (cg_Sys V) (cg_Sys V) ℂ :=
  Matrix.diagonal fun s =>
    if cg_phS G L n (oracleMap x (cg_πv L ((cg_eS V L).symm (s, c)))) then -1 else 1

/-- The blocks of the search after `n` iterations. -/
private noncomputable def cg_Tb (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool) :
    ℕ → cg_Ctl V L → Matrix (cg_Sys V) (cg_Sys V) ℂ
  | 0 => cg_FB G L
  | n + 1 => fun c => cg_FD G L n c * (cg_dS G L x n c * cg_Tb G L x n c)

/-- **The search is controlled**, with blocks `cg_Tb`. -/
private lemma cg_searchR_run (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool)
    (n : ℕ) : (cg_searchR G L n).run x = cg_ctrl (cg_eS V L) (cg_Tb G L x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [cg_searchR, QRoutine.comp_run, QRoutine.comp_run, QRoutine.ofUnitary_run,
        cg_smarkR_run, ih, cg_sign, cg_diag_eq_ctrl (cg_eS V L), cg_ctrl_mul, cg_ctrl_mul]
      rfl

/-! ## The amplification setup -/

/-- The environment state: uniform clock, blank neighbour, bit `0`, blank scratch. -/
private noncomputable def cg_ξ (V : Type) [DecidableEq V] (L : ℕ) : cg_D V L → ℂ := fun r =>
  if r.2 = (none, false, none) then ((1 / Real.sqrt L : ℝ) : ℂ) else 0

/-- The environment state is a unit vector. -/
private lemma cg_isQState_ξ {L : ℕ} (hL : 0 < L) : IsQState (cg_ξ V L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [IsQState, qNormSq_def, Fintype.sum_prod_type]
  have h : ∀ c : Fin L, ∑ r : Option V × Bool × Option Bool, Complex.normSq (cg_ξ V L (c, r))
      = 1 / L := by
    intro c
    rw [Finset.sum_eq_single (none, false, none)]
    · simp only [cg_ξ, ↓reduceIte, Complex.normSq_ofReal]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hL'.le]
    · intro r _ hr
      simp [cg_ξ, hr]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The initial vector: blank label and query registers, environment `ξ`. -/
private noncomputable def cg_init (V : Type) [Fintype V] [DecidableEq V] (L : ℕ) :
    QBasis V Bool (cg_W V L) → ℂ :=
  splitVec (cg_eK V L) (qBasis blankLabel) (cg_ξ V L)

/-- The initial vector is a unit vector. -/
private lemma cg_isQState_init {L : ℕ} (hL : 0 < L) : IsQState (cg_init V L) := by
  rw [IsQState, cg_init, qNormSq_splitVec, qNormSq_qBasis, cg_isQState_ξ hL, one_mul]

/-- The readout: label, neighbour, bit. -/
private def cg_rd (L : ℕ) (p : QBasis V Bool (cg_W V L)) : Option V × Option V × Bool :=
  (p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1)

/-- **The preparation**: the lifted label preparation, then the neighbour search. -/
private noncomputable def cg_prep (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ)
    (R : QRoutine V Bool (Option V)) : QRoutine V Bool (cg_W V L) :=
  (R.kronLift (cg_eK V L)).comp (cg_searchR G L (L - 1))

/-- **The amplification setup of a group trial.** -/
private noncomputable def cg_setup (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (R : QRoutine V Bool (Option V)) : AmpSetup V Bool (cg_W V L) (Option V × Option V × Bool) where
  prep := cg_prep G L R
  init := cg_init V L
  init_isQState := cg_isQState_init hL
  mark := cg_markR G L
  readout := cg_rd L

/-- The valid outputs: marked edges with the bit set. -/
private abbrev cg_Good (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (o : Option V × Option V × Bool) : Prop :=
  cg_ok G x o = true

/-- **The prepared state**: the search blocks applied to the lifted label state. -/
private lemma cg_prepared (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (R : QRoutine V Bool (Option V)) (x : V → Bool) :
    (cg_setup G hL R).prepared x = cg_ctrl (cg_eS V L) (cg_Tb G L x (L - 1)) *ᵥ
      splitVec (cg_eK V L) (R.run x *ᵥ qBasis blankLabel) (cg_ξ V L) := by
  have hrun : (R.kronLift (cg_eK V L)).run x *ᵥ cg_init V L
      = splitVec (cg_eK V L) (R.run x *ᵥ qBasis blankLabel) (cg_ξ V L) :=
    QRoutine.kronLift_runUpto_splitVec (cg_eK_compat L) R x R.len _ _
  rw [AmpSetup.prepared]
  change (cg_prep G L R).run x *ᵥ cg_init V L = _
  rw [cg_prep, QRoutine.comp_run, cg_searchR_run, ← Matrix.mulVec_mulVec, hrun]

/-- Clean basis states: blank query registers and blank answer scratch. -/
private def cg_clean (L : ℕ) (p : QBasis V Bool (cg_W V L)) : Prop :=
  p.1 = none ∧ p.2.1 = none ∧ p.2.2.2.2.2.2 = none

/-- **The prepared state lives on clean basis states.** -/
private lemma cg_prepared_clean (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (R : QRoutine V Bool (Option V))
    (hR : ∀ x : V → Bool,
      R.run x * flagProj labelQueryBlank = flagProj labelQueryBlank * R.run x)
    (x : V → Bool) (p : QBasis V Bool (cg_W V L)) (hp : ¬ cg_clean L p) :
    (cg_setup G hL R).prepared x p = 0 := by
  set χ := R.run x *ᵥ qBasis blankLabel with hχdef
  have hb : flagProj labelQueryBlank *ᵥ qBasis (blankLabel (ι := V)) = qBasis blankLabel := by
    funext q
    rw [flagProj_mulVec, goodPart_apply]
    by_cases h : q = blankLabel
    · subst h; simp [labelQueryBlank, blankLabel]
    · simp [h]
  have hχ : ∀ q : QBasis V Bool (Option V), ¬ (q.1 = none ∧ q.2.1 = none) → χ q = 0 := by
    intro q hq
    have h1 : χ = flagProj labelQueryBlank *ᵥ χ := by
      rw [hχdef, Matrix.mulVec_mulVec, ← hR, ← Matrix.mulVec_mulVec, hb]
    rw [h1, flagProj_mulVec, goodPart_apply]
    simp [labelQueryBlank, hq]
  rw [cg_prepared, ← (cg_eS V L).symm_apply_apply p, cg_ctrl_mulVec]
  have h0 : (fun s' => splitVec (cg_eK V L) χ (cg_ξ V L)
      ((cg_eS V L).symm (s', ((cg_eS V L) p).2))) = 0 := by
    funext s'
    obtain ⟨k, t, u, c, v, b, a⟩ := p
    simp only [cg_clean, not_and_or] at hp
    simp only [splitVec_apply, Pi.zero_apply]
    rcases hp with hp | hp | hp
    · rw [hχ _ (by simp [cg_eS, cg_eK, hp]), zero_mul]
    · rw [hχ _ (by simp [cg_eS, cg_eK, hp]), zero_mul]
    · have : cg_ξ V L ((cg_eK V L) ((cg_eS V L).symm (s', ((cg_eS V L)
          (k, t, u, c, v, b, a)).2))).2 = 0 := by
        simp [cg_ξ, cg_eS, cg_eK, hp]
      rw [this, mul_zero]
  rw [h0, Matrix.mulVec_zero]
  rfl

/-- **The marker marks the prepared states** (exactly, on their clean support). -/
private lemma cg_marks (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (R : QRoutine V Bool (Option V))
    (hR : ∀ x : V → Bool,
      R.run x * flagProj labelQueryBlank = flagProj labelQueryBlank * R.run x) :
    (cg_setup G hL R).Marks (id : (V → Bool) → V → Bool) (cg_Good G) := by
  intro x
  have hM : (cg_setup G hL R).mark.run (id x) = (cg_markR G L).run x := rfl
  have hrd : (cg_setup G hL R).readout = cg_rd L := rfl
  have key : ∀ p, (cg_setup G hL R).prepared x p ≠ 0 →
      cg_phF G L (oracleMap x (cg_τ L (oracleMap x (cg_πu L p))))
        = cg_ok G x (cg_rd L p) := by
    intro p hp
    by_cases hc : cg_clean L p
    · obtain ⟨k, t, u, c, v, b, a⟩ := p
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact cg_phF_clean G L x u c v b
    · exact absurd (cg_prepared_clean G hL R hR x p hc) hp
  constructor
  · funext p
    rw [hM, cg_markR_run, cg_sign, Matrix.mulVec_diagonal, Pi.neg_apply, goodPart_apply]
    by_cases hp : (cg_setup G hL R).prepared x p = 0
    · simp [hp]
    · rw [key p hp, hrd]
      by_cases hg : cg_ok G x (cg_rd L p) = true <;> simp [hg, cg_Good]
  · funext p
    rw [hM, cg_markR_run, cg_sign, Matrix.mulVec_diagonal, badPart_apply]
    by_cases hp : (cg_setup G hL R).prepared x p = 0
    · simp [hp]
    · rw [key p hp, hrd]
      by_cases hg : cg_ok G x (cg_rd L p) = true <;> simp [hg, cg_Good]

/-! ## The search on one label -/

/-- The phase oracle of label `u` on the search register: `−1` on good outcomes. -/
private def cg_Sm (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (u : V) :
    Matrix (cg_Sys V) (cg_Sys V) ℂ :=
  cg_sign fun s => cg_ok G x (some u, s.1, s.2)

/-- The Grover iterate of label `u`. -/
private noncomputable def cg_grov (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (u : V) : Matrix (cg_Sys V) (cg_Sys V) ℂ :=
  stateRefl (cg_s G u) * cg_Sm G x u

/-- The preparation block on a clean control of label `u`. -/
private lemma cg_FB_star (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) {u : V}
    (hu : 0 < G.degree u) (m : Fin L) :
    cg_FB G L (m, none, none, some u, none) = stateRefl (cg_w G u) := by
  simp [cg_FB, hu]

/-- The diffusion block on a clean control of label `u`. -/
private lemma cg_FD_star (G : SimpleGraph V) [DecidableRel G.Adj] (L n : ℕ) {u : V}
    (hu : 0 < G.degree u) (m : Fin L) :
    cg_FD G L n (m, none, none, some u, none)
      = if n < m.val then stateRefl (cg_s G u) else 1 := by
  simp [cg_FD, hu]

/-- The search-marker block on a clean control of a marked label `u`. -/
private lemma cg_dS_star (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool)
    (n : ℕ) {u : V} (hxu : x u = true) (m : Fin L) :
    cg_dS G L x n (m, none, none, some u, none) = if n < m.val then cg_Sm G x u else 1 := by
  have key : ∀ s : cg_Sys V,
      cg_phS G L n (oracleMap x (cg_πv L ((cg_eS V L).symm (s, (m, none, none, some u, none)))))
        = (decide (n < m.val) && cg_ok G x (some u, s.1, s.2)) := by
    rintro ⟨_ | v, b⟩
    · simp [cg_phS, cg_πv, cg_eS, cg_ok]
    · cases b
      · simp [cg_phS, cg_πv, cg_eS, cg_ok]
      · cases hv : x v <;> simp [cg_phS, cg_πv, cg_eS, cg_ok, hv, hxu, Bool.and_comm]
  rw [cg_dS]
  split_ifs with h
  · rw [cg_Sm, cg_sign]
    congr 1
    funext s
    rw [key, decide_eq_true h, Bool.true_and]
  · rw [← Matrix.diagonal_one]
    congr 1
    funext s
    rw [key, decide_eq_false h, Bool.false_and]
    rfl

/-- **On a clean control of a marked label `u` with clock `m`, the search runs `m` Grover
iterations on `s_u`.** -/
private lemma cg_Tb_star (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (x : V → Bool)
    {u : V} (hu : 0 < G.degree u) (hxu : x u = true) (m : Fin L) (n : ℕ) :
    cg_Tb G L x n (m, none, none, some u, none) *ᵥ cg_δ
      = cg_grov G x u ^ min n m.val *ᵥ cg_s G u := by
  induction n with
  | zero =>
      simp only [cg_Tb]
      rw [cg_FB_star G L hu, cg_w_refl, Nat.zero_min, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
      simp only [cg_Tb]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, cg_FD_star G L n hu,
        cg_dS_star G L x n hxu]
      split_ifs with h
      · rw [show min (n + 1) m.val = min n m.val + 1 by omega, pow_succ', Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, cg_grov, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      · rw [show min (n + 1) m.val = min n m.val by omega, Matrix.one_mulVec,
          Matrix.one_mulVec]

/-- The small readout of label `u`. -/
private def cg_rdS (u : V) (s : cg_Sys V) : Option V × Option V × Bool := (some u, s.1, s.2)

/-- The small phase oracle negates the good part. -/
private lemma cg_Sm_good (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (u : V)
    (φ : cg_Sys V → ℂ) :
    cg_Sm G x u *ᵥ goodPart (cg_rdS u) (cg_Good G x) φ = -goodPart (cg_rdS u) (cg_Good G x) φ := by
  funext s
  obtain ⟨vs, b⟩ := s
  rw [cg_Sm, cg_sign, Matrix.mulVec_diagonal, Pi.neg_apply, goodPart_apply]
  by_cases h : cg_ok G x (some u, vs, b) = true <;> simp [h, cg_rdS, cg_Good]

/-- The small phase oracle fixes the bad part. -/
private lemma cg_Sm_bad (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (u : V)
    (φ : cg_Sys V → ℂ) :
    cg_Sm G x u *ᵥ badPart (cg_rdS u) (cg_Good G x) φ = badPart (cg_rdS u) (cg_Good G x) φ := by
  funext s
  obtain ⟨vs, b⟩ := s
  rw [cg_Sm, cg_sign, Matrix.mulVec_diagonal, badPart_apply]
  by_cases h : cg_ok G x (some u, vs, b) = true <;> simp [h, cg_rdS, cg_Good]

/-- **The good mass after `j` Grover iterations** is `sin²((2j+1)θ)`, `sin² θ = ‖good part‖²`. -/
private lemma cg_grov_good (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) {u : V}
    (hu : 0 < G.degree u) (j : ℕ) :
    qNormSq (goodPart (cg_rdS u) (cg_Good G x) (cg_grov G x u ^ j *ᵥ cg_s G u))
      = Real.sin ((2 * j + 1) *
          groverAngle (qNormSq (goodPart (cg_rdS u) (cg_Good G x) (cg_s G u)))) ^ 2 := by
  have hsplit := groverSplit_parts (cg_rdS u) (cg_Good G x) (cg_isQState_s G hu)
  have h := hsplit.grover_pow_mulVec (cg_Sm_good G x u _) (cg_Sm_bad G x u _) j
  rw [← cg_grov] at h
  rw [h, goodPart_add, goodPart_smul, goodPart_smul, goodPart_goodPart, goodPart_badPart,
    smul_zero, add_zero, qNormSq_smul, Complex.normSq_ofReal, ← mul_ampA_sq
    (qNormSq_nonneg _) hsplit.qNormSq_good_le_one]
  ring

/-- The good mass of `s_u` for a marked label: `k/(2 deg u)`, `k` the marked neighbours. -/
private lemma cg_good_s (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) {u : V}
    (hu : 0 < G.degree u) (hxu : x u = true) :
    qNormSq (goodPart (cg_rdS u) (cg_Good G x) (cg_s G u))
      = ((univ.filter fun v => G.Adj u v ∧ x v = true).card / (G.degree u : ℝ)) / 2 := by
  have hd : (0 : ℝ) < G.degree u := by exact_mod_cast hu
  rw [qNormSq_def, Fintype.sum_prod_type, Fintype.sum_option]
  have h0 : ∀ b, Complex.normSq (goodPart (cg_rdS u) (cg_Good G x) (cg_s G u) (none, b)) = 0 := by
    intro b
    rw [goodPart_apply]
    simp [cg_rdS, cg_ok, cg_Good]
  have h1 : ∀ v, ∑ b, Complex.normSq (goodPart (cg_rdS u) (cg_Good G x) (cg_s G u) (some v, b))
      = if G.Adj u v ∧ x v = true then 1 / (2 * (G.degree u : ℝ)) else 0 := by
    intro v
    rw [Fintype.sum_bool, goodPart_apply, goodPart_apply]
    by_cases ha : G.Adj u v
    · by_cases hv : x v = true
      · simp only [cg_rdS, cg_Good, cg_ok, ha, hv, hxu, decide_true, Bool.and_self,
          ↓reduceIte, and_self]
        change Complex.normSq (if G.Adj u v then _ else 0) + _ = _
        simp only [ha, ↓reduceIte, Complex.normSq_ofReal]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
        simp
      · simp [cg_rdS, cg_ok, cg_Good, ha, hv]
    · simp [cg_rdS, cg_ok, cg_Good, ha]
  simp only [h0, Finset.sum_const_zero, zero_add, h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-! ## The ideal success probability -/

/-- On the clean control of a marked label, the ideal lifted label state is a multiple of the
blank search register. -/
private lemma cg_col (L : ℕ) (Ug : Finset V) (x : V → Bool) {u : V}
    (hum : u ∈ markedIn Ug x) (m : Fin L) :
    (fun s' => splitVec (cg_eK V L) (labelVec (markedLabelState Ug x)) (cg_ξ V L)
      ((cg_eS V L).symm (s', (m, none, none, some u, none))))
      = (((1 / Real.sqrt (markedIn Ug x).card : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ)) • cg_δ := by
  funext s'
  obtain ⟨vs, b⟩ := s'
  change labelVec (markedLabelState Ug x) (none, none, some u) * cg_ξ V L (m, vs, b, none) = _
  have hl : labelVec (markedLabelState Ug x) (none, none, some u)
      = ((1 / Real.sqrt (markedIn Ug x).card : ℝ) : ℂ) := by
    simp [labelVec, markedLabelState, hum]
  rw [hl]
  rcases vs with _ | v <;> cases b <;> simp [cg_ξ, cg_δ]

/-- **The ideal good mass**: the label `u` contributes its averaged search success. -/
private lemma cg_ideal_good (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (Ug : Finset V) (x : V → Bool) {u : V} (hum : u ∈ markedIn Ug x) (hu : 0 < G.degree u) :
    1 / ((markedIn Ug x).card * L : ℝ) * ∑ m : Fin L,
        qNormSq (goodPart (cg_rdS u) (cg_Good G x) (cg_grov G x u ^ m.val *ᵥ cg_s G u))
      ≤ qNormSq (goodPart (cg_rd L) (cg_Good G x) (cg_ctrl (cg_eS V L) (cg_Tb G L x (L - 1)) *ᵥ
          splitVec (cg_eK V L) (labelVec (markedLabelState Ug x)) (cg_ξ V L))) := by
  have hxu : x u = true := (Finset.mem_filter.mp hum).2
  set Ψ := cg_ctrl (cg_eS V L) (cg_Tb G L x (L - 1)) *ᵥ
    splitVec (cg_eK V L) (labelVec (markedLabelState Ug x)) (cg_ξ V L) with hΨ
  set κ : ℂ := ((1 / Real.sqrt (markedIn Ug x).card : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ)
    with hκ
  have hκn : Complex.normSq κ = 1 / ((markedIn Ug x).card * L : ℝ) := by
    have hr : (0 : ℝ) ≤ (markedIn Ug x).card := Nat.cast_nonneg _
    have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    rw [hκ, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      div_mul_div_comm, one_mul, Real.mul_self_sqrt hr, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt hL', div_mul_div_comm, one_mul]
  have hcol : ∀ (m : Fin L) (s : cg_Sys V),
      Ψ ((cg_eS V L).symm (s, (m, none, none, some u, none)))
        = κ * (cg_grov G x u ^ m.val *ᵥ cg_s G u) s := by
    intro m s
    rw [hΨ, cg_ctrl_mulVec, cg_col L Ug x hum m, Matrix.mulVec_smul,
      cg_Tb_star G L x hu hxu m, show min (L - 1) m.val = m.val by omega]
    rfl
  rw [qNormSq_goodPart, goodProb_eq_sum_ite, ← Equiv.sum_comp (cg_eS V L).symm,
    Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ s : cg_Sys V,
    if cg_Good G x (cg_rd L ((cg_eS V L).symm (s, (m, r)))) then
      Complex.normSq (Ψ ((cg_eS V L).symm (s, (m, r)))) else 0)
    (fun r _ => Finset.sum_nonneg fun s _ => by split_ifs <;> simp [Complex.normSq_nonneg])
    (Finset.mem_univ (none, none, some u, none)))
  apply le_of_eq
  rw [qNormSq_goodPart, goodProb_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨vs, b⟩ := s
  change _ = if cg_Good G x (cg_rdS u (vs, b)) then _ else _
  rw [hcol, Complex.normSq_mul, hκn]
  split_ifs <;> simp

/-- **The averaged search success is at least `1/4`** (clock-randomized Grover,
`quarter_le_sum_sin_sq`), when `u` has a marked neighbour and `deg u ≤ L²`. -/
private lemma cg_avg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) {u : V}
    (hu : 0 < G.degree u) (hxu : x u = true) (hnb : ∃ v, G.Adj u v ∧ x v = true) {L : ℕ}
    (hL : 0 < L) (hdL : (G.degree u : ℝ) ≤ (L : ℝ) ^ 2) :
    (L : ℝ) / 4 ≤ ∑ m : Fin L,
      qNormSq (goodPart (cg_rdS u) (cg_Good G x) (cg_grov G x u ^ m.val *ᵥ cg_s G u)) := by
  simp only [cg_grov_good G x hu, cg_good_s G x hu hxu]
  set k := (univ.filter fun v => G.Adj u v ∧ x v = true).card with hk
  obtain ⟨v, hv1, hv2⟩ := hnb
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩⟩
  have hkd : k ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact Finset.card_le_card fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
  have hd : (0 : ℝ) < G.degree u := by exact_mod_cast hu
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp₀ : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hpp : 1 / (L : ℝ) ^ 2 ≤ k / (G.degree u : ℝ) :=
    (one_div_le_one_div_of_le hd hdL).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hk1) hd.le)
  have hp1 : (k : ℝ) / G.degree u ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast hkd)
  have hm : 1 ≤ (L : ℝ) * Real.sqrt (1 / (L : ℝ) ^ 2) := by
    rw [show (1 : ℝ) / L ^ 2 = (1 / L) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
    rfl
  have h := quarter_le_sum_sin_sq hp₀ hpp hp1 hm
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => Real.sin ((2 * (j : ℝ) + 1) * groverAngle (k / (G.degree u : ℝ) / 2)) ^ 2) L] at h
  exact h

/-- `covEta r̂² = 1/(128 r̂)`. -/
private lemma cg_eta_sq {rh : ℕ} (hr : 0 < rh) : covEta rh ^ 2 = 1 / (128 * rh) := by
  have h : (0 : ℝ) ≤ 2 * rh := by positivity
  rw [covEta, div_pow, mul_pow, Real.sq_sqrt h]
  ring

/-- **The success probability of the prepared state**: at least `9/(128 r̂)` under the promise,
when some marked label of the group has a marked neighbour. -/
private lemma cg_succ (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 0 < L)
    (R : QRoutine V Bool (Option V)) (Ug : Finset V) (x : V → Bool) {rh : ℕ} (hr : 0 < rh)
    {c : ℂ} (hc : ‖c‖ = 1)
    (hclose : qNorm (R.run x *ᵥ qBasis blankLabel - c • labelVec (markedLabelState Ug x))
      ≤ covEta rh)
    {u : V} (hum : u ∈ markedIn Ug x) (hu : 0 < G.degree u) (hnb : ∃ v, G.Adj u v ∧ x v = true)
    (hdL : (G.degree u : ℝ) ≤ (L : ℝ) ^ 2) (hr2 : (markedIn Ug x).card ≤ 2 * rh) :
    9 / (128 * rh) ≤ (cg_setup G hL R).succProb id (cg_Good G) x := by
  have hxu : x u = true := (Finset.mem_filter.mp hum).2
  set T := cg_ctrl (cg_eS V L) (cg_Tb G L x (L - 1)) with hTdef
  set Φ := splitVec (cg_eK V L) (labelVec (markedLabelState Ug x)) (cg_ξ V L) with hΦ
  set φ₁ := splitVec (cg_eK V L) (R.run x *ᵥ qBasis blankLabel) (cg_ξ V L) with hφ₁
  set η := covEta rh with hη
  have hη0 : 0 ≤ η := by rw [hη, covEta]; positivity
  have hT : T ∈ Matrix.unitaryGroup (QBasis V Bool (cg_W V L)) ℂ := by
    rw [hTdef, ← cg_searchR_run]
    exact QRoutine.run_mem_unitaryGroup _ x
  -- the lifted preparation is within `η` of the ideal state
  have hφ : qNorm (φ₁ - c • Φ) ≤ η := by
    have h := QRoutine.run_close_kronLift (cg_eK_compat L) R x (qBasis blankLabel)
      (labelVec (markedLabelState Ug x)) (cg_ξ V L) c
    rw [show (R.kronLift (cg_eK V L)).run x *ᵥ splitVec (cg_eK V L) (qBasis blankLabel)
        (cg_ξ V L) = φ₁ from QRoutine.kronLift_runUpto_splitVec (cg_eK_compat L) R x R.len _ _,
      qNorm_eq_one (cg_isQState_ξ hL), mul_one] at h
    rw [h]
    exact hclose
  -- the ideal good mass is at least `1/(4r)`
  have hr0 : 0 < (markedIn Ug x).card := Finset.card_pos.mpr ⟨u, hum⟩
  have hrR : (0 : ℝ) < (markedIn Ug x).card := by exact_mod_cast hr0
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hgood : 1 / (4 * (markedIn Ug x).card : ℝ)
      ≤ qNormSq (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ Φ)) := by
    refine le_trans ?_ (cg_ideal_good G hL Ug x hum hu)
    have h := cg_avg G x hu hxu hnb hL hdL
    calc 1 / (4 * (markedIn Ug x).card : ℝ)
        = 1 / ((markedIn Ug x).card * L : ℝ) * ((L : ℝ) / 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : 4 * η ≤ qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ Φ)) := by
    rw [qNorm]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hgood
    have hrh : ((markedIn Ug x).card : ℝ) ≤ 2 * rh := by exact_mod_cast hr2
    have hrh0 : (0 : ℝ) < rh := by exact_mod_cast hr
    rw [mul_pow, hη, cg_eta_sq hr, show (4 : ℝ) ^ 2 * (1 / (128 * rh)) = 1 / (8 * rh) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- the actual good amplitude is within `η` of the ideal one
  have htri : qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ Φ))
      ≤ qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ φ₁)) + η := by
    have e1 : qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ Φ))
        = qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ (c • Φ))) := by
      rw [Matrix.mulVec_smul, goodPart_smul, qNorm_smul, hc, one_mul]
    rw [e1]
    refine (qNorm_le_add_sub _ (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ φ₁))).trans ?_
    refine add_le_add le_rfl ?_
    rw [← goodPart_sub, ← Matrix.mulVec_sub]
    refine (qNorm_qRestrict_le (fun h => decide (cg_Good G x (cg_rd L h))) true _).trans ?_
    rw [qNorm_mulVec hT, qNorm_sub_comm]
    exact hφ
  have h3 : 3 * η ≤ qNorm (goodPart (cg_rd L) (cg_Good G x) (T *ᵥ φ₁)) := by linarith
  rw [AmpSetup.succProb]
  change 9 / (128 * rh) ≤ goodProb (cg_rd L) (cg_Good G x) ((cg_setup G hL R).prepared x)
  rw [cg_prepared, ← qNormSq_goodPart, ← qNorm_sq]
  have h9 : 9 / (128 * (rh : ℝ)) = (3 * η) ^ 2 := by
    rw [mul_pow, hη, cg_eta_sq hr]
    ring
  rw [h9]
  exact pow_le_pow_left₀ (by positivity) h3 2

/-! ## The group trial as a Boolean test -/

/-- A realized law is also realized with any larger budget (pad with idle queries). -/
private lemma cg_realizes_mono {O' : Type} [DecidableEq O'] {q q' : ℕ}
    {P : (V → Bool) → O' → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, _, _, A, hA⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q n, fun a o => by
    rw [padAlg_prob]; exact hA a o⟩

/-- Every algorithm realizes its own law. The workspace instances are taken from the type of
`A` (implicit binders), so that no instance search on a large workspace is needed. -/
private lemma cg_realizes_alg {W O : Type} {_ : Fintype W} {_ : DecidableEq W} [DecidableEq O]
    (A : QAlg V Bool O W) (q : ℕ) :
    Realizes (id : (V → Bool) → V → Bool) q (fun x o => A.prob x q o) :=
  ⟨W, inferInstance, inferInstance, A, fun _ _ => rfl⟩

/-- A valid output certifies a collision. -/
private lemma cg_ok_collision (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (o : Option V × Option V × Bool) (h : cg_ok G x o = true) : HasCollision G x := by
  obtain ⟨_ | u, _ | v, _ | _⟩ := o <;>
    simp only [cg_ok, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨u, v, h.1.1, h.1.2, h.2⟩

/-- Summing over the `some` outcomes. -/
private lemma cg_sum_isSome {α : Type} [Fintype α] (f : Option α → ℝ) :
    ∑ o ∈ univ.filter (fun o : Option α => o.isSome = true), f o = ∑ y, f (some y) := by
  rw [Finset.sum_filter, Fintype.sum_option]
  simp

/-- Summing over the `none` outcome. -/
private lemma cg_sum_isNone {α : Type} [Fintype α] (f : Option α → ℝ) :
    ∑ o ∈ univ.filter (fun o : Option α => o.isSome = false), f o = f none := by
  rw [Finset.sum_filter, Fintype.sum_option]
  simp

/-- **[W6a] One amplified group trial as a Boolean test** (statement of `cov_groupTest`). -/
private theorem cg_cov_groupTest (G : SimpleGraph V) [DecidableRel G.Adj] (Ug : Finset V) (g : ℕ)
    (hdeg : ∀ u ∈ Ug, G.degree u < 2 ^ (g + 1)) {rh : ℕ} (hr : 0 < rh) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (covGroupBudget Ug.card g rh) P ∧
      (∀ x, (∃ u ∈ Ug, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true) →
        (markedIn Ug x).card ≤ 2 * rh → rh ≤ 2 * (markedIn Ug x).card → 2 / 3 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → P x false = 1) := by
  set L := ⌈Real.sqrt (2 ^ (g + 1))⌉₊ with hLdef
  have hsq : Real.sqrt (2 ^ (g + 1)) ≤ L := Nat.le_ceil _
  have hspos : 0 < Real.sqrt (2 ^ (g + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hL : 0 < L := by exact_mod_cast hspos.trans_le hsq
  have hη0 : 0 < covEta rh := by rw [covEta]; positivity
  have hη1 : covEta rh ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * rh) := by
      rw [Real.one_le_sqrt]
      have : (1 : ℝ) ≤ rh := by exact_mod_cast hr
      linarith
    rw [covEta, div_le_one (by positivity)]
    linarith
  obtain ⟨R, hRlen, hRcomm, hRclose⟩ := exists_coherentPrep_blank Ug hr hη0 hη1
  set S := cg_setup G hL R with hS
  have hp₀ : (0 : ℝ) < 9 / (128 * rh) := by positivity
  have hm : 0 < covIters rh := ampIterations_pos hp₀
  have hMarks := cg_marks G hL R hRcomm
  have hreal := cg_realizes_alg (S.amplified (covIters rh) hm) (S.amplifiedBudget (covIters rh))
  have hbud : S.amplifiedBudget (covIters rh) ≤ covGroupBudget Ug.card g rh := by
    refine (S.amplifiedBudget_le _ hm).trans ?_
    have hprep : S.prep.len = R.len + 2 * (L - 1) := by
      change (cg_prep G L R).len = _
      rw [cg_prep, QRoutine.comp_len, QRoutine.kronLift_len, cg_searchR_len]
    have hmark : S.mark.len = 4 := cg_markR_len G L
    rw [covGroupBudget, hprep, hmark, ← hLdef]
    have : 2 * (R.len + 2 * (L - 1)) + 4
        ≤ 2 * (prepBudget Ug.card rh (covEta rh) + 2 * L) + 8 := by omega
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ this)
  refine ⟨_, cg_realizes_mono (hreal.map Option.isSome) hbud, ?_, ?_⟩
  · rintro x ⟨u, huU, v, hadj, hxu, hxv⟩ h1 h2
    obtain ⟨c, hc, hclose⟩ := hRclose x h1 h2
    have hum : u ∈ markedIn Ug x := Finset.mem_filter.mpr ⟨huU, hxu⟩
    have hu : 0 < G.degree u := G.degree_pos_iff_exists_adj u |>.mpr ⟨v, hadj⟩
    have hdL : (G.degree u : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h3 : (G.degree u : ℝ) ≤ 2 ^ (g + 1) := by exact_mod_cast (hdeg u huU).le
      have h4 : (2 : ℝ) ^ (g + 1) = Real.sqrt (2 ^ (g + 1)) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      rw [h4] at h3
      exact h3.trans (pow_le_pow_left₀ hspos.le hsq 2)
    have hpp := cg_succ G hL R Ug x hr hc hclose hum hu ⟨v, hadj, hxv⟩ hdL h1
    have hret := S.two_thirds_le_returnProb hMarks x hm hp₀ hpp
      (one_le_ampIterations_mul_sqrt hp₀)
    rw [S.returnProb_eq_sum] at hret
    rw [cg_sum_isSome]
    exact hret
  · intro x hx
    rw [cg_sum_isNone]
    refine S.amplified_prob_none_of_succProb_eq_zero hMarks x hm ?_
    rw [AmpSetup.succProb, goodProb_eq_sum_ite]
    exact Finset.sum_eq_zero fun p _ => by
      rw [ite_eq_right_iff]
      exact fun hy => absurd (cg_ok_collision G x _ hy) hx

/-- One amplified group trial as a Boolean test: with a good estimate it accepts
with probability at least `2/3` whenever some marked vertex of the group has a marked
neighbour, and it never accepts a collision-free input (it accepts only a verified marked
edge). -/
private theorem cov_groupTest (G : SimpleGraph V) [DecidableRel G.Adj] (Ug : Finset V) (g : ℕ)
    (hdeg : ∀ u ∈ Ug, G.degree u < 2 ^ (g + 1)) {rh : ℕ} (hr : 0 < rh) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (covGroupBudget Ug.card g rh) P ∧
      (∀ x, (∃ u ∈ Ug, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true) →
        (markedIn Ug x).card ≤ 2 * rh → rh ≤ 2 * (markedIn Ug x).card → 2 / 3 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → P x false = 1) := by
  exact cg_cov_groupTest G Ug g hdeg hr

/-- `3 ^ clog 3 N ≤ 3 N + 1` for every `N` (copied from the library's `CoherentPrep`). -/
private lemma cb_pow_clog_le (N : ℕ) : 3 ^ Nat.clog 3 N ≤ 3 * N + 1 := by
  rcases Nat.lt_or_ge 1 N with hN | hN
  · have h1 := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) hN
    have h2 : 0 < Nat.clog 3 N := Nat.clog_pos (by norm_num) hN
    have h3 : 3 ^ Nat.clog 3 N = 3 * 3 ^ (Nat.clog 3 N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [Nat.pred_eq_sub_one] at h1
    omega
  · rw [Nat.clog_of_right_le_one hN]; omega

/-- `ln(1/η) ≥ 0` for `0 < η ≤ 1` (copied from the library's `CoherentPrep`). -/
private lemma cb_log_one_div_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 ≤ Real.log (1 / η) :=
  Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.mpr ⟨hη0, hη1⟩)

/-- The levels factor: `3 ^ prepLevels η ≤ 100 (1 + ln(1/η))` for `0 < η ≤ 1` (copied from the
library's `CoherentPrep`). -/
private lemma cb_pow_levels_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ((3 ^ prepLevels η : ℕ) : ℝ) ≤ 100 * (1 + Real.log (1 / η)) := by
  have hL := cb_log_one_div_nonneg hη0 hη1
  have hlogη : Real.log η = -Real.log (1 / η) := by rw [one_div, Real.log_inv, neg_neg]
  have hnum : Real.log (2 / η ^ 2) = Real.log 2 + 2 * Real.log (1 / η) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, hlogη]; push_cast; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 1 / 16 ≤ Real.log (16 / 15) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 16 / 15) (by norm_num)
    norm_num at this ⊢; linarith
  have hden0 : 0 < Real.log (16 / 15) := by linarith
  have hx0 : 0 ≤ Real.log (2 / η ^ 2) / Real.log (16 / 15) :=
    div_nonneg (by rw [hnum]; positivity) hden0.le
  have hx : Real.log (2 / η ^ 2) / Real.log (16 / 15) ≤
      16 * (Real.log 2 + 2 * Real.log (1 / η)) := by
    rw [div_le_iff₀ hden0, hnum]
    nlinarith
  have hN := Nat.ceil_lt_add_one (R := ℝ) hx0
  have hpow := cb_pow_clog_le ⌈Real.log (2 / η ^ 2) / Real.log (16 / 15)⌉₊
  have h3 : ((3 ^ prepLevels η : ℕ) : ℝ) ≤
      3 * (⌈Real.log (2 / η ^ 2) / Real.log (16 / 15)⌉₊ : ℝ) + 1 := by
    unfold prepLevels; exact_mod_cast hpow
  nlinarith

/-- Bounds on `ln 2`: `2/3 < ln 2 < 7/10`. -/
private lemma cb_log_two_bounds : 2 / 3 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor
  · have h := Real.exp_bound (x := 2 / 3) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [(abs_le.mp h).2]
  · have h := Real.exp_bound (x := 7 / 10) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [(abs_le.mp h).1]

/-- The amplification iterations: `covIters r̂ ≤ 5 √r̂` for `r̂ ≥ 1`. -/
private lemma cb_covIters_le {rh : ℕ} (hr : 1 ≤ rh) : (covIters rh : ℝ) ≤ 5 * Real.sqrt rh := by
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr
  have hs1 : 1 ≤ Real.sqrt rh := Real.one_le_sqrt.mpr hr'
  have hx : 1 / Real.sqrt (9 / (128 * rh)) ≤ 4 * Real.sqrt rh := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
    have h16 : 4 * Real.sqrt rh = Real.sqrt (16 * rh) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h16]
    exact Real.sqrt_le_sqrt (by linarith)
  have h := Nat.ceil_lt_add_one (R := ℝ) (a := 1 / Real.sqrt (9 / (128 * rh))) (by positivity)
  unfold covIters ampIterations
  linarith

/-- The precision term: `0 < covEta r̂ ≤ 1` and `1 + ln(1/covEta r̂) ≤ (7/2)(1 + ln r̂)`. -/
private lemma cb_covEta {rh : ℕ} (hr : 1 ≤ rh) :
    0 < covEta rh ∧ covEta rh ≤ 1 ∧
      1 + Real.log (1 / covEta rh) ≤ 7 / 2 * (1 + Real.log rh) := by
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt (2 * rh) := Real.one_le_sqrt.mpr (by linarith)
  have hpos : 0 < 8 * Real.sqrt (2 * rh) := by positivity
  refine ⟨by unfold covEta; positivity, ?_, ?_⟩
  · unfold covEta; rw [div_le_one hpos]; linarith
  · have hinv : 1 / covEta rh = 8 * Real.sqrt (2 * rh) := by
      unfold covEta; rw [one_div_one_div]
    have hlog : Real.log (8 * Real.sqrt (2 * rh)) =
        7 / 2 * Real.log 2 + 1 / 2 * Real.log rh := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
        Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      push_cast; ring
    have h2 := cb_log_two_bounds.2
    have hl : 0 ≤ Real.log rh := Real.log_nonneg hr'
    rw [hinv, hlog]
    nlinarith

/-- The preparation term: `covIters r̂ · prepBudget u_g r̂ (covEta r̂) ≤ 3150 √u_g (1 + ln r̂)`. -/
private lemma cb_iters_prep_le {a rh : ℕ} (hr : 1 ≤ rh) (hra : rh ≤ a) :
    (covIters rh : ℝ) * prepBudget a rh (covEta rh) ≤
      3150 * Real.sqrt a * (1 + Real.log rh) := by
  have hr' : (0 : ℝ) < rh := by exact_mod_cast hr
  obtain ⟨hη0, hη1, hlog⟩ := cb_covEta hr
  have hm := cb_pow_levels_le hη0 hη1
  have hu : 1 ≤ Real.sqrt (a / rh) := by
    rw [Real.one_le_sqrt, one_le_div hr']; exact_mod_cast hra
  have hk : (2 * prepIters a rh + 1 : ℝ) ≤ 9 / 5 * Real.sqrt (a / rh) := by
    have := Nat.floor_le (a := 2 * Real.sqrt (a / rh) / 5) (by positivity)
    unfold prepIters; linarith
  have hI := cb_covIters_le hr
  have hsq : Real.sqrt rh * Real.sqrt (a / rh) = Real.sqrt a := by
    rw [← Real.sqrt_mul hr'.le, mul_div_cancel₀ _ hr'.ne']
  unfold prepBudget
  push_cast at hm ⊢
  have hm' : (3 : ℝ) ^ prepLevels (covEta rh) ≤ 350 * (1 + Real.log rh) := by linarith
  calc (covIters rh : ℝ) * ((3 : ℝ) ^ prepLevels (covEta rh) * (2 * prepIters a rh + 1))
      ≤ (5 * Real.sqrt rh) * ((350 * (1 + Real.log rh)) * (9 / 5 * Real.sqrt (a / rh))) := by
        gcongr
    _ = 3150 * (Real.sqrt rh * Real.sqrt (a / rh)) * (1 + Real.log rh) := by ring
    _ = 3150 * Real.sqrt a * (1 + Real.log rh) := by rw [hsq]

/-- The neighbour-search term: `covIters r̂ · ⌈√(2^{g+1})⌉ ≤ 18 √b` when `r̂ 2^g ≤ 2b`. -/
private lemma cb_iters_nbr_le {g rh b : ℕ} (hr : 1 ≤ rh) (hb : rh * 2 ^ g ≤ 2 * b) :
    (covIters rh : ℝ) * ⌈Real.sqrt (2 ^ (g + 1))⌉₊ ≤ 18 * Real.sqrt b := by
  have hI := cb_covIters_le hr
  have h2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hg1 : 1 ≤ Real.sqrt (2 ^ g) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  have hsplit : Real.sqrt (2 ^ (g + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ g) := by
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]
  have hC : (⌈Real.sqrt (2 ^ (g + 1))⌉₊ : ℝ) ≤ 5 / 2 * Real.sqrt (2 ^ g) := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := Real.sqrt (2 ^ (g + 1))) (Real.sqrt_nonneg _)
    nlinarith
  have hb' : (rh : ℝ) * 2 ^ g ≤ 2 * b := by exact_mod_cast hb
  have hsq : Real.sqrt rh * Real.sqrt (2 ^ g) ≤ Real.sqrt 2 * Real.sqrt b := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hb'
  calc (covIters rh : ℝ) * ⌈Real.sqrt (2 ^ (g + 1))⌉₊
      ≤ (5 * Real.sqrt rh) * (5 / 2 * Real.sqrt (2 ^ g)) := by gcongr
    _ = 25 / 2 * (Real.sqrt rh * Real.sqrt (2 ^ g)) := by ring
    _ ≤ 25 / 2 * (Real.sqrt 2 * Real.sqrt b) := by gcongr
    _ ≤ 18 * Real.sqrt b := by nlinarith [Real.sqrt_nonneg (b : ℝ)]

/-- **One group trial**: `covGroupBudget u_g g r̂ ≤ 25400 √u_g (1 + ln(n+1)) + 300 √b`. -/
private lemma cb_group_le {n a g rh b : ℕ} (hr : 1 ≤ rh) (hra : rh ≤ a) (han : a ≤ n)
    (hb : rh * 2 ^ g ≤ 2 * b) :
    (covGroupBudget a g rh : ℝ) ≤
      25400 * Real.sqrt a * (1 + Real.log (n + 1)) + 300 * Real.sqrt b := by
  have hP := cb_iters_prep_le hr hra
  have hN := cb_iters_nbr_le hr hb
  have hI := cb_covIters_le hr
  have hr' : (1 : ℝ) ≤ rh := by exact_mod_cast hr
  have hra' : (rh : ℝ) ≤ a := by exact_mod_cast hra
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hsr : Real.sqrt rh ≤ Real.sqrt a := Real.sqrt_le_sqrt hra'
  have hlog : Real.log rh ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
  have hL0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hP' : (covIters rh : ℝ) * prepBudget a rh (covEta rh) ≤
      3150 * Real.sqrt a * (1 + Real.log (n + 1)) := hP.trans (by gcongr)
  unfold covGroupBudget
  push_cast
  nlinarith [mul_nonneg hsa hL0]

/-- The number of groups: `⌊log₂ n⌋ ≤ (3/2) ln(n+1)`. -/
private lemma cb_log2_le (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 3 / 2 * Real.log (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hpow' : (2 : ℝ) ^ Nat.log 2 n ≤ n + 1 := by
      have : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast hpow
      push_cast at this; linarith
    have hlog := Real.log_le_log (by positivity) hpow'
    rw [Real.log_pow] at hlog
    have h2 := cb_log_two_bounds.1
    have hk : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith

/-- The counting term: `labelCountBudget u_g (1/(10Γ)) ≤ 22800 √u_g (1 + ln(n+1))`. -/
private lemma cb_count_le {n a : ℕ} (ha : 1 ≤ a) :
    (labelCountBudget a (1 / (10 * covGammas n)) : ℝ) ≤
      22800 * Real.sqrt a * (1 + Real.log (n + 1)) := by
  have hΓ1 : (1 : ℝ) ≤ covGammas n := by
    unfold covGammas; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hε0 : (0 : ℝ) < 1 / (10 * covGammas n) := by positivity
  have hε1 : 1 / (10 * (covGammas n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h := labelCountBudget_le a hε0 hε1
  rw [one_div_one_div] at h
  have hlog10 : Real.log (10 * covGammas n) = Real.log 10 + Real.log (covGammas n) :=
    Real.log_mul (by norm_num) (by positivity)
  have h10 : Real.log 10 < 2.8 := by
    have h1 : Real.log 10 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    linarith [cb_log_two_bounds.2]
  have hΓ : Real.log (covGammas n) ≤ 3 / 2 * Real.log (n + 1) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (covGammas n : ℝ)) (by positivity)
    have h2 := cb_log2_le n
    unfold covGammas at h1 ⊢; push_cast at h1 ⊢; linarith
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by exact_mod_cast ha)
  have hL0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlogΓ0 : 0 ≤ Real.log (covGammas n) := Real.log_nonneg hΓ1
  rw [hlog10] at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt a - 1) hL0]

/-- **One group term** of the base budget: at most `99000 √u (1 + ln(n+1)) + 900 √b`. -/
private lemma cb_term_le {n u : ℕ} (hun : u ≤ n) (ug : ℕ → ℕ) (b g : ℕ) (hg : ug g ≤ u) :
    (((if ug g = 0 then 0 else
      labelCountBudget (ug g) (1 / (10 * covGammas n)) +
        3 * ((Finset.Icc 1 (min (ug g) (2 * b / 2 ^ g))).sup fun rh =>
          covGroupBudget (ug g) g rh)) : ℕ) : ℝ) ≤
      99000 * Real.sqrt u * (1 + Real.log (n + 1)) + 900 * Real.sqrt b := by
  have hL0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  split_ifs with h0
  · push_cast; positivity
  · have ha : 1 ≤ ug g := Nat.one_le_iff_ne_zero.mpr h0
    have hcount := cb_count_le (n := n) ha
    have hsup : (((Finset.Icc 1 (min (ug g) (2 * b / 2 ^ g))).sup fun rh =>
        covGroupBudget (ug g) g rh : ℕ) : ℝ) ≤
        25400 * Real.sqrt (ug g) * (1 + Real.log (n + 1)) + 300 * Real.sqrt b := by
      have hle : ((Finset.Icc 1 (min (ug g) (2 * b / 2 ^ g))).sup fun rh =>
          covGroupBudget (ug g) g rh) ≤
          ⌊25400 * Real.sqrt (ug g) * (1 + Real.log (n + 1)) + 300 * Real.sqrt b⌋₊ := by
        apply Finset.sup_le
        intro rh hrh
        rw [Finset.mem_Icc, le_min_iff] at hrh
        obtain ⟨hr1, hra, hrb⟩ := hrh
        apply Nat.le_floor
        exact cb_group_le hr1 hra (hg.trans hun) ((Nat.le_div_iff_mul_le (by positivity)).mp hrb)
      calc (((Finset.Icc 1 (min (ug g) (2 * b / 2 ^ g))).sup fun rh =>
            covGroupBudget (ug g) g rh : ℕ) : ℝ)
          ≤ ((⌊25400 * Real.sqrt (ug g) * (1 + Real.log (n + 1)) +
              300 * Real.sqrt b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ 25400 * Real.sqrt (ug g) * (1 + Real.log (n + 1)) + 300 * Real.sqrt b :=
          Nat.floor_le (by positivity)
    have hsu : Real.sqrt (ug g) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by exact_mod_cast hg)
    have hsu' : Real.sqrt (ug g) * (1 + Real.log (n + 1)) ≤
        Real.sqrt u * (1 + Real.log (n + 1)) := by gcongr
    push_cast
    nlinarith

/-- The base budget in closed form, for group sizes bounded by `u` in total. -/
private theorem cb_cov_base_le {n u : ℕ} (hu : 0 < u) (hun : u ≤ n) (ug : ℕ → ℕ)
    (hsum : ∑ g ∈ Finset.range (covGammas n), ug g ≤ u) (b : ℕ) :
    (covBaseBudget n ug b : ℝ) ≤
      2 * 10 ^ 5 * (Real.sqrt u + Real.sqrt b) * (1 + Real.log (n + 1)) ^ 2 := by
  have hL0 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓ : (covGammas n : ℝ) ≤ 3 / 2 * (1 + Real.log (n + 1)) := by
    have := cb_log2_le n; unfold covGammas; push_cast; linarith
  have hterm := fun g (hg : g ∈ Finset.range (covGammas n)) => cb_term_le hun ug b g
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg).trans hsum)
  have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have hK : 0 ≤ 99000 * Real.sqrt u * (1 + Real.log (n + 1)) + 900 * Real.sqrt b := by positivity
  rw [covBaseBudget, Nat.cast_sum]
  calc _ ≤ ∑ _g ∈ Finset.range (covGammas n),
        (99000 * Real.sqrt u * (1 + Real.log (n + 1)) + 900 * Real.sqrt b) :=
        Finset.sum_le_sum hterm
    _ = (covGammas n : ℝ) *
        (99000 * Real.sqrt u * (1 + Real.log (n + 1)) + 900 * Real.sqrt b) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 3 / 2 * (1 + Real.log (n + 1)) *
        (99000 * Real.sqrt u * (1 + Real.log (n + 1)) + 900 * Real.sqrt b) := by gcongr
    _ ≤ 2 * 10 ^ 5 * (Real.sqrt u + Real.sqrt b) * (1 + Real.log (n + 1)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hsu hL0) hL0, mul_nonneg hsu hL0,
        mul_nonneg (mul_nonneg hsb hL0) hL0, mul_nonneg hsb hL0]

/-- The base budget in closed form, for group sizes bounded by `u` in total. -/
private theorem cov_base_le {n u : ℕ} (hu : 0 < u) (hun : u ≤ n) (ug : ℕ → ℕ)
    (hsum : ∑ g ∈ Finset.range (covGammas n), ug g ≤ u) (b : ℕ) :
    (covBaseBudget n ug b : ℝ) ≤
      2 * 10 ^ 5 * (Real.sqrt u + Real.sqrt b) * (1 + Real.log (n + 1)) ^ 2 := by
  exact cb_cov_base_le hu hun ug hsum b

/-! ## Realizations: padding, constants, total mass, three-fold OR -/

/-- Padding a realization to a larger budget. -/
private lemma ca_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- The point mass at `false` is realized with no queries. -/
private lemma ca_realizes_false :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = false then (1 : ℝ) else 0) :=
  (Prog.ret false : Prog V Bool Bool).realizes

/-- A realized law has total mass one. -/
private lemma ca_sum_eq_one {O : Type} [Fintype O] [DecidableEq O] {q : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    ∑ o, P x o = 1 := by
  obtain ⟨W, _, _, A, hA⟩ := h
  simp only [← hA x]
  exact A.sum_prob _ _

/-- A realized Boolean law: the two masses sum to one. -/
private lemma ca_bool_sum {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    P x true + P x false = 1 := by
  have h1 := ca_sum_eq_one h x
  rwa [Fintype.sum_bool] at h1

/-- **Three independent runs, accept if one accepts**: rejection probability `P(false)^3`. -/
private lemma ca_or3 {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) :
    Realizes (id : (V → Bool) → V → Bool) (3 * q)
      (fun x (o : Bool) => if o then 1 - P x false ^ 3 else P x false ^ 3) := by
  have h3 := (h.pair (h.pair h)).map (fun p : Bool × Bool × Bool => p.1 || p.2.1 || p.2.2)
  rw [show q + (q + q) = 3 * q by ring] at h3
  refine h3.congr fun x o => ?_
  have hs := ca_bool_sum h x
  have ht : P x true = 1 - P x false := by linarith
  cases o <;> simp [Finset.sum_filter, Fintype.sum_prod_type, ht] <;> ring

/-- A sum of the complementary part. -/
private lemma ca_sum_ite_compl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ a, (if p a then 0 else f a) = ∑ a, f a - ∑ a, (if p a then f a else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-! ## The base program -/

/-- The data of the base program: group sizes `s`, the volume bound `b`, the counting laws `C`
(budget `cq`) and the trial laws `T` (budget `tq`). -/
private structure ca_Data (V : Type) [Fintype V] [DecidableEq V] where
  /-- The group sizes. -/
  s : ℕ → ℕ
  /-- The volume bound. -/
  b : ℕ
  /-- The counting budgets. -/
  cq : ℕ → ℕ
  /-- The counting laws. -/
  C : ∀ g, (V → Bool) → Fin (s g + 1) → ℝ
  /-- The counting realizations. -/
  hC : ∀ g, Realizes (id : (V → Bool) → V → Bool) (cq g) (C g)
  /-- The trial budgets. -/
  tq : ℕ → ℕ → ℕ
  /-- The trial laws. -/
  T : ℕ → ℕ → (V → Bool) → Bool → ℝ
  /-- The trial realizations. -/
  hT : ∀ g rh, Realizes (id : (V → Bool) → V → Bool) (tq g rh) (T g rh)

/-- The trial branch of group `k` with estimate `rh`: accept if the trial accepts, else go on
with `rest`. -/
private noncomputable def ca_trial (D : ca_Data V) (k rh : ℕ) (rest : Prog V Bool Bool) :
    Prog V Bool Bool :=
  .call Bool (D.tq k rh) (D.T k rh) (D.hT k rh) fun o => if o then .ret true else rest

/-- The continuation after the count `rh` of group `k`. -/
private noncomputable def ca_cont (D : ca_Data V) (k : ℕ) (rest : Prog V Bool Bool)
    (rh : Fin (D.s k + 1)) : Prog V Bool Bool :=
  if (rh : ℕ) = 0 then rest
  else if 2 * D.b < (rh : ℕ) * 2 ^ k then .ret true
  else ca_trial D k rh rest

/-- Process group `k`, then go on with `rest`. -/
private noncomputable def ca_step (D : ca_Data V) (k : ℕ) (rest : Prog V Bool Bool) :
    Prog V Bool Bool :=
  if D.s k = 0 then rest else .call (Fin (D.s k + 1)) (D.cq k) (D.C k) (D.hC k) (ca_cont D k rest)

/-- The base program over the groups `g < m` (group `m - 1` first); reject at the end. -/
private noncomputable def ca_prog (D : ca_Data V) : ℕ → Prog V Bool Bool
  | 0 => .ret false
  | k + 1 => ca_step D k (ca_prog D k)

/-! ### Budget -/

/-- The budget of one step. -/
private lemma ca_budget_step (D : ca_Data V) (k M : ℕ) (rest : Prog V Bool Bool)
    (hM : ∀ rh : ℕ, 1 ≤ rh → rh ≤ D.s k → rh * 2 ^ k ≤ 2 * D.b → D.tq k rh ≤ M) :
    (ca_step D k rest).budget ≤ (if D.s k = 0 then 0 else D.cq k + M) + rest.budget := by
  by_cases hs : D.s k = 0
  · simp [ca_step, hs]
  · simp only [ca_step, hs, ↓reduceIte, Prog.budget_call]
    calc _ ≤ D.cq k + (M + rest.budget) := Nat.add_le_add_left (Finset.sup_le fun rh _ => ?_) _
      _ = _ := by ring
    simp only [ca_cont]
    split_ifs with h0 h1
    · omega
    · simp [Prog.budget]
    · rw [ca_trial, Prog.budget_call]
      have hb : (Finset.univ.sup fun o : Bool =>
          (if o = true then Prog.ret true else rest).budget) ≤ rest.budget :=
        Finset.sup_le fun o _ => by cases o <;> simp [Prog.budget]
      have := hM rh (by omega) (by omega) (by omega)
      omega

/-- The budget of the base program. -/
private lemma ca_budget_prog (D : ca_Data V) (M : ℕ → ℕ)
    (hM : ∀ k rh : ℕ, 1 ≤ rh → rh ≤ D.s k → rh * 2 ^ k ≤ 2 * D.b → D.tq k rh ≤ M k) (m : ℕ) :
    (ca_prog D m).budget ≤
      ∑ k ∈ Finset.range m, (if D.s k = 0 then 0 else D.cq k + M k) := by
  induction m with
  | zero => simp [ca_prog, Prog.budget]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := ca_budget_step D m (M m) (ca_prog D m) (hM m)
    simp only [ca_prog]
    omega

/-! ### Laws -/

/-- The law of a trial branch. -/
private lemma ca_trial_law (D : ca_Data V) (k rh : ℕ) (rest : Prog V Bool Bool)
    (x : V → Bool) :
    (ca_trial D k rh rest).law x true = D.T k rh x true + D.T k rh x false * rest.law x true := by
  rw [ca_trial, Prog.law_call, Fintype.sum_bool]
  simp [Prog.law]

/-- A Boolean law has mass at most one at `true`. -/
private lemma ca_law_le_one (p : Prog V Bool Bool) (x : V → Bool) : p.law x true ≤ 1 := by
  have h1 := Prog.sum_law x p
  rw [Fintype.sum_bool] at h1
  linarith [Prog.law_nonneg x p false]

/-- **Error step** (negative inputs): a step adds at most the counting error `δ` to the
acceptance probability, when trials never accept and good estimates never trigger acceptance. -/
private lemma ca_err_step (D : ca_Data V) (k : ℕ) (rest : Prog V Bool Bool) (x : V → Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (Gd : Fin (D.s k + 1) → Prop) [DecidablePred Gd]
    (hC : 1 - δ ≤ ∑ rh, if Gd rh then D.C k x rh else 0)
    (hT : ∀ rh, D.T k rh x false = 1)
    (hvol : ∀ rh, Gd rh → (rh : ℕ) ≠ 0 → (rh : ℕ) * 2 ^ k ≤ 2 * D.b) :
    (ca_step D k rest).law x true ≤ δ + rest.law x true := by
  by_cases hs : D.s k = 0
  · simp only [ca_step, hs, ↓reduceIte]
    linarith
  · have key := Prog.bad_call_le x (hP := D.hC k) (k := ca_cont D k rest) Gd
      (fun o : Bool => o = false) (Prog.law_nonneg x rest true) (ε := δ) ?_ ?_
    · rw [Fintype.sum_bool] at key
      simp only [ca_step, hs, ↓reduceIte]
      simpa using key
    · rw [ca_sum_ite_compl, ca_sum_eq_one (D.hC k) x]
      linarith
    · intro rh hg
      rw [Fintype.sum_bool]
      simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
      simp only [ca_cont]
      split_ifs with h0 h1
      · exact le_rfl
      · exact absurd (hvol rh hg h0) (by omega)
      · rw [ca_trial_law, hT]
        have := ca_bool_sum (D.hT k rh) x
        rw [hT] at this
        have h0' : D.T k rh x true = 0 := by linarith
        rw [h0']
        ring_nf
        exact le_rfl

/-- **Monotonicity**: a step never lowers the acceptance probability of what follows. -/
private lemma ca_mono_step (D : ca_Data V) (k : ℕ) (rest : Prog V Bool Bool) (x : V → Bool) :
    rest.law x true ≤ (ca_step D k rest).law x true := by
  by_cases hs : D.s k = 0
  · simp [ca_step, hs]
  · simp only [ca_step, hs, ↓reduceIte]
    rw [Prog.law_call]
    have hR1 := ca_law_le_one rest x
    have hcont : ∀ rh, rest.law x true ≤ (ca_cont D k rest rh).law x true := by
      intro rh
      simp only [ca_cont]
      split_ifs with h0 h1
      · exact le_rfl
      · simpa [Prog.law] using hR1
      · rw [ca_trial_law]
        have := ca_bool_sum (D.hT k rh) x
        have := (D.hT k rh).nonneg x true
        nlinarith
    calc rest.law x true = ∑ rh, D.C k x rh * rest.law x true := by
          rw [← Finset.sum_mul, ca_sum_eq_one (D.hC k) x, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun rh _ =>
          mul_le_mul_of_nonneg_left (hcont rh) ((D.hC k).nonneg x rh)

/-- **Hit step** (positive inputs): in the group of a collision endpoint, a good estimate leads
to acceptance with probability at least `c`. -/
private lemma ca_hit_step (D : ca_Data V) (k : ℕ) (rest : Prog V Bool Bool) (x : V → Bool)
    {δ c : ℝ} (hc1 : c ≤ 1) (hs : D.s k ≠ 0) (Gd : Fin (D.s k + 1) → Prop) [DecidablePred Gd]
    (hC : 1 - δ ≤ ∑ rh, if Gd rh then D.C k x rh else 0)
    (hgood : ∀ rh, Gd rh → (rh : ℕ) ≠ 0) (hT : ∀ rh, Gd rh → c ≤ D.T k rh x true)
    (hc0 : 0 ≤ c) :
    (1 - δ) * c ≤ (ca_step D k rest).law x true := by
  simp only [ca_step, hs, ↓reduceIte]
  rw [Prog.law_call]
  have hpt : ∀ rh, (if Gd rh then D.C k x rh else 0) * c ≤
      D.C k x rh * (ca_cont D k rest rh).law x true := by
    intro rh
    have hC0 := (D.hC k).nonneg x rh
    split_ifs with hg
    · refine mul_le_mul_of_nonneg_left ?_ hC0
      simp only [ca_cont, hgood rh hg, ↓reduceIte]
      split_ifs with h1
      · simpa [Prog.law] using hc1
      · rw [ca_trial_law]
        have := (D.hT k rh).nonneg x false
        have := Prog.law_nonneg x rest true
        nlinarith [hT rh hg]
    · rw [zero_mul]
      exact mul_nonneg hC0 (Prog.law_nonneg x _ true)
  calc (1 - δ) * c ≤ (∑ rh, if Gd rh then D.C k x rh else 0) * c :=
        mul_le_mul_of_nonneg_right hC hc0
    _ = ∑ rh, (if Gd rh then D.C k x rh else 0) * c := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun rh _ => hpt rh

/-- **Negative inputs**: the acceptance probability of the program over `m` groups is at most
`m δ`. -/
private lemma ca_prog_err (D : ca_Data V) (x : V → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (Gd : ∀ k, Fin (D.s k + 1) → Prop) [∀ k, DecidablePred (Gd k)] (m : ℕ)
    (hC : ∀ k < m, 1 - δ ≤ ∑ rh, if Gd k rh then D.C k x rh else 0)
    (hT : ∀ k rh, D.T k rh x false = 1)
    (hvol : ∀ k < m, ∀ rh, Gd k rh → (rh : ℕ) ≠ 0 → (rh : ℕ) * 2 ^ k ≤ 2 * D.b) :
    (ca_prog D m).law x true ≤ m * δ := by
  induction m with
  | zero => simp [ca_prog, Prog.law]
  | succ m ih =>
    have h1 := ca_err_step D m (ca_prog D m) x hδ (Gd m) (hC m (by omega)) (hT m)
      (hvol m (by omega))
    have h2 := ih (fun k hk => hC k (by omega)) (fun k hk => hvol k (by omega))
    simp only [ca_prog]
    push_cast
    linarith

/-- **Positive inputs**: once the group `g` of a collision endpoint is processed, the acceptance
probability is at least `(1 − δ) c`. -/
private lemma ca_prog_hit (D : ca_Data V) (x : V → Bool) {δ c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (g : ℕ) (hs : D.s g ≠ 0) (Gd : Fin (D.s g + 1) → Prop) [DecidablePred Gd]
    (hC : 1 - δ ≤ ∑ rh, if Gd rh then D.C g x rh else 0)
    (hgood : ∀ rh, Gd rh → (rh : ℕ) ≠ 0) (hT : ∀ rh, Gd rh → c ≤ D.T g rh x true) :
    ∀ m, g < m → (1 - δ) * c ≤ (ca_prog D m).law x true := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [ca_prog]
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with h | h
    · subst h
      exact ca_hit_step D g _ x hc1 hs Gd hC hgood hT hc0
    · exact (ih h).trans (ca_mono_step D m _ x)

/-! ## The groups -/

/-- The degree groups are pairwise disjoint. -/
private lemma ca_group_disj (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {g g' : ℕ} (hne : g ≠ g') : Disjoint (covGroup G U g) (covGroup G U g') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [covGroup, Finset.mem_filter] at hv hv'
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (h : g + 1 ≤ g')
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (h : g' + 1 ≤ g)
    omega

/-- The group sizes sum to at most `|U|`. -/
private lemma ca_sum_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (m : ℕ) :
    ∑ g ∈ Finset.range m, (covGroup G U g).card ≤ U.card := by
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun v hv => ?_
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hg).1
  · intro g _ g' _ hne
    exact ca_group_disj G U hne

/-- The marked vertices of group `k` have marked volume at least `r_k 2^k`. -/
private lemma ca_card_mul_le_vol (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (x : V → Bool) (k : ℕ) :
    (markedIn (covGroup G U k) x).card * 2 ^ k ≤ markedVol G U x := by
  calc (markedIn (covGroup G U k) x).card * 2 ^ k
      = ∑ _v ∈ markedIn (covGroup G U k) x, 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ markedIn (covGroup G U k) x, G.degree v := Finset.sum_le_sum fun v hv => by
        simp only [markedIn, covGroup, Finset.mem_filter] at hv
        exact hv.1.2.1
    _ ≤ ∑ v ∈ U ∩ marked x, G.degree v := Finset.sum_le_sum_of_subset fun v hv => by
        simp only [markedIn, covGroup, Finset.mem_filter] at hv
        simp [marked, hv.1.1, hv.2]
    _ = markedVol G U x := rfl

/-! ## The base test -/

open Classical in
/-- **The base test**: budget `covBaseBudget`, success probability at least `5/6` on positive
inputs and on negative inputs with marked volume at most `b`. -/
private lemma ca_base (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (b : ℕ) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b) P ∧
      (∀ x, HasCollision G x → 5 / 6 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → markedVol G U x ≤ b → 5 / 6 ≤ P x false) := by
  have hΓ1 : (1 : ℝ) ≤ (covGammas (Fintype.card V) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hδ0 : (0 : ℝ) < 1 / (10 * (covGammas (Fintype.card V) : ℝ)) := by positivity
  have hδ1 : 1 / (10 * (covGammas (Fintype.card V) : ℝ)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  choose C hCr hC0 hCg using fun g => exists_count (covGroup G U g) hδ0
  have htr : ∀ g rh : ℕ, ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (covGroupBudget (covGroup G U g).card g (max rh 1)) P ∧
      (∀ x, (∃ u ∈ covGroup G U g, ∃ v, G.Adj u v ∧ x u = true ∧ x v = true) →
        (markedIn (covGroup G U g) x).card ≤ 2 * max rh 1 →
        max rh 1 ≤ 2 * (markedIn (covGroup G U g) x).card → 2 / 3 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → P x false = 1) := fun g rh =>
    cov_groupTest G (covGroup G U g) g (fun u hu => (Finset.mem_filter.mp hu).2.2)
      (lt_of_lt_of_le Nat.one_pos (le_max_right rh 1))
  choose T0 hT0r hT0p hT0n using htr
  let D : ca_Data V :=
    { s := fun g => (covGroup G U g).card
      b := b
      cq := fun g => labelCountBudget (covGroup G U g).card
        (1 / (10 * (covGammas (Fintype.card V) : ℝ)))
      C := C
      hC := hCr
      tq := fun g rh => 3 * covGroupBudget (covGroup G U g).card g (max rh 1)
      T := fun g rh x o => if o then 1 - T0 g rh x false ^ 3 else T0 g rh x false ^ 3
      hT := fun g rh => ca_or3 (hT0r g rh) }
  refine ⟨fun x o => (ca_prog D (covGammas (Fintype.card V))).law x o,
    ca_realizes_mono (ca_prog D (covGammas (Fintype.card V))).realizes ?_, ?_, ?_⟩
  · -- the budget
    refine (ca_budget_prog D (fun g => 3 * ((Finset.Icc 1 (min (covGroup G U g).card
      (2 * b / 2 ^ g))).sup fun rh => covGroupBudget (covGroup G U g).card g rh)) ?_ _).trans
      (le_of_eq rfl)
    intro k rh h1 hs hb
    change 3 * covGroupBudget (covGroup G U k).card k (max rh 1) ≤ _
    rw [max_eq_left h1]
    refine Nat.mul_le_mul_left 3 (Finset.le_sup (f := fun rh =>
      covGroupBudget (covGroup G U k).card k rh) ?_)
    rw [Finset.mem_Icc]
    exact ⟨h1, le_min hs ((Nat.le_div_iff_mul_le (by positivity)).mpr hb)⟩
  · -- positive inputs
    intro x hx
    obtain ⟨w, v, hadj, hxw, hxv, hwU⟩ : ∃ w v, G.Adj w v ∧ x w = true ∧ x v = true ∧ w ∈ U := by
      obtain ⟨u, v, huv, hxu, hxv⟩ := hx
      rcases hU u v huv with h | h
      · exact ⟨u, v, huv, hxu, hxv, h⟩
      · exact ⟨v, u, huv.symm, hxv, hxu, h⟩
    have hdeg0 : G.degree w ≠ 0 :=
      (Nat.pos_of_ne_zero fun h => by
        have := (G.degree_pos_iff_exists_adj w).mpr ⟨v, hadj⟩
        omega).ne'
    set g := Nat.log 2 (G.degree w) with hg
    have hwg : w ∈ covGroup G U g := by
      simp only [covGroup, Finset.mem_filter]
      exact ⟨hwU, Nat.pow_log_le_self 2 hdeg0, Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have hgΓ : g < covGammas (Fintype.card V) := by
      have := Nat.log_mono_right (b := 2) (G.degree_lt_card_verts w).le
      unfold covGammas
      omega
    have hr0 : (markedIn (covGroup G U g) x).card ≠ 0 := by
      refine Finset.card_ne_zero.mpr ⟨w, ?_⟩
      simp only [markedIn, Finset.mem_filter]
      exact ⟨hwg, hxw⟩
    have hgood : ∀ rh : Fin (D.s g + 1),
        CountGood (markedIn (covGroup G U g) x).card rh → (rh : ℕ) ≠ 0 :=
      fun rh hrh h0 => hr0 (hrh.1.mp h0)
    have hmain := ca_prog_hit D x (δ := 1 / (10 * (covGammas (Fintype.card V) : ℝ)))
      (c := 26 / 27) (by norm_num) (by norm_num) g
      (Finset.card_ne_zero.mpr ⟨w, hwg⟩)
      (fun rh => CountGood (markedIn (covGroup G U g) x).card rh) (hCg g x) hgood ?_ _ hgΓ
    · change 5 / 6 ≤ (ca_prog D (covGammas (Fintype.card V))).law x true
      linarith
    · intro rh hrh
      have h1 : 1 ≤ (rh : ℕ) := Nat.one_le_iff_ne_zero.mpr (hgood rh hrh)
      have hp := hT0p g rh x ⟨w, hwg, v, hadj, hxw, hxv⟩ (by rw [max_eq_left h1]; exact hrh.2.1)
        (by rw [max_eq_left h1]; exact hrh.2.2.1)
      have hs := ca_bool_sum (hT0r g rh) x
      have hn := (hT0r g rh).nonneg x false
      have h3 : T0 g rh x false ^ 3 ≤ (1 / 3) ^ 3 :=
        pow_le_pow_left₀ hn (by linarith) 3
      change 26 / 27 ≤ (if true = true then 1 - T0 g rh x false ^ 3 else T0 g rh x false ^ 3)
      simp only [↓reduceIte]
      norm_num at h3 ⊢
      linarith
  · -- negative inputs
    intro x hx hvol
    have hmain := ca_prog_err D x hδ0.le
      (fun k rh => CountGood (markedIn (covGroup G U k) x).card rh) (covGammas (Fintype.card V))
      (fun k _ => hCg k x) ?_ ?_
    · have h1 := Prog.sum_law x (ca_prog D (covGammas (Fintype.card V)))
      rw [Fintype.sum_bool] at h1
      have h2 : (covGammas (Fintype.card V) : ℝ) *
          (1 / (10 * (covGammas (Fintype.card V) : ℝ))) = 1 / 10 := by
        field_simp
      change 5 / 6 ≤ (ca_prog D (covGammas (Fintype.card V))).law x false
      linarith
    · intro k rh
      change (if false = true then 1 - T0 k rh x false ^ 3 else T0 k rh x false ^ 3) = 1
      simp [hT0n k rh x hx]
    · intro k _ rh hrh _
      have h1 := ca_card_mul_le_vol G U x k
      have h2 : (rh : ℕ) * 2 ^ k ≤ 2 * (markedIn (covGroup G U k) x).card * 2 ^ k :=
        Nat.mul_le_mul_right _ hrh.2.2.1
      change (rh : ℕ) * 2 ^ k ≤ 2 * b
      rw [mul_assoc] at h2
      omega

/-! ## Amplification and the budget -/

/-- **The median of `2j + 1` base tests**: error `(2/3)^j / 3` on both sides of the promise. -/
private lemma ca_amplify {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (Pos Neg : (V → Bool) → Prop)
    (hdisj : ∀ x, Pos x → ¬ Neg x)
    (hpos : ∀ x, Pos x → 5 / 6 ≤ P x true) (hneg : ∀ x, Neg x → 5 / 6 ≤ P x false) (j : ℕ) :
    ∃ P' : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) ((2 * j + 1) * q) P' ∧
      (∀ x, Pos x → 1 - (2 / 3 : ℝ) ^ j / 3 ≤ P' x true) ∧
      (∀ x, Neg x → 1 - (2 / 3 : ℝ) ^ j / 3 ≤ P' x false) := by
  classical
  have hI : ∀ (x : V → Bool) (a b c : Bool), ((Pos x → a = true) ∧ (Neg x → a = false)) →
      ((Pos x → c = true) ∧ (Neg x → c = false)) → a ≤ b → b ≤ c →
      ((Pos x → b = true) ∧ (Neg x → b = false)) := by
    intro x a b c ha hc hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [Bool.le_iff_imp]
  have hP : ∀ x, 5 / 6 ≤ ∑ o, if ((Pos x → o = true) ∧ (Neg x → o = false)) then P x o else 0 := by
    intro x
    rw [Fintype.sum_bool]
    by_cases hp : Pos x
    · simp [hp, hdisj x hp, hpos x hp]
    · by_cases hn : Neg x
      · simp [hp, hn, hneg x hn]
      · norm_num [hp, hn, ca_bool_sum h x]
  obtain ⟨P', hP', hgood⟩ := h.median (fun x o => (Pos x → o = true) ∧ (Neg x → o = false))
    hI hP j
  refine ⟨P', hP', fun x hx => ?_, fun x hx => ?_⟩
  · have := hgood x
    rw [Fintype.sum_bool] at this
    simpa [hx, hdisj x hx] using this
  · have := hgood x
    have hnp : ¬ Pos x := fun hp => hdisj x hp hx
    rw [Fintype.sum_bool] at this
    simpa [hx, hnp] using this

/-- `2/5 < ln(3/2)`. -/
private lemma ca_two_fifths_lt_log : 2 / 5 < Real.log (3 / 2) := by
  have h := Real.exp_bound (x := 2 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [(abs_le.mp h).2]

/-- `(2/3)^j / 3 ≤ ε` for `j = labelCountReps ε`. -/
private lemma ca_reps_le {ε : ℝ} (hε0 : 0 < ε) :
    (2 / 3 : ℝ) ^ labelCountReps ε / 3 ≤ ε := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hj : Real.log (1 / ε) ≤ labelCountReps ε * Real.log (3 / 2) := by
    have := Nat.le_ceil (Real.log (1 / ε) / Real.log (3 / 2))
    rwa [div_le_iff₀ hlog] at this
  have h32 : 1 / ε ≤ (3 / 2 : ℝ) ^ labelCountReps ε := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact hj
  have hpow : (2 / 3 : ℝ) ^ labelCountReps ε = 1 / (3 / 2) ^ labelCountReps ε := by
    rw [one_div, ← inv_pow]
    norm_num
  rw [div_le_iff₀ hε0] at h32
  rw [hpow, div_div, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) (labelCountReps ε)]

/-- `2 j + 1 ≤ 5 (1 + ln(1/ε))` for `j = labelCountReps ε` and `0 < ε ≤ 1`. -/
private lemma ca_reps_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * labelCountReps ε + 1 : ℝ) ≤ 5 * (1 + Real.log (1 / ε)) := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hc := ca_two_fifths_lt_log
  have h1 : (labelCountReps ε : ℝ) < Real.log (1 / ε) / Real.log (3 / 2) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hL (by linarith))
  have h2 : Real.log (1 / ε) / Real.log (3 / 2) ≤ 5 / 2 * Real.log (1 / ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The budget**: `2j + 1` base tests fit in `coverBudget`. -/
private lemma ca_budget_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (b : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 * labelCountReps ε + 1) *
        covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b ≤
      coverBudget (Fintype.card V) U.card b ε := by
  by_cases hU0 : U.card = 0
  · have h0 : covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b = 0 := by
      unfold covBaseBudget
      refine Finset.sum_eq_zero fun g _ => ?_
      have : (covGroup G U g).card = 0 := by
        have := Finset.card_le_card (Finset.filter_subset
          (fun u => 2 ^ g ≤ G.degree u ∧ G.degree u < 2 ^ (g + 1)) U)
        unfold covGroup
        omega
      simp [this]
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hB := cov_base_le (Nat.pos_of_ne_zero hU0) (Finset.card_le_univ U)
      (fun g => (covGroup G U g).card) (ca_sum_card_le G U _) b
    have hj := ca_reps_bound hε0 hε1.le
    have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hB0 : (0 : ℝ) ≤ covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b :=
      Nat.cast_nonneg _
    have hS : 0 ≤ (Real.sqrt (U.card : ℝ) + Real.sqrt (b : ℝ)) *
        (1 + Real.log ((Fintype.card V : ℝ) + 1)) ^ 2 := by positivity
    have hX : (((2 * labelCountReps ε + 1) *
        covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b : ℕ) : ℝ) ≤
        10 ^ 6 * (Real.sqrt (U.card : ℝ) + Real.sqrt (b : ℝ)) *
          (1 + Real.log ((Fintype.card V : ℝ) + 1)) ^ 2 * (1 + Real.log (1 / ε)) := by
      push_cast
      calc (2 * (labelCountReps ε : ℝ) + 1) *
            (covBaseBudget (Fintype.card V) (fun g => (covGroup G U g).card) b : ℝ)
          ≤ (5 * (1 + Real.log (1 / ε))) * (2 * 10 ^ 5 * (Real.sqrt (U.card : ℝ) +
              Real.sqrt (b : ℝ)) * (1 + Real.log ((Fintype.card V : ℝ) + 1)) ^ 2) :=
            mul_le_mul hj hB hB0 (by positivity)
        _ = _ := by ring
    unfold coverBudget
    exact_mod_cast hX.trans (Nat.le_ceil _)

/-! ## The cover test -/

/-- **The cover test** [CGKLPZ26, Lemma 2.7]: if `U` covers every edge of `G`, one algorithm with
`coverBudget n |U| b ε` queries accepts every positive input and rejects every negative input
with `vol(G, U, x) ≤ b`, each with probability at least `1 − ε`. -/
private theorem ca_exists_coverTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (b : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (coverBudget (Fintype.card V) U.card b ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ markedVol G U x ≤ b) ε := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨_, ca_realizes_mono ca_realizes_false (Nat.zero_le _), fun x _ => ?_,
      fun x _ => ?_⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      linarith
  · have hε1' : ε < 1 := lt_of_not_ge hε1
    obtain ⟨P, hP, hpos, hneg⟩ := ca_base G U hU b
    obtain ⟨P', hP', hpos', hneg'⟩ := ca_amplify hP (HasCollision G)
      (fun x => ¬ HasCollision G x ∧ markedVol G U x ≤ b) (fun x hx hn => hn.1 hx) hpos
      (fun x hx => hneg x hx.1 hx.2) (labelCountReps ε)
    refine ⟨P', ca_realizes_mono hP' (ca_budget_le G U b hε0 hε1'), fun x hx => ?_,
      fun x hx => ?_⟩
    · linarith [hpos' x hx, ca_reps_le hε0]
    · linarith [hneg' x hx, ca_reps_le hε0]

/-- **The cover test** [CGKLPZ26, Lemma 2.7]: if `U` covers every edge of `G`, one algorithm with
`coverBudget n |U| b ε` queries accepts every positive input and rejects every negative input
with `vol(G, U, x) ≤ b`, each with probability at least `1 − ε`. -/
theorem exists_coverTest (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : ∀ u v, G.Adj u v → u ∈ U ∨ v ∈ U) (b : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (coverBudget (Fintype.card V) U.card b ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ markedVol G U x ≤ b) ε := by
  exact ca_exists_coverTest G U hU b hε0

end QuantumQueryProblems.GraphCollision.Upper
