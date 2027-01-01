import QuantumQueryProblems.FourCycle.Subgraph.Verifier
import QuantumQueryProblems.FourCycle.Subgraph.Local
import QuantumQueryComplexity.Quantum.RobustSearch.Defs
import QuantumQueryComplexity.Quantum.Transfer.Comparison

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# Subgraph detection: a finder from a promised decider, and the planted finding bound

The finder part of milestone S5 of `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 4, "The
final step: a finder, not a decision lemma"): the generalization of `Lower.MaskedFinder`, of the
generic part of `Lower.Finding` and of `Quadratic.upsilonOf_mulVec_ket` from rectangles to the
copies of any pattern `H` (on `v = |V|` vertices, with an edge) in any host `T : Host ι W n`.

## The finder

Let `A` be an XOR-oracle algorithm on the slots `ι` that decides, with error at most `1/3` in `t`
queries, whether a promised input (at most one copy of `H`, `T.Promised H`) contains a copy of
`H`. `T.maskedFinder A t k` is a value-oracle algorithm with a finite workspace, run for `48kt`
queries; at `k = 2v + 4` that is `96(v + 2)t` queries, and on every input `x` whose only copy is
`C` it outputs the vertex set `V(C) = T.verts C` with probability at least `(9/4)·4^{−v}`
(`maskedFinder_prob`; relationally, `maskedFinder_successProbOn`).

**The construction.** Masks `s : W → Bool` are held coherently in a sector register.
1. *One mask.* `A.restrictIdx (T.maskIdx s)` runs `A` on the masked input `T.maskIn s x`, reading
   a kept slot from the oracle and an erased slot as a known zero, with `t` queries; `simToStd`
   turns it into a value algorithm with `2t` queries (`maskDecider`, `maskRoutine`). All masks
   have the same initial vector and readout (`maskDecider_init`, `maskDecider_readout`).
2. *Amplify, sign, uncompute.* `powRoutine` runs `12k` copies; the majority of the `12k` answers
   is wrong with probability at most `2^{−k}` (`maj_twelve_le`); `signMat` flips the sign of the
   states whose majority is `true`; `QRoutine.conjFixed` uncomputes the copies (`signedRoutine`,
   `2 · 12k · 2t = 48kt` queries, `signedRoutine_len`).
3. *Select coherently.* `QRoutine.sig` runs, on the sector of mask `s`, the signed routine of
   `s`. All of them have the same length, so one invocation costs `48kt` queries; the number of
   masks only affects the workspace.
4. *Read.* The initial state is the uniform superposition of the masks, each with the `12k` clean
   copies (`finderInit`). After the selection the Walsh transform of the mask register
   (`maskWalsh`, input-independent) is applied, the mask is measured and read as the set of its
   kept vertices (`finderReadout`).

**The analysis.** Let `C` be the only copy of `x` and `S = V(C)`. On mask `s` the masked input
is promised and the correct answer is `a_S(s) = ∏_{w ∈ S} s_w` (`answer_maskIn`). In the sector
of `s` the state is within squared distance `4·2^{−k}` of `(−1)^{a_S(s)}` times the clean initial
vector (`qNormSq_signedRun_sub_le`). The sectors are orthogonal and each carries the weight
`M^{−1}`, so the whole state is within squared distance `4·2^{−k}` of the ideal state
`∑_s M^{−1/2}(−1)^{a_S(s)}|s⟩ ⊗ η`; the Walsh transform is unitary, and the ideal state's
Walsh coefficient at `1_S` has modulus `2·2^{−|S|} ≥ 2·2^{−v}` (`walshCoeff_vertMask`, with
`S ≠ ∅` since `H` has an edge, and `|S| ≤ v` by `Host.card_verts_le`). At `k = 2v + 4` the error
is at most `2^{−v}/2`, so the mask `1_S`, which is read as `S` (`maskSet_vertMask`), is measured
with probability at least `(2·2^{−v} − 2^{−v}/2)² = (9/4)·4^{−v}`. No hypothesis on `H` beyond
having an edge is needed: `|V(C)| = v` when `H` has no isolated vertex, and `|V(C)| < v`
otherwise only increases the amplitude.

## The comparison map and the planted finding bound

* `stackMap T H hE q Φ`: for a family of per-copy maps `Φ_C` from the negative input register to
  the support of `ν_C`, the block of `(C, y)` is `M^{−1/2}` times row `y` of `Φ_C`, where `M` is
  the number of copies (the generalization of `Quadratic.upsilonOf`). It maps `|μ⟩` to `|ν⟩`
  when every `Φ_C` maps `|μ⟩` to `|ν_C⟩` (`stackMap_mulVec_ket`); for `Φ_C = P_C F_C^b`, with the
  local map `P_C` of `Subgraph.Local` at a degree `d < m` and any `F_C` with `F_C|μ⟩ = |μ⟩` (the
  smoothing of S4), this follows from `localMap_mulVec_ket` (`stackMap_localMap_mulVec_ket`). Its
  query error splits over the copies,
  `‖(Q⁺ₑΥ − ΥQₑ) f‖² = M^{−1} ∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ) f‖²` (`jNormSq_phaseComm_stackMap`), so a
  per-copy bound gives the library's `CompBound` (`compBound_stackMap`).
* `finding_bound`, `finding_bound_std`: the library's comparison theorem (`theorem_4_1`,
  `theorem_4_1_std`) for `μ = negDist` read by the identity, `ν = posMix` read through the input,
  the success relation `VertsOut` and the verifier `copyVerifier` of `Subgraph.Verifier`
  (`v²` queries), for every comparison map `Υ` with `Υ|μ⟩ = |ν⟩` and every nonnegative `α`, `β`
  with `CompBound` on the verified workspace: `√σ ≤ (t + v²)√(sup α + ∑ β)`, resp.
  `√σ ≤ (2q + v²)√(sup α + ∑ β)` for `q` value queries.
* `promised_finding_bound`: for a promised decider `A` with `t` XOR queries, the finder at
  `q = 96(v + 2)t` value queries succeeds under `ν` with average probability at least
  `(9/4)·4^{−v}` (every input in the support of `ν` has exactly one copy), so
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²)·√(sup_e α_e + ∑_e β_e)`; with `CompBound` on every finite
  workspace, `promised_finding_bound_of_forall`. It needs neither a supremum-norm bound for `Υ`
  nor a two-sided transfer theorem, since the verifier never accepts on the negative side. The
  query bound `CompBound` itself, with explicit `α` and `β`, is milestone S4.

**The extra family** (milestone E1a of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md`). The stacked
map, its `CompBound` and the finding bounds are stated in the namespace `Extra` for the laws with an
extra forbidden family `Fc` (up to `Extra.promised_finding_bound_of_forall`). The names above are
the case `Fc = ∅`, made by `empty_family` (`Subgraph.ExtraFamily`), with the statements they had
before.
-/

open QuantumQueryComplexity Finset
open scoped Matrix

namespace QuantumQueryProblems.FourCycle.Subgraph

variable {ι W V X : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-! ## The Walsh transform of the mask register -/

section MaskWalsh

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The basis of the masked workspace, split as (mask, the rest). -/
private def maskEquiv :
    QBasis ι Bool (Σ _ : W → Bool, Y) ≃ (W → Bool) × QBasis ι Bool Y where
  toFun p := (p.2.2.1, (p.1, p.2.1, p.2.2.2))
  invFun y := (y.2.1, y.2.2.1, ⟨y.1, y.2.2.2⟩)
  left_inv := by rintro ⟨k, c, s, v⟩; rfl
  right_inv := by rintro ⟨s, k, c, v⟩; rfl

/-- **The Walsh transform of the mask register**, the identity on the other registers. -/
noncomputable def maskWalsh :
    Matrix (QBasis ι Bool (Σ _ : W → Bool, Y)) (QBasis ι Bool (Σ _ : W → Bool, Y)) ℂ :=
  (Matrix.blockDiagonal fun _ : QBasis ι Bool Y =>
    (walsh : Matrix (W → Bool) (W → Bool) ℂ)).submatrix maskEquiv maskEquiv

theorem maskWalsh_mem_unitaryGroup :
    (maskWalsh : Matrix (QBasis ι Bool (Σ _ : W → Bool, Y))
      (QBasis ι Bool (Σ _ : W → Bool, Y)) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, maskWalsh,
    Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose,
    Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rw [show (fun _ : QBasis ι Bool Y =>
      (walsh : Matrix (W → Bool) (W → Bool) ℂ)ᴴ * walsh)
    = (1 : QBasis ι Bool Y → Matrix (W → Bool) (W → Bool) ℂ) from
      funext fun _ => conjTranspose_mul_self_of_unitary walsh_mem_unitaryGroup,
    Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

/-- A superposition over the mask sectors, read at a point of the sector `s`. -/
private lemma sum_embedSig_apply (f : (W → Bool) → QBasis ι Bool Y → ℂ) (s : W → Bool)
    (r : QBasis ι Bool Y) :
    (∑ s', embedSig (W := fun _ : W → Bool => Y) s' (f s')) (r.1, r.2.1, ⟨s, r.2.2⟩) = f s r :=
  sum_embedSig_symm_mk (W := fun _ : W → Bool => Y) f s r

/-- **The Walsh transform on the mask sectors**: the component of mask `u` becomes
`∑_s walsh(u, s) f_s`. -/
theorem maskWalsh_mulVec_sum (f : (W → Bool) → QBasis ι Bool Y → ℂ) :
    maskWalsh *ᵥ (∑ s, embedSig (W := fun _ : W → Bool => Y) s (f s))
      = ∑ u, embedSig (W := fun _ : W → Bool => Y) u (∑ s, walsh u s • f s) := by
  funext p
  obtain ⟨k, c, u, v⟩ := p
  rw [maskWalsh, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
    show maskEquiv (k, c, (⟨u, v⟩ : Σ _ : W → Bool, Y)) = (u, (k, c, v)) from rfl,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [show ((k, c, (⟨u, v⟩ : Σ _ : W → Bool, Y)) : QBasis ι Bool (Σ _ : W → Bool, Y))
      = ((k, c, v).1, (k, c, v).2.1, ⟨u, (k, c, v).2.2⟩) from rfl, sum_embedSig_apply]
  simp only [Matrix.blockDiagonal_apply, Function.comp_apply]
  rw [Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single (k, c, v)]
  · rw [ite_eq_left rfl]
    rw [show maskEquiv.symm (s, (k, c, v)) = ((k, c, v).1, (k, c, v).2.1, ⟨s, (k, c, v).2.2⟩)
      from rfl, sum_embedSig_apply]
    rfl
  · intro r hr
    rw [ite_eq_right (Ne.symm hr), zero_mul]

end MaskWalsh

/-! ## The decider on one mask -/

/-- The workspace of one copy of the masked decider. -/
abbrev BankWS (ι X : Type) [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] : Type :=
  Option Bool × QBasis ι Bool X

/-- The finder's workspace with `12k` copies: a mask register, with `12k` copies of the decider's
workspace in each mask sector. -/
abbrev FinderWS (ι W X : Type) [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] (k : ℕ) : Type :=
  Σ _ : W → Bool, PowWork ι Bool (BankWS ι X) (12 * k)

/-- Decidable equality on the finder's workspace, found once with `X` abstract (as
`instDecidableEqFinderWS` of `Lower.MaskedFinder`). -/
instance instDecidableEqSubgraphFinderWS (k : ℕ) : DecidableEq (FinderWS ι W X k) :=
  inferInstance

/-- The finder's readout: the measured mask, read as the set of its kept vertices. -/
def finderReadout (k : ℕ) : QBasis ι Bool (FinderWS ι W X k) → Finset W :=
  sigReadout (W := fun _ : W → Bool => PowWork ι Bool (BankWS ι X) (12 * k)) fun u _ => maskSet u

namespace Host

variable (T : Host ι W n)

/-- **The decider on mask `s`**: `A` restricted to the slots that `s` keeps (erased slots are
known zeros), simulated with the value oracle at two queries per query. -/
noncomputable def maskDecider (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) :
    QAlg ι Bool Bool (BankWS ι X) :=
  (A.restrictIdx (T.maskIdx s)).simToStd t

/-- Its `2t` value queries, as a routine. -/
noncomputable def maskRoutine (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) :
    QRoutine ι Bool (BankWS ι X) :=
  ⟨2 * t, (T.maskDecider A t s).step, (T.maskDecider A t s).step_unitary⟩

/-- The initial vector shared by all mask deciders. -/
noncomputable def bankInit (A : QAlg ι Bool Bool X) : QBasis ι Bool (BankWS ι X) → ℂ :=
  (T.maskDecider A 0 fun _ => true).init

/-- The readout shared by all mask deciders. -/
noncomputable def bankReadout (A : QAlg ι Bool Bool X) : QBasis ι Bool (BankWS ι X) → Bool :=
  (T.maskDecider A 0 fun _ => true).readout

/-- All mask sectors start from the same vector. -/
theorem maskDecider_init (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) :
    (T.maskDecider A t s).init = T.bankInit A := rfl

/-- All mask sectors use the same readout. -/
theorem maskDecider_readout (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) :
    (T.maskDecider A t s).readout = T.bankReadout A := rfl

theorem isQState_bankInit (A : QAlg ι Bool Bool X) : IsQState (T.bankInit A) :=
  (T.maskDecider A 0 fun _ => true).init_isQState

private lemma maskRoutine_run (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) (x : ι → Bool) :
    (T.maskRoutine A t s).run x *ᵥ T.bankInit A = (T.maskDecider A t s).state x (2 * t) := by
  rw [state_eq_runUpto2 (T.maskDecider A t s) (2 * t) x (2 * t)]
  rfl

/-- The mask decider on `x` behaves as `A` on the masked input `T.maskIn s x`. -/
private lemma qProb_maskDecider (A : QAlg ι Bool Bool X) (t : ℕ) (s : W → Bool) (x : ι → Bool)
    (b : Bool) :
    qProb (T.bankReadout A) ((T.maskDecider A t s).state x (2 * t)) b
      = qProb A.readout (xorState A (T.maskIn s x) t) b := by
  have h := successProbOn_simToStd (A.restrictIdx (T.maskIdx s)) t
    (fun y : ι → Bool => y) (fun _ o => o = b) x
  rw [xorSuccessProbOn_restrictIdx] at h
  simp only [successProbOn, xorSuccessProbOn, goodProb_eq, padRead_maskIdx] at h
  exact h

private lemma qProb_not_le {B : Type} [Fintype B] [DecidableEq B] {rd : B → Bool} {ψ : B → ℂ}
    (hψ : IsQState ψ) {b : Bool} (h : 1 - 1 / 3 ≤ qProb rd ψ b) : qProb rd ψ (!b) ≤ 1 / 3 := by
  have hsum := sum_qProb_eq_one hψ rd
  rw [Fintype.sum_bool] at hsum
  cases b
  · simp only [Bool.not_false]
    linarith
  · simp only [Bool.not_true]
    linarith

/-! ## Amplify, sign, uncompute -/

/-- **The signed routine of mask `s`** with `12k` copies: run `12k` copies of the mask decider,
flip the sign of the states whose majority answer is `true`, and run the copies backwards. -/
noncomputable def signedRoutine (A : QAlg ι Bool Bool X) (t k : ℕ) (s : W → Bool) :
    QRoutine ι Bool (PowWork ι Bool (BankWS ι X) (12 * k)) :=
  (powRoutine (T.maskRoutine A t s) (12 * k)).conjFixed
    (signMat (majReadout (T.bankReadout A) (12 * k))) (signMat_mem_unitaryGroup _)

/-- **`2 · 12k · 2t = 48kt` queries.** -/
theorem signedRoutine_len (A : QAlg ι Bool Bool X) (t k : ℕ) (s : W → Bool) :
    (T.signedRoutine A t k s).len = 48 * k * t := by
  rw [signedRoutine, QRoutine.conjFixed_len, powRoutine_len]
  change 2 * (12 * k * (2 * t)) = 48 * k * t
  ring

/-- Flipping the sign of the `f = true` states moves `ψ` by `2√(Pr[f ≠ b])` away from
`(−1)^b ψ`. -/
private lemma qNormSq_signMat_sub {B : Type} [Fintype B] [DecidableEq B]
    (f : QBasis ι Bool B → Bool) (ψ : QBasis ι Bool B → ℂ) (b : Bool) :
    qNormSq (signMat f *ᵥ ψ - ((bsign b : ℝ) : ℂ) • ψ) = 4 * qProb f ψ (!b) := by
  rw [qNormSq_def, qProb, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [signMat, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ z : ℂ, Complex.normSq (-z - z) = 4 * Complex.normSq z := fun z => by
    rw [show -z - z = (-2 : ℂ) * z by ring, Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  have h3 : ∀ z : ℂ, Complex.normSq (z + z) = 4 * Complex.normSq z := fun z => by
    rw [show z + z = (2 : ℂ) * z by ring, Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  cases hf : f h <;> cases b <;> simp [bsign, h2, h3]

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **One mask sector.** If `A` decides the promised inputs with error `1/3` and `x` is promised,
the signed routine of mask `s` with `12k` copies maps the clean copies `η` to within squared
distance `4 · 2^{−k}` of `(−1)^{a} η`, where `a` is the answer on the masked input. -/
theorem qNormSq_signedRun_sub_le (A : QAlg ι Bool Bool X) (t k : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} (hx : (copies H (T.graph x)).card ≤ 1) (s : W → Bool) :
    qNormSq ((T.signedRoutine A t k s).run x *ᵥ powInit (T.bankInit A) (12 * k)
        - ((bsign (answer H (T.graph (T.maskIn s x))) : ℝ) : ℂ) • powInit (T.bankInit A) (12 * k))
      ≤ 4 * (1 / 2) ^ k := by
  set P := (powRoutine (T.maskRoutine A t s) (12 * k)).run x with hP
  set η := powInit (T.bankInit A) (12 * k) with hη
  set b := answer H (T.graph (T.maskIn s x)) with hb
  set ψ := (T.maskDecider A t s).state x (2 * t) with hψ
  have hPu : P ∈ Matrix.unitaryGroup _ ℂ := QRoutine.run_mem_unitaryGroup _ x
  have hPη : P *ᵥ η = powInit ψ (12 * k) := by
    rw [hP, hη, powRoutine_run, maskRoutine_run]
  -- the masked input is promised, so `A` answers it correctly with probability `≥ 2/3`
  have hcorr : 1 - 1 / 3 ≤ qProb (T.bankReadout A) ψ b := by
    rw [hψ, qProb_maskDecider]
    exact hA ⟨T.maskIn s x, (T.card_copies_maskIn_le H s x).trans hx⟩
  have hwrong : qProb (T.bankReadout A) ψ (!b) ≤ 1 / 3 :=
    qProb_not_le ((T.maskDecider A t s).state_isQState x (2 * t)) hcorr
  have hmaj := maj_twelve_le (T.bankReadout A) ((T.maskDecider A t s).state_isQState x (2 * t)) b
    hwrong k
  -- move the error through the uncomputation
  have hrun : (T.signedRoutine A t k s).run x
      = Pᴴ * (signMat (majReadout (T.bankReadout A) (12 * k)) * P) :=
    QRoutine.conjFixed_run _ _ _ x
  have hsplit : (T.signedRoutine A t k s).run x *ᵥ η - ((bsign b : ℝ) : ℂ) • η
      = Pᴴ *ᵥ (signMat (majReadout (T.bankReadout A) (12 * k)) *ᵥ powInit ψ (12 * k)
          - ((bsign b : ℝ) : ℂ) • powInit ψ (12 * k)) := by
    rw [hrun, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hPη, Matrix.mulVec_mulVec η Pᴴ P,
      conjTranspose_mul_self_of_unitary hPu, Matrix.one_mulVec]
    simp only [Matrix.mulVec_mulVec]
  rw [hsplit, qNormSq_mulVec (conjTranspose_mem_qUnitary hPu), qNormSq_signMat_sub]
  linarith

/-! ## The finder -/

/-- **The finder's schedule** with `12k` copies: coherent selection of the signed routines over
the masks, then the Walsh transform of the mask register. `48kt` queries. -/
noncomputable def finderRoutine (A : QAlg ι Bool Bool X) (t k : ℕ) :
    QRoutine ι Bool (FinderWS ι W X k) :=
  (QRoutine.sig (W := fun _ : W → Bool => PowWork ι Bool (BankWS ι X) (12 * k))
      (48 * k * t) (T.signedRoutine A t k)).comp
    (QRoutine.ofUnitary maskWalsh maskWalsh_mem_unitaryGroup)

theorem finderRoutine_len (A : QAlg ι Bool Bool X) (t k : ℕ) :
    (T.finderRoutine A t k).len = 48 * k * t := rfl

/-- **The finder's initial state**: the uniform superposition of the masks, with the `12k` clean
copies in every sector. -/
noncomputable def finderInit (A : QAlg ι Bool Bool X) (k : ℕ) :
    QBasis ι Bool (FinderWS ι W X k) → ℂ :=
  ∑ s, embedSig (W := fun _ : W → Bool => PowWork ι Bool (BankWS ι X) (12 * k)) s
    (((maskAmp W : ℝ) : ℂ) • powInit (T.bankInit A) (12 * k))

theorem isQState_finderInit (A : QAlg ι Bool Bool X) (k : ℕ) : IsQState (T.finderInit A k) := by
  have hq : qNormSq (powInit (T.bankInit A) (12 * k)) = 1 :=
    isQState_powInit (T.isQState_bankInit A) (12 * k)
  rw [IsQState, finderInit, qNormSq_sum_embedSig]
  simp_rw [qNormSq_smul, hq, mul_one, Complex.normSq_ofReal]
  rw [sum_const, card_univ, nsmul_eq_mul, card_mul_maskAmp_sq]

/-- **The masked finder** with `12k` copies. From an XOR-oracle decider `A`, a value-oracle
algorithm with a finite workspace that is run for `48kt` queries and outputs a vertex set. -/
noncomputable def maskedFinder (A : QAlg ι Bool Bool X) (t k : ℕ) :
    QAlg ι Bool (Finset W) (FinderWS ι W X k) :=
  (T.finderRoutine A t k).toAlg (T.finderInit A k) (T.isQState_finderInit A k) (finderReadout k)

/-! ## The analysis -/

/-- The finder's final state, sector by sector. -/
private lemma maskedFinder_state (A : QAlg ι Bool Bool X) (t k : ℕ) (x : ι → Bool) :
    (T.maskedFinder A t k).state x (48 * k * t)
      = ∑ u, embedSig (W := fun _ : W → Bool => PowWork ι Bool (BankWS ι X) (12 * k)) u
          (∑ s, walsh u s • ((T.signedRoutine A t k s).run x *ᵥ
            (((maskAmp W : ℝ) : ℂ) • powInit (T.bankInit A) (12 * k)))) := by
  rw [← T.finderRoutine_len A t k, maskedFinder, QRoutine.toAlg_state_len, finderRoutine,
    QRoutine.comp_run, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec, finderInit,
    QRoutine.sig_run_mulVec_sum (T.signedRoutine_len A t k), maskWalsh_mulVec_sum]

/-- A readout that is constant on a vector announces its value with probability the squared
norm. -/
private lemma qProb_const {B O : Type} [Fintype B] [DecidableEq O] (o : O) (ψ : B → ℂ) :
    qProb (fun _ => o) ψ o = qNormSq ψ := by
  simp [qProb, qNormSq_def]

/-- The squared modulus of the Walsh coefficient: `((−1)^{a+1} · 2/2^a)² = (2 · 2^{−a})²`. -/
private lemma coeff_sq (a : ℕ) :
    ((-1 : ℝ) ^ (a + 1) * 2 / 2 ^ a) * ((-1 : ℝ) ^ (a + 1) * 2 / 2 ^ a)
      = (2 * (1 / 2) ^ a) ^ 2 := by
  have h1 : ((-1 : ℝ) ^ (a + 1)) * (-1) ^ (a + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc ((-1 : ℝ) ^ (a + 1) * 2 / 2 ^ a) * ((-1 : ℝ) ^ (a + 1) * 2 / 2 ^ a)
      = ((-1 : ℝ) ^ (a + 1) * (-1) ^ (a + 1)) * (2 / 2 ^ a) ^ 2 := by ring
    _ = (2 * (1 / 2) ^ a) ^ 2 := by rw [h1, one_mul, one_div, inv_pow, div_eq_mul_inv]

/-- **The masked finder's success.** Let `H` have an edge. If `A` decides the promised inputs
with error at most `1/3` in `t` XOR queries, then on every input `x` whose only copy of `H` is
`C`, the masked finder with `12(2v + 4)` copies outputs the vertex set `V(C)` after
`96(v + 2)t` value queries with probability at least `(9/4)·4^{−v}`. -/
theorem maskedFinder_prob (hE : H.edgeFinset.Nonempty) (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} {C : Finset ι} (hC : C ∈ T.slotCopies H) (hx : UniqueCopy T H C x) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ (T.maskedFinder A t (2 * Fintype.card V + 4)).prob x (96 * (Fintype.card V + 2) * t)
          (T.verts C) := by
  set v := Fintype.card V with hv
  set k := 2 * v + 4 with hk
  have hq : 96 * (v + 2) * t = 48 * k * t := by rw [hk]; ring
  rw [hq]
  have hx1 : (copies H (T.graph x)).card ≤ 1 := by
    rw [card_copies_graph]
    refine card_le_one.mpr fun C₁ h₁ C₂ h₂ => ?_
    rw [mem_filter] at h₁ h₂
    rw [(hx C₁ h₁.1).1 h₁.2, (hx C₂ h₂.1).1 h₂.2]
  set η := powInit (T.bankInit A) (12 * k) with hη
  set c : ℂ := ((maskAmp W : ℝ) : ℂ) with hc
  set G := fun s : W → Bool => (T.signedRoutine A t k s).run x with hG
  set ε := fun s : W → Bool => bsign (answer H (T.graph (T.maskIn s x))) with hε
  set u₀ := vertMask (T.verts C) with hu₀
  -- the final components and the ideal ones
  set g := fun u : W → Bool => ∑ s, walsh u s • (G s *ᵥ (c • η)) with hg
  set h := fun u : W → Bool => (∑ s, walsh u s * ((maskAmp W * ε s : ℝ) : ℂ)) • η with hh
  -- the per-sector errors
  set d := fun s : W → Bool => G s *ᵥ (c • η) - ((maskAmp W * ε s : ℝ) : ℂ) • η with hd
  have hdiff : ∀ u, ∑ s, walsh u s • d s = g u - h u := fun u => by
    simp only [hd, hg, hh, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul]
  -- total error `≤ 4 · 2^{-k}`, by sector orthogonality and unitarity
  have hd_le : ∀ s, qNormSq (d s) ≤ maskAmp W * maskAmp W * (4 * (1 / 2) ^ k) := fun s => by
    have hds : d s = c • (G s *ᵥ η - ((ε s : ℝ) : ℂ) • η) := by
      simp only [hd, Matrix.mulVec_smul, smul_sub, smul_smul, hc, Complex.ofReal_mul]
    rw [hds, qNormSq_smul, hc, Complex.normSq_ofReal]
    exact mul_le_mul_of_nonneg_left (T.qNormSq_signedRun_sub_le H A t k hA hx1 s)
      (mul_self_nonneg _)
  have htotal : ∑ u, qNormSq (g u - h u) ≤ 4 * (1 / 2) ^ k := by
    have h1 : ∑ u, qNormSq (g u - h u) = ∑ s, qNormSq (d s) := by
      rw [← qNormSq_sum_embedSig (W := fun _ : W → Bool =>
          PowWork ι Bool (BankWS ι X) (12 * k)) (fun u => g u - h u)]
      simp_rw [← hdiff]
      rw [← maskWalsh_mulVec_sum, qNormSq_mulVec maskWalsh_mem_unitaryGroup,
        qNormSq_sum_embedSig]
    rw [h1]
    calc ∑ s, qNormSq (d s) ≤ ∑ _s : W → Bool, maskAmp W * maskAmp W * (4 * (1 / 2) ^ k) :=
          sum_le_sum fun s _ => hd_le s
      _ = 4 * (1 / 2) ^ k := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, card_mul_maskAmp_sq, one_mul]
  have hgap : qNormSq (g u₀ - h u₀) ≤ 4 * (1 / 2) ^ k :=
    le_trans (single_le_sum (fun u _ => qNormSq_nonneg (g u - h u)) (mem_univ u₀)) htotal
  -- the vertex set of `C` is nonempty, and has at most `v` vertices
  have hne : (T.verts C).Nonempty := by
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [card_of_mem_slotCopies hC]; exact hE.card_pos)
    obtain ⟨w, hw⟩ : ∃ w, w ∈ T.ends i := ⟨(T.ends i).out.1, Sym2.out_fst_mem _⟩
    exact ⟨w, T.mem_verts.2 ⟨i, hi, hw⟩⟩
  have hS : (T.verts C).card ≤ v := card_verts_le hC
  -- the ideal component at `1_S` has norm `2 · 2^{-|S|}`
  have hcoeff : (∑ s, walsh u₀ s * ((maskAmp W * ε s : ℝ) : ℂ))
      = (((-1) ^ ((T.verts C).card + 1) * 2 / 2 ^ (T.verts C).card : ℝ) : ℂ) := by
    simp only [hε, answer_maskIn hC hx]
    exact walshCoeff_vertMask _ hne
  have hideal : qNormSq (h u₀) = (2 * (1 / 2) ^ (T.verts C).card) ^ 2 := by
    rw [hh]
    simp only
    rw [hcoeff, qNormSq_smul, isQState_powInit (T.isQState_bankInit A) (12 * k), mul_one,
      Complex.normSq_ofReal, coeff_sq]
  -- the success probability is at least the squared norm of the component at `1_S`
  have hprob : qNormSq (g u₀) ≤ (T.maskedFinder A t k).prob x (48 * k * t) (T.verts C) := by
    rw [QAlg.prob, maskedFinder_state]
    change qNormSq (g u₀) ≤ qProb (finderReadout k) (∑ u, embedSig _ (g u)) (T.verts C)
    rw [finderReadout, qProb_sum_embedSig]
    refine le_trans ?_ (single_le_sum (fun u _ => qProb_nonneg _ _ _) (mem_univ u₀))
    rw [hu₀, maskSet_vertMask, qProb_const]
  -- the triangle inequality
  have hsym : qNormSq (h u₀ - g u₀) = qNormSq (g u₀ - h u₀) := by
    simp only [qNormSq_def, Pi.sub_apply]
    exact sum_congr rfl fun y _ => by rw [← Complex.normSq_neg, neg_sub]
  have htri : Real.sqrt (qNormSq (h u₀)) ≤
      Real.sqrt (qNormSq (g u₀)) + Real.sqrt (qNormSq (g u₀ - h u₀)) := by
    have := sqrt_qNormSq_add_le (g u₀) (h u₀ - g u₀)
    rwa [add_sub_cancel, hsym] at this
  set a : ℝ := (1 / 2) ^ v with ha
  have ha0 : 0 ≤ a := by positivity
  have hideal' : 2 * a ≤ Real.sqrt (qNormSq (h u₀)) := by
    rw [hideal, Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS)
      (by norm_num)
  have herr : Real.sqrt (qNormSq (g u₀ - h u₀)) ≤ a / 2 := by
    have h4 : 4 * (1 / 2 : ℝ) ^ k = (a / 2) ^ 2 := by
      rw [hk, ha, pow_add, pow_mul']
      ring
    rw [h4] at hgap
    calc Real.sqrt (qNormSq (g u₀ - h u₀)) ≤ Real.sqrt ((a / 2) ^ 2) := Real.sqrt_le_sqrt hgap
      _ = a / 2 := Real.sqrt_sq (by positivity)
  have hg' : 3 / 2 * a ≤ Real.sqrt (qNormSq (g u₀)) := by linarith
  have hsq : (3 / 2 * a) ^ 2 ≤ qNormSq (g u₀) := by
    have := pow_le_pow_left₀ (by positivity) hg' 2
    rwa [Real.sq_sqrt (qNormSq_nonneg _)] at this
  have ha2 : (3 / 2 * a) ^ 2 = 9 / 4 * (1 / 4 : ℝ) ^ v := by
    rw [mul_pow, ha, ← pow_mul, mul_comm v 2, pow_mul]
    norm_num
  linarith

/-- **The masked finder solves the witness relation** with probability at least `(9/4)·4^{−v}` on
every input with exactly one copy of `H`: after `96(v + 2)t` value queries it outputs the vertex
set of a copy of `H` present in the input. -/
theorem maskedFinder_successProbOn (hE : H.edgeFinset.Nonempty) (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    {x : ι → Bool} (hx : (copies H (T.graph x)).card = 1) :
    9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ successProbOn (T.maskedFinder A t (2 * Fintype.card V + 4))
          (96 * (Fintype.card V + 2) * t) (fun y => y) (T.VertsOut H) x := by
  obtain ⟨C, hC, hu⟩ := exists_uniqueCopy_of_card_eq_one hx
  have hG : successProbOn (T.maskedFinder A t (2 * Fintype.card V + 4))
        (96 * (Fintype.card V + 2) * t) (fun y => y) (T.VertsOut H) x
      = (T.maskedFinder A t (2 * Fintype.card V + 4)).prob x (96 * (Fintype.card V + 2) * t)
          (T.verts C) := by
    rw [successProbOn, QAlg.prob, ← goodProb_eq, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
    refine sum_congr rfl fun r _ => ?_
    simp only [vertsOut_iff_of_uniqueCopy hC hu]
  rw [hG]
  exact T.maskedFinder_prob H hE A t hA hC hu

end Host

/-! ## The comparison map -/

namespace Extra

section ComparisonMap

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The comparison map of a family of per-copy maps** `Φ C` from the negative input register to
the support of `ν_C`: the block of `(C, y)` is `M^{-1/2}` times row `y` of `Φ C`, where `M` is
the number of copies (the generalization of `Quadratic.upsilonOf`). -/
noncomputable def stackMap [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ) :
    Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ :=
  fun cy x => ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ) *
    Φ cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩ x

/-- `√ν(C, y) = M^{-1/2} √ν_C(y)`. -/
private lemma sqrt_posMix_mass [Nonempty (T.Copy H)] (cy : (posMix T H hE Fc q).Supp) :
    Real.sqrt ((posMix T H hE Fc q).mass cy.1)
      = (Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹
        * Real.sqrt ((posDist T H hE Fc q cy.1.1).mass cy.1.2) := by
  have hM : (0 : ℝ) < Fintype.card (T.Copy H) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : (posMix T H hE Fc q).mass cy.1
      = (Fintype.card (T.Copy H) : ℝ)⁻¹ * (posDist T H hE Fc q cy.1.1).mass cy.1.2 := by
    rw [← one_div]
    rfl
  rw [hmass, Real.sqrt_mul (inv_nonneg.mpr hM.le), Real.sqrt_inv]

/-- **Constant preservation**: if every `Φ C` maps `|μ⟩` to `|ν_C⟩`, then the stacked map sends
`|μ⟩` to `|ν⟩`. -/
theorem stackMap_mulVec_ket [Nonempty (T.Copy H)]
    {Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ}
    (hΦ : ∀ C, Φ C *ᵥ (negDist T H hE Fc q).ket = (posDist T H hE Fc q C).ket) :
    stackMap T H hE Fc q Φ *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket := by
  funext cy
  have hrow : (stackMap T H hE Fc q Φ *ᵥ (negDist T H hE Fc q).ket) cy
      = ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ) *
        (Φ cy.1.1 *ᵥ (negDist T H hE Fc q).ket)
            ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩ := by
    simp only [Matrix.mulVec, dotProduct, stackMap, Finset.mul_sum, mul_assoc]
  rw [hrow, hΦ, FinDist.ket, FinDist.ket, sqrt_posMix_mass, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-- A matrix fixing `|μ⟩` fixes it in every power. -/
theorem pow_mulVec_ket_of_mulVec_ket {F : Matrix (negDist T H hE Fc q).Supp
    (negDist T H hE Fc q).Supp ℂ}
    (hF : F *ᵥ (negDist T H hE Fc q).ket = (negDist T H hE Fc q).ket) (b : ℕ) :
    F ^ b *ᵥ (negDist T H hE Fc q).ket = (negDist T H hE Fc q).ket := by
  induction b with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ b ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hF, ih]

/-- **Constant preservation for `Φ_C = P_C F_C^b`** (`hΥ` of the plan's section 4): with the local
map `P_C` of `Subgraph.Local` at a degree `d < m` (`P_C|μ⟩ = |ν_C⟩`, `localMap_mulVec_ket`) and
any `F_C` with `F_C|μ⟩ = |μ⟩`, the stacked map of `f ↦ (P_C F_C^b f)_C` sends `|μ⟩` to `|ν⟩`. -/
theorem stackMap_localMap_mulVec_ket [Nonempty (T.Copy H)] {d : ℕ} (hd : d < H.edgeFinset.card)
    (F : T.Copy H → Matrix (negDist T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ)
    (hF : ∀ C, F C *ᵥ (negDist T H hE Fc q).ket = (negDist T H hE Fc q).ket) (b : ℕ) :
    stackMap T H hE Fc q (fun C => localMap T H hE Fc q C d * F C ^ b) *ᵥ (negDist T H hE Fc q).ket
      = (posMix T H hE Fc q).ket :=
  stackMap_mulVec_ket T H hE Fc q fun C => by
    rw [← Matrix.mulVec_mulVec, pow_mulVec_ket_of_mulVec_ket T H hE Fc q (hF C) b,
      localMap_mulVec_ket T H hE Fc q C hd]

private lemma phaseComm_stackMap_apply [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ)
    (e : ι) (cy : (posMix T H hE Fc q).Supp) (x : (negDist T H hE Fc q).Supp) :
    phaseComm (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (stackMap T H hE Fc q Φ) e cy x
      = ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ) *
        phaseComm (fun y : (posDist T H hE Fc q cy.1.1).Supp => y.1)
          (fun x : (negDist T H hE Fc q).Supp => x.1) (Φ cy.1.1)
          e ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩ x := by
  simp only [phaseComm, readPhase, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    stackMap]
  ring

private lemma phaseComm_stackMap_mul_row [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ)
    (e : ι) (f : JVec (negDist T H hE Fc q).Supp Y) (cy : (posMix T H hE Fc q).Supp) :
    (phaseComm (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (stackMap T H hE Fc q Φ) e * f) cy
      = ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ) •
        (phaseComm (fun y : (posDist T H hE Fc q cy.1.1).Supp => y.1)
          (fun x : (negDist T H hE Fc q).Supp => x.1) (Φ cy.1.1) e * f)
          ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩ := by
  funext a
  simp only [Matrix.mul_apply, phaseComm_stackMap_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The support of `ν` is the disjoint union of the supports of the `ν_C`. -/
private noncomputable def posMixSuppEquiv [Nonempty (T.Copy H)] :
    (posMix T H hE Fc q).Supp ≃ Σ C : T.Copy H, (posDist T H hE Fc q C).Supp where
  toFun cy := ⟨cy.1.1, ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩⟩
  invFun Cy := ⟨(Cy.1, Cy.2.1), (FinDist.mass_pos_mixture_iff _ _ _ _).mpr
    ⟨(one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos) :
        (0 : ℝ) < 1 / Fintype.card (T.Copy H)), Cy.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over the support of `ν` is a sum over `C`, then over the support of `ν_C`. -/
private lemma sum_posMix_supp [Nonempty (T.Copy H)]
    (F : (C : T.Copy H) → (posDist T H hE Fc q C).Supp → ℝ) :
    ∑ cy : (posMix T H hE Fc q).Supp, F cy.1.1 ⟨cy.1.2, posDist_mass_pos_of_posMix T H hE Fc q cy⟩
      = ∑ C, ∑ y, F C y := by
  rw [← Fintype.sum_sigma' F]
  exact Fintype.sum_equiv (posMixSuppEquiv T H hE Fc q) _ _ fun _ => rfl

/-- **The query error splits over the copies**:
`‖(Q⁺ₑΥ − ΥQₑ) f‖² = M⁻¹ ∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ) f‖²`. -/
theorem jNormSq_phaseComm_stackMap [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ)
    (e : ι) (f : JVec (negDist T H hE Fc q).Supp Y) :
    jNormSq (phaseComm (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
        (fun x : (negDist T H hE Fc q).Supp => x.1) (stackMap T H hE Fc q Φ) e * f)
      = (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H,
          jNormSq (phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
            (fun x : (negDist T H hE Fc q).Supp => x.1) (Φ C) e * f) := by
  have hc : Complex.normSq ((Real.sqrt (Fintype.card (T.Copy H) : ℝ))⁻¹ : ℂ)
      = (Fintype.card (T.Copy H) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [jNormSq, Finset.mul_sum]
  simp only [jNormSq, phaseComm_stackMap_mul_row, qNormSq_smul, hc, ← Finset.mul_sum]
  congr 1
  exact sum_posMix_supp T H hE Fc q fun C y =>
    qNormSq ((phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
      (fun x : (negDist T H hE Fc q).Supp => x.1) (Φ C) e * f : JVec
          (posDist T H hE Fc q C).Supp Y) y)

/-- **The comparison bound from per-copy bounds**: if the average over the copies of the per-copy
query errors is at most `αₑ‖f‖² + βₑ‖f‖∞²` on the workspace `Y`, the stacked map satisfies the
library's `CompBound` there. -/
theorem compBound_stackMap [Nonempty (T.Copy H)]
    (Φ : (C : T.Copy H) → Matrix (posDist T H hE Fc q C).Supp (negDist T H hE Fc q).Supp ℂ)
    {α β : ι → ℝ}
    (h : ∀ (e : ι) (f : JVec (negDist T H hE Fc q).Supp Y),
      (Fintype.card (T.Copy H) : ℝ)⁻¹ * ∑ C : T.Copy H,
          jNormSq (phaseComm (fun y : (posDist T H hE Fc q C).Supp => y.1)
            (fun x : (negDist T H hE Fc q).Supp => x.1) (Φ C) e * f)
        ≤ α e * jNormSq f + β e * (negDist T H hE Fc q).infNormSq f) :
    CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2) (fun x => x)
      (stackMap T H hE Fc q Φ) α β Y := fun e f => by
  rw [jNormSq_phaseComm_stackMap]
  exact h e f

end ComparisonMap

/-! ## The planted finding bound -/

section Finding

variable (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj] (hE : H.edgeFinset.Nonempty)
  (Fc : ExtraFamily T H) (q : Density)

/-- **The planted finding bound**, XOR model ([CGZ, Theorem 4.1] with the `v²`-query verifier).
Let `Υ` map `|μ⟩` to `|ν⟩` and satisfy the comparison bound (4.1) with nonnegative `α`, `β` on
the verified workspace. Every `t`-query algorithm outputting a vertex set succeeds under `ν` (it
outputs the vertex set of a copy present in the input) with average probability `σ` satisfying
`√σ ≤ (t + v²)√(sup α + ∑ β)`. -/
theorem finding_bound [Nonempty (T.Copy H)]
    (Υ : Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool (Finset W) X) (t : ℕ)
    (h41 : CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
      (fun x => x) Υ α β (VerWS ι X (Fintype.card V ^ 2))) :
    Real.sqrt ((posMix T H hE Fc q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2) * Real.sqrt ((⨆ e, α e) + ∑ e, β e) := by
  have := Host.nonempty_slot (T := T) hE
  have h := theorem_4_1 (negDist T H hE Fc q) (fun x => x) (posMix T H hE Fc q) (fun cy => cy.2)
    (fun cy o => T.VertsOut H cy.2 o) Υ hΥ hα hβ (T.copyVerifier H)
    (Host.copyVerifier_complete T H hE Fc q) (Host.copyVerifier_sound T H hE Fc q) A t h41
  push_cast at h
  exact h

/-- **The planted finding bound**, value-oracle model: `q` value queries give the factor
`2q + v²`. -/
theorem finding_bound_std [Nonempty (T.Copy H)]
    (Υ : Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool (Finset W) X) (t : ℕ)
    (h41 : CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
      (fun x => x) Υ α β (VerWS ι (Option Bool × X) (Fintype.card V ^ 2))) :
    Real.sqrt ((posMix T H hE Fc q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => T.VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2) * Real.sqrt ((⨆ e, α e) + ∑ e, β e) := by
  have := Host.nonempty_slot (T := T) hE
  -- Keeps instance synthesis for the verified workspace within the size limit.
  let : DecidableEq (Option ι × Option Bool) := inferInstance
  have h := theorem_4_1_std (negDist T H hE Fc q) (fun x => x) (posMix T H hE Fc q) (fun cy => cy.2)
    (fun cy o => T.VertsOut H cy.2 o) Υ hΥ hα hβ (T.copyVerifier H)
    (Host.copyVerifier_complete T H hE Fc q) (Host.copyVerifier_sound T H hE Fc q) A t h41
  push_cast at h
  exact h

/-- **The promised bound.** Let `H` have an edge, and let `A` decide, with error at most `1/3`
in `t` XOR queries, whether a promised input of the host (at most one copy of `H`) contains a
copy of `H`. Let `Υ` map `|μ⟩` to `|ν⟩` and satisfy the comparison bound (4.1) with nonnegative
`α`, `β` on the workspace of the verified finder. Then
`(3/2)·2^{−v} ≤ (192(v + 2)t + v²)·√(sup_e α_e + ∑_e β_e)`: the masked finder, at `96(v + 2)t`
value queries, succeeds under `ν` with average probability at least `(9/4)·4^{−v}`, against the
planted finding bound `finding_bound_std`. -/
theorem promised_finding_bound [Nonempty (T.Copy H)]
    (Υ : Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3))
    (h41 : CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
      (fun x => x) Υ α β
      (VerWS ι (Option Bool × FinderWS ι W X (2 * Fintype.card V + 4)) (Fintype.card V ^ 2))) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((⨆ e, α e) + ∑ e, β e) := by
  have h := finding_bound_std T H hE Fc q Υ hΥ hα hβ (T.maskedFinder A t (2 * Fintype.card V + 4))
    (96 * (Fintype.card V + 2) * t) h41
  have havg : 9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V
      ≤ (posMix T H hE Fc q).avgSuccessProb (T.maskedFinder A t (2 * Fintype.card V + 4))
          (96 * (Fintype.card V + 2) * t) (fun cy => cy.2) (fun cy o => T.VertsOut H cy.2 o) := by
    apply FinDist.le_avgSuccessProb_of_forall
    rintro ⟨C, y⟩ hmass
    exact T.maskedFinder_successProbOn H hE A t hA
      (card_copies_posDist T H hE Fc q C ⟨y, ((FinDist.mass_pos_mixture_iff _ _ C y).1 hmass).2⟩)
  have hsq : 3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ Real.sqrt ((posMix T H hE Fc q).avgSuccessProb (T.maskedFinder A t (2 * Fintype.card V + 4))
          (96 * (Fintype.card V + 2) * t) (fun cy => cy.2) (fun cy o => T.VertsOut H cy.2 o)) := by
    have h94 : Real.sqrt (9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V)
        = 3 / 2 * (1 / 2) ^ Fintype.card V := by
      rw [show (9 / 4 * (1 / 4 : ℝ) ^ Fintype.card V) = (3 / 2 * (1 / 2) ^ Fintype.card V) ^ 2 by
        rw [mul_pow, ← pow_mul, mul_comm (Fintype.card V) 2, pow_mul]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [← h94]
    exact Real.sqrt_le_sqrt havg
  refine hsq.trans (h.trans (le_of_eq ?_))
  push_cast
  ring

/-- **The promised bound with a workspace-uniform comparison bound**: the form in which the query
bound of S4 will be proved (for every finite workspace, gap h of the plan). -/
theorem promised_finding_bound_of_forall [Nonempty (T.Copy H)]
    (Υ : Matrix (posMix T H hE Fc q).Supp (negDist T H hE Fc q).Supp ℂ)
    (hΥ : Υ *ᵥ (negDist T H hE Fc q).ket = (posMix T H hE Fc q).ket) {α β : ι → ℝ}
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (h41 : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      CompBound (negDist T H hE Fc q) (fun cy : (posMix T H hE Fc q).Supp => cy.1.2)
          (fun x => x) Υ α β Y)
    (A : QAlg ι Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : T.Promised H => x.1)
      (fun x => answer H (T.graph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * Real.sqrt ((⨆ e, α e) + ∑ e, β e) :=
  promised_finding_bound T H hE Fc q Υ hΥ hα hβ A t hA (h41 _)

end Finding

end Extra

empty_family stackMap stackMap_mulVec_ket pow_mulVec_ket_of_mulVec_ket stackMap_localMap_mulVec_ket
  jNormSq_phaseComm_stackMap compBound_stackMap finding_bound finding_bound_std
  promised_finding_bound promised_finding_bound_of_forall

end QuantumQueryProblems.FourCycle.Subgraph
