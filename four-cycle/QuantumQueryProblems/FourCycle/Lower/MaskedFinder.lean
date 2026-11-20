import QuantumQueryProblems.FourCycle.Lower.Masks
import QuantumQueryComplexity.Quantum.RobustSearch.Defs

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option synthInstance.maxSize 1600

/-!
# A finder from a promised decider, at constant query cost

Milestone 6 of the plan. Let `A` be an XOR-oracle algorithm on the square instance
`I = Fin n × Fin n` that decides, with error at most `1/3` in `t` queries, whether a promised
input (at most one rectangle, `Promised n`) contains a rectangle. `maskedFinder A t` is an
actual value-oracle algorithm with a finite workspace that, run for `672t` queries, outputs the
rectangle of every input with exactly one rectangle with probability at least `49/4096`
(`maskedFinder_prob`, `maskedFinder_successProbOn`).

**The construction.** Masks `s : Vert n → Bool` are held coherently in a sector register.
1. *One mask.* `A.restrictIdx (maskIdx s)` runs `A` on the masked input `maskIn s x`, reading a
   surviving edge from the oracle and an erased edge as a known zero, with `t` queries
   (`QAlg.restrictIdx`, `xorSuccessProbOn_restrictIdx`). `QAlg.simToStd` turns it into a value
   algorithm with `2t` queries (`maskDecider`, `maskRoutine`). All masks have the same initial
   vector and readout (`maskDecider_init`, `maskDecider_readout`).
2. *Amplify, sign, uncompute.* `powRoutine` runs 168 = 12·14 copies, the majority of the 168
   answers is wrong with probability at most `2^{-14}` (`maj_twelve_le`), `signMat` flips the sign
   of the states whose majority is `true`, and `QRoutine.conjFixed` uncomputes the copies
   (`signedRoutine`, `2 · 168 · 2t = 672t` queries, `signedRoutine_len`).
3. *Select coherently.* `QRoutine.sig` runs, on the sector of mask `s`, the signed routine of `s`.
   All of them have the same length `672t`, so one invocation costs `672t` queries; the number of
   masks only affects the workspace.
4. *Read.* The initial state is the uniform superposition of the masks, each with the 168 clean
   copies (`finderInit`). After the selection, the Walsh transform of the mask register
   (`maskWalsh`, input-independent) is applied, the mask is measured and decoded into a rectangle
   (`finderReadout`).

**The analysis.** Let `C` be the only rectangle of `x`, and `S = V(C)`. On mask `s` the correct
answer is `a_S(s) = ∏_{v∈S} s_v` (`hasRect_maskIn`), and the masked input is promised. In the
sector of `s` the state is within `2 · 2^{-7}` of `(−1)^{a_S(s)}` times the clean initial vector
(`qNormSq_signedRun_sub_le`). The sectors are orthogonal, so the whole state is within `2^{-6}`
of the ideal state `∑_s M^{-1/2}(−1)^{a_S(s)} |s⟩ ⊗ η`; the Walsh transform is unitary, and the
ideal state's Walsh coefficient at `1_S` is `−1/8` (`walshCoeff_rectMask`). The mask `1_S` decodes
to `C` (`decode_rectMask`), so the finder outputs `C` with probability at least
`(1/8 − 1/64)² = 49/4096`.
-/

namespace QuantumQueryProblems.FourCycle

open QuantumQueryComplexity Finset
open scoped Matrix

variable {n : ℕ}

/-! ## The Walsh transform of the mask register -/

section MaskWalsh

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The basis of the masked workspace, split as (mask, the rest). -/
private def maskEquiv :
    QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V) ≃ Mask n × QBasis (Fin n × Fin n) Bool V where
  toFun p := (p.2.2.1, (p.1, p.2.1, p.2.2.2))
  invFun y := (y.2.1, y.2.2.1, ⟨y.1, y.2.2.2⟩)
  left_inv := by rintro ⟨k, c, s, v⟩; rfl
  right_inv := by rintro ⟨s, k, c, v⟩; rfl

/-- **The Walsh transform of the mask register**, the identity on the other registers. -/
noncomputable def maskWalsh :
    Matrix (QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V))
      (QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V)) ℂ :=
  (Matrix.blockDiagonal fun _ : QBasis (Fin n × Fin n) Bool V =>
    (walsh : Matrix (Mask n) (Mask n) ℂ)).submatrix maskEquiv maskEquiv

theorem maskWalsh_mem_unitaryGroup :
    (maskWalsh : Matrix (QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V))
      (QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V)) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, maskWalsh,
    Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose,
    Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rw [show (fun _ : QBasis (Fin n × Fin n) Bool V =>
      (walsh : Matrix (Mask n) (Mask n) ℂ)ᴴ * walsh)
    = (1 : QBasis (Fin n × Fin n) Bool V → Matrix (Mask n) (Mask n) ℂ) from
      funext fun _ => conjTranspose_mul_self_of_unitary walsh_mem_unitaryGroup,
    Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

/-- A superposition over the mask sectors, read at a point of the sector `s`. -/
private lemma sum_embedSig_apply (f : Mask n → QBasis (Fin n × Fin n) Bool V → ℂ) (s : Mask n)
    (r : QBasis (Fin n × Fin n) Bool V) :
    (∑ s', embedSig (W := fun _ : Mask n => V) s' (f s')) (r.1, r.2.1, ⟨s, r.2.2⟩) = f s r :=
  sum_embedSig_symm_mk (W := fun _ : Mask n => V) f s r

/-- **The Walsh transform on the mask sectors**: the component of mask `u` becomes
`∑_s walsh(u, s) f_s`. -/
theorem maskWalsh_mulVec_sum (f : Mask n → QBasis (Fin n × Fin n) Bool V → ℂ) :
    maskWalsh *ᵥ (∑ s, embedSig (W := fun _ : Mask n => V) s (f s))
      = ∑ u, embedSig (W := fun _ : Mask n => V) u (∑ s, walsh u s • f s) := by
  funext p
  obtain ⟨k, c, u, v⟩ := p
  rw [maskWalsh, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
    show maskEquiv (k, c, (⟨u, v⟩ : Σ _ : Mask n, V)) = (u, (k, c, v)) from rfl,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [show ((k, c, (⟨u, v⟩ : Σ _ : Mask n, V)) : QBasis (Fin n × Fin n) Bool (Σ _ : Mask n, V))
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

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The workspace of one copy of the masked decider. -/
abbrev BankWS (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] : Type :=
  Option Bool × QBasis (Fin n × Fin n) Bool W

/-- **The decider on mask `s`**: `A` restricted to the edges whose endpoints `s` keeps (erased
edges are known zeros), simulated with the value oracle at two queries per query. -/
noncomputable def maskDecider (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    QAlg (Fin n × Fin n) Bool Bool (BankWS n W) :=
  (A.restrictIdx (maskIdx s)).simToStd t

/-- Its `2t` value queries, as a routine. -/
noncomputable def maskRoutine (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    QRoutine (Fin n × Fin n) Bool (BankWS n W) :=
  ⟨2 * t, (maskDecider A t s).step, (maskDecider A t s).step_unitary⟩

/-- The initial vector shared by all mask deciders. -/
noncomputable def bankInit (A : QAlg (Fin n × Fin n) Bool Bool W) :
    QBasis (Fin n × Fin n) Bool (BankWS n W) → ℂ :=
  (maskDecider A 0 fun _ => true).init

/-- The readout shared by all mask deciders. -/
noncomputable def bankReadout (A : QAlg (Fin n × Fin n) Bool Bool W) :
    QBasis (Fin n × Fin n) Bool (BankWS n W) → Bool :=
  (maskDecider A 0 fun _ => true).readout

/-- All mask sectors start from the same vector. -/
theorem maskDecider_init (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    (maskDecider A t s).init = bankInit A := rfl

/-- All mask sectors use the same readout. -/
theorem maskDecider_readout (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    (maskDecider A t s).readout = bankReadout A := rfl

theorem isQState_bankInit (A : QAlg (Fin n × Fin n) Bool Bool W) : IsQState (bankInit A) :=
  (maskDecider A 0 fun _ => true).init_isQState

private lemma maskRoutine_run (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n)
    (x : Fin n × Fin n → Bool) :
    (maskRoutine A t s).run x *ᵥ bankInit A = (maskDecider A t s).state x (2 * t) := by
  rw [state_eq_runUpto2 (maskDecider A t s) (2 * t) x (2 * t)]
  rfl

/-- The mask decider on `x` behaves as `A` on the masked input `maskIn s x`. -/
private lemma qProb_maskDecider (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n)
    (x : Fin n × Fin n → Bool) (b : Bool) :
    qProb (bankReadout A) ((maskDecider A t s).state x (2 * t)) b
      = qProb A.readout (xorState A (maskIn s x) t) b := by
  have h := successProbOn_simToStd (A.restrictIdx (maskIdx s)) t
    (fun y : Fin n × Fin n → Bool => y) (fun _ o => o = b) x
  rw [xorSuccessProbOn_restrictIdx] at h
  simp only [successProbOn, xorSuccessProbOn, goodProb_eq, padRead_maskIdx] at h
  exact h

private lemma qProb_not_le {H : Type} [Fintype H] [DecidableEq H] {rd : H → Bool} {ψ : H → ℂ}
    (hψ : IsQState ψ) {b : Bool} (h : 1 - 1 / 3 ≤ qProb rd ψ b) : qProb rd ψ (!b) ≤ 1 / 3 := by
  have hsum := sum_qProb_eq_one hψ rd
  rw [Fintype.sum_bool] at hsum
  cases b
  · simp only [Bool.not_false]
    linarith
  · simp only [Bool.not_true]
    linarith

/-! ## Amplify, sign, uncompute -/

/-- **The signed routine of mask `s`**: run 168 copies of the mask decider, flip the sign of the
states whose majority answer is `true`, and run the copies backwards. -/
noncomputable def signedRoutine (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    QRoutine (Fin n × Fin n) Bool (PowWork (Fin n × Fin n) Bool (BankWS n W) 168) :=
  (powRoutine (maskRoutine A t s) 168).conjFixed (signMat (majReadout (bankReadout A) 168))
    (signMat_mem_unitaryGroup _)

/-- **`2 · 168 · 2t = 672t` queries.** -/
theorem signedRoutine_len (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) (s : Mask n) :
    (signedRoutine A t s).len = 672 * t := by
  rw [signedRoutine, QRoutine.conjFixed_len, powRoutine_len]
  change 2 * (168 * (2 * t)) = 672 * t
  ring

/-- Flipping the sign of the `f = true` states moves `ψ` by `2√(Pr[f ≠ b])` away from
`(−1)^b ψ`. -/
private lemma qNormSq_signMat_sub {V : Type} [Fintype V] [DecidableEq V]
    (f : QBasis (Fin n × Fin n) Bool V → Bool) (ψ : QBasis (Fin n × Fin n) Bool V → ℂ)
    (b : Bool) :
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

/-- **One mask sector.** If `A` decides the promised inputs with error `1/3` and `x` is promised,
the signed routine of mask `s` maps the 168 clean copies `η` to within squared distance
`4 · 2^{-14}` of `(−1)^{a} η`, where `a` is the answer on the masked input. -/
theorem qNormSq_signedRun_sub_le (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1) (1 / 3))
    {x : Fin n × Fin n → Bool} (hx : #(presentRects x) ≤ 1) (s : Mask n) :
    qNormSq ((signedRoutine A t s).run x *ᵥ powInit (bankInit A) 168
        - ((bsign (hasRect (maskIn s x)) : ℝ) : ℂ) • powInit (bankInit A) 168)
      ≤ 4 * (1 / 2) ^ 14 := by
  set P := (powRoutine (maskRoutine A t s) 168).run x with hP
  set η := powInit (bankInit A) 168 with hη
  set b := hasRect (maskIn s x) with hb
  set ψ := (maskDecider A t s).state x (2 * t) with hψ
  have hPu : P ∈ Matrix.unitaryGroup _ ℂ := QRoutine.run_mem_unitaryGroup _ x
  have hPη : P *ᵥ η = powInit ψ 168 := by
    rw [hP, hη, powRoutine_run, maskRoutine_run]
  -- the masked input is promised, so `A` answers it correctly with probability `≥ 2/3`
  have hcorr : 1 - 1 / 3 ≤ qProb (bankReadout A) ψ b := by
    rw [hψ, qProb_maskDecider]
    exact hA ⟨maskIn s x, (card_presentRects_maskIn_le s x).trans hx⟩
  have hwrong : qProb (bankReadout A) ψ (!b) ≤ 1 / 3 :=
    qProb_not_le ((maskDecider A t s).state_isQState x (2 * t)) hcorr
  have hmaj := maj_twelve_le (bankReadout A) ((maskDecider A t s).state_isQState x (2 * t)) b
    hwrong 14
  rw [show 12 * 14 = 168 from rfl] at hmaj
  -- move the error through the uncomputation
  have hrun : (signedRoutine A t s).run x = Pᴴ * (signMat (majReadout (bankReadout A) 168) * P) :=
    QRoutine.conjFixed_run _ _ _ x
  have hsplit : (signedRoutine A t s).run x *ᵥ η - ((bsign b : ℝ) : ℂ) • η
      = Pᴴ *ᵥ (signMat (majReadout (bankReadout A) 168) *ᵥ powInit ψ 168
          - ((bsign b : ℝ) : ℂ) • powInit ψ 168) := by
    rw [hrun, Matrix.mulVec_sub, Matrix.mulVec_smul, ← hPη, Matrix.mulVec_mulVec η Pᴴ P,
      conjTranspose_mul_self_of_unitary hPu, Matrix.one_mulVec]
    simp only [Matrix.mulVec_mulVec]
  rw [hsplit, qNormSq_mulVec (conjTranspose_mem_qUnitary hPu), qNormSq_signMat_sub]
  linarith

/-! ## The finder -/

/-- The finder's workspace: a mask register, with 168 copies of the decider's workspace in each
mask sector. -/
abbrev FinderWS (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] : Type :=
  Σ _ : Mask n, PowWork (Fin n × Fin n) Bool (BankWS n W) 168

/-- Decidable equality on the finder's workspace, found once with `W` abstract. When `W` is a
concrete nested type (for example the workspace of a converted read-all decider), the default
instance search can otherwise run out of budget on `DecidableEq (FinderWS n W)`, which
`(maskedFinder A t).prob` needs. -/
instance instDecidableEqFinderWS : DecidableEq (FinderWS n W) := inferInstance

/-- **The finder's schedule**: coherent selection of the signed routines over the masks, then the
Walsh transform of the mask register. `672t` queries. -/
noncomputable def finderRoutine (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) :
    QRoutine (Fin n × Fin n) Bool (FinderWS n W) :=
  (QRoutine.sig (W := fun _ : Mask n => PowWork (Fin n × Fin n) Bool (BankWS n W) 168)
      (672 * t) (signedRoutine A t)).comp
    (QRoutine.ofUnitary maskWalsh maskWalsh_mem_unitaryGroup)

theorem finderRoutine_len (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) :
    (finderRoutine A t).len = 672 * t := rfl

/-- **The finder's initial state**: the uniform superposition of the masks, with the 168 clean
copies in every sector. -/
noncomputable def finderInit (A : QAlg (Fin n × Fin n) Bool Bool W) :
    QBasis (Fin n × Fin n) Bool (FinderWS n W) → ℂ :=
  ∑ s, embedSig (W := fun _ : Mask n => PowWork (Fin n × Fin n) Bool (BankWS n W) 168) s
    (((maskAmp n : ℝ) : ℂ) • powInit (bankInit A) 168)

theorem isQState_finderInit (A : QAlg (Fin n × Fin n) Bool Bool W) : IsQState (finderInit A) := by
  have hq : qNormSq (powInit (bankInit A) 168) = 1 := isQState_powInit (isQState_bankInit A) 168
  rw [IsQState, finderInit, qNormSq_sum_embedSig]
  simp_rw [qNormSq_smul, hq, mul_one, Complex.normSq_ofReal]
  rw [sum_const, card_univ, nsmul_eq_mul, card_mul_maskAmp_sq]

/-- **The finder's readout**: decode the mask register. -/
def finderReadout : QBasis (Fin n × Fin n) Bool (FinderWS n W) → Option (Rect (Fin n) (Fin n)) :=
  sigReadout (W := fun _ : Mask n => PowWork (Fin n × Fin n) Bool (BankWS n W) 168)
    fun u _ => decode u

/-- **The masked finder.** From an XOR-oracle decider `A` for the promised inputs, a
value-oracle algorithm with a finite workspace that is run for `672t` queries and outputs a
rectangle (or `none`). -/
noncomputable def maskedFinder (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ) :
    QAlg (Fin n × Fin n) Bool (Option (Rect (Fin n) (Fin n))) (FinderWS n W) :=
  (finderRoutine A t).toAlg (finderInit A) (isQState_finderInit A) finderReadout

/-! ## The analysis -/

/-- The finder's final state, sector by sector. -/
private lemma maskedFinder_state (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (x : Fin n × Fin n → Bool) :
    (maskedFinder A t).state x (672 * t)
      = ∑ u, embedSig (W := fun _ : Mask n => PowWork (Fin n × Fin n) Bool (BankWS n W) 168) u
          (∑ s, walsh u s • ((signedRoutine A t s).run x *ᵥ
            (((maskAmp n : ℝ) : ℂ) • powInit (bankInit A) 168))) := by
  rw [← finderRoutine_len A t, maskedFinder, QRoutine.toAlg_state_len, finderRoutine,
    QRoutine.comp_run, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec, finderInit,
    QRoutine.sig_run_mulVec_sum (signedRoutine_len A t), maskWalsh_mulVec_sum]

/-- A readout that is constant on a vector announces its value with probability the squared
norm. -/
private lemma qProb_const {H O : Type} [Fintype H] [DecidableEq O] (o : O) (ψ : H → ℂ) :
    qProb (fun _ => o) ψ o = qNormSq ψ := by
  simp [qProb, qNormSq_def]

/-- **The masked finder's success.** If `A` decides the promised inputs with error at most `1/3`
in `t` XOR queries, then on every input `x` whose only rectangle is `C`, `maskedFinder A t`
outputs `C` after `672t` value queries with probability at least `49/4096`. -/
theorem maskedFinder_prob (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1) (1 / 3))
    {x : Fin n × Fin n → Bool} {C : Rect (Fin n) (Fin n)} (hC : ∀ C', C'.Present x ↔ C' = C) :
    49 / 4096 ≤ (maskedFinder A t).prob x (672 * t) (some C) := by
  have hx : #(presentRects x) ≤ 1 := by
    refine card_le_one.mpr fun C₁ h₁ C₂ h₂ => ?_
    simp only [presentRects, mem_filter, mem_univ, true_and] at h₁ h₂
    rw [(hC C₁).mp h₁, (hC C₂).mp h₂]
  set η := powInit (bankInit A) 168 with hη
  set c : ℂ := ((maskAmp n : ℝ) : ℂ) with hc
  set G := fun s : Mask n => (signedRoutine A t s).run x with hG
  set ε := fun s : Mask n => bsign (hasRect (maskIn s x)) with hε
  set u₀ := rectMask C with hu₀
  -- the final components and the ideal ones
  set g := fun u : Mask n => ∑ s, walsh u s • (G s *ᵥ (c • η)) with hg
  set h := fun u : Mask n => (∑ s, walsh u s * ((maskAmp n * ε s : ℝ) : ℂ)) • η with hh
  -- the per-sector errors
  set d := fun s : Mask n => G s *ᵥ (c • η) - ((maskAmp n * ε s : ℝ) : ℂ) • η with hd
  have hdiff : ∀ u, ∑ s, walsh u s • d s = g u - h u := fun u => by
    simp only [hd, hg, hh, smul_sub, sum_sub_distrib, smul_smul, ← sum_smul]
  -- total error `≤ 4 · 2^{-14}`, by sector orthogonality and unitarity
  have hd_le : ∀ s, qNormSq (d s) ≤ maskAmp n * maskAmp n * (4 * (1 / 2) ^ 14) := fun s => by
    have hds : d s = c • (G s *ᵥ η - ((ε s : ℝ) : ℂ) • η) := by
      simp only [hd, Matrix.mulVec_smul, smul_sub, smul_smul, hc, Complex.ofReal_mul]
    rw [hds, qNormSq_smul, hc, Complex.normSq_ofReal]
    exact mul_le_mul_of_nonneg_left (qNormSq_signedRun_sub_le A t hA hx s)
      (mul_self_nonneg _)
  have htotal : ∑ u, qNormSq (g u - h u) ≤ 4 * (1 / 2) ^ 14 := by
    have h1 : ∑ u, qNormSq (g u - h u)
        = ∑ s, qNormSq (d s) := by
      rw [← qNormSq_sum_embedSig (W := fun _ : Mask n =>
          PowWork (Fin n × Fin n) Bool (BankWS n W) 168) (fun u => g u - h u)]
      simp_rw [← hdiff]
      rw [← maskWalsh_mulVec_sum, qNormSq_mulVec maskWalsh_mem_unitaryGroup,
        qNormSq_sum_embedSig]
    rw [h1]
    calc ∑ s, qNormSq (d s) ≤ ∑ _s : Mask n, maskAmp n * maskAmp n * (4 * (1 / 2) ^ 14) :=
          sum_le_sum fun s _ => hd_le s
      _ = 4 * (1 / 2) ^ 14 := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, card_mul_maskAmp_sq, one_mul]
  have hgap : qNormSq (g u₀ - h u₀) ≤ 4 * (1 / 2) ^ 14 :=
    le_trans (single_le_sum (fun u _ => qNormSq_nonneg (g u - h u)) (mem_univ u₀)) htotal
  -- the ideal component at `1_S` has norm `1/8`
  have hcoeff : (∑ s, walsh u₀ s * ((maskAmp n * ε s : ℝ) : ℂ)) = -1 / 8 := by
    simp only [hε, hasRect_maskIn hC]
    exact walshCoeff_rectMask C
  have hideal : qNormSq (h u₀) = 1 / 64 := by
    rw [hh]
    simp only
    rw [hcoeff, qNormSq_smul, isQState_powInit (isQState_bankInit A) 168, mul_one]
    norm_num [Complex.normSq_apply]
  -- the success probability is at least the squared norm of the component at `1_S`
  have hprob : qNormSq (g u₀) ≤ (maskedFinder A t).prob x (672 * t) (some C) := by
    rw [QAlg.prob, maskedFinder_state]
    change qNormSq (g u₀) ≤ qProb finderReadout (∑ u, embedSig _ (g u)) (some C)
    rw [finderReadout, qProb_sum_embedSig]
    refine le_trans ?_ (single_le_sum (fun u _ => qProb_nonneg _ _ _) (mem_univ u₀))
    rw [hu₀, decode_rectMask, qProb_const]
  -- the triangle inequality
  have hsym : qNormSq (h u₀ - g u₀) = qNormSq (g u₀ - h u₀) := by
    simp only [qNormSq_def, Pi.sub_apply]
    exact sum_congr rfl fun y _ => by rw [← Complex.normSq_neg, neg_sub]
  have htri : Real.sqrt (qNormSq (h u₀)) ≤
      Real.sqrt (qNormSq (g u₀)) + Real.sqrt (qNormSq (g u₀ - h u₀)) := by
    have := sqrt_qNormSq_add_le (g u₀) (h u₀ - g u₀)
    rwa [add_sub_cancel, hsym] at this
  have h18 : Real.sqrt (qNormSq (h u₀)) = 1 / 8 := by
    rw [hideal, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h164 : Real.sqrt (qNormSq (g u₀ - h u₀)) ≤ 1 / 64 := by
    rw [show (1 / 64 : ℝ) = Real.sqrt ((1 / 64) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hg : 7 / 64 ≤ Real.sqrt (qNormSq (g u₀)) := by linarith
  have hsq : (7 / 64 : ℝ) ^ 2 ≤ qNormSq (g u₀) := by
    have := pow_le_pow_left₀ (by norm_num) hg 2
    rwa [Real.sq_sqrt (qNormSq_nonneg _)] at this
  linarith

/-- **The masked finder solves the witness relation** with probability at least `49/4096` on
every input with exactly one rectangle (exactly one four-cycle of `bipGraph x`): it outputs
`some C` for a rectangle `C` present in `x`. -/
theorem maskedFinder_successProbOn (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1) (1 / 3))
    {x : Fin n × Fin n → Bool} (hx : #(presentRects x) = 1) :
    49 / 4096 ≤ successProbOn (maskedFinder A t) (672 * t) (fun y => y)
      (fun y o => ∃ C : Rect (Fin n) (Fin n), o = some C ∧ C.Present y) x := by
  obtain ⟨C, hCx⟩ := card_eq_one.mp hx
  have hC : ∀ C', C'.Present x ↔ C' = C := fun C' => by
    rw [← mem_singleton, ← hCx]
    simp [presentRects]
  have hrel : (fun o : Option (Rect (Fin n) (Fin n)) =>
      ∃ C' : Rect (Fin n) (Fin n), o = some C' ∧ C'.Present x) = fun o => o = some C := by
    funext o
    apply propext
    constructor
    · rintro ⟨C', rfl, hC'⟩
      rw [(hC C').mp hC']
    · rintro rfl
      exact ⟨C, rfl, (hC C).mpr rfl⟩
  rw [successProbOn]
  simp only [hrel, goodProb_eq]
  exact maskedFinder_prob A t hA hC

end QuantumQueryProblems.FourCycle
