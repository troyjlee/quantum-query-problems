import QuantumQueryProblems.FourCycle

/-!
# Statement checks: the endpoints of milestone S5 of the subgraph plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/SubgraphEndpoints.lean

Each `example` restates a statement of the endpoint part of milestone S5 of
`four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (`Subgraph.Parameters` and `Subgraph.Main`) in full
and proves it by the library theorem, so that a change of statement fails this file. The planting
exponent `thetaS`, the constant `squareConst` and the parameter hypotheses `QuadParams` are pinned
by `rfl` (the last field by field). The endpoints are restated a second time with nothing
abbreviated: the patterns as `completeBipartiteGraph`, the promise as the subtype of inputs with
at most one copy, the reads and the error as in the library.

* the parameters: `θ = (v − 2)/(m − 1)`, `r(H, 2) = 1 + (1 − θ)/4`, `K_H`, `θ ≥ 0`, a density
  `p = κ⁴ n^{−θ}`, `D = np = u⁴`, `R = u³`, `D^{−1/2} = u^{−2}`, `n u = κ n^r`, the square root of
  the closing bound, and the threshold helpers (`(k + 1)^e ≤ 2k^e`, a polynomial in `⌈log₂ n⌉`
  against `n`, roots, the moment and degree thresholds);
* the planted finding bound: the contract of section 4 at the parameters (constant preservation,
  nonnegative coefficients, `CompBound` on every finite workspace and the closing bound), the
  planted finding bound in both oracle models, and the promised square bound
  `(3/2)·2^{−v} ≤ (192(v + 2)t + v²) √K_H/(κ n^r)`;
* the arithmetic of the endpoints: `3^{p/q} ≤ 7/2`, the absorption of the verifier cost, and
  `N^r ≤ (7/2)⌊N/2⌋^r`;
* `K₂,₃` and `K₃,₃`: the vertex counts, `θ`, the overlap gaps `1/5` and `1/2`, the parameters for
  all large `n`, `√K_H`, the `BipLowerBound` forms, and the four forms of each endpoint, with the
  exponents `expo K23 2 = 11/10` and `expo K33 2 = 9/8`;
* `C₄`: the three derived forms of S0's restatement;
* the release checks: yes and no inputs above `N₀` in every form, and the plan's proposed numerals
  (`N₀ = 10³⁰⁰`, `C = 10⁶⁰`, `2C` for the value oracle) as consequences of the proved ones, in all
  four forms for both patterns.
-/

open QuantumQueryComplexity QuantumQueryComplexity.Plain
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density bipGraph)
open QuantumQueryProblems.FourCycle.Lower (adjRead liftBip)
open QuantumQueryProblems.FourCycle.Plain (OffDiag offRead)
open scoped Matrix

/-! ## The definitions -/

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    thetaS H = ((Fintype.card V : ℝ) - 2) / ((H.edgeFinset.card : ℝ) - 1) :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    squareConst H
      = closingConst H (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ))⁻¹ :=
  rfl

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (κ γ : ℝ) (n : ℕ) :
    QuadParams H κ γ n ↔
      (3 ≤ H.edgeFinset.card ∧ OverlapGap H (thetaS H) γ ∧ 0 < κ
        ∧ 2 ^ (H.edgeFinset.card + Fintype.card V + 1) * (Fintype.card V : ℝ) ^ Fintype.card V
            * κ ^ 4 ≤ 1
        ∧ momentConst H (κ ^ 4) ≤ 1 / 10 ∧ 2 * Fintype.card V ≤ n
        ∧ ((Fintype.card V * momentOrder 8 n : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ γ
        ∧ 9 * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ((1 - thetaS H) / 4)) ^ 4) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩⟩

/-! ## The parameters -/

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    expo H 2 = 1 + (1 - thetaS H) / 4 :=
  expo_two_eq H

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    squareConst H
      = (3 * 10 ^ 7 + 10 ^ 9 * (Fintype.card V : ℝ) ^ 4) * 2 ^ H.edgeFinset.card
        * 2 ^ Fintype.card V * (Fintype.card V : ℝ) ^ 6
        * (2 ^ Fintype.card V * ((Fintype.card V).factorial : ℝ)) :=
  squareConst_eq H

example {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    0 ≤ squareConst H :=
  squareConst_nonneg H

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InterpHyp H 2) (hm : 3 ≤ H.edgeFinset.card) : 0 ≤ thetaS H :=
  thetaS_nonneg hH hm

example {κ θ : ℝ} (hκ : 0 < κ) (hκ2 : κ ^ 4 ≤ 1 / 2) (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : Density, q.p = κ ^ 4 * (n : ℝ) ^ (-θ) :=
  exists_density hκ hκ2 hθ hn

example {κ θ : ℝ} {n : ℕ} (hn : 1 ≤ n) {q : Density} (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    (n : ℝ) * q.p = (κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 4 :=
  n_mul_p_eq hn hq

example {κ θ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    radiusS n q = (κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 3 :=
  radiusS_eq hκ hn hq

example {κ θ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2) = ((κ * (n : ℝ) ^ ((1 - θ) / 4)) ^ 2)⁻¹ :=
  n_mul_p_rpow_eq hκ hn hq

example (κ θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (κ * (n : ℝ) ^ ((1 - θ) / 4)) = κ * (n : ℝ) ^ (1 + (1 - θ) / 4) :=
  mul_scale_eq κ θ hn

example {K κ θ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) {q : Density}
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-θ)) :
    Real.sqrt (K * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * q.p) ^ (-(1 : ℝ) / 2)))
      = Real.sqrt K / (κ * (n : ℝ) ^ (1 + (1 - θ) / 4)) :=
  sqrt_closing_eq hK hκ hn hq

/-! ## The thresholds -/

example {k e : ℕ} (hk : 0 < k) (he : 2 * e ≤ k) : (k + 1) ^ e ≤ 2 * k ^ e :=
  succ_pow_le_two_mul_pow hk he

example {a e k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (he : 2 * e ≤ k₀) (h0 : (a * k₀) ^ e ≤ 2 ^ (k₀ - 1))
    (hn : 2 ^ k₀ ≤ n) : (a * Nat.clog 2 n) ^ e ≤ n :=
  pow_mul_clog_le hk₀ he h0 hn

example {s x : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) (h : s ^ k ≤ x) :
    s ≤ x ^ ((1 : ℝ) / k) :=
  le_rpow_of_pow_le hs hk h

example {v g k₀ n : ℕ} (hg : 0 < g) (hk₀ : 1 ≤ k₀) (he : 2 * (v * g) ≤ k₀)
    (h0 : (v * 11 * k₀) ^ (v * g) ≤ 2 ^ (k₀ - 1)) (hn : 2 ^ k₀ ≤ n) :
    ((v * momentOrder 8 n : ℕ) : ℝ) ^ v ≤ (n : ℝ) ^ ((1 : ℝ) / g) :=
  moment_threshold hg hk₀ he h0 hn

example {κ ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n)
    (h : 9 / ρ + 3 ≤ κ ^ 4 * ((n : ℝ) ^ ρ) ^ 3) :
    9 * Real.log n + Real.log 4 ≤ (κ * (n : ℝ) ^ ρ) ^ 4 :=
  degree_threshold hρ hn h

/-! ## The planted finding bound and the promised square bound -/

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ} (hP : QuadParams H κ γ n)
    (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)] (q : Density)
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) :
    upsilonS (Host.square n) hE q (radiusS n q) *ᵥ (negDist (Host.square n) H hE q).ket
        = (posMix (Host.square n) H hE q).ket
      ∧ 0 ≤ alphaS (Host.square n) H q (radiusS n q)
      ∧ 0 ≤ betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹
      ∧ (∀ (Y : Type) [Fintype Y] [DecidableEq Y],
          CompBound (negDist (Host.square n) H hE q)
            (fun cy : (posMix (Host.square n) H hE q).Supp => cy.1.2) (fun x => x)
            (upsilonS (Host.square n) hE q (radiusS n q))
            (fun _ => alphaS (Host.square n) H q (radiusS n q))
            (fun _ => betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹) Y)
      ∧ Real.sqrt ((⨆ _e : Fin n × Fin n, alphaS (Host.square n) H q (radiusS n q))
          + ∑ _e : Fin n × Fin n,
            betaS (Host.square n) H ((Fintype.card V : ℝ) * n) ((n : ℝ) ^ 8)⁻¹)
        ≤ Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2) :=
  quad_contract hH col hP hE q hq

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ} (hP : QuadParams H κ γ n)
    (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)] (q : Density)
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool (Finset (Fin n ⊕ Fin n)) X) (t : ℕ) :
    Real.sqrt ((posMix (Host.square n) H hE q).avgXorSuccessProb A t (fun cy => cy.2)
        (fun cy o => (Host.square n).VertsOut H cy.2 o))
      ≤ ((t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) :=
  finding_bound_quad hH col hP hE q hq A t

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ} (hP : QuadParams H κ γ n)
    (hE : H.edgeFinset.Nonempty) [Nonempty ((Host.square n).Copy H)] (q : Density)
    (hq : q.p = κ ^ 4 * (n : ℝ) ^ (-thetaS H)) {X : Type} [Fintype X] [DecidableEq X]
    (A : QAlg (Fin n × Fin n) Bool (Finset (Fin n ⊕ Fin n)) X) (t : ℕ) :
    Real.sqrt ((posMix (Host.square n) H hE q).avgSuccessProb A t (fun cy => cy.2)
        (fun cy o => (Host.square n).VertsOut H cy.2 o))
      ≤ (2 * (t : ℝ) + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) :=
  finding_bound_quad_std hH col hP hE q hq A t

example {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InterpHyp H 2) (col : H.Coloring Bool) {κ γ : ℝ} {n : ℕ} (hP : QuadParams H κ γ n)
    {X : Type} [Fintype X] [DecidableEq X] (A : QAlg (Fin n × Fin n) Bool Bool X) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : {x : Fin n × Fin n → Bool // (copies H (bipGraph x)).card ≤ 1} => x.1)
      (fun x => answer H (bipGraph x.1)) (1 / 3)) :
    3 / 2 * (1 / 2 : ℝ) ^ Fintype.card V
      ≤ (192 * ((Fintype.card V : ℝ) + 2) * t + (Fintype.card V : ℝ) ^ 2)
        * (Real.sqrt (squareConst H) / (κ * (n : ℝ) ^ expo H 2)) :=
  promised_square_bound_quad hH col hP A t hA

/-! ## The arithmetic of the endpoints -/

example {p q : ℕ} (hq : 0 < q) (h : (3 : ℝ) ^ p ≤ (7 / 2) ^ q) :
    (3 : ℝ) ^ ((p : ℝ) / q) ≤ 7 / 2 :=
  three_rpow_le hq h

example {a b c S κ E Y C : ℝ} {t : ℕ} (ha : 0 < a) (hc : 0 ≤ c) (hS : 0 ≤ S) (hκ : 0 < κ)
    (hE : 0 < E) (hC : 0 < C) (hkey : a ≤ (b * t + c) * (S / (κ * E)))
    (hbig : c * S < a * κ * E) (hY : Y ≤ 7 / 2 * E) (hslope : 7 / 2 * (b + c) * S ≤ a * κ * C) :
    Y / C ≤ t :=
  endpoint_arith ha hc hS hκ hE hC hkey hbig hY hslope

example {N p q : ℕ} (hN : 2 ≤ N) (hq : 0 < q) (h : (3 : ℝ) ^ p ≤ (7 / 2) ^ q) :
    (N : ℝ) ^ ((p : ℝ) / q) ≤ 7 / 2 * ((N / 2 : ℕ) : ℝ) ^ ((p : ℝ) / q) :=
  rpow_le_half hN hq h

/-! ## `K₂,₃` -/

example : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := card_K23

example : thetaS K23 = 3 / 5 := thetaS_K23

example : OverlapGap K23 (thetaS K23) (1 / 5) := overlapGap_K23

example {n : ℕ} (hn : 2 ^ 364 ≤ n) : QuadParams K23 (1 / 100) (1 / 5) n := quadParams_K23 hn

example : Real.sqrt (squareConst K23) ≤ 3 * 10 ^ 11 := sqrt_squareConst_K23_le

/-- The exponent of the `K₂,₃` endpoints is `r(K₂,₃, 2)`. -/
example : expo K23 2 = 11 / 10 := expo_K23

example {N : ℕ} (hN : 10 ^ 110 ≤ N) :
    BipLowerBound K23 N ((N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19) :=
  k23_bipLowerBound hN

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / (2 * 10 ^ 19) ≤ t :=
  k23_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_detection_lower_plain hN A t hA

/-! ### `K₂,₃`, with nothing abbreviated -/

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : {x : Fin (N / 2) × Fin (N - N / 2) → Bool //
          (copies (completeBipartiteGraph (Fin 2) (Fin 3)) (bipGraph x)).card ≤ 1} => x.1)
      (fun x => answer (completeBipartiteGraph (Fin 2) (Fin 3)) (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 2) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 2) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / (2 * 10 ^ 19) ≤ t :=
  k23_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => offRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 2) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  k23_detection_lower_plain hN A t hA

/-- The other derived forms of the `K₂,₃` bound: value oracle and standard model on the public
bipartition, and the full adjacency oracle on the promised graphs placed on `Fin N`. -/
example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 / 2 ≤ t :=
  (k23_bipLowerBound hN).std A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (Fin (N / 2) × Fin (N - N / 2)) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  (k23_bipLowerBound hN).plain A t hA

example {N : ℕ} (hN : 10 ^ 110 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t
      (fun x : PromisedCopies K23 (N / 2) (N - N / 2) =>
        offRead (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1))
      (fun x => answer K23 (liftBip (Nat.add_sub_of_le (Nat.div_le_self N 2)) x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 19 ≤ t :=
  (k23_bipLowerBound hN).plain_offDiag A t hA

/-! ## `K₃,₃` -/

example : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := card_K33

example : thetaS K33 = 1 / 2 := thetaS_K33

example : OverlapGap K33 (thetaS K33) (1 / 2) := overlapGap_K33

example {n : ℕ} (hn : 2 ^ 165 ≤ n) : QuadParams K33 (1 / 250) (1 / 2) n := quadParams_K33 hn

example : Real.sqrt (squareConst K33) ≤ 10 ^ 13 := sqrt_squareConst_K33_le

/-- The exponent of the `K₃,₃` endpoints is `r(K₃,₃, 2)`. -/
example : expo K33 2 = 9 / 8 := expo_K33

example {N : ℕ} (hN : 10 ^ 50 ≤ N) :
    BipLowerBound K33 N ((N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21) :=
  k33_bipLowerBound hN

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K33 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K33 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / (2 * 10 ^ 21) ≤ t :=
  k33_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_detection_lower_plain hN A t hA

/-! ### `K₃,₃`, with nothing abbreviated -/

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t
      (fun x : {x : Fin (N / 2) × Fin (N - N / 2) → Bool //
          (copies (completeBipartiteGraph (Fin 3) (Fin 3)) (bipGraph x)).card ≤ 1} => x.1)
      (fun x => answer (completeBipartiteGraph (Fin 3) (Fin 3)) (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_unique_bipartite_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 3) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => adjRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 3) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / (2 * 10 ^ 21) ≤ t :=
  k33_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 50 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t (fun G : SimpleGraph (Fin N) => offRead G)
      (fun G : SimpleGraph (Fin N) => answer (completeBipartiteGraph (Fin 3) (Fin 3)) G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 21 ≤ t :=
  k33_detection_lower_plain hN A t hA

/-! ## `C₄` -/

example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  c4_detection_lower hN A t hA

example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / (2 * 10 ^ 12) ≤ t :=
  c4_detection_lower_std hN A t hA

example {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead
      (fun G : SimpleGraph (Fin N) => answer (SimpleGraph.cycleGraph 4) G) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t :=
  c4_detection_lower_plain hN A t hA

/-! ## Release checks -/

/-- Yes and no inputs for `K₂,₃` above `N₀ = 10¹¹⁰`, in the public-bipartition form and on
`Fin N`. -/
example {N : ℕ} (hN : 10 ^ 110 ≤ N) :
    (∃ x : PromisedCopies K23 (N / 2) (N - N / 2), answer K23 (bipGraph x.1) = true ∧
      (copies K23 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies K23 (N / 2) (N - N / 2), answer K23 (bipGraph x.1) = false ∧
      (copies K23 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer K23 G = true ∧ (copies K23 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer K23 G = false ∧ (copies K23 G).card = 0) :=
  exists_yes_no (sideColoring _ _) interpHyp_K23.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 2 ⊕ Fin 3) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

/-- Yes and no inputs for `K₃,₃` above `N₀ = 10⁵⁰`. -/
example {N : ℕ} (hN : 10 ^ 50 ≤ N) :
    (∃ x : PromisedCopies K33 (N / 2) (N - N / 2), answer K33 (bipGraph x.1) = true ∧
      (copies K33 (bipGraph x.1)).card = 1) ∧
    (∃ x : PromisedCopies K33 (N / 2) (N - N / 2), answer K33 (bipGraph x.1) = false ∧
      (copies K33 (bipGraph x.1)).card = 0) ∧
    (∃ G : SimpleGraph (Fin N), answer K33 G = true ∧ (copies K33 G).card = 1) ∧
    (∃ G : SimpleGraph (Fin N), answer K33 G = false ∧ (copies K33 G).card = 0) :=
  exists_yes_no (sideColoring _ _) interpHyp_K33.noIsolated
    ((by norm_num : 2 * Fintype.card (Fin 3 ⊕ Fin 3) ≤ 10 ^ 2).trans
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN))

/-- The plan's proposed numerals (section 2.3: `N₀ = 10³⁰⁰`, `C = 10⁶⁰`) follow from the proved
ones, for `K₂,₃`. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K23 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K23 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k23_unique_bipartite_detection_lower
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals follow from the proved ones, for `K₃,₃`. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedCopies K33 (N / 2) (N - N / 2) => x.1)
      (fun x => answer K33 (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k33_unique_bipartite_detection_lower
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals in the three derived forms, for `K₂,₃`: all graphs on
`Fin N`. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k23_detection_lower ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The value oracle, with the proposed constant doubled. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / (2 * 10 ^ 60) ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k23_detection_lower_std ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The standard model on the pairs of distinct vertices. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K23 G)
      (1 / 3)) :
    (N : ℝ) ^ ((11 : ℝ) / 10) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k23_detection_lower_plain ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The plan's proposed numerals in the three derived forms, for `K₃,₃`: all graphs on
`Fin N`. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k33_detection_lower ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The value oracle, with the proposed constant doubled. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / (2 * 10 ^ 60) ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k33_detection_lower_std ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)

/-- The standard model on the pairs of distinct vertices. -/
example {N : ℕ} (hN : 10 ^ 300 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : PAlg (OffDiag N) Bool W) (t : ℕ)
    (hA : PlainComputesWithErrorOn A t offRead (fun G : SimpleGraph (Fin N) => answer K33 G)
      (1 / 3)) :
    (N : ℝ) ^ ((9 : ℝ) / 8) / 10 ^ 60 ≤ t :=
  le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
    (k33_detection_lower_plain ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hN) A t hA)
