# Four-cycle detection: plan for the `Ω(N^{13/12})` lower bound

This plan has been carried out. All nine milestones Q1–Q9 are implemented (Section 6, marked
*done*, with their final names and constants), and Section 2 gives the final endpoint
statements.
Names of the existing `Ω(N^{19/18})` development refer to `main` at `e7ce999`.

The target is Theorem 1 of The-Anh Ta, *Ω(N^{13/12}) Quantum Query Lower Bound for Four-Cycle
Detection* (29 December 2026, 21 pages), cited as **[Ta]** below. It improves the `Ω(N^{19/18})`
bound of T. Lee, *A superlinear quantum query lower bound for four-cycle detection*
(arXiv:2612.16258, cited as **[Lee]**), which this repository already formalizes
(`QuantumQueryProblems.FourCycle.Lower.detection_lower` and its companions; see
[`PAPER_CORRESPONDENCE.md`](PAPER_CORRESPONDENCE.md)). [Ta] keeps Lee's input laws and density,
replaces Lee's five-point affine map by an eleven-point quadratic map, and controls second
differences after averaging over the four vertex stars of the planted rectangle.

## 1. Sources and baseline

| Item | Value |
| --- | --- |
| Paper | `/Users/troylee/TEX/TRIANGLE_LOWER/four-cycle/N13_12_lowerbound_quantum_fourcycle_detection.pdf`, SHA-256 `4ef0c6db8be9ffe45c0574463f3ef5efefe6a0c85b0f7be4dfd4933265c373d3` |
| Text extraction | `/Users/troylee/TEX/TRIANGLE_LOWER/four-cycle/N13_12_lowerbound_quantum_fourcycle_detection.txt` (`pdftotext -layout`) |
| Repository | `main` at `e7ce999`; this plan on branch `four-cycle-thirteen-twelfths-plan` |
| Library pin | `QuantumQueryComplexity` at `194b3f5a8c45eb43015ef85f451d37b61cac4e84` |
| Lean, Mathlib | `leanprover/lean4:v4.35.0-rc2`, the Mathlib of `lake-manifest.json` |

Page and equation numbers below are those of the PDF. The text extraction drops radicals and
garbles displayed formulas. For example, it prints `‖Zᵢ‖ ≤ √p` (Lemma 7) as `∥Zi∥op ≤ p`,
`ρ = n⁴√b` in (12) as `ρ = n4 b`, and the bound `√2·n` in the proof of Proposition 16 as `2 n`.
Check formulas against the PDF.

The paper says that "a Lean formalisation was built upon the Lean repository of [Lee]". That
formalization is not available here, and this plan does not depend on it.

Keep the existing manifest and pin. Every new result in this plan can be proved in the problems
repository. Section 7 lists the library lemmas that would be worth upstreaming later.

## 2. The theorem and the endpoints

**[Ta, Theorem 1].** There are constants `a > 0` and `N₀` such that for every `N ≥ N₀`, a quantum
algorithm deciding four-cycle detection with error at most `1/3` on every input requires at
least `a N^{13/12}` adjacency-matrix queries. The same bound holds if the graph has a known
bipartition of sizes `⌊N/2⌋`, `⌈N/2⌉` and contains at most one four-cycle.

The endpoints reuse the model of the `Ω(N^{19/18})` endpoints unchanged: the read `adjRead` on
`Sym2 (Fin N)`, the answer `fourCycleAnswer`, the promise `PromisedBip a b` (cross-edge bits of
the graph `bipGraph x` with public parts `Fin a`, `Fin b` and at most one four-cycle), and
correctness as `XorComputesWithErrorOn` (XOR oracle) or `ComputesWithErrorOn` (value oracle) at
error `1/3` on every input of the domain. The endpoints are in the namespace
`QuantumQueryProblems.FourCycle.Quadratic` (after the quadratic interpolation), module
`Quadratic/Main.lean` (milestone Q9), with the explicit numerals `N₁₃ = 10²⁰` and `c₁₃ = 10¹²`.
The plan proposed `10³⁰` and `10²⁴` (Decision D3); Q8 showed that its constants give both
choices (Q8, last item), and the user chose the smaller numerals on 2026-12-30.

```lean
namespace QuantumQueryProblems.FourCycle.Quadratic
open QuantumQueryComplexity QuantumQueryProblems.FourCycle QuantumQueryProblems.FourCycle.Lower

-- square planted instance, the analogue of `Lower.promised_square_bound`
theorem promised_square_bound {n : ℕ} (hn : 10 ^ 19 ≤ n) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : Promised n => x.1) (fun x => hasRect x.1)
      (1 / 3)) :
    7 / 64 ≤ (1344 * (t : ℝ) + 4) * Real.sqrt quadConst * (n : ℝ) ^ (-(13 / 12 : ℝ))

theorem unique_bipartite_detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin (N / 2) × Fin (N - N / 2)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t (fun x : PromisedBip (N / 2) (N - N / 2) => x.1)
      (fun x => fourCycleAnswer (bipGraph x.1)) (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t

theorem unique_bipartite_detection_lower_std ... -- `ComputesWithErrorOn`, N^{13/12}/(2·10¹²) ≤ t

theorem detection_lower {N : ℕ} (hN : 10 ^ 20 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ)
    (hA : XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G)
      (1 / 3)) :
    (N : ℝ) ^ ((13 : ℝ) / 12) / 10 ^ 12 ≤ t

theorem detection_lower_std ...         -- value oracle, N^{13/12}/(2·10¹²) ≤ t

-- the standard XOR model on pairs of distinct vertices, as in `Plain.detection_lower_plain`
theorem detection_lower_plain ...
theorem unique_bipartite_detection_lower_plain ...
theorem unique_bipartite_detection_lower_plain_offDiag ...  -- the full adjacency oracle

-- [Ta, Theorem 1] in its own words: some a > 0 and N₀ work, for both statements
theorem theorem_1 : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (W : Type) [Fintype W]
    [DecidableEq W] (A : QAlg (Sym2 (Fin N)) Bool Bool W) (t : ℕ),
    XorComputesWithErrorOn A t adjRead (fun G : SimpleGraph (Fin N) => fourCycleAnswer G) (1 / 3) →
      a * (N : ℝ) ^ ((13 : ℝ) / 12) ≤ t
theorem theorem_1_bipartite ...        -- the same for `PromisedBip (N / 2) (N - N / 2)`
```

Here `quadConst = 16(10⁴ + 2)·2·10⁹ + 16·10¹¹ = 3.21664·10¹⁴` is the explicit constant of the
planted finding bound and `n₁₃ = 10¹⁹` its size threshold (both fixed in Q8). The transport
from `n × n` matrices to `N`-vertex graphs is the existing one (`Lower.promised_of_bip`,
`Lower.adjRead_liftBip`, `Lower.xorComputes_restrictIdx`, `Lower.hasFourCycle_map_iff`), so only
the exponent and the constants change.

The `Ω(N^{19/18})` endpoints stay as they are. For large `N` the new bound is the stronger one,
but the old endpoints are approved, audited, pinned and read by `papers/four-cycle`.

## 3. Mathematical check of the paper

Every step of [Ta] was checked while planning. The checks of note:

- **Lemma 5 and Proposition 6.** On the fiber where only slots `i, j` of `C` are free and the
  exterior `z` is good, `g = g₀ + xᵢ∂ᵢg + xⱼ∂ⱼg + xᵢxⱼ∂ᵢⱼg` and
  `DⱼDᵢg = (xᵢ − p)(xⱼ − p)∂ᵢⱼg`, whose `μ`-mass on the fiber is exactly `p² μ(z, ∅) ‖∂ᵢⱼg‖²`.
  With `ν_C(z, C) = r_C μ(z, ∅)` this gives `‖∂ᵢⱼg‖²_{ν_C} ≤ (r_C/p²)‖DⱼDᵢg‖²`. The coefficients
  `3, −2, 1` of (2) sum to `3 − 8 + 6 = 1`, with absolute sum `17`, and identity (3) holds because each
  of the three slots of `C ∖ {e}` lies in two of the three pairs.
- **Lemma 7.** On a free fiber `Zᵢ = Dᵢ − Xᵢ` is `[[p, −s], [−s, −p]]` with `s = √(p(1−p))`, so
  `Zᵢ² = p·I`. On the fiber `{00, 10, 01}` the projections are `uu*`, `vv*` with `u*v = p`.
- **Lemmas 9–11.** The identity `[H, DⱼDᵢ] = AⱼDᵢ + AᵢDⱼ + [Dⱼ, Aᵢ]` (19). The `Xⱼ` part of
  `[Dⱼ, Aᵢ]` is `wⱼ[Xⱼ, [Dⱼ, Dᵢ]]`, since `Xⱼ` commutes with `D_ℓ` (`ℓ ≠ j`) and with `Dᵢ`. In
  (20), `[Dⱼ, [Dᵢ, Kₑ]] = [Zⱼ, [Dᵢ, Kₑ]]` gives `2·√p·2p = 4p^{3/2}`.
- **Lemmas 12, 13, 15.** The identities `F Dᵢ = Dᵢ F − tF AᵢF` and
  `‖h‖² = ⟨F_L(t)v, (I + tL)S h⟩` for `h = Sv`. In (26) the order "first slot, then second slot"
  matters. The resolvent of the shared stars (one or two) is compared with that of the first
  star, `F_L ⪯ F_u`.
- **Section 7.** All exponents check: (35)–(38), (40)–(44), Table 1 (every row is `O(n^{-1/4})`)
  and Table 3 (every row is at most `n^{11/6}`), and `M ≥ n⁴/16` gives `n^{11/6 − 4} = n^{-13/6}`.
- **Section 8.** The three orders `(a, a′)`, `(a, a″)`, `(a′, a″)` for rectangles through `e`, and
  Table 2 for one-endpoint rectangles, satisfy Definition 14. In each case the last column of
  the table recovers the rectangle.
- **Theorem 1.** At `ε = 10⁻⁴`, `√(1 − ε) − 17√ε > 0.829 > 0.82`. Majority voting gives
  `Pr(X ≥ k/2) ≤ (4/(3√2))^k`, with base below `0.95`.
- **Lemma 2** needs `α, β ≥ 0`, which the paper leaves implicit. Without it the lemma is false:
  for point masses at `00` and `11` and `U = [1]`, the choice `α = 8`, `β = −4` makes (5) an
  equality in every workspace, while one query decides exactly and (6) would give `1 ≤ 0`.
  Ta's application has positive coefficients, and the library's `theorem_4_1` assumes
  `0 ≤ αₑ`, `0 ≤ βₑ`.

Apart from this implicit sign convention, no mathematical error was found. The constants hidden
in `≲` are not given in the paper. The formalization makes explicit those of the estimates
Route R uses, as the existing development does; the estimates it replaces (Section 7's time
integrals) are not formalized.

## 4. Route: what is formalized and where it departs from the paper

The theorem and its hypotheses are formalized as stated. The proof departs from [Ta] in four
places, as changes of proof. Each departure is recorded in the [Ta] section of
`PAPER_CORRESPONDENCE.md`.

### 4.1 Decision D1: the averaging operator (resolvent, recommended)

[Ta] averages with the heat semigroup `S_C(T) = e^{−T H_C}`, `T = n^{−1/4}`. Section 7 then moves
`DⱼDᵢ` through `S_C(T)` by time integration: the Duhamel formula (32), the energy identity (33),
the Grönwall-type estimate (34), integration by parts against `ω(t) = t + 1/n`, and Cauchy–Schwarz
in time.

**Route R (recommended):** use the four-star resolvent `F_C = (I + T H_C)⁻¹` in place of
`S_C(T)`. The comparison map becomes `(U f)(C, y) = (T_C F_C f)(y)`. `F_C` is Lee's
`rectAvg n q R C` at `R = 1/T = n^{1/4}`. It preserves constants, it is a contraction for the
mean-square and supremum norms, and `0 ⪯ F_C ⪯ I`. Each estimate of [Ta] used at the final time
`T` has a resolvent analogue with the same power of `n` (Appendix B), and the proofs are
algebraic:

- The exact identity `[B, F] = R⁻¹ F [H, B] F` (library `commutator_resolvent`) replaces the
  Duhamel formula. With `B = DⱼDᵢ` and Lemma 10,
  `‖DⱼDᵢFf‖² ≤ 2‖FDⱼDᵢf‖² + 2R⁻²‖[H, DⱼDᵢ]Ff‖²`. Since `‖[H, DⱼDᵢ]g‖²` contains
  `c‖DⱼDᵢg‖²` with an absolute `c` (given `pd ≤ 2/5`, Q1), the term is absorbed into the left
  side once `R² ≥ 4c`. Q1 proves (17) with `c = 3`, so `R² ≥ 12` suffices. This absorption
  replaces the Grönwall step (34) and holds for large `n` because `R = n^{1/4}`.
- The query error is exact: `[Qₑ, F_C] = (w_C(e)/R) F_C Kₑ F_C` (library
  `phaseOp_comm_resolvent`, Lee's `rectAvg_phase_comm`). This replaces the ODE (39), whose
  solution is a time integral of the same expression.
- The first-difference energy is bounded directly, at the final time, in place of [Ta]'s bound
  (38) on the time integral `∫₀ᵀ √(p E₁(h)) dt` of its weighted square root:
  `E_H(DᵢFf) ≤ 2R⟨Dᵢf, F Dᵢf⟩ + (1/(2R))‖[H, Dᵢ]Ff‖²`, using `F H F ⪯ R·F` and
  `E_H(F g) ≤ (R/4)‖g‖²`.
- Lemma 13 (partial stars) holds for `F_C` with the same proof. The proof uses `‖H F_C‖ ≤ R`,
  `E_H(F_C g) ≤ (R/4)‖g‖²`, self-adjointness, the supremum-norm contraction, and (25).

Appendix B carries the estimates through and recovers each conclusion of Propositions 16 and 17
at `t = T`, up to exceptional terms `poly(n)·b‖f‖∞²`: `∑_J ‖DⱼDᵢF_Cf‖² ≲ R²‖f‖²`, and
`P₀(q)² ≲ (n²p/R²)‖f‖²`, `P₁(q)² ≲ (pn/R + p²n²/R²)‖f‖²`, `P₂(q)² ≲ (p + p²n/R + p³n²/R²)‖f‖²`.
At `R = n^{1/4}` these are `O(n^{5/6})`, `O(n^{1/6})` and `O(n^{-1/2})` times `‖f‖²`, as in
(40). Reducing the raw bounds to these powers uses `1 ≤ R ≤ n` and `(np)² ≤ R³` (Q5), both
true at `R = n^{1/4}`. Section 8 of [Ta] then goes through unchanged.

**Route H (the paper's):** formalize the heat semigroup and Section 7 as written. Appendix A
lists what that needs: a matrix heat semigroup with its derivative, its order properties and its
supremum-norm contraction; vector-valued Duhamel and energy estimates; and a scalar integration
toolkit. It is a larger and more fragile body of new Lean (real analysis, interval integrals,
continuity of every norm in `t`) that the rest of the repository does not use. It would be the
fallback if Route R failed. The check in Appendix B found no gap in Route R.

The comparison map is internal to the proof: neither route changes any endpoint statement.

### 4.2 The final step: finding bound and masked finder (reuse)

[Ta] concludes with Lemma 2, a comparison of decision algorithms using the absolute row sum
`B = 17` of `U`, followed by majority amplification. The repository already formalizes another
route, which needs only the comparison bound:

- the library's `theorem_4_1` (CGZ Theorem 4.1) and its value-oracle form `theorem_4_1_std`,
  with Lee's 4-query rectangle verifier `rectVerifier`, bound the average success `σ` of a
  finder on the planted law. For an XOR-oracle finder with `t` queries,
  `√σ ≤ (t + 4)·√(maxₑ αₑ + ∑ₑ βₑ)` (`finding_bound`). For a value-oracle finder with `t`
  queries, `√σ ≤ (2t + 4)·√(maxₑ αₑ + ∑ₑ βₑ)` (`finding_bound_std`);
- Lee's masked finder (`maskedFinder_successProbOn`: `672t` value queries and success at least
  `49/4096` from any promised `t`-query decider) turns a decider into a finder. The
  value-oracle bound at `672t` queries gives the factor `2·672t + 4 = 1344t + 4` of
  `promised_square_bound`.

So the new work is a new comparison bound (`CompBound` for the new map). Its `α` is
`K n^{-13/6}` and its `β` makes `n²β` at most `K n^{-13/6}`; then the existing finding, masking
and transport arguments are repeated with the new map. Lemma 2 is optional (Decision D5).

### 4.3 Interactions and the degree tail (reuse)

[Ta] counts interactions with `Λᵢⱼ` (the permitted settings of `(xᵢ, xⱼ)` are exactly
`{00, 10, 01}`), with `Δ = ⌈8np⌉`, `d = 3Δ²` and `b = 2n·exp(−(8 log 8 − 7)np)`. The library's
interaction indicator `A_{ij}` (`CondBern.Interact`, `CondBern.interactOp`) satisfies
`Λᵢⱼ ≤ A_{ij}`, since a forbidden `11` with permitted `10` and `01` means a rectangle through
both slots. The library's operator inequalities (`CondBern.lemma_4_3`) are stated with
`A_{ij}`. Lee's counts apply to `A_{ij}`: `card_interact_le` (`≤ 3D²` partners when the maximum
degree is at most `D`), `sum_hC_interact_le` (weighted, `≤ 6D²`), `blockInteract_star_le`, with
`D = dThr n q = ⌈4np⌉`, and the tail `negDist_probOf_maxDegIn_gt`
(`μ(maxDeg > D) ≤ 2n·exp(−(4 log 4 − 3)np)`). The formalization uses these in place of `Λ`,
`Δ`, `d`, `b`.

The remainder `ρ = n⁴√b` of [Ta] is never formed. Every bound is homogeneous,
`(main)·‖f‖² + (poly(n)·b)·‖f‖∞²`, as in the existing development. The normalization (28) is
not needed. The remainder terms reach `β` as `poly(n)·b/M`, and a tail bound `b ≤ n^{-20}` for
`n ≥ 10¹⁹` (`tail_le13`, milestone Q8) makes `n²β` negligible for every power of `n` that occurs
(Q7 gives `β₁₃ = K₂n⁷b/M`). Lee's `tail_le` (`b ≤ 2·24!·10⁴⁸·n⁻⁷`) is too weak here.

### 4.4 Explicit constants

The existing development states every estimate as an explicit inequality (for example
`rectangle_sums_through`, `sum_rectThrough_le`, `queryBound` with `K₁ = K₂ = 10¹²`). The new one
does the same. Each `≲` of an estimate of [Ta] that Route R uses becomes a stated numeral, and
the endpoints carry explicit `N₁₃ = 10²⁰`, `c₁₃ = 10¹²`. Generous round constants are fine, as
in the existing modules.

## 5. What exists and what is new

Notation: `μ = negCB n q`, `Dᵢ = (negDist n q).condDiff i`, `H_w = varOp w`, `F = resolvent R H`
(`= (I + H/R)⁻¹`), `A_{ij} = interactOp i j`, `Kₑ = recordComm e`, `Qₑ = phaseOp e`. Unqualified
names are in `QuantumQueryProblems.FourCycle`; `L:` marks the library (`QuantumQueryComplexity`).

| [Ta] | Existing Lean | New |
| --- | --- | --- |
| §3 model, Lemma 2 | L: `CompBound`, `phaseComm`, `theorem_4_1(_std)`; `rectVerifier_*`, `finding_bound` | finding bound for the new map (Q8); Lemma 2 optional (D5) |
| §4.1 laws, Lemma 3 | `negCB`, `negDist`, `posDist`, `posMix`, `prior`; L: `probOf_le_prior` | — |
| Lemma 4 | `one_sub_le_probOf_plantOK` (with `(n−1)` in place of `(n−2)`), `posDist_mass_eq`, `rC_le` (`r_C ≤ 17`), `mass_pos_negDist_setC` | — |
| Lemma 5, first two bounds | `jNormSq_fZero_le`, `jNormSq_fOne_sub_fZero_le` | third bound `‖∂ᵢⱼg‖² ≤ (r_C/p²)‖DⱼDᵢg‖²`, both orders: `jNormSq_mixDiff_le`, `jNormSq_mixDiff_le'` (Q3) |
| Prop 6 | five-point analogues `fiveMap`, `fiveMap_mul_eq`, `fiveMap_mulVec_ket`, `phaseComm_fiveMap_of_not_mem`, `phaseComm_fiveMap_mul_of_mem` | `fSet`, `mixDiff`, `elevenMap` (`T_C`), its expansion `elevenMap_mul_eq`, `elevenMap_mulVec_ket`, (8), (9) (Q3) |
| Lemma 7 | L: `lemma_4_3` ((10) as (4.18) with `A`, (11) as (4.19)), `diffComm_sq_le_interactOp` (`[Dᵢ,Dⱼ]ᴴ[Dᵢ,Dⱼ] ≤ p² A_{ij}`), `qNormSq_wvec_diffComm_le` (pointwise, `≤ 4p² A_{ij}(x)‖f‖∞²`), `commute_condDiff_coordDiag` | `Zᵢ = Dᵢ − Xᵢ` with `Xᵢ = coordDiag i (if · then 1 else 0)`: `Zᵢᴴ Zᵢ ≤ p`, `‖Zᵢ g‖∞ ≤ 3‖g‖∞`, `‖[Dⱼ, Zⱼ]‖ ≤ 2√p` (Q1) |
| Lemma 8, (13) | `negDist_probOf_maxDegIn_gt`, `card_interact_le`, `sum_hC_interact_le`, `blockInteract_star_le` | (13) for an arbitrary vector and weights (Q1) |
| Lemma 9 | (14) is L: `CondBern.jNormSq_comm_le` (CGZ (4.29)); the first step of (16) is its helper `jNormSq_comm_le_sum` (`‖[Dᵢ, H]g‖² ≤ d ∑_{j≠i} wⱼ‖[Dᵢ, Dⱼ]g‖² + 4p²wmax²b‖g‖∞²`); both **private** in `MovingDifference.lean` | copy both with their helpers into the problems repository (D4); prove (15) from the copy of `jNormSq_comm_le_sum` (Q1) |
| Lemma 10 | — | (18), (19), (17) in squared form (Q1) |
| Lemma 11 | L: `recordComm_sq_le` (`‖Kₑ‖ ≤ 2√p`), `condDiff_comm_recordComm` (`[Dᵢ, Kₑ] = [[Dᵢ, Dₑ], Qₑ]` for `i ≠ e`), `condDiff_comm_recordComm_sq_le` (`‖[Dᵢ,Kₑ]‖ ≤ 2p`) | `‖[Dⱼ, [Dᵢ, Kₑ]]‖ ≤ 4p^{3/2}` for distinct `e, i, j` (Q1) |
| §6.1, (21) | L: `lemma_4_2` (Hermitian, `F² ≤ F ≤ 1`, ket, supremum contraction, monotonicity in `H`, commutator identity, `E_H(Ff) ≤ (R/4)‖f‖²`), `resolvent_le_resolvent` | `F H F ⪯ R·F`, `(HF)ᴴ(HF) ⪯ R²` (Q2) |
| Lemma 12 | (23) for one star: L: `lemma_4_5`, `starAvg_block` (`∑_{j∈star w} ⟨Dⱼf, F_w Dⱼf⟩ ≤ 3R‖f‖² + nb‖f‖∞²`); moving one difference: L: `lemma_4_6`, `rectAvg_move` | (22): `∑ᵢ wᵢ‖F Dᵢ g‖² ≤ c·E_H(Fg) + …` (Q2) |
| Lemma 13 | `starOp`, `rectOp`, `rectOp_eq_sum_starOp`, `rectAvg_le_starAvg`, `jNormSq_rectAvg_condDiff_le` | (25) and Lemma 13′ for resolvents (Q1, Q2) |
| Def 14, Lemma 18 | `rectThrough`, `oneEndRow`, `oneEndCol` with cardinalities, `hC_eq_*` | `AdmFamily`; `throughFamily`, `oneEndRowFamily`, `oneEndColFamily` (the 3 + 6n + 6n families of a query); summation identities (Q4) |
| Lemma 15 | first-order form via `jNormSq_rectAvg_condDiff_le` and `starAvg_block` | (26′) `sum_jNormSq_rectAvg_condDiff_condDiff_le`, (27′) `sum_re_jInner_rectAvg_condDiff_le`, `sum_jNormSq_rectAvg_condDiff_le` for `F_C` (Q5) |
| Prop 16 | first differences: `rectAvg_move`, `rectangle_sums_*` | Prop 16′ for `F_C f`: `famNormSq_smoothed_le`, `famEnergy_smoothed_le`, `famDiffSq_smoothed_le`, `famDiffEnergy_smoothed_le`, `famMixSq_smoothed_le`, from the summed moving rule `fam*_rectAvg_le` (Q5) |
| Prop 17 | `rectAvg_phase_comm`, `phaseComm_fiveMap_rectAvg(_eq_zero)` | Prop 17′ for `q_C = [Qₑ, F_C]f` (`queryErr`, `queryErr_eq`): `famNormSq_queryErr_le`, `famDiffSq_queryErr_le`, `famMixSq_queryErr_le`, from the source bounds (41) `fam*_recordComm_le` (Q6) |
| Prop 19 | `upsilon`, `upsilon_mulVec_ket`, `jNormSq_phaseComm_upsilon`, `queryBound` (five-point) | `upsilonOf` for any per-rectangle map (`upsilonOf_mulVec_ket`, `jNormSq_phaseComm_upsilonOf`), `upsilon13`; the split (45) `phaseComm_elevenMap_rectAvg(_mul, _eq_zero)`; the class sums `sum_rectThrough_phaseComm_le`, `sum_oneEndRow_phaseComm_le`, `sum_oneEndCol_phaseComm_le`; `queryBound13` with `alpha13`, `beta13` (Q7) |
| (7), (12), §8.3 | `pOf`, `qOf` (same density `p = n^{-2/3}/100`), `one_le_n_mul_p`, `thousand_mul_le`, `inv_p_le`, `card_rect_ge`; `maskedFinder_successProbOn`; `promised_of_bip`, `liftBip`, `adjRead_liftBip`, `xorComputes_restrictIdx`; `PlainEndpoints` | `R₁₃ = n^{1/4}` (`one_le_R₁₃`, `R₁₃_le`, `twelve_le_R₁₃_sq`, `n_mul_p_sq_le_R₁₃_cube`), the stronger tail `tail_le13`, `alpha13_add_beta13_le`, `quadConst`, `finding_bound13(_std)`, `finding_bound13_params(_std)` (Q8); the endpoints `promised_square_bound`, `unique_bipartite_detection_lower(_std)`, `detection_lower(_std)`, `detection_lower_plain`, `unique_bipartite_detection_lower_plain(_offDiag)`, `theorem_1`, `theorem_1_bipartite` (Q9) |

## 6. Milestones

Each milestone is one `lean-loop` (topic in brackets), on a branch that contains this plan,
with its main statements added to the protected targets when they are created. New modules go
under `four-cycle/QuantumQueryProblems/FourCycle/Quadratic/` (namespace
`QuantumQueryProblems.FourCycle.Quadratic`), are imported by the root `FourCycle.lean`, are
audited by `Test/Axioms.lean` (module list and pins); the endpoints, with the results they
combine, are restated in `Test/QuadraticEndpoints.lean` (Q9). Lemmas about an arbitrary
`μ : CondBern ι` (Q1, Q2) are stated in that generality, so that they can later move to the
library unchanged. The strict build (no warnings, no `sorry`) holds at every audit.

Sizes are rough. The existing lower bound is about 6000 lines.

### Q0. Approve the statements (no Lean)

The user approves the endpoint statements of Section 2 and decides D1–D5 (Section 8). As for
milestones 1–7 of the `Ω(N^{19/18})` bound, each milestone then gets a section of
`.lean-loop/brief.md` before its loop starts. The section says what its main theorems must mean,
with constants and hypotheses, and the theorems go into `targets`, so that the gate reports
their statements to the auditor and protects them from then on. No `sorry` skeleton is
committed. The gate's build rejects `sorry` warnings, and `lean-loop gate` fails on a changed
Lean file that no library root builds. If the user wants the endpoint statements frozen before
their proofs, the Q9 loop can start from a skeleton with `--snapshot-build "lake build"`; its
strict gates then need the proofs within that loop.

### Q1. Second-order calculus of conditional differences [FC13-CALCULUS] (done)

Modules `Quadratic/SecondOrder.lean` and `Quadratic/RectHypotheses.lean`. The first is about any
`μ : CondBern ι`, for joint vectors on every finite workspace. Its hypotheses are bundled as
`InteractionBound μ w wmax G b d`: weights `w ≥ 0` with `∑ w ≤ wmax`, an event `G` failing with
probability at most `b`, a weighted interaction bound `∑_{j ≠ i} wⱼ A_{ij}(x) ≤ d` at the
support points of `G` for every `i`, `0 ≤ d ≤ wmax` and `p·d ≤ 2/5`. These are the hypotheses
of L: `lemma_4_6`, for all coordinates at once. The bound `wⱼ ≤ 2` is a separate hypothesis of
(17), (18) and their parts.

The bound on `pd` is essential. Without it the absolute constants of (17) and (18) fail: take
`p = 1/2`, a center coordinate forbidden together with each of `m` leaves of weight one, and
`d = wmax = m`; the required constants grow with `m`. Ta's proof of (18) uses `dp = O(1)` in
the same way. For `H_C`, and for every partial sum of its stars (whose weights are at most
`hC C`), the hypotheses hold under the density hypotheses `np ≥ 1` and `1000n²p³ ≤ 1` of the
existing modules (which Q5 assumes and Q8 checks), with `wmax = 4n`, `d = 6D²`, `D = dThr n q`
and `G` the event that every degree is at most `D`: `interactionBound_hC` (from `sum_hC_interact_le`, `sum_hC`,
`six_mul_dThr_sq_le` (`6D² ≤ 4n`) and `six_mul_p_mul_dThr_sq_le` (`6pD² ≤ 2/5`), with `b` any
bound on `μ(maxDeg > D)`, e.g. by `negDist_probOf_maxDegIn_gt`), `InteractionBound.mono` for the
partial sums, and `hC_le_two` for `wⱼ ≤ 2`.

The results, with `N = ‖g‖²`, `I = ‖g‖∞²`, `E = E_H(g)` (`energy`, `= Re⟨g, Hg⟩` by
`energy_eq`), `W = wmax`, `Aᵢ = [H, Dᵢ] = HDᵢ − DᵢH`:

- `xOp i` (`= coordDiag i (if · then 1 else 0)`) and `zOp i = Dᵢ − xOp i`; `zOp_mul_self`
  (`Zᵢ² = p` on free fibres and `0` on forced ones), `zOp_sq_le : (zOp i)ᴴ * zOp i ≤ p • 1`,
  `infNormSq_zOp_mul_le` (`≤ 9I`), `condDiff_comm_zOp_sq_le` (`[Dᵢ, Zᵢ]ᴴ[Dᵢ, Zᵢ] ≤ 4p • 1`),
  `commute_xOp_condDiff` (`i ≠ j`, from L: `commute_condDiff_coordDiag`),
  `condDiff_comm_zOp_of_ne` (`[D_l, Zⱼ] = [D_l, Dⱼ]` for `l ≠ j`).
- (13) `sum_jNormSq_interactOp_le`: for weights `0 ≤ v ≤ w` and every `h`,
  `∑_{ℓ≠i} v_ℓ‖A_{iℓ} h‖² ≤ d‖h‖² + W·b‖h‖∞²`.
- (16), first step, `jNormSq_varOp_comm_condDiff_le_sum`:
  `‖Aᵢg‖² ≤ d∑_{j≠i} wⱼ‖[Dᵢ, Dⱼ]g‖² + 4p²W²bI`, and (14) `jNormSq_varOp_comm_condDiff_le`:
  `‖Aᵢg‖² ≤ (1+p)(pd)²‖Dᵢg‖² + (1+p)p²d·E + 16p²W²bI`: the right-hand sides of the library's
  private `jNormSq_comm_le_sum` and CGZ (4.29), whose helpers are copied and whose second step is
  reproved from (13), under `InteractionBound` (Decision D4). Simplified by
  `pd ≤ 2/5`: `jNormSq_varOp_comm_condDiff_le'`, `‖Aᵢg‖² ≤ ‖Dᵢg‖²/4 + pE + 16p²W²bI`.
- (15) `sum_jNormSq_varOp_comm_condDiff_le`: `∑ᵢ wᵢ‖Aᵢg‖² ≤ 3(pd)²E + 16p²W³bI`, from the first
  step of (16), both interaction indicators of (4.18), the symmetry of the double sum and (13).
- (18) `energy_zOp_mul_le` (`wⱼ ≤ 2`): `E_H(Zⱼg) ≤ 2pE + 3pN + 2p²W·b·I`.
- (19) `varOp_comm_condDiff_mul_condDiff` (exact identity:
  `[H, DⱼDᵢ] = AⱼDᵢ + AᵢDⱼ + [Dⱼ, Aᵢ]`); the parts of (17) for `i ≠ j`, `wⱼ ≤ 2`:
  `xOp_comm_varOp_comm` (`[Xⱼ, Aᵢ] = wⱼ[Xⱼ, [Dⱼ, Dᵢ]]`), `jNormSq_xOp_comm_varOp_comm_le`
  (`≤ 16p²N`), `jNormSq_zOp_comm_varOp_comm_le`
  (`‖[Zⱼ, Aᵢ]g‖² ≤ (3/2)p‖Dᵢg‖² + 6p²E + 7p²N + (304p²W² + 2p²W)bI`) and
  `jNormSq_condDiff_comm_varOp_comm_le`
  (`‖[Dⱼ, Aᵢ]g‖² ≤ 3p‖Dᵢg‖² + 12p²E + 46p²N + (608p²W² + 4p²W)bI`).
- (17) `jNormSq_varOp_comm_condDiff_mul_condDiff_le` (`i ≠ j`, `wⱼ ≤ 2`):
  `‖[H, DⱼDᵢ]g‖² ≤ 3‖DⱼDᵢg‖² + 3p(E_H(Dᵢg) + E_H(Dⱼg)) + 9p‖Dᵢg‖² + 36p²E + 140p²N
  + 2400p²(W+1)²bI`. No `p‖Dⱼg‖²` term is needed.
- (20) `condDiff_comm_condDiff_comm_recordComm_sq_le`: `[Dⱼ, [Dᵢ, Kₑ]]ᴴ[Dⱼ, [Dᵢ, Kₑ]] ≤ 16p³ • 1`
  for pairwise distinct `e, i, j`.
- (25) `jNormSq_varOp_partial_le`: for weights `0 ≤ l ≤ w` (so `H = varOp l + varOp (w − l)`),
  `‖varOp l · g‖² ≤ ‖Hg‖² + 2pd·E + 8pW²bI` (from L: `anticomm_ge` and (13)).

### Q2. Resolvent comparisons [FC13-RESOLVENT] (done)

Module `Quadratic/Resolvents.lean`, for any `μ : CondBern ι` (and, for the results that use no
interaction bound, any `ρ : FinDist (ι → σ)`), `H = varOp w` with `w ≥ 0`,
`F = resolvent R H = (I + H/R)⁻¹`, joint vectors on every finite workspace, and the notation of
Q1. The interaction bound is `InteractionBound μ w wmax G b d` of Q1.

- (21), for every positive semidefinite `H` and `R > 0`:
  `resolvent_mul_mul_resolvent_le_resolvent` (`F H F ⪯ R F`) and
  `conjTranspose_mul_resolvent_mul_le` (`(HF)ᴴ(HF) ⪯ R² I`); on vectors,
  `energy_resolvent_le_re_jInner` (`E_H(Fg) ≤ R⟨g, Fg⟩`) and `jNormSq_varOp_mul_resolvent_le`
  (`‖HFg‖² ≤ R²‖g‖²`). With them, `energy_resolvent_le` (`E_H(Fg) ≤ (R/4)‖g‖²`, L: (4.10)) and
  `jNormSq_resolvent_mul_le_re_jInner` (`‖Fg‖² ≤ ⟨g, Fg⟩`, from `F² ⪯ F`).
- (22) `sum_jNormSq_resolvent_condDiff_le` (`R ≥ 1`):
  `∑ᵢ wᵢ‖F Dᵢ g‖² ≤ 3E_H(Fg) + (32p²W³b/R²)‖g‖∞²`, from `F Dᵢ = Dᵢ F − R⁻¹ F Aᵢ F`
  (L: `commutator_resolvent`) and (15).
- Lemma 13′ `jNormSq_resolvent_le_partial`: for weights `0 ≤ l ≤ w` (so `L = varOp l` is a
  partial sum of `H`, e.g. the stars of one or two vertices of `C` inside `H_C`) and `R ≥ 1`,
  `‖F_H v‖² ≤ 5‖F_L v‖² + (4pW²b/R²)‖v‖∞²`. The proof is [Ta]'s with `F_H` in place of `S_C`: for
  `h = F_H v`, `‖h‖² = ⟨F_L v, (I + L/R) F_H h⟩`; then (25) at `F_H h`, (21), (4.10), and
  `2Re⟨a, b⟩ ≤ ε‖a‖² + ε⁻¹‖b‖²` with `ε = 22/5`.
- Moving two differences, `jNormSq_condDiff_condDiff_resolvent_le`: for `i ≠ j`, `wⱼ ≤ 2`,
  `R > 0` and `R² ≥ R₀ = 12` (four times the coefficient `3` of `‖DⱼDᵢg‖²` in (17)), with
  `g = Ff`,
  `‖DⱼDᵢ g‖² ≤ 4‖F DⱼDᵢ f‖² + (4/R²)(3p(E_H(Dᵢg) + E_H(Dⱼg)) + 9p‖Dᵢg‖² + 36p²E_H(g)
  + 140p²‖g‖² + 2400p²(W+1)²b‖f‖∞²)`, from `DⱼDᵢF = FDⱼDᵢ + R⁻¹F[H, DⱼDᵢ]F`
  (L: `commutator_resolvent`), `‖F‖ ≤ 1`, `‖Ff‖∞ ≤ ‖f‖∞` and (17) at `g`, by absorption.
- The first-difference energy, `energy_condDiff_resolvent_le` (`w ≥ 0`, `R > 0`):
  `E_H(DᵢFf) ≤ 2R⟨Dᵢf, F Dᵢf⟩ + (1/(2R))‖[H, Dᵢ]Ff‖²`; with (14′),
  `energy_condDiff_resolvent_le'`:
  `E_H(DᵢFf) ≤ 2R⟨Dᵢf, F Dᵢf⟩ + (1/(2R))(‖DᵢFf‖²/4 + pE_H(Ff) + 16p²W²b‖f‖∞²)`.

[Ta]'s (23) is not needed: Q5 uses the star form of the library, `starAvg_block`, as planned in
Section 5.

### Q3. Quadratic interpolation [FC13-INTERP] (done)

Module `Quadratic/Interpolation.lean`, parallel to `Lower/LocalComparison.lean`, with explicit
`n q` as for `fiveMap`. The pairs `{i, j} ⊂ C` are the two-element subsets
`C.edges.powersetCard 2` (six of them; three inside `C ∖ {e}`).

- `fSet n q C S f : JVec (posDist n q C).Supp A`, the value at `setC n C S y`
  (`fSet_empty`, `fSet_singleton`: it is `fZero`, `fOne i` for `S = ∅`, `{i}`);
  `mixDiff n q C S f = fSet S − ∑_{i∈S} fOne i + fZero` (`mixDiff_pair`:
  `∂ᵢⱼ f = fᵢⱼ − fᵢ − fⱼ + f₀`); `elevenMap n q C : Matrix (posDist n q C).Supp
  (negDist n q).Supp ℂ` with coefficients `3, −2, +1` on `∅`, singletons and pairs, in the
  weighted coordinates of `fiveMap` (`wvec_elevenMap_mul`).
- `elevenMap_mul_eq`: `T_C f = fZero + ∑ᵢ (fOne i − fZero) + ∑_S mixDiff S`.
- `elevenMap_mulVec_ket`: `elevenMap n q C *ᵥ ket = ket` (`3 − 8 + 6 = 1`).
- Lemma 5, last bound: `jNormSq_mixDiff_le` (`‖∂ᵢⱼ f‖² ≤ (r_C/p²)‖DⱼDᵢ f‖²` for `i ≠ j` in `C`)
  and `jNormSq_mixDiff_le'` (the order `DᵢDⱼ`). Proof: the library's conditional-variance
  formula for `Dⱼ` at `g = Dᵢ f`; its free pairs at `(z, ∅)` and `(z, {i})` contribute
  `p³μ(z,∅)‖∂ᵢⱼf‖²` and `p(1−p)²μ(z,{i})‖∂ᵢⱼf‖² = p²(1−p)μ(z,∅)‖∂ᵢⱼf‖²`.
- `jNormSq_elevenMap_mul_le_diff` (`‖T_C f‖² ≤ 11(‖f₀‖² + ∑ᵢ‖fᵢ − f₀‖² + ∑_S‖∂_S f‖²)`) and
  (8) `jNormSq_elevenMap_mul_le`: for any `o : Finset _ → _ × _` with `S = {(o S).1, (o S).2}`
  for every pair `S` of `C`,
  `‖T_C f‖² ≤ 11 r_C (‖f‖² + p⁻¹∑_{i∈C}‖Dᵢf‖² + p⁻²∑_S ‖D_{(o S).2} D_{(o S).1} f‖²)`.
- `phaseComm_elevenMap_of_not_mem` (`e ∉ C`: zero) and (3) `phaseComm_elevenMap_mul_of_mem`
  (`e ∈ C`: `−2 ∑_{S ∈ (C.edges.erase e).powersetCard 2} ∂_S f`), hence (9)
  `jNormSq_phaseComm_elevenMap_mul_le`
  (`≤ 12 r_C p⁻² ∑_S ‖D_{(o S).2} D_{(o S).1} f‖²` over the three pairs of `C ∖ {e}`, for any
  order `o` of them).
- Not formalized: the absolute row sum `17`, which only [Ta, Lemma 2] uses (D5).
- With Q3 (the open MINOR F1 of FC13-RESOLVENT): `jNormSq_neg`, `jNormSq_add_le_two`,
  `jNormSq_sub_le_two` and `jNormSq_add_eq` are public in `Quadratic/SecondOrder.lean`, and
  `Quadratic/Resolvents.lean` no longer repeats them.

### Q4. Admissible families [FC13-FAMILIES] (done)

Module `Quadratic/Families.lean` (combinatorics only). A triple is
`Triple n = Rect × (slot × slot)`, `t = (C, (i, j))`.

- `structure AdmFamily n` (Definition 14): `triples : Finset (Triple n)`, `u : Vert n`,
  `v : slot → Vert n`, with `i, j ∈ C`, `i ≠ j`, `i ∈ star u`, `j ∈ star (v i)` for every
  triple and `t ↦ (i, j)` injective on `triples`. `u` and `v i` may coincide (rows `(A, B)` and
  `(D, E)` of Table 2). Consequences: `AdmFamily.sum_le_sum_star`
  (`∑_𝒥 ψ(i, j) ≤ ∑_{i ∈ star u} ∑_{j ∈ star (v i)} ψ(i, j)` for `ψ ≥ 0` there),
  `AdmFamily.sum_fst_le` (`∑_𝒥 φ(i) ≤ n ∑_{i ∈ star u} φ(i)` for `φ ≥ 0` on `star u`),
  `AdmFamily.card_le` (`≤ n²`), `AdmFamily.card_filter_fst_le` (at most `n` triples per first
  slot), `AdmFamily.snd_injOn` (distinct second slots per first slot), `AdmFamily.u_mem_rectVerts`,
  `AdmFamily.v_mem_rectVerts`; the transpose `AdmFamily.swap`.
- Orders: `orient κ d S` orients a pair `S = {i, j}` as `(i, j)` with `κ i < κ j`
  (`orient_pair`); for `κ` injective on `X`, `sum_keyPairs` turns a sum over
  `X.powersetCard 2` in this orientation into a sum over the ordered pairs `keyPairs κ X`.
  The keys are `throughRank e` (`0` on row `u`, `1` on column `v`, `2` off both, `3` at `e`),
  `rowKey u` (`A, B, D, E ↦ b, c, n + b, n + c` on `{u, r} × {b, c}`, `b < c`) and its
  transpose `colKey v`; the orders `throughOrder e`, `rowOrder u`, `colOrder v` satisfy the
  hypothesis `ho` of (8) and (9) (`throughOrder_spec`, `throughOrder_spec_erase`,
  `rowOrder_spec`, `colOrder_spec`), and `sum_powersetCard_throughOrder` splits the six pairs of
  `C ∋ e` in `throughOrder e` into the `(i, e)`, `i ∈ C ∖ {e}` (the order `DₑDᵢ` of Q7), and
  the three pairs of `C ∖ {e}`.
- Lemma 18 for `e = (u, v)`: `throughFamily e k`, `k : Fin 3` (the orders `(a, a′)`, `(a, a″)`,
  `(a′, a″)`, vertices `(u, v)`, `(u, b)`, `(v, r)`); `oneEndRowFamily u v k s`, `k : Fin 6` the
  row of Table 2 and `s : Fin n` its fixed parameter (the fibers of `rowClass`), and
  `oneEndColFamily u v k s`, the transposes of `oneEndRowFamily v u k s`. Admissibility holds by
  construction; `throughFamily_mem`, `oneEndRowFamily_mem`, `oneEndColFamily_mem`: the rectangle
  is in its class and `i, j ≠ e`.
- Summation identities, for any `Φ`: `sum_throughFamily_pairs`
  (`∑_{C ∈ rectThrough e} ∑_{S ⊆ C∖{e}, |S| = 2} Φ(C, throughOrder e S) = ∑_k ∑_{𝒥_k} Φ(C, i, j)`),
  `sum_throughFamily_slots` (multiplicity `2`), `sum_throughFamily_rects` (`3`);
  `sum_oneEndRowFamily_pairs` (all six pairs of `C ∈ oneEndRow u v` in `rowOrder u`),
  `sum_oneEndRowFamily_slots` (`3`), `sum_oneEndRowFamily_rects` (`6`); the same for
  `oneEndCol u v` and `colOrder v`.

### Q5. The smoothed state [FC13-SMOOTHING] (done)

Module `Quadratic/Smoothing.lean`, for `F_C = rectAvg n q R C`, an admissible family `J`, the
density hypotheses of the existing modules (`1 ≤ np`, `1000n²p³ ≤ 1`, the tail `b`), and, where
used, `1 ≤ R ≤ n`, `R² ≥ 12`, `(np)² ≤ R³`. The last condition implies `np ≤ R²`. Together they
reduce the raw bounds of Appendix B to the powers of [Ta]: without them `n²p/R` is not `O(nR)`
and `p²n²/R` is not `O(R²)`. The bound `R ≤ n` keeps the exceptional terms polynomial in `n` of
fixed degree. Q8 checks all of them at `R = n^{1/4}`. Write `N = ‖f‖²` and `I = ‖f‖∞²`. [Ta]'s
remainders are explicit terms `c n⁴ b X`, and its normalization (28) is not used.

- Partial sums of stars: `vertWeight V k = #{w ∈ V : k ∈ B_w}` (`hC_eq_vertWeight`,
  `vertWeight_le_two`, `vertWeight_mono`, `one_le_vertWeight`, `sum_vertWeight`), with
  `varOp_vertWeight` (`L_V = ∑_{w ∈ V} L_w`); `vertAvg n q R V` its resolvent,
  `vertAvg_le_starAvg` (`F_L ⪯ F_w` for `w ∈ V`), and `interactionBound_vertWeight` (the
  hypotheses `InteractionBound` for `|V| ≤ 4`, with the constants of `interactionBound_hC`).
- Sums over `J` of vectors `y_C` indexed by rectangles, each triple counted once:
  `famNormSq` (`P₀(y)² = ∑_J ‖y_C‖²`), `famDiffSq` (`P₁(y)² = ∑_J (‖Dᵢy_C‖² + ‖Dⱼy_C‖²)`),
  `famMixSq` (`P₂(y)² = ∑_J ‖DⱼDᵢy_C‖²`), `famEnergy` (`E₀(y) = ∑_J E_{H_C}(y_C)`) and
  `famDiffEnergy` (`E₁(y) = ∑_J (E_{H_C}(Dᵢy_C) + E_{H_C}(Dⱼy_C))`).
- The summed moving rule, for inputs `z_C` that may depend on the rectangle, with
  `‖z_C‖∞² ≤ X` for every `C`, `y_C = F_C z_C`,
  `B₁ = ∑_J (⟨Dᵢz_C, F_C Dᵢz_C⟩ + ⟨Dⱼz_C, F_C Dⱼz_C⟩)` and `B₂ = ∑_J ‖F_C DⱼDᵢ z_C‖²` (written
  out in the statements): `famNormSq_rectAvg_le` (`P₀(y)² ≤ P₀(z)²`), `famEnergy_rectAvg_le`
  (`E₀(y) ≤ (R/4) P₀(z)²`), `famDiffSq_rectAvg_le` (`R ≥ 1`:
  `P₁(y)² ≤ 4B₁ + (2p/R) P₀(z)² + 512n⁴bX`), `famDiffEnergy_rectAvg_le` (`R ≥ 1`:
  `E₁(y) ≤ 2RB₁ + (1/(2R))(P₁(y)²/4 + 2pE₀(y)) + 64n⁴bX`) and `famMixSq_rectAvg_le` (`R ≥ 1`,
  `R² ≥ 12`: `P₂(y)² ≤ 4B₂ + (4/R²)(3pE₁(y) + 9pP₁(y)² + 36p²E₀(y) + 140p²P₀(z)²) + 60000n⁴bX`).
  They sum `rectAvg_move`, `energy_condDiff_resolvent_le'` and
  `jNormSq_condDiff_condDiff_resolvent_le` (which uses `i ≠ j` and `h_C(j) ≤ 2`) triple by
  triple, with `|J| ≤ n²`. The rule is used here with `z_C = f`, `X = I`, and in Q6 with
  `z_C = Kₑ F_C f`, `X = 4I`.
- (27′) `sum_re_jInner_rectAvg_condDiff_le` (`R > 0`):
  `∑_J (⟨Dᵢf, F_C Dᵢf⟩ + ⟨Dⱼf, F_C Dⱼf⟩) ≤ 6nR N + 2n²b I`, from `rectAvg_le_starAvg`
  (`F_C ⪯ F_u` and `F_C ⪯ F_{v(i)}`), `AdmFamily.sum_fst_le`, `AdmFamily.sum_le_sum_star` and
  `starAvg_block`; and Ta's form `sum_jNormSq_rectAvg_condDiff_le`
  (`∑_J (‖F_C Dᵢf‖² + ‖F_C Dⱼf‖²) ≤ 6nR N + 2n²b I`, as `‖F_C g‖² ≤ ⟨g, F_C g⟩`).
- (26′) `sum_jNormSq_rectAvg_condDiff_condDiff_le` (`1 ≤ R ≤ n`):
  `∑_J ‖F_C DⱼDᵢf‖² ≤ 45R² N + 11000n⁴b I`, from Lemma 13′ with `L = vertWeight {u, v(i)}` (a
  partial sum of `H_C`), (22) for `L` (whose weights are at least one on `star (v i)`), (21),
  `F_L ⪯ F_u` and `starAvg_block`.
- Prop 16′, for the smoothed state `h_C = F_C f`: the rule at `z_C = f` with `P₀(f)² ≤ n²N`,
  (27′) and (26′). `famNormSq_smoothed_le` (`P₀(h)² ≤ n²N`), `famEnergy_smoothed_le`
  (`E₀(h) ≤ (R/4)n²N`), `famDiffSq_smoothed_le` (`R ≥ 1`, `(np)² ≤ R³`:
  `P₁(h)² ≤ 26nR N + 520n⁴b I`), `famDiffEnergy_smoothed_le` (also `R ≤ n`:
  `E₁(h) ≤ 16nR² N + 200n⁴b I`) and `famMixSq_smoothed_le` (also `R² ≥ 12`:
  `P₂(h)² ≤ 2000R² N + 120000n⁴b I`). The two energy bounds hold at the final time, in place of
  the time-integrated energy of (37) and the bound (38) on `∫₀ᵀ √(p E₁(h)) dt`. At `R = n^{1/4}`
  the main terms of the bounds on `P₁(h)²` and `P₂(h)²` are `O(n^{5/4})` and `O(n^{1/2})` times
  `N`, as in (35) and (36) at `T`, and that of `E₁(h)` is `O(n^{3/2})` times `N`; the exceptional
  terms stay separate.

### Q6. The query error [FC13-QUERYERR] (done)

Module `Quadratic/QueryError.lean`, under the hypotheses of Q5, for the query error
`queryErr n q R e f C = (Qₑ F_C − F_C Qₑ) f` and an admissible family with `i, j ≠ e` for every
triple (hypothesis `∀ t ∈ J.triples, t.2.1 ≠ e ∧ t.2.2 ≠ e`). `queryErr_eq`
(`rectAvg_phase_comm`) gives `q_C = (h_C(e)/R) F_C k_C` with `k_C = Kₑ F_C f`, and
`(h_C(e)/R)² ≤ 4/R²`. The inputs `k_C` depend on `C`, so the star sums of Q5, which are for one
fixed input, do not apply to them. The summed moving rule (`fam*_rectAvg_le`) is applied with
`z_C = k_C` and `X = 4‖f‖∞²` (`CondBern.infNormSq_recordComm_mul_le`) instead.

- The source bounds (41), for any vectors `y_C`: `famNormSq_recordComm_le`
  (`P₀(Kₑy)² ≤ 4p P₀(y)²`), `famDiffSq_recordComm_le` (`P₁(Kₑy)² ≤ 8p P₁(y)² + 16p² P₀(y)²`)
  and `famMixSq_recordComm_le` (`P₂(Kₑy)² ≤ 16p P₂(y)² + 16p² P₁(y)² + 64p³ P₀(y)²`, using
  `i ≠ j` from `AdmFamily.fst_ne_snd`), by the expansions of `DᵢKₑ` and `DⱼDᵢKₑ` of
  [Ta, p. 16] and (20). With Prop 16′ for `g_C = F_C f`: `famNormSq_recordComm_smoothed_le`
  (`P₀(k)² ≤ 4pn² N`), `famDiffSq_recordComm_smoothed_le`
  (`P₁(k)² ≤ (208pnR + 16p²n²) N + 4160p n⁴b I`) and `famMixSq_recordComm_smoothed_le`
  (`P₂(k)² ≤ (32000pR² + 416p²nR + 64p³n²) N + (1920000p + 8320p²) n⁴b I`).
- The inputs of the rule by contraction (`F_C ⪯ 1`): `sum_re_jInner_rectAvg_le_famDiffSq`
  (`B₁(z) ≤ P₁(z)²`) and `sum_jNormSq_rectAvg_le_famMixSq` (`B₂(z) ≤ P₂(z)²`).
- Prop 17′: `famNormSq_queryErr_le` (`R > 0`: `P₀(q)² ≤ (16pn²/R²) N`), `famDiffSq_queryErr_le`
  (`R ≥ 1`, `(np)² ≤ R³`: `P₁(q)² ≤ (3328pn/R + 288p²n²/R²) N + 42000n⁴b I`) and
  `famMixSq_queryErr_le` (also `R ≤ n`, `R² ≥ 12`:
  `P₂(q)² ≤ (520000p + 160000p²n/R + 24000p³n²/R²) N + 2·10⁷n⁴b I`). In the last, the remainder
  `(16/R⁴)(3pE₁(y) + 9pP₁(y)² + 36p²E₀(y) + 140p²P₀(k)²)` of the rule, for `y_C = F_C k_C`, has
  an `N` part of lower order (`p²n/R² + p³n²/R³`, that is `n^{-3/4}` against `n^{-1/2}` at the
  chosen parameters; Appendix B, item 5), which is absorbed into the main monomials using
  `R ≥ 1` only. Its exceptional part, `(16/R⁴)(24960p²R + 156000p² + 19968p)n⁴b I`
  (`bracket_y_le`), is not absorbed: it is collected into the exceptional coefficient `2·10⁷`.
  At `p = n^{-2/3}/100` and `R = n^{1/4}` the main terms are `O(n^{5/6})`, `O(n^{1/6})` and
  `O(n^{-1/2})` times `N`, the powers of (40); the exceptional terms stay separate.

### Q7. The query bound [FC13-QUERYBOUND] (done)

Module `Quadratic/QueryBound.lean`, under the hypotheses of Q5, for a queried edge
`e = (u, v)`, with `g_C = (Q⁺ₑT_CF_C − T_CF_CQₑ) f`.

- The comparison map: `upsilonOf n q Φ` for any family of per-rectangle maps
  `Φ C : Matrix (posDist n q C).Supp (negDist n q).Supp ℂ` (the block of `(C, y)` is `M^{-1/2}`
  times row `y` of `Φ C`), with `upsilon_eq_upsilonOf` (Lee's `upsilon` is the case
  `Φ C = fiveMap n q C * rectAvg n q R C`), `upsilonOf_mulVec_ket` (`Φ C *ᵥ ket = ket` for every
  `C` gives `Υ|μ⟩ = |μ⁺⟩`) and `jNormSq_phaseComm_upsilonOf`
  (`‖(Q⁺ₑΥ − ΥQₑ)f‖² = M⁻¹ ∑_C ‖(Q⁺ₑΦ_C − Φ_CQₑ)f‖²`). The map of [Ta, §8] is
  `upsilon13 n q R = upsilonOf n q (fun C => elevenMap n q C * rectAvg n q R C)`, and
  `upsilon13_mulVec_ket` (`R > 0`) follows from `elevenMap_mulVec_ket` and `rectAvg_mulVec_ket`.
- The split (45): `phaseComm_elevenMap_rectAvg`
  (`Q⁺ₑT_CF_C − T_CF_CQₑ = (Q⁺ₑT_C − T_CQₑ)F_C + T_C[Qₑ, F_C]`), `phaseComm_elevenMap_rectAvg_mul`
  (`g_C = (Q⁺ₑT_C − T_CQₑ)h_C + T_C q_C`) and `phaseComm_elevenMap_rectAvg_eq_zero`
  (`h_C(e) = 0`: then `e ∉ C` and `[Qₑ, F_C] = 0`).
- The three class sums, with `r_C ≤ 17` and `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`:
  `sum_rectThrough_phaseComm_le` (`𝒜 = rectThrough e`:
  `∑_𝒜 ‖g_C‖² ≤ (2.5·10⁶R²/p² + 3·10⁷n²/R² + 8·10⁸n/(pR)) N + 3·10¹⁰n⁶b I`; the local
  discrepancy by (9) in the order `throughOrder e` and Prop 16′, the query error by (8) in the
  order `throughOrder e`, which orients the pairs through `e` as `(i, e)`, with the differences
  at `e` dropped by `‖Dₑx‖ ≤ ‖x‖`, and Prop 17′; the multiplicities `3, 2, 1` of the three
  families `throughFamily e k`), and `sum_oneEndRow_phaseComm_le`, `sum_oneEndCol_phaseComm_le`
  (`𝓑_u = oneEndRow u v`, `𝓑_v = oneEndCol u v`: the local part vanishes, `g_C = T_C q_C`; (8) in
  the order `rowOrder u`, resp. `colOrder v`, and Prop 17′ on the `6n` families of the class, of
  multiplicities `6, 3, 1`: `∑ ‖g_C‖² ≤ (6·10⁸n/p + 2·10⁸n²/R + 3·10⁷pn³/R²) N + 3·10¹⁰n⁷b I`).
  Exactly, the coefficients are `2448000`, `27263104`, `766694016`, `22634004000` for `𝒜` and
  `583440000`, `180764672`, `27038704`, `22455708000` for `𝓑_u` and `𝓑_v` (module docstring);
  the monomials `pn²/R²`, `n/R` and `1/p` of the query error through `e` are folded into
  `n²/R²` and `n/(pR)` (`p ≤ 1`, `R ≤ n`), and `1/p ≤ n` raises the exceptional degree.
- `queryBound13` (`[Nonempty (Rect (Fin n) (Fin n))]`): `CompBound (negDist n q)
  (fun cy => cy.1.2) (fun x => x) (upsilon13 n q R) (fun _ => alpha13 qb13K₁ n q R)
  (fun _ => beta13 qb13K₂ n b) W` for every finite `W`, with
  `alpha13 K₁ n q R = K₁/M · (R²/p² + n³p/R² + n²/R)`, `beta13 K₂ n b = K₂n⁷b/M`, `K₁ = 2·10⁹`,
  `K₂ = 10¹¹` (`alpha13_nonneg`, `beta13_nonneg`). The last step uses `n²/R² ≤ n²/R` (`R ≥ 1`),
  `n/(pR) ≤ n²/R` (`1/p ≤ n`) and `n/p ≤ R²/p²` (`np ≤ R²`), and the rectangles outside the
  three classes contribute nothing. At `p = pOf n` and `R = n^{1/4}` the three monomials
  `R²/p²`, `n³p/R²`, `n²/R` of the bracket of `alpha13` are `10⁴n^{11/6}`, `n^{11/6}/100` and
  `n^{7/4}`, so
  with `M ≥ n⁴/16` (`card_rect_ge`), `α₁₃ ≤ 2·10⁹·16·(10⁴ + 1/100 + 1) n^{-13/6}
  < 4·10¹⁴ n^{-13/6}`. The main (`‖f‖²`) coefficient of the query error through `e` alone is
  `O(n^{3/2})` before division by `M`, as in Appendix B, item 6. Its exceptional term
  `3·10¹⁰n⁶b‖f‖∞²` is separate and is not small for every `f`: it enters `β₁₃`, its coefficient
  is at most `3·10¹⁰n^{-14}` before division by `M` once `b ≤ n^{-20}` (Q8), and the comparison
  theorem charges it against `‖f‖∞²`, which is at most `1` on the states of an algorithm. The
  exceptional exponent is `k = 7`, as Q8 assumed.

### Q8. Parameters and the planted finding bound [FC13-PARAMS] (done)

Module `Quadratic/Parameters.lean`. All of it works with twelfth roots: for `n ≥ 1`,
`n = s¹²` with `s = n^{1/12}`, so that `p = s^{-8}/100`, `np = s⁴/100`, `R = s³`,
`n^{-13/6} = s^{-26}` and `n^{-13/12} = s^{-13}`.

- The parameters of [Ta, (7)]: the density `qOf n` of `Lower.Parameters` (`p = n^{-2/3}/100`,
  with `one_le_n_mul_p` and `thousand_mul_le` for `n ≥ 10⁶` reused), and
  `R₁₃ n = (n : ℝ) ^ (1/4 : ℝ)` with the other hypotheses of Q5/Q7: `one_le_R₁₃`, `R₁₃_le`
  (`n ≥ 1`), `twelve_le_R₁₃_sq` (`n ≥ 144`, as `R² = √n`) and `n_mul_p_sq_le_R₁₃_cube`
  (`n ≥ 1`: `(np)² = n^{2/3}/10⁴ ≤ n^{3/4} = R³`).
- `tail_le13`: `μ(maxDeg > dThr) ≤ 1/n²⁰` for `n ≥ 10¹⁹`, from `negDist_probOf_maxDegIn_gt`
  (`≤ 2n·exp(−cTail·np)`), `one_le_cTail` and `eʸ ≥ (y/252)^{252}` (from `1 + x ≤ eˣ`): the
  bound `2s¹²(25200/s⁴)^{252} ≤ s^{-240}` holds once `s³ ≥ 2·25200`, that is
  `n ≥ 50400⁴ ≈ 6.45·10¹⁸`. (The proposal's `log s ≤ √s` route is not needed.)
- `alpha13_add_beta13_le` (constants `K₁, K₂ ≥ 0`, `n ≥ 2`, and any `b ≤ 1/n²⁰`, of either
  sign): `α₁₃ + n²β₁₃ ≤ (16(10⁴ + 2)K₁ + 16K₂) n^{-13/6}` at `p = pOf n`, `R = R₁₃ n`. The
  three monomials of the bracket `R²/p² + n³p/R² + n²/R` of `alpha13` are `10⁴s²²`, `s²²/100`
  and `s²¹`, `M ≥ s⁴⁸/16`, and `n²β₁₃ ≤ 16K₂n^{-15}`.
  `quadConst = 16(10⁴ + 2)qb13K₁ + 16qb13K₂ = 3.21664·10¹⁴`, with
  `sqrt_alpha13_add_beta13_le` (`√(α₁₃ + n²β₁₃) ≤ √quadConst·n^{-13/12}`) and
  `sqrt_quadConst_le` (`√quadConst ≤ 2·10⁷`).
- `finding_bound13`, `finding_bound13_std`: under the hypotheses of `queryBound13`,
  `√σ ≤ (t + 4)√(α₁₃ + n²β₁₃)`, resp. `(2t + 4)√(α₁₃ + n²β₁₃)`, by the library's
  `theorem_4_1(_std)` with `upsilon13`, `upsilon13_mulVec_ket`, `queryBound13` and Lee's
  `rectVerifier`, as in `Lower.Finding` (whose private `iSup_add_sum_const` is reproduced).
  `finding_bound13_params(_std)`: for `n ≥ 10¹⁹`, `√σ ≤ (t + 4)√quadConst·n^{-13/12}`, resp.
  `(2t + 4)√quadConst·n^{-13/12}`. The threshold is `n₁₃ = 10¹⁹`, set by the tail.
- The numerals of the endpoints (D3). As in `Lower.unique_bipartite_detection_lower`,
  `7/64 ≤ (1344t + 4)√quadConst·n^{-13/12}` with `n = ⌊N/2⌋` and `N^{13/12} ≤ 4n^{13/12}` give
  `N^{13/12}/c ≤ t` as soon as `c ≥ 5376·64·√quadConst/7 ≈ 10¹²` and `n^{13/12}` is large
  (about `10⁹` for `c = 10²⁴`, about `5·10¹⁰` for `c = 10¹²`). So the proposed `N₁₃ = 10³⁰` and
  `c₁₃ = 10²⁴` hold with a wide margin. The smaller `N₁₃ = 10²⁰` (so `n ≥ 10¹⁹`) and
  `c₁₃ = 10¹²` also hold; the user chose them on 2026-12-30 (D3, revised), and Q9 uses them.

### Q9. Endpoints, tests and documentation [FC13-ENDPOINTS] (done)

Module `Quadratic/Main.lean`, the statements of Section 2 with `N₁₃ = 10²⁰` and `c₁₃ = 10¹²`
(D3, revised), by the proofs of `Lower.promised_square_bound`,
`Lower.unique_bipartite_detection_lower(_std)`, `Lower.detection_lower(_std)` and `Plain.*` with
the new finding bound:

- `promised_square_bound` (`n ≥ 10¹⁹`): a `t`-query XOR decider on `Promised n` gives
  `7/64 ≤ (1344t + 4)√quadConst·n^{-13/12}`, by `maskedFinder_successProbOn` on the support of
  `posMix` and `finding_bound13_params_std` for the finder at `672t` value queries.
- `unique_bipartite_detection_lower` and `detection_lower` (`N ≥ 10²⁰`, XOR oracle):
  `N^{13/12}/10¹² ≤ t`; `_std` (value oracle): `N^{13/12}/(2·10¹²) ≤ t`. With `n = ⌊N/2⌋ ≥ 5·10¹⁹`
  (`promised_of_bip`), `√quadConst ≤ 2·10⁷`, `N ≤ 3n` and `3^{13/12} ≤ 4`, the slope is
  `4·(64/7)·1344·2·10⁷ ≈ 9.83·10¹¹ < 10¹²`, and `n^{13/12} ≥ n` forces `t ≥ 2·10⁸`, which absorbs
  the verifier cost `4`. All graphs reduce to the bipartite promise as in `Lower.detection_lower`.
- The standard XOR model, with the same constants: `detection_lower_plain`,
  `unique_bipartite_detection_lower_plain` and `unique_bipartite_detection_lower_plain_offDiag`
  (the full adjacency oracle on the promised graphs), as in `PlainEndpoints`.
- `theorem_1` and `theorem_1_bipartite`: [Ta, Theorem 1] in the paper's form,
  `∃ a > 0, ∃ N₀, ∀ N ≥ N₀, …`, with the witnesses `a = 10⁻¹²` and `N₀ = 10²⁰`.
- The private helpers `xorComputes_simToXor`, `bip_of_graph` (`Lower.Main`) and
  `padRead_some_val` (`PlainEndpoints`) are reproduced, and `three_rpow_le` has a `13/12`
  version. Everything else is public (`promised_of_bip`, `padIdx`, `adjRead_liftBip`, `liftBip`,
  `crossIdx`, `hasFourCycle_map_iff`, `xorComputes_restrictIdx`, and the library's `A.toXor`,
  `xorComputes_toXor`). The approved modules are unchanged.
- Tests and documentation: `Test/Axioms.lean` (thirty-two modules, pins on the ten endpoints),
  the new `Test/QuadraticEndpoints.lean` (every endpoint restated in full, with nonexistence
  forms, the paper's form, a comparison with the `Ω(N^{19/18})` bound, the planted finding bound
  and its constant, concrete workspaces and the standard model; imported by
  `QuantumQueryProblemsChecks.lean` and run by CI with the other drivers), the root docstring, the
  README row (both lower bounds, with their papers) and its checking section, and the [Ta]
  section of `PAPER_CORRESPONDENCE.md` (the changes of proof of Section 4). An EZLean reader
  (`papers/four-cycle-13-12/`) is a separate, optional step.

## 7. Risks

- **Constant bookkeeping.** Q5–Q7 chain many inequalities. Keep each lemma in the homogeneous
  form `a‖f‖² + b‖f‖∞²` with explicit numerals, and use round upper bounds (`10^k`) generously.
  The existing modules show that `nlinarith`/`positivity` handle such chains when the numerals
  are introduced as named constants.
- **The private library lemma.** CGZ (4.29) is private in the pinned library. Copying it (about
  250 lines with helpers) avoids a pin raise (D4). Upstreaming it, together with the general
  results of Q1–Q2, is a later library loop. A pin raise needs a full build of every problem
  library and all drivers.
- **Absorption threshold.** The two-difference moving lemma needs `R² ≥ R₀` for an absolute
  `R₀`, and `R = n^{1/4}`. This holds well inside `n ≥ n₁₃`.
- **Heartbeats.** Dense matrix identities over `(negDist n q).Supp` were fine in the existing
  development. Keep new identities at the level of abstract matrices with `Matrix.mul_assoc`
  and `noncomm_ring`, as the library does.
- **Route R.** If a step of Appendix B failed in Lean, the fallback is Route H for Sections
  6–7 only (Appendix A). Everything else in this plan is shared.

## 8. Decisions for the user

**Decided** by the user on 2026-12-30: D1 Route R; D2–D5 as proposed (the namespace and folder
`Quadratic`; the proposed numerals, to be confirmed in Q8; copy CGZ (4.29) into this repository;
Lemma 2 not formalized). D3 **revised** by the user on 2026-12-30, after Q8: `N ≥ 10²⁰` and
`N^{13/12}/10¹² ≤ t`.

- **D1** (Section 4.1): Route R, the resolvent `F_C(T) = (I + T H_C)⁻¹` with algebraic proofs
  (recommended), or Route H, the paper's heat semigroup with time integration.
- **D2**: the namespace and folder name `Quadratic` (proposed). Not a choice: the approved
  `Ω(N^{19/18})` endpoints stay as they are (Section 2).
- **D3**: the numerals of the explicit endpoints (proposed: `N ≥ 10³⁰` and
  `N^{13/12}/10²⁴ ≤ t`; Q8's constants, `√quadConst ≤ 2·10⁷` and `n₁₃ = 10¹⁹`, give these and
  also `N ≥ 10²⁰` and `N^{13/12}/10¹² ≤ t`, which the user chose). Not a choice: the plan
  delivers both the explicit endpoints and the existential `theorem_1`, `theorem_1_bipartite`.
- **D4**: copy CGZ (4.29) and its intermediate estimate `jNormSq_comm_le_sum` into the problems
  repository (proposed), or make them public in the library and raise the pin first.
- **D5**: whether to also formalize [Ta, Lemma 2] (decision comparison with row sums), with its
  implicit hypothesis `α, β ≥ 0` made explicit, and its majority-vote conclusion as an
  alternative final step. It is not needed for the endpoints.

## Appendix A. Route H: what the heat semigroup would need

- **The operator.** `heat H t = cfc (fun x : ℝ => Real.exp (-(t * x))) H` for Hermitian `H`,
  via Mathlib's continuous functional calculus for Hermitian matrices
  (`Matrix.IsHermitian.instContinuousFunctionalCalculus`, `Matrix.IsHermitian.cfc_eq`; with
  `open scoped MatrixOrder`, `cfc_mono`, `cfc_nonneg`, `cfc_le_one`, `cfc_mul`,
  `cfc_commute_cfc`). This gives `heat H 0 = 1`, the semigroup law, `0 ⪯ heat ⪯ 1` for `H ⪰ 0`,
  commutation with `H`, and `‖H·heat‖ ≤ 1/(et)`, `E_H(heat·g) ≤ ‖g‖²/(2et)`.
- **Constants and supremum norm.** `heat H t *ᵥ ket = ket` and `‖heat·f‖∞ ≤ ‖f‖∞`. A route is the
  Euler limit `heat H t = lim_k (resolvent (k/t) H)^k`, entrywise through the spectral
  formula, with L: `infNormSq_resolvent_mul_le` and closedness of the supremum-norm ball.
- **Derivatives.** Entrywise `HasDerivAt` of `t ↦ (heat H t * f) x a` (finite sums of scalar
  exponentials in the spectral formula), and of `t ↦ jNormSq (M * heat H t * f)`.
- **Time integration.** For arrays indexed by an admissible family: the Duhamel inequality
  `‖y(t)‖ ≤ ‖e^{−tA}y(0)‖ + ∫₀ᵗ ‖r‖` for `y′ = −Ay + r` (through the scalar lemma
  `φ′ ≤ 2√φ·ρ, φ(0) = 0 ⇒ √φ(t) ≤ ∫₀ᵗ ρ`); the energy identity (33) in integrated form
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`); (34) through `e^{−Kt}∫₀ᵗu`;
  integration by parts against `ω(t) = t + 1/n`; Cauchy–Schwarz in time
  (`integral_mul_le_Lp_mul_Lq_of_nonneg`); the integrals of `√(n/t)`, `min{n, t⁻¹}` and
  `1/(t + 1/n)`; continuity and integrability in `t` of every norm involved.
- **Then** Propositions 16 and 17 as written, and the same Q7–Q9.

Estimate: Q5–Q6 grow from about 1300 to about 3000 lines, plus about 1500 lines of semigroup and
integration infrastructure.

## Appendix B. Route R: the estimates at `t = T`

Write `R = 1/T`, `F = F_C = (I + H_C/R)⁻¹`, `g_C = F_C f`, `Aᵢ = [H_C, Dᵢ]`, and sum over an admissible
family `J`, `|J| ≤ n²`. Assume the hypotheses of Q1 and Q5: `pd ≤ 2/5`, `1 ≤ R ≤ n`,
`R² ≥ R₀` and `(np)² ≤ R³`, hence `np ≤ R²`. Constants `c` are absolute and change from line to
line; exceptional terms `poly(n)·b·‖f‖∞²` are dropped from the display.

1. **First differences.** `rectAvg_move` gives `‖Dᵢ g_C‖² ≤ 4‖F_C Dᵢ f‖² + (p/R)‖f‖²`. For a
   fixed first slot `i` there are at most `n` triples, `F_C ⪯ F_u` (`rectAvg_le_starAvg`), and
   `starAvg_block` sums `⟨Dᵢf, F_u Dᵢf⟩` over `star u`. The second slots are distinct for each
   first slot and lie in `star (v i)`, and there are at most `n` first slots. Hence
   `P₁(g)² ≤ c(nR + n²p/R)‖f‖² ≤ 2c·nR‖f‖²`, using `np ≤ R²`. This is `O(n^{5/4})‖f‖²`, as in
   (35) at `t = T`.
2. **Energy of first differences.** `DᵢF = FDᵢ + R⁻¹ F Aᵢ F` and `F H F ⪯ R F` give
   `E(Dᵢ g) ≤ 2R⟨Dᵢf, F Dᵢf⟩ + (1/(2R))‖Aᵢ g‖²` (Q2), and (14) bounds `‖Aᵢ g‖²` by
   `c(‖Dᵢ g‖² + p E(g))` with `E(g) ≤ (R/4)‖f‖²`. Summed as in 1:
   `∑_J (E(Dᵢg) + E(Dⱼg)) ≤ c(nR² + n + pn²)‖f‖² ≤ 3c·nR²‖f‖²`.
3. **Smoothed mixed differences (26′).** For fixed `i`, let `L` be the sum of the stars of the
   distinct vertices in `{u, v(i)}` (one star when `u = v(i)`), a partial sum of every `H_C` of
   the group. Lemma 13′ gives
   `‖F_C DⱼDᵢ f‖² ≤ c‖F_L DⱼDᵢ f‖²`, (22) for `L` gives `∑_{j ∈ star v(i)} ‖F_L Dⱼ(Dᵢf)‖² ≤ c·E_L(F_L Dᵢf)`,
   then `E_L(F_L Dᵢf) ≤ R⟨Dᵢf, F_L Dᵢf⟩ ≤ R⟨Dᵢf, F_u Dᵢf⟩`, and `starAvg_block` sums over `i`:
   `∑_J ‖F_C DⱼDᵢ f‖² ≤ cR²‖f‖²`.
4. **Mixed differences (Prop 16′).** The two-difference moving lemma (absorption, `R² ≥ R₀`) gives
   `‖DⱼDᵢ g‖² ≤ 4‖F DⱼDᵢ f‖² + cR⁻²(p‖Dᵢg‖² + p‖Dⱼg‖² + p²‖g‖² + p²E(g) + pE(Dᵢg) + pE(Dⱼg))`.
   Summing with 1–3 gives
   `P₂(g)² ≤ c(R² + pn/R + p²n²/R² + p²n²/R + pn + p/R² (n + pn²))‖f‖²`. Under `(np)² ≤ R³`
   and `R ≥ 1` every term is at most a constant times `R²` (for example `p²n²/R ≤ R²`), so
   `P₂(g)² ≤ c′R²‖f‖²`. At `p = n^{-2/3}/100` and `R = n^{1/4}`, the terms are
   `n^{1/2}, n^{1/12}, n^{1/6}, n^{5/12}, n^{1/3}` and smaller: `P₂(g)² = O(n^{1/2})‖f‖²`, as in
   (36).
5. **Query error (Prop 17′).** Put `w = w_C(e) ≤ 2`, `k_C = Kₑ g_C` and `q_C = (w/R) F_C k_C`.
   The inputs `k_C` depend on `C`. Items 1–3 sum star forms of one fixed input `f`, so they do
   not apply to `k_C`. Use the summed moving rule of Q5 with `z_C = k_C` and `y_C = F_C k_C`, and
   bound its inputs crudely, by contraction (`⟨Dz, F_C Dz⟩ ≤ ‖Dz‖²`), (20) and the expansions
   `DᵢKₑ = KₑDᵢ + [Dᵢ, Kₑ]` and `DⱼDᵢKₑ = KₑDⱼDᵢ + [Dⱼ, Kₑ]Dᵢ + [Dᵢ, Kₑ]Dⱼ + [Dⱼ, [Dᵢ, Kₑ]]`
   (all of `e, i, j` distinct):
   `Z₀ = ∑‖k_C‖² ≤ 4pn²‖f‖²`, `B₁ ≤ ∑(‖Dᵢk_C‖² + ‖Dⱼk_C‖²) ≤ 8pP₁(g)² + 16p²n²‖f‖²` and
   `B₂ ≤ ∑‖DⱼDᵢk_C‖² ≤ 16pP₂(g)² + 16p²P₁(g)² + 64p³n²‖f‖²`. For the exceptional terms,
   `‖k_C‖∞² ≤ 4‖f‖∞²` (`CondBern.infNormSq_recordComm_mul_le`). Then:
   - `P₀(q)² ≤ (4/R²)Z₀ ≤ (16pn²/R²)‖f‖²`, which is `O(n^{5/6})‖f‖²`;
   - `P₁(q)² ≤ (4/R²)(4B₁ + 2pZ₀/R) ≤ c(pn/R + p²n²/R²)‖f‖²`, which is `O(n^{1/6})‖f‖²`;
   - `P₂(q)² ≤ (4/R²)(4B₂ + (c/R²)(pP₁(y)² + p²(Z₀ + E₀(y)) + pE₁(y)))`. The first part is
     `c(p + p²n/R + p³n²/R²)‖f‖²`, which is `O(n^{-1/2})‖f‖²`. In the remainder,
     `E₀(y) ≤ RZ₀/4` has order `n^{19/12}` and `E₁(y) ≤ 2RB₁ + (2/R)(P₁(y)² + 2pE₀(y))` has
     order `n^{11/12}`. The bracket is therefore `O(n^{1/4})`, and with the factor `R⁻⁴` the
     remainder is `O(n^{-3/4})‖f‖²`.
6. **Section 8 of [Ta].** With `r_C ≤ 17`, (8), (9), the families of Lemma 18 and `M ≥ n⁴/16`:
   - local discrepancy on `rectThrough e`: `p⁻²·3·P₂(g)² = O(n^{11/6})‖f‖²`;
   - query error on `rectThrough e`: `P₀² + p⁻¹(P₀² + P₁²) + p⁻²(P₁² + P₂²) = O(n^{3/2})‖f‖²`
     (differences at `e` are dropped by `‖Dₑ x‖ ≤ ‖x‖`, with the order `DₑDᵢ` in (8));
   - query error on the one-endpoint classes:
     `12n·(P₀² + p⁻¹P₁² + p⁻²P₂²) = O(n^{11/6})‖f‖²`.

   Division by `M` gives `α = O(n^{-13/6})`, the rows of [Ta, Table 3]. The remainders are
   `poly(n)·b/M`, and the tail `b ≤ n^{-20}` makes `n²β = o(n^{-13/6})`.

## Checks performed while planning

- [Ta] was read in full against the PDF. Section 1 records three text-extraction artifacts,
  Section 3 the checks.
- Route R was checked step by step at the level of Appendix B, including every exponent of the
  final sum (`11/6` at the critical terms, `3/2` for the query error through `e`).
- Every existing declaration named in Sections 4, 5 and Appendix B was located in the sources at
  `e7ce999` and in the library at `194b3f5`. The privacy of CGZ (4.29)
  (`CondBern.jNormSq_comm_le`, `MovingDifference.lean`) was confirmed.
- On this branch, `lake build FourCycle` and both four-cycle drivers pass unchanged (1118
  declarations in 22 modules, 146 pins, axioms `propext`, `Classical.choice`, `Quot.sound`).
