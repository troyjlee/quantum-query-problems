# Port of Kim's formalization to this repository: change log

## In this repository

- The unmodified upstream files are commit `356ea91`, so `git diff 356ea91 -- vendor/kim-cpo`
  shows the whole port: the 24 edited files listed below, a modification notice before the
  imports of each (Apache-2.0 §4(b)), this log, and the README.
- The 162 vendored modules are listed in `QuantumQueryProblems/Test/KimOracleAxioms.lean`, which
  audits their axioms: `lake env lean --trust=0 QuantumQueryProblems/Test/KimOracleAxioms.lean`.
- Lake: the libs `QuantumOracle` (`srcDir = "vendor/kim-cpo"`) and `RepresentationTheory`
  (`srcDir = "vendor/kim-cpo/vendor/etingof-representation-theory"`) have `roots = []` and
  recursive `globs` and are default targets, so `lake build` builds them. `RepresentationTheory`
  keeps the vendored package's lean options except `weak.linter.mathlibStandardSet`, which is
  `false` here (style linters off); `QuantumOracle` has no options, as upstream.
- The rest of this file is the record of the port as it was done in a scratch package before
  integration (2026-11-16). Paths there are relative to that package: `QuantumOracle/...` is
  `vendor/kim-cpo/QuantumOracle/...`, `RepresentationTheory/...` is
  `vendor/kim-cpo/vendor/etingof-representation-theory/RepresentationTheory/...`, and `orig/` is
  commit `356ea91`. The logs, `CLOSURE.txt` and audit files it mentions are not in this repository;
  their results are re-established here by the build and the axiom driver above.

## Port record (scratch package): Lean v4.35.0-rc2 / Mathlib 0653561

Source: `sunyeop/improved-soundness-compressed-permutation-oracle-lean` at commit `5bf7e7a`, built on Lean v4.32.2 and Mathlib `905b958`.
Target: Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (the p1 manifest).
Unmodified originals of every closure file are in `orig/`. Paths and module names are unchanged:
- `QuantumOracle/...` is Kim's `QuantumOracle/...`;
- `RepresentationTheory/...` is Kim's `vendor/etingof-representation-theory/RepresentationTheory/...`.

The closure is 162 modules (`CLOSURE.txt`).

### Summary

`diff -ru orig/ .` over the closure: **24 files changed, 130 insertions, 131 deletions** (12 project files, 12 vendored). Full patch: `../logs/port-diff.patch`. The other 138 files are byte-identical to Kim's.

Not used anywhere: `sorry`, `admit`, new axioms, `native_decide`, `maxHeartbeats 0`. License, copyright and author headers are unchanged; I verified that the text before the first `import` is identical in all 24 files.

#### Root causes

| # | Mathlib/Lean change | Files | Fix |
|---|---|---|---|
| R1 | `MvPolynomial σ R` is now an `abbrev` for `AddMonoidAlgebra R (σ →₀ ℕ)`. `MvPolynomial.coeff m p` no longer exists; the coefficient is `p.coeff m` (`AddMonoidAlgebra.coeff`). | 7 vendored | Mechanical rewrite `MvPolynomial.coeff A B` → `(B).coeff A`, 49 sites (`../scripts/coeff_migrate.py`). |
| R2 | Same refactor: `ext` on matrices/functions valued in `MvPolynomial` now descends into coefficients. Old `congr 2; …; omega` and `congr 1; ext m` patterns no longer reach their intended goal. | Alternant, WeightCharacter | `congr 1` before `omega`; `funext` instead of `ext`. |
| R3 | `MonoidAlgebra.induction_on` case tags renamed `hM`/`hadd`/`hsmul` → `of`/`add`/`smul`. | 7 | Rename the `induction … with` alternatives. |
| R4 | `simp` no longer rewrites `⇑{ toFun := f, inj' := _ } x` (embedding coercion) after a definition is unfolded; `Function.Embedding.coeFn_mk` does not fire. | ResidualDatabase, HookLengthFormula, HookRowFactorization, TailBranching, SpechtBranchingPaths | `rfl` lemmas or term proofs (`Fin.lastCases_last (motive := …)`), short manual proofs. |
| R5 | Finset-builder / `Finset.univ.filter` membership: `simp` leaves `x ∈ {x ∈ s \| p x}`. | CommonDatabases, HookLengthFormula | `rw [Finset.mem_filter_univ]` or explicit `Finset.mem_filter.mpr/.mp`. |
| R6 | `WithLp.ofLp (v + w)` / `(c • v)` applied at a point is no longer simp-normalised to the pointwise form. | LevelEmbedding | `simp [hI] <;> rfl`. |
| R7 | `rw` checks the motive at implicit transparency (abbrev `Level N t` vs the underlying subtype). | RawHarmonic | `exact` instead of `rw`. |
| R8 | `Finset.prod_le_one` signature changed; the nonneg version is `Finset.prod_le_one₀`. | OverlapBounds | Rename. |
| R9 | `WellFoundedLT` anonymous constructor now takes `∀ a, Acc (· < ·) a`. | CharacterRigidity | `⟨wf.apply⟩`. |
| R10 | Typeclass search for `map_zero` on a `LinearEquiv` of submodules times out. | PartitionLinearEquivBoundsAndMonoidAlgebra | `LinearEquiv.map_zero`. |
| R11 | **The `WeightCharacter` blocker.** That file sets `set_option backward.isDefEq.respectTransparency false` file-wide (as do many vendored files, plus the lib option). Under the new `MvPolynomial = AddMonoidAlgebra`, this makes instance search for, e.g., `map_sub`/`map_sum` on `MvPolynomial.eval`/`MvPolynomial.map` wander into `Module ℂ (MvPolynomial (Fin N) ℚ)` and hit the heartbeat limit in whnf/isDefEq. Bisected in `../scratch/wc/`: the same proofs pass with the option at its default, and fail with it set to `false`. | WeightCharacter | `set_option backward.isDefEq.respectTransparency true in` on the 5 affected declarations only, each with a `-- [port]` comment. |

#### Statement-level edits (all R1, forced by the API rename; mathematical content unchanged): 17 lemmas and 1 definition body

In Mathlib `905b958`, `MvPolynomial.coeff m p` is the Finsupp evaluation `p m`. In `0653561`, `p.coeff m` is the same coefficient. Only the spelling inside these statements changed:

- `Alternant.lean`:
  - `coeff_sign_smul` (private), `coeff_eq_zero_of_alternating_of_eq`, `coeff_det_alternantMatrix_of_strictAnti`, `eq_zero_of_alternating_coeff_strictAnti_eq_zero`;
  - definition body of `partitionExpansionCoeff`.
- `PermutationPolynomialAuxiliary.lean`: `partitionPolynomialCoeff_eq_card_auxiliary`, `partitionPermutationValue_eq_coefficient`.
- `PartitionCharacterPolynomial.lean`: `coeff_add_monomial_mul`, `auxiliaryResultB`, `natCast_auxiliary_eq_coeff`, `coeff_eq_youngsRule_expansion'` (private), `coeff_eq_youngsRule_expansion` (private), `auxiliaryResultC`, `auxiliarySignSmul_eq_coefficient`.
- `PermutationPowerSeries.lean`: `auxiliaryPolynomial_coeff_eq_card_permutationIndexedAuxiliary`, `sum_auxiliaryPolynomial_coeff_mul_eq_factorial_mul_auxiliaryPowerSeries_coeff_auxiliaryFinsupp`.
- `PartitionPermutationRelations.lean`: `Auxiliary.coeff_eq_sum_partition_finset_pred`.
- `PartitionFormulas.lean`: `coeff_sum_X_pow_eq_multinomial` (private).

No `QuantumOracle.*` statement or definition changed.

### Per-file changes

#### Project (`QuantumOracle/`)

| File | Change | Why |
|---|---|---|
| `Model/CommonDatabases.lean` | `agreeingInputs_eq_fixedPoints`: `simp only [… Finset.mem_filter, Finset.mem_univ, true_and …]` → `rw [mem_agreeingInputs, Finset.mem_filter_univ, Equiv.trans_apply]` | R5 |
| `Model/LevelEmbedding.lean` | `embed`: `map_add'`/`map_smul'` proofs `simp [hI]` → `simp [hI] <;> rfl` | R6 |
| `Model/RawHarmonic.lean` | `raw_apply_of_size`: second `rw` → `exact AdjointCoefficients.adjoint_apply N t h ⟨I, hI⟩` | R7 |
| `Proof/ResidualDatabase.lean` | `mem_lift`: one-line `simp only` → `simp only` + 5-line constructor proof using `Prod.ext_iff` | R4 |
| `Proof/OverlapBounds.lean` | `Finset.prod_le_one` → `Finset.prod_le_one₀` | R8 |
| `Proof/GramConvolution.lean` | `induction … with \| hM \| hadd \| hsmul` → `\| of \| add \| smul` | R3 |
| `Proof/SpechtOrthogonal.lean` | same | R3 |
| `Proof/ResidualSpectralSymmetry.lean` | same | R3 |
| `Proof/HookLengthFormula.lean` (adapted ProofAtlas) | two `simpa [cellValEmbedding] using hd.1.symm` → `exact Finset.mem_singleton.mpr hd.1.symm`; `hookCells_eraseCorner`: `simp […]` followed by an explicit `Finset.mem_filter` iff (6 lines) | R4, R5 |
| `Proof/HookRowFactorization.lean` | `hookAt_shiftRow`: add `have hs : shiftRow p = (p.1 + 1, p.2) := rfl` and simp with it | R4 |
| `Proof/TailBranching.lean` | `removeTailCorner_rowLen`: `simp [shiftRow]` → `rfl` lemma `hs` plus `simp [hs]` | R4 |
| `Proof/SpechtBranchingPaths.lean` | `snocTuple_last`/`snocTuple_castSucc`: `by simp [snocTuple]` → `Fin.lastCases_last (motive := fun _ => Fin (N + 1))` / `Fin.lastCases_castSucc (motive := …) i` (statements unchanged) | R4 |

#### Vendored (`RepresentationTheory/`)

| File | Change | Why |
|---|---|---|
| `SymmetricPolynomials/Alternant.lean` | 12 × R1 rewrites (statements listed above, plus proofs); `alternant_det_associated_prod`: `congr 1` inserted before `omega` | R1, R2 |
| `GeneralLinearGroup/WeightCharacter.lean` | 13 × R1 rewrites (proof-level `have`/`change`/`show`/`suffices` terms); 2 × `congr 1` before `omega` (`alternant_det_associated_prod'`, `alternantDet_eq_sign_mul_vandermondeProd'`); `map_psumPart`: `congr 1; ext m; rw [Function.comp_apply, map_sum]; congr 1; ext i; simp […]` → `congr 1; funext m; simp only [Function.comp_apply, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.map_X]`; `set_option backward.isDefEq.respectTransparency true in` (with a comment) before `Auxiliary.det_ne_zero`, `map_psumPart`, `map_vandermondeProd`, `Auxiliary.eval_one_eq_weightMultiplicitySum`, `eval_one_aeval_pow` | R1, R2, R11 |
| `SymmetricGroup/PartitionCharacterPolynomial.lean` | 12 × R1 (statements listed above); 2 × R3 | R1, R3 |
| `Combinatorics/PermutationPowerSeries.lean` | 3 × R1 (statements) | R1 |
| `PermutationPolynomialAuxiliary.lean` | 2 × R1 (statements) | R1 |
| `YoungDiagram/PartitionFormulas.lean` | 3 × R1; one `change ((s • _)).coeff _ = _` needed the ascription `(… : MvPolynomial (Fin N) ℚ)` | R1 |
| `Auxiliary/PartitionPermutationRelations.lean` | 4 × R1 (one statement) | R1 |
| `FDRep/GroupAlgebraDecomposition.lean` | 2 × R3 | R3 |
| `Group/SimpleRepresentations.lean` | 1 × R3 | R3 |
| `PartitionLinearMapVanishing.lean` | 1 × R3 | R3 |
| `FiniteGroups/CharacterRigidity.lean` | `⟨wf⟩` → `⟨wf.apply⟩` | R9 |
| `PartitionLinearEquivBoundsAndMonoidAlgebra.lean` | `simp [h3, map_zero]` → `simp [h3, LinearEquiv.map_zero]` | R10 |

### Package configuration (`lakefile.toml`)

There are two libs:
- `QuantumOracle`, with no options, as in Kim's root package;
- `RepresentationTheory`, with the vendored package's `leanOptions` copied unchanged: `pp.unicode.fun`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true` (in this repository: `false`), `maxSynthPendingDepth = 3`, `weak.backward.isDefEq.respectTransparency = false`.

Kim's vendored package also had `enableArtifactCache = true` and a `lean_exe alignmentExport`; neither is used here.

### Pruning (investigated, not used)

The project reaches `WeightCharacter` only through vendored `Auxiliary.PartitionPermutationRelations` (imported by `QuantumOracle.Proof.SpechtFoundation`) and `Combinatorics.PartitionPolynomialAuxiliary` (imported by `YoungDiagram.PartitionFormulas`). They use `WeightCharacter.cycleType`, `partitionOfTuple` and `Auxiliary.cast_characterValue_eq`. The last of these is the character-value identity at line ~3250, which depends on most of the file (≈ lines 1944–3265), so an imports-only prune is not possible. Fixing the file (R11) was smaller.

### Verification of the green port (2026-11-16)

**Build.** `rm -rf .lake/build && lake build <the 162 modules of CLOSURE.txt>`:
- 9,092 jobs, 0 errors, 0 `declaration uses 'sorry'`;
- **380 s wall time** (804 s user) with prebuilt Mathlib;
- log: `../logs/port-clean-build.log`.

Slowest modules (s): `SimpleModule.SubtypeRepresentation` 191, `CentralizerDecomposition` 76, `GeneralLinearGroup.WeightCharacter` 41, `PermutationDegreeFour` 20, `PiTensorProduct.Constructions` 18, `Auxiliary.MutualCentralizers` 18, `FDRep.GroupAlgebraDecomposition` 17, `SymmetricPolynomials.Alternant` 15. Every project module takes 8 s or less.

**Axioms.** `../audit/PortAudit.lean`, run with `lake env lean` and with `--trust=0` (identical output). The following report exactly `[propext, Classical.choice, Quot.sound]`:
- `FiniteSoundness.conditioning_bound`, `ConditioningSoundness.lifted_query_error_le`;
- `audit_wt18_form`, which instantiates `conditioning_bound` directly;
- `audit_size_le_of_level`, `PolarEmbedding.candidate_uniform`, `PolarDegree.candidate_intertwines_projection`, `PolarInversion.candidate_intertwines`, `PermutationExtensions.card_extensions`;
- 11 supporting lemmas.

The `#check` statements of the six key lemmas are textually identical to the v4.32.2 build.

**Kernel replay.** `leanchecker` from the v4.35.0-rc2 toolchain, per module: **162/162 pass** (`../logs/leanchecker-port/status.txt`).

**Warnings.** 3,211 in the clean build: 84 in project files, 3,127 vendored.

| Kind | Count |
|---|---|
| Long lines | 1,804 |
| Whitespace | 516 |
| Deprecations | ≈ 305 |
| `haveI`/`letI` suggestions | 223 |
| Comment-style lints | 148 |
| Isolated `·` | 64 |
| Duplicated namespace | 51 |
| Module-doc position | 24 |
| Unused simp args | 17 |
| Unused section variables | 11 |
| Misc. | ≈ 20 |

Deprecations by name: `if_neg` 139, `if_pos` 89, `dif_pos` 29, `dif_neg` 21, `Set.mem_setOf_eq` 9, `if_true`/`if_false` 10, `MvPolynomial.coeff_zero`/`coeff_add` 5, `EuclideanSpace.single_apply` 4, plus a few singles and the deprecated import `Mathlib.Data.Real.Basic` in `Proof/OverlapBounds.lean`.

**Lake configuration (scratch package; in this repository the libs use recursive `globs` and are default targets, see the top of this file).** The libs here have no root module, and builds name the closure modules explicitly. Kim's aggregates `QuantumOracle.lean`/`RepresentationTheory.lean` import modules outside the closure. For integration, use `globs` or a new aggregate. Keep the vendored lib's `leanOptions`: its per-declaration `respectTransparency false` settings assume them.
