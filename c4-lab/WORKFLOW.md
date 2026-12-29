# Formalization plan for OpenCode

## Rules

Work on one small proposition per session. Read `c4-lab/STATUS.md` if present. Never edit historical proof files, the lockfile, the toolchain or old checks to make a new proof pass. Keep work under `four-cycle/QuantumQueryProblems/FourCycle/Improved/` with namespace `QuantumQueryProblems.FourCycle.Improved`. Use `c4-lab/` for development checks and logs. The Lake target is `FourCycle` with source root `four-cycle`. Its module prefix is `QuantumQueryProblems.FourCycle`. The old folder called `Lower` is a file path. Many of its declarations live directly in `QuantumQueryProblems.FourCycle`.

Write docstrings, use exact constants or quantified constants uniform in the size, workspace and inputs, and avoid new assumptions. Never use `sorry`, `admit`, new axioms, `native_decide`, compiler-trust shortcuts or changes to the model. A provisional estimate can be an explicit hypothesis of a clearly marked conditional lemma. Log every such hypothesis and discharge it before claiming the final result. Check actual signatures with `#check` and `#print`. A private helper from another module is usually unavailable. Build a small independent helper from public facts. Do not import a test into a proof.

For a fast check after the imports have built, use

```bash
lake env lean four-cycle/QuantumQueryProblems/FourCycle/Improved/Pair.lean
lake build QuantumQueryProblems.FourCycle.Improved.Pair
lake env lean --trust=0 c4-lab/Audit.lean
git status --short
```

Change the file and module names at each step. A plain `lake env lean` on source alone does not rebuild downstream imports. The new audit must explicitly import and list every new proof module, plus the theorem pins. The original audit covers a fixed list, even if the Lake glob builds additional files.

## Milestone 1

The first file is `Improved/Pair.lean`. Read `Lower/LocalComparison.lean` for `fOne` and `Lower/Distributions.lean` for `mass_pos_negDist_setC`. Also inspect `Rect.card_edges` and `setC`. Import `QuantumQueryProblems.FourCycle.Lower.LocalComparison`. The argument is that a pair of distinct edges in the rectangle has cardinality two, strictly less than four. The public positivity theorem accepts **any** strict subset. Derive positivity for each pair. Then define `fPair` by replacing the singleton in `fOne` by the two-element finset, and prove symmetry by extensionality of that finset. This file requires no spectral estimates. Add its import, module and theorem pins to the new audit.

## Milestone 2. Weighted mixed difference

Read `manuscript/sections/04-planting.tex`, especially the local differences lemma. Match the coefficient and order of multiplication
\[
 \mathrm{jNormSq}(f_{ij}-f_i-f_j+f_0)
 \le (r_C/p^2)\,\mathrm{jNormSq}(D_j(D_i f)).
\]
Use `posDist_mass_eq` and `CondBern.jNormSq_condDiff_mul_eq`. On each good exterior all four settings with the other two edges empty are permitted. For fixed exterior the masses of the four corners are proportional to $(1-p)^2,p(1-p),p(1-p),p^2$. Prove the centered product formula on those four corners. Sum contributions with an injection from (positive support point, two bits) to negative support points. State the symmetric version by swapping the indices. The two global projections need not commute. A scalar identity in `LocalAlgebra.lean` alone gives no weighted-vector estimate.

## Milestone 3. The comparison map

Use `C.edges.powersetCard 2` for the six unordered pairs. Following `fiveMap`, the matrix entries include the factor $\sqrt{\nu_C(y)}/\sqrt{\mu(x)}$. Sum integer coefficients $3,-2,1$ over the empty, singleton and pair layers respectively. The raw row sum $17$ in absolute value applies to the unweighted workspace formula. Prove the weighted `wvec` identity and preservation of the distribution ket. Prove vanishing phase discrepancy off the rectangle. On it, orient the three remaining slots and transport `eleven_phase` or reprove the identity by finset sums. Derive the local norm and phase inequalities. Keep the two orientations available on each pair.

## Milestone 4. Analytic ingredients and an early feasibility check

The draft uses a heat operator. The alternative in `RESOLVENT.md` uses the existing `rectAvg` at $R=n^{1/4}$. Choose one route, record it, and prove every changed estimate. Check the two-star estimate early. It is a critical dependency. The dependency library lives under `.lake/packages/QuantumQueryComplexity/QuantumQueryComplexity/Quantum/Records/`. Start with `Interaction.lean`, `CondBern.lean`, `MovingDifference.lean`, `PhaseCommutator.lean`, `Resolvent.lean` and `Resampling.lean`. Inspect `CondBern.diffComm_sq_le_interactOp`, `CondBern.diffComm_sq_le_interact_condDiff`, `CondBern.anticomm_ge` and `FinDist.phaseOp_comm_resolvent`. Reuse `Lower/Interactions.lean` and `Lower/StarAverages.lean`. Prove the single and summed commutator bounds separately, then the double bound. Use the exponential tail `negDist_probOf_maxDegIn_gt`. The weaker specialized `tail_le` alone does not justify arbitrary inverse powers.

## Milestone 5. Families and the sharp estimates

Define oriented families as in the admissible family definition in Section 6. Prove their size bound and the partition in Section 8. Show the polynomial estimates for the first and mixed differences on one family. For the query commutator these bounds require both recorded slots to differ from the query slot. For through-rectangles use contraction for any pair containing the query. For one-endpoint rectangles charge at most $12n$ families. The manuscript’s two tables provide separate accounting checks. Never replace weighted workspace vector norms with unweighted matrix entries.

## Milestone 6. Comparison bound

Build a new map on the mixed distribution by the pattern in `Lower/QueryError.lean`, with the factor $1/\sqrt{M}$ outside each block. The old `upsilon` is hardwired to `fiveMap`. Its theorem `queryBound` cannot give the improved exponent by respecializing a parameter. The goal for `CompBound` has constant-in-address nonnegative coefficients satisfying
\[
  \alpha+n^2\beta\le K n^{-13/6}
\]
for a uniform $K>0$ and all sufficiently large $n$. The estimate must hold for every finite workspace. Keep the supremum-norm error until this point. One explicit choice of shapes is $\alpha=K_0 n^{-13/6}$ and $\beta=n^{-10}\alpha$. In `Lower/Parameters.lean` reuse `qOf` and the density lemmas. Define a separate inverse averaging scale. The older `ROf` has a different exponent. For scalar arithmetic try substituting $u=n^{1/24}$, so $p=u^{-16}/100$ and $R=u^6$.

## Milestone 7. Convert to the public theorem

Two possible arguments are available. The direct decision proof in Section 3 needs a new decision comparison lemma. For a short formalization, instead follow `Lower/Finding.lean` with the new map and new `CompBound` and apply `QuantumQueryComplexity.theorem_4_1_std`. The latter is a value-oracle finding result. Use the existing verifier and `maskedFinder_successProbOn` from `Lower/MaskedFinder.lean`. The masked finder costs $672t$ value queries. The comparison charges $2(672t)+4$. The resulting target for the square instance is
\[
 7/64\le(1344t+4)\sqrt K\,n^{-13/12}.
\]
For $n$ sufficiently large absorb the additive constant. Transfer via `Lower.promised_of_bip` and the proof pattern in `PlainEndpoints.lean`, handling odd graph sizes. The old `promised_square_bound` conclusion itself has the weaker exponent. Finally compute the bound on the plain XOR model, not just the library’s value oracle. The correct pair index is `Plain.OffDiag N`. Check `c4-lab/Targets.lean`.

## Completion criteria

Independently restate both endpoint types in full, using the quantifiers from `Targets.lean`. Instantiate them with the new proofs. In particular, the constants must precede the order of the graph, the algorithm and the workspace, and the final theorem must have no analytic assumptions remaining. Confirm no final proof depends on a conjecture or a placeholder. Add dedicated improved axiom and endpoint tests in `four-cycle/QuantumQueryProblems/FourCycle/Test/` and preserve the old tests. Connect them to the checks target when ready for integration. Run the new audits, `bash c4-lab/check.sh` and finally `lake build`. Review the theorem types yourself. Record commit and toolchain. Keep private manuscripts out of public commits.

## Continuation prompt

> Read c4-lab/STATUS.md and the relevant milestone in c4-lab/WORKFLOW.md. Work on the single next lemma only. Check its dependencies in the actual source. State the intended Lean type and compare it with the paper. Prove it, compile the file, rebuild the module, update the new audit without dropping pins, and run it. Record the exact result and next task. If blocked, report the first unresolved Lean goal or false mathematical implication with a minimal example. Preserve the claims, toolchain, original sources and tests. No pushes or commits.
