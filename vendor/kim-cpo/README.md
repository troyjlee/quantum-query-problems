# Vendored: Kim's formalization of compressed permutation oracles

This directory holds part of the Lean formalization accompanying

> Sunyeop Kim, *Improved Soundness for Compressed Permutation Oracles*, IACR ePrint 2026/2135,

from <https://github.com/sunyeop/improved-soundness-compressed-permutation-oracle-lean>, commit
`5bf7e7a`. It is used for milestone P3 of the welded trees lower bound
(`docs/welded-trees/FORMALIZATION_PLAN.md`). Kim proves the per-query estimate that [WT26, (18)]
needs: for the compression isometry `I_s` of [WT26, (12)] and every state supported on the
permutation levels `≤ t`, with arbitrary workspace, forward and inverse XOR queries and coherent
controls, `‖(cpO_x I_s − I_s O_x) ψ‖ ≤ (4/√s) ‖ψ‖` when `4(t + 1) ≤ s`
(`QuantumOracle.FiniteSoundness.conditioning_bound`,
`QuantumOracle.ConditioningSoundness.lifted_query_error_le`). This replaces the
representation-theoretic estimates of [CM26] (Lemmas 4.9 and 4.11, Proposition 4.8).

**What is included.** Only the import closure of the modules used downstream: 119 project files
(`QuantumOracle/`, MIT) and 43 files of the vendored Etingof representation theory formalization
(`vendor/etingof-representation-theory/RepresentationTheory/`, Apache-2.0), with their original
paths. The files were copied unmodified from the upstream commit; their SHA-256 hashes agree with
upstream's `SOURCE_MANIFEST.json` (kept here). Upstream's other files (the final soundness
wrapper, the review tooling, the rest of the vendored library) are not included.

**Licenses.** The original project code is under the MIT license (`LICENSE`). The vendored Etingof
code is under the Apache License 2.0 (`vendor/etingof-representation-theory/LICENSE`, `NOTICE`,
`_provenance/`). `QuantumOracle/Proof/HookLengthFormula.lean` is adapted Apache-2.0 code from
ProofAtlas (`vendor/proofatlas/hook-length-formula/LICENSE`, `NOTICE`, `README.md`). See
`THIRD_PARTY_NOTICES.md`. Copyright, license and author headers in the files are preserved.
