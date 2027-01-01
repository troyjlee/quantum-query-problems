# Lab notes (c4proof agent)

## Supervisor environment note (read first - keep this section)

This machine's antivirus (corporate-managed Windows Defender; exclusions are
policy-locked) intermittently makes parallel Lean builds fail with random
errors of the form:

  error: <some module>.lean:1:0: failed to read file
  'E:\c4-lean-run\repo\.lake\packages\mathlib\...\Something.olean'
  (also .olean.private or .ir variants)

These are NOT caused by your code. Different random files fail each run and
every file is healthy on re-read. If a `lake build FourCycle` fails ONLY with
such read errors, just re-run the build; it converges. Do NOT edit proofs to
work around them. Real compile errors look completely different (type errors,
unsolved goals, unknown identifiers) and point at your file:line:col.

Add your own working notes below this section.

## Milestone 2 mathematics (proved in Improved/Pair.lean)

Setting: `negDist n q` is the no-rectangle law μ, `posDist n q C` the planted law μ_C, `rC` the
planting ratio with mass identity `μ_C(z,C) = rC · μ(z,∅)` (`posDist_mass_eq`). For distinct edges
i ≠ j of the rectangle C and a negative-support vector f, set

  Δ(z) := f(z,{i,j}) − f(z,{i}) − f(z,{j}) + f(z,∅)   (workspace vectors; wvecAt f (setC …))

**Claim (jNormSq_fPair_sub_le).** E_{μ_C}‖f_{ij} − f_i − f_j + f₀‖² ≤ (rC/p²) ‖D_j(D_i f)‖².

Proof skeleton actually formalized:
1. LHS = ∑_{y ∈ Supp μ_C} μ_C(y) ‖f_{ij}(z) − f_i(z) − f_j(z) + f₀(z)‖² (jNormSq_eq_sum_wvec);
   by the mass identity each summand is rC · μ(z,∅) · ‖Δ(z)‖².
2. RHS = ∑_{x ∈ Supp μ} g(x) where g is the conditional-variance summand of D_j(D_i f)
   (CondBern.jNormSq_condDiff_mul_eq): g(x) = p·μ(x)·‖D_i f(x+e_j) − D_i f(x)‖² when
   x_j = false and j is free at x, else 0.
3. Each planted y contributes the two fibre points x = (z,∅) and x = (z,{i}) (both have
   j-bit false and j free, since ∅, {i} ⊂ C.edges strictly — mass_pos_negDist_setC).
   On the full two-bit fibre of z = setC ∅ y.1:
   - D_i f differences across the j-bit: at base z it is −p·Δ, at (z,{i}) it is (1−p)·Δ
     (from the four fibre values of D_i f: p(f₀₀−f₁₀), (1−p)(f₁₀−f₀₀), p(f₀₁−f₁₁), (1−p)(f₀₁−f₁₁)
     — Round B wvecAt_condDiff_i_fiber);
   - mass ratio (1−p)·μ(z+e_i) = p·μ(z) (mass_update_true_eq);
   hence g(z,∅) + g(z,{i}) = p·μ(z)·p‖Δ‖² + p·μ(z+e_i)(1−p)‖Δ‖² = p²·μ(z,∅)·‖Δ‖².
4. Per-y identity: μ_C(y)‖…‖² = (rC/p²)·(g(∅) + g({i})); sum over y and bound
   ∑_y (g(∅(y)) + g({i}(y))) ≤ ∑_x g(x) by the two disjoint injections
   y ↦ (z,∅), y ↦ (z,{i}) into Supp μ (sum_comp_two_le_sum).
The key simplification vs. the original plan: no twoFiber regrouping of the RHS is needed —
the two injections hit exactly the fibre points where g is nonzero-relevant, and all other
g-terms are ≥ 0.

Key Lean facts used: `rw [fPair]` def-unfolds like fOne/fZero; `FinDist.wvecAt_coe`
(wvecAt f x.1 = wvec f x, @[simp]); `ite_eq_left ⟨h₁, h₂⟩` = if_pos for conjunctive
conditions; `rw …; rfl` tolerates beta-redexes left by `FinDist.wvec_ofWvec`.


## Supervisor note (Jan 29, ~01:30): keep individual edits SMALL
The model output limit truncates long responses; after two failed continuations the session dies with "Response still truncated" and three such exits abort the launcher run. Prevention: make each file edit/write ONE lemma or ONE proof block at a time - never emit a whole section or several lemmas in a single tool call. Keep prose short. Smaller diffs = no truncation = longer productive sessions.

## Milestone 4 route decision (session 2, 2026-12-29)

ROUTE: resolvent reformulation (RESOLVENT.md), NOT the heat flow (§7). Reasons:
- `resolvent` + full API already in library (`one_add_smul_mul_resolvent`, `resolvent_le_resolvent`,
  `commutator_resolvent`, `jNormSq_resolvent_mul_le`, `infNormSq_resolvent_mul_le`,
  `FinDist.phaseOp_comm_resolvent`).
- Lee's `rectAvg n q R C = resolvent R (rectOp n q C)` reusable verbatim with new scale R = n^{1/4}
  (t = 1/R = n^{-1/4}); `starAvg`, `starOp`, `rectOp`, `hC`, degree tail `negDist_probOf_maxDegIn_gt`,
  interaction counts `card_interact_le`/`blockInteract_star_le` all reusable.
- Heat route would need a new time-evolution + Duhamel + Gronwall + log integrals.

Feasibility check of RESOLVENT §2 (two-star estimate) on paper: VERIFIED (see below).
New scale/parameters: p = n^{-2/3}/100 (reuse `qOf`), R = n^{1/4}, t = 1/R. M4 target file plan:
- `Improved/Interact.lean` — general localized interaction sums for CondBern (for arbitrary h,
  not just D_i g): ∑_{j≠i} w_j ‖Λ_ij h‖² ≤ d‖h‖² + wmax·b·‖h‖∞². (Library private
  `sum_jNormSq_interactOp_condDiff_le` is the h = D_i g case.)
- `Improved/Partial.lean` — quadratic-form estimate for partial sums L of H_C:
  ‖Lg‖² ≤ K(‖H_Cg‖² + ℰ_{H_C}(g)) + err-terms, via anticomm_ge + ⟨g,Λ_ij D_i g⟩ = ‖Λ_ij D_i g‖²
  (D_i, Λ_ij commuting self-adjoint idempotents) + Interact.lean.
- `Improved/TwoStar.lean` — ‖F_C v‖² ≲ ‖F_L v‖² + err²‖v‖∞² via
  ‖u‖² = ⟨F_L v,(I+tL)F_C u⟩ (u = F_C v; F_L(I+tL) = I, self-adjointness) and the absorption.
- Then: first/second resolvent sums, summed commutators (single + double, needs Z_i = D_i − X_i
  machinery), families (M5), CompBound (M6), endpoints (M7).

Math check of the two-star estimate (RESOLVENT §2), recorded for the Lean proofs:
1. Quadratic-form estimate (partial sums): H = L + L' (complementary partial sums, weights
   λ, λ' with λ+λ' = w). H² = L² + LL' + L'L + L'², L'² ⪰ 0, so
   ‖Lg‖² ≤ ‖Hg‖² − ⟨g,(LL'+L'L)g⟩. Same-index part of LL'+L'L is 2λ_iλ'_i D_i ⪰ 0. Off-index:
   D_iD_j+D_jD_i ⪰ −pΛ_ij(D_i+D_j) (library `anticomm_ge`), and ⟨g,Λ_ij D_i g⟩ = ‖Λ_ij D_i g‖² ≥ 0
   (Λ_ij, D_i commuting self-adjoint idempotents: ⟨g,ΛD_ig⟩ = ⟨D_ig,ΛD_ig⟩ via Λ²=Λ, D_i²=D_i).
   Cross loss ≤ p∑_iλ_i∑_{j≠i}λ'_j(‖Λ_ijD_ig‖²+‖Λ_ijD_jg‖²) ≤ 2p·d(ℰ_L(g)+ℰ_{L'}(g))
   + err·‖g‖∞² ≤ 2pd·ℰ_H(g) + err²‖g‖∞², with pd ≤ 2/5 (`six_mul_p_mul_dThr_sq_le`).
   [NOTE: exact constant bookkeeping deferred to Lean; target form
   ‖Lg‖² ≤ 2‖Hg‖² + 2ℰ_H(g) + C·err·‖g‖∞².]
2. ‖(I+tL)F_Cu‖ ≤ ‖u‖ + t‖L'F_Cu‖: from (I+tL)F_C = I − tL'F_C (since (I+tH)F_C = I) and 1.
   applied to g = F_Cu, with t‖H_CF_Cu‖ = ‖(I−F_C)u‖ ≤ 2‖u‖ and
   t⟨F_Cu,H_CF_Cu⟩ = ⟨F_Cu,(I−F_C)u⟩ ≤ ‖u‖² (Cauchy–Schwarz + contraction).
3. ‖F_Cv‖² = ⟨F_Lv,(I+tL)F_C(F_Cv)⟩: apply 2 with u := F_Cv, infNormSq contraction of F_C.
   Young absorb: ‖F_Cv‖² ≤ 2‖F_Lv‖² + 2(err·‖v‖∞)²-shape.

Constants: uniform K's; final endpoint needs only α + n²β ≤ K n^{-13/6} (M6).

## Supervisor note (Dec 29, ~16:10): parallel work split - READ THIS
The supervisor (Hermes) is now drafting the q-family bounds module in parallel, in c4-lab/QFamilyDraft.lean (NOT in Improved/, so it does not affect your builds). Targets: B_0(q), B_1(q), P_2(q) per RESOLVENT.md (t*n*sqrt(p) etc. shapes), building on QueryArray querySource sums. DO NOT start the q-family module yourself - finish P_2(h) in FamilyBound.lean, then check c4-lab/QFamilyDraft.lean: if it has usable compiling lemmas, integrate/adapt them into Improved/QFamily.lean (rename/conventions as you see fit); if it is incomplete, proceed yourself and ignore it. Also see c4-lab/INTERFACE-DIGEST.md - a signature digest of the library files you keep re-reading (greps time out on this machine); use it to skip interface greps.

### Supervisor addendum (QFamilyDraft status)
c4-lab/QFamilyDraft.lean now COMPILES (only the contraction lemma has a marked TODO).
Done: per-block B_0(q) step jNormSq_queryErr_le + family sum sum_jNormSq_queryErr_family_le
(full proof from the contraction). To close jNormSq_rectAvg_mul_le (||F_C v||^2 <= ||v||^2):
RESOLVENT.md S1 route - multiply (I + tH)Fv = v against Fv; useful API found:
- QuantumQueryComplexity.JointState.Basic: jInner_self (jNormSq f = re (jInner f f)),
  jInner_nonneg_of_nonneg (0 <= B -> 0 <= jInner (B*f) f style), jInner_le_of_le,
  jNormSq_mul_le (B^H*B <= C -> bound), jNormSq_mul_le_smul, jNormSq_smul.
- Partial.lean:97 re_jInner_varOp_mul (private; varOp inner-product structure - the PSD
  energy nonneg bridge for rectOp = varOp-style operators lives here).
- The (I + (1/R)*H) * rectAvg = 1 identity: one_add_smul_mul_resolvent (used in
  QueryArray.one_add_smul_rectOp_mul_queryErr).
Then B_1(q)/P_2(q): apply ResolventDiff.condDiff_resolvent_vec_eq /
condDiff_condDiff_resolvent_vec_eq to q (hypothesis g = F b holds with b = t*a_C by
queryErr_resolvent_eq), bound the source terms with the QueryArray family sums and the
commutator terms with CommSums/CommTwo/SecondComm sums; constants per RESOLVENT.md S3.

### Supervisor update: QFamilyDraft COMPLETE (no sorry)
B_0(q) is done and compiles clean: sum_jNormSq_queryErr_family_le (sum ||q_C||^2 <= (16p/R^2) sum ||h_C||^2).
NOTE: the order-zero contraction already exists in Lee s library - StarAverages.jNormSq_rectAvg_mul_le
([CGZ Lemma 4.2], via FinDist.jNormSq_resolvent_mul_le). Use it; do not reprove. Integrate the draft
into Improved/QFamily.lean when you reach the q-family step.

### Supervisor update (post-OOM recovery, ~17:20)
QFamilyDraft.lean current state: B_0(q) family sum DONE+compiling; P_2(q) per-block
decomposition (jNormSq_condDiff_condDiff_queryErr_le) DONE modulo one trivial rewrite fix;
B_1(q) per-block decomposition (jNormSq_condDiff_queryErr_le) written, one elaboration
timeout under bisection. ALL three follow the same pattern: apply the ResolventDiff
identity to q with b=(1/R)*a_C via queryErr_resolvent_eq.symm, then parallelogram +
Lee contraction (StarAverages.jNormSq_rectAvg_mul_le) + smul-norm.
For your FamilySecond/FamilySecondSum plan: the per-block q-decompositions are ready to
lift - just add your family-sum wrappers (sum_le_sum over your B/S/C conventions).
TRAP (recorded for reuse): instantiating the CondBern identities for rectangles and
converting to negDist/rectAvg/rectOp spellings - do it via ascribed `have ... := by exact
condDiff_..._resolvent_vec_eq (negCB n q) (hC C) (hC_nonneg C) hR ... hqe.symm`
(your FamilyBound:247 idiom); do NOT use a standalone `have h := ...` then `exact h`
(separate elaboration can blow up whnf), and do NOT `show` the goal in negCB spellings
(HMul instance synthesis fails across mixed negCB/negDist types).

### Supervisor final handoff (~17:42)
QFamilyDraft.lean EXACT state: (1) B_0(q) per-block + family sum: VERIFIED COMPILING.
(2) P_2(q) per-block jNormSq_condDiff_condDiff_queryErr_le: complete proof, previously
reached the final scalar rewrite at default budget (hfin now fixed: single div_eq_inv_mul
then <- inv_pow, pow_two, ring) - expect it green at 8M heartbeats.
(3) B_1(q) per-block jNormSq_condDiff_queryErr_le: proof complete, identity-ascription
verified OK (bisected), downstream chain occasionally exceeds 4M heartbeats under CPU
contention - it is the SAME pattern P_2(q) proves; iterate on your side (you have fast
compile feedback) if 8M does not clear it. Both set_option maxHeartbeats 8000000.
Machine note: the recovery lake build slows everything - expect slow compiles until it
converges.
