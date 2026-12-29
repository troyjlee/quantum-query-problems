# Status

## Milestone 1 (Pair.lean) — DONE, compiles clean
`lake env lean four-cycle/QuantumQueryProblems/FourCycle/Improved/Pair.lean` exit 0.
Proved names (namespace QuantumQueryProblems.FourCycle.Improved):
- ssubset_of_card_lt_four, ssubset_of_card_eq_two (strict subset: card 2 < 4 edges)
- mem_powersetCard_two_iff
- mass_pos_negDist_setC_of_card_lt_four, mass_pos_negDist_setC_pair (positivity via mass_pos_negDist_setC)
- fPair (def), wvec_fPair, fPair_congr, fPair_symm (finset-extensionality symmetry)

## Milestone 2 (weighted mixed difference) — DONE, compiles clean
`lake env lean .../Improved/Pair.lean` exit 0 (no warnings); `lake build QuantumQueryProblems.FourCycle.Improved.Pair` OK.
Main theorem: `jNormSq_fPair_sub_le n q C hi hj hij f`:
  jNormSq (fPair n q C {i,j} f - fOne n q C i f - fOne n q C j f + fZero n q C f)
    ≤ rC n q C / q.p ^ 2 * jNormSq ((negDist n q).condDiff j * ((negDist n q).condDiff i * f))
for i ≠ j ∈ C.edges. (Swapped version: apply to (j,i) and use fPair_symm + sub commutativity — to be packaged in Milestone 3 if needed.)
Private helpers added (all compile):
- Fibres section (general CondBern μ): avoids_of_free, wvecAt_condDiff_mul_of_free (two-point formula at
  any positive-mass string), mass_update_true_eq, upd_upd_self_false, upd_w11_j_false, upd_w11_i_false,
  wvecAt_condDiff_bit_false/true, wvecAt_condDiff_i_fiber (4 values of D_i f on a full two-bit fibre),
  wvecAt_condDiff_i_sub_fiber (its two j-differences), fibre_condDiff_condDiff_eq
  (fibre identity: two j-false summands of the conditional variance of D_j(D_i f) sum to p²·mass·‖Δ‖²).
  Route: RHS via public CondBern.jNormSq_condDiff_mul_eq (no private sum_supp_eq_sum'/sum_eq_sum_oneFiber
  reproof needed — the two injections y ↦ (z,∅), y ↦ (z,{i}) cover exactly the needed fibre points).
- SetC section (reproved LocalComparison privates): setC_of_mem, setC_of_not_mem, present_of_uniqueRect,
  setC_edges_setC, setC_edges_of_present, eq_of_setC_eq, update_setC_empty, setC_pair_update
  (setC {i,j} y = update (update (setC ∅ y) i true) j true), singleton/empty_ssubset_edges, uniq,
  emptyPt, onePt (+ _coe, _injective), emptyPt_ne_onePt.
- sum_comp_two_le_sum: two disjoint injections with nonnegative summands ≤ full sum
  (via Sum.elim + sum_comp_le_sum_of_injective).
Structure of jNormSq_fPair_sub_le (template: LocalComparison.jNormSq_fOne_sub_fZero_le):
  jNormSq LHS = ∑_y mass_C y ‖wvec‖² (FinDist.jNormSq_eq_sum_wvec); per y, mass identity
  (posDist_mass_eq) + wvec linearity (wvec_add/sub, fPair/fOne/fZero def-unfolds via rw,
  wvec_ofWvec) + setC_pair_update/update_setC_empty give = rC · mass(z,∅) · ‖Δ‖²;
  RHS = ∑_x g x with g the jNormSq_condDiff_mul_eq summand; on x = emptyPt y / onePt y the
  if-conditions hold (bits false at j since j ∉ {∅,{i}}-layers; Free via mass positivity of
  strict-subset setCs) and fibre_condDiff_condDiff_eq converts g-sum to p²·mass(z,∅)·‖Δ‖²;
  per-y equality mass_C‖…‖² = (rC/p²)(g(∅)+g({i})); sum and sum_comp_two_le_sum finish.
Lean notes: `rw [fPair]` (def-unfold in rw) works as for fOne/fZero; `ite_eq_left ⟨h₁,h₂⟩`
selects the then-branch from a proof of a conjunctive condition (if_pos replacement);
`rw ... ; rfl` closes goals differing only by beta-redexes from wvec_ofWvec.

## Milestone 3 (eleven-point comparison map, PairMap.lean) — DONE, compiles clean
`lake env lean .../Improved/PairMap.lean` exit 0 (2026-12-29); audit: 60 declarations, pins OK.
Proved (namespace ...FourCycle.Improved), on top of the earlier items:
- Counting section (private, general α/M): sum_ite_ne_self, sum_ite_ne_self'
  (∑_j∈s [j≠i]·g i = (|s|−1)·g i), sum_offDiag_eq_sum_prod_ite (offDiag sum = diag-zeroed
  square sum; via disjoint_diag_offDiag + sum_union + two explicit `have` identities),
  sum_offDiag_fst/snd (∑_{p∈s.offDiag} g p.k = (|s|−1)•∑_i g i, for k = 1,2).
- fMix (def, mixed difference f_{ij}−fᵢ−fⱼ+f₀), fMix_symm, wvec_fMix
  (+ private wvec_fZero/wvec_fOne — the Lower privates are not exported).
- elevenMap (def): coef √μ_C(y)/√μ(x) times 3·[x=(z,∅)] − 2·∑_{i∈edges}[x=(z,{i})]
  + (1/2)·∑_{p∈edges.offDiag}[x=(z,{p.1,p.2})] (each unordered pair weight 1).
- wvec_elevenMap_mul: wvec(T_C f) = 3•f(z,∅) − 2•∑_i f(z,{i}) + (1/2)•∑_p f(z,{p.1,p.2}).

Lean lessons this session (important for the remaining lemmas):
- CRITICAL PARSE TRAP: an unparenthesized `if … then 1 else 0` followed by `-`/`+` swallows
  the rest of the expression into the else-branch (if extends maximally). The original
  elevenMap def silently defined a different (wrong) map; the weighted identity was then
  FALSE and field_simp could not close it. Fix: parenthesize every ite inside sums.
  (`•` binds tighter than `-`, so the theorem statements were fine.)
- rw [Finset.sum_mul] is (∑ f i)*a = ∑ f i*a (right factor); rw [← Finset.sum_mul] pulls a
  right factor OUT of a sum. rw [Finset.mul_sum] pushes a left factor IN. Combined with
  targeted explicit arguments rw [Finset.mul_sum (s := (Finset.univ : Finset X))] /
  rw [Finset.sum_comm (s := …) (t := …)] one can push/swap only the intended block
  (avoids both ping-pong of repeated sum_comm and misfiring mul_sum on inner sums).
- Lambdas inside rw […] argument lists mis-elaborate (metavariables get assigned from the
  wrong subterm). Restructure as explicit `have h : <full statement> := …` first.
- fiveMap's finish per-x: simp only [fiveMap]; rw [← Finset.sum_mul]; push_cast; field_simp
  (hν : √μ_C(y) ≠ 0, hμ : √μ(x) ≠ 0 in context). Works verbatim for elevenMap once the
  def parses correctly (three blocks: coefficients 3, −2, 1/2).

Remaining Milestone 3 declarations (next):
- elevenMap_mul_eq: DONE (line 262 of PairMap.lean)
- elevenMap_mulVec_ket: DONE (line 304)
- phaseComm_elevenMap_of_not_mem: DONE (line 337)
- phaseComm_elevenMap_mul_of_mem: DONE (line 365)
- jNormSq_elevenMap_mul_le: DONE (line 491)
- jNormSq_phaseComm_elevenMap_mul_le: DONE (line 542)
All six compile clean in one file with the earlier wvec_elevenMap_mul.

## Milestone 4 (analytic ingredients) — IN PROGRESS (session 2)

ROUTE DECIDED: resolvent reformulation (c4-lab/RESOLVENT.md), not the heat flow §7.
Reasons recorded in NOTES.md: library `resolvent` API complete (`one_add_smul_mul_resolvent`,
`resolvent_le_resolvent`, `commutator_resolvent`, `FinDist.phaseOp_comm_resolvent`);
`rectAvg`/`starAvg`/`starOp`/`rectOp` reusable verbatim at new scale R = n^{1/4};
heat route would need time evolution + Duhamel + Gronwall.
New parameters: p = n^{-2/3}/100 (reuse `qOf`), R = n^{1/4}, t = 1/R = n^{-1/4}.
Two-star estimate math VERIFIED on paper (see NOTES.md for the three-step derivation).

Done so far (Improved/Interact.lean, compiles clean exit 0):
- `jNormSq_interactOp_mul` — ‖Λ_{ij} h‖² = ∑ₓ Λ_{ij}(x)‖h x‖² (library private identity reproved).
- `sum_jNormSq_interactOp_le` — localized interaction bound for ARBITRARY h (manuscript (5.10)):
  good-event interaction ≤ d, failure prob ≤ b, ∑w ≤ wmax ⇒
  ∑_{j≠i} w_j‖Λ_{ij}h‖² ≤ d‖h‖² + wmax·b·‖h‖∞². (Needed d ≥ 0 hypothesis.)
- `re_jInner_interactOp_condDiff_mul` — ⟨g, Λ_{ij}D_i g⟩.re = ‖Λ_{ij}D_i g‖²
  (commuting self-adjoint idempotents; helper `mul_self_of_commute_idem`).
  Note: `open scoped Matrix` needed for ᴴ.

DONE (session 3, 2026-12-29): Improved/Partial.lean — `lake build
QuantumQueryProblems.FourCycle.Improved.Partial` OK; axioms of the main results are exactly
[propext, Classical.choice, Quot.sound] (checked via c4-lab/Scratch.lean #print axioms).
Public: `varOp_add` (varOp (λ+λ') = varOp λ + varOp λ'), `re_jInner_sq_mul_self`
(⟨g, B²g⟩.re = ‖Bg‖² for self-adjoint B), and the MAIN THEOREM `jNormSq_varOp_partial_le`:
  with λ,λ' ≥ 0, ∑λ ≤ λmax, ∑λ' ≤ λ'max, good event G (failure prob ≤ b, b ≥ 0) on which the
  λ- and λ'-weighted interactions of every coordinate are ≤ d (d ≥ 0), for every g:
  jNormSq (varOp λ * g) ≤ jNormSq (varOp (λ+λ') * g) + 2·p·d·⟨g, H g⟩.re
    + 8·p·λmax·λ'max·b·‖g‖∞².
Private helpers (all compile): jInner add/sum/smul/neg-right linearity (jInner_sum_right' has an
INDEPENDENT index type κ — the sum index must not be forced to the register type!), re_ofReal_mul,
varOp_mul_vec, re_jInner_varOp_mul, re_jInner_varOp_mul_varOp_mul (double-sum expansion),
varOp_conjTranspose (self-adjointness), sum_sum_erase_swap/sum_diag_off/sum_pair_split (copied
CommonBlock privates + diag/off split), re_jInner_cross_eq (cross term = 2λᵢλ'ᵢ‖Dᵢg‖² +
ordered pairs), interactOp_symm', re_jInner_pair_ge ((4.19) + projection identity), offdiag_ge,
sum_weight_aux_le (∑wᵢ(d‖Dᵢg‖² + cb‖Dᵢg‖∞²) ≤ d∑wᵢ‖Dᵢg‖² + 4wmax·c·b·‖g‖∞²),
interactV1_le/interactV2_le (localization of the two interaction parts, V₂ via sum swap +
interactOp symmetry). Main-theorem proof: H² = L² + (LL'+L'L) + L'² via noncomm_ring on
Matrix Supp Supp (heterogeneous products distributed first with Matrix.add_mul), energy identity
FinDist.jInner_varOp_mul, final linarith over explicit atoms with ring-bridges (hgoal2/hgoal8)
because linarith does not ring-normalize nonlinear atoms like `2*p*d*E` vs `p*d*E`.
Lean lessons: `↑r` with r : ℝ next to `•` on ℂ-matrices may elaborate with the ℝ-instance
(Algebra ℝ ℂ + Pi) — ALWAYS write `((x : ℝ) : ℂ)` explicitly (this is what the library's
anticomm_ge uses); Matrix.smul_mul fires directly (no .symm) on varOp's smuls; `rw [h]` inside
a `have` must specialize the right parameter ((g := …) not (f := …)); library `FinDist.*` lemmas
need the FinDist. qualifier despite `open QuantumQueryComplexity`.

Next: Improved/TwoStar.lean (RESOLVENT.md §2: ‖F_C v‖² ≲ ‖F_L v‖² + err²‖v‖∞² via
‖u‖² = ⟨F_L v, (I+tL)F_C u⟩ with the four-crossing term bounded by jNormSq_varOp_partial_le
applied to g = F_L v with λ = h_C restricted, λ' = the rest). Then resolvent sums (M5),
CompBound (M6), endpoints (M7).

DONE (session 4, 2026-12-29): Improved/TwoStar.lean — `lake env lean` exit 0, `lake build
QuantumQueryProblems.FourCycle.Improved.TwoStar` OK, `lake build FourCycle` OK (2923 jobs),
axioms of the main theorem exactly [propext, Classical.choice, Quot.sound]. MAIN THEOREM
`jNormSq_resolvent_partial_le`: with λ,λ' ≥ 0, ∑λ ≤ λmax, ∑λ' ≤ λ'max, good event G
(failure prob ≤ b) on which the λ- and λ'-weighted interactions of every coordinate are
≤ d, d ≥ 0, 0 < R, p·d ≤ R, for every v:
  jNormSq (resolvent R (varOp (λ+λ')) * v) ≤ 21 * jNormSq (resolvent R (varOp λ) * v)
    + 2·p·λmax·λ'max·b·R⁻²·‖v‖∞².
Private helpers (all compile): jInner_neg_left' (needs Matrix.conjTranspose_neg too),
jInner_smul_right'' (2nd-arg homogeneity via Matrix.mul_smul), re_ofReal_mul',
re_jInner_le_mul/abs_re_jInner_le_mul (Young in m = a² form; Real.sqrt m needs m > 0),
jNormSq_sub_le_two (via jNormSq_add_le_two + ← sub_eq_add_neg), Step-1 lemma
`jNormSq_varOp_mul_resolvent_le`: ‖λ'(F_C u)‖² ≤ 6R²‖u‖² + 8pλmaxλ'max b‖u‖∞²
(jNormSq_varOp_partial_le with λ↔λ' swapped — reconcile (λ'+λ) = (λ+λ') by funext BEFORE
rw; resolvent identity H·F_C = R•(u − F_C u) via mul_resolvent; energy term
⟨F_C u, u − F_C u⟩.re ≤ ‖u‖²; cross term 2pdR·(...) ≤ 2R²‖u‖² from p·d ≤ R; infNormSq
contraction), and the abstract Step-2 lemma `twoStar_algebra` (L, L', FC, FL abstract
matrices with hermiticity + inverse identities as hypotheses; Young m = 4 and m = 28;
t²R² = 1; absorbs 13/56 of X to get 21 and 1/5·8 ≤ 2). Lesson: explicit-argument K in
twoStar_algebra (implicit K broke positional application); PosSemidef needs
`open scoped Matrix MatrixOrder ComplexOrder`; after Complex.sub_re the goal shape is
(a − b).re with b already real — rw jInner_sub_right' FIRST then Complex.sub_re.
Lean traps this session: `field_simp` can fully close a goal (trailing `ring` errors
"No goals"); `show` → `change` (style linter); λ'-vs-λ swap in the quadratic-form call
needs hfun : (λ'+λ) = (λ+λ') rewritten into the hypothesis, not the goal.

Next: M5 (first/second resolvent sums), M6 (CompBound), M7 (endpoints in Main.lean).

## Milestone 4b (summed commutator estimate, CommSums.lean) — DONE (session 5, 2026-12-29)

DONE (session 5): Improved/CommSums.lean MAIN THEOREM `sum_jNormSq_comm_varOp_le` —
`lake env lean` exit 0; `lake build QuantumQueryProblems.FourCycle.Improved.CommSums` OK;
`lake build FourCycle` OK (2924 jobs); axioms of the main theorem exactly
[propext, Classical.choice, Quot.sound] (c4-lab/Scratch.lean #print axioms).
Statement: with w ≥ 0, ∑w ≤ wmax, good event G (μ-failure prob ≤ b) on which every
coordinate's weighted interaction ∑_{j≠i} w_j [Interact i j] ≤ d (d ≥ 0), for every g:
  ∑_i w_i ‖(D_i H − H D_i) g‖² ≤ 3 (p d)² ⟨g, H g⟩.re + 4 p² (3d + wmax) wmax² b ‖g‖∞²,
where H = varOp w (the manuscript's (5.summed)). Energy coefficient O((pd)²) not O(p² d wmax):
both interaction sums keep their indicators and coincide after the index swap.
Private helpers added this session (all compile):
- qNormSq_comm_row_le' — per-row commutator bound ‖[D_i, H] g‖² ≤ p²(...)(row + col) via (4.19)
  library lemma (CondBern.jNormSq_diffComm_le'-style expansion of D_i H − H D_i into four
  bracket terms with the two same-index brackets ≥ 0 dropped; needs CondBern. qualifier).
- jNormSq_comm_le_sum' — ‖[D_i, H] g‖² ≤ d ∑_{j≠i} w_j ‖[D_i, D_j] g‖² + 4 p² wmax² b ‖g‖∞²
  (per-i: qNormSq_comm_row_le' + row/col jNormSq row bounds + jNormSq_le_sum row split +
  infNormSq_condDiff_mul_le ‖D_i g‖∞² ≤ 4‖g‖∞² + Finset.mul_sum bookkeeping).
- sum_w_comm_le — weighted sum over i of jNormSq_comm_le_sum' (Finset.sum_le_sum +
  mul_le_mul_of_nonneg_left; ring-bridge identity e per i, then sum_add_distrib + ← mul_sum).
- sum_w_interact_second_eq — second-slot interaction sum = first-slot sum (index swap via
  the file's sum_sum_erase_swap' + interactOp_symm'' Λ_{ij} = Λ_{ji} + ring per summand).
- sum_w_diffComm_le — weighted pair-commutator double sum ≤ p²(1+p)·(first + second slot)
  (per-i inner_comm_local_le, same pull-out pattern).
- two_mul_one_add_le / eight_mul_one_add_le — scalar helpers 2(1+x)y ≤ 3y, 8(1+x)y ≤ 12y
  for x ≤ 1/2 (p ≤ 1/2 = CondBern.p_le_half field), via nlinarith on (1−2x)y ≥ 0.
Main-theorem assembly: h1 = sum_w_comm_le, h2 = sum_w_diffComm_le, hswap, h3 =
sum_w_interact_first_le; d·h2+swap+2×h3 gives the U-bound 2p²(1+p)(d·ℰ + 4wmax²b‖g‖∞²);
final linarith over atoms (p²d²ℰ, p²d wmax²b‖g‖∞², p²wmax³b‖g‖∞²) with ring-bridges hrw/hrw2
and the two scalar helpers. Nonnegativity: hE via jInner_varOp_mul + sum_nonneg; hc/hX/hY via
nested mul_nonneg — the CONSTANT 4 needs its own innermost `mul_nonneg (by norm_num) …` layer.
Lean lessons: nested mul_nonneg with `sq_nonneg _` leaves metavariables when a numeric constant
sits in the product — add (by norm_num) as the constant's nonneg proof; long-line linter fires
on docstrings (re-wrap at 100 cols).

Next: M5 (first/second resolvent sums), M6 (CompBound), M7 (endpoints in Main.lean).

## Milestone 5 (ResolventSums.lean) — first sum DONE (session 6), second sum DONE (session 7)

DONE (session 6): Improved/ResolventSums.lean — FIRST resolvent sum
`sum_jNormSq_resolvent_condDiff_le` (manuscript §6 eq:res1): with w ≥ 0, ∑w ≤ wmax, good
event G (μ-failure prob ≤ b) on which every coordinate's weighted interaction ∑_{j≠i}
w_j [Interact i j] ≤ d, d ≥ 0, R ≥ 1, pd ≤ 1:
  ∑_i w_i ‖F D_i g‖² ≤ 8 ℰ_H(F g) + 8 p²(3d + wmax) wmax² b ‖g‖∞²,  F = resolvent R (varOp w).
Route: commutator identity F D_i = D_i F + R⁻¹ F [D_i,H] F (from library commutator_resolvent,
private resolvent_condDiff_add/_mul_eq), triangle 2a²+2b², contraction, summed commutator
estimate at F g.

DONE (session 7, 2026-12-29): SECOND resolvent sum `sum_re_jInner_condDiff_resolvent_le`
(eq:res2) in the same file — `lake env lean` exit 0 no warnings; `lake build
QuantumQueryProblems.FourCycle.Improved.ResolventSums` OK; axioms of BOTH main theorems
exactly [propext, Classical.choice, Quot.sound] (Scratch.lean).
  ∑_i w_i ⟨D_i g, F D_i g⟩.re ≤ 7 R ‖g‖² + 6 p²(3d + wmax) wmax² b ‖g‖∞².
Route: split ⟨D_i g, F D_i g⟩ = ⟨g, D_i F g⟩ + R⁻¹⟨D_i g, F A_i F g⟩ (new private
jInner_condDiff_mul' : ⟨D_i g, D_i u⟩ = ⟨g, D_i u⟩ via condDiff_isHermitian/condDiff_mul_self);
first part telescopes via re_jInner_varOp_mul to ⟨g, H F g⟩.re = R(‖g‖² − ⟨g, F g⟩.re) ≤ R‖g‖²
(resolvent PSD: Matrix.nonneg_iff_posSemidef.mpr (resolvent_posDef _ _).posSemidef +
jInner_nonneg_of_nonneg; H F = R(I−F) via mul_resolvent); second part: move F across
(jInner_mul_right + resolvent_isHermitian), Young (re_jInner_le_half), eq:res1 +
sum_jNormSq_comm_varOp_le at F g, energy ℰ_H(F g) ≤ R‖g‖² (from HF identity + contraction).
NOTE constants: 7R not 3R (library CondBern.lemma_4_5 gives 3R for unit block weights — usable
downstream for star sums). Private helpers added: jInner_condDiff_mul'.
Lean lessons: mul_le_of_le_one_left (hb : 0 ≤ b) (h : a ≤ 1) : a * b ≤ b puts the ≤1 factor
LEFT — align shapes accordingly; final bounds R*(A−N) ≤ R*G are nonlinear — first linarith the
inner A−N ≤ G then mul_le_mul_of_nonneg_left; Complex.sub_re needs jInner_sub_right' FIRST
(the subtraction sits INSIDE jInner's 2nd arg); in trace proofs D*(D*u) needs explicit
← Matrix.mul_assoc (D) (D) u to expose D*D for condDiff_mul_self.

Next: M5 remaining (family estimates: two-star application + first/second difference bounds on
one family, RESOLVENT.md §2 end), M6 (CompBound), M7 (endpoints in Main.lean).

## Milestone 5 (family estimates, FamilySums.lean) — DONE (sessions 8–10, 2026-12-29)

DONE (session 10): `sum_jNormSq_rectAvg_secondDiff_family_le` (manuscript §6 Lemma lem:before
eq:before2, resolvent form) AND `sum_jNormSq_rectAvg_firstDiff_family_le` (eq:before1) —
`lake env lean` exit 0 no warnings; `lake build QuantumQueryProblems.FourCycle.Improved.FamilySums`
OK; `lake build FourCycle` OK (2926 jobs); axioms of BOTH family theorems exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean #print axioms). Statements (grouped form:
B ⊆ star u, S i ⊆ star (v i), C i j ∋ u, v i; hb0/hbg/h1/h2/hR as in ResolventSums):
- eq:before2: ∑_{i∈B} ∑_{j∈S i} ‖F_{C(i,j)} D_j D_i f‖² ≤ 1176 R² ‖f‖²
  + (57456 R p² (D²+n) n³ + 256 p n⁴) b ‖f‖∞², D = dThr n q.
- eq:before1: ∑_{i∈B} ∑_{j∈S i} (‖F_{C(i,j)} D_i f‖² + ‖F_{C(i,j)} D_j f‖²)
  ≤ 14 n R ‖f‖² + 12 p² (9D²+n) n³ b ‖f‖∞².
Assembly: per-i `family_group_le` (g = Dᵢf) + Finset.sum_le_sum + sum_add_distrib; energy
pulled out via Finset.mul_sum then `sum_family_energy_le` (second resolvent sum at star
weights w = star-indicator of u, d = 3D², wmax = n via card_star); errors via
`sum_family_err_le` (infNormSq_condDiff_mul_le ≤ 4, card B ≤ n, R⁻² ≤ 1); final scalar
comparison A' ≤ A with slack terms c1 = p²D²N²(57456RN−9072R−48384N) ≥ 0,
c2 = p²N³(57456RN−1008R−5376N) ≥ 0 via 9072(RN−R)+48384(N(R−1)) and
1008(RN−R)+5376(N(R−1))+51072RN decompositions (needs case split n = 0 — then B = ∅ —
vs 1 ≤ n). eq:before1: order lemma jNormSq_rectAvg_condDiff_le at u (inner sum = card·energy,
card ≤ n) / at v i (group ≤ star sum via sum_le_sum_of_subset_of_nonneg, then
sum_family_energy_le at (v i)); groups ≤ n via card B ≤ n.
Private helpers (sessions 9–10, all compile): sum_family_energy_le (∑_{i∈B⊆star u}
⟨Dᵢf, F_u Dᵢf⟩.re ≤ 7R‖f‖² + 6p²(9D²+n)n²b‖f‖∞² via sum_re_jInner_condDiff_resolvent_le at
star-indicator weights, htpd via p_mul_dThr_sq_le), sum_family_err_le (per-group error sums
≤ 2688p²(18D²+2n)n³b‖f‖∞² + 256pn⁴b‖f‖∞²).
Lean lessons: `rw [Finset.sum_add_distrib]` CANNOT rewrite a nested ∑i∑j(F+G) (outer binder
blocks pattern) — use `simp only [Finset.sum_add_distrib]` (descends under binders); after
`simp [Finset.sum_const]` a residual distribution goal may remain — append `ring`; `show`-style
linter fires under `lake build` (package leanOptions) but NOT under `lake env lean` — use
`change` for defeq bridges ((negCB n q).p ↔ q.p); n = 0 kills rw of `hn : n = 0` into
`#(star u)` (dependent motive) — use omega on the Nat-level card bound instead.
All RESOLVENT.md §2 obligations (shared-star + family sums) are now formalized.

## Milestone 6 part 1 (CommTwo.lean: corrected difference Zᵢ) — DONE (session 11, 2026-12-29)

DONE (session 11): Improved/CommTwo.lean — `lake env lean` exit 0 no warnings; `lake build
QuantumQueryProblems.FourCycle.Improved.CommTwo` OK; axioms of all five public results exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean #print axioms). Manuscript §5 Lemma lem:two
up to the first display, for a general CondBern ι:
- bitMul μ i (Xᵢ = diagonal mult. by xᵢ), freeProj μ i (Pᵢ = diagonal free indicator), zOp μ i
  (Zᵢ = Dᵢ − Xᵢ), all hermitian (isHermitian_diagonal_real helper).
- zOp_mul_zOp: Zᵢ² = p • Pᵢ — entrywise free/forced fibre case analysis; free fibre spanned by
  a = update x i false, b = update x i true (mass positivity via mass_pos_iff + Avoids.mono),
  Fintype.sum_eq_add a b, entries Za = p, Zb = −p, Zab = Zba = −√(p(1−p)) via zOp_apply_free +
  bitWeight false/true = 1−p/p; x,y each ∈ {a,b} via eq_update_of_agreeOff'/update_eq_update…,
  four end cases with Complex-coerced Real.mul_self_sqrt bridging.
- one_sub_freeProj_posSemidef / freeProj_le_one (Pᵢ ≤ I, diagonal 0/1).
- zOp_sq_le: Zᵢ†Zᵢ ≤ p • 1 (hermiticity + Z² = pP + P ≤ I + PosSemidef.smul).
- jNormSq_zOp_mul_le: ‖Zᵢ g‖² ≤ p‖g‖² (jNormSq_mul_le_smul).
Private helpers: agreeOff_update', eq_update_of_agreeOff', update_eq_update_of_agreeOff',
zOp_apply (entry formula; needs FinDist.condDiff unfold + one_apply), zOp_apply_of_not_free
(rows vanish on forced fibres; forced ⇒ xᵢ = false via μ.free_of_true), zOp_apply_free.
SESSION-11 BUILD FIX (FEEDBACK.md): coercion in bitMul/freeProj defs must be OUTSIDE the ite
(((if c then (1:ℝ) else 0 : ℝ) : ℂ)) so it is defeq to isHermitian_diagonal_real's output.
Lean lessons: ᴴ binds tighter than application — write (zOp μ i)ᴴ; √-product rewrite after
push_cast merges coerced negatives needs a stated Complex-coerced mul_self_sqrt have +
simp only [neg_mul_neg]; rw [hxi : cases Bool] then Function.update_eq_self to identify
fibre points; split_ifs on vacuous conditions (x = a with x.1 i decided) leaves ring goals
needing per-branch push_cast.

Next: M6 part 2 (CommTwo.lean continued): [D_ℓ, Z_j] machinery — bitMul contraction,
[D_j,Z_j] bound via [X,Z] + triangle (≤ 4p‖g‖²), D_ℓ X_j = X_j D_ℓ (ℓ≠j, entrywise via
Matrix.mul_diagonal/diagonal_mul + AgreeOff), [D_ℓ,Z_j] = diffComm ℓ j (ℓ≠j),
‖diffComm ℓ j g‖² ≤ p²‖Λ_{ℓj} g‖² (library diffComm_sq_le_interactOp + jNormSq_mul_le),
then eq:Zenergy ℰ_H(Z_j g) ≲ p(ℰ_H(g)+‖g‖²) + err²‖g‖∞² (via re_jInner_varOp_mul +
sum_jNormSq_interactOp_le from Improved/Interact.lean). Then lem:secondcomm (eq:second),
lem:K (query-phase commutators), array machinery (D_r g = F D_r b + tF R_r(g)), §4
interface, M7 endpoints.

## Milestone 6 part 2 (CommTwo.lean: commutators with Z, eq:Zenergy) — DONE (session 12)

DONE (session 12, 2026-12-29): Improved/CommTwo.lean extended (23 new declarations: 9 public
+ 14 private) — `lake env lean` exit 0 no warnings; `lake build
QuantumQueryProblems.FourCycle.Improved.CommTwo` OK; `lake build FourCycle` OK (2927 jobs,
project audit 1118 declarations/22 modules clean); axioms of all nine public results exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean #print axioms). Manuscript §5 Lemma
lem:two second display + eq:Zenergy, general CondBern ι:
- jNormSq_bitMul_mul_le / infNormSq_bitMul_mul_le — Xᵢ is an L² and a supremum contraction
  (‖Xᵢg‖² ≤ ‖g‖², ‖Xᵢg‖∞² ≤ ‖g‖∞²; entry formula bitMul_mul_apply + qNormSq_smul).
- condDiff_bitMul_comm — Dᵢ Xⱼ = Xⱼ Dᵢ for i ≠ j (library FinDist.commute_condDiff_diagonal
  at the bit indicator; hd from AgreeOff i x.1 y.1 and j ≠ i).
- condDiff_sub_zOp — [D_k, Z_j] = μ.diffComm k j for k ≠ j (D_k commutes with X_j; ring
  identity + sub_zero; CondBern.diffComm unfolded for the final defeq step).
- condDiff_sub_zOp_self — [D_j, Z_j] = [X_j, Z_j] (pure noncomm_ring after unfold zOp:
  D_j = Z_j + X_j).
- jNormSq_condDiff_sub_zOp_self_le — ‖[D_j, Z_j] g‖² ≤ 4p‖g‖² (triangle 2a²+2b²; the two
  terms ‖X_j(Z_jg)‖² ≤ ‖Z_jg‖² ≤ p‖g‖² and ‖Z_j(X_jg)‖² ≤ p‖X_jg‖² ≤ p‖g‖²).
- jNormSq_condDiff_sub_zOp_le — ‖[D_k, Z_j] g‖² ≤ p²‖Λ_{kj} g‖² for k ≠ j (library
  diffComm_sq_le_interactOp + jNormSq_mul_le, then smul pulled out of jInner with
  re_jInner_interactOp_mul: ⟨g, Λ_{ij}g⟩.re = ‖Λ_{ij}g‖²).
- infNormSq_zOp_mul_le — ‖Z_j g‖∞² ≤ 10‖g‖∞² (manuscript's ‖Z_j g‖∞ ≤ 3‖g‖∞, squared with
  the constant loosened for the parallelogram form: 2·4 + 2·1; wvec_sub + qNormSq_neg'
  helper + infNormSq_condDiff_mul_le + infNormSq_bitMul_mul_le).
- re_jInner_varOp_zOp_le — MAIN THEOREM eq:Zenergy: with w ≥ 0, ∑w ≤ wmax, good event G
  (μ-failure prob ≤ b) on which the weighted interaction of j obeys
  ∑_{k≠j} w_k [Interact j k] ≤ d (d ≥ 0), for every g:
  ⟨Z_j g, H Z_j g⟩.re ≤ 2p⟨g, Hg⟩.re + (8p·wmax + 2p²·d)‖g‖² + 2p²·wmax·b·‖g‖∞².
Private helpers: jInner_smul_right'/re_ofReal_mul (Partial privates),
qNormSq_add_le_two'/jNormSq_add_le_two'/jNormSq_neg_eq/jNormSq_sub_le_two' (parallelogram;
MovingDifference privates), bitMul_mul_apply, re_jInner_interactOp_mul,
interactOp_symm' (CommSums private copy), condDiff_mul_zOp (D_ℓ(Z_jg) = Z_j(D_ℓg) +
[D_ℓ,Z_j]g; matrix calc with mul_assoc/sub_add_cancel/add_mul), 
sum_jNormSq_condDiff_zOp_le (summed parallelogram; Finset.sum_le_sum (s := univ) +
simp only [Finset.sum_add_distrib] + ← Finset.mul_sum),
sum_erase_jNormSq_condDiff_sub_zOp_le (off-diagonal commutator sum ≤ p²(d‖g‖² +
wmax·b·‖g‖∞²) via sum_jNormSq_interactOp_le at i := j, Λ-index swap done per-summand by
rw interactOp_symm' inside the per-ℓ bound), qNormSq_neg' (pointwise negation). Main-theorem assembly: FinDist.jInner_varOp_mul
(ρ explicit!) energy expansions at Z_j g and g; Finset.add_sum_erase splits the commutator
sum into w_j·self + off-diagonal; w_j ≤ wmax via Finset.single_le_sum; final calc with a
ring step.
Lean lessons: rectangular matrix products need Matrix.sub_mul/Matrix.add_mul (the generic
sub_mul has all factors in one type); noncomm_ring proves matrix identities once defs are
unfolded (unfold zOp), but commutative ring NEVER applies to Matrix Supp Supp ℂ; a calc
whose chain-end differs from the goal only by summand order leaves an unsolved goal
attributed to the whole `by` block — make the last calc step the exact statement (then
rw [Matrix.mul_assoc, add_comm] closes); explicit (s := Finset.univ) is needed for
Finset.sum_le_sum when the membership hypothesis is discarded; the erase lemma is
Finset.ne_of_mem_erase (namespaced); rw [← Finset.mul_sum] does not match ∑ w ℓ * f ℓ
(left factor depends on the bound variable), so constant factors can be pulled safely;
Finset.sum_congr rfl fun … with undetermined f/g mis-elaborates — restructure as a
per-summand rewrite inside a hypothesis instead.

Next: lem:secondcomm (eq:second, new file SecondComm.lean): [H, D_jD_i] = A_jD_i + A_iD_j +
[D_j, A_i] (eq:splitcomm); first two terms via the eq:single machinery (CommSums
per-coordinate bounds), the X_j part of [D_j, A_i] via ‖[X_j,[D_j,D_i]]g‖ ≤ ‖[D_j,D_i]g‖
(contraction) + op bound, the Z_j part via eq:single applied to g and Z_j g with
‖Z_j g‖∞ ≤ 3‖g‖∞ (infNormSq_bitMul_mul_le + infNormSq_condDiff_mul_le + triangle) and
eq:Zenergy for ℰ_H(Z_j g) — now available as re_jInner_varOp_zOp_le and infNormSq_zOp_mul_le; then lem:K (query phase: ‖K_e‖op ≤ 2√p, ‖[D_i,K_e]‖op ≤ 2p,
‖[D_j,[D_i,K_e]]‖op ≤ 4p^{3/2} via K_e = [D_e, Q_e] + FinDist.phaseOp_comm), array
machinery (D_r g = F D_r b + tF R_r(g)), §4 interface, M7 endpoints (promised_13_12,
detection_13_12) in Main.lean.

## Milestone 6 parts 3–4 (SecondComm.lean: eq:single, improved eq:Zenergy, eq:second) — DONE
(sessions 13–14, 2026-12-29; session 13's STATUS entry was lost to a truncation, recorded here)

Session 13 created Improved/SecondComm.lean with eq:single. Public:
- jNormSq_interactOp_mul_le — ‖Λ_{ij} h‖² ≤ ‖h‖² (interaction projection contraction).
- jNormSq_comm_single_le — MAIN eq:single: with w ≥ 0, ∑w ≤ wmax, good event G (μ-failure
  prob ≤ b) on which the weighted interaction of i obeys ∑_{k≠i} w_k[Interact i k] ≤ d,
  d ≥ 0, p·d ≤ 1: ‖[D_i, H] g‖² ≤ 2‖D_ig‖² + 2p·ℰ_H(g) + (6p·wmax + 4p²·wmax²)·b·‖g‖∞².
Private (session 13): parallelogram/norm/inner helpers (jNormSq_add_le_two'', _neg_eq',
_sub_le_two'', _add_three_le, jInner_smul_right'', re_ofReal_mul', qNormSq_sum_smul_le',
sqrt_qNormSq_sum_le'', qNormSq_row_eq'), row/comm machinery (condDiff_comm_varOp'',
condDiff_comm_varOp_mul_apply'', jNormSq_diffComm_le'', qNormSq_comm_row_le'',
jNormSq_comm_le_sum'', inner_comm_local_le', sum_interact_first_per_le,
sum_interact_second_le), X_j-part machinery (bitMul_comm_varOp, bitMul_comm_singleComm,
bitMul_comm_diffComm, jNormSq_diffComm_mul_le, jNormSq_bitMul_comm_diffComm_le,
jNormSq_bitMul_part_le), Z_j-part (jNormSq_condDiff_zOp_le: ‖D_i(Z_jg)‖² ≤ 2p‖D_ig‖² +
2p²‖g‖²; jNormSq_zOp_part_le: ‖[Z_j,S_i]g‖² ≤ 2p‖S_ig‖² + 2‖S_i(Z_jg)‖²).

Session 14 completed eq:second. File now 37 declarations (4 public + 33 private);
`lake env lean` exit 0; `lake build QuantumQueryProblems.FourCycle.Improved.SecondComm`
OK; `lake build FourCycle` OK (2928 jobs, project audit clean); axioms of
jNormSq_comm_two_le, re_jInner_varOp_zOp_le', re_jInner_varOp_zOp_le exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean). New public:
- re_jInner_varOp_zOp_le' — improved eq:Zenergy (pointwise w_k ≤ 2): ⟨Z_jg, HZ_jg⟩.re ≤
  2p⟨g,Hg⟩.re + (16p + 2p²d)‖g‖² + 2p²·wmax·b·‖g‖∞²; the ‖g‖² coefficient loses the wmax
  factor, which keeps eq:second's ‖g‖² coefficient wmax-free. (Session-13 docstring said
  "8p + 2p²d" — that dropped the parallelogram factor 2; corrected to 16p.)
- jNormSq_comm_two_le — MAIN eq:second (squared form, §5 lem:secondcomm): under hw, hw2
  (w ≤ 2), ∑w ≤ wmax, i ≠ j, good event G with BOTH interaction bounds (hdi for slot i,
  hdj for slot j, each ≤ d), d ≥ 0, p·d ≤ 1:
  ‖[H, D_j D_i]g‖² ≤ 8‖D_jD_ig‖² + 8‖D_iD_jg‖² + 48p(‖D_ig‖² + ‖D_jg‖²) + 384p²‖g‖²
  + 8p(ℰ_H(D_ig) + ℰ_H(D_jg)) + 48p²ℰ_H(g) + (720p·wmax + 480p²·wmax² + 32p³·wmax)·b·‖g‖∞².
New private (session 14): jNormSq_add_four_le (4-term parallelogram), private copies of
CommTwo's Zenergy helpers for the improved version (interactOp_symm'', condDiff_mul_zOp'',
sum_jNormSq_condDiff_zOp_le', sum_erase_jNormSq_condDiff_sub_zOp_le'), jNormSq_bitMul_part_le'
(‖[X_j,S_i]g‖² ≤ 16p²‖g‖² via w_j ≤ 2 and mul_self_le_mul_self), comm_two_apply
(eq:splitcomm as an exact ring identity [H,D_jD_i]g = −(S_j(D_ig) + S_i(D_jg) + [Z_j,S_i]g
+ [X_j,S_i]g), noncomm_ring after `unfold zOp`, then Matrix.neg_mul/add_mul distribution).
Route: split + neg + 4-term parallelogram → 4(‖S_jD_ig‖² + ‖S_iD_jg‖² + ‖[Z_j,S_i]g‖² +
‖[X_j,S_i]g‖²); first two via jNormSq_comm_single_le at D_ig/D_jg + infNormSq ≤ 4 (hA4/hB4);
[Z_j,S_i] via jNormSq_zOp_part_le → (8p)‖S_ig‖² (hSg8: eq:single at g, scaled, p ≤ 1) +
8‖S_i(Z_jg)‖² (hSZ8: eq:single at Z_jg with jNormSq_condDiff_zOp_le,
re_jInner_varOp_zOp_le' + 16p + 2p²d ≤ 18p from p·d ≤ 1, infNormSq_zOp_mul_le ≤ 10);
[X_j,S_i] via jNormSq_bitMul_part_le'; final linarith (48p‖D_jg‖² enters as nonneg slack,
matching the symmetric manuscript statement).
Lean lessons session 14: (1) `mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hp)`
leaves an unsolved `0 ≤ ?m` whenever the expected type does not syntactically match
`?c * a ≤ ?c * b` — extract the nonneg side condition as its own fully typed
`have h16p : 0 ≤ 16 * μ.p := …` first; `.trans_eq (by ring)` fails the same way, use calc
steps with the hypothesis's exact RHS text; (2) linarith DOES distribute `4 * (a+b+c+d)`
into 4a+4b+4c+4d (numeral × sum is linear), so the final assembly needed no ring-bridge —
only consistent atom text between hypotheses and goal; (3) for p²d ≤ p-style facts state
the bridge with the goal's exact bracketing (`2 * μ.p ^ 2 * d = 2 * μ.p * (μ.p * d)` by
ring, then mul_le_mul_of_nonneg_left) since differently-bracketed products are distinct
linarith atoms; (4) `rw [jNormSq_neg_eq']` after the split-identity rewrite handles the
leading minus, and `refine (jNormSq_add_four_le _ _ _ _).trans ?_` leaves a clean
distributable goal.

Next: lem:K (new file QueryComm.lean): K_e = [D_e, Q_e]; ‖K_e‖op ≤ 2√p (K_e = [Z_e,Q_e]
since X_e commutes with Q_e), ‖[D_i,K_e]‖op ≤ 2p (= [[D_i,D_e],Q_e] since D_i commutes
with Q_e), ‖[D_j,[D_i,K_e]]‖op ≤ 4p^{3/2} (X_j commutes with D_i, D_e, Q_e); needs
operator-norm packaging of the diffComm bounds; then array machinery (D_r g = F D_r b +
tF R_r(g)), §4 interface, M6 CompBound (α + n²β ≤ K n^{-13/6}), M7 endpoints
(promised_13_12, detection_13_12) in Main.lean.

## Milestone 6 part 5 (QueryComm.lean: lem:K, all three query commutator bounds) — DONE
(session 15, 2026-12-29)

DONE (session 15): Improved/QueryComm.lean — `lake env lean` exit 0 no warnings;
`lake build QuantumQueryProblems.FourCycle.Improved.QueryComm` OK (2804 jobs); axioms of
all four public results exactly [propext, Classical.choice, Quot.sound] (Scratch.lean).
Manuscript §5 Lemma lem:K for a general CondBern ι, in squared-norm (jNormSq) form on
every finite workspace:
- jNormSq_recordComm_mul_le — ‖K_e g‖² ≤ 4p‖g‖² (library CondBern.recordComm_sq_le via
  jNormSq_mul_le_smul; first lem:K bound).
- jNormSq_condDiff_comm_recordComm_le — for i ≠ e, ‖[D_i,K_e]g‖² ≤ 4p²‖g‖² (library
  CondBern.condDiff_comm_recordComm_sq_le; second lem:K bound).
- bitMul_comm_recordComm — X_j commutes with K_e for j ≠ e (public; the Commute-API
  combination of condDiff_bitMul_comm and the new diagonal-diagonal commutation).
- jNormSq_condDiff_comm_recordComm_comm_le — MAIN, third lem:K bound: for pairwise
  distinct i, j, e, ‖[D_j,[D_i,K_e]]g‖² ≤ 16p³‖g‖². Route: X_j commutes with [D_i,K_e]
  (bitMul_comm_condDiff_comm_recordComm: X_j commutes with D_i and with K_e), so by the
  general ring fact comm_sub_comm_eq [D_j,M] = [D_j − X_j, M] = [Z_j,M]; parallelogram +
  jNormSq_zOp_mul_le (‖Z_j h‖² ≤ p‖h‖²) + jNormSq_condDiff_comm_recordComm_le
  (‖[D_i,K_e]h‖² ≤ 4p²‖h‖²) give 2·4p³ + 2·4p³ = 16p³.
Private helpers: bitMul_comm_phaseOp (diagonals commute via diagonal_mul_diagonal),
bitMul_comm_condDiff_comm_recordComm, comm_sub_comm_eq (abstract: C*M = M*C ⇒
[D,M] = [D−C,M]; rw sub_mul/mul_sub then abel), parallelogram copies
(qNormSq_add_le_two'', jNormSq_add_le_two'', jNormSq_neg_eq', jNormSq_sub_le_two'').
Lean lessons session 15: `Commute` is constructed by `unfold Commute SemiconjBy; exact h`
and combined with Commute.sub_right/mul_right (.eq extracts a*b = b*a); in
`rw [Matrix.sub_mul, Matrix.mul_sub, h]` the rewrites fire on the FIRST matching
instance only (the LHS), so bracket-level commutation hypotheses must be applied through
an abstract-variable helper lemma (comm_sub_comm_eq) instead of in-place rewriting.
NOTE: the first two lem:K bounds are also available in op-norm PSD form directly from the
library (CondBern.recordComm_sq_le, CondBern.condDiff_comm_recordComm_sq_le); PhaseCommutator
must be imported explicitly (no Improved file imported it before).

Next: array machinery (new file, RESOLVENT.md §3): per-block identities
D_i g = F(D_i b − t[D_i,H]g) and D_j D_i g = F(D_j D_i b − t([D_j,H]D_i g + [D_i,H]D_j g
+ [D_j,[D_i,H]]g)) for g = F b; then family/query-error assembly (§8 partition:
rectThrough/oneEndRow/oneEndCol + 12n families), M6 CompBound (α + n²β ≤ K n^{-13/6}),
M7 endpoints (promised_13_12, detection_13_12) in Main.lean.

## Milestone 6 part 6 (ResolventDiff.lean: array identities) — DONE (sessions 16, 2026-12-29)

DONE (session 16): Improved/ResolventDiff.lean — `lake env lean` exit 0 (re-verified this
session); `lake build FourCycle` OK (2930 jobs, audit clean: 1118 declarations, 22 modules,
axioms [propext, Classical.choice, Quot.sound]). Public (general CondBern ι, RESOLVENT.md §3):
- op_resolvent_vec_eq — the general array identity: if `g = F b` (F = resolvent R (varOp w))
  then for EVERY square block B: `B g = F (B b) + R⁻¹ • (F ([H,B] g))`. Route: library
  commutator_resolvent (`[B,F] = R⁻¹ F [H,B] F`), rearranged via abel into B·F form, then
  applied to b with mul_assoc regrouping.
- condDiff_resolvent_vec_eq — order one: `D_i g = F (D_i b) + R⁻¹ • (F ([H,D_i] g))`.
- condDiff_condDiff_resolvent_vec_eq — order two: `D_j D_i g = F (D_j D_i b) + R⁻¹ •
  (F ([H, D_j D_i] g))` (the commutator expands by eq:splitcomm, bounded by
  SecondComm.jNormSq_comm_two_le).
Session-16 build fix (round-15 failure, FEEDBACK.md): `rw [Matrix.mul_assoc]` failed on
`D_j * (D_i * g)` (the goal LHS was already right-associated while mul_assoc's LHS pattern
`A * B * C` parses left-associated) — use `rw [← Matrix.mul_assoc (D_j) (D_i) g, …]` with
EXPLICIT arguments to left-associate the goal first, then exact-apply the general identity.
Lean lesson: forward `rw [Matrix.mul_assoc]` only matches LEFT-associated products; for a
right-associated target use `← Matrix.mul_assoc a b c` with all three arguments given.

Next: query-error source array (new file QueryArray.lean, RESOLVENT.md §1/§3): from
Lower/RectangleSums.rectAvg_phase_comm ([Q_e,F_C] = (h_C(e)/R)·F_C·K_e·F_C) derive
q_C = t·w_C(e)·F_C K_e h_C and (I+tH_C)q_C = t·w_C(e)·K_e h_C; then eq:sources bounds
P_0(a)² ≤ 16p·P_0(h)² etc. via QueryComm lem:K bounds; then family-level h bounds
(B_1(h), P_2(h)), §8 partition, M6 CompBound, M7 endpoints.

## Milestone 6 part 7 (QueryArray.lean: query error identities + eq:sources) — DONE
(session 17, 2026-12-29)

DONE (session 17): Improved/QueryArray.lean — the file left broken by session 16 was
repaired and completed; `lake env lean` exit 0 no warnings; `lake build FourCycle` OK
(2931 jobs); axioms of all TWELVE public results exactly [propext, Classical.choice,
Quot.sound] (Scratch.lean). Public (namespace ...FourCycle.Improved):
- rectSmooth (h_C = F_C f), queryErr (q_C = [Q_e,F_C]f), querySource (a_C = h_C(e)•K_e h_C)
  — all three noncomputable (rectAvg is noncomputable).
- queryErr_eq — q_C = (h_C(e)/R) • F_C (K_e h_C) (library rectAvg_phase_comm applied to f,
  rearranged; finish by simp only [Matrix.mul_assoc] to reassociate both sides).
- queryErr_resolvent_eq — q_C = F_C (t • a_C), t = R⁻¹ (hscal: scalar identity
  t•h_C(e) = h_C(e)/R via smul_smul + div_eq_inv_mul + Complex.ofReal_mul/inv).
- one_add_smul_rectOp_mul_queryErr — (I + t H_C) q_C = t • a_C (resolvent identity).
- queryErr_eq_zero_of_hC_eq_zero — q_C = 0 off the query.
- condDiff_condDiff_recordComm_eq — exact second-order expansion
  D_j D_i (K_e g) = K_e D_j D_i g + [D_j,K_e] D_i g + [D_i,K_e] D_j g + [D_j,[D_i,K_e]] g
  (three applications of the private condDiff_mul_eq D(Mg) = M(Dg) + [D,M]g).
- eq:sources order 0/1/2 (jNormSq_smul_recordComm_le, jNormSq_condDiff_smul_recordComm_le,
  jNormSq_condDiff_condDiff_smul_recordComm_le): for 0 ≤ c ≤ 2,
  ‖c•K_e g‖² ≤ 16p‖g‖²; ‖D_k(c•K_e g)‖² ≤ 32p‖D_k g‖² + 32p²‖g‖² (k ≠ e);
  ‖D_j D_i(c•K_e g)‖² ≤ 64p‖D_j D_i g‖² + 64p²(‖D_i g‖²+‖D_j g‖²) + 256p³‖g‖²
  (i,j,e pairwise distinct) — via condDiff_condDiff_recordComm_eq + 4-term parallelogram +
  the three QueryComm lem:K bounds.
- four family sums (sum_jNormSq_querySource_family_le, ..._first/second_family_le,
  ..._condDiff_condDiff_querySource_family_le): the three bounds summed over arbitrary
  B ⊆ edges, S i ⊆ edges, C i j rectangles with distinctness hypotheses (termwise, no
  admissibility).
Session-17 build fixes (round-16 failure): (1) the family goals state the constants
OUTSIDE the double sums while Finset.sum_le_sum puts them INSIDE — push them in with
`simp only [Finset.mul_sum, ← Finset.sum_add_distrib]` before the exact (this shape
mismatch was the real cause of the round-16 mvar soup, NOT the hC_nonneg args);
(2) `∀ i ∈ B, ∀ j ∈ S i, P` needs FOUR arguments: `hje i hi j hj` (two were passed);
(3) noncomputable on the three defs; (4) `variable {ι : Type} [Fintype ι]` for the
private parallelogram helpers (do NOT add [DecidableEq ι] — jNormSq_add_four_le's own
{X} binder then fails to synthesize it); (5) matrix identities: noncomm_ring for
D*M = M*D + (D*M − M*D), abel for pure reassociation of the 4-term sum.
THIS Mathlib's orientations differ from standard memory: smul_smul is
`a₁ • a₂ • b = (a₁ * a₂) • b` (FORWARD collapses nested smuls), div_eq_inv_mul is
`a / b = b⁻¹ * a`, so `div_eq_inv_mul + Complex.ofReal_mul` closes scalar goals of the
form ↑(R⁻¹) * ↑c = ↑(c / R) with NO trailing ring; Matrix.smul_mul/mul_smul are
`(a•M)*N = a•(M*N)` / `M*(a•N) = a•(M*N)` as expected.

Next: family-level array bounds for h and q (new file FamilyBound.lean, RESOLVENT.md §3):
from ResolventDiff.condDiff_resolvent_vec_eq / condDiff_condDiff_resolvent_vec_eq
(g = F b ⇒ D_r g = F D_r b + t F R_r(g)) with eq:single (SecondComm) and eq:second
(SecondComm.jNormSq_comm_two_le) and the source family sums above, derive per-family
B_1(h), P_2(h), B_0(q), B_1(q), P_2(q); then §8 partition (rectThrough/oneEndRow/
oneEndCol + 12n families), M6 CompBound (α + n²β ≤ K n^{-13/6}), M7 endpoints
(promised_13_12, detection_13_12) in Main.lean.

## Milestone 7 part 1 (FamilyBound.lean: per-block B₁ bound, energy lemma, B₁(h)) — DONE
(sessions 18–20, 2026-12-29)

DONE (sessions 18–20): Improved/FamilyBound.lean — compiles clean (`lake env lean` exit 0
no warnings); `lake build FourCycle` OK (2932 jobs); axioms of the public family theorem
exactly [propext, Classical.choice, Quot.sound] (Scratch.lean). 9 declarations (8 private
helpers + 1 public theorem), on top of QueryArray:

- Private scalar/norm helpers: absorb_half (X ≤ A + cX with c ≤ 1/2 ⇒ X ≤ 2A),
  four_inv_sq_le_half (R² ≥ 8 ⇒ 4/R² ≤ 1/2), jNormSq_neg_eq', qNormSq_add_le_two'',
  jNormSq_add_le_two'' (2‖f‖²+2‖g‖² forms), jNormSq_smul_real_eq, jInner_smul_right''.
- Private MAIN per-block first-difference bound jNormSq_condDiff_rectSmooth_le:
  for any slot i and block C,
  ‖Dᵢ h_C‖² ≤ 4‖F_C Dᵢ f‖² + 8t²p·ℰ_C(h) + 4t²(6p·4n + 4p²(4n)²)b‖f‖∞²,
  where h_C = rectSmooth n q R C f, ℰ_C(h) = ⟨h_C, H_C h_C⟩.re, t = R⁻¹. Route:
  condDiff_resolvent_vec_eq (D_i g = F(D_i b) + tFR_i(g) for g = F b), 2-term
  parallelogram, contraction jNormSq_rectAvg_mul_le, eq:single (jNormSq_comm_single_le
  at wmax = 4n, needs htpd : q.p·6·(dThr n q)² ≤ 1 via six_mul_p_mul_dThr_sq_le h1 h2),
  absorption 4/R² ≤ 1/2 (R² ≥ 8).
- Private energy lemma re_jInner_rectOp_rectSmooth_le: ℰ_C(h) ≤ (R/4)‖f‖². Route:
  F_C hermitian (resolvent_isHermitian), H_C hermitian, jInner_mul_right twice,
  jInner_conj_swap' (private; via unfold jInner + star_sum + qInner_conj — the TwoStar
  private copies needed rewriting because `open ...FourCycle` shadows `star` with the
  vertex-star, so use `Star.star` explicitly), then jInner_le_of_le with the library
  order bound resolvent_mul_mul_resolvent_le (F·H·F ≤ (R/4)•1 for PSD H), evaluate the
  scalar multiple via jInner_smul_right''/jInner_self/re_ofReal_mul'. NOTE:
  re_jInner_resolvent_energy_le in ResolventSums is a two-resolvent comparison, NOT this.
- Private double-sum bookkeeping: sum_sum_mul_left_eq (constant pull-out through
  dependent double sums; explicit Finset.mul_sum applications per level),
  sum_sum_const_le (∑_{i∈B}∑_{j∈S i} c ≤ nb·ns·c from card bounds; via sum_const,
  sum_le_sum, mul_le_mul_of_nonneg_right with fully typed nonneg side conditions).
- PUBLIC sum_jNormSq_condDiff_rectSmooth_family_le (B₁(h) in RESOLVENT.md §3):
  for grouped admissible families (B ⊆ star u, S i ⊆ star (v i), u and v i ∈ rectVerts
  (C i j)):
  ∑_{i∈B}∑_{j∈S i}(‖Dᵢh_{C(i,j)}‖² + ‖Dⱼh_{C(i,j)}‖²) ≤ (56nR + 4pn²R⁻¹)‖f‖²
    + (48p²(9D²+n)n³ + 192pn³ + 512p²n⁴)b‖f‖∞²,  D = dThr n q.
  Route: per-(i,j) both-slot per-block bound; F-terms ≤ 4×eq:before1
  (sum_jNormSq_rectAvg_firstDiff_family_le ≤ 14nR‖f‖² + 12p²(9D²+n)n³b‖f‖∞²);
  energy ≤ 16t²p·n²·(R/4)‖f‖² via the energy lemma + sum_sum_const_le (cards from
  hB ⊆ star u, S i ⊆ star (v i) via card_star = n); error ≤ 8(24pn+64p²n²)n²bX via
  t² ≤ 1 (inv_le_one_of_one_le₀). Constants 192pn³ = 8·24pn·n², 512p²n⁴ = 8·64p²n²·n².
Session-20 Lean traps (new): (1) `open ...FourCycle` shadows `star` — `_root_.star` is
NOT the fix (unknown identifier; the ℂ-star is Star.star and Complex.conj does not exist
in scope) — write `Star.star` explicitly; qInner_conj : star (qInner ψ φ) = qInner φ ψ
is the building block for jInner_conj_swap'. (2) jInner_eq_trace needs [DecidableEq ι]
on the section variable. (3) `have h := mul_le_mul_of_nonneg_left hA (by norm_num)` with
NO type ascription leaves a metavariable goal 0 ≤ ?m — pre-prove `have h4n : (0:ℝ) ≤ 4 :=
by norm_num` instead. (4) mul_le_of_le_one_right (0 ≤ a → b ≤ 1 → a*b ≤ a) is the clean
form for absorbing t² ≤ 1 when the RHS lacks the factor: rewrite LHS to (target)*(t²) by
ring first. (5) mul_nonneg towers must match the left-associated parse of the target
exactly (X*Y*Z parses as (X*Y)*Z); a mismatched tower silently unifies the wrong factor
and reports a confusing "expected 0 ≤ b" error.

Next: P₂(h) (per-block order-two bound + the ℰ_C(D_i h) sub-lemma via form-parallelogram
for PSD H, mul_resolvent, rectAvg_le_starAvg, sum_family_energy_le — needs new
hypothesis 96 ≤ R² for absorption), then q-family bounds B₀(q)/B₁(q)/P₂(q); then §8
partition, CompBound, endpoints.

## Milestone 7 part 2 (FamilyBound.lean: P₂(h) second-difference family bound) — DONE
(session 26, 2026-12-29)

DONE (session 26): the PUBLIC theorem `sum_jNormSq_condDiff_condDiff_rectSmooth_family_le`
(P₂(h), RESOLVENT.md §3) appended to Improved/FamilyBound.lean — `lake env lean` exit 0;
`lake build QuantumQueryProblems.FourCycle.Improved.FamilyBound` OK (2817 jobs); axioms
exactly [propext, Classical.choice, Quot.sound] (Scratch.lean #print axioms). Statement:
for a grouped admissible family (B ⊆ star u, S i ⊆ star (v i), u, v i ∈ rectVerts (C i j))
with DISTINCT slots (hne : ∀ i ∈ B, ∀ j ∈ S i, i ≠ j), under hb0/hbg/h1/h2/hR (1 ≤ R) and
hR96 (96 ≤ R²):
  ∑_{i∈B} ∑_{j∈S i} ‖D_j D_i h_{C(i,j)}‖² ≤ K₁ ‖f‖² + K₂ b ‖f‖∞²,  h = F_C f,
  K₁ = 4704 R² + 192pt²(56nR + 4pn²t) + 1600p²n²t²
    + 32pt²(28nR² + 224n + 2pn² + 16pn²t²) + 48p²n²t,
  K₂ = 4(57456Rp²(D²+n)n³ + 256pn⁴) + 192pt²(48p²(9D²+n)n³ + 192pn³ + 512p²n⁴)
    + 32pt²(24Rp²(9D²+n)n³ + 192p²(9D²+n)n³ + 864pn³ + 2304p²n⁴)
    + 4t²(120(6p·4n + 4p²(4n)²) + 32p³·4n)n².
Assembly (all six per-point parts of `jNormSq_condDiff_condDiff_rectSmooth_le`):
A = 4×eq:before2 (sum_jNormSq_rectAvg_secondDiff_family_le); B = 192pt²×B₁(h);
C = 1600p²t²‖f‖² over ≤ n² blocks (sum_sum_const_le); D = 32pt²×energy family sum
(sum_re_jInner_rectOp_condDiff_rectSmooth_family_le); E = 192p²t²×(n²(R/4)‖f‖²) = 48p²n²t‖f‖²
(field_simp bridge); F = 4t²·c_err·n²·b‖f‖∞². Final: hsum.trans + ring-rewrite hrwG of the
goal RHS into the left-nested piece sum + add_le_add chain of depth 5.
Session-26 Lean traps: (1) in a parenthesized multi-term summand inside `∑ i, ∑ j, (…)`,
each term's closing parens must NOT also close the summand wrapper — a surplus `)` in the
B-term closed the wrapper early and produced "unknown identifier i" for every later term
(the summand's wrapper stays open until the final `)` after the last term); (2) `32 * q.p ^ 3
* (4 * n)` parses as (32·p³)·(4n) — a pre-proved `0 ≤ q.p ^ 3 * (4 * n)` does not fit
mul_nonneg's second slot; state the nonneg side condition in the goal's exact association;
(3) `(((((A+B)+C)+D)+E)+F` written with 5 opens needs 5 closes (the last after F) — parens
around the whole left-nested sum elaborate identically, but the text must balance.

Next: q-family bounds B₀(q)/B₁(q)/P₂(q) (new file or FamilyBound continuation, RESOLVENT
§3: q_C = F_C(t•a_C), a_C = querySource; order-0/1/2 sources via QueryArray's eq:sources
family sums + B₁(h)/P₂(h)); then §8 partition (rectThrough/oneEndRow/oneEndCol + 12n
families), M6 CompBound (α + n²β ≤ K n^{-13/6}), M7 endpoints (promised_13_12,
detection_13_12) in Main.lean.

Session-27/28 record (second-difference/query-bound rebuild, all in
Improved/FamilySecond.lean, FamilySecondSum.lean, QueryBound.lean):
* FamilySecond.lean COMPLETE and compiled: per-block order-two machinery (jInner algebra
  copies, Lemma A, per-slot energy lemma, Lemma B = jNormSq_condDiff_condDiff_rectSmooth_le
  with the six-part bound, absorb_half use); extended with PUBLIC
  re_jInner_rectOp_rectAvg_mul_le' (crude resolvent energy: ℰ_C(F_C g) ≤ R‖g‖² for ANY
  g — lifted verbatim from the internal proof), for QueryBound's q-energy bound.
* FamilySecondSum.lean COMPLETE and compiled (final build 177s clean, only pre-existing
  package warnings + a maxHeartbeats-comment linter note at the 490 set_option):
  star-energy double sum, energy family sum, and P₂(h)
  sum_jNormSq_condDiff_condDiff_rectSmooth_family_le (statement/constants recorded
  above). The ENTIRE h-half of RESOLVENT §3 (B₁(h) + P₂(h)) is now formalized.
* QueryBound.lean CREATED and COMPILING throughout (n q explicit like FamilyBound;
  per-block lemmas under section PerBlock variable {R}; own-lemma calls pass n q
  explicitly, e.g. jNormSq_queryErr_le n q hR C e f): B₀(q) per-block
  jNormSq_queryErr_le + family sum_jNormSq_queryErr_family_le (16p/R² contraction via
  queryErr_resolvent_eq + jNormSq_rectAvg_mul_le + jNormSq_smul_recordComm_le with
  hC_nonneg/hC_le_two); order-one decomposition jNormSq_condDiff_queryErr_le
  (‖D_iq_C‖² ≤ 2/R²‖D_ia_C‖² + 2/R²‖[H_C,D_i]q_C‖² via condDiff_resolvent_vec_eq at
  b = (1/R)•a_C); order-two decomposition jNormSq_condDiff_condDiff_queryErr_le (via
  condDiff_condDiff_resolvent_vec_eq); generic eq:single wrapper
  jNormSq_rectOp_condDiff_comm_le (jNormSq_comm_single_le at g with weights hC, sign
  bridge noncomm_ring + FamilyBound's PUBLIC jNormSq_neg_eq' — a private copy collides
  with it). Session-28 fix of the two 8M-heartbeat whnf timeouts in the decompositions:
  root cause `rw [hDA/hsA] at hA` desynchronized the contraction hypothesis's spelling
  from the calc steps (defeq-but-not-syntactic matrix products → whnf storm at the
  add_le_add unification); fixed by never rewriting the hypothesis — compose
  hA0.trans hA2 with closed rw-chains instead (bisection done in a throwaway QBDebug,
  now an empty stub since file deletion is unavailable in this environment).
  Query-error estimates added and compiling (session 29, via lake env lean):
  private infNormSq_smul_real_le (generic FinDist) + infNormSq_queryErr_le
  (‖q_C‖∞² ≤ 16R⁻²‖f‖∞²: queryErr_eq → smul homogeneity → F_C contraction →
  recordComm factor 4 → rectSmooth=rfl contraction → coefficient nlinariths) and
  private re_jInner_rectOp_queryErr_le (ℰ_C(q_C) ≤ 16pR⁻¹‖h_C‖²: FamilySecond's public
  crude bound re_jInner_rectOp_rectAvg_mul_le' at t•a_C + jNormSq_smul +
  R-cancellation via ← mul_assoc, mul_inv_cancel₀, one_mul + eq:sources order zero).
  FamilySecond.lean extended with PUBLIC jNormSq_rectOp_condDiff_condDiff_le'
  (re-export of the private generic eq:second for P₂(q); olean rebuild pending).
B₁(q) route designed (all signatures verified against compiled sources):
  per-block absorbed lemma ‖D_iq_C‖² ≤ 4u‖D_ia_C‖² + 8upℰ_C(q_C) + 4u·cerr₁·b·‖q_C‖∞²
  with u = R⁻² spelled R⁻¹*R⁻¹; absorption 4u ≤ 1/2 from hR2 : 8 ≤ R²
  (forty_eight_inv_sq_le_half pattern: hx2/hinv via ← mul_pow, inv_mul_cancel₀,
  one_pow, then nlinarith); chain = decomposition (bridged to u-spelling by
  rw [div_eq_inv_mul, ← inv_pow, pow_two] at the hypothesis) + eq:single at q_C
  scaled by mul_le_mul_of_nonneg_left with 0 ≤ 2u (inv_nonneg bridge) + ring-expansion
  + linarith (u-atoms spelled identically) + absorb_half + final ring.
  New machinery: infNormSq_smul_real_le (FinDist.wvec_smul + qNormSq_smul +
  Complex.normSq_ofReal + FinDist.infNormSq_le + qNormSq_wvec_le_infNormSq,
  nonneg side via mul_self_nonneg), infNormSq_queryErr_le (‖q_C‖∞² ≤ 16u‖f‖∞² via
  queryErr_eq: q_C = (hC(e)/R)•F_C(K_e h_C), F_C contraction
  StarAverages.infNormSq_rectAvg_mul_le, hC² ≤ 4 by nlinarith, recordComm factor 4 =
  (negCB n q).infNormSq_recordComm_mul_le e f (CondBern lemma, negDist spelling by
  defeq, idiom of Lower/QueryBound.lean:301), rectSmooth = rectAvg * f by rfl),
  re_jInner_rectOp_queryErr_le (ℰ_C(q_C) ≤ 16pR⁻¹‖h_C‖²: crude bound
  re_jInner_rectOp_rectAvg_mul_le' at g = (1/R)•a_C + jNormSq_smul + R-cancellation
  R*(u*‖a‖²) = R⁻¹‖a‖² via ring-rearrange + mul_inv_cancel₀ + jNormSq_smul_recordComm_le).
  Family assembly mirrors B₁(h) (sum_jNormSq_condDiff_rectSmooth_family_le): Part 1 =
  4u·eq:sources order one (first slot needs hie : ∀ i ∈ B, i ≠ e, second slot hje),
  with ∑(‖D_ih‖²+‖D_jh‖²) ≤ B₁(h) bound (first-slot sum ≤ joint sum by
  le_add_of_nonneg_left (jNormSq_nonneg _) under sum_le_sum); Part 2 = energy,
  8upℰ ≤ 8up·16pR⁻¹‖h_C‖² summed over ≤ n·n pairs (card_star both levels,
  sum_sum_const_le + contraction jNormSq_rectAvg_mul_le); Part 3 = 4u·cerr₁·b·(both
  slots)·∑‖q_C‖∞² ≤ 128R⁻⁴·cerr₁·n²·b‖f‖∞² via infNormSq_queryErr_le.
P₂(q) designed analogously: lift FamilySecond's private generic eq:second
  (jNormSq_varOp_condDiff_condDiff_le at g, needs i ≠ j) to public like the crude bound;
  absorb 48u ≤ 1/2 from 96 ≤ R² (forty_eight_inv_sq_le_half verbatim); the ℰ_C(D_iq)
  terms via energy-of-sum (2+2, H ⪰ 0) + crude bounds at D_i(t•a_C) and at [H_C,D_i]q_C
  (eq:single again) — mirrors P₂(h)'s star-energy/energy-family-sum route.
Next: finish QueryBound (B₁(q) absorbed + family, P₂(q)), then §8 partition, M6, M7.

## Milestone 7 part 3 (QueryBound.lean: P₂(q) second-difference query-error family bound)
— DONE (session 30, 2026-12-29)

DONE (session 30): the PUBLIC theorem `sum_jNormSq_condDiff_condDiff_queryErr_family_le`
(P₂(q), RESOLVENT.md §3) appended to Improved/QueryBound.lean — `lake env lean` exit 0;
`lake build FourCycle` OK (2936 jobs, project audit clean: 1118 declarations, 22 modules);
axioms of all three q-family theorems (B₀(q) sum_jNormSq_queryErr_family_le, B₁(q)
sum_jNormSq_condDiff_queryErr_family_le, P₂(q)
sum_jNormSq_condDiff_condDiff_queryErr_family_le) exactly [propext, Classical.choice,
Quot.sound] (Scratch.lean #print axioms). Statement: grouped admissible family
(B ⊆ star u, S i ⊆ star (v i), u, v i ∈ rectVerts (C i j)), DISTINCT slots avoiding the
query slot e (hne, hie : ∀ i ∈ B, i ≠ e, hje : ∀ i ∈ B, ∀ j ∈ S i, j ≠ e), under
hb0/hbg/h1/h2/hR (1 ≤ R)/hR96 (96 ≤ R²):
  ∑_{i∈B} ∑_{j∈S i} ‖D_j D_i q_{C(i,j)}‖² ≤ K₁ ‖f‖² + K₂ b ‖f‖∞²,  q = [Q_e, F_C] f,
  K₁ = 256pu(4704R² + 192pt²(56nR + 4pn²t) + 1600p²n²t² + 32pt²(28nR² + 224n + 2pn²
    + 16pn²t²) + 48p²n²t) + 256p²t²(56nR + 4pn²t) + 1024p³un²
    + 2048p²ut(56nR + 4pn²t) + 4096p³utn²
    + (192up + 128upt)·B₁(q)-K₁ + 25600p³u²n² + 3072p³utn² + 4096p³u²n²,
  K₂ = 256pu(4(57456Rp²(D²+n)n³ + 256pn⁴) + 192pt²(48p²(9D²+n)n³ + 192pn³ + 512p²n⁴)
    + 32pt²(24Rp²(9D²+n)n³ + 192p²(9D²+n)n³ + 864pn³ + 2304p²n⁴)
    + 4u(120(6p·4n + 4p²(4n)²) + 32p³·4n)n²)
    + 256p²t²(48p²(9D²+n)n³ + 192pn³ + 512p²n⁴) + 2048p²ut(48p²(9D²+n)n³ + 192pn³
    + 512p²n⁴) + (192up + 128upt)·B₁(q)-K₂ + 64u²·cerr₂·n²
    + 2048pu²t·cerr₁·n²,  u = R⁻², t = R⁻¹, cerr₁ = 6p·4n + 4p²(4n)²,
  cerr₂ = 120·cerr₁ + 32p³·4n, D = dThr n q.
Assembly (new section P2qFamily, file now ~2320 lines, 11 new private lemmas + 1 public):
- p2q_family_split_le — the per-block absorbed bound
  (jNormSq_condDiff_condDiff_queryErr_absorb_le) summed over the family and split into its
  NINE double sums via `simp only [Finset.sum_add_distrib]` (statement pins the post-simp
  shape; hsplit call needs `(C := C)` since no explicit hypothesis mentions C).
- p2q_smooth_sum_le — ∑∑‖h_C‖² ≤ n²‖f‖² (jNormSq_rectAvg_mul_le + sum_sum_const_le).
- p2q_partA_le — P1 = 4u·(eq:sources order 2) → 256pu·P₂(h) + 256p²u·B₁(h) +
  1024p³u·(n²‖f‖²) (three mul_le_mul_of_nonneg_left's + ring).
- p2q_partB_le — P2 = 64upt·(first+second eq:sources order 1): pair split hsplitB, then
  32p·B₁(h) + 64p²·n²‖f‖², mul + ring.
- p2q_partC/ D_le — P3/P4 = (192up / 128upt)·B₁(q) (pull + mul_le_mul_of_nonneg_left,
  direct).
- p2q_queryErr_sum_le — ∑‖q_C‖² ≤ 16pu·n²‖f‖² (per-block jNormSq_queryErr_le with the
  single `/R²`→u conversion `rw [inv_pow, div_eq_inv_mul]; ring`).
- p2q_energy_sum_le — ∑ℰ_C(q_C) ≤ 16pt·n²‖f‖² (re_jInner_rectOp_queryErr_le per block).
- p2q_inf_sum_le — ∑‖q_C‖∞² ≤ n²·16u‖f‖∞² (infNormSq_queryErr_le + sum_sum_const_le).
- p2q_partE/F/G_le — 1600u·(q-norm sum) → 25600p³u²n²; 192up²·(energy sum) →
  3072p³utn²; 256up²t·(energy sum) → 4096p³u²n².
- p2q_partH/I_le — 4u·cerr₂·b·(inf sum) → 64u²·cerr₂·n²·b‖f‖∞²;
  128upt·cerr₁·b·(inf sum) → 2048pu²t·cerr₁·n²·b‖f‖∞².
- Final: hsplit.trans ((8-nested add_le_add of hPA..hPI).trans (le_of_eq ?_)) with
  closing `ring`, under set_option maxHeartbeats 8000000.
Session-30 Lean traps: (1) `have hB := …` SHADOWS the subset hypothesis hB : B ⊆ star u —
rename part-haves (hPA..hPI); (2) the final chain must be spelled
`h.trans ((BIG).trans (le_of_eq ?_))` — the P₂(h) pattern (FamilySecondSum:721) — writing
`(h.trans BIG).trans (le_of_eq ?_)` with the trailing `.trans (le_of_eq ?_)` on its own
line mis-elaborates (the inner trans reports an arrow-typed argument); (3) 9-part chains
need EIGHT add_le_add nestings.
The ENTIRE q-half of RESOLVENT §3 (B₀(q) + B₁(q) + P₂(q)) is now formalized; all of §3
(h-family and q-family bounds) is complete.

Next: §8 partition (new file: fixed slot e, classes 𝒜 through-e 3 admissible families +
one-endpoint ≤ 12n families, c4-lab/manuscript/sections/08-query.tex + RESOLVENT.md §4),
then M6 CompBound (α + n²β ≤ K n^{-13/6}), M7 endpoints (promised_13_12, detection_13_12)
in Main.lean.

## Milestone 8 part 1 (Ups.lean, Orient.lean, Partition.lean) — DONE (sessions 1–5 of this
launch, 2026-12-30); recorded here by session 9 (earlier session notes were lost to
truncations)

The §8 partition infrastructure, all compiling (external audit: 24 modules, 598 declarations,
axioms exactly [propext, Classical.choice, Quot.sound]):
- Improved/Ups.lean — `jNormSq_phaseComm_ups`: ‖(Q⁺ₑΥ − ΥQₑ)f‖² = M⁻¹ ∑_{C : Rect} ‖g_C‖²
  over ALL rectangles (Fintype sum; M = (n choose 2)²). Also `phaseComm_elevenMap_rectAvg_eq_zero`
  (local part vanishes off the query edge set) and `phaseComm_elevenMap_rectAvg_mul`.
- Improved/Orient.lean — Lemma (c) `jNormSq_elevenMap_mul_cover_le` (image part, ANY orientation
  cover P ⊆ edges.offDiag of the edge set: ‖T_C g‖² ≤ 65(r_C‖g‖² + (r_C/p)∑_i‖D_ig‖²)
  + (13/2)(r_C/p²)∑_p‖D_{p.2}(D_{p.1}g)‖²) and Lemma (d)
  `jNormSq_phaseComm_elevenMap_mul_cover_le` (local part, cover of (edges.erase e).offDiag:
  ‖(Q⁺ₑT_C − T_CQₑ)g‖² ≤ 12(r_C/p²)∑_p…). n q EXPLICIT in section variables.
- Improved/Partition.lean — through-e families for e = (u,v): famA/famA' (row/col two-point
  slot sets), famS2 u v i (row mates of i), famS3 u v j (col mates of j), famC1/famC3
  (rectangle assignments), fam1/2/3 := the three admissible grouped families with
  `fam1/2/3_adm` (B ⊆ star u / star (v i) shapes) and `fam1/2/3_ne` (distinct slots),
  `fam{A,A',S2,S3}_ne_e` (e-avoidance), public `rectOf_eq`, membership lemmas (mem_famA etc.).
  STILL PRIVATE (to de-privatize or copy when needed): sum_le_sum_comp_of_covers (:42),
  exists_other_of_card_two (:74). One-endpoint families NOT yet present.

## Milestone 8 part 2 (QuerySplit.lean: through-e block bound) — DONE (session 9, 2026-12-30)

DONE (session 9): PUBLIC `thruBlock_le` in Improved/QuerySplit.lean — `lake env lean` exit 0
no warnings; `lake build FourCycle` OK (external audit clean); axioms exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean #print axioms). Statement: for
e ∈ C.edges with C.edges = {e,i,j,k} (all distinct), C ∋ u = e.1, v = e.2 (famA slots),
hSm = rectAvg n q R C f (local part), hQr = elevenMap n q C * rectAvg n q R C f (image
part):
  ‖g_C‖² := ‖phaseComm … (elevenMap n q C) e * hSm + hQr‖²
    ≤ (408/p²)(‖D_j(D_i hSm)‖² + ‖D_k(D_i hSm)‖² + ‖D_k(D_j hSm)‖²)
    + (2210 + 2210/p)‖hQr‖²
    + (2210/p + 221/p²)(‖D_ihQr‖² + ‖D_jhQr‖² + ‖D_khQr‖²)
    + (221/p²)(‖D_j(D_ihQr)‖² + ‖D_k(D_ihQr)‖² + ‖D_k(D_jhQr)‖²).
Route: parallelogram `jNormSq_add_le_two''` (FamilyBound public) splits ‖A+B‖² into
2‖A‖²+2‖B‖²; A-part Lemma (d) with the 3-pair orientation cover {(i,j),(i,k),(j,k)},
B-part Lemma (c) with the 6-pair cover {(e,i),(e,j),(e,k)} ∪ off-e pairs, sum_insert
expansions onto the four edges (Scratch.lean patterns), e-contractions dropped via
FinDist.jNormSq_condDiff_mul_le, r_C ≤ 17 (rC_le h1 h2), scalar assembly.
Private helpers added (all compile):
- cover_three — {(i,j),(i,k),(j,k)} orients all unordered pairs of {i,j,k};
- mem_three_of_ne — membership filter for the above out of C.edges.erase e;
- thru_scalars_A — abstract-reals scalar assembly of the A-part (12(r/p²)Σ ≤ (408/p²)Σ'
  under r ≤ 17; 408 = 2·12·17);
- thru_scalars_B — abstract-reals scalar assembly of the B-part (2Y ≤ (2210+2210/p)Q +
  ((2210/p+221/p²)(Si+Sj+Sk) + (221/p²)(V1+V2+V3)); 2210 = 2·65·17, 221 = 2·(13/2)·17;
  hypotheses: hc (Lemma (c) shape with 13/2 OUTSIDE the 65·(…)), hcEe/hcE1/hcE2/hcE3
  (e-contractions), nonnegativity of the eleven atoms).
PERFORMANCE LESSON (the whnf-timeout fix): inline `ring`/`linarith` on the giant jNormSq
atoms times out even at 8M heartbeats — extract the scalar arithmetic into private lemmas
about ABSTRACT nonneg reals (template Lower/QueryBound.lean:116–289), pass the atoms as
explicit `jNormSq_nonneg _` arguments (COUNT them: 11 atoms for thru_scalars_B — one
missing shifts every later argument), and close the main theorem with
`exact add_le_add hA2 hB2`. Other session-9 lessons: `set_option maxHeartbeats N in` must
precede the docstring; `Σ` is a reserved token; mul_le_mul's 4th slot wants the UPPER
factor's nonneg proof (`by norm_num` for constants); add_le_add_left h c : a+c ≤ b+c and
add_le_add_right h c : c+a ≤ c+b (h's sides on the NAMED side).

Next: `sum_thru_le` (class sum over rectThrough e, regrouping template
Lower/RectangleSums.lean:547 rectangle_sums_through_le; cover rectThrough (u,v) by
famA u v ×ˢ famA' u v via φ(i,j) = famC1 hn u v i j; cite fam1/2/3 family theorems), then
one-endpoint families in Partition.lean + oneEndBlock_le + row/col sums, class split
(sum_le_three copy from Lower/QueryBound.lean:102), M6 CompBound (p = qOf n, R = n^{1/4}),
M7 endpoints (promised_13_12, detection_13_12) in Main.lean.

## Milestone 8 part 3 (QuerySplit.lean: through-e sum, regrouped) — DONE (session 9, 2026-12-30)

DONE (session 9): PUBLIC `sum_thru_le` in Improved/QuerySplit.lean — `lake env lean` exit 0
no warnings. Statement: under (hn : 2 ≤ n), h1 : 1 ≤ n·p, h2 : 1000n²p³ ≤ 1, for u v : Fin n,
R, f:
  ∑_{C ∈ rectThrough (u,v)} ‖g_C‖² ≤ (408/p²)((X1 + X2) + X3)
    + ((2210 + 2210/p)·Xq0 + ((2210/p + 221/p²)·(Xq1joint + Xq2) + (221/p²)·((Xq3 + Xq4) + Xq5)))
with X1 = ∑_{famA×famA'} ‖D_j(D_i-smoothed)‖²-shape terms (see file), X2/X3 the famS2/famS3
second-slot forms, Xq0 = ∑∑‖queryErr‖², Xq1joint = ∑∑(‖D_i q‖²+‖D_j q‖²), Xq2 famS2 second
slot, Xq3/Xq4 = ∑∑‖D_i q‖²/‖D_j q‖², Xq5 the famS3 second-slot double difference. ALL
associations left-nested; Xq1 is the JOINT form matching B₁(q) (QueryBound.lean:597 LHS).
Route: exists_famC1_eq_of_mem_rectThrough (cover: every C through e is famC1 hn u v i j for
i ∈ famA, j ∈ famA', via Rect.eq_of_rows_cols) → sum_le_sum_comp_of_covers (de-privatized in
Partition.lean) → Finset.sum_product → Finset.sum_le_sum ×2 with thruBlock_le → abstract
sum_sum_lin (10 explicit atom lambdas; proof `simp only [sum_sum_add, sum_sum_mul]`) →
final `rw [hjoint, hB, hC, hU3, hV2, hV3]` where hB/hU3/hV2 are famS2 bijection regroupings
(sum_famS2_bij: j ↦ (j.1, i.2), inverse k ↦ (k.1, v)) and hC/hV3 famS3 regroupings
(sum_famS3_bij) after Finset.sum_comm.
SESSION-9 BUG CLASSES (all fixed):
- PAREN DISCIPLINE on left-nested triples: the MIDDLE element of (A+B)+C carries the inner
  close; FIRST elements only internal closes (two V1 bugs `f)))`→`f))`, two form2 bugs
  `f))`→`f)))`);
- ∑ BODY PRECEDENCE 67: a top-level `+` (65) ENDS the sum body — a per-pair bound
  `408/p²·(…) + ((2210…)·…)` under `∑ i, ∑ j,` MUST be wrapped in an outer paren pair, else
  the binders close and every later `i`/`j` is an unknown identifier (lines 734-751 class);
  pure-application bodies and pre-parenthesized `(... + ...)` bodies are safe;
- EXPLICIT-ARG LEMMAS CANNOT BE ELABORATED BARE in term position against an Eq/Le expected
  type (Finset.sum_product, Finset.mul_sum): use `by rw [Finset.sum_product]` (closes by
  beta-iota rfl: `(x,y).1 ≡ x`) or `by simp only [Finset.mul_sum]`;
- sum_le_three-style scalar assembly stays in PRIVATE abstract lemmas.
Axiom check pending build (Scratch.lean updated: #print axioms sum_thru_le).

Next: instantiation corollary (Xq0 route needs `p2q_smooth_sum_le` QueryBound.lean:1586
DE-PRIVATIZED — bounds ∑∑‖rectSmooth‖² ≤ n²‖f‖²; family theorems verified against the
X-shapes: P₂(h) FamilySecondSum.lean:507, B₀(q) QueryBound.lean:116, B₁(q) :597,
P₂(q) :2238; fam1/2/3_adm + fam1/2/3_ne + fam{A,A',S2,S3}_ne_e + fam{A,A',S2,S3}_sub_star
all present in Partition.lean), then one-endpoint families in Partition.lean
(oneEndRow/oneEndCol + card_oneEndRow/Col_le + hC_eq_one_of_mem_* +
notMem_edges_of_mem_* in Lower/RectangleSums.lean:94-152), oneEndBlock_le, class split,
M6 CompBound, M7 endpoints.

## Milestone 8 part 4 (ThruSum.lean: through-e class bound, instantiated) — DONE
(session 10, 2026-12-30)

DONE (session 10): new flat file Improved/ThruSum.lean — `lake env lean` exit 0; `lake build
QuantumQueryProblems.FourCycle.Improved.ThruSum` OK (2827 jobs); axioms of sum_thru_inst_le
and all eight K-nonneg lemmas exactly [propext, Classical.choice, Quot.sound]
(Scratch.lean). Prerequisite edit: `p2q_smooth_sum_le` DE-PRIVATIZED in QueryBound.lean
(only change to an existing file; rebuilds clean).
- Six family-constant defs copying the family-theorem coefficients VERBATIM (def-unfolding
  makes the instantiation a defeq check): p2hK₁/p2hK₂ (P₂(h)), b1qK₁/b1qK₂ (B₁(q)),
  p2qK₁/p2qK₂ (P₂(q)); nonneg lemmas via unfold + `have hp : 0 ≤ q.p` + positivity
  (positivity DOES pick up local sign hypotheses).
- thruK₁/thruK₂ defs: 408/p²·(3·p2hK) + (2210+2210/p)(16pn²/R²) [K₁ only]
  + (2210/p+221/p²)·(2·b1qK) + 221/p²·(3·p2qK).
- PUBLIC sum_thru_inst_le: under hn/h1/h2/hb0/hbg/hR(1 ≤ R)/hR96(96 ≤ R²):
  ∑_{C ∈ rectThrough (u,v)} ‖g_C‖² ≤ thruK₁ n q R ‖f‖² + thruK₂ n q R · b ‖f‖∞².
  Route: sum_thru_le; P₂(h) × 3 families; B₀(q) at family 1 contracted by
  p2q_smooth_sum_le (16p/R²·n²‖f‖²); B₁(q) at families 1 and 2 (family 2 through
  Finset.sum_le_sum + le_add_of_nonneg_left (jNormSq_nonneg _) into the joint form);
  P₂(q) at families 1, 2, 3; four coefficient blocks via mul_le_mul_of_nonneg_left +
  `.trans_eq (by ring)`; final hST.trans ((add_le_add hA (add_le_add hB (add_le_add hC
  hD))).trans (le_of_eq ?_)) with unfold thruK₁ thruK₂; ring.
SESSION-10 LEAN LESSONS (new):
- A docstring `/-- … -/` cannot attach to `section` (parse error "expected 'lemma'");
  use a module-section comment `/-! … -/` instead.
- Field notation `.trans_le` on an add_le_add result FAILS: the receiver's type whnf's
  head to `Real.le` (the LE instance literal iota-reduces), so Lean looks for
  `Real.le.trans_le` ✗ — but `.trans` resolves fine; spell chains as
  `h.trans ((BIG).trans (le_of_eq ?_))` (the QueryBound.lean:2313 pattern).
- Higher-order unification: `?v i =?= Sum.inr i.2` (i-dependent slot function, from
  checking fam2/fam3_adm against the family-theorem hfam binder) is NOT a Miller pattern —
  pass the slot function EXPLICITLY as a named argument `(v := fun i => Sum.inr i.2)`
  (family 2) / `(v := fun i => Sum.inl i.1)` (family 3); constant slot functions
  (`?v i =?= Sum.inr v`) are patterns and infer fine.
- Lemmas of shape `∀ j ∈ S i, P j` CANNOT be passed directly where `∀ i ∈ B, ∀ j ∈ S i, P j`
  is expected (the membership layer is missing — NOT defeq): wrap as
  `(fun i _ => famS2_ne_e u v i)`.
- `have h := f args` with remaining implicit {u v R} of f not determined by args: type
  ascription or named args `f (u := u) (v := v) (R := R)` — bare `have` cannot postpone.
- When copying a theorem's coefficient into a def, remember the theorem's closing paren
  before `* jNormSq f` has no def counterpart — count the outer wrapper.

Next: one-endpoint families in Partition.lean (manuscript tab:families: 6 rows × transpose,
≤ 12n families over oneEndRow u/oneEndCol v; membership/admissibility/distinctness lemmas;
Lower/RectangleSums.lean:94-152 has oneEndRow/oneEndCol + card lemmas + hC_eq_one_of_mem_* +
notMem_edges_of_mem_*), then oneEndBlock_le (local part vanishes off e via
phaseComm_elevenMap_rectAvg_eq_zero; g_C = T_C q_C; Lemma (c) with the full offDiag cover),
row/col one-endpoint sums, class split (sum_le_three copy + hC_eq_zero_of_notMem for
neither-endpoint rectangles), M6 CompBound (α + n²β ≤ K n^{-13/6} at p = qOf n, R = n^{1/4}),
M7 endpoints (promised_13_12, detection_13_12) in Main.lean.

## Milestone 8 part 5 (OneEnd.lean: one-endpoint family templates) — DONE
(session 11 of this launch, 2026-12-30)

DONE (session 11): new flat file Improved/OneEnd.lean (imports Partition.lean only) —
`lake env lean` exit 0, NO errors and NO warnings. 8 admissible family templates for the
one-endpoint classes 𝓑_u (oneEndRow u v) and 𝓑_v (oneEndCol u v), manuscript tab:families
rows 1–6 + transpose, grouped as T1–T4 (rows) / T5–T8 (cols):
- T1 (A,B) pairs, param r ≠ u: oeB1 u v (= famA shape), oeS1 u v i, rect oeC1 hn u r i j
  := rectOf hn u r i.2 j.2 (SHARED with T2); vertices inl u / inl u.
- T2 (D,E) pairs, param r ≠ u: oeB2 r, oeS2 r i, rect oeC1; vertices inl r / inl r.
- T3 same-column (A,D)+(B,E), param x: oeB3 u v x, oeS3 u v i := famS2 u v i,
  rect oeC3 hn u x i j := rectOf hn u j.1 x i.2; vertices inl u / inr i.2.
- T4 diagonal (A,E)+(B,D), param x: oeB3, oeS4 u x i, rect oeC4 hn u x i j :=
  rectOf hn u j.1 i.2 j.2; vertices inl u / inr x.
- T5–T8: the transpose for 𝓑_v (oeB5/oeS5/oeC5 = rectOf hn i.1 j.1 v w shared T5/T6,
  oeB6/oeS6, oeB7/oeS7 := famS3 u v i/oeC7 := rectOf hn x i.1 v j.2, oeS8/oeC8 :=
  rectOf hn i.1 x i.2 j.2); vertices inr v / inr v, inr w / inr w, inr v / inl i.1,
  inr v / inl x.
Per template: mem_oeB*/mem_oeS* simp membership lemmas, oeC*_rows/oeC*_cols,
*_sub_star, oeT*_adm (full admissibility package: S ⊆ star (v i) + both vertices in
rectVerts (C i j)), oeT*_ne (distinct slots), oeT*_ne_e + per-slot-set _ne_e (e-avoidance
in BOTH orientations; T2/T6 need the parameter r ≠ u / w ≠ v). Anchor structure:
- edges_oeC1 / edges_oeC5 — exact four-slot edge equations
  {i, j, (r,i.2), (r,j.2)} resp. {i, j, (i.1,w), (j.1,w)} (ext + simp only
  [Rect.mem_edges, oeC*_rows/cols, mem_insert, mem_singleton] + rintro (h|h|h|h) with
  Prod.ext component matching);
- oeC1_slots_ne / oeC5_slots_ne — the ten pairwise-distinctness/e-avoidance facts;
- notMem_edges_oeC1 / notMem_edges_oeC5 — (u,v) ∉ C.edges for every family rectangle;
- exists_oeC1_of_mem_oneEndRow / exists_oeC5_of_mem_oneEndCol — every C ∈ oneEndRow u v
  (resp. oneEndCol) is oeC1 hn u r i j with r ≠ u, i ∈ oeB1, j ∈ oeS1 (via
  exists_other_of_card_two on C.rows; columns from C.exists_eq with v ∉ C.cols).
Also public: rectOf_comm (rectOf symmetric in its two columns — needed because T3's
rectangle for pair (A,D) is rectOf hn u r j.2 i.2, the column-swapped anchor).
Private: inl/inr_mem_rectVerts_of_rows' (copies; Partition's are private),
sum_le_sum_of_mapsTo (injective reparametrization of nonnegative sums).
SESSION-11 LEAN LESSONS (new, important for the remaining files):
- CONGRARG-ELABORATION TRAP: `fun h => ne (congrArg Prod.fst h)` FAILS when the expected
  argument type of `ne` has BOTH sides syntactic projections of variables (e.g. `j.1 =
  i.1` elaborates as `Prod.fst j = Prod.fst i`, so congrArg's metavars get assigned j, i
  from the EXPECTED type before `h` is consulted; h : j = (i.1, w) then mismatches). It
  PASSES when one side is a bare variable (delayed constraint resolves by iota). ROBUST
  IDIOM (Partition.lean fam_slots_ne): `intro h; have hf : i.1 = j.1 := by rw [h]` — rw
  [h] turns the goal into `(j.1, w).1 = j.1`, closed by rw's trailing rfl (projection
  iota). For h : (i.1, w) = (j.1, w) use `simp only [Prod.mk.injEq] at h` first.
- rcases of `x ∈ {a,b,c,d}` gives `(u,v) = i` ORIENTATION (element = slot, not slot =
  element) — apply the ne lemmas to `h.symm`; the LAST alternative needs
  `simp only [Finset.mem_insert, Finset.mem_singleton] at h` FIRST (rcases mem_insert.mp
  alone leaves `(u,v) ∈ {d}`).
- And-chain projection depth for a 10-fold conjunction A1..A10: A_k = .2^{k-1} .1 (A10 =
  .2^9); miscounting gives "Function expected" on a ∧-typed term.
- Anonymous-constructor `refine ⟨r, i := …⟩` is NOT syntax — named args only in function
  application; use positional `refine ⟨r, (u, b₁), (u, b₂), hr, …⟩`.
- Defs: rw [oeC1] does not unfold a def — use `show C = rectOf hn u r b₁ b₂` (defeq,
  projections iota-reduce) before rw [rectOf_eq …]; membership construction:
  `(mem_oeB1 u v).mpr ⟨rfl, hb1⟩` (rfl closes `(u, b₁).1 = u` by iota).
- linter.unusedVariables: interface-only binders (present for family-theorem uniformity)
  get `_`-prefixed (oeS4/oeS8's i, oeC4's x, oeC8's v, oeT6_adm's u); drop theorem
  arguments that appear in NO hypothesis/conclusion (hn in the slots_ne lemmas).
- `ext y; simp` does NOT close `y = b ∨ y = c ↔ y = c ∨ y = b`; use
  `simp only [Finset.mem_insert, Finset.mem_singleton]; tauto`.

Next: oneEndBlock_le (per-block bound for C ∈ oneEndRow/oneEndCol: local part vanishes
via notMem_edges_oeC1/oeC5 + phaseComm_elevenMap_rectAvg_eq_zero, so g_C = T_C q_C =
elevenMap * queryErr; Lemma (c) jNormSq_elevenMap_mul_cover_le with the 6-pair full
offDiag cover of the four slots, mirroring thruBlock_le in QuerySplit.lean), then the
row/col class sums over the 8 templates × ≤ n parameter values (coverage via
exists_oeC1/oeC5 + sum_le_sum_comp_of_covers; family theorems B₀(q)/B₁(q)/P₂(q) per
template; constants oneEndK₁/oneEndK₂), class split (sum_le_three copy +
hC_eq_zero_of_notMem), M6 CompBound, M7 endpoints.

## Milestone 8 part 6 (OneEndBlock.lean: one-endpoint per-block bounds) — DONE
(session 12 of this launch, 2026-12-30)

DONE (session 12): the file left broken by session 11 was repaired — `lake env lean` exit 0
no warnings; `lake build QuantumQueryProblems.FourCycle.Improved.OneEndBlock` OK (2828
jobs); axioms of both public theorems exactly [propext, Classical.choice, Quot.sound]
(Scratch.lean). PUBLIC (namespace ...FourCycle.Improved):
- oneEndRowBlock_le — for C = oeC1 hn u r i j (rows {u,r}, cols {i.2,j.2}; u row endpoint,
  v ∉ cols), r ≠ u, i ∈ oeB1 u v, j ∈ oeS1 u v i, fourth slots k = (r,i.2), l = (r,j.2):
  ‖g_C‖² ≤ 1105‖q_C‖² + (1105/p)(‖Dᵢq‖²+‖Dⱼq‖²) + (1105/p)(‖D_kq‖²+‖D_lq‖²)
  + (221/2p²)(‖DⱼDᵢq‖² + ‖D_lD_kq‖² + ‖D_kDᵢq‖² + ‖D_lDⱼq‖² + ‖D_lDᵢq‖² + ‖D_kDⱼq‖²).
- oneEndColBlock_le — the transpose for C = oeC5 hn v w i j (k = (i.1,w), l = (j.1,w)).
Route (both): split identity phaseComm_elevenMap_rectAvg_mul; local part killed by
phaseComm_elevenMap_of_not_mem + Matrix.zero_mul + zero_add (e ∉ C.edges via
notMem_edges_oeC1/oeC5); Lemma (c) jNormSq_elevenMap_mul_cover_le at the six-pair full
orientation cover P = {(i,j),(k,l),(i,k),(j,l),(i,l),(j,k)} (hPsub via mem_offDiag on
edges_oeC1/oeC5; hcover via private cover_six = the 4×4 case grid); the edge-sum and
cover-sum expanded to explicit 4-/6-term left-nested sums via 5× Finset.sum_insert +
Finset.sum_singleton (non-membership by private mk_ne_mk_left/right and the
oeC1/oeC5_slots_ne package); r_C ≤ 17 (rC_le); scalar assembly in private oe_scalars
(Y ≤ 65(rQ + (r/p)W) + (13/2)(r/p²)Z ⇒ Y ≤ 1105Q + (1105/p)W + (221/2p²)Z).
SESSION-12 FIXES of the session-11 build failures: (1) the `hcover` statements had EIGHT
closing parens where SEVEN are needed (membership paren + 3 nested `(insert` + ascription
paren + `Finset` paren + tuple-type paren) — one `)` removed from each of the four
cover-branch lines; the extra paren truncated the `∨` branch, which cascaded as
"Missing cases" + "unsolved goals". (2) `.trans_le` on the oe_scalars result fails
(Real.le head iota-reduces — session-10 lesson); spelled `.trans (le_of_eq (by ring))`.
Lean lesson: count closes per ROLE, not in total: with a type ascription
`(insert … {(j,k)} : Finset ((Fin n × Fin n) × (Fin n × Fin n)))` the close run is
tuple(1) + Finset(1) + ascription(1) + nested inserts(3) + membership(1) = 7.

Next: one-endpoint row/col class sums (new file OneEndSum.lean): cover oneEndRow u v by
the T1–T4 templates (each ≤ n parameter values; coverage via exists_oeC1_of_mem_oneEndRow
+ sum_le_sum_comp_of_covers), cite oneEndRowBlock_le per block, B₀(q)/B₁(q)/P₂(q) family
theorems at each template (oeT1..oeT4_adm/_ne/_ne_e in OneEnd.lean), constants
oneEndK₁/oneEndK₂; likewise cols via T5–T8 and exists_oeC5_of_mem_oneEndCol; then class
split (sum_le_three + hC_eq_zero_of_notMem), M6 CompBound, M7 endpoints.

## Milestone 8 part 7 (OneEndSum.lean: row/col class sums, regrouped) — DONE
(session 5 of this launch = session 13 by launch numbering, 2026-12-30)

DONE: Improved/OneEndSum.lean COMPLETE — `lake env lean` exit 0 no warnings; `lake build
QuantumQueryProblems.FourCycle.Improved.OneEndSum` OK (2829 jobs); axioms of
sum_oneEndRow_le and sum_oneEndCol_le exactly [propext, Classical.choice, Quot.sound]
(Scratch.lean #print axioms). The session started from the file left BROKEN by session 4
(parse error 259:80); repairs this session:
- (1) `Finset.mem_erase.mp hr` → `(Finset.mem_erase.mp hr).1` in the row calc-≤ step;
  sum3_lin B/S arguments re-arity'd `(fun _ => oeB1 u v) (fun _ i => oeS1 u v i)`;
  unused binders `_a`/`_a'` in the helper signatures.
- (2) the COLUMN section (cover + regrouped sum) appended: `sum_oneEndCol_cover_le`
  (transpose via exists_oeC5_of_mem_oneEndCol) and PUBLIC `sum_oneEndCol_le` — the exact
  transpose of the row statement with slots i/j (column v), (i.1,w)/(j.1,w) (column w),
  six second-difference pairs, coefficients 1105/1105/p/221-2p², calc chain
  sum_oneEndCol_cover_le → Finset.sum_le_sum³ oneEndColBlock_le → sum3_lin with 11
  explicit X-lambdas.
- (3) ten one-extra-close paren bugs in the new column text (statement X7–X10 and `=`-step
  X7–X10 lines: `f)))`→`f))`; calc-≤ X4b and the last sum3_lin lambda: `f))))`→`f)))`),
  diagnosed MECHANICALLY by row↔col per-class close-count greps (`f\){k}$` for k = 1..4
  with the oeC1/oeC5 rectangle names distinguishing the sections; expected class sizes
  7/22/12/3 per section) — visual line-by-line counting had missed them because the
  statement is balanced in TOTAL and the error position (453:81) pointed into the final
  `f)))))))))` run.
SESSION-13 LEAN LESSONS (new):
- Paren forensics: when a long statement is balanced overall but the parser reports
  `unexpected token ')'; expected ':=', 'where' or '|'` inside the final close run, count
  closes per ROLE CLASS, not per line: grep the exact per-class patterns anchored at both
  ends (`name\) \(u, v\) f\){k}$`) and compare section sizes against the verified twin
  section; a mismatch pinpoints the lines (here: X7–X10 wrapper terms each carried the
  pair-line's extra close).
- Edit anchoring for indentation-distinguished twins: `\n` + EXACT indent + text + `\n`
  (both newlines) makes oldString match only lines with that exact leading space count and
  exact trailing close count; a bare `indent+text` oldString unanchored at the left matches
  every DEEPER-indented line (indentation is forward-closed under substring matching), and
  replaceAll then corrupts the final lines with longer close runs.
- Indentation of hand-written twins is not uniform (+2 per nesting was violated: col
  X7–X10 sat at 25/27/30/32 spaces) — always verify with anchored greps `^ {k}text` before
  constructing edits; visual counting of leading spaces is unreliable past ~20.

Next: instantiation (oneEndK₁/oneEndK₂ constants + sum_oneEndRow_inst_le /
sum_oneEndCol_inst_le mirroring ThruSum.lean: X1 → (n−1)·B₀(q) at T1; X2/X3 → B₁(q) at T1;
X4/X5 → B₁(q) at T2 (row-r slots, reindex (r,i.2)); X6/X7 → P₂(q) at T1/T2; X8/X9 → P₂(q)
at T3 (same-column pairs); X10/X11 → P₂(q) at T4 (diagonal pairs); likewise cols via
T5–T8), then class split (sum_le_three + hC_eq_zero_of_notMem), M6 CompBound, M7 endpoints.

## Milestone 8 part 8 (OneEndInst.lean: row + column class bounds, instantiated) — DONE
(sessions 6–7 of this launch, 2026-12-30)

DONE: Improved/OneEndInst.lean COMPLETE — `lake env lean` exit 0, no warnings. Public:
`oneEndK₁`/`oneEndK₂` (def + `_nonneg`), `sum_oneEndRow_inst_le` (session 6),
`sum_oneEndCol_inst_le` (session 7), both of shape
`∑_{C ∈ class} ‖g_C‖² ≤ oneEndK₁ n q R ‖f‖² + oneEndK₂ n q R · b ‖f‖∞²` under the standing
hypotheses (hn, h1, h2, hb0, hbg FILTER form, hR : 1 ≤ R, hR96 : 96 ≤ R²). Constants:
oneEndK₁ = 1105·(n·16pn²/R²) + 1105/p·(n·2·b1qK₁) + 221/2p²·(n·6·p2qK₁) (oneEndK₂ same
without the B₀ term) — the per-class shape (n anchors) × (family constants of ThruSum).
Route per class: sum_oneEnd{Row,Col}__le gives the eleven family sums; the order-zero part
is B₀(q) at T1/T5 contracted by `p2q_smooth_sum_le` (n²-smoothed contraction) and summed
over n anchors via `const_sum_le`; the two first-difference parts are B₁(q) at T1/T5 direct
and at T2/T6 after the reparametrization (i,j) ↦ ((r,i.2),(r,j.2)) resp.
((i.1,w),(j.1,w)) (injective: the erased-coordinate of i/j is pinned by class membership);
the six second-difference parts are P₂(q) at T1/T5 direct, T2/T6 after the reparam, and
the four mixed parts at T3/T4 resp. T7/T8 reindexed by the SPARE COLUMN resp. SPARE ROW
(anchor set univ.erase v resp. univ.erase u, card ≤ n), two of the four needing the
row/column swap `rectOf_comm` resp. `rectOf_row_comm` (private row-swap copy of
rectOf_comm) in a change/rw/rfl agreement step. The mixed reparams of the column class
live in four PRIVATE lemmas colRe_T7a/T7b/T8a/T8b (S5→T7 swap, S6→T7, S7→T8, S8→T8 swap)
so they could be compiler-checked before the assembly.
SESSION-14/15 LEAN LESSONS (new):
- **T8's rectangle is built from the FIRST SLOT's column** (`oeC8 = rectOf hn a.1 x a.2
  c.2`), which equals the anchor column v only by class membership — NOT definitionally.
  A plain `rfl` agreement step therefore does not fail cleanly but TIMES OUT in `whnf`
  (unification unfolds Rect internals hunting `i.2 = v`). Fix: extract the equality
  `oeC5 … = oeC8 …` as a `have hC` proved by `unfold oeC5 oeC8; rw [← hi2]` (or
  `rw [hj2, rectOf_row_comm …]`) using the membership hypothesis, then `rw [hC]` in the
  agreement goal. Templates whose rectangle uses only SLOT coordinates or LITERAL anchor
  parameters (T1–T7 here) are `rfl`-safe; slot-coordinate-dependent templates (T4 was
  safe in the ROW class only because oeC1 itself is slot-built) are not — check the def
  before writing a `rfl`.
- Name trap: e-avoidance lemmas for the COLUMN families are `oeT5_ne_e`/`oeS5_ne_e`
  (T-numbered), unlike the ROW families' `oeB1_ne_e` — grep before use; `oeB5_ne_e`
  does not exist.
- Developing risky reparametrization steps as standalone `private lemma`s BEFORE the big
  theorem gives per-step compiler feedback while the big theorem is still open (its
  trailing `unsolved goals` error is then the expected one).

## Milestone 8 part 9 (CompTotal.lean: class split → CompBound for the improved map) — DONE
(session 8 of this launch = session 16 by launch numbering, 2026-12-30)

DONE: new flat file Improved/CompTotal.lean — `lake env lean` exit 0 no warnings;
`lake build QuantumQueryProblems.FourCycle.Improved.CompTotal` OK (2832 jobs); axioms of
queryBoundI, alphaI_nonneg, betaI_nonneg exactly [propext, Classical.choice, Quot.sound]
(Scratch.lean #print axioms). Public (namespace ...FourCycle.Improved):
- alphaI n q R := (thruK₁ + 2·oneEndK₁)/M, betaI n q R b := (thruK₂ + 2·oneEndK₂)·b/M
  (M = #(Rect (Fin n) (Fin n))); alphaI_nonneg, betaI_nonneg (div_nonneg + Nat.cast_nonneg —
  NO Nonempty needed since div_nonneg only needs denominator ≥ 0).
- queryBoundI — MAIN (the improved queryBound): under [Nonempty (Rect …)], hn : 2 ≤ n,
  h1 : 1 ≤ n·q.p, h2 : 1000n²p³ ≤ 1, hb (Lee's probOf degree-tail form), hR : 1 ≤ R,
  hR96 : 96 ≤ R², on every finite workspace W:
  CompBound (negDist n q) (fun cy => cy.1.2) (fun x => x) (ups n q R)
    (fun _ => alphaI n q R) (fun _ => betaI n q R b) W.
  Route: private copies sum_le_three_ct/jNormSq_zero_ct/probOf_mono_ct/
  prob_filter_maxDegIn_le_ct (bridge from Lee's probOf form to the filter form);
  class split via phaseComm_elevenMap_rectAvg_eq_zero + hC_eq_zero_of_notMem; the three
  class bounds sum_thru_inst_le / sum_oneEndRow_inst_le / sum_oneEndCol_inst_le; packing
  by hsplit.trans ((add_le_add (add_le_add hA hBu) hBv).trans_eq (by ring)); division by
  M via (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM.le)).trans_eq + unfold
  alphaI betaI; field_simp — NOTE field_simp CLOSED the equality goal (trailing `ring`
  errored "No goals"; removed).
SESSION-16 lesson: sum_oneEndRow_inst_le/sum_oneEndCol_inst_le have {u v} IMPLICIT (only
in the conclusion) — pass (u := u) (v := v) named args; sum_thru_inst_le has (u v)
explicit.

Next: parameters file (twelfth-root parametrization e = n^{1/12}, R = n^{1/4} = e³,
p = e^{-8}/100, dThr² + n ≤ 2e^{12}; sub-constant bounds p2hK₁ ≤ 5000e⁶, b1qK₁ ≤ 144e²,
p2hK₂ ≤ 182e^{40}, b1qK₂ ≤ 40e^{20}, p2qK₁ ≤ 13000e^{-7}, p2qK₂ ≤ 3000e^{26}; class
bounds thruK₁+2oneEndK₁ ≤ 4·10^{11}e^{22}, thruK₂+2oneEndK₂ ≤ 10^{11}e^{56}; final
alphaI + n²·betaI ≤ finalConstI·n^{-13/6} with finalConstI = 6.4·10^{12} +
1.6·10^{12}·tailConst at b ≤ tailConst/n⁷, M ≥ n⁴/16 = e^{48}/16 — paper analysis
verified by hand this session, exponents: e^{22}/e^{48} = e^{-26} = n^{-13/6} ✓,
n²β-part = 16·10^{11}·tailConst·e^{-52} ≤ …·e^{-26} ✓), then improved finding bound
(theorem_4_1 at ups + rectVerifier), promised square bound (maskedFinder), M7 endpoints
(promised_13_12, detection_13_12) in Main.lean.

## Milestone 9 parts 1–2 (Params.lean: family bounds + class bounds) — DONE
(session 9 of this launch = session 17, 2026-12-30)

DONE: Params.lean rewritten wholesale (write tool; old content unrecoverable, untracked)
and extended; `lake env lean` exit 0; `lake build FourCycle` green (2948 jobs,
`✔ Built …Improved.Params (17s)`); axioms of alpha_num_bound, beta_num_bound exactly
[propext, Classical.choice, Quot.sound] (Scratch.lean).
- Parameters: ROfI = n^{1/4}, one_le_ROfI, ROfI_sq_ge_96, exists_twelfth_root (e ≥ 1,
  n = e¹², p = e⁻⁸/100, R = e³, np = e⁴/100, n^{-13/6} = (e²⁶)⁻¹), hundred_le_e4,
  n_pow_seven, dThr_cast_le (dThr ≤ 5np via Nat.ceil_lt_add_one + nlinarith),
  dThr_sq_add_n_le (≤ 2e¹²), nine_dThr_sq_add_n_le (≤ 10e¹²).
- Family bounds (all private, he hn hq hR [+ hx hy for the K₂ ones]): p2hK₁ ≤ 5000e⁶,
  b1qK₁ ≤ 144e², p2qK₁ ≤ 13000e⁻⁶, p2hK₂ ≤ 182e⁴⁰, b1qK₂ ≤ 40e²⁰, p2qK₂ ≤ 3000e²⁶.
  p2qK₂_bound via the SIX-piece split (exact identity after `unfold p2qK₂ p2hK₂ b1qK₂`
  + `ring`; the whnf-timeout killer), pieces p1..p6 with rw [hq/hn/hu/ht] + calc
  (gcongr for family step, field_simp for monomial identity, mono_e for e^a ≤ e^b),
  final ring-collect + norm_num constant sum (≈2615.73 ≤ 3000).
- Class bounds: thruK₁_bound (≤ 1.49e11·e²²), oneEndK₁_bound (≤ 8.63e10·e²²),
  thruK₂_bound (≤ 2.24e10·e⁵⁶), oneEndK₂_bound (≤ 1.99e10·e⁵⁶) — each = per-summand
  calc chains (helper identities f1/f2 with CHAIN constants, mul_le_mul_of_nonneg_left/
  right with pre-proved nonneg haves hb1/hb2/hnn/hp2 = pow_pos q.pos 2), then unfold +
  left-nested add_le_add + ring + norm_num. PUBLIC: alpha_num_bound (thruK₁+2·oneEndK₁
  ≤ 4·10¹¹e²²), beta_num_bound (thruK₂+2·oneEndK₂ ≤ 10¹¹e⁵⁶) — both close with linarith
  over atom e^22/e^56.
SESSION-17 lessons: (1) this Mathlib's mul_le_mul_of_nonneg_RIGHT (h : a ≤ b)
(hc : 0 ≤ c) : a*c ≤ b*c and _LEFT concludes c*a ≤ c*b — easy to swap; when a calc
step mismatches, read the error's "has type" to see which side c landed on. (2)
`by norm_num` inside div_pos leaves a metavariable — ascribe: (by norm_num : (0:ℝ) < 408).
(3) field_simp proves e-power monomial identities with inverse fusion
((e^8)⁻¹·(e^12)^3 → e^28) WITHOUT any e ≠ 0 hypothesis (Laurent ring_nf), but NEVER
evaluates numeral products — keep RHS constants as uncomputed chains
((2210*100)*e^8, not 223000*e^8) and finish constant sums with one norm_num.

Next: final assembly in Params.lean — finalConstI := 64·10¹¹ + 16·10¹¹·tailConst,
alphaI_add_betaI_le (alphaI + n²·betaI ≤ finalConstI·n^{-13/6} at b ≤ tailConst/n⁷,
M ≥ n⁴/16 via card_rect_ge; α-side: div_le_div_of_nonneg_left + 1/M ≤ 16/e⁴⁸
(one_div_le_one_div_of_le) + field_simp; β-side: mul_comm the (T+2O)·b to b·(T+2O),
mul_le_mul hb hB (0 ≤ T+2O) (0 ≤ tailConst/e⁸⁴) — no sign on b needed; e⁻⁵² ≤ e⁻²⁶
via inv_le_inv₀ + mono_e), then sqrt form, improved finding bound (theorem_4_1 at
ups + rectVerifier), promised square bound, endpoints promised_13_12/detection_13_12.

(Recorded retrospectively: the Params.lean final assembly above — finalConstI,
alphaI_add_betaI_le, sqrt_alphaI_add_betaI_le — was completed and verified before the
session below; `lake build FourCycle` green, axioms clean.)

## Milestone 9 part 3 (Params.lean final assembly) — DONE (session 10 of this launch)

finalConstI := 64·10¹¹ + 16·10¹¹·tailConst, alphaI_add_betaI_le
(alphaI + n²·betaI ≤ finalConstI·n^{-13/6} for n ≥ 10⁶, b ≤ tailConst/n⁷) and
sqrt_alphaI_add_betaI_le (√(α+n²β) ≤ √finalConstI·n^{-13/12}) all compile; axioms
[propext, Classical.choice, Quot.sound] (Scratch.lean at the time).

## Milestone 10 (FindingI.lean, SquareI.lean, Main.lean: BOTH ENDPOINTS) — DONE,
MISSION COMPLETE (session 11 of this launch = session 18, 2026-12-30)

DONE: the entire remaining chain from queryBoundI to the two unconditional endpoints;
`lake build FourCycle` green (2951 jobs, `✔ Built …Improved.FindingI (6.3s)`,
`…SquareI (6.2s)`, `…Main (9.1s)`); the Endpoints.in statements elaborate VERBATIM
against the endpoints (Scratch.lean, namespace C4IndependentCheck, `check_promised_13_12`
/ `check_detection_13_12` both accepted with `:= _root_….promised_13_12` /
`detection_13_12`); every theorem of the chain depends only on
[propext, Classical.choice, Quot.sound]; grep for sorry/admit/native_decide/axiom/unsafe
over Improved/: no matches; git status: only `?? four-cycle/…/Improved/`.

Files and theorems (all in namespace QuantumQueryProblems.FourCycle.Improved):
- **FindingI.lean** (imports Lower.Finding + Improved.Params): `sqrt_finalConstI_le`
  (√finalConstI ≤ 5·10⁴²; Real.sqrt_le_iff + norm_num [Nat.factorial]; finalConstI
  ≈ 1.99·10⁸⁴), private `iSup_add_sum_const` (copy of Lower's: sup α + ∑ β = α + n²β),
  `finding_boundI` (theorem_4_1 at ups n q R: √σ ≤ (t+4)√(α+n²β), XOR model),
  `finding_boundI_std` (theorem_4_1_std: 2t+4 factor; the `let : DecidableEq (Option … ×
  Option Bool)` size-limit trick reused), `finding_boundI_params_std` (at qOf/ROfI/
  tail_le: √σ ≤ (2t+4)·√finalConstI·n^{-13/12} for n ≥ 10⁶; haveI-in-statement pattern
  exactly as Lower.finding_bound_params_std).
- **SquareI.lean** (imports Lower.MaskedFinder + Improved.FindingI):
  `promised_square_boundI` — verbatim copy of Lower.promised_square_bound with
  finding_boundI_params_std / finalConstI / exponent -(13/12): 7/64 ≤ (1344t+4)·
  √finalConstI·n^{-13/12} (maskedFinder 672t value queries, 49/4096 pointwise success,
  le_avgSuccessProb_of_forall over posMix, √(49/4096) = 7/64).
- **Main.lean** (imports Improved.SquareI + Lower.Main + PlainEndpoints): private
  `xorComputes_simToXor` (copy; Lower's is private), private `three_rpow_le`
  (3^{13/12} ≤ 4; same 12th-power proof, 3¹³ = 1594323 ≤ 4¹² = 16777216),
  `unique_bipartite_detection_lowerI` (XOR, N ≥ 10⁴⁵ ⇒ N^{13/12}/10⁴⁸ ≤ t; verbatim
  copy of Lower.unique_bipartite_detection_lower: promised_of_bip REUSED from Lower,
  N ≤ 3(N/2), N^{13/12} ≤ 4·n^{13/12} via Real.rpow_le_rpow + Real.mul_rpow +
  three_rpow_le, √finalConstI ≤ 5·10⁴², final `nlinarith` closes with the SAME
  certificate as the 19/18 proof — it only uses n ≤ n^{13/12} and the 1344/4/5·10⁴²/
  10⁴⁸/5·10⁴⁴ constants, all exponent-independent), `unique_bipartite_detection_lowerI_std`
  (value oracle, 2·10⁴⁸), private `bip_of_graphI` (copy; Lower's bip_of_graph is private;
  uses public Lower.xorComputes_restrictIdx / crossIdx / adjRead_liftBip / liftBip /
  hasFourCycle_map_iff), `detection_lowerI` + `detection_lowerI_std` (Sym2 (Fin N),
  XOR and value), private `padRead_some_val` (copy from PlainEndpoints),
  `unique_bipartite_detection_lowerI_plain_offDiag` (Plain model, OffDiag N via
  xorComputes_toXor + restrictIdx along crossIdx), `detection_lowerI_plain` (Plain model,
  OffDiag N → Sym2 via some e.1), and the two endpoints
  **`promised_13_12`** / **`detection_13_12`**: ∃ c N₀, 0 < c ∧ 2 ≤ N₀ ∧ ∀ N ≥ N₀ …,
  with c = 1/10⁴⁸ and N₀ = 10⁴⁵, statements copied character-for-character from
  c4-lab/Endpoints.in (PAlg (OffDiag N) Bool W, PlainComputesWithErrorOn, error 1/3,
  c·N^{13/12} ≤ t).

Why N₀ = 10⁴⁵ still suffices at the smaller exponent: the final nlinarith certificate
needs (a) the t = 0 branch killed — (7/64)·Y ≤ 4·√K ≤ 2·10⁴³ forces Y ≤ 1.83·10⁴⁴ <
5·10⁴⁴ ≤ n ≤ Y; (b) t ≥ 9.7·10⁻⁴ — from (7/64)·5·10⁴⁴ ≤ 6720·10⁴²·t + 2·10⁴³;
both use only Y ≥ n (13/12 > 1), so the 19/18 proof transfers unchanged.

SESSION-18 lessons: (1) `lake env lean file.lean` does NOT write the .olean into
.lake/build — a later file importing it fails with "object file … does not exist";
run `lake build FourCycle` (or build the module) between the two. (2) A `haveI := …`
inside a theorem STATEMENT (Lower's finding_bound_params pattern) applies cleanly from
other files. (3) `intro N hN W _ _ A t hA` intros the instance binders `[Fintype W]
[DecidableEq W]` with `_` patterns without complaint. (4) linarith closes
`(1/10⁴⁸)·N^{13/12} ≤ t` from `N^{13/12}/10⁴⁸ ≤ t` directly (ring_nf fuses the div).
(5) Verbatim-copy discipline paid off: Main.lean compiled on the FIRST attempt.

ENDSTATE: 35 flat files under four-cycle/QuantumQueryProblems/FourCycle/Improved/
(Pair, PairMap, Interact, Partial, TwoStar, CommSums, ResolventSums, FamilySums,
FamilySecond, FamilySecondSum, FamilyBound, QueryArray, QueryBound, CommTwo,
SecondComm, QueryComm, ResolventDiff, QBDebug, Partition, QuerySplit, ThruSum, Ups,
Orient, OneEnd, OneEndBlock, OneEndSum, OneEndInst, CompTotal, Params, FindingI,
SquareI, Main + read-only LocalAlgebra/OperatorAlgebra/Comparison). The mission's two
endpoints exist with the exact required types, names, namespace and module
(QuantumQueryProblems.FourCycle.Improved.Main), only the three permitted axioms, and
uniform constants c = 10⁻⁴⁸, N₀ = 10⁴⁵. Nothing committed; only the untracked Improved/
directory was added; no old file was touched.



