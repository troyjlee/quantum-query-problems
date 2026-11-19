import QuantumQueryProblems.WeldedTrees.Good.Preservation

/-!
# Exact compressed queries preserve goodness (WT6)

[WT26, Section 4.3]: the goodness estimate of Theorem 4.9 for the ordinary compressed oracle
`cpWT` transfers to the exact compressed oracle `cpWT^` (`Compressed.exactWT`). By Lemma 3.8
(`Compressed.lemma_3_8`) the two differ, on states with at most `t` records, by
`pC^{inv}_{lab} (∑_b T_b) pC^{inv}_{lab}` up to `30/N`, where the class-local terms
`T_b = Compressed.Tdiff n W b` are self-adjoint, act inside the mutually orthogonal ranges of the
`Π^{src}_b`, change the number of records by at most `3`, have norm at most `16/√|E_b|` on states
with few records, and have matrix entries that depend on the rest of the database only through
the labels used outside the class. To bound `[Π^{good}, ∑_b T_b]` by the orthogonal-operator
commutator bound (Lemma 2.3, `Operator.norm_commutator_sum_le`), each `T_b` of a small class is
compared with a good projector it commutes with: the one for the enlarged boundary
`B_b = V_bd ∪ V_class(b)` (`classBd`), which `T_b` preserves (Lemma 4.11) and which is close to
the standard one (Lemma 4.10). Large classes, among them every class with an endpoint in `V_weld`,
are handled by `‖T_b‖ = O(|E_b|^{−1/2})` alone.

Throughout, `Π^{good}_t(B) ⊗ 1` is `goodProjW X ℓ B t` (WT4) for a finite algorithm register `X`,
and `Π^{good}_t = goodProjW (QB n W) ℓ (bdPts n ℓ) t` as in `Good/Preservation`. With `N = 2^n`,
`N_ℓ = 2^{n−ℓ}`, `ε_ℓ = 2^{−ℓ}` and `η^{step}_t = etaStep n ℓ t = √(ε_ℓ + n (t + 1)/N)`.

## Main statements

* `lemma_4_10` [WT26, Lemma 4.10] (boundary adjustment): for an admissible boundary set `B` and
  `R ⊆ (V_mid ∪ V_bd) ∖ V_weld`, if (56) holds for `B ∪ R` and forests with at most `t` records
  (at most `2t` abstract vertices: `8 · 2t · |B ∪ R| ≤ N`) together with the lifting condition of
  Lemma 4.5 for `2t` vertices (`64 (n + 1) (2t)³ ≤ N`), then
  `‖Π^{good}_t(B) − Π^{good}_t(B ∪ R)‖ ≤ 128 √(t |R|/N)`, for every algorithm register.
* `lemma_4_11` [WT26, Lemma 4.11] (class-local preservation): if `V_class(b) ∩ V_weld = ∅`, then
  `T_b` maps `G_{B_b}(t) ⊗ ℂ^{QB}` into `G_{B_b}(t + 3) ⊗ ℂ^{QB}`, exactly (`T_b` changes the
  number of records by at most `3`; with the size projectors of WT4,
  `goodProjW_comm_size` and `diagProj_size_comp_goodProjW`, the truncation `Π_{≤t} T_b Π_{≤t}`
  then commutes with `Π^{good}_t(B_b)`).
* `proposition_4_12` [WT26, Proposition 4.12]: under `ExactSmall n ℓ t`,
  `‖(1 − Π^{good}_{t+6}) cpWT^ Π^{good}_t‖ ≤ 10⁵ η^{step}_t`; `proposition_4_12_of_eq49`: the same
  for `t ≤ 6q` under (49) (`exactSmall_of_eq49`). The paper's form
  `O(√ε_ℓ + √(n (t + 1)/N))` follows from `η^{step}_t ≤ √ε_ℓ + √(n (t + 1)/N)`.

**Parameters.** `ExactSmall n ℓ t` is `StepSmall n ℓ (t + 7)` (Theorem 4.9, and Lemma 4.7 at
every record count up to `t + 6`), `16 (t + 11) ≤ N_ℓ` (so `4 (t' + 4) ≤ N_ℓ/4 ≤ |E_b|` for every
record count `t' ≤ t + 7`, as the norm bound of `T_b` needs) and `32 (t + 7) |V_bd| ≤ N` (so that
for a small class, `64 t' |E_b| ≤ N`, (56) holds for `B_b`: `16 t' |B_b| ≤ 16 t' |V_bd| +
32 t' |E_b| ≤ N`). (49) gives it at every `t ≤ 6q`.

**Constants.** Lemma 4.10, following [WT26]: per recorded component `i` with `m_i` vertices,
`ε_i = 8 m_i |R|/N` (Lemma 4.3, `8/N` per point), the coefficient projectors satisfy
`‖P_i − P'_i‖ ≤ 4 √ε_i`; over the forest `‖P − P'‖² ≤ ∑_i 16 ε_i ≤ 256 t |R|/N`; Lemma 2.2 with
the lifting constant `√2` of Lemma 4.5 and Observation 4.2 give `16 √2 √(t |R|/N)`, below
`128 √(t |R|/N)`. The two coefficient spaces are compared inside the sector of a fixed `B`-pattern
`F`: a `(B ∪ R)`-pattern sector is cut down to its intersection with it (on a joint cell both
densities are the same reference weight over constant event masses), the pattern sectors are summed
before bounded lifting and before passing to automorphism-invariant vectors (Observation 4.2).
Proposition 4.12: Theorem 4.9 gives `40000 η_t`; Lemma 3.8 gives `30/N ≤ η_t`. The local terms are
truncated at `r = t + 4` records (`pC^{inv}_{lab}` raises `t` to `t + 1`, the `T_b` to `r`, the
second `pC^{inv}_{lab}` to `r + 1 ≤ t + 6`): `T = ∑_b Π_{≤r} T_b Π_{≤r}` has `‖T‖ ≤ 4` (Lemma 2.1,
`‖T_b‖ ≤ 16/√|E_b| ≤ 4`), so Lemma 4.7 at `t` and at `r` gives
`8 ‖T‖ (√(t/M) + √(r/M)) ≤ 64 √((t + 4)/M) ≤ η_t`. For the commutator, call `b` small if
`64 r |E_b| ≤ N`: then `V_class(b) ∩ V_weld = ∅` (classes at the weld have `|E_b| ≥ N/4`,
`card_edgeSet_of_weldPts`, `card_edgeSet_weld`, and `r ≥ 4`), `|V_class(b)| ≤ 2 |E_b|`, and
`‖T_b‖ ‖Π^{good}_r − Π^{good}_r(B_b)‖ ≤ (16/√|E_b|) · 128 √(2 r |E_b|/N) ≤ 2897 √(r/N)`; for a large
class `‖T_b‖ ≤ 16/√|E_b| ≤ 128 √(r/N)`. With `6 (ℓ + 1) ≤ 6n` classes, Lemma 2.3 gives
`‖[Π^{good}_r, T]‖ ≤ 2 · 2897 √(6n r/N) ≤ 28400 η_t` (`r ≤ 4 (t + 1)`), and the total is below
`(40000 + 28400 + 1 + 1) η_t < 10⁵ η_t`. `ExactSmall` leaves margin up to `t + 7` records, so the
paper's truncation at `t + 6` also fits.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ : ℕ}

/-! ### Enlarged boundaries -/

/-- **The boundary for the class `b`** [WT26, Section 4.3]: `B_b = V_bd ∪ V_class(b)`, with
`V_class(b)` the tails and heads of the edges of `E_b` (`Compressed.classPts`). In the endpoint
range `2 ≤ ℓ ≤ n − 4` it is an admissible boundary set exactly when `V_class(b) ∩ V_weld = ∅` (for
`ℓ = 1`, `V_bd` meets `V_weld`). -/
def classBd (n ℓ : ℕ) (b : EdgeClass ℓ) : Finset (Pt n) :=
  bdPts n ℓ ∪ classPts (n := n) b

/-- **[WT26, Lemma 4.10]** (boundary adjustment): enlarging an admissible boundary set `B` by points
`R` of `(V_mid ∪ V_bd) ∖ V_weld` moves the good projector by `O(√(t |R|/N))`, if (56) holds for
`B ∪ R` and the lifting condition of Lemma 4.5 holds, for forests with at most `t` records (at most
`2t` abstract vertices). -/
theorem lemma_4_10 {X : Type} [Fintype X] (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B R : Finset (Pt n)} (hB : IsBdSet n ℓ B) (hR : R ⊆ regionPts n ℓ \ weldPts n) {t : ℕ}
    (h56 : 16 * t * (B ∪ R).card ≤ 2 ^ n) (hlift : 512 * (n + 1) * t ^ 3 ≤ 2 ^ n) :
    ‖goodProjW X ℓ B t - goodProjW X ℓ (B ∪ R) t‖ ≤
      128 * Real.sqrt ((t : ℝ) * R.card / 2 ^ n) := by
  sorry

/-- **[WT26, Lemma 4.11]** (class-local preservation): if `V_class(b) ∩ V_weld = ∅`, the local term
`T_b` of Lemma 3.8 maps the good space with boundary `B_b` into itself, exactly, raising the record
bound by the at most `3` records that `T_b` changes. -/
theorem lemma_4_11 {W : Type} [Fintype W] [DecidableEq W] (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ)
    (hℓn : ℓ ≤ n - 4) {b : EdgeClass ℓ} (hb : Disjoint (classPts (n := n) b) (weldPts n)) {t : ℕ}
    {ψ : EuclideanSpace ℂ (QB n W × DbReg (regSize n ℓ))}
    (hψ : ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) t) :
    Tdiff n W b ψ ∈ goodSpaceW (QB n W) ℓ (classBd n ℓ b) (t + 3) := by
  sorry

/-! ### Proposition 4.12 -/

/-- **The small-parameter assumptions for an exact query at record count `t`**: those of
Theorem 4.9 and of Lemma 4.7 up to `t + 6` records (`StepSmall n ℓ (t + 7)`), class sizes
`16 (t + 11) ≤ N_ℓ` for the norm bound of the local terms `T_b` at up to `t + 7` records, and
`32 (t + 7) |V_bd| ≤ N`, which gives (56) for the enlarged boundaries `B_b` of the small classes. -/
def ExactSmall (n ℓ t : ℕ) : Prop :=
  StepSmall n ℓ (t + 7) ∧ 16 * (t + 11) ≤ 2 ^ (n - ℓ) ∧ 32 * (t + 7) * (bdPts n ℓ).card ≤ 2 ^ n

/-- `ExactSmall` is antitone in the record count. -/
theorem ExactSmall.mono {t t' : ℕ} (h : ExactSmall n ℓ t') (ht : t ≤ t') : ExactSmall n ℓ t := by
  sorry

/-- **(49) gives `ExactSmall` at every step of the query**: at every record count `t ≤ 6q`. -/
theorem exactSmall_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h : Eq49 n ℓ q) (ht : t ≤ 6 * q) : ExactSmall n ℓ t := by
  sorry

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **[WT26, Proposition 4.12]**: the exact compressed oracle `cpWT^` moves `G(t)` into `G(t + 6)`
up to `10⁵ η^{step}_t`. -/
theorem proposition_4_12 {t : ℕ} (h : ExactSmall n ℓ t) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L exactWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 100000 * etaStep n ℓ t := by
  sorry

/-- **[WT26, Proposition 4.12]** as stated in the paper: for `t ≤ 6q` under (49). -/
theorem proposition_4_12_of_eq49 {q t : ℕ} (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (h : Eq49 n ℓ q) (ht : t ≤ 6 * q) :
    ‖(1 - goodProjW (QB n W) ℓ (bdPts n ℓ) (t + 6)) ∘L exactWT n ℓ W ∘L
        goodProjW (QB n W) ℓ (bdPts n ℓ) t‖ ≤ 100000 * etaStep n ℓ t := by
  sorry

end QuantumQueryProblems.WeldedTrees.Good
