import QuantumQueryProblems.WeldedTrees.Upper.Layers

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees upper bounds: Belovs's transduction (statements of milestone UB4)

Belovs's discrete-time quantum walk on a welded trees graph transduces the entrance into the
exit with a catalyst of squared norm `O(n)` [Bel24, Theorems 6 and 8]: §3.2 of
`docs/welded-trees/UPPER_BOUND_PLAN.md`. This file states that identity exactly, on one valid
instance, together with the scalar facts it rests on.

## The extended graph and its walk

Fix `F` and `e` with the involutions `∀ l α, F (F l α) α = l` and a column function
`IsColumnFn n F 0 e col` (milestone UB3). The graph is bipartite: part `A` is the even columns
(`InA`), part `B` the odd columns (`InB`). All its edges have weight `1`. The extended graph adds
two dangling edges, `ss′` at the entrance `s = 0` with weight `W₀ = 1`, and `t′t` at the exit
`t = e` with weight `W_{2n+2} = exitWeight n`. Edges are oriented from `A` to `B`.

The space `ℂ^{E ∪ E′}` is realized inside the functions on the walk register
`WalkReg n = Option (Label n) × Option (Label n)`, the register of the query algorithm of UB5
([Bel24, §2.2], diffuse and shift):
* the edge `{u, w}` with `u ∈ A` is the basis state `|u, w⟩ = qBasis (some u, some w)`;
* the dangling edge `ss′` is `|s⟩ = |0, ⊥⟩ = srcVec n`, and `t′t` is `|t⟩ = |⊥, e⟩ = tgtVec e`.

The star state of a label `u` is `ψ_u = ∑_{e∼u} √w_e |e⟩` [Bel24, (2)] (`starVec`), and `R_A`,
`R_B` are the reflections of `span{ψ_u : u ∈ A}` and `span{ψ_u : u ∈ B}`: negation on the span,
the identity on its orthogonal complement (`reflA`, `reflB`). Stars of distinct labels of one part
have disjoint supports, so each reflection is `I − 2 ∑_u |ψ_u⟩⟨ψ_u| / ‖ψ_u‖²`. The reflection
property holds for every `F` and `col` (`reflA_mulVec_of_mem_span`,
`reflA_mulVec_of_orthogonal`, and the same for `B`). One step of the walk is `U = R_B R_A`
(`walkU`).

## The catalyst

The graph has `L = 2n + 1` layers: layer `k` is the edges between columns `k − 1` and `k`, and
has `W_k = |L_k| = 2^{min(k, 2n+2−k)}` edges (`layerWeight`, `card_edgeLayer`). Belovs's ratios
are `C_0 = 1`, `C_k = C_{k−1} · (W_{k−1}/W_k)^{(−1)^k}` (`ratioC`), with the values of the
plan's table (`ratioC_eq`) and `C_{2n+2} = 1` (`ratioC_two_mul_add_two`, the choice of
`W_{2n+2}`). With `|L_k⟩ = |L_k|^{−1/2} ∑_{e ∈ L_k} |e⟩`, the catalysts are

  `v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩`,  `v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩`,  `v = (v₂ + v₃)/2`

(`catalyst2`, `catalyst3`, `catalyst`). So `v₂` has the value `amp2 n k = (−1)^{⌊k/2⌋} √(C_k/W_k)`
on each edge of layer `k`, and `v₃` the value `amp3 n k = (−1)^{⌈k/2⌉} / √(C_k W_k)`.

## Main statements

* **The four facts** [Bel24, proof of Theorem 8], with `σ = (−1)^{n+1}` (`(L + 1)/2 = n + 1`):
  `|s⟩ + v₂ ∈ span{ψ_u : u ∈ A}` (`srcVec_add_catalyst2_mem_span`),
  `v₂ + σ|t⟩ ⊥ ψ_u` for `u ∈ B` (`catalyst2_add_tgtVec_orthogonal`),
  `|s⟩ + v₃ ⊥ ψ_u` for `u ∈ A` (`srcVec_add_catalyst3_orthogonal`), and
  `v₃ + σ|t⟩ ∈ span{ψ_u : u ∈ B}` (`catalyst3_add_tgtVec_mem_span`).
* **The transduction:** `−U (|s⟩ + v) = σ|t⟩ + v` exactly (`neg_walkU_mulVec_srcVec_add_catalyst`).
  In UB5 every register state containing `⊥` is public, `|s⟩` and `|t⟩` among them. The catalyst
  vanishes on all of them (`catalyst_eq_zero_of_none`): it is supported on the ordinary edge
  states, which are private.
* **The catalyst norm:** `‖v‖² = (1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`
  (`qNormSq_catalyst`), and `‖v‖² ≤ 5(n + 1)` (`qNormSq_catalyst_le`).
* **The sign:** `⟨s|U|s⟩ = 1/3` (`qInner_srcVec_walkU_srcVec`). Negating both reflections leaves
  `U` unchanged. But the register walk of UB5 negates its diffusion only on the active rows and
  keeps the identity on the inactive ones; using Mathlib's `2P − I` on the active rows there gives
  `−1/3` and still satisfies the catalyst identity. So UB5 checks this value on `|s⟩`.

The instance-level statements assume positive height `1 ≤ n` (so `n ≥ 2`, since height `1` has no
valid instance): at height `0` a valid instance may join the roots by a double edge, which the
neighbor sets collapse.

## The layer-level identities

Each of the four facts is one scalar identity per column, because every vertex of a column meets
the same numbers of edges of the two adjacent layers (`extDown`, `extUp`, counting the dangling
edges), and the coefficients are constant on each layer. With `amp2 n 0 = amp3 n 0 = 1` (the
coefficient of `|s⟩`) and `amp2 n (2n+2) = amp3 n (2n+2) = σ / √W_{2n+2}` (the coefficient `σ`
of `|t⟩` per unit weight), membership in the span at a column says that the coefficients per unit
weight on its two layers agree, and orthogonality says that the weighted sum of the coefficients
on its edges vanishes (`amp2_even`, `amp2_odd`, `amp3_even`, `amp3_odd`). These hold for every
`n`; they are the abstract identity that the examples driver checks at heights `1` and `2`.

## Status

Milestone UB4, statements for review: the definitions are final and the theorems are `sorry`.
-/

namespace QuantumQueryProblems.WeldedTrees.Upper

open QuantumQueryProblems.WeldedTrees QuantumQueryComplexity Matrix

variable {n : ℕ}

/-! ### The layer coefficients -/

/-- **The weight `W_{2n+2}` of the exit's dangling edge `t′t`**: `1` for odd `n` and `4` for even
`n`, the value that makes `C_{2n+2} = 1` (`ratioC_two_mul_add_two`). -/
noncomputable def exitWeight (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 4

/-- **The weights `W_k` of Belovs's ratios** [Bel24, §5]: `W_0 = 1`, the weight of the entrance's
dangling edge `ss′`; `W_k = 2^{min(k, 2n+2−k)}` for `1 ≤ k ≤ 2n+1`, the number of edges of layer
`k` (`card_edgeLayer`); and `W_{2n+2} = exitWeight n`, the weight of `t′t`. Only `k ≤ 2n+2` is
used. -/
noncomputable def layerWeight (n k : ℕ) : ℝ :=
  if k = 0 then 1 else if k ≤ 2 * n + 1 then 2 ^ min k (2 * n + 2 - k) else exitWeight n

/-- **Belovs's ratios** `C_k = ∏_{i=1}^{k} (W_{i−1}/W_i)^{(−1)^i}` [Bel24, §5], by their recursion:
`C_0 = 1` and `C_{k+1} = C_k · (W_k / W_{k+1})^{(−1)^{k+1}}`. -/
noncomputable def ratioC (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ratioC n k * (layerWeight n k / layerWeight n (k + 1)) ^ ((-1 : ℤ) ^ (k + 1))

/-- **The table of `C_k`** (plan §3.2): `C_k` is `2, 1, 2, 1, …` for `1 ≤ k ≤ n + 1` (`2` at odd
`k`); beyond, `1/2, 1, 1/2, …` for odd `n` and `4, 2, 4, …` for even `n`, ending with
`C_{2n+1} = 1/2` or `2`. -/
theorem ratioC_eq (n : ℕ) {k : ℕ} (hk : k ≤ 2 * n + 1) :
    ratioC n k =
      if k = 0 then 1
      else if k ≤ n + 1 then (if k % 2 = 1 then 2 else 1)
      else if n % 2 = 1 then (if k % 2 = 1 then 1 / 2 else 1)
      else (if k % 2 = 1 then 2 else 4) := by
  sorry

/-- **`C_{2n+2} = 1`**: the exit weight `W_{2n+2} = exitWeight n` balances the ratios, as
[Bel24, Theorem 8] requires. -/
theorem ratioC_two_mul_add_two (n : ℕ) : ratioC n (2 * n + 2) = 1 := by
  sorry

/-- **The amplitude of `v₂` on layer `k`**, per unit weight: `(−1)^{⌊k/2⌋} √(C_k / W_k)`. For
`1 ≤ k ≤ 2n+1` this is the value of `v₂ = ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩` on each edge of layer `k`.
At `k = 0` it is `1`, the coefficient of `|s⟩` (weight `W₀ = 1`); at `k = 2n+2` it is
`(−1)^{n+1} / √W_{2n+2}`, the coefficient `(−1)^{n+1}` of `|t⟩` divided by `√W_{2n+2}`. -/
noncomputable def amp2 (n k : ℕ) : ℝ :=
  (-1) ^ (k / 2) * Real.sqrt (ratioC n k / layerWeight n k)

/-- **The amplitude of `v₃` on layer `k`**, per unit weight: `(−1)^{⌈k/2⌉} / √(C_k W_k)`. For
`1 ≤ k ≤ 2n+1` this is the value of `v₃ = ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩` on each edge of layer
`k`; at `k = 0` it is `1` and at `k = 2n+2` it is `(−1)^{n+1} / √W_{2n+2}`, as for `amp2`. -/
noncomputable def amp3 (n k : ℕ) : ℝ :=
  (-1) ^ ((k + 1) / 2) / Real.sqrt (ratioC n k * layerWeight n k)

/-- **Degree toward the previous column in the extended graph**: a vertex of column `c` has
`downDeg n c` edges in layer `c`, and the entrance (`c = 0`) has the dangling edge `ss′`. -/
def extDown (n c : ℕ) : ℕ := if c = 0 then 1 else downDeg n c

/-- **Degree toward the next column in the extended graph**: a vertex of column `c` has
`upDeg n c` edges in layer `c + 1`, and the exit (`c = 2n + 1`) has the dangling edge `t′t`. -/
def extUp (n c : ℕ) : ℕ := if c = 2 * n + 1 then 1 else upDeg n c

/-- **The weight of each edge of layer `k` in the extended graph**: `1`, except the exit's
dangling edge `t′t` (`k = 2n + 2`) with weight `exitWeight n`. (The entrance's `ss′`, `k = 0`, has
weight `W₀ = 1`.) This is the weight `w_e` of the star states, not the layer size `W_k`. -/
noncomputable def edgeWeight (n k : ℕ) : ℝ := if k = 2 * n + 2 then exitWeight n else 1

/-- **`|s⟩ + v₂` at a vertex of `A`** (even column `c`): its two layers carry the same amplitude
per unit weight, so `|s⟩ + v₂` is a multiple of `ψ_u` on the edges at `u`. -/
theorem amp2_even (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n) (he : c % 2 = 0) :
    amp2 n c = amp2 n (c + 1) := by
  sorry

/-- **`v₂ + (−1)^{n+1}|t⟩` at a vertex of `B`** (odd column `c`): the weighted sum of its
amplitudes on the edges at `u` vanishes, so it is orthogonal to `ψ_u`. -/
theorem amp2_odd (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n + 1) (ho : c % 2 = 1) :
    extDown n c * edgeWeight n c * amp2 n c +
      extUp n c * edgeWeight n (c + 1) * amp2 n (c + 1) = 0 := by
  sorry

/-- **`|s⟩ + v₃` at a vertex of `A`** (even column `c`): orthogonal to `ψ_u`. -/
theorem amp3_even (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n) (he : c % 2 = 0) :
    extDown n c * edgeWeight n c * amp3 n c +
      extUp n c * edgeWeight n (c + 1) * amp3 n (c + 1) = 0 := by
  sorry

/-- **`v₃ + (−1)^{n+1}|t⟩` at a vertex of `B`** (odd column `c`): a multiple of `ψ_u` on the
edges at `u`. -/
theorem amp3_odd (n : ℕ) {c : ℕ} (hc : c ≤ 2 * n + 1) (ho : c % 2 = 1) :
    amp3 n c = amp3 n (c + 1) := by
  sorry

/-! ### The extended graph on the walk register -/

/-- **The walk register** of [Bel24, §2.2]: a pair of optional labels. The edge `{u, w}` with
`u ∈ A` is `(some u, some w)`; the dangling edges are `(some 0, none)` and `(none, some e)`. -/
abbrev WalkReg (n : ℕ) : Type := Option (Label n) × Option (Label n)

/-- **Part `A`**: the labels in even columns. -/
def InA (col : Label n → Option ℕ) (u : Label n) : Prop := ∃ c ∈ col u, c % 2 = 0

/-- **Part `B`**: the labels in odd columns. -/
def InB (col : Label n → Option ℕ) (u : Label n) : Prop := ∃ c ∈ col u, c % 2 = 1

instance (col : Label n → Option ℕ) : DecidablePred (InA col) := fun u => by
  unfold InA; infer_instance

instance (col : Label n → Option ℕ) : DecidablePred (InB col) := fun u => by
  unfold InB; infer_instance

/-- **The layer of the edge `{u, w}`**: the larger of the two columns (an edge joins columns
`k − 1` and `k`). -/
def edgeLayer (col : Label n → Option ℕ) (u w : Label n) : ℕ :=
  max ((col u).getD 0) ((col w).getD 0)

/-- **The entrance's dangling edge** `|s⟩ = |ss′⟩ = |0, ⊥⟩`. -/
noncomputable def srcVec (n : ℕ) : WalkReg n → ℂ := qBasis (some 0, none)

/-- **The exit's dangling edge** `|t⟩ = |t′t⟩ = |⊥, e⟩`. -/
noncomputable def tgtVec (e : Label n) : WalkReg n → ℂ := qBasis (none, some e)

/-- **The star state** `ψ_u = ∑_{e∼u} √w_e |e⟩` of a label `u` [Bel24, (2)], for edges oriented
from `A` to `B`:
* for `u ∈ A`, `∑_{w ∈ nbrSet F u} |u, w⟩`, plus `|s⟩` (weight `W₀ = 1`) if `u = 0`;
* for `u ∈ B`, `∑_{w ∈ nbrSet F u} |w, u⟩`, plus `√W_{2n+2} |t⟩` if `u = e`;
* `0` for a label outside the columns. -/
noncomputable def starVec (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e u : Label n) : WalkReg n → ℂ :=
  if InA col u then
    (∑ w ∈ nbrSet F u, qBasis (some u, some w)) + if u = 0 then srcVec n else 0
  else if InB col u then
    (∑ w ∈ nbrSet F u, qBasis (some w, some u)) +
      if u = e then ((Real.sqrt (exitWeight n) : ℝ) : ℂ) • tgtVec e else 0
  else 0

/-- **The sum of the star projectors of the labels in `X`**, `∑_{u ∈ X} |ψ_u⟩⟨ψ_u| / ‖ψ_u‖²`
(a zero star contributes nothing). For `X = InA col` or `InB col` the stars have disjoint supports,
so this is the orthogonal projection onto their span. For a set meeting both parts it need not be
a projection: stars of the two parts share edges. -/
noncomputable def starProj (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) (X : Label n → Prop) [DecidablePred X] : Matrix (WalkReg n) (WalkReg n) ℂ :=
  ∑ u ∈ Finset.univ.filter X,
    ((qNormSq (starVec F col e u) : ℂ)⁻¹) • vecMulVec (starVec F col e u) (star (starVec F col e u))

/-- **`R_A`**, the reflection of `span{ψ_u : u ∈ A}`: `I − 2 P_A` [Bel24, Definition 4]. -/
noncomputable def reflA (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  1 - (2 : ℂ) • starProj F col e (InA col)

/-- **`R_B`**, the reflection of `span{ψ_u : u ∈ B}`: `I − 2 P_B`. -/
noncomputable def reflB (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  1 - (2 : ℂ) • starProj F col e (InB col)

/-- **One step of Belovs's walk**, `U = R_B R_A` [Bel24, Definition 4]. -/
noncomputable def walkU (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    (e : Label n) : Matrix (WalkReg n) (WalkReg n) ℂ :=
  reflB F col e * reflA F col e

/-! ### The reflections

These hold for every `F` and `col`: stars of distinct labels of one part have disjoint supports
(the first label for `A`, the second for `B`). -/

section Reflections

variable (F : Label n → Color → Label n) (col : Label n → Option ℕ) (e : Label n)

/-- `R_A` negates `span{ψ_u : u ∈ A}`. -/
theorem reflA_mulVec_of_mem_span {x : WalkReg n → ℂ}
    (hx : x ∈ Submodule.span ℂ (starVec F col e '' {u | InA col u})) :
    reflA F col e *ᵥ x = -x := by
  sorry

/-- `R_A` fixes the vectors orthogonal to every `ψ_u`, `u ∈ A`. -/
theorem reflA_mulVec_of_orthogonal {x : WalkReg n → ℂ}
    (hx : ∀ u, InA col u → qInner (starVec F col e u) x = 0) :
    reflA F col e *ᵥ x = x := by
  sorry

/-- `R_B` negates `span{ψ_u : u ∈ B}`. -/
theorem reflB_mulVec_of_mem_span {x : WalkReg n → ℂ}
    (hx : x ∈ Submodule.span ℂ (starVec F col e '' {u | InB col u})) :
    reflB F col e *ᵥ x = -x := by
  sorry

/-- `R_B` fixes the vectors orthogonal to every `ψ_u`, `u ∈ B`. -/
theorem reflB_mulVec_of_orthogonal {x : WalkReg n → ℂ}
    (hx : ∀ u, InB col u → qInner (starVec F col e u) x = 0) :
    reflB F col e *ᵥ x = x := by
  sorry

end Reflections

/-! ### The catalysts -/

/-- **The catalyst `v₂`** `= ∑_k (−1)^{⌊k/2⌋} √C_k |L_k⟩`: the value `amp2 n k` on each edge
`(some u, some w)` of layer `k` (`u ∈ A`, `w ∈ nbrSet F u`), and `0` elsewhere. -/
noncomputable def catalyst2 (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ
  | (some u, some w) => if InA col u ∧ w ∈ nbrSet F u then (amp2 n (edgeLayer col u w) : ℂ) else 0
  | _ => 0

/-- **The catalyst `v₃`** `= ∑_k (−1)^{⌈k/2⌉} (1/√C_k) |L_k⟩`: the value `amp3 n k` on each edge
of layer `k`, and `0` elsewhere. -/
noncomputable def catalyst3 (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ
  | (some u, some w) => if InA col u ∧ w ∈ nbrSet F u then (amp3 n (edgeLayer col u w) : ℂ) else 0
  | _ => 0

/-- **The catalyst** `v = (v₂ + v₃)/2` of [Bel24, (15)]. -/
noncomputable def catalyst (F : Label n → Color → Label n) (col : Label n → Option ℕ) :
    WalkReg n → ℂ :=
  (1 / 2 : ℂ) • (catalyst2 F col + catalyst3 F col)

/-- **The catalyst is private**: it vanishes on every register state with a `⊥`, in particular on
`|s⟩` and `|t⟩`. -/
theorem catalyst_eq_zero_of_none (F : Label n → Color → Label n) (col : Label n → Option ℕ)
    {a b : Option (Label n)} (h : a = none ∨ b = none) : catalyst F col (a, b) = 0 := by
  sorry

/-! ### Valid instances -/

section Instance

variable {F : Label n → Color → Label n} {e : Label n} {col : Label n → Option ℕ}

/-- **Layer sizes on the walk register**: for `1 ≤ k ≤ 2n + 1`, the edges `(u, w)` with `u ∈ A`,
`w ∈ nbrSet F u` in layer `k` number `W_k = layerWeight n k`. -/
theorem card_edgeLayer (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n + 1) :
    ((Finset.univ.filter fun p : Label n × Label n =>
      InA col p.1 ∧ p.2 ∈ nbrSet F p.1 ∧ edgeLayer col p.1 p.2 = k).card : ℝ) =
      layerWeight n k := by
  sorry

/-- **`|s⟩ + v₂ ∈ span{ψ_u : u ∈ A}`** [Bel24, proof of Theorem 8]. -/
theorem srcVec_add_catalyst2_mem_span (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    srcVec n + catalyst2 F col ∈ Submodule.span ℂ (starVec F col e '' {u | InA col u}) := by
  sorry

/-- **`v₂ + (−1)^{n+1} |t⟩ ⊥ span{ψ_u : u ∈ B}`** [Bel24, proof of Theorem 8]. -/
theorem catalyst2_add_tgtVec_orthogonal (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : InB col u) :
    qInner (starVec F col e u) (catalyst2 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e) = 0 := by
  sorry

/-- **`|s⟩ + v₃ ⊥ span{ψ_u : u ∈ A}`** [Bel24, proof of Theorem 8]. -/
theorem srcVec_add_catalyst3_orthogonal (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) {u : Label n} (hu : InA col u) :
    qInner (starVec F col e u) (srcVec n + catalyst3 F col) = 0 := by
  sorry

/-- **`v₃ + (−1)^{n+1} |t⟩ ∈ span{ψ_u : u ∈ B}`** [Bel24, proof of Theorem 8]. -/
theorem catalyst3_add_tgtVec_mem_span (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    catalyst3 F col + ((-1 : ℂ) ^ (n + 1)) • tgtVec e ∈
      Submodule.span ℂ (starVec F col e '' {u | InB col u}) := by
  sorry

/-- **Belovs's transduction** [Bel24, Theorem 8, (15)]: `−U (|s⟩ + v) = (−1)^{n+1} |t⟩ + v`
exactly, for the walk `U = R_B R_A` of the extended graph of a valid instance of positive height. -/
theorem neg_walkU_mulVec_srcVec_add_catalyst (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    (-walkU F col e) *ᵥ (srcVec n + catalyst F col) =
      ((-1 : ℂ) ^ (n + 1)) • tgtVec e + catalyst F col := by
  sorry

/-- **The catalyst norm, exactly**: `‖v‖² = (1/4) ∑_{k=1}^{2n+1} W_k (amp2 n k + amp3 n k)²`
(layer `k` has `W_k` edges, each with the value `(amp2 n k + amp3 n k)/2`). -/
theorem qNormSq_catalyst (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qNormSq (catalyst F col) =
      (1 / 4) * ∑ k ∈ Finset.Icc 1 (2 * n + 1), layerWeight n k * (amp2 n k + amp3 n k) ^ 2 := by
  sorry

/-- **The catalyst norm bound** `‖v‖² ≤ 5(n + 1)`: `‖v‖² ≤ (‖v₂‖² + ‖v₃‖²)/2 =
(1/2) ∑_k (C_k + 1/C_k) ≤ (17/8)(2n + 1)`, since `C_k ∈ {1/2, 1, 2}` or `{1, 2, 4}`. -/
theorem qNormSq_catalyst_le (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qNormSq (catalyst F col) ≤ 5 * (n + 1) := by
  sorry

/-- **The sign of the walk**: `⟨s|U|s⟩ = 1/3`. `R_A` maps `|s⟩` to `|s⟩ − (2/3) ψ_0` (the
entrance has two neighbors and the dangling edge), and `R_B` fixes `|s⟩`. -/
theorem qInner_srcVec_walkU_srcVec (hn : 1 ≤ n) (hinv : ∀ l α, F (F l α) α = l)
    (hcol : IsColumnFn n F 0 e col) :
    qInner (srcVec n) (walkU F col e *ᵥ srcVec n) = 1 / 3 := by
  sorry

end Instance

end QuantumQueryProblems.WeldedTrees.Upper
