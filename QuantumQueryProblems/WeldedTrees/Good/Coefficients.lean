import QuantumQueryProblems.WeldedTrees.Good.Space

/-!
# Coefficient geometry of the good space (WT4)

[WT26, Lemmas 4.3–4.5] with explicit constants, for the conditional reference distribution
`μ = condDist ℓ H B F` of a forest `H` on `m` abstract vertices, an admissible boundary set `B`
(`V_bd ⊆ B ⊆ (V_mid ∪ V_bd) ∖ V_weld`) and a boundary pattern `F`, under the assumption (56)
`4 m |B| / N ≤ 1/2`, i.e. `8 m |B| ≤ 2^n` (`N = 2^n`). The parameter range is that of the
endpoints: `16 ≤ n`, `2 ≤ ℓ ≤ n − 4`.

Since `|V_bd| = 9 · 2^{n − ℓ − 1}` in this range, (56) needs `36 m ≤ 2^ℓ`: it is the smallness
condition `m ε_ℓ = O(1)` of (49), so these lemmas say something only for `ℓ` large compared with
`log m` (e.g. `n = 25`, `ℓ = 12` allows `m ≤ 24 = 2(6 + 6)`, the record budget of one query; for
`ℓ = 2` they are vacuous). The later milestones discharge (56) and the lifting condition at
`m ≤ 2(6q + 6)`, also for enlarged boundaries.

**Lemma 4.3** (free-vertex estimates). Fix the fixed data `W^fix_u` of a vertex `u` (as that of a
reference assignment `ϕ₀`) and the assignment outside the component of `u` (`FixedEv`; by
independence of the components this is the paper's conditioning on `W^fix_u` alone), and suppose
that the boundary vertices of the component lie in `C^tree_u`. Conditionally:
* `lemma_4_3_point`: a free vertex `a` (in the component, outside `S^fix_u`) is at a given point
  with probability at most `8/N`;
* `lemma_4_3_coin_one`: a free vertex coincides with a vertex that is fixed or lies in another
  connected component of `H ∖ C^tree_u` with probability at most `8/N`;
* `lemma_4_3_coin`: two distinct vertices of the component, not both fixed, coincide with
  probability at most `32 (n + 1)/N`.
Proof route ([WT26]): given the fixed data, each component of `H ∖ C^tree_u` hangs from its fixed
weld endpoint; its vertices are placed by the kernel `κ` from there, conditioned on the event `E`
that all of them are placed and avoid `B`. The first step from a weld leaf is uniform on a class
of size at least `N/4`, and `∑_x κ_β(x, y) ≤ 1` keeps point probabilities at most `4/N`. A
placement can fail only after a visit to `V_bd ⊆ B`, so (56) gives `Pr[E] ≥ 1/2`, which at most
doubles the bounds. For a coincidence, condition on the nearest common ancestor `d`: the
coincidence probability is at most `1/|E_c|` for the class `c` of the first edge towards `a`, and
there are `2ℓ + 2` classes of each color, each with at most `2|E_c|` endpoints.

**Lemma 4.4** (orthogonal decomposition across welds). For a component rooted at `a` with no
boundary vertex, every coefficient function `f ∈ S_{i,∅}` decomposes as `f = ∑_{v ∈ U_i} f_v`
(`IsWeldDecomp`): `f_v` depends only on `W^fix_v` (and the outside of the component), vanishes for
`v ≠ a` unless the edge `(par(v), v)` is a weld, and has conditional mean zero given the
assignment outside the strict descendants of `v` ([WT26, (57)]; this implies
`E[f_v | X_{par(v)}, X_v] = 0`). The decomposition exists (`lemma_4_4`), and keeps the coefficient
spaces of the other components; its terms are pairwise orthogonal, also after multiplication by
any function of `W^fix_a` and the outside (`weldDecomp_orthogonal`); and it is unique on the
support of `μ` (`weldDecomp_unique`). Values are vectors (`ℂ^X`).

**Lemma 4.5** (bounded lifting). For `ξ ∈ S` orthogonal to `ker(Π^{inj}|_S)`,
`‖(1 − Π^{inj}) ξ‖² ≤ 32 (n + 1) m³/N ‖ξ‖²` (`lemma_4_5`; summing the coincidence bounds (59)
`O((n + 1) m_i / N)` and (60) `O(1/N)` over the pairs by (58)). If `64 (n + 1) m³ ≤ N`, every
`η ∈ Π^{inj} S` has a unique preimage `ξ ∈ S ∩ ker(Π^{inj}|_S)^⊥`, and `‖ξ‖² ≤ 2 ‖η‖²`
(`lemma_4_5_lift`). These hold for every element of the coefficient space, not only for
generators, and for every algorithm register `X`.
-/

noncomputable section

namespace QuantumQueryProblems.WeldedTrees.Good

open QuantumQueryComplexity QuantumOracle PermOracle Compressed
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {n ℓ m : ℕ} {X : Type} [Fintype X]

/-! ### Lemma 4.3 -/

/-- The conditioning event of Lemma 4.3: the fixed data of `u` and the assignment outside the
component of `u` are those of `ϕ₀`. -/
def FixedEv (H : AbsForest n m) (ϕ₀ : Fin m → Pt n) (u : Fin m) (ϕ : Fin m → Pt n) : Prop :=
  fixedData H ϕ u = fixedData H ϕ₀ u ∧ ∀ v ∉ H.comp u, ϕ v = ϕ₀ v

/-- **[WT26, Lemma 4.3], point bound**: given the fixed data of `u` (with the boundary vertices of
its component in `C^tree_u`) and the outside of its component, a free vertex is at a given point
with probability at most `8/N`. -/
theorem lemma_4_3_point (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a : Fin m}
    (ha : a ∈ H.comp u) (ha' : a ∉ fixSet H ϕ₀ u) (x : Pt n) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) ≤
      8 / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  sorry

/-- **[WT26, Lemma 4.3], coincidence with a fixed or independent vertex**: a free vertex `a`
coincides with a vertex `b` that is fixed or lies in another connected component of
`H ∖ C^tree_u` with probability at most `8/N`. -/
theorem lemma_4_3_coin_one (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a b : Fin m}
    (ha : a ∈ H.comp u) (ha' : a ∉ fixSet H ϕ₀ u)
    (hb : b ∈ fixSet H ϕ₀ u ∨ ¬ (freeGraph H ϕ₀ u).Reachable a b) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = ϕ b then condDist ℓ H B F ϕ else 0) ≤
      8 / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  sorry

/-- **[WT26, Lemma 4.3], coincidence bound**: two distinct vertices of the component of `u`, not
both fixed, coincide with probability at most `32 (n + 1)/N`. -/
theorem lemma_4_3_coin (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a b : Fin m}
    (ha : a ∈ H.comp u) (hb : b ∈ H.comp u) (hab : a ≠ b)
    (hfree : a ∉ fixSet H ϕ₀ u ∨ b ∉ fixSet H ϕ₀ u) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = ϕ b then condDist ℓ H B F ϕ else 0) ≤
      32 * (n + 1) / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  sorry

/-! ### Lemma 4.4 -/

/-- **A decomposition of [WT26, Lemma 4.4]** of `f` in the component rooted at `a`:
`f = ∑_{v ∈ U_i} f_v` on the support of `μ`; `f_v` depends only on `W^fix_v` and the outside of
the component; for `v ≠ a`, `f_v` vanishes unless `(par(v), v)` is a weld, and has conditional mean
zero given the assignment outside the strict descendants of `v` ([WT26, (57)]). -/
def IsWeldDecomp (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X)
    (fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X) : Prop :=
  (∀ ϕ, 0 < condDist ℓ H B F ϕ → f ϕ = ∑ v ∈ H.comp a, fv v ϕ) ∧
    (∀ v ∈ H.comp a, FixedFun H a v (fv v)) ∧
    (∀ v ∈ H.comp a, v ≠ a → ∀ ϕ, fv v ϕ ≠ 0 → CrossesWeld H ϕ a v) ∧
    (∀ v ∈ H.comp a, v ≠ a → ∀ ϕ₀ : Fin m → Pt n,
      ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a v \ {v}, ϕ w = ϕ₀ w),
        ((condDist ℓ H B F ϕ : ℝ) : ℂ) • fv v ϕ = 0)

/-- **[WT26, Lemma 4.4], existence**: if the component of `a` has no boundary vertex, every
`f ∈ S_{i,∅}` has a decomposition across the welds; its terms stay in the coefficient spaces of
the other components. -/
theorem lemma_4_4 (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (hF : Disjoint F (H.comp a)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F a X) :
    ∃ fv, IsWeldDecomp ℓ H B F a f fv ∧
      ∀ c, f ∈ compCoef H F c X → ∀ v ∈ H.comp a, fv v ∈ compCoef H F c X := by
  sorry

/-- **[WT26, Lemma 4.4], orthogonality**: the terms of a decomposition are pairwise orthogonal,
and remain so after multiplication by any function of `W^fix_a` and the outside of the
component. -/
theorem weldDecomp_orthogonal {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    {v w : Fin m} (hv : v ∈ H.comp a) (hw : w ∈ H.comp a) (hvw : v ≠ w)
    (ψ : FixedData n m → (Fin m → Option (Pt n)) → ℂ) :
    ∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ψ (fixedData H ϕ a) (outside H a ϕ) *
      ⟪fv v ϕ, fv w ϕ⟫_ℂ = 0 := by
  sorry

/-- **[WT26, Lemma 4.4], uniqueness** on the support of `μ`. -/
theorem weldDecomp_unique {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv gv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    (h' : IsWeldDecomp ℓ H B F a f gv) {v : Fin m} (hv : v ∈ H.comp a) (ϕ : Fin m → Pt n)
    (hϕ : 0 < condDist ℓ H B F ϕ) : fv v ϕ = gv v ϕ := by
  sorry

/-! ### Lemma 4.5 -/

/-- **[WT26, Lemma 4.5], injectivity bound**: for `ξ` in the coefficient space and orthogonal to
`ker(Π^{inj}|_S)`, `‖(1 − Π^{inj}) ξ‖² ≤ 32 (n + 1) m³/N ‖ξ‖²`. -/
theorem lemma_4_5 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ coefSub ℓ H B F X)
    (hξ' : ξ ∈ (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ) :
    ‖ξ - injProj n m X ξ‖ ^ 2 ≤ 32 * (n + 1) * m ^ 3 / 2 ^ n * ‖ξ‖ ^ 2 := by
  sorry

/-- **[WT26, Lemma 4.5], bounded lifting**: if `64 (n + 1) m³ ≤ N`, every `η ∈ Π^{inj} S` has a
unique preimage `ξ ∈ S ∩ ker(Π^{inj}|_S)^⊥`, and `‖ξ‖² ≤ 2 ‖η‖²`. -/
theorem lemma_4_5_lift (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    (hm' : 64 * (n + 1) * m ^ 3 ≤ 2 ^ n) (F : Finset (Fin m))
    {η : EuclideanSpace ℂ ((Fin m → Pt n) × X)}
    (hη : η ∈ (coefSub ℓ H B F X).map (injProj n m X).toLinearMap) :
    ∃ ξ ∈ coefSub ℓ H B F X ⊓ (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ,
      injProj n m X ξ = η ∧ ‖ξ‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 ∧
      ∀ ξ' ∈ coefSub ℓ H B F X ⊓ (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ,
        injProj n m X ξ' = η → ξ' = ξ := by
  sorry

end QuantumQueryProblems.WeldedTrees.Good
