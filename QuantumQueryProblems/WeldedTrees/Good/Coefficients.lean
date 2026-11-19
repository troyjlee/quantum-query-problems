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
`‖(1 − Π^{inj}) ξ‖² ≤ 32 (n + 1) m³/N ‖ξ‖²` (`lemma_4_5`). The paper sums its coincidence bounds
(59) `O((n + 1) m_i / N)` and (60) `O(1/N)` over the pairs by (58). The Lean proof uses weaker
per-pair factors, which suffice for the stated bound: `32 (n + 1) m / N` for a pair in one
component (the total size `m` in place of `m_i`) and `32 m / N` for a pair across components, so
each of the at most `m²` ordered pairs costs at most `32 (n + 1) m / N`. If `64 (n + 1) m³ ≤ N`,
every `η ∈ Π^{inj} S` has a unique preimage `ξ ∈ S ∩ ker(Π^{inj}|_S)^⊥`, and `‖ξ‖² ≤ 2 ‖η‖²`
(`lemma_4_5_lift`). These hold for every element of the coefficient space, not only for
generators, and for every algorithm register `X`.

**Formalization notes.** Lemma 4.3: under `FixedEv` the conditioned sums are a nonnegative multiple
of the masses of a kernel process on a rooted forest (the free vertices, each with its parent
towards `u`, fixed parents in `V_weld`); total mass, point masses (`4/N`), survival
(`≥ 1 − 4 m |B| / N ≥ 1/2`) and coincidences are bounded for that abstract process by removing free
leaves. Lemma 4.4: a coefficient function is split into functions of single fixed data by a linear
right inverse of `(h_u) ↦ ∑_u h_u(W_u)` acting only on the component (so the other components'
coefficient spaces are kept), then split by the vertex of the tree component closest to the root
and corrected by fiber averages with subtree weights, by induction on the depth. Lemma 4.5: a
pair in one component costs at most `32 (n + 1) m / N` (Cauchy–Schwarz over at most `m` orthogonal
terms of the Lemma 4.4 decomposition, `l45_pair_same`); a pair across components costs at most
`32 m / N` (`l45_pair_diff`: the part where `a` is fixed is split by the value of `ϕ a` and
decomposed in the component of `b`).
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

/-- **`FixedEv` is agreement on the fixed set and outside the component.** -/
theorem fixedEv_iff {H : AbsForest n m} {ϕ₀ ϕ : Fin m → Pt n} {u : Fin m} :
    FixedEv H ϕ₀ u ϕ ↔ (∀ v ∈ fixSet H ϕ₀ u, ϕ v = ϕ₀ v) ∧ ∀ v ∉ H.comp u, ϕ v = ϕ₀ v := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun v hv => ?_, h2⟩,
    fun ⟨h1, h2⟩ => ⟨fixedData_eq_of_eqOn_fixSet h1, h2⟩⟩
  have h := congrFun (congrArg Prod.snd h1) v
  by_cases hv' : v ∈ fixSet H ϕ u
  · simpa [fixedData, hv, hv'] using h
  · simp [fixedData, hv, hv'] at h

/-! #### A kernel process on a rooted forest (abstract framework for Lemma 4.3) -/

/-- `if` congruence in the condition, for arbitrary decidability instances. -/
private theorem l43_ite_congr {α : Type} {b c : Prop} {_ : Decidable b} {_ : Decidable c}
    {x y : α} (h : b ↔ c) : (if b then x else y) = if c then x else y := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left (h.1 hb)]
  · rw [ite_eq_right hb, ite_eq_right fun hc => hb (h.2 hc)]

/-- The process weight `∏_{s ∈ R} k_s(ϕ(par s), ϕ(s))`. -/
private def l43Wt {V P : Type}
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ : V → P) : ℝ :=
  ∏ s ∈ R, k s (ϕ (par s)) (ϕ s)

private theorem l43_wt_nonneg {V P : Type}
    {par : V → V} {k : V → P → P → ℝ} (hk0 : ∀ s x y, 0 ≤ k s x y)
    (R : Finset V) (ϕ : V → P) : 0 ≤ l43Wt par k R ϕ :=
  Finset.prod_nonneg fun s _ => hk0 s _ _

private theorem l43_par_ne {V : Type}
    {par : V → V} {dep : V → ℕ} {R : Finset V}
    (hdep : ∀ s ∈ R, dep (par s) < dep s) {r : V} (hr : r ∈ R) : par r ≠ r := by
  intro h
  have := hdep r hr
  rw [h] at this
  exact lt_irrefl _ this

private theorem l43_exists_leaf {V : Type}
    {par : V → V} {dep : V → ℕ} {R : Finset V}
    (hdep : ∀ s ∈ R, dep (par s) < dep s) (hR : R.Nonempty) : ∃ r ∈ R, ∀ s ∈ R, par s ≠ r := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image R dep hR
  refine ⟨r, hr, fun s hs hsr => ?_⟩
  have := hdep s hs
  rw [hsr] at this
  exact absurd (hmax s hs) (not_le.2 this)

/-- **Induction by removing a free leaf.** -/
private theorem l43_induction {V : Type}
    [DecidableEq V] (par : V → V) (dep : V → ℕ) (p : Finset V → Prop)
    (h0 : p ∅)
    (hstep : ∀ R : Finset V, ∀ r ∈ R, (∀ s ∈ R, par s ≠ r) →
      (∀ s ∈ R, dep (par s) < dep s) → p (R.erase r) → p R) :
    ∀ R : Finset V, (∀ s ∈ R, dep (par s) < dep s) → p R := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hdep
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exact h0
    · obtain ⟨r, hr, hleaf⟩ := l43_exists_leaf hdep hR
      exact hstep R r hr hleaf hdep (ih _ (Finset.erase_ssubset hr)
        fun s hs => hdep s (Finset.mem_of_mem_erase hs))

/-- `c` is reached from `s` by parent steps from free vertices (`c` is an ancestor-or-self of
`s` along the free chain of `s`). -/
private def l43Anc {V : Type}
    (par : V → V) (R : Finset V) (c s : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ R ∧ par x = y) s c

private theorem l43_anc_refl {V : Type}
    (par : V → V) (R : Finset V) (s : V) : l43Anc par R s s :=
  Relation.ReflTransGen.refl

private theorem l43_anc_of_par {V : Type}
    {par : V → V} {R : Finset V} {c s : V} (hs : s ∈ R)
    (h : l43Anc par R c (par s)) : l43Anc par R c s :=
  Relation.ReflTransGen.head ⟨hs, rfl⟩ h

private theorem l43_anc_par {V : Type}
    {par : V → V} {R : Finset V} {c s : V} (h : l43Anc par R c s)
    (hc : c ∈ R) : l43Anc par R (par c) s :=
  Relation.ReflTransGen.tail h ⟨hc, rfl⟩

private theorem l43_anc_cases {V : Type}
    {par : V → V} {R : Finset V} {c s : V} (h : l43Anc par R c s)
    (hcs : c ≠ s) : s ∈ R ∧ l43Anc par R c (par s) := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨d, ⟨hs, rfl⟩, h'⟩
  · exact absurd h.symm hcs
  · exact ⟨hs, h'⟩

private theorem l43_anc_dep_le {V : Type}
    {par : V → V} {dep : V → ℕ} {R : Finset V}
    (hdep : ∀ s ∈ R, dep (par s) < dep s) {c s : V} (h : l43Anc par R c s) : dep c ≤ dep s := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨hb, rfl⟩ := hbc
    exact (hdep _ hb).le.trans ih

private theorem l43_anc_dep_lt {V : Type}
    {par : V → V} {dep : V → ℕ} {R : Finset V}
    (hdep : ∀ s ∈ R, dep (par s) < dep s) {c s : V} (h : l43Anc par R c s) (hcs : c ≠ s) :
    dep c < dep s := by
  obtain ⟨hs, h'⟩ := l43_anc_cases h hcs
  exact (l43_anc_dep_le hdep h').trans_lt (hdep s hs)

/-- Every free vertex has a free ancestor-or-self whose parent is fixed. -/
private theorem l43_exists_top {V : Type}
    {par : V → V} {dep : V → ℕ} {R : Finset V}
    (hdep : ∀ s ∈ R, dep (par s) < dep s) {a : V} (ha : a ∈ R) :
    ∃ a₁ ∈ R, l43Anc par R a₁ a ∧ par a₁ ∉ R := by
  obtain ⟨a₁, ha₁, hmin⟩ := Finset.exists_min_image (R.filter fun c => l43Anc par R c a) dep
    ⟨a, Finset.mem_filter.2 ⟨ha, l43_anc_refl par R a⟩⟩
  rw [Finset.mem_filter] at ha₁
  refine ⟨a₁, ha₁.1, ha₁.2, fun hp => ?_⟩
  have := hmin (par a₁) (Finset.mem_filter.2 ⟨hp, l43_anc_par ha₁.2 ha₁.1⟩)
  exact absurd (hdep a₁ ha₁.1) (not_lt.2 this)

/-- Assignments that agree with `ϕ₀` off the free set `R`. -/
private def l43Ext {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (R : Finset V) (ϕ₀ : V → P) : Finset (V → P) :=
  Finset.univ.filter fun ϕ => ∀ v ∉ R, ϕ v = ϕ₀ v

/-- The (unnormalized) expectation of `g` under the process with free set `R`. -/
private def l43E {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ₀ : V → P)
    (g : (V → P) → ℝ) : ℝ :=
  ∑ ϕ ∈ l43Ext R ϕ₀, l43Wt par k R ϕ * g ϕ

private theorem l43_mem_ext {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {R : Finset V} {ϕ₀ ϕ : V → P} :
    ϕ ∈ l43Ext R ϕ₀ ↔ ∀ v ∉ R, ϕ v = ϕ₀ v := by
  simp [l43Ext]

/-- Fubini for the extension sets: first the values off `D`, then those on `D`. -/
private theorem l43_sum_ext_split {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {R D : Finset V} (hD : D ⊆ R) (ϕ₀ : V → P)
    (F : (V → P) → ℝ) :
    ∑ ψ ∈ l43Ext R ϕ₀, F ψ = ∑ ϕ ∈ l43Ext (R \ D) ϕ₀, ∑ ψ ∈ l43Ext D ϕ, F ψ := by
  rw [Finset.sum_comm' (t' := l43Ext R ϕ₀)
    (s' := fun ψ => {fun v => if v ∈ D then ϕ₀ v else ψ v})]
  · simp only [Finset.sum_singleton]
  · intro ϕ ψ
    simp only [l43_mem_ext, Finset.mem_singleton, Finset.mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun v => ?_, fun v hv => ?_⟩
      · by_cases hv : v ∈ D
        · rw [ite_eq_left hv]; exact h1 v fun _ => hv
        · rw [ite_eq_right hv]; exact (h2 v hv).symm
      · have hvD : v ∉ D := fun h => hv (hD h)
        rw [h2 v hvD]; exact h1 v fun hR => (hv hR).elim
    · rintro ⟨rfl, h2⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · by_cases hvD : v ∈ D
        · simp only [ite_eq_left hvD]
        · simp only [ite_eq_right hvD]
          exact h2 v fun hR => hvD (hv hR)
      · simp only [ite_eq_right hv]

private theorem l43_wt_split {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {R D : Finset V} (hD : D ⊆ R)
    (hdown : ∀ s ∈ R \ D, par s ∉ D) {ϕ ψ : V → P} (hψ : ψ ∈ l43Ext D ϕ) :
    l43Wt par k R ψ = l43Wt par k (R \ D) ϕ * l43Wt par k D ψ := by
  rw [l43_mem_ext] at hψ
  unfold l43Wt
  rw [← Finset.prod_sdiff hD]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [hψ s (Finset.mem_sdiff.1 hs).2, hψ (par s) (hdown s hs)]

/-- **Splitting the process** along a set `D ⊆ R` closed under children. -/
private theorem l43_E_split {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {R D : Finset V} (hD : D ⊆ R)
    (hdown : ∀ s ∈ R \ D, par s ∉ D) (ϕ₀ : V → P) (g : (V → P) → ℝ) :
    l43E par k R ϕ₀ g = l43E par k (R \ D) ϕ₀ (fun ϕ => l43E par k D ϕ g) := by
  unfold l43E
  rw [l43_sum_ext_split hD]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [l43_wt_split hD hdown hψ, mul_assoc]

/-- The process with a single free vertex. -/
private theorem l43_E_single {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {r : V} (hr : par r ≠ r)
    (ϕ : V → P) (g : (V → P) → ℝ) :
    l43E par k {r} ϕ g = ∑ y, k r (ϕ (par r)) y * g (Function.update ϕ r y) := by
  unfold l43E
  refine Finset.sum_nbij' (fun ψ => ψ r) (fun y => Function.update ϕ r y) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y _
    rw [l43_mem_ext]
    intro v hv
    rw [Function.update_of_ne (by simpa using hv)]
  · intro ψ hψ
    rw [l43_mem_ext] at hψ
    funext v
    by_cases hv : v = r
    · subst hv; simp
    · rw [Function.update_of_ne hv, hψ v (by simpa using hv)]
  · intro y _; simp
  · intro ψ hψ
    rw [l43_mem_ext] at hψ
    have hψ' : Function.update ϕ r (ψ r) = ψ := by
      funext v
      by_cases hv : v = r
      · subst hv; simp
      · rw [Function.update_of_ne hv, hψ v (by simpa using hv)]
    simp only [l43Wt, Finset.prod_singleton]
    rw [hψ (par r) (by simpa using hr), hψ']

private theorem l43_E_mono {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} (hk0 : ∀ s x y, 0 ≤ k s x y)
    {R : Finset V} {ϕ₀ : V → P} {g g' : (V → P) → ℝ} (h : ∀ ϕ ∈ l43Ext R ϕ₀, g ϕ ≤ g' ϕ) :
    l43E par k R ϕ₀ g ≤ l43E par k R ϕ₀ g' :=
  Finset.sum_le_sum fun ϕ hϕ => mul_le_mul_of_nonneg_left (h ϕ hϕ) (l43_wt_nonneg hk0 R ϕ)

/-- Monotonicity, using only the assignments of positive weight. -/
private theorem l43_E_mono' {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {R : Finset V} {ϕ₀ : V → P}
    {g g' : (V → P) → ℝ} (hk0 : ∀ s x y, 0 ≤ k s x y)
    (h : ∀ ϕ ∈ l43Ext R ϕ₀, l43Wt par k R ϕ ≠ 0 → g ϕ ≤ g' ϕ) :
    l43E par k R ϕ₀ g ≤ l43E par k R ϕ₀ g' := by
  refine Finset.sum_le_sum fun ϕ hϕ => ?_
  by_cases hw : l43Wt par k R ϕ = 0
  · rw [hw, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h ϕ hϕ hw) (l43_wt_nonneg hk0 R ϕ)

private theorem l43_E_congr {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {R : Finset V} {ϕ₀ : V → P}
    {g g' : (V → P) → ℝ} (h : ∀ ϕ ∈ l43Ext R ϕ₀, g ϕ = g' ϕ) :
    l43E par k R ϕ₀ g = l43E par k R ϕ₀ g' :=
  Finset.sum_congr rfl fun ϕ hϕ => by rw [h ϕ hϕ]

private theorem l43_E_mul_const {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ₀ : V → P)
    (g : (V → P) → ℝ) (c : ℝ) :
    l43E par k R ϕ₀ (fun ϕ => g ϕ * c) = l43E par k R ϕ₀ g * c := by
  unfold l43E
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ϕ _ => (mul_assoc _ _ _).symm

private theorem l43_E_sum {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ₀ : V → P)
    {ι : Type} (s : Finset ι) (g : ι → (V → P) → ℝ) :
    l43E par k R ϕ₀ (fun ϕ => ∑ i ∈ s, g i ϕ) = ∑ i ∈ s, l43E par k R ϕ₀ (g i) := by
  unfold l43E
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem l43_E_sub {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ₀ : V → P)
    (g g' : (V → P) → ℝ) :
    l43E par k R ϕ₀ (fun ϕ => g ϕ - g' ϕ) = l43E par k R ϕ₀ g - l43E par k R ϕ₀ g' := by
  unfold l43E
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ϕ _ => mul_sub _ _ _

/-- A function of the value at one vertex, decomposed by that value. -/
private theorem l43_E_eval {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (R : Finset V) (ϕ₀ : V → P)
    (v : V) (h : P → ℝ) :
    l43E par k R ϕ₀ (fun ϕ => h (ϕ v)) =
      ∑ x, l43E par k R ϕ₀ (fun ϕ => if ϕ v = x then 1 else 0) * h x := by
  simp_rw [← l43_E_mul_const]
  rw [← l43_E_sum]
  refine l43_E_congr fun ϕ _ => ?_
  simp

/-- A function of the value at a fixed vertex. -/
private theorem l43_E_fixed {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) {R : Finset V} (ϕ₀ : V → P)
    {v : V} (hv : v ∉ R) (h : P → ℝ) :
    l43E par k R ϕ₀ (fun ϕ => h (ϕ v)) = l43E par k R ϕ₀ (fun _ => 1) * h (ϕ₀ v) := by
  rw [← l43_E_mul_const]
  refine l43_E_congr fun ϕ hϕ => ?_
  rw [(l43_mem_ext.1 hϕ) v hv, one_mul]

private theorem l43_E_empty {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    (par : V → V) (k : V → P → P → ℝ) (ϕ₀ : V → P)
    (g : (V → P) → ℝ) : l43E par k ∅ ϕ₀ g = g ϕ₀ := by
  have : l43Ext (∅ : Finset V) ϕ₀ = {ϕ₀} := by
    ext ϕ
    simp only [l43_mem_ext, Finset.notMem_empty, not_false_eq_true, forall_const,
      Finset.mem_singleton]
    exact ⟨funext, fun h v => h ▸ rfl⟩
  simp [l43E, this, l43Wt]

/-- Summing out a free leaf. -/
private theorem l43_E_leaf {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {k : V → P → P → ℝ} {R : Finset V} {r : V}
    (hr : r ∈ R) (hleaf : ∀ s ∈ R, par s ≠ r) (hpr : par r ≠ r) (ϕ₀ : V → P)
    (g : (V → P) → ℝ) :
    l43E par k R ϕ₀ g = l43E par k (R.erase r) ϕ₀
      (fun ϕ => ∑ y, k r (ϕ (par r)) y * g (Function.update ϕ r y)) := by
  rw [l43_E_split (D := {r}) (Finset.singleton_subset_iff.2 hr), Finset.sdiff_singleton_eq_erase]
  · exact l43_E_congr fun ϕ _ => l43_E_single hpr ϕ g
  · intro s hs
    rw [Finset.mem_singleton]
    exact hleaf s (Finset.mem_sdiff.1 hs).1

/-- **Total mass** of a substochastic process is at most one. -/
private theorem l43_mass_le_one {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1) :
    ∀ R : Finset V, (∀ s ∈ R, dep (par s) < dep s) → ∀ ϕ₀ : V → P,
      l43E par k R ϕ₀ (fun _ => 1) ≤ 1 := by
  refine l43_induction par dep _ ?_ ?_
  · intro ϕ₀
    rw [l43_E_empty]
  · intro R r hr hleaf hdep ih ϕ₀
    rw [l43_E_leaf hr hleaf (l43_par_ne hdep hr)]
    refine le_trans (l43_E_mono hk0 fun ϕ _ => ?_) (ih ϕ₀)
    simpa using hrow r (ϕ (par r))

/-- **Point bound**: if every first step from a fixed parent has kernel values at most `δ`, so
does every point probability (columns sums are at most one). -/
private theorem l43_point {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1)
    (hcol : ∀ s y, ∑ x, k s x y ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ R : Finset V, (∀ s ∈ R, dep (par s) < dep s) → ∀ ϕ₀ : V → P,
      (∀ s ∈ R, par s ∉ R → ∀ y, k s (ϕ₀ (par s)) y ≤ δ) →
      ∀ a ∈ R, ∀ z, l43E par k R ϕ₀ (fun ϕ => if ϕ a = z then 1 else 0) ≤ δ := by
  refine l43_induction par dep _ ?_ ?_
  · intro ϕ₀ _ a ha
    simp at ha
  · intro R r hr hleaf hdep ih ϕ₀ hfirst a ha z
    have hpr := l43_par_ne hdep hr
    have hdep' : ∀ s ∈ R.erase r, dep (par s) < dep s :=
      fun s hs => hdep s (Finset.mem_of_mem_erase hs)
    have hfirst' : ∀ s ∈ R.erase r, par s ∉ R.erase r → ∀ y, k s (ϕ₀ (par s)) y ≤ δ := by
      intro s hs hps y
      have hsR := Finset.mem_of_mem_erase hs
      exact hfirst s hsR (fun h => hps (Finset.mem_erase.2 ⟨hleaf s hsR, h⟩)) y
    rw [l43_E_leaf hr hleaf hpr]
    by_cases har : a = r
    · subst har
      have h1 : ∀ ϕ : V → P, ∑ y, k a (ϕ (par a)) y *
          (if Function.update ϕ a y a = z then 1 else 0) = k a (ϕ (par a)) z := by
        intro ϕ
        simp
      simp_rw [h1]
      by_cases hpR : par a ∈ R
      · have hpR' : par a ∈ R.erase a := Finset.mem_erase.2 ⟨hpr, hpR⟩
        rw [l43_E_eval par k (R.erase a) ϕ₀ (par a) (fun x => k a x z)]
        calc ∑ x, l43E par k (R.erase a) ϕ₀ (fun ϕ => if ϕ (par a) = x then 1 else 0) *
              k a x z ≤ ∑ x, δ * k a x z :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_right (ih ϕ₀ hfirst' (par a) hpR' x) (hk0 _ _ _)
          _ = δ * ∑ x, k a x z := (Finset.mul_sum _ _ _).symm
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (hcol a z) hδ
          _ = δ := mul_one δ
      · rw [l43_E_fixed par k ϕ₀ (fun h => hpR (Finset.mem_of_mem_erase h)) (fun x => k a x z)]
        calc l43E par k (R.erase a) ϕ₀ (fun _ => 1) * k a (ϕ₀ (par a)) z
            ≤ 1 * k a (ϕ₀ (par a)) z :=
              mul_le_mul_of_nonneg_right (l43_mass_le_one hk0 hrow _ hdep' ϕ₀) (hk0 _ _ _)
          _ ≤ δ := by rw [one_mul]; exact hfirst a hr hpR z
    · have h1 : ∀ ϕ : V → P, ∑ y, k r (ϕ (par r)) y *
          (if Function.update ϕ r y a = z then 1 else 0) =
            (∑ y, k r (ϕ (par r)) y) * (if ϕ a = z then 1 else 0) := by
        intro ϕ
        rw [Finset.sum_mul]
        simp only [Function.update_of_ne har]
      simp_rw [h1]
      refine le_trans (l43_E_mono hk0 fun ϕ _ => ?_)
        (ih ϕ₀ hfirst' a (Finset.mem_erase.2 ⟨har, ha⟩) z)
      split_ifs
      · simpa using hrow r (ϕ (par r))
      · simp

/-- **Survival**: if the row sums are one at every good point, every step lands on a good or a
bad point, and fixed parents are good, then the mass of avoiding the bad points is at least
`1 − |R| |Bad| δ`. -/
private theorem l43_survival {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1)
    (hcol : ∀ s y, ∑ x, k s x y ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (Good Bad : Finset P)
    (hrow1 : ∀ s, ∀ x ∈ Good, ∑ y, k s x y = 1)
    (hstep : ∀ s x y, k s x y ≠ 0 → y ∈ Good ∨ y ∈ Bad) :
    ∀ R : Finset V, (∀ s ∈ R, dep (par s) < dep s) → ∀ ϕ₀ : V → P,
      (∀ s ∈ R, par s ∉ R → ∀ y, k s (ϕ₀ (par s)) y ≤ δ) →
      (∀ s ∈ R, par s ∉ R → ϕ₀ (par s) ∈ Good) →
      1 - R.card * Bad.card * δ ≤
        l43E par k R ϕ₀ (fun ϕ => if ∀ r ∈ R, ϕ r ∉ Bad then 1 else 0) := by
  refine l43_induction par dep _ ?_ ?_
  · intro ϕ₀ _ _
    rw [l43_E_empty]
    simp
  · intro R r hr hleaf hdep ih ϕ₀ hfirst hfix
    have hpr := l43_par_ne hdep hr
    have hfirst' : ∀ s ∈ R.erase r, par s ∉ R.erase r → ∀ y, k s (ϕ₀ (par s)) y ≤ δ := by
      intro s hs hps y
      have hsR := Finset.mem_of_mem_erase hs
      exact hfirst s hsR (fun h => hps (Finset.mem_erase.2 ⟨hleaf s hsR, h⟩)) y
    have hfix' : ∀ s ∈ R.erase r, par s ∉ R.erase r → ϕ₀ (par s) ∈ Good := by
      intro s hs hps
      have hsR := Finset.mem_of_mem_erase hs
      exact hfix s hsR (fun h => hps (Finset.mem_erase.2 ⟨hleaf s hsR, h⟩))
    have hIH := ih ϕ₀ hfirst' hfix'
    -- the mass of the leaf landing in `Bad`
    have hbad : l43E par k (R.erase r) ϕ₀ (fun ϕ => ∑ y ∈ Bad, k r (ϕ (par r)) y) ≤
        Bad.card * δ := by
      rw [l43_E_sum]
      have h1 : ∀ y ∈ Bad, l43E par k (R.erase r) ϕ₀ (fun ϕ => k r (ϕ (par r)) y) ≤ δ := by
        intro y _
        have h2 := l43_point hk0 hrow hcol hδ R hdep ϕ₀ hfirst r hr y
        rw [l43_E_leaf hr hleaf hpr] at h2
        simpa using h2
      calc _ ≤ ∑ _y ∈ Bad, δ := Finset.sum_le_sum h1
        _ = Bad.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [l43_E_leaf hr hleaf hpr]
    have hlow : l43E par k (R.erase r) ϕ₀ (fun ϕ => if ∀ s ∈ R.erase r, ϕ s ∉ Bad then 1 else 0) -
        l43E par k (R.erase r) ϕ₀ (fun ϕ => ∑ y ∈ Bad, k r (ϕ (par r)) y) ≤
        l43E par k (R.erase r) ϕ₀ (fun ϕ => ∑ y, k r (ϕ (par r)) y *
          (if ∀ s ∈ R, Function.update ϕ r y s ∉ Bad then 1 else 0)) := by
      rw [← l43_E_sub]
      refine l43_E_mono' hk0 fun ϕ hϕ hw => ?_
      have hnn : 0 ≤ ∑ y, k r (ϕ (par r)) y *
          (if ∀ s ∈ R, Function.update ϕ r y s ∉ Bad then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hk0 _ _ _) (by split_ifs <;> norm_num)
      by_cases hav : ∀ s ∈ R.erase r, ϕ s ∉ Bad
      · rw [ite_eq_left hav]
        have hgood : ϕ (par r) ∈ Good := by
          by_cases hpR : par r ∈ R
          · have hpR' : par r ∈ R.erase r := Finset.mem_erase.2 ⟨hpr, hpR⟩
            have hk : k (par r) (ϕ (par (par r))) (ϕ (par r)) ≠ 0 :=
              Finset.prod_ne_zero_iff.1 hw (par r) hpR'
            rcases hstep _ _ _ hk with h | h
            · exact h
            · exact absurd h (hav _ hpR')
          · rw [(l43_mem_ext.1 hϕ) (par r) fun h => hpR (Finset.mem_of_mem_erase h)]
            exact hfix r hr hpR
        have heq : ∀ y, (if ∀ s ∈ R, Function.update ϕ r y s ∉ Bad then (1 : ℝ) else 0) =
            if y ∈ Bad then 0 else 1 := by
          intro y
          by_cases hy : y ∈ Bad
          · rw [ite_eq_right fun h => h r hr (by simpa using hy), ite_eq_left hy]
          · rw [ite_eq_right hy, ite_eq_left]
            intro s hs
            by_cases hsr : s = r
            · subst hsr; simpa using hy
            · rw [Function.update_of_ne hsr]
              exact hav s (Finset.mem_erase.2 ⟨hsr, hs⟩)
        simp_rw [heq]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ Bad)
          (fun y => k r (ϕ (par r)) y)
        rw [hrow1 r _ hgood, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
        rw [Finset.sum_filter] at hsplit
        have : ∑ y, k r (ϕ (par r)) y * (if y ∈ Bad then 0 else 1) =
            ∑ y, if ¬ y ∈ Bad then k r (ϕ (par r)) y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
        rw [this]
        linarith
      · rw [ite_eq_right hav]
        have : 0 ≤ ∑ y ∈ Bad, k r (ϕ (par r)) y := Finset.sum_nonneg fun y _ => hk0 _ _ _
        linarith
    have hcard : ((R.erase r).card : ℝ) + 1 = R.card := by
      rw [← Nat.cast_one, ← Nat.cast_add, Finset.card_erase_add_one hr]
    have hB : (0 : ℝ) ≤ Bad.card * δ := mul_nonneg (Nat.cast_nonneg _) hδ
    calc 1 - R.card * Bad.card * δ = 1 - (R.erase r).card * Bad.card * δ - Bad.card * δ := by
          rw [← hcard]; ring
      _ ≤ _ := by linarith

/-- **Pair bound**: if `a` descends from the free vertex `a₁` and `b` does not, the mass of
`ϕ a = ϕ b` is at most the mass, without the descendants of `a₁`, of a bound `K` on the first step
from the parent of `a₁`. -/
private theorem l43_pair {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1)
    (hcol : ∀ s y, ∑ x, k s x y ≤ 1) {R : Finset V} (hdep : ∀ s ∈ R, dep (par s) < dep s)
    (ϕ₀ : V → P) {a₁ a b : V} (ha₁ : a₁ ∈ R) (haR : a ∈ R) (ha : l43Anc par R a₁ a)
    (hb : ¬ l43Anc par R a₁ b) {K : P → ℝ} (hK0 : ∀ x, 0 ≤ K x) (hK : ∀ x y, k a₁ x y ≤ K x) :
    l43E par k R ϕ₀ (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤
      l43E par k (R \ R.filter (l43Anc par R a₁)) ϕ₀ (fun ϕ => K (ϕ (par a₁))) := by
  set D := R.filter (l43Anc par R a₁) with hDdef
  have hD : D ⊆ R := Finset.filter_subset _ _
  have hdown : ∀ s ∈ R \ D, par s ∉ D := by
    intro s hs hps
    rw [Finset.mem_sdiff] at hs
    rw [hDdef, Finset.mem_filter] at hps
    exact hs.2 (Finset.mem_filter.2 ⟨hs.1, l43_anc_of_par hs.1 hps.2⟩)
  rw [l43_E_split hD hdown]
  refine l43_E_mono hk0 fun ϕ _ => ?_
  have hbD : b ∉ D := fun h => hb (Finset.mem_filter.1 h).2
  rw [l43_E_congr (g' := fun ψ => if ψ a = ϕ b then 1 else 0) fun ψ hψ => by
    rw [(l43_mem_ext.1 hψ) b hbD]]
  refine l43_point hk0 hrow hcol (hK0 _) D (fun s hs => hdep s (hD hs)) ϕ ?_ a
    (Finset.mem_filter.2 ⟨haR, ha⟩) (ϕ b)
  intro s hs hps y
  by_cases hsa : s = a₁
  · subst hsa; exact hK _ _
  · exfalso
    have hsD := (Finset.mem_filter.1 hs).2
    obtain ⟨-, h'⟩ := l43_anc_cases hsD (Ne.symm hsa)
    have hpR : par s ∈ R := by
      by_cases hp : par s = a₁
      · rw [hp]; exact ha₁
      · exact (l43_anc_cases h' (Ne.symm hp)).1
    exact hps (Finset.mem_filter.2 ⟨hpR, h'⟩)

/-- Pair bound when the parent of `a₁` is fixed. -/
private theorem l43_pair_fixed {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1)
    (hcol : ∀ s y, ∑ x, k s x y ≤ 1) {R : Finset V} (hdep : ∀ s ∈ R, dep (par s) < dep s)
    (ϕ₀ : V → P) {a₁ a b : V} (ha₁ : a₁ ∈ R) (haR : a ∈ R) (ha : l43Anc par R a₁ a)
    (hb : ¬ l43Anc par R a₁ b) (hpa : par a₁ ∉ R) {K : P → ℝ} (hK0 : ∀ x, 0 ≤ K x)
    (hK : ∀ x y, k a₁ x y ≤ K x) :
    l43E par k R ϕ₀ (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ K (ϕ₀ (par a₁)) := by
  refine (l43_pair hk0 hrow hcol hdep ϕ₀ ha₁ haR ha hb hK0 hK).trans ?_
  have hpa' : par a₁ ∉ R \ R.filter (l43Anc par R a₁) := fun h => hpa (Finset.mem_sdiff.1 h).1
  rw [l43_E_fixed par k ϕ₀ hpa' K]
  calc _ ≤ 1 * K (ϕ₀ (par a₁)) := mul_le_mul_of_nonneg_right
        (l43_mass_le_one hk0 hrow _ (fun s hs => hdep s (Finset.mem_sdiff.1 hs).1) ϕ₀) (hK0 _)
    _ = K (ϕ₀ (par a₁)) := one_mul _

/-- Pair bound when the parent of `a₁` is free. -/
private theorem l43_pair_free {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {par : V → V} {dep : V → ℕ} {k : V → P → P → ℝ}
    (hk0 : ∀ s x y, 0 ≤ k s x y) (hrow : ∀ s x, ∑ y, k s x y ≤ 1)
    (hcol : ∀ s y, ∑ x, k s x y ≤ 1) {R : Finset V} (hdep : ∀ s ∈ R, dep (par s) < dep s)
    (ϕ₀ : V → P) {δ : ℝ} (hδ : 0 ≤ δ) (hfirst : ∀ s ∈ R, par s ∉ R → ∀ y, k s (ϕ₀ (par s)) y ≤ δ)
    {a₁ a b : V} (ha₁ : a₁ ∈ R) (haR : a ∈ R) (ha : l43Anc par R a₁ a)
    (hb : ¬ l43Anc par R a₁ b) (hpa : par a₁ ∈ R) {K : P → ℝ} (hK0 : ∀ x, 0 ≤ K x)
    (hK : ∀ x y, k a₁ x y ≤ K x) :
    l43E par k R ϕ₀ (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ δ * ∑ x, K x := by
  refine (l43_pair hk0 hrow hcol hdep ϕ₀ ha₁ haR ha hb hK0 hK).trans ?_
  set D := R.filter (l43Anc par R a₁) with hDdef
  have hdown : ∀ s ∈ R \ D, par s ∉ D := by
    intro s hs hps
    rw [Finset.mem_sdiff] at hs
    rw [hDdef, Finset.mem_filter] at hps
    exact hs.2 (Finset.mem_filter.2 ⟨hs.1, l43_anc_of_par hs.1 hps.2⟩)
  have hpD : par a₁ ∈ R \ D := by
    refine Finset.mem_sdiff.2 ⟨hpa, fun h => ?_⟩
    have h1 := l43_anc_dep_le hdep (Finset.mem_filter.1 h).2
    exact absurd (hdep a₁ ha₁) (not_lt.2 h1)
  have hdep' : ∀ s ∈ R \ D, dep (par s) < dep s := fun s hs => hdep s (Finset.mem_sdiff.1 hs).1
  have hfirst' : ∀ s ∈ R \ D, par s ∉ R \ D → ∀ y, k s (ϕ₀ (par s)) y ≤ δ := by
    intro s hs hps y
    refine hfirst s (Finset.mem_sdiff.1 hs).1 (fun h => hps ?_) y
    exact Finset.mem_sdiff.2 ⟨h, hdown s hs⟩
  rw [l43_E_eval par k _ ϕ₀ (par a₁) K, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (l43_point hk0 hrow hcol hδ _ hdep' ϕ₀ hfirst' _ hpD x) (hK0 x)

/-! #### Rooted forests -/

/-- In a forest, a neighbor of `x` closer to the root `u` lies on every path from `u` to `x`. -/
private theorem l43_mem_support_of_adj {V : Type} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u x w : V} {Q : G.Walk u x} (hQ : Q.IsPath) (hadj : G.Adj w x)
    (hw : G.Reachable u w) (hlt : G.dist u w < G.dist u x) : w ∈ Q.support := by
  by_contra hws
  obtain ⟨p, hp, hpl⟩ := hw.exists_path_of_dist
  have hx : x ∈ p.support := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hp hQ hadj hws
  have h1 := SimpleGraph.dist_le (p.takeUntil x hx)
  have h2 := p.length_takeUntil_le_length hx
  omega

/-- In a forest, a vertex has at most one neighbor one step closer to the root. -/
private theorem l43_parent_unique {V : Type} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u r w w' : V} (hw : G.Adj w r) (hw' : G.Adj w' r)
    (hr : G.Reachable u r) (hd : G.dist u w + 1 = G.dist u r)
    (hd' : G.dist u w' + 1 = G.dist u r) : w = w' := by
  obtain ⟨P, hP, -⟩ := hr.exists_path_of_dist
  have h1 := l43_mem_support_of_adj hG hP hw (hr.trans hw.symm.reachable) (by omega)
  have h2 := l43_mem_support_of_adj hG hP hw' (hr.trans hw'.symm.reachable) (by omega)
  rw [hG.eq_penultimate_of_adj_end hP hw.symm h1, hG.eq_penultimate_of_adj_end hP hw'.symm h2]

/-- Every vertex other than the root has a neighbor one step closer to the root. -/
private theorem l43_exists_parent {V : Type} {G : SimpleGraph V} {u r : V}
    (hr : G.Reachable u r) (hru : r ≠ u) :
    ∃ w, G.Adj w r ∧ G.dist u w + 1 = G.dist u r := by
  obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
  obtain ⟨w, h, q, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hru p
  refine ⟨w, h.symm, ?_⟩
  have h1 := SimpleGraph.dist_le q
  rw [SimpleGraph.Walk.length_cons] at hp
  rw [SimpleGraph.dist_comm] at h1 hp
  rcases h.symm.diff_dist_adj (u := u) with h2 | h2 | h2 <;> omega

/-! #### The free part of a component under `FixedEv` -/

/-- The parent of `r` when the component of `u` is rooted at `u` (`r` itself if `r` is the root
or outside the component). -/
private def l43Par (H : AbsForest n m) (u r : Fin m) : Fin m :=
  if h : ∃ w, H.graph.Adj w r ∧ H.graph.dist u w + 1 = H.graph.dist u r then h.choose else r

/-- The color of the edge from `r` to its parent. -/
private def l43Col (H : AbsForest n m) (u r : Fin m) : Color :=
  if h : ∃ α, H.nb r α = some (l43Par H u r) then h.choose else 0

private theorem l43_adj_iff {H : AbsForest n m} {v w : Fin m} :
    H.graph.Adj v w ↔ ∃ α, H.nb v α = some w := by
  unfold AbsForest.graph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨α, h⟩⟩
    · exact h
    · exact ⟨α, H.nb_symm _ _ _ h⟩
  · rintro ⟨α, h⟩
    refine ⟨fun hvw => ?_, Or.inl ⟨α, h⟩⟩
    subst hvw
    exact H.nb_irrefl v α h

private theorem l43_acyclic (H : AbsForest n m) : H.graph.IsAcyclic := H.acyclic

private theorem l43_mem_comp {H : AbsForest n m} {u r : Fin m} :
    r ∈ H.comp u ↔ H.graph.Reachable u r := by
  simp [AbsForest.comp]

private theorem l43_par_spec {H : AbsForest n m} {u r : Fin m} (hr : r ∈ H.comp u)
    (hru : r ≠ u) :
    H.graph.Adj (l43Par H u r) r ∧ H.graph.dist u (l43Par H u r) + 1 = H.graph.dist u r := by
  have h := l43_exists_parent (l43_mem_comp.1 hr) hru
  simp only [l43Par, h, ↓reduceDIte]
  exact h.choose_spec

private theorem l43_par_unique {H : AbsForest n m} {u r w : Fin m} (hr : r ∈ H.comp u)
    (hw : H.graph.Adj w r) (hd : H.graph.dist u w + 1 = H.graph.dist u r) :
    w = l43Par H u r := by
  have hru : r ≠ u := by
    rintro rfl
    simp at hd
  obtain ⟨h1, h2⟩ := l43_par_spec hr hru
  exact l43_parent_unique (l43_acyclic H) hw h1 (l43_mem_comp.1 hr) hd h2

private theorem l43_col_spec {H : AbsForest n m} {u r : Fin m} (hr : r ∈ H.comp u)
    (hru : r ≠ u) : H.nb r (l43Col H u r) = some (l43Par H u r) := by
  have h := l43_adj_iff.1 (l43_par_spec hr hru).1.symm
  simp only [l43Col, h, ↓reduceDIte]
  exact h.choose_spec

private theorem l43_col_eq {H : AbsForest n m} {u r : Fin m} (hr : r ∈ H.comp u)
    (hru : r ≠ u) {α : Color} (h : H.nb r α = some (l43Par H u r)) : l43Col H u r = α :=
  H.nb_simple _ _ _ _ (l43_col_spec hr hru) h

/-- The two endpoints of an edge of the component: one is the parent of the other. -/
private theorem l43_adj_cases {H : AbsForest n m} {u v w : Fin m} (hv : v ∈ H.comp u)
    (hvw : H.graph.Adj v w) :
    (w ≠ u ∧ l43Par H u w = v ∧ H.graph.dist u v < H.graph.dist u w) ∨
      (v ≠ u ∧ l43Par H u v = w ∧ H.graph.dist u w < H.graph.dist u v) := by
  have hw : w ∈ H.comp u := mem_comp_of_adj hv hvw
  rcases (l43_acyclic H).dist_eq_dist_add_one_of_adj_of_reachable u hvw (l43_mem_comp.1 hv)
    with h | h
  · right
    refine ⟨?_, (l43_par_unique hv hvw.symm h.symm).symm, by omega⟩
    rintro rfl
    simp at h
  · left
    refine ⟨?_, (l43_par_unique hw hvw h.symm).symm, by omega⟩
    rintro rfl
    simp at h

private theorem l43_treeGraph_le (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    treeGraph H ϕ ≤ H.graph := by
  intro v w h
  unfold treeGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, ⟨α, h, -⟩ | ⟨α, h, -⟩⟩ := h
  · exact l43_adj_iff.2 ⟨α, h⟩
  · exact (l43_adj_iff.2 ⟨α, h⟩).symm

private theorem l43_mem_treeComp {H : AbsForest n m} {ϕ : Fin m → Pt n} {u x : Fin m} :
    x ∈ treeComp H ϕ u ↔ (treeGraph H ϕ).Reachable u x := by
  simp [treeComp]

/-- The tree component of the root is closed under taking parents. -/
private theorem l43_par_mem_treeComp {H : AbsForest n m} {ϕ : Fin m → Pt n} {u x : Fin m}
    (hx : x ∈ treeComp H ϕ u) (hxu : x ≠ u) : l43Par H u x ∈ treeComp H ϕ u := by
  have hle := l43_treeGraph_le H ϕ
  have hreach := l43_mem_treeComp.1 hx
  have hxc : x ∈ H.comp u := l43_mem_comp.2 (hreach.mono hle)
  obtain ⟨h1, h2⟩ := l43_par_spec hxc hxu
  obtain ⟨p⟩ := hreach
  have hQ := (p.bypass_isPath).mapLe hle
  have hmem := l43_mem_support_of_adj (l43_acyclic H) hQ h1
    (l43_mem_comp.1 (mem_comp_of_adj hxc h1.symm)) (by omega)
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hmem
  exact l43_mem_treeComp.2 (p.bypass.takeUntil _ hmem).reachable

private theorem l43_mem_fixSet {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u v : Fin m} :
    v ∈ fixSet H ϕ₀ u ↔ v ∈ treeComp H ϕ₀ u ∨ ∃ w ∈ treeComp H ϕ₀ u, H.graph.Adj w v := by
  simp [fixSet]

/-- Facts about a free vertex. -/
private theorem l43_free {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u r : Fin m} (hr : r ∈ H.comp u \ fixSet H ϕ₀ u) :
    r ∈ H.comp u ∧ r ≠ u ∧ r ∉ treeComp H ϕ₀ u ∧ ∀ w ∈ treeComp H ϕ₀ u, ¬ H.graph.Adj w r := by
  rw [Finset.mem_sdiff, l43_mem_fixSet] at hr
  refine ⟨hr.1, ?_, fun h => hr.2 (Or.inl h), fun w hw h => hr.2 (Or.inr ⟨w, hw, h⟩)⟩
  rintro rfl
  exact hr.2 (Or.inl (mem_treeComp_self H ϕ₀ r))

private theorem l43_dep_par {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u r : Fin m}
    (hr : r ∈ H.comp u \ fixSet H ϕ₀ u) :
    H.graph.dist u (l43Par H u r) < H.graph.dist u r := by
  obtain ⟨hrc, hru, -⟩ := l43_free hr
  have := (l43_par_spec hrc hru).2
  omega

/-- The farther endpoint of an edge touching the free set is free. -/
private theorem l43_far_mem {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u c f : Fin m} (hc : c ∈ H.comp u)
    (hcf : H.graph.Adj c f) (hpar : l43Par H u f = c) (hfu : f ≠ u)
    (hR : c ∈ H.comp u \ fixSet H ϕ₀ u ∨ f ∈ H.comp u \ fixSet H ϕ₀ u) :
    f ∈ H.comp u \ fixSet H ϕ₀ u := by
  rcases hR with hcR | hfR
  · by_contra hfR
    have hcT := (l43_free hcR).2.2.1
    have hf : f ∈ H.comp u := mem_comp_of_adj hc hcf
    have hfS : f ∈ fixSet H ϕ₀ u := by
      by_contra h
      exact hfR (Finset.mem_sdiff.2 ⟨hf, h⟩)
    have hfT : f ∉ treeComp H ϕ₀ u := by
      intro h
      have := l43_par_mem_treeComp h hfu
      rw [hpar] at this
      exact hcT this
    rcases l43_mem_fixSet.1 hfS with h | ⟨t, htT, htf⟩
    · exact hfT h
    · have ht : t ∈ H.comp u := fixSet_subset_comp H ϕ₀ u (treeComp_subset_fixSet H ϕ₀ u htT)
      rcases l43_adj_cases ht htf with ⟨-, h1, -⟩ | ⟨htu, h1, -⟩
      · rw [hpar] at h1
        rw [h1] at hcT
        exact hcT htT
      · have := l43_par_mem_treeComp htT htu
        rw [h1] at this
        exact hfT this
  · exact hfR

/-- A fixed parent of a free vertex is placed at the weld. -/
private theorem l43_fixed_par_weld {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u r : Fin m}
    (hr : r ∈ H.comp u \ fixSet H ϕ₀ u) (hp : l43Par H u r ∉ H.comp u \ fixSet H ϕ₀ u) :
    ϕ₀ (l43Par H u r) ∈ weldPts n := by
  obtain ⟨hrc, hru, -, hnadj⟩ := l43_free hr
  have hadj := (l43_par_spec hrc hru).1
  have hpc : l43Par H u r ∈ H.comp u := mem_comp_of_adj hrc hadj.symm
  have hpS : l43Par H u r ∈ fixSet H ϕ₀ u := by
    by_contra h
    exact hp (Finset.mem_sdiff.2 ⟨hpc, h⟩)
  have hpT : l43Par H u r ∉ treeComp H ϕ₀ u := fun h => hnadj _ h hadj
  rcases l43_mem_fixSet.1 hpS with h | ⟨t, htT, htp⟩
  · exact absurd h hpT
  · by_contra hw
    apply hpT
    obtain ⟨α, hα⟩ := l43_adj_iff.1 htp
    have htree : (treeGraph H ϕ₀).Adj t (l43Par H u r) := by
      unfold treeGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨htp.ne, Or.inl ⟨α, hα, fun h => hw h.2⟩⟩
    exact l43_mem_treeComp.2 ((l43_mem_treeComp.1 htT).trans htree.reachable)

/-- Free ancestors are reachable in `H ∖ C^tree_u`. -/
private theorem l43_reach_of_anc {ϕ₀ : Fin m → Pt n}
    {H : AbsForest n m} {u a c : Fin m}
    (h : l43Anc (l43Par H u) (H.comp u \ fixSet H ϕ₀ u) c a)
    (hc : c ∈ H.comp u \ fixSet H ϕ₀ u) : (freeGraph H ϕ₀ u).Reachable a c := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih =>
    obtain ⟨hb, rfl⟩ := hbc
    refine (ih hb).trans (SimpleGraph.Adj.reachable ?_)
    obtain ⟨hbc', hbu, hbT, -⟩ := l43_free hb
    have hadj := (l43_par_spec hbc' hbu).1
    unfold freeGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hadj.ne.symm, Or.inl ⟨hadj.symm, hbT, (l43_free hc).2.2.1⟩⟩

/-! #### The kernel bounds -/

/-- The largest value `1/|E_b|` of `κ_α(x, ·)` (`0` if `x` has no slot of color `α`). -/
private def l43KMax (ℓ : ℕ) (α : Color) (x : Pt n) : ℝ :=
  match slot (ℓ := ℓ) x α with
  | some s => ((edgeSet n ℓ s.1).card : ℝ)⁻¹
  | none => 0

private theorem l43_kmax_nonneg (α : Color) (x : Pt n) : 0 ≤ l43KMax ℓ α x := by
  unfold l43KMax
  split <;> positivity

private theorem l43_kappa_le_kmax (α : Color) (x y : Pt n) : kappa ℓ α x y ≤ l43KMax ℓ α x := by
  unfold l43KMax
  split
  · next s hs =>
    obtain ⟨b, h, e⟩ := s
    exact kappa_le_inv hs y
  · next hs => rw [kappa_eq_zero_of_slot_eq_none hs]

private theorem l43_kmax_weld (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) (α : Color)
    {x : Pt n} (hx : x ∈ weldPts n) : l43KMax ℓ α x ≤ 4 / 2 ^ n := by
  unfold l43KMax
  split
  · next s hs =>
    obtain ⟨b, h, e⟩ := s
    have h1 := card_edgeSet_of_weldPts hn hℓ2 hℓn hx hs
    have h2 : 0 < 2 ^ n := by positivity
    have hpos : (0 : ℝ) < (edgeSet n ℓ b).card := by exact_mod_cast (by omega)
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast h1
  · positivity

/-- **Grouping the slots of one color by class**: `∑_x max_y κ_α(x, y) ≤ 2 (2ℓ + 2)`. -/
private theorem l43_sum_kmax (α : Color) : ∑ x : Pt n, l43KMax ℓ α x ≤ 4 * ℓ + 4 := by
  have h1 : ∀ x : Pt n, l43KMax ℓ α x = ∑ b : EdgeClass ℓ,
      if ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))), slot (ℓ := ℓ) x α = some ⟨b, h, e⟩
      then ((edgeSet n ℓ b).card : ℝ)⁻¹ else 0 := by
    intro x
    unfold l43KMax
    split
    · next s hs =>
      obtain ⟨b₀, h₀, e₀⟩ := s
      rw [Finset.sum_eq_single b₀]
      · rw [ite_eq_left ⟨h₀, e₀, hs⟩]
      · intro b _ hb
        refine ite_eq_right ?_
        rintro ⟨h, e, he⟩
        rw [hs] at he
        exact hb (congrArg Sigma.fst (Option.some.inj he)).symm
      · intro h
        exact absurd (Finset.mem_univ b₀) h
    · next hs =>
      symm
      refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
      rintro ⟨h, e, he⟩
      rw [hs] at he
      simp at he
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ b : EdgeClass ℓ, (∑ x : Pt n, if ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩ then ((edgeSet n ℓ b).card : ℝ)⁻¹ else 0) ≤
      if classColor b = α then 2 else 0 := by
    intro b
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rcases (Finset.univ.filter fun x : Pt n => ∃ (h : Bool) (e : Fin (regSize n ℓ (some b))),
      slot (ℓ := ℓ) x α = some ⟨b, h, e⟩).eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · rw [hS, Finset.card_empty, Nat.cast_zero, zero_mul]
      split_ifs <;> norm_num
    · obtain ⟨h, e, he⟩ := (Finset.mem_filter.1 hx).2
      rw [ite_eq_left (classColor_of_slot he)]
      have hc := card_slot_le (n := n) α b
      rcases Nat.eq_zero_or_pos (edgeSet n ℓ b).card with h0 | h0
      · rw [h0, Nat.cast_zero, inv_zero, mul_zero]
        norm_num
      · have h0' : (0 : ℝ) < (edgeSet n ℓ b).card := by exact_mod_cast h0
        calc _ ≤ ((2 * (edgeSet n ℓ b).card : ℕ) : ℝ) * ((edgeSet n ℓ b).card : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ = 2 := by
              push_cast
              field_simp
  calc _ ≤ ∑ b : EdgeClass ℓ, (if classColor b = α then (2 : ℝ) else 0) :=
        Finset.sum_le_sum fun b _ => h2 b
    _ = 4 * ℓ + 4 := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, classColor]
        fin_cases α <;> simp [Fin.sum_univ_three] <;> ring

private theorem l43_weld_good {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) {x : Pt n}
    (hx : x ∈ weldPts n) : x ∈ regionPts n ℓ \ B := by
  refine Finset.mem_sdiff.2 ⟨?_, fun h => (Finset.mem_sdiff.1 (hB.2 h)).2 hx⟩
  unfold weldPts colPts at hx
  unfold regionPts colPts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  obtain ⟨v, hv, hc⟩ := hx
  exact ⟨v, hv, by omega⟩

/-! #### Reduction of the conditioned sums to the kernel process -/

private theorem l43_mem_edges {H : AbsForest n m} {p : Fin m × Color × Fin m} :
    p ∈ H.edges ↔ H.nb p.1 p.2.1 = some p.2.2 ∧ p.1 < p.2.2 := by
  simp [AbsForest.edges]

/-- **The reference weight factorizes** into the process weight of the free vertices and the
kernel factors of the edges not touching them. -/
private theorem l43_refWeight_eq (H : AbsForest n m) (ϕ₀ : Fin m → Pt n) (u : Fin m)
    (ϕ : Fin m → Pt n) :
    refWeight ℓ H ϕ = l43Wt (l43Par H u) (fun s => kappa ℓ (l43Col H u s))
        (H.comp u \ fixSet H ϕ₀ u) ϕ *
      ∏ p ∈ H.edges.filter (fun p => ¬ (p.1 ∈ H.comp u \ fixSet H ϕ₀ u ∨
        p.2.2 ∈ H.comp u \ fixSet H ϕ₀ u)), kappa ℓ p.2.1 (ϕ p.1) (ϕ p.2.2) := by
  set R := H.comp u \ fixSet H ϕ₀ u with hRdef
  unfold refWeight
  rw [← Finset.prod_filter_mul_prod_filter_not H.edges (fun p => p.1 ∈ R ∨ p.2.2 ∈ R)]
  congr 1
  have key : ∀ p ∈ H.edges.filter (fun p => p.1 ∈ R ∨ p.2.2 ∈ R),
      (p.2.2 ∈ R ∧ l43Par H u p.2.2 = p.1 ∧ l43Col H u p.2.2 = p.2.1 ∧
        H.graph.dist u p.1 < H.graph.dist u p.2.2) ∨
      (p.1 ∈ R ∧ l43Par H u p.1 = p.2.2 ∧ l43Col H u p.1 = p.2.1 ∧
        H.graph.dist u p.2.2 < H.graph.dist u p.1) := by
    intro p hp
    obtain ⟨hpE, hQ⟩ := Finset.mem_filter.1 hp
    obtain ⟨hnb, -⟩ := l43_mem_edges.1 hpE
    have hadj : H.graph.Adj p.1 p.2.2 := l43_adj_iff.2 ⟨_, hnb⟩
    have hv : p.1 ∈ H.comp u := by
      rcases hQ with h | h
      · exact (Finset.mem_sdiff.1 h).1
      · exact mem_comp_of_adj (Finset.mem_sdiff.1 h).1 hadj.symm
    rcases l43_adj_cases hv hadj with ⟨hwu, hpar, hd⟩ | ⟨hvu, hpar, hd⟩
    · have hwR := l43_far_mem hv hadj hpar hwu hQ
      refine Or.inl ⟨hwR, hpar, l43_col_eq (l43_free hwR).1 hwu ?_, hd⟩
      rw [hpar]
      exact H.nb_symm _ _ _ hnb
    · have hvR := l43_far_mem (mem_comp_of_adj hv hadj) hadj.symm hpar hvu hQ.symm
      refine Or.inr ⟨hvR, hpar, l43_col_eq (l43_free hvR).1 hvu ?_, hd⟩
      rw [hpar]
      exact hnb
  refine Finset.prod_nbij'
    (fun p => if H.graph.dist u p.1 < H.graph.dist u p.2.2 then p.2.2 else p.1)
    (fun r => if r < l43Par H u r then (r, l43Col H u r, l43Par H u r)
      else (l43Par H u r, l43Col H u r, r)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases key p hp with ⟨hR, -, -, hd⟩ | ⟨hR, -, -, hd⟩
    · rw [ite_eq_left hd]; exact hR
    · rw [ite_eq_right (show ¬ H.graph.dist u p.1 < H.graph.dist u p.2.2 by omega)]; exact hR
  · intro r hr
    obtain ⟨hrc, hru, -⟩ := l43_free hr
    have hcol := l43_col_spec hrc hru
    have hne := (l43_par_spec hrc hru).1.ne
    rw [Finset.mem_filter]
    split_ifs with hlt
    · exact ⟨l43_mem_edges.2 ⟨hcol, hlt⟩, Or.inl hr⟩
    · exact ⟨l43_mem_edges.2 ⟨H.nb_symm _ _ _ hcol, lt_of_le_of_ne (not_lt.1 hlt) hne⟩,
        Or.inr hr⟩
  · intro p hp
    have hlt := (l43_mem_edges.1 (Finset.mem_filter.1 hp).1).2
    rcases key p hp with ⟨-, hpar, hcol, hd⟩ | ⟨-, hpar, hcol, hd⟩
    · rw [ite_eq_left hd, hpar, hcol, ite_eq_right (not_lt.2 hlt.le)]
    · rw [ite_eq_right (show ¬ H.graph.dist u p.1 < H.graph.dist u p.2.2 by omega), hpar, hcol,
        ite_eq_left hlt]
  · intro r hr
    have hd := l43_dep_par hr
    by_cases h : r < l43Par H u r
    · rw [ite_eq_left h,
        ite_eq_right (show ¬ H.graph.dist u r < H.graph.dist u (l43Par H u r) by omega)]
    · rw [ite_eq_right h, ite_eq_left hd]
  · intro p hp
    dsimp only
    rcases key p hp with ⟨-, hpar, hcol, hd⟩ | ⟨-, hpar, hcol, hd⟩
    · rw [ite_eq_left hd, hpar, hcol]
    · rw [ite_eq_right (show ¬ H.graph.dist u p.1 < H.graph.dist u p.2.2 by omega), hpar, hcol,
        kappa_symm]

/-- On the extensions of `ϕ₀`, the boundary pattern is `F` iff the fixed part matches and the free
vertices avoid `B`. -/
private theorem l43_bdSet_iff {B : Finset (Pt n)} {H : AbsForest n m} {F : Finset (Fin m)}
    {ϕ₀ : Fin m → Pt n} {u : Fin m} (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {ϕ : Fin m → Pt n}
    (hϕ : ϕ ∈ l43Ext (H.comp u \ fixSet H ϕ₀ u) ϕ₀) :
    bdSet B ϕ = F ↔ (∀ v ∉ H.comp u \ fixSet H ϕ₀ u, (ϕ₀ v ∈ B ↔ v ∈ F)) ∧
      ∀ r ∈ H.comp u \ fixSet H ϕ₀ u, ϕ r ∉ B := by
  rw [l43_mem_ext] at hϕ
  have hRF : ∀ r ∈ H.comp u \ fixSet H ϕ₀ u, r ∉ F := by
    intro r hr hrF
    obtain ⟨hrc, -, hrT, -⟩ := l43_free hr
    exact hrT (hF (Finset.mem_inter.2 ⟨hrF, hrc⟩))
  rw [Finset.ext_iff]
  simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun r hr hrB => hRF r hr ((h r).1 hrB)⟩
    rw [← hϕ v hv]
    exact h v
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ H.comp u \ fixSet H ϕ₀ u
    · exact ⟨fun h => absurd h (h2 v hv), fun h => absurd h (hRF v hv)⟩
    · rw [hϕ v hv]
      exact h1 v hv

/-- **The reduction**: the conditioned sums are a common nonnegative multiple of the process
masses of the event together with the avoidance of `B`. -/
private theorem l43_reduce_aux {B : Finset (Pt n)} (H : AbsForest n m) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ E : (Fin m → Pt n) → Prop,
      ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then condDist ℓ H B F ϕ else 0) =
        c * l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
          (fun ϕ => if E ϕ ∧ ∀ r ∈ H.comp u \ fixSet H ϕ₀ u, ϕ r ∉ B then 1 else 0) := by
  set R := H.comp u \ fixSet H ϕ₀ u with hRdef
  set Z := ∑ ψ, (if bdSet B ψ = F then refWeight ℓ H ψ else 0) with hZ
  set K₀ := ∏ p ∈ H.edges.filter (fun p => ¬ (p.1 ∈ R ∨ p.2.2 ∈ R)),
    kappa ℓ p.2.1 (ϕ₀ p.1) (ϕ₀ p.2.2) with hK₀
  have hK0 : 0 ≤ K₀ := Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun ψ _ => by
    split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl
  refine ⟨(if ∀ v ∉ R, (ϕ₀ v ∈ B ↔ v ∈ F) then K₀ else 0) / Z,
    div_nonneg (by split_ifs <;> simp [hK0]) hZ0, fun E => ?_⟩
  have hfilt : Finset.univ.filter (FixedEv H ϕ₀ u) = l43Ext R ϕ₀ := by
    ext ϕ
    rw [Finset.mem_filter, l43_mem_ext, fixedEv_iff]
    simp only [Finset.mem_univ, true_and, hRdef, Finset.mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      by_cases hvc : v ∈ H.comp u
      · exact h1 v (hv hvc)
      · exact h2 v hvc
    · intro h
      exact ⟨fun v hv => h v fun _ => hv, fun v hv => h v fun hc => absurd hc hv⟩
  unfold l43E
  rw [Finset.mul_sum]
  calc ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then condDist ℓ H B F ϕ else 0)
      = ∑ ϕ ∈ Finset.univ.filter (FixedEv H ϕ₀ u),
          (if E ϕ then condDist ℓ H B F ϕ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ϕ _ => ?_
        by_cases h1 : FixedEv H ϕ₀ u ϕ <;> by_cases h2 : E ϕ <;> simp [h1, h2]
    _ = _ := by
        rw [hfilt]
        refine Finset.sum_congr rfl fun ϕ hϕ => ?_
        have hb : bdSet B ϕ = F ↔ (∀ v ∉ R, (ϕ₀ v ∈ B ↔ v ∈ F)) ∧ ∀ r ∈ R, ϕ r ∉ B :=
          l43_bdSet_iff hF hϕ
        have hw : refWeight ℓ H ϕ =
            l43Wt (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) R ϕ * K₀ := by
          rw [l43_refWeight_eq H ϕ₀ u ϕ]
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          have := (Finset.mem_filter.1 hp).2
          rw [not_or] at this
          rw [(l43_mem_ext.1 hϕ) p.1 this.1, (l43_mem_ext.1 hϕ) p.2.2 this.2]
        unfold condDist
        rw [← hZ]
        beta_reduce
        by_cases hE : E ϕ
        · by_cases hC : ∀ v ∉ R, (ϕ₀ v ∈ B ↔ v ∈ F)
          · by_cases hA : ∀ r ∈ R, ϕ r ∉ B
            · have hEA : E ϕ ∧ ∀ r ∈ R, ϕ r ∉ B := ⟨hE, hA⟩
              rw [ite_eq_left hE, ite_eq_left (hb.2 ⟨hC, hA⟩), ite_eq_left hEA, ite_eq_left hC, hw]
              ring
            · have hEA : ¬ (E ϕ ∧ ∀ r ∈ R, ϕ r ∉ B) := fun h => hA h.2
              have hbF : ¬ bdSet B ϕ = F := fun h => hA (hb.1 h).2
              rw [ite_eq_left hE, ite_eq_right hbF, ite_eq_right hEA]
              ring
          · have hbF : ¬ bdSet B ϕ = F := fun h => hC (hb.1 h).1
            rw [ite_eq_left hE, ite_eq_right hbF, ite_eq_right hC]
            ring
        · have hEA : ¬ (E ϕ ∧ ∀ r ∈ R, ϕ r ∉ B) := fun h => hE h.1
          rw [ite_eq_right hE, ite_eq_right hEA]
          ring

/-- **The reduction**, also for the conditioning event alone. -/
private theorem l43_reduce {B : Finset (Pt n)} (H : AbsForest n m) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ E : (Fin m → Pt n) → Prop,
      ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then condDist ℓ H B F ϕ else 0) =
        c * l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
          (fun ϕ => if E ϕ ∧ ∀ r ∈ H.comp u \ fixSet H ϕ₀ u, ϕ r ∉ B then 1 else 0)) ∧
      ∑ ϕ, (if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0) =
        c * l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
          (fun ϕ => if ∀ r ∈ H.comp u \ fixSet H ϕ₀ u, ϕ r ∉ B then 1 else 0) := by
  obtain ⟨c, hc, hred⟩ := l43_reduce_aux (ℓ := ℓ) (B := B) H F ϕ₀ u hF
  refine ⟨c, hc, hred, ?_⟩
  refine Eq.trans ?_ ((hred fun _ => True).trans ?_)
  · refine Finset.sum_congr rfl fun ϕ _ => ?_
    exact l43_ite_congr (and_true _).symm.to_iff
  · congr 1
    refine l43_E_congr fun ϕ _ => ?_
    exact l43_ite_congr (true_and _).to_iff

private theorem l43_condDist_nonneg {B : Finset (Pt n)} (H : AbsForest n m)
    (F : Finset (Fin m)) (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  unfold condDist
  refine div_nonneg ?_ (Finset.sum_nonneg fun ψ _ => ?_)
  · split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl
  · split_ifs
    · exact Finset.prod_nonneg fun p _ => kappa_nonneg _ _ _
    · exact le_rfl

/-- **The final step**: a bound `β` on the unconditioned process mass of an event gives `2β` for
its probability given `FixedEv` (survival is at least `1/2` by (56)). -/
private theorem l43_target (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u)
    (E : (Fin m → Pt n) → Prop) {g : (Fin m → Pt n) → ℝ} (hg : ∀ ϕ, E ϕ → 1 ≤ g ϕ)
    (hg0 : ∀ ϕ, 0 ≤ g ϕ) {β : ℝ}
    (hβ : l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀ g ≤
      β) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then condDist ℓ H B F ϕ else 0) ≤
      2 * β * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  set R := H.comp u \ fixSet H ϕ₀ u with hRdef
  obtain ⟨c, hc, hred⟩ := l43_reduce (ℓ := ℓ) (B := B) H F ϕ₀ u hF
  have hk0 : ∀ s (x y : Pt n), 0 ≤ kappa ℓ (l43Col H u s) x y := fun s x y => kappa_nonneg _ x y
  have hrow : ∀ s (x : Pt n), ∑ y, kappa ℓ (l43Col H u s) x y ≤ 1 :=
    fun s x => sum_kappa_le_one _ x
  have hcol : ∀ s (y : Pt n), ∑ x, kappa ℓ (l43Col H u s) x y ≤ 1 := fun s y =>
    (Finset.sum_congr rfl fun x _ => kappa_symm _ x y).trans_le (sum_kappa_le_one _ y)
  have hdep : ∀ s ∈ R, H.graph.dist u (l43Par H u s) < H.graph.dist u s :=
    fun s hs => l43_dep_par hs
  have hδ : (0 : ℝ) ≤ 4 / 2 ^ n := by positivity
  have hfirst : ∀ s ∈ R, l43Par H u s ∉ R → ∀ y,
      kappa ℓ (l43Col H u s) (ϕ₀ (l43Par H u s)) y ≤ 4 / 2 ^ n := fun s hs hps y =>
    (l43_kappa_le_kmax _ _ y).trans (l43_kmax_weld hn hℓ2 hℓn _ (l43_fixed_par_weld hs hps))
  have hfix : ∀ s ∈ R, l43Par H u s ∉ R → ϕ₀ (l43Par H u s) ∈ regionPts n ℓ \ B :=
    fun s hs hps => l43_weld_good hB (l43_fixed_par_weld hs hps)
  have hrow1 : ∀ s, ∀ x ∈ regionPts n ℓ \ B, ∑ y, kappa ℓ (l43Col H u s) x y = 1 := by
    intro s x hx
    rw [Finset.mem_sdiff] at hx
    exact sum_kappa_eq_one hn hℓ2 hℓn _ hx.1 fun h => hx.2 (hB.1 h)
  have hstep : ∀ s x y, kappa ℓ (l43Col H u s) x y ≠ 0 → y ∈ regionPts n ℓ \ B ∨ y ∈ B := by
    intro s x y hk
    obtain ⟨b, h, e, e', -, hy⟩ := kappa_ne_zero_iff.1 hk
    have hyR : y ∈ regionPts n ℓ := mem_regionPts_of_slot (by rw [hy]; simp)
    by_cases hyB : y ∈ B
    · exact Or.inr hyB
    · exact Or.inl (Finset.mem_sdiff.2 ⟨hyR, hyB⟩)
  have hsurv := l43_survival hk0 hrow hcol hδ (regionPts n ℓ \ B) B hrow1 hstep R hdep ϕ₀
    hfirst hfix
  have hRcard : (R.card : ℝ) * B.card * (4 / 2 ^ n) ≤ 1 / 2 := by
    have h1 : R.card ≤ m := by
      simpa using Finset.card_le_univ R
    have h2 : 8 * R.card * B.card ≤ 2 ^ n :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) hm
    have h3 : (8 : ℝ) * R.card * B.card ≤ 2 ^ n := by exact_mod_cast h2
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h4 (by norm_num)]
    linarith
  have havoid : 1 / 2 ≤ l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) R ϕ₀
      (fun ϕ => if ∀ r ∈ R, ϕ r ∉ B then 1 else 0) := by
    refine le_trans (by linarith) (hsurv.trans_eq (l43_E_congr fun ϕ _ => ?_))
    exact l43_ite_congr Iff.rfl
  have hev : l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) R ϕ₀
      (fun ϕ => if E ϕ ∧ ∀ r ∈ R, ϕ r ∉ B then 1 else 0) ≤ β := by
    refine le_trans (l43_E_mono hk0 fun ϕ _ => ?_) hβ
    split_ifs with h1
    · exact hg ϕ h1.1
    · exact hg0 ϕ
  have hβ0 : 0 ≤ β := le_trans (Finset.sum_nonneg fun ϕ _ => mul_nonneg
    (l43_wt_nonneg hk0 _ _) (hg0 ϕ)) hβ
  rw [hred.1 E, hred.2]
  calc c * l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) R ϕ₀
        (fun ϕ => if E ϕ ∧ ∀ r ∈ R, ϕ r ∉ B then 1 else 0)
      ≤ c * β := mul_le_mul_of_nonneg_left hev hc
    _ ≤ c * β * (2 * l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) R ϕ₀
        (fun ϕ => if ∀ r ∈ R, ϕ r ∉ B then 1 else 0)) :=
        le_mul_of_one_le_right (mul_nonneg hc hβ0) (by linarith)
    _ = _ := by ring

/-- The hypotheses of the kernel process for the free part of the component of `u`. -/
private theorem l43_kernel_hyps (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (ϕ₀ : Fin m → Pt n) (u : Fin m) :
    (∀ s (x y : Pt n), 0 ≤ kappa ℓ (l43Col H u s) x y) ∧
    (∀ s (x : Pt n), ∑ y, kappa ℓ (l43Col H u s) x y ≤ 1) ∧
    (∀ s (y : Pt n), ∑ x, kappa ℓ (l43Col H u s) x y ≤ 1) ∧
    (∀ s ∈ H.comp u \ fixSet H ϕ₀ u, H.graph.dist u (l43Par H u s) < H.graph.dist u s) ∧
    (∀ s ∈ H.comp u \ fixSet H ϕ₀ u, l43Par H u s ∉ H.comp u \ fixSet H ϕ₀ u → ∀ y,
      kappa ℓ (l43Col H u s) (ϕ₀ (l43Par H u s)) y ≤ 4 / 2 ^ n) :=
  ⟨fun _ x y => kappa_nonneg _ x y, fun _ x => sum_kappa_le_one _ x,
    fun _ y => (Finset.sum_congr rfl fun x _ => kappa_symm _ x y).trans_le (sum_kappa_le_one _ y),
    fun _ hs => l43_dep_par hs, fun _ hs hps y =>
      (l43_kappa_le_kmax _ _ y).trans (l43_kmax_weld hn hℓ2 hℓn _ (l43_fixed_par_weld hs hps))⟩

/-- Point bound at the value of a fixed vertex. -/
private theorem l43_point_fixed (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (ϕ₀ : Fin m → Pt n) (u : Fin m) {a b : Fin m}
    (ha : a ∈ H.comp u \ fixSet H ϕ₀ u) (hb : b ∉ H.comp u \ fixSet H ϕ₀ u) :
    l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
      (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ 4 / 2 ^ n := by
  obtain ⟨hk0, hrow, hcol, hdep, hfirst⟩ := l43_kernel_hyps hn hℓ2 hℓn H ϕ₀ u
  refine (l43_E_congr fun ϕ hϕ => l43_ite_congr ?_).trans_le
    (l43_point hk0 hrow hcol (by positivity) _ hdep ϕ₀ hfirst a ha (ϕ₀ b))
  rw [(l43_mem_ext.1 hϕ) b hb]

/-- Coincidence bound for two free vertices, `b` not a descendant of `a`: condition on the parent
of `a`. -/
private theorem l43_pair_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    (H : AbsForest n m) (ϕ₀ : Fin m → Pt n) (u : Fin m) {a b : Fin m}
    (ha : a ∈ H.comp u \ fixSet H ϕ₀ u)
    (hb : ¬ l43Anc (l43Par H u) (H.comp u \ fixSet H ϕ₀ u) a b) :
    l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
      (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ 4 / 2 ^ n * (4 * ℓ + 4) := by
  obtain ⟨hk0, hrow, hcol, hdep, hfirst⟩ := l43_kernel_hyps hn hℓ2 hℓn H ϕ₀ u
  have hδ : (0 : ℝ) ≤ 4 / 2 ^ n := by positivity
  have h4 : (1 : ℝ) ≤ 4 * ℓ + 4 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  have hK0 : ∀ x : Pt n, 0 ≤ l43KMax ℓ (l43Col H u a) x := l43_kmax_nonneg _
  have hK : ∀ x y : Pt n, kappa ℓ (l43Col H u a) x y ≤ l43KMax ℓ (l43Col H u a) x :=
    l43_kappa_le_kmax _
  by_cases hpa : l43Par H u a ∈ H.comp u \ fixSet H ϕ₀ u
  · refine (l43_E_congr fun ϕ _ => l43_ite_congr Iff.rfl).trans_le
      ((l43_pair_free hk0 hrow hcol hdep ϕ₀ hδ hfirst ha ha (l43_anc_refl _ _ a) hb hpa hK0
        hK).trans ?_)
    exact mul_le_mul_of_nonneg_left (l43_sum_kmax _) hδ
  · refine (l43_E_congr fun ϕ _ => l43_ite_congr Iff.rfl).trans_le
      ((l43_pair_fixed hk0 hrow hcol hdep ϕ₀ ha ha (l43_anc_refl _ _ a) hb hpa hK0 hK).trans ?_)
    exact (l43_kmax_weld hn hℓ2 hℓn _ (l43_fixed_par_weld ha hpa)).trans
      (le_mul_of_one_le_right hδ h4)

private theorem l43_fixedEv_sum_nonneg {B : Finset (Pt n)} (H : AbsForest n m)
    (F : Finset (Fin m)) (ϕ₀ : Fin m → Pt n) (u : Fin m) :
    0 ≤ ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 :=
  Finset.sum_nonneg fun ϕ _ => by
    split_ifs
    · exact l43_condDist_nonneg H F ϕ
    · exact le_rfl

/-- **[WT26, Lemma 4.3], point bound**: given the fixed data of `u` (with the boundary vertices of
its component in `C^tree_u`) and the outside of its component, a free vertex is at a given point
with probability at most `8/N`. -/
theorem lemma_4_3_point (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a : Fin m}
    (ha : a ∈ H.comp u) (ha' : a ∉ fixSet H ϕ₀ u) (x : Pt n) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = x then condDist ℓ H B F ϕ else 0) ≤
      8 / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  obtain ⟨hk0, hrow, hcol, hdep, hfirst⟩ := l43_kernel_hyps hn hℓ2 hℓn H ϕ₀ u
  have haR : a ∈ H.comp u \ fixSet H ϕ₀ u := Finset.mem_sdiff.2 ⟨ha, ha'⟩
  have h := l43_target hn hℓ2 hℓn hB H hm F ϕ₀ u hF (fun ϕ => ϕ a = x)
    (by intro ϕ h; rw [ite_eq_left h]) (by intro ϕ; split_ifs <;> norm_num)
    (l43_point hk0 hrow hcol (by positivity) _ hdep ϕ₀ hfirst a haR x)
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · exact Finset.sum_congr rfl fun ϕ _ => l43_ite_congr Iff.rfl
  · ring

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
  obtain ⟨hk0, hrow, hcol, hdep, -⟩ := l43_kernel_hyps hn hℓ2 hℓn H ϕ₀ u
  have haR : a ∈ H.comp u \ fixSet H ϕ₀ u := Finset.mem_sdiff.2 ⟨ha, ha'⟩
  have hβ : l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
      (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ 4 / 2 ^ n := by
    by_cases hbR : b ∈ H.comp u \ fixSet H ϕ₀ u
    · have hb' : ¬ (freeGraph H ϕ₀ u).Reachable a b := by
        rcases hb with hb | hb
        · exact absurd hb (Finset.mem_sdiff.1 hbR).2
        · exact hb
      obtain ⟨a₁, ha₁, haa, hpa⟩ := l43_exists_top hdep haR
      have hnb : ¬ l43Anc (l43Par H u) (H.comp u \ fixSet H ϕ₀ u) a₁ b := fun h =>
        hb' ((l43_reach_of_anc haa ha₁).trans (l43_reach_of_anc h ha₁).symm)
      refine (l43_E_congr fun ϕ _ => l43_ite_congr Iff.rfl).trans_le
        ((l43_pair_fixed hk0 hrow hcol hdep ϕ₀ ha₁ haR haa hnb hpa (l43_kmax_nonneg _)
          (l43_kappa_le_kmax _)).trans ?_)
      exact l43_kmax_weld hn hℓ2 hℓn _ (l43_fixed_par_weld ha₁ hpa)
    · exact l43_point_fixed hn hℓ2 hℓn H ϕ₀ u haR hbR
  have h := l43_target hn hℓ2 hℓn hB H hm F ϕ₀ u hF (fun ϕ => ϕ a = ϕ b)
    (by intro ϕ h; rw [ite_eq_left h]) (by intro ϕ; split_ifs <;> norm_num) hβ
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · exact Finset.sum_congr rfl fun ϕ _ => l43_ite_congr Iff.rfl
  · ring

/-- **[WT26, Lemma 4.3], coincidence bound**: two distinct vertices of the component of `u`, not
both fixed, coincide with probability at most `32 (n + 1)/N`. -/
theorem lemma_4_3_coin (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (u : Fin m) (hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u) {a b : Fin m}
    (ha : a ∈ H.comp u) (hb : b ∈ H.comp u) (hab : a ≠ b)
    (hfree : a ∉ fixSet H ϕ₀ u ∨ b ∉ fixSet H ϕ₀ u) :
    ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ ϕ a = ϕ b then condDist ℓ H B F ϕ else 0) ≤
      32 * (n + 1) / 2 ^ n * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then condDist ℓ H B F ϕ else 0 := by
  obtain ⟨-, -, -, hdep, -⟩ := l43_kernel_hyps hn hℓ2 hℓn H ϕ₀ u
  have hδ : (0 : ℝ) ≤ 4 / 2 ^ n := by positivity
  have h4 : (1 : ℝ) ≤ 4 * ℓ + 4 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  have hβ : l43E (l43Par H u) (fun s => kappa ℓ (l43Col H u s)) (H.comp u \ fixSet H ϕ₀ u) ϕ₀
      (fun ϕ => if ϕ a = ϕ b then 1 else 0) ≤ 4 / 2 ^ n * (4 * ℓ + 4) := by
    by_cases haR : a ∈ H.comp u \ fixSet H ϕ₀ u
    · by_cases hbR : b ∈ H.comp u \ fixSet H ϕ₀ u
      · by_cases hab' : l43Anc (l43Par H u) (H.comp u \ fixSet H ϕ₀ u) a b
        · have hba : ¬ l43Anc (l43Par H u) (H.comp u \ fixSet H ϕ₀ u) b a := fun h =>
            absurd (l43_anc_dep_lt hdep hab' hab) (not_lt.2 (l43_anc_dep_le hdep h))
          exact (l43_E_congr fun ϕ _ => l43_ite_congr eq_comm).trans_le
            (l43_pair_bound hn hℓ2 hℓn H ϕ₀ u hbR hba)
        · exact l43_pair_bound hn hℓ2 hℓn H ϕ₀ u haR hab'
      · exact (l43_point_fixed hn hℓ2 hℓn H ϕ₀ u haR hbR).trans (le_mul_of_one_le_right hδ h4)
    · have hbR : b ∈ H.comp u \ fixSet H ϕ₀ u := by
        rcases hfree with h | h
        · exact absurd (Finset.mem_sdiff.2 ⟨ha, h⟩) haR
        · exact Finset.mem_sdiff.2 ⟨hb, h⟩
      exact ((l43_E_congr fun ϕ _ => l43_ite_congr eq_comm).trans_le
        (l43_point_fixed hn hℓ2 hℓn H ϕ₀ u hbR haR)).trans (le_mul_of_one_le_right hδ h4)
  have h := l43_target hn hℓ2 hℓn hB H hm F ϕ₀ u hF (fun ϕ => ϕ a = ϕ b)
    (by intro ϕ h; rw [ite_eq_left h]) (by intro ϕ; split_ifs <;> norm_num) hβ
  refine le_of_eq_of_le ?_
    (h.trans (mul_le_mul_of_nonneg_right ?_ (l43_fixedEv_sum_nonneg H F ϕ₀ u)))
  · exact Finset.sum_congr rfl fun ϕ _ => l43_ite_congr Iff.rfl
  have hℓ' : (ℓ : ℝ) ≤ n := by exact_mod_cast le_trans hℓn (Nat.sub_le n 4)
  rw [show 2 * (4 / 2 ^ n * (4 * (ℓ : ℝ) + 4)) = 32 * (ℓ + 1) / 2 ^ n by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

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

/-- The descendants of a vertex lie in the component of the root. -/
theorem desc_subset_comp {H : AbsForest n m} {a v : Fin m} : desc H a v ⊆ H.comp a := by
  intro w hw
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hw.1

theorem IsWeldDecomp.add {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)} {a : Fin m}
    {f g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv gv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : IsWeldDecomp ℓ H B F a f fv) (hg : IsWeldDecomp ℓ H B F a g gv) :
    IsWeldDecomp ℓ H B F a (f + g) (fv + gv) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  refine ⟨fun ϕ hϕ => ?_, fun v hv => ?_, fun v hv hva ϕ hϕ => ?_, fun v hv hva ϕ₀ => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hf1 ϕ hϕ, hg1 ϕ hϕ]
  · exact (hf2 v hv).add (hg2 v hv)
  · by_cases h : fv v ϕ = 0
    · refine hg3 v hv hva ϕ fun h' => hϕ ?_
      simp only [Pi.add_apply, h, h', add_zero]
    · exact hf3 v hv hva ϕ h
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hf4 v hv hva ϕ₀,
      hg4 v hv hva ϕ₀, add_zero]

/-- Multiplying a decomposition by a function of the outside of the component. -/
theorem IsWeldDecomp.smul_outside {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    (θ : (Fin m → Option (Pt n)) → ℂ) :
    IsWeldDecomp ℓ H B F a (fun ϕ => θ (outside H a ϕ) • f ϕ)
      (fun v ϕ => θ (outside H a ϕ) • fv v ϕ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun ϕ hϕ => ?_, fun v hv => ?_, fun v hv hva ϕ hϕ => ?_, fun v hv hva ϕ₀ => ?_⟩
  · simp only [h1 ϕ hϕ, Finset.smul_sum]
  · exact (h2 v hv).smul_fixed (fun _ o => θ o)
  · exact h3 v hv hva ϕ (right_ne_zero_of_smul hϕ)
  · have hout : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a v \ {v}, ϕ w = ϕ₀ w),
        outside H a ϕ = outside H a ϕ₀ := by
      intro ϕ hϕ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
      funext w
      simp only [outside]
      split_ifs with hw
      · rfl
      · rw [hϕ w fun hw' => hw (desc_subset_comp (Finset.mem_sdiff.1 hw').1)]
    beta_reduce
    rw [Finset.sum_congr rfl fun ϕ hϕ => by rw [hout ϕ hϕ, smul_comm], ← Finset.smul_sum,
      h4 v hv hva ϕ₀, smul_zero]

/-- Membership in the component of `a` is reachability from `a`. -/
theorem mem_comp_iff_reachable {H : AbsForest n m} {a v : Fin m} :
    v ∈ H.comp a ↔ H.graph.Reachable a v := by
  simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The descendants of `v` (rooted at `a`) are the vertices whose path from `a` passes through
`v`. -/
theorem mem_desc_iff {H : AbsForest n m} {a v w : Fin m} :
    w ∈ desc H a v ↔
      H.graph.Reachable a w ∧ H.graph.dist a w = H.graph.dist a v + H.graph.dist v w := by
  simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]

/-- In a forest, a path has the length of the distance. -/
theorem isPath_length_eq_dist {H : AbsForest n m} {u v : Fin m} {p : H.graph.Walk u v}
    (hp : p.IsPath) : p.length = H.graph.dist u v := by
  have hG : H.graph.IsAcyclic := H.acyclic
  obtain ⟨q, hq, hql⟩ := p.reachable.exists_path_of_dist
  have := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [show p = q from congrArg Subtype.val this, hql]

/-- In a forest, the distances from a root of adjacent vertices differ by one. -/
theorem dist_adj_of_reachable {H : AbsForest n m} {a z z' : Fin m} (hz : H.graph.Reachable a z)
    (h : H.graph.Adj z z') :
    H.graph.dist a z' = H.graph.dist a z + 1 ∨ H.graph.dist a z = H.graph.dist a z' + 1 := by
  obtain ⟨P, hP, hPl⟩ := hz.exists_path_of_dist
  by_cases hz' : z' ∈ P.support
  · right
    have h1 := isPath_length_eq_dist (hP.takeUntil hz')
    have h2 := isPath_length_eq_dist (hP.dropUntil hz')
    have h3 : H.graph.dist z' z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    have h4 := congrArg SimpleGraph.Walk.length (P.take_spec hz')
    rw [SimpleGraph.Walk.length_append] at h4
    omega
  · left
    have := isPath_length_eq_dist (hP.concat hz' h)
    rw [SimpleGraph.Walk.length_concat] at this
    omega

/-- **The parent is unique** (the component is a tree). -/
theorem isParent_unique {H : AbsForest n m} {a p p' v : Fin m} (hp : IsParent H a p v)
    (hp' : IsParent H a p' v) : p = p' := by
  have hG : H.graph.IsAcyclic := H.acyclic
  have hrv : H.graph.Reachable a v :=
    SimpleGraph.Reachable.of_dist_ne_zero (by have := hp.2; omega)
  obtain ⟨P, hP, hPl⟩ := (hrv.trans hp.1.symm.reachable).exists_path_of_dist
  obtain ⟨P', hP', hP'l⟩ := (hrv.trans hp'.1.symm.reachable).exists_path_of_dist
  have hv : v ∉ P.support := by
    intro hv
    have := SimpleGraph.dist_le (P.takeUntil v hv)
    have := P.length_takeUntil_le_length hv
    have := hp.2
    omega
  have hv' : v ∉ P'.support := by
    intro hv
    have := SimpleGraph.dist_le (P'.takeUntil v hv)
    have := P'.length_takeUntil_le_length hv
    have := hp'.2
    omega
  have := (hG.subsingleton_path a v).elim ⟨_, hP.concat hv hp.1⟩ ⟨_, hP'.concat hv' hp'.1⟩
  have h2 := congrArg (fun q : H.graph.Path a v => q.1.penultimate) this
  simpa using h2

/-- **Every non-root vertex of the component has a parent.** -/
private theorem l44_exists_isParent {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a)
    (hva : v ≠ a) :
    ∃ p, IsParent H a p v := by
  have hr : H.graph.Reachable a v := mem_comp_iff_reachable.1 hv
  obtain ⟨W, hW⟩ := hr.symm.exists_walk_length_eq_dist
  cases W with
  | nil => exact absurd rfl hva
  | cons h W' =>
    refine ⟨_, h.symm, ?_⟩
    have h1 := SimpleGraph.dist_le W'
    have h2 := (hr.trans h.reachable).dist_triangle_left v
    have h3 : H.graph.dist _ v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    rw [SimpleGraph.Walk.length_cons] at hW
    rw [SimpleGraph.dist_comm] at h1 hW
    omega

/-- A vertex of the component is its own descendant. -/
theorem mem_desc_self {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a) :
    v ∈ desc H a v :=
  mem_desc_iff.2 ⟨mem_comp_iff_reachable.1 hv, by simp⟩

/-- The root is not a descendant of another vertex. -/
theorem root_not_mem_desc {H : AbsForest n m} {a v : Fin m} (hv : v ∈ H.comp a)
    (hva : v ≠ a) :
    a ∉ desc H a v := by
  intro h
  rw [mem_desc_iff, SimpleGraph.dist_self] at h
  exact hva ((mem_comp_iff_reachable.1 hv).dist_eq_zero_iff.1 (by omega)).symm

private theorem l44_eq_of_mem_desc_of_mem_desc {H : AbsForest n m} {a v w : Fin m}
    (hw : w ∈ desc H a v) (hv : v ∈ desc H a w) : v = w := by
  rw [mem_desc_iff] at hw hv
  exact (hv.1.symm.trans hw.1).dist_eq_zero_iff.1 (by omega)

private theorem l44_parent_not_mem_desc {H : AbsForest n m} {a p v : Fin m}
    (hp : IsParent H a p v) :
    p ∉ desc H a v := by
  intro h
  rw [mem_desc_iff] at h
  have := hp.2
  omega

/-- **The only edge leaving the descendants of `v` is the edge to the parent of `v`.** -/
theorem eq_of_adj_desc {H : AbsForest n m} {a v z z' : Fin m} (hv : v ∈ H.comp a)
    (hz' : z' ∈ desc H a v) (hz : z ∉ desc H a v) (h : H.graph.Adj z z') :
    z' = v ∧ IsParent H a z v := by
  have hrv : H.graph.Reachable a v := mem_comp_iff_reachable.1 hv
  have hz'' := mem_desc_iff.1 hz'
  have hrz : H.graph.Reachable a z := hz''.1.trans h.symm.reachable
  have hvz' : H.graph.Reachable v z' := hrv.symm.trans hz''.1
  rcases dist_adj_of_reachable hz''.1 h.symm with h1 | h1
  · exfalso
    refine hz (mem_desc_iff.2 ⟨hrz, le_antisymm (hrv.dist_triangle_left z) ?_⟩)
    have h2 := hvz'.dist_triangle_left z
    have h3 : H.graph.dist z' z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
    omega
  · have hpar : IsParent H a z z' := ⟨h, h1.symm⟩
    by_cases hz'v : z' = v
    · subst hz'v
      exact ⟨rfl, hpar⟩
    exfalso
    obtain ⟨W, hW⟩ := hvz'.symm.exists_walk_length_eq_dist
    cases W with
    | nil => exact hz'v rfl
    | cons hq W' =>
      rename_i q
      have h2 := SimpleGraph.dist_le W'
      rw [SimpleGraph.Walk.length_cons] at hW
      rw [SimpleGraph.dist_comm] at h2 hW
      have hrq : H.graph.Reachable a q := hz''.1.trans hq.reachable
      have h3 := hrv.dist_triangle_left q
      have h4 := hrq.dist_triangle_left z'
      have h5 : H.graph.dist q z' = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hq.symm
      have hq' : IsParent H a q z' := ⟨hq.symm, by omega⟩
      have := isParent_unique hpar hq'
      subst this
      exact hz (mem_desc_iff.2 ⟨hrq, by omega⟩)

/-- A tree edge is a forest edge that is not a weld edge. -/
theorem treeGraph_adj {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : (treeGraph H ψ).Adj z z') :
    H.graph.Adj z z' ∧ ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n) := by
  simp only [treeGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, ⟨α, h1, h2⟩ | ⟨α, h1, h2⟩⟩ := h
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨α, h1⟩⟩,
      h2⟩
  · exact ⟨by simp only [AbsForest.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inr ⟨α, h1⟩⟩,
      fun hw => h2 ⟨hw.2, hw.1⟩⟩

/-- A forest edge that is not a weld edge is a tree edge. -/
theorem treeGraph_adj_of {H : AbsForest n m} {ψ : Fin m → Pt n} {z z' : Fin m}
    (h : H.graph.Adj z z') (hw : ¬ (ψ z ∈ weldPts n ∧ ψ z' ∈ weldPts n)) :
    (treeGraph H ψ).Adj z z' := by
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj] at h
  simp only [treeGraph, SimpleGraph.fromRel_adj]
  obtain ⟨hne, ⟨α, h1⟩ | ⟨α, h1⟩⟩ := h
  · exact ⟨hne, Or.inl ⟨α, h1, hw⟩⟩
  · exact ⟨hne, Or.inr ⟨α, h1, fun hw' => hw ⟨hw'.2, hw'.1⟩⟩⟩

/-- A property closed under adjacency propagates along reachability. -/
theorem reachable_closed {G : SimpleGraph (Fin m)} {P : Fin m → Prop}
    (hP : ∀ z z', P z → G.Adj z z' → P z') {u w : Fin m} (hu : P u) (h : G.Reachable u w) :
    P w := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact hu
  | cons h W ih => exact ih (hP _ _ hu h)

/-- Across a weld at the parent edge of `v`, a tree edge never leaves or enters the descendants
of `v`. -/
theorem treeGraph_adj_desc_iff {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v z z' : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (h : (treeGraph H ψ).Adj z z') :
    z ∈ desc H a v ↔ z' ∈ desc H a v := by
  obtain ⟨hadj, hnw⟩ := treeGraph_adj h
  constructor
  · intro hz
    by_contra hz'
    obtain ⟨h1, hpar⟩ := eq_of_adj_desc hv hz hz' hadj.symm
    have h2 := isParent_unique hp hpar
    subst h1 h2
    exact hnw ⟨hw.2, hw.1⟩
  · intro hz'
    by_contra hz
    obtain ⟨h1, hpar⟩ := eq_of_adj_desc hv hz' hz hadj
    have h2 := isParent_unique hp hpar
    subst h1 h2
    exact hnw hw

/-- Across a weld at the parent edge of `v`, a tree component lies inside or outside the
descendants of `v`. -/
theorem mem_desc_iff_of_mem_treeComp {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v y z : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hz : z ∈ treeComp H ψ y) :
    z ∈ desc H a v ↔ y ∈ desc H a v := by
  simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact reachable_closed (P := fun z => z ∈ desc H a v ↔ y ∈ desc H a v)
    (fun z z' hz h => (treeGraph_adj_desc_iff hv hp hw h).symm.trans hz) Iff.rfl hz

/-- Across a weld at the parent edge of `v`, the fixed set of `v` lies in the descendants of `v`
and the parent. -/
private theorem l44_fixSet_subset_desc {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v z : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hz : z ∈ fixSet H ψ v) :
    z = p ∨ z ∈ desc H a v := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases hz with hz | ⟨w, hw', hwz⟩
  · exact Or.inr ((mem_desc_iff_of_mem_treeComp hv hp hw hz).2 (mem_desc_self hv))
  · have hwd := (mem_desc_iff_of_mem_treeComp hv hp hw hw').2 (mem_desc_self hv)
    by_cases hzd : z ∈ desc H a v
    · exact Or.inr hzd
    · exact Or.inl (isParent_unique (eq_of_adj_desc hv hwd hzd hwz.symm).2 hp)

/-- Across a weld at the parent edge of `v`, the fixed set of a vertex outside the descendants of
`v` avoids the strict descendants of `v`. -/
private theorem l44_not_mem_desc_of_mem_fixSet {H : AbsForest n m} {ψ : Fin m → Pt n}
    {a p v y z : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hy : y ∉ desc H a v) (hz : z ∈ fixSet H ψ y) :
    z ∉ desc H a v \ {v} := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  intro hzd
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hzd
  rcases hz with hz | ⟨w, hw', hwz⟩
  · exact hy ((mem_desc_iff_of_mem_treeComp hv hp hw hz).1 hzd.1)
  · have hwd : w ∉ desc H a v := fun h => hy ((mem_desc_iff_of_mem_treeComp hv hp hw hw').1 h)
    exact hzd.2 (eq_of_adj_desc hv hzd.1 hwd hwz).1

/-- **Fixed data off the strict descendants**: across a weld at the parent edge of `v`, the fixed
data of a vertex outside the descendants of `v` depends only on the assignment outside the strict
descendants of `v`. -/
private theorem l44_fixedData_eq_of_not_mem_desc {H : AbsForest n m} {ϕ ϕ₀ : Fin m → Pt n}
    {a p v y : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ϕ₀ p ∈ weldPts n ∧ ϕ₀ v ∈ weldPts n) (hy : y ∈ H.comp a) (hyv : y ∉ desc H a v)
    (hϕ : ∀ w ∉ desc H a v \ {v}, ϕ w = ϕ₀ w) : fixedData H ϕ y = fixedData H ϕ₀ y := by
  refine (fixedEv_iff.2 ⟨fun z hz => hϕ z (l44_not_mem_desc_of_mem_fixSet hv hp hw hyv hz),
    fun z hz => hϕ z fun hz' => hz ?_⟩).1
  rw [comp_eq_of_mem hy]
  exact desc_subset_comp (Finset.mem_sdiff.1 hz').1

/-- Across a weld at the parent edge of `v`, the fixed data of `v` depends only on the assignment
on the descendants of `v`, the parent, and outside the component. -/
private theorem l44_fixedData_eq_of_eqOn_desc {H : AbsForest n m} {ψ ψ' : Fin m → Pt n}
    {a p v : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    (hw : ψ p ∈ weldPts n ∧ ψ v ∈ weldPts n) (hpe : ψ' p = ψ p)
    (hd : ∀ z ∈ desc H a v, ψ' z = ψ z) (ho : ∀ z ∉ H.comp a, ψ' z = ψ z) :
    fixedData H ψ' v = fixedData H ψ v := by
  refine (fixedEv_iff.2 ⟨fun z hz => ?_, fun z hz => ho z ?_⟩).1
  · rcases l44_fixSet_subset_desc hv hp hw hz with h | h
    · rw [h, hpe]
    · exact hd z h
  · rwa [← comp_eq_of_mem hv]

private theorem l44_sum_eq_zero_of_fiber {M : Type*} [AddCommMonoid M] (D : Finset (Fin m))
    (G : (Fin m → Pt n) → M)
    (h : ∀ ϕ₀ : Fin m → Pt n,
      ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w), G ϕ = 0) :
    ∑ ϕ, G ϕ = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ
    (fun ϕ : Fin m → Pt n => fun z => if z ∈ D then none else some (ϕ z)) G]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : ∃ ϕ₀ : Fin m → Pt n, (fun z => if z ∈ D then none else some (ϕ₀ z)) = k
  · obtain ⟨ϕ₀, rfl⟩ := hk
    rw [← h ϕ₀]
    refine Finset.sum_congr (Finset.filter_congr fun ϕ _ => ?_) fun _ _ => rfl
    simp only [funext_iff]
    refine forall_congr' fun z => ?_
    by_cases hz : z ∈ D <;> simp [hz]
  · refine Finset.sum_eq_zero fun ϕ hϕ => absurd ⟨ϕ, ?_⟩ hk
    simpa using hϕ

private theorem l44_isWeldDecomp_congr {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {a : Fin m} {f g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    (hfg : ∀ ϕ, f ϕ = g ϕ) : IsWeldDecomp ℓ H B F a g fv :=
  ⟨fun ϕ hϕ => (hfg ϕ).symm.trans (h.1 ϕ hϕ), h.2.1, h.2.2.1, h.2.2.2⟩

private theorem l44_isWeldDecomp_zero (H : AbsForest n m) (B : Finset (Pt n))
    (F : Finset (Fin m)) (a : Fin m) :
    IsWeldDecomp ℓ H B F a (fun _ => (0 : EuclideanSpace ℂ X)) (fun _ _ => 0) :=
  ⟨fun _ _ => by simp, fun v _ => FixedFun.zero H a v, fun _ _ _ _ h => absurd rfl h,
    fun _ _ _ _ => by simp⟩

private theorem l44_isWeldDecomp_sum {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {a : Fin m} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : ι → Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ i ∈ s, IsWeldDecomp ℓ H B F a (g i) (fv i)) :
    IsWeldDecomp ℓ H B F a (fun ϕ => ∑ i ∈ s, g i ϕ) (fun v ϕ => ∑ i ∈ s, fv i v ϕ) := by
  refine ⟨fun ϕ hϕ => ?_, fun v hv => ?_, fun v hv hva ϕ hϕ => ?_, fun v hv hva ϕ₀ => ?_⟩
  · beta_reduce
    rw [Finset.sum_congr rfl fun i hi => (h i hi).1 ϕ hϕ]
    exact Finset.sum_comm
  · exact FixedFun.sum s fun i hi => (h i hi).2.1 v hv
  · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hϕ
    exact (h i hi).2.2.1 v hv hva ϕ hne
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2.2.2 v hv hva ϕ₀

private theorem l44_isWeldDecomp_single {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {a v : Fin m} {G : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hv : v ∈ H.comp a) (hG : FixedFun H a v G)
    (h3 : v ≠ a → ∀ ϕ, G ϕ ≠ 0 → CrossesWeld H ϕ a v)
    (h4 : v ≠ a → ∀ ϕ₀ : Fin m → Pt n,
      ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a v \ {v}, ϕ w = ϕ₀ w),
        ((condDist ℓ H B F ϕ : ℝ) : ℂ) • G ϕ = 0) :
    IsWeldDecomp ℓ H B F a G (fun w ϕ => if w = v then G ϕ else 0) := by
  refine ⟨fun ϕ _ => ?_, fun w _ => ?_, fun w _ hwa ϕ hϕ => ?_, fun w _ hwa ϕ₀ => ?_⟩
  · rw [Finset.sum_ite_eq' (H.comp a) v, ite_eq_left hv]
  · by_cases hw : w = v
    · subst hw
      simpa using hG
    · simpa [hw] using FixedFun.zero (X := X) H a w
  · by_cases hw : w = v
    · subst hw
      simp only [ite_true] at hϕ
      exact h3 hwa ϕ hϕ
    · simp [hw] at hϕ
  · by_cases hw : w = v
    · subst hw
      simpa using h4 hwa ϕ₀
    · simp [hw]

/-- A vertex of the component of `a` is not in the component of a vertex outside it. -/
theorem not_mem_comp_of_mem_comp {H : AbsForest n m} {a c z : Fin m} (hc : c ∉ H.comp a)
    (hz : z ∈ H.comp a) : z ∉ H.comp c := by
  intro hz'
  have h1 : H.comp c = H.comp a := (comp_eq_of_mem hz').symm.trans (comp_eq_of_mem hz)
  exact hc (h1 ▸ mem_comp_self H c)

/-- Two assignments have the same outside of the component of `c` iff they agree off it. -/
theorem outside_eq_iff {H : AbsForest n m} {c : Fin m} {ϕ ψ : Fin m → Pt n} :
    outside H c ϕ = outside H c ψ ↔ ∀ w ∉ H.comp c, ϕ w = ψ w := by
  constructor
  · intro h w hw
    have := congrFun h w
    simp only [outside, ite_eq_right hw] at this
    exact Option.some_injective _ this
  · intro h
    funext w
    simp only [outside]
    split_ifs with hw
    · rfl
    · rw [h w hw]

/-- Multiplication by a function of the assignment on the component of `a` keeps the coefficient
space of every other component. -/
theorem smul_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)} {a c : Fin m}
    (hc : c ∉ H.comp a) (θ : (Fin m → Pt n) → ℂ)
    (hθ : ∀ ϕ ϕ', (∀ z ∈ H.comp a, ϕ z = ϕ' z) → θ ϕ = θ ϕ')
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ compCoef H F c X) :
    (fun ϕ => θ ϕ • g ϕ) ∈ compCoef H F c X := by
  obtain ⟨θ', hθ'⟩ : ∃ θ' : (Fin m → Option (Pt n)) → ℂ, ∀ ϕ, θ ϕ = θ' (outside H c ϕ) := by
    refine ⟨fun o => if h : ∃ ϕ, outside H c ϕ = o then θ h.choose else 0, fun ϕ => ?_⟩
    have hex : ∃ ϕ', outside H c ϕ' = outside H c ϕ := ⟨ϕ, rfl⟩
    beta_reduce
    rw [dite_eq_left hex]
    exact hθ _ _ fun z hz =>
      (outside_eq_iff.1 hex.choose_spec z (not_mem_comp_of_mem_comp hc hz)).symm
  have : (fun ϕ => θ ϕ • g ϕ) = fun ϕ => θ' (outside H c ϕ) • g ϕ :=
    funext fun ϕ => by rw [hθ' ϕ]
  rw [this]
  exact compCoef_smul_outside θ' hg

/-- Composition with a map acting on the component of `a` only keeps the coefficient space of
every other component. -/
private theorem l44_comp_mem_compCoef {H : AbsForest n m} {F : Finset (Fin m)} {a c : Fin m}
    (hc : c ∉ H.comp a) (ρ : (Fin m → Pt n) → Fin m → Pt n)
    (hρ1 : ∀ ϕ, ∀ z ∉ H.comp a, ρ ϕ z = ϕ z)
    (hρ2 : ∀ ϕ ϕ', (∀ w ∈ H.comp a, ϕ w = ϕ' w) → ∀ z ∈ H.comp a, ρ ϕ z = ρ ϕ' z)
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ compCoef H F c X) :
    g ∘ ρ ∈ compCoef H F c X := by
  refine compCoef_comp ρ (fun ϕ z hz => hρ1 ϕ z fun hz' => not_mem_comp_of_mem_comp hc hz' hz)
    (fun ϕ ψ h => ?_) hg
  rw [outside_eq_iff] at h ⊢
  intro z hz
  by_cases hza : z ∈ H.comp a
  · exact hρ2 ϕ ψ (fun w hw => h w (not_mem_comp_of_mem_comp hc hw)) z hza
  · rw [hρ1 ϕ z hza, hρ1 ψ z hza, h z hz]

/-- A function determined by the fixed data of `u` and the outside of the component of `c` is a
function of them. -/
theorem fixedFun_of_det {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (h : ∀ ϕ ϕ', fixedData H ϕ u = fixedData H ϕ' u → outside H c ϕ = outside H c ϕ' →
      f ϕ = f ϕ') : FixedFun H c u f := by
  refine ⟨fun w o => if hx : ∃ ϕ, fixedData H ϕ u = w ∧ outside H c ϕ = o then f hx.choose
    else 0, fun ϕ => ?_⟩
  have hx : ∃ ϕ', fixedData H ϕ' u = fixedData H ϕ u ∧ outside H c ϕ' = outside H c ϕ :=
    ⟨ϕ, rfl, rfl⟩
  beta_reduce
  rw [dite_eq_left hx]
  exact (h _ _ hx.choose_spec.1 hx.choose_spec.2).symm

/-- A function of the fixed data of `u` and the outside of the component of `c` takes equal values
at assignments with equal fixed data and outside. -/
theorem FixedFun.apply_eq {H : AbsForest n m} {c u : Fin m}
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : FixedFun H c u f) {ϕ ϕ' : Fin m → Pt n}
    (h1 : fixedData H ϕ u = fixedData H ϕ' u) (h2 : outside H c ϕ = outside H c ϕ') :
    f ϕ = f ϕ' := by
  obtain ⟨h, hh⟩ := hf
  rw [hh, hh, h1, h2]

/-- The fixed data of `u` determines the assignment on the fixed set of `u`. -/
private theorem l44_eq_of_fixedData_eq {H : AbsForest n m} {ϕ ϕ' : Fin m → Pt n} {u z : Fin m}
    (hz : z ∈ fixSet H ϕ u) (h : fixedData H ϕ u = fixedData H ϕ' u) : ϕ z = ϕ' z := by
  have := congrArg (fun W : FixedData n m => W.2 z) h
  simp only [fixedData, hz, ite_true] at this
  by_cases hz' : z ∈ fixSet H ϕ' u
  · simp only [hz', ite_true, Option.some.injEq] at this
    exact this
  · simp [hz'] at this

/-- A neighbor of a vertex of the tree component of `u` is in the fixed set of `u`. -/
private theorem l44_mem_fixSet_of_adj {H : AbsForest n m} {ϕ : Fin m → Pt n} {u w z : Fin m}
    (hw : w ∈ treeComp H ϕ u) (h : H.graph.Adj w z) : z ∈ fixSet H ϕ u := by
  simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨w, hw, h⟩

private theorem l44_mem_fixSet_self (H : AbsForest n m) (ϕ : Fin m → Pt n) (u : Fin m) :
    u ∈ fixSet H ϕ u :=
  treeComp_subset_fixSet H ϕ u (mem_treeComp_self H ϕ u)

/-- The sum map `(h_u)_u ↦ ∑_{u ∈ U} h_u(W^fix_u)` on scalar functions. -/
private def l44_sumMap (H : AbsForest n m) (U : Finset (Fin m)) :
    (Fin m → FixedData n m → ℂ) →ₗ[ℂ] ((Fin m → Pt n) → ℂ) where
  toFun h ϕ := ∑ u ∈ U, h u (fixedData H ϕ u)
  map_add' h h' := by
    funext ϕ
    simp [Finset.sum_add_distrib]
  map_smul' c h := by
    funext ϕ
    simp [Finset.mul_sum]

private theorem l44_exists_rightInv (H : AbsForest n m) (U : Finset (Fin m)) :
    ∃ R : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] (Fin m → FixedData n m → ℂ),
      ∀ s ∈ LinearMap.range (l44_sumMap H U), l44_sumMap H U (R s) = s := by
  obtain ⟨g, hg⟩ := (l44_sumMap H U).rangeRestrict.exists_rightInverse_of_surjective
    (l44_sumMap H U).range_rangeRestrict
  obtain ⟨R, hR⟩ := LinearMap.exists_extend g
  refine ⟨R, fun s hs => ?_⟩
  have h1 : R s = g ⟨s, hs⟩ := by
    rw [← hR]
    rfl
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨s, hs⟩)
  rw [h1]
  exact h2

/-- The assignment `ψ` on `U` and `ϕ` elsewhere. -/
private def l44_pin (U : Finset (Fin m)) (ϕ ψ : Fin m → Pt n) : Fin m → Pt n :=
  fun z => if z ∈ U then ψ z else ϕ z

/-- The extraction of the `u`-term of a coefficient function of `S_{i,∅}`, through a fixed right
inverse `R` of the sum map; it acts on the coordinates of `U` only. -/
private def l44_extract (H : AbsForest n m) (U : Finset (Fin m))
    (R : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] (Fin m → FixedData n m → ℂ)) (u : Fin m)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) : (Fin m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => ∑ ψ, R (fun ψ' => if ψ' = ψ then 1 else 0) u (fixedData H ϕ u) • f (l44_pin U ϕ ψ)

private theorem l44_extract_fixedFun (H : AbsForest n m) (a u : Fin m)
    (R : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] (Fin m → FixedData n m → ℂ))
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    FixedFun H a u (l44_extract H (H.comp a) R u f) := by
  refine fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_
  simp only [l44_extract, h1]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  congr 2
  funext z
  simp only [l44_pin]
  split_ifs with hz
  · rfl
  · exact outside_eq_iff.1 h2 z hz

private theorem l44_sum_extract {H : AbsForest n m} {F : Finset (Fin m)} {a : Fin m}
    (hF : ¬ (F ∩ H.comp a).Nonempty)
    {R : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] (Fin m → FixedData n m → ℂ)}
    (hR : ∀ s ∈ LinearMap.range (l44_sumMap H (H.comp a)), l44_sumMap H (H.comp a) (R s) = s)
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F a X)
    (ϕ : Fin m → Pt n) : ∑ u ∈ H.comp a, l44_extract H (H.comp a) R u f ϕ = f ϕ := by
  obtain ⟨g, hg, hfg⟩ := (mem_compCoef_of_not_nonempty hF).1 hf
  choose h hh using hg
  ext x
  set s : (Fin m → Pt n) → ℂ := fun ψ => f (l44_pin (H.comp a) ϕ ψ) x with hs
  have hsr : s ∈ LinearMap.range (l44_sumMap H (H.comp a)) := by
    refine ⟨fun u w => h u w (outside H a ϕ) x, funext fun ψ => ?_⟩
    simp only [l44_sumMap, LinearMap.coe_mk, AddHom.coe_mk, hs]
    rw [hfg, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e1 : fixedData H (l44_pin (H.comp a) ϕ ψ) u = fixedData H ψ u := by
      refine fixedData_congr fun v hv => ?_
      rw [comp_eq_of_mem hu] at hv
      simp only [l44_pin, hv, ite_true]
    have e2 : outside H a (l44_pin (H.comp a) ϕ ψ) = outside H a ϕ := by
      refine outside_eq_iff.2 fun w hw => ?_
      simp only [l44_pin, hw, ite_false]
    rw [hh u, e1, e2]
  have key := congrFun (hR s hsr) ϕ
  have hδ : s = ∑ ψ, s ψ • (fun ψ' => if ψ' = ψ then (1 : ℂ) else 0) := by
    funext ψ'
    simp [Finset.sum_apply]
  have hRs : ∀ u w, R s u w = ∑ ψ, s ψ * R (fun ψ' => if ψ' = ψ then 1 else 0) u w := by
    intro u w
    conv_lhs => rw [hδ]
    simp [map_sum, map_smul, Finset.sum_apply]
  simp only [l44_sumMap, LinearMap.coe_mk, AddHom.coe_mk, hRs] at key
  have hϕ : l44_pin (H.comp a) ϕ ϕ = ϕ := by
    funext z
    simp only [l44_pin]
    split_ifs <;> rfl
  simp only [l44_extract, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show f ϕ x = s ϕ by rw [hs]; simp only [hϕ], ← key]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ψ _ => ?_
  rw [hs, mul_comm]

/-- The extraction acts on the component of `a` only, so it keeps the coefficient spaces of the
other components. -/
private theorem l44_extract_mem {H : AbsForest n m} {F : Finset (Fin m)} {a c u : Fin m}
    (hu : u ∈ H.comp a) (hc : c ∉ H.comp a)
    (R : ((Fin m → Pt n) → ℂ) →ₗ[ℂ] (Fin m → FixedData n m → ℂ))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ compCoef H F c X) :
    l44_extract H (H.comp a) R u f ∈ compCoef H F c X := by
  have : l44_extract H (H.comp a) R u f = ∑ ψ, fun ϕ =>
      R (fun ψ' => if ψ' = ψ then 1 else 0) u (fixedData H ϕ u) •
        (f ∘ fun ϕ => l44_pin (H.comp a) ϕ ψ) ϕ := by
    funext ϕ
    simp only [l44_extract, Finset.sum_apply, Function.comp]
  rw [this]
  refine Submodule.sum_mem _ fun ψ _ => smul_mem_compCoef hc _ (fun ϕ ϕ' h => ?_) ?_
  · rw [fixedData_congr (u := u) fun v hv => h v (by rwa [comp_eq_of_mem hu] at hv)]
  · refine l44_comp_mem_compCoef hc _ (fun ϕ z hz => ?_) (fun ϕ ϕ' _ z hz => ?_) hf
    · simp only [l44_pin, hz, ite_false]
    · simp only [l44_pin, hz, ite_true]

/-- A vertex of `C` closest to `a` (`a` if `C` is empty). -/
private def l44_top (H : AbsForest n m) (a : Fin m) (C : Finset (Fin m)) : Fin m :=
  if h : C.Nonempty then (C.exists_min_image (H.graph.dist a) h).choose else a

private theorem l44_top_spec (H : AbsForest n m) (a : Fin m) (ϕ : Fin m → Pt n) (u : Fin m) :
    l44_top H a (treeComp H ϕ u) ∈ treeComp H ϕ u ∧ ∀ z ∈ treeComp H ϕ u,
      H.graph.dist a (l44_top H a (treeComp H ϕ u)) ≤ H.graph.dist a z := by
  have h : (treeComp H ϕ u).Nonempty := ⟨u, mem_treeComp_self H ϕ u⟩
  rw [l44_top, dite_eq_left h]
  exact ((treeComp H ϕ u).exists_min_image _ h).choose_spec

/-- The part of `g` where `v` is the vertex of the tree component of `u` closest to `a`. -/
private def l44_split (H : AbsForest n m) (a u : Fin m)
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) (v : Fin m) :
    (Fin m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => if l44_top H a (treeComp H ϕ u) = v then g ϕ else 0

omit [Fintype X] in
private theorem l44_sum_split {H : AbsForest n m} {a u : Fin m} (hu : u ∈ H.comp a)
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) (ϕ : Fin m → Pt n) :
    ∑ v ∈ H.comp a, l44_split H a u g v ϕ = g ϕ := by
  simp only [l44_split]
  rw [Finset.sum_ite_eq (H.comp a), ite_eq_left]
  have h2 := fixSet_subset_comp H ϕ u (treeComp_subset_fixSet H ϕ u (l44_top_spec H a ϕ u).1)
  rwa [comp_eq_of_mem hu] at h2

private theorem l44_split_fixedFun {H : AbsForest n m} {a u v : Fin m}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H a u g) :
    FixedFun H a v (l44_split H a u g v) := by
  have key : ∀ ϕ ϕ', fixedData H ϕ v = fixedData H ϕ' v → outside H a ϕ = outside H a ϕ' →
      l44_top H a (treeComp H ϕ u) = v → l44_top H a (treeComp H ϕ' u) = v ∧ g ϕ = g ϕ' := by
    intro ϕ ϕ' h1 h2 ht
    have hv : v ∈ treeComp H ϕ u := by
      rw [← ht]
      exact (l44_top_spec H a ϕ u).1
    have e1 : treeComp H ϕ v = treeComp H ϕ u := treeComp_eq_of_mem hv
    have e1' : treeComp H ϕ v = treeComp H ϕ' v := congrArg Prod.fst h1
    have hu' : u ∈ treeComp H ϕ' v := by
      rw [← e1', e1]
      exact mem_treeComp_self H ϕ u
    have e2 : treeComp H ϕ' u = treeComp H ϕ' v := treeComp_eq_of_mem hu'
    have e3 : treeComp H ϕ' u = treeComp H ϕ u := by rw [e2, ← e1', e1]
    refine ⟨by rw [e3, ht], FixedFun.apply_eq hg ?_ h2⟩
    rw [← fixedData_eq_of_mem hv, h1, fixedData_eq_of_mem hu']
  refine fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_
  simp only [l44_split]
  by_cases ht : l44_top H a (treeComp H ϕ u) = v
  · obtain ⟨ht', hg'⟩ := key ϕ ϕ' h1 h2 ht
    rw [ite_eq_left ht, ite_eq_left ht', hg']
  · have ht' : ¬ l44_top H a (treeComp H ϕ' u) = v := fun ht' =>
      ht (key ϕ' ϕ h1.symm h2.symm ht').1
    rw [ite_eq_right ht, ite_eq_right ht']

omit [Fintype X] in
/-- Where the split part at `v ≠ a` is nonzero, the parent edge of `v` is a weld. -/
private theorem l44_split_weld {H : AbsForest n m} {a u v p : Fin m}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} {ϕ : Fin m → Pt n} (hp : IsParent H a p v)
    (h : l44_split H a u g v ϕ ≠ 0) : ϕ p ∈ weldPts n ∧ ϕ v ∈ weldPts n := by
  simp only [l44_split] at h
  have ht : l44_top H a (treeComp H ϕ u) = v := by
    by_contra ht
    exact h (ite_eq_right ht)
  have hv : v ∈ treeComp H ϕ u := by
    rw [← ht]
    exact (l44_top_spec H a ϕ u).1
  by_contra hw
  have hadj : (treeGraph H ϕ).Adj v p :=
    treeGraph_adj_of hp.1.symm fun h' => hw ⟨h'.2, h'.1⟩
  have hp' : p ∈ treeComp H ϕ u := by
    rw [← treeComp_eq_of_mem hv]
    simp only [treeComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hadj.reachable
  have h1 := (l44_top_spec H a ϕ u).2 p hp'
  rw [ht] at h1
  have := hp.2
  omega

omit [Fintype X] in
private theorem l44_split_eq_zero {H : AbsForest n m} {a u v : Fin m}
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) (h : H.graph.dist a u < H.graph.dist a v)
    (ϕ : Fin m → Pt n) : l44_split H a u g v ϕ = 0 := by
  simp only [l44_split]
  refine ite_eq_right fun ht => ?_
  have h1 := (l44_top_spec H a ϕ u).2 u (mem_treeComp_self H ϕ u)
  rw [ht] at h1
  omega

private theorem l44_split_mem {H : AbsForest n m} {F : Finset (Fin m)} {a c u v : Fin m}
    (hu : u ∈ H.comp a) (hc : c ∉ H.comp a) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : g ∈ compCoef H F c X) : l44_split H a u g v ∈ compCoef H F c X := by
  have : l44_split H a u g v =
      fun ϕ => (if l44_top H a (treeComp H ϕ u) = v then (1 : ℂ) else 0) • g ϕ := by
    funext ϕ
    simp only [l44_split, ite_smul, one_smul, zero_smul]
  rw [this]
  refine smul_mem_compCoef hc _ (fun ϕ ϕ' h => ?_) hg
  have e : treeComp H ϕ u = treeComp H ϕ' u :=
    congrArg Prod.fst (fixedData_congr fun w hw => h w (by rwa [comp_eq_of_mem hu] at hw))
  rw [e]

/-! Subtree weights and fiber averages -/

/-- The weight of the edges touching `D` and the boundary indicator on `D`. -/
private def l44_wt (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (D : Finset (Fin m))
    (ψ : Fin m → Pt n) : ℝ :=
  (if ∀ z ∈ D, ψ z ∉ B then 1 else 0) *
    ∏ p ∈ H.edges.filter (fun p => p.1 ∈ D ∨ p.2.2 ∈ D), kappa ℓ p.2.1 (ψ p.1) (ψ p.2.2)

/-- The complementary weight. -/
private def l44_cwt (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F D : Finset (Fin m))
    (ψ : Fin m → Pt n) : ℝ :=
  (if ∀ z ∉ D, (ψ z ∈ B ↔ z ∈ F) then 1 else 0) *
    ∏ p ∈ H.edges.filter (fun p => ¬ (p.1 ∈ D ∨ p.2.2 ∈ D)), kappa ℓ p.2.1 (ψ p.1) (ψ p.2.2)

private theorem l44_wt_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (D : Finset (Fin m))
    (ψ : Fin m → Pt n) : 0 ≤ l44_wt ℓ H B D ψ :=
  mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _)

private theorem l44_adj_of_mem_edges {H : AbsForest n m} {p : Fin m × Color × Fin m}
    (hp : p ∈ H.edges) : H.graph.Adj p.1 p.2.2 := by
  simp only [AbsForest.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [AbsForest.graph, SimpleGraph.fromRel_adj]
  exact ⟨hp.2.ne, Or.inl ⟨p.2.1, hp.1⟩⟩

private theorem l44_wt_congr {H : AbsForest n m} {B : Finset (Pt n)} {D S : Finset (Fin m)}
    (hDS : D ⊆ S) (hS : ∀ z z', z ∈ D → H.graph.Adj z z' → z' ∈ S) {ψ ψ' : Fin m → Pt n}
    (h : ∀ z ∈ S, ψ z = ψ' z) : l44_wt ℓ H B D ψ = l44_wt ℓ H B D ψ' := by
  have e : (∀ z ∈ D, ψ z ∉ B) ↔ (∀ z ∈ D, ψ' z ∉ B) :=
    forall₂_congr fun z hz => by rw [h z (hDS hz)]
  unfold l44_wt
  simp only [e]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  have hadj := l44_adj_of_mem_edges hp1
  rcases hp2 with h1 | h1
  · rw [h p.1 (hDS h1), h p.2.2 (hS _ _ h1 hadj)]
  · rw [h p.2.2 (hDS h1), h p.1 (hS _ _ h1 hadj.symm)]

private theorem l44_cwt_congr {H : AbsForest n m} {B : Finset (Pt n)} {F D : Finset (Fin m)}
    {ψ ψ' : Fin m → Pt n} (h : ∀ z ∉ D, ψ z = ψ' z) :
    l44_cwt ℓ H B F D ψ = l44_cwt ℓ H B F D ψ' := by
  have e : (∀ z ∉ D, (ψ z ∈ B ↔ z ∈ F)) ↔ (∀ z ∉ D, (ψ' z ∈ B ↔ z ∈ F)) :=
    forall₂_congr fun z hz => by rw [h z hz]
  unfold l44_cwt
  simp only [e]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨-, hp2⟩ := Finset.mem_filter.1 hp
  rw [h p.1 fun h' => hp2 (Or.inl h'), h p.2.2 fun h' => hp2 (Or.inr h')]

private theorem l44_bd_refWeight_eq {H : AbsForest n m} {B : Finset (Pt n)}
    {F D : Finset (Fin m)} (hFD : Disjoint F D) (ψ : Fin m → Pt n) :
    (if bdSet B ψ = F then refWeight ℓ H ψ else 0) =
      l44_wt ℓ H B D ψ * l44_cwt ℓ H B F D ψ := by
  have e : bdSet B ψ = F ↔ (∀ z ∈ D, ψ z ∉ B) ∧ ∀ z ∉ D, (ψ z ∈ B ↔ z ∈ F) := by
    rw [Finset.ext_iff]
    simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun z hz hB => Finset.disjoint_left.1 hFD ((h z).1 hB) hz, fun z _ => h z⟩
    · rintro ⟨h1, h2⟩ z
      by_cases hz : z ∈ D
      · exact ⟨fun hB => absurd hB (h1 z hz),
          fun hF => absurd hz (Finset.disjoint_left.1 hFD hF)⟩
      · exact h2 z hz
  have hrw : refWeight ℓ H ψ =
      (∏ p ∈ H.edges.filter (fun p => p.1 ∈ D ∨ p.2.2 ∈ D),
        kappa ℓ p.2.1 (ψ p.1) (ψ p.2.2)) *
      ∏ p ∈ H.edges.filter (fun p => ¬ (p.1 ∈ D ∨ p.2.2 ∈ D)),
        kappa ℓ p.2.1 (ψ p.1) (ψ p.2.2) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  unfold l44_wt l44_cwt
  by_cases h1 : ∀ z ∈ D, ψ z ∉ B
  · by_cases h2 : ∀ z ∉ D, (ψ z ∈ B ↔ z ∈ F)
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, hrw]
      ring
    · rw [ite_eq_right fun h => h2 (e.1 h).2, ite_eq_right h2]
      ring
  · rw [ite_eq_right fun h => h1 (e.1 h).1, ite_eq_right h1]
    ring

private theorem l44_condDist_eq {H : AbsForest n m} {B : Finset (Pt n)}
    {F D : Finset (Fin m)} (hFD : Disjoint F D) (ψ : Fin m → Pt n) :
    condDist ℓ H B F ψ = l44_wt ℓ H B D ψ * l44_cwt ℓ H B F D ψ /
      ∑ ψ', (if bdSet B ψ' = F then refWeight ℓ H ψ' else 0) := by
  unfold condDist
  rw [l44_bd_refWeight_eq hFD ψ]

/-- The assignment `y` on `D` and `ϕ` elsewhere. -/
private def l44_mergeS (D : Finset (Fin m)) (ϕ : Fin m → Pt n) (y : D → Pt n) : Fin m → Pt n :=
  fun z => if h : z ∈ D then y ⟨z, h⟩ else ϕ z

private theorem l44_mergeS_congr {D : Finset (Fin m)} {ϕ ϕ' : Fin m → Pt n}
    (h : ∀ z ∉ D, ϕ z = ϕ' z) (y : D → Pt n) : l44_mergeS D ϕ y = l44_mergeS D ϕ' y := by
  funext z
  simp only [l44_mergeS]
  split_ifs with hz
  · rfl
  · exact h z hz

private theorem l44_sum_fiber_eq {M : Type*} [AddCommMonoid M] (D : Finset (Fin m))
    (ϕ₀ : Fin m → Pt n) (G : (Fin m → Pt n) → M) :
    ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w), G ϕ =
      ∑ y : D → Pt n, G (l44_mergeS D ϕ₀ y) := by
  symm
  refine Finset.sum_nbij' (fun y => l44_mergeS D ϕ₀ y) (fun ϕ z => ϕ z.1) ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w hw
    simp [l44_mergeS, hw]
  · intro _ _
    exact Finset.mem_univ _
  · intro y _
    funext z
    simp [l44_mergeS, z.2]
  · intro ϕ hϕ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
    funext z
    simp only [l44_mergeS]
    split_ifs with hz
    · rfl
    · exact (hϕ z hz).symm
  · intro _ _
    rfl

/-- The average of `g` over the assignments on `D`, with the subtree weights. -/
private def l44_avg (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (D : Finset (Fin m))
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) : (Fin m → Pt n) → EuclideanSpace ℂ X :=
  fun ϕ => ∑ y : D → Pt n, ((l44_wt ℓ H B D (l44_mergeS D ϕ y) /
    ∑ y' : D → Pt n, l44_wt ℓ H B D (l44_mergeS D ϕ y') : ℝ) : ℂ) • g (l44_mergeS D ϕ y)

omit [Fintype X] in
private theorem l44_avg_fiber {H : AbsForest n m} {B : Finset (Pt n)} {D : Finset (Fin m)}
    (g : (Fin m → Pt n) → EuclideanSpace ℂ X) {ϕ ϕ' : Fin m → Pt n}
    (h : ∀ z ∉ D, ϕ z = ϕ' z) : l44_avg ℓ H B D g ϕ = l44_avg ℓ H B D g ϕ' := by
  simp only [l44_avg, l44_mergeS_congr h]

omit [Fintype X] in
/-- **The averaged difference has conditional mean zero** on every fiber of the assignment
outside `D` (`condDist` is the subtree weight times a fiber constant). -/
private theorem l44_avg_cond {H : AbsForest n m} {B : Finset (Pt n)} {F D : Finset (Fin m)}
    (hFD : Disjoint F D) (g : (Fin m → Pt n) → EuclideanSpace ℂ X) (ϕ₀ : Fin m → Pt n) :
    ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
      ((condDist ℓ H B F ϕ : ℝ) : ℂ) • (g ϕ - l44_avg ℓ H B D g ϕ) = 0 := by
  have hfib : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
      ((condDist ℓ H B F ϕ : ℝ) : ℂ) • (g ϕ - l44_avg ℓ H B D g ϕ) =
        ((l44_cwt ℓ H B F D ϕ₀ / ∑ ψ', (if bdSet B ψ' = F then refWeight ℓ H ψ' else 0) :
          ℝ) : ℂ) • (((l44_wt ℓ H B D ϕ : ℝ) : ℂ) • (g ϕ - l44_avg ℓ H B D g ϕ₀)) := by
    intro ϕ hϕ
    have hϕ' : ∀ w ∉ D, ϕ w = ϕ₀ w := (Finset.mem_filter.1 hϕ).2
    rw [l44_condDist_eq hFD, l44_cwt_congr hϕ', l44_avg_fiber g hϕ', smul_smul,
      ← Complex.ofReal_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl hfib, ← Finset.smul_sum]
  set W : ℝ := ∑ y : D → Pt n, l44_wt ℓ H B D (l44_mergeS D ϕ₀ y) with hW
  set N := ∑ y : D → Pt n, ((l44_wt ℓ H B D (l44_mergeS D ϕ₀ y) : ℝ) : ℂ) •
    g (l44_mergeS D ϕ₀ y) with hN
  have hA : l44_avg ℓ H B D g ϕ₀ = ((W⁻¹ : ℝ) : ℂ) • N := by
    simp only [l44_avg, hN, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.ofReal_mul, hW]
    congr 2
    ring
  have h1 : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ D, ϕ w = ϕ₀ w),
      ((l44_wt ℓ H B D ϕ : ℝ) : ℂ) • (g ϕ - l44_avg ℓ H B D g ϕ₀) =
        N - ((W : ℝ) : ℂ) • l44_avg ℓ H B D g ϕ₀ := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [l44_sum_fiber_eq D ϕ₀ (fun ϕ => ((l44_wt ℓ H B D ϕ : ℝ) : ℂ) • g ϕ),
      l44_sum_fiber_eq D ϕ₀ (fun ϕ => ((l44_wt ℓ H B D ϕ : ℝ) : ℂ)), hW]
    push_cast
    rfl
  rw [h1, hA, smul_smul]
  rcases eq_or_ne W 0 with hW0 | hW0
  · have hz : ∀ y : D → Pt n, l44_wt ℓ H B D (l44_mergeS D ϕ₀ y) = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => l44_wt_nonneg H B D _).1 hW0 y
        (Finset.mem_univ y)
    have hN0 : N = 0 := Finset.sum_eq_zero fun y _ => by rw [hz y, Complex.ofReal_zero, zero_smul]
    rw [hN0, smul_zero, sub_zero, smul_zero]
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ hW0, Complex.ofReal_one, one_smul, sub_self,
      smul_zero]

omit [Fintype X] in
private theorem l44_avg_ne_zero {H : AbsForest n m} {B : Finset (Pt n)} {D : Finset (Fin m)}
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} {ϕ : Fin m → Pt n}
    (h : l44_avg ℓ H B D g ϕ ≠ 0) : ∃ y : D → Pt n, g (l44_mergeS D ϕ y) ≠ 0 := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, right_ne_zero_of_smul hy⟩

/-- The average acts on the coordinates of `D ⊆ H.comp a` and is weighted by a function of the
component, so it keeps the coefficient spaces of the other components. -/
private theorem l44_avg_mem {H : AbsForest n m} {B : Finset (Pt n)} {F D : Finset (Fin m)}
    {a c : Fin m} (hD : D ⊆ H.comp a) (hc : c ∉ H.comp a)
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ compCoef H F c X) :
    l44_avg ℓ H B D g ∈ compCoef H F c X := by
  have hm : ∀ ϕ ϕ' : Fin m → Pt n, (∀ z ∈ H.comp a, ϕ z = ϕ' z) → ∀ y : D → Pt n,
      ∀ z ∈ H.comp a, l44_mergeS D ϕ y z = l44_mergeS D ϕ' y z := by
    intro ϕ ϕ' h y z hz
    simp only [l44_mergeS]
    split_ifs
    · rfl
    · exact h z hz
  have hw : ∀ ϕ ϕ' : Fin m → Pt n, (∀ z ∈ H.comp a, ϕ z = ϕ' z) → ∀ y : D → Pt n,
      l44_wt ℓ H B D (l44_mergeS D ϕ y) = l44_wt ℓ H B D (l44_mergeS D ϕ' y) :=
    fun ϕ ϕ' h y => l44_wt_congr hD (fun z z' hz hzz' => mem_comp_of_adj (hD hz) hzz')
      (hm ϕ ϕ' h y)
  have : l44_avg ℓ H B D g = ∑ y : D → Pt n, fun ϕ =>
      ((l44_wt ℓ H B D (l44_mergeS D ϕ y) /
        ∑ y' : D → Pt n, l44_wt ℓ H B D (l44_mergeS D ϕ y') : ℝ) : ℂ) •
          (g ∘ fun ϕ => l44_mergeS D ϕ y) ϕ := by
    funext ϕ
    simp only [l44_avg, Finset.sum_apply, Function.comp]
  rw [this]
  refine Submodule.sum_mem _ fun y _ => smul_mem_compCoef hc _ (fun ϕ ϕ' h => ?_) ?_
  · simp only [hw ϕ ϕ' h]
  · refine l44_comp_mem_compCoef hc _ (fun ϕ z hz => ?_) (fun ϕ ϕ' h z hz => hm ϕ ϕ' h y z hz) hg
    simp only [l44_mergeS, dite_eq_right_iff]
    exact fun hz' => absurd (hD hz') hz

omit [Fintype X] in
private theorem l44_mergeS_of_not_mem {D : Finset (Fin m)} {ϕ : Fin m → Pt n} (y : D → Pt n)
    {z : Fin m} (hz : z ∉ D) : l44_mergeS D ϕ y z = ϕ z := by
  simp only [l44_mergeS]
  exact dite_eq_right hz

/-- The averaged split part at `v ≠ a` depends only on the values at `v` and its parent and on the
outside of the component. -/
private theorem l44_avg_split_congr {H : AbsForest n m} {B : Finset (Pt n)} {a u v p : Fin m}
    (hv : v ∈ H.comp a) (hp : IsParent H a p v) {g : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hg : FixedFun H a u g) {ϕ ϕ' : Fin m → Pt n} (hpv : ϕ p = ϕ' p) (hvv : ϕ v = ϕ' v)
    (ho : ∀ z ∉ H.comp a, ϕ z = ϕ' z) :
    l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v) ϕ =
      l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v) ϕ' := by
  have hpD : p ∉ desc H a v \ {v} := fun h => l44_parent_not_mem_desc hp (Finset.mem_sdiff.1 h).1
  have hvD : v ∉ desc H a v \ {v} := fun h =>
    (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self v)
  have hmd : ∀ y : (desc H a v \ {v} : Finset (Fin m)) → Pt n, ∀ z ∈ desc H a v,
      l44_mergeS (desc H a v \ {v}) ϕ y z = l44_mergeS (desc H a v \ {v}) ϕ' y z := by
    intro y z hz
    by_cases hzD : z ∈ desc H a v \ {v}
    · simp only [l44_mergeS, hzD, dite_true]
    · have hzv : z = v := by
        by_contra hzv
        exact hzD (Finset.mem_sdiff.2 ⟨hz, by simpa using hzv⟩)
      rw [l44_mergeS_of_not_mem y hzD, l44_mergeS_of_not_mem y hzD, hzv, hvv]
  have hmo : ∀ y : (desc H a v \ {v} : Finset (Fin m)) → Pt n, ∀ z ∉ H.comp a,
      l44_mergeS (desc H a v \ {v}) ϕ y z = l44_mergeS (desc H a v \ {v}) ϕ' y z := by
    intro y z hz
    have hzD : z ∉ desc H a v \ {v} := fun h => hz (desc_subset_comp (Finset.mem_sdiff.1 h).1)
    rw [l44_mergeS_of_not_mem y hzD, l44_mergeS_of_not_mem y hzD, ho z hz]
  have hwt : ∀ y : (desc H a v \ {v} : Finset (Fin m)) → Pt n,
      l44_wt ℓ H B (desc H a v \ {v}) (l44_mergeS (desc H a v \ {v}) ϕ y) =
        l44_wt ℓ H B (desc H a v \ {v}) (l44_mergeS (desc H a v \ {v}) ϕ' y) := by
    intro y
    refine l44_wt_congr Finset.sdiff_subset (fun z z' hz hzz' => ?_) (hmd y)
    by_contra hz'
    exact (Finset.mem_sdiff.1 hz).2
      (Finset.mem_singleton.2 (eq_of_adj_desc hv (Finset.mem_sdiff.1 hz).1 hz' hzz'.symm).1)
  have hsp : ∀ y : (desc H a v \ {v} : Finset (Fin m)) → Pt n,
      l44_split H a u g v (l44_mergeS (desc H a v \ {v}) ϕ y) =
        l44_split H a u g v (l44_mergeS (desc H a v \ {v}) ϕ' y) := by
    intro y
    by_cases hw : ϕ p ∈ weldPts n ∧ ϕ v ∈ weldPts n
    · have hw' : l44_mergeS (desc H a v \ {v}) ϕ y p ∈ weldPts n ∧
          l44_mergeS (desc H a v \ {v}) ϕ y v ∈ weldPts n := by
        rw [l44_mergeS_of_not_mem y hpD, l44_mergeS_of_not_mem y hvD]
        exact hw
      refine FixedFun.apply_eq (l44_split_fixedFun hg) ?_ (outside_eq_iff.2 (hmo y))
      refine (l44_fixedData_eq_of_eqOn_desc hv hp hw' ?_ (fun z hz => (hmd y z hz).symm)
        (fun z hz => (hmo y z hz).symm)).symm
      rw [l44_mergeS_of_not_mem y hpD, l44_mergeS_of_not_mem y hpD, hpv]
    · have h0 : ∀ ψ : Fin m → Pt n, ψ p = ϕ p → ψ v = ϕ v → l44_split H a u g v ψ = 0 := by
        intro ψ h1 h2
        by_contra hne
        have := l44_split_weld hp hne
        rw [h1, h2] at this
        exact hw this
      rw [h0 _ (l44_mergeS_of_not_mem y hpD) (l44_mergeS_of_not_mem y hvD),
        h0 _ (by rw [l44_mergeS_of_not_mem y hpD, hpv])
          (by rw [l44_mergeS_of_not_mem y hvD, hvv])]
  simp only [l44_avg, hwt, hsp]

/-- The averaged split part at `v ≠ a` is a function of the fixed data of `v` and also of the
fixed data of its parent. -/
private theorem l44_avg_split_fixedFun {H : AbsForest n m} {B : Finset (Pt n)}
    {a u v p : Fin m} (hv : v ∈ H.comp a) (hp : IsParent H a p v)
    {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H a u g) :
    FixedFun H a v (l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v)) ∧
      FixedFun H a p (l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v)) := by
  constructor
  · refine fixedFun_of_det fun ϕ ϕ' h1 h2 =>
      l44_avg_split_congr hv hp hg ?_ ?_ (outside_eq_iff.1 h2)
    · exact l44_eq_of_fixedData_eq (l44_mem_fixSet_of_adj (mem_treeComp_self H ϕ v) hp.1.symm) h1
    · exact l44_eq_of_fixedData_eq (l44_mem_fixSet_self H ϕ v) h1
  · refine fixedFun_of_det fun ϕ ϕ' h1 h2 =>
      l44_avg_split_congr hv hp hg ?_ ?_ (outside_eq_iff.1 h2)
    · exact l44_eq_of_fixedData_eq (l44_mem_fixSet_self H ϕ p) h1
    · exact l44_eq_of_fixedData_eq (l44_mem_fixSet_of_adj (mem_treeComp_self H ϕ p) hp.1) h1

omit [Fintype X] in
private theorem l44_avg_split_weld {H : AbsForest n m} {B : Finset (Pt n)} {a u v p : Fin m}
    (hp : IsParent H a p v) {g : (Fin m → Pt n) → EuclideanSpace ℂ X} {ϕ : Fin m → Pt n}
    (h : l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v) ϕ ≠ 0) :
    ϕ p ∈ weldPts n ∧ ϕ v ∈ weldPts n := by
  have hpD : p ∉ desc H a v \ {v} := fun h => l44_parent_not_mem_desc hp (Finset.mem_sdiff.1 h).1
  have hvD : v ∉ desc H a v \ {v} := fun h =>
    (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self v)
  obtain ⟨y, hy⟩ := l44_avg_ne_zero h
  have := l44_split_weld hp hy
  rwa [l44_mergeS_of_not_mem y hpD, l44_mergeS_of_not_mem y hvD] at this

/-- **Decomposition of a function of one fixed data** [WT26, proof of Lemma 4.4], by induction on
the depth: split by the vertex of the tree component closest to the root, subtract the
subtree-weighted fiber average, and recurse at the parent. The terms are obtained by operations
acting on the component only, so they keep the coefficient spaces of the other components. -/
private theorem l44_decomp_fixed {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} (hF : Disjoint F (H.comp a)) :
    ∀ (d : ℕ) (u : Fin m), u ∈ H.comp a → H.graph.dist a u = d →
      ∀ g : (Fin m → Pt n) → EuclideanSpace ℂ X, FixedFun H a u g →
        ∃ fv, IsWeldDecomp ℓ H B F a g fv ∧
          ∀ c, c ∉ H.comp a → g ∈ compCoef H F c X → ∀ w, fv w ∈ compCoef H F c X := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro u hu hud g hg
  have hv : ∀ v ∈ H.comp a, ∃ fvv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X,
      IsWeldDecomp ℓ H B F a (l44_split H a u g v) fvv ∧
        ∀ c, c ∉ H.comp a → g ∈ compCoef H F c X → ∀ w, fvv w ∈ compCoef H F c X := by
    intro v hv
    by_cases hva : v = a
    · refine ⟨fun w ϕ => if w = v then l44_split H a u g v ϕ else 0,
        l44_isWeldDecomp_single hv (l44_split_fixedFun hg) (fun h => absurd hva h)
          (fun h => absurd hva h), fun c hc hgc w => ?_⟩
      beta_reduce
      by_cases hw : w = v
      · rw [show (fun ϕ => if w = v then l44_split H a u g v ϕ else 0) = l44_split H a u g v
          from funext fun ϕ => ite_eq_left hw]
        exact l44_split_mem hu hc hgc
      · rw [show (fun ϕ => if w = v then l44_split H a u g v ϕ else 0) = 0
          from funext fun ϕ => ite_eq_right hw]
        exact Submodule.zero_mem _
    by_cases hdist : H.graph.dist a v ≤ H.graph.dist a u
    · obtain ⟨p, hp⟩ := l44_exists_isParent hv hva
      have hDsub : desc H a v \ {v} ⊆ H.comp a := Finset.sdiff_subset.trans desc_subset_comp
      have hFD : Disjoint F (desc H a v \ {v}) := hF.mono_right hDsub
      have hpa : p ∈ H.comp a := mem_comp_of_adj hv hp.1.symm
      obtain ⟨hfv, hfp⟩ := l44_avg_split_fixedFun (ℓ := ℓ) (B := B) hv hp hg
      have hlt : H.graph.dist a p < d := by
        have := hp.2
        omega
      obtain ⟨fv', hfv'1, hfv'2⟩ := IH _ hlt p hpa rfl _ hfp
      obtain ⟨G, hG_def⟩ : ∃ G : (Fin m → Pt n) → EuclideanSpace ℂ X, G = fun ϕ =>
          l44_split H a u g v ϕ - l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v) ϕ :=
        ⟨_, rfl⟩
      have hG : IsWeldDecomp ℓ H B F a G (fun w ϕ => if w = v then G ϕ else 0) := by
        refine l44_isWeldDecomp_single hv ?_ (fun _ ϕ hϕ => ?_) (fun _ ϕ₀ => ?_)
        · refine fixedFun_of_det fun ϕ ϕ' h1 h2 => ?_
          rw [hG_def]
          beta_reduce
          rw [FixedFun.apply_eq (l44_split_fixedFun hg) h1 h2,
            FixedFun.apply_eq hfv h1 h2]
        · refine ⟨p, hp, ?_⟩
          by_cases h1 : l44_split H a u g v ϕ = 0
          · have h2 : l44_avg ℓ H B (desc H a v \ {v}) (l44_split H a u g v) ϕ ≠ 0 := by
              intro h2
              apply hϕ
              rw [hG_def]
              beta_reduce
              rw [h1, h2, sub_zero]
            exact l44_avg_split_weld hp h2
          · exact l44_split_weld hp h1
        · rw [hG_def]
          exact l44_avg_cond hFD _ ϕ₀
      refine ⟨(fun w ϕ => if w = v then G ϕ else 0) + fv',
        l44_isWeldDecomp_congr (IsWeldDecomp.add hG hfv'1) fun ϕ => ?_, fun c hc hgc w => ?_⟩
      · rw [Pi.add_apply, hG_def, sub_add_cancel]
      have hs := l44_split_mem (v := v) hu hc hgc
      have ha := l44_avg_mem (ℓ := ℓ) (B := B) hDsub hc hs
      have hGc : G ∈ compCoef H F c X := by
        rw [hG_def]
        exact Submodule.sub_mem _ hs ha
      rw [Pi.add_apply]
      refine Submodule.add_mem _ ?_ (hfv'2 c hc ha w)
      by_cases hw : w = v
      · rw [show (fun ϕ => if w = v then G ϕ else 0) = G from funext fun ϕ => ite_eq_left hw]
        exact hGc
      · rw [show (fun ϕ => if w = v then G ϕ else 0) = 0 from funext fun ϕ => ite_eq_right hw]
        exact Submodule.zero_mem _
    · refine ⟨fun _ _ => 0, l44_isWeldDecomp_congr (l44_isWeldDecomp_zero H B F a)
        fun ϕ => (l44_split_eq_zero g (by omega) ϕ).symm, fun _ _ _ _ => Submodule.zero_mem _⟩
  choose! fvv hfvv1 hfvv2 using hv
  refine ⟨fun w ϕ => ∑ v ∈ H.comp a, fvv v w ϕ,
    l44_isWeldDecomp_congr (l44_isWeldDecomp_sum _ hfvv1) (l44_sum_split hu g),
    fun c hc hgc w => ?_⟩
  have : (fun ϕ => ∑ v ∈ H.comp a, fvv v w ϕ) = ∑ v ∈ H.comp a, fvv v w := by
    funext ϕ
    simp only [Finset.sum_apply]
  beta_reduce
  rw [this]
  exact Submodule.sum_mem _ fun v hv => hfvv2 v hv c hc hgc w

/-- **[WT26, Lemma 4.4], existence**: if the component of `a` has no boundary vertex, every
`f ∈ S_{i,∅}` has a decomposition across the welds; its terms stay in the coefficient spaces of
the other components. -/
theorem lemma_4_4 (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m)) (a : Fin m)
    (hF : Disjoint F (H.comp a)) {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hf : f ∈ compCoef H F a X) :
    ∃ fv, IsWeldDecomp ℓ H B F a f fv ∧
      ∀ c, f ∈ compCoef H F c X → ∀ v ∈ H.comp a, fv v ∈ compCoef H F c X := by
  have hF' : ¬ (F ∩ H.comp a).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]
    exact Finset.disjoint_iff_inter_eq_empty.1 hF
  obtain ⟨R, hR⟩ := l44_exists_rightInv H (H.comp a)
  have hu : ∀ u ∈ H.comp a, ∃ fvu : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X,
      IsWeldDecomp ℓ H B F a (l44_extract H (H.comp a) R u f) fvu ∧
        ∀ c, c ∉ H.comp a → l44_extract H (H.comp a) R u f ∈ compCoef H F c X →
          ∀ w, fvu w ∈ compCoef H F c X :=
    fun u hu => l44_decomp_fixed hF _ u hu rfl _ (l44_extract_fixedFun H a u R f)
  choose! fvu hfvu1 hfvu2 using hu
  have hdec : IsWeldDecomp ℓ H B F a f (fun w ϕ => ∑ u ∈ H.comp a, fvu u w ϕ) :=
    l44_isWeldDecomp_congr (l44_isWeldDecomp_sum _ hfvu1) (l44_sum_extract hF' hR hf)
  refine ⟨_, hdec, fun c hfc v hv => ?_⟩
  beta_reduce
  by_cases hc : c ∈ H.comp a
  · obtain ⟨h, hh⟩ := hdec.2.1 v hv
    have hcc : H.comp c = H.comp a := comp_eq_of_mem hc
    have hout : outside H c = outside H a := by
      funext ϕ z
      simp only [outside, hcc]
    have hFc : ¬ (F ∩ H.comp c).Nonempty := by rwa [hcc]
    refine (mem_compCoef_of_not_nonempty hFc).2
      ⟨fun w ϕ => if w = v then ∑ u ∈ H.comp a, fvu u v ϕ else 0, fun w => ?_, fun ϕ => ?_⟩
    · beta_reduce
      by_cases hw : w = v
      · subst hw
        rw [show (fun ϕ => if w = w then ∑ u ∈ H.comp a, fvu u w ϕ else 0) =
          fun ϕ => ∑ u ∈ H.comp a, fvu u w ϕ from funext fun ϕ => ite_eq_left rfl]
        exact ⟨h, fun ϕ => by rw [hout]; exact hh ϕ⟩
      · rw [show (fun ϕ => if w = v then ∑ u ∈ H.comp a, fvu u v ϕ else 0) = fun _ => 0
          from funext fun ϕ => ite_eq_right hw]
        exact FixedFun.zero H c w
    · rw [Finset.sum_ite_eq' (H.comp c) v, ite_eq_left (hcc ▸ hv)]
  · have : (fun ϕ => ∑ u ∈ H.comp a, fvu u v ϕ) = ∑ u ∈ H.comp a, fvu u v := by
      funext ϕ
      simp only [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun u hu => hfvu2 u hu c hc (l44_extract_mem hu hc R hfc) v

private theorem l44_crossesWeld_fiber {H : AbsForest n m} {a x : Fin m} {ϕ ϕ₀ : Fin m → Pt n}
    (hϕ : ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w) (h : CrossesWeld H ϕ a x) :
    CrossesWeld H ϕ₀ a x := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have hpD : p ∉ desc H a x \ {x} := fun h => l44_parent_not_mem_desc hp (Finset.mem_sdiff.1 h).1
  have hxD : x ∉ desc H a x \ {x} := fun h =>
    (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self x)
  exact ⟨p, hp, hϕ p hpD ▸ h1, hϕ x hxD ▸ h2⟩

private theorem l44_outside_fiber {H : AbsForest n m} {a x : Fin m} {ϕ ϕ₀ : Fin m → Pt n}
    (hϕ : ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w) : outside H a ϕ = outside H a ϕ₀ := by
  funext w
  simp only [outside]
  split_ifs with hw'
  · rfl
  · rw [hϕ w fun hw'' => hw' (desc_subset_comp (Finset.mem_sdiff.1 hw'').1)]

private theorem l44_inner_left (r : ℝ) (c : ℂ) (A Y : EuclideanSpace ℂ X) :
    (r : ℂ) * c * ⟪A, Y⟫_ℂ = c * ⟪(r : ℂ) • A, Y⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal]
  ring

private theorem l44_inner_right (r : ℝ) (c : ℂ) (A Y : EuclideanSpace ℂ X) :
    (r : ℂ) * c * ⟪Y, A⟫_ℂ = c * ⟪Y, (r : ℂ) • A⟫_ℂ := by
  rw [inner_smul_right]
  ring

/-- The orthogonality of [WT26, Lemma 4.4] for `x ≠ a` and `y` outside the descendants of `x`,
in both orders. -/
private theorem l44_orth_core {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    {x y : Fin m} (hx : x ∈ H.comp a) (hxa : x ≠ a) (hy : y ∈ H.comp a) (hyx : y ∉ desc H a x)
    (ψ : FixedData n m → (Fin m → Option (Pt n)) → ℂ) :
    (∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ψ (fixedData H ϕ a) (outside H a ϕ) *
      ⟪fv x ϕ, fv y ϕ⟫_ℂ = 0) ∧
    (∑ ϕ, ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ψ (fixedData H ϕ a) (outside H a ϕ) *
      ⟪fv y ϕ, fv x ϕ⟫_ℂ = 0) := by
  obtain ⟨-, h2, h3, h4⟩ := h
  obtain ⟨hy', hhy⟩ := h2 y hy
  have key : ∀ ϕ₀ : Fin m → Pt n,
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w),
        ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ψ (fixedData H ϕ a) (outside H a ϕ) *
          ⟪fv x ϕ, fv y ϕ⟫_ℂ = 0) ∧
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w),
        ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ψ (fixedData H ϕ a) (outside H a ϕ) *
          ⟪fv y ϕ, fv x ϕ⟫_ℂ = 0) := by
    intro ϕ₀
    by_cases hc : CrossesWeld H ϕ₀ a x
    · obtain ⟨p, hp, hw⟩ := hc
      have hconst : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w),
          fixedData H ϕ a = fixedData H ϕ₀ a ∧ outside H a ϕ = outside H a ϕ₀ ∧
            fv y ϕ = fv y ϕ₀ := by
        intro ϕ hϕ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hϕ
        refine ⟨l44_fixedData_eq_of_not_mem_desc hx hp hw (mem_comp_self H a)
          (root_not_mem_desc hx hxa) hϕ, l44_outside_fiber hϕ, ?_⟩
        rw [hhy, hhy, l44_fixedData_eq_of_not_mem_desc hx hp hw hy hyx hϕ, l44_outside_fiber hϕ]
      have h4' := h4 x hx hxa ϕ₀
      constructor
      · rw [Finset.sum_congr rfl fun ϕ hϕ => by
          rw [(hconst ϕ hϕ).1, (hconst ϕ hϕ).2.1, (hconst ϕ hϕ).2.2, l44_inner_left],
          ← Finset.mul_sum, ← sum_inner, h4', inner_zero_left, mul_zero]
      · rw [Finset.sum_congr rfl fun ϕ hϕ => by
          rw [(hconst ϕ hϕ).1, (hconst ϕ hϕ).2.1, (hconst ϕ hϕ).2.2, l44_inner_right],
          ← Finset.mul_sum, ← inner_sum, h4', inner_zero_right, mul_zero]
    · have hz : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => ∀ w ∉ desc H a x \ {x}, ϕ w = ϕ₀ w),
          fv x ϕ = 0 := fun ϕ hϕ => by
        by_contra hne
        exact hc (l44_crossesWeld_fiber (Finset.mem_filter.1 hϕ).2 (h3 x hx hxa ϕ hne))
      constructor
      · exact Finset.sum_eq_zero fun ϕ hϕ => by rw [hz ϕ hϕ, inner_zero_left, mul_zero]
      · exact Finset.sum_eq_zero fun ϕ hϕ => by rw [hz ϕ hϕ, inner_zero_right, mul_zero]
  exact ⟨l44_sum_eq_zero_of_fiber _ _ fun ϕ₀ => (key ϕ₀).1,
    l44_sum_eq_zero_of_fiber _ _ fun ϕ₀ => (key ϕ₀).2⟩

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
  by_cases hva : v = a
  · subst hva
    exact (l44_orth_core h hw (Ne.symm hvw) hv (root_not_mem_desc hw (Ne.symm hvw)) ψ).2
  by_cases hwv : w ∈ desc H a v
  · have hwa : w ≠ a := fun hwa => root_not_mem_desc hv hva (hwa ▸ hwv)
    have hvw' : v ∉ desc H a w := fun h' => hvw (l44_eq_of_mem_desc_of_mem_desc hwv h')
    exact (l44_orth_core h hw hwa hv hvw' ψ).2
  · exact (l44_orth_core h hv hva hw hwv ψ).1

/-- The reference weight is nonnegative. -/
theorem refWeight_nonneg (H : AbsForest n m) (ϕ : Fin m → Pt n) :
    0 ≤ refWeight ℓ H ϕ :=
  Finset.prod_nonneg fun _ _ => kappa_nonneg _ _ _

private theorem l44_condDist_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  have h : ∀ ψ : Fin m → Pt n, 0 ≤ if bdSet B ψ = F then refWeight ℓ H ψ else 0 := fun ψ => by
    split_ifs
    · exact refWeight_nonneg H ψ
    · exact le_rfl
  exact div_nonneg (h ϕ) (Finset.sum_nonneg fun ψ _ => h ψ)

/-- **[WT26, Lemma 4.4], uniqueness** on the support of `μ`. -/
theorem weldDecomp_unique {H : AbsForest n m} {B : Finset (Pt n)} {F : Finset (Fin m)}
    {a : Fin m} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    {fv gv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X} (h : IsWeldDecomp ℓ H B F a f fv)
    (h' : IsWeldDecomp ℓ H B F a f gv) {v : Fin m} (hv : v ∈ H.comp a) (ϕ : Fin m → Pt n)
    (hϕ : 0 < condDist ℓ H B F ϕ) : fv v ϕ = gv v ϕ := by
  set d : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fv + fun v ϕ => (-1 : ℂ) • gv v ϕ with hd_def
  have hd : IsWeldDecomp ℓ H B F a (f + fun ϕ => (-1 : ℂ) • f ϕ) d :=
    IsWeldDecomp.add h (IsWeldDecomp.smul_outside h' fun _ => -1)
  have hsum : ∀ ψ, 0 < condDist ℓ H B F ψ → ∑ w ∈ H.comp a, d w ψ = 0 := by
    intro ψ hψ
    rw [← hd.1 ψ hψ]
    simp
  have h0 : ∑ ψ, ((condDist ℓ H B F ψ : ℝ) : ℂ) * 1 *
      ⟪d v ψ, ∑ w ∈ H.comp a, d w ψ⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun ψ _ => ?_
    rcases (l44_condDist_nonneg H B F ψ).lt_or_eq with hψ | hψ
    · rw [hsum ψ hψ, inner_zero_right, mul_zero]
    · rw [← hψ, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun ψ _ => by rw [inner_sum, Finset.mul_sum], Finset.sum_comm,
    Finset.sum_eq_single v (fun w hw hwv => weldDecomp_orthogonal hd hv hw (Ne.symm hwv)
      (fun _ _ => 1)) (fun hv' => absurd hv hv')] at h0
  have h1 : ∑ ψ, condDist ℓ H B F ψ * ‖d v ψ‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← h0]
    push_cast
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [inner_self_eq_norm_sq_to_K, mul_one]
    rfl
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ =>
    mul_nonneg (l44_condDist_nonneg H B F ψ) (sq_nonneg ‖d v ψ‖)).1 h1 ϕ (Finset.mem_univ ϕ)
  have h3 : d v ϕ = 0 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact absurd h4 hϕ.ne'
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  rw [hd_def, Pi.add_apply, Pi.add_apply, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
  exact h3

/-- `condDist` is nonnegative. -/
private theorem l45_condDist_nonneg (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (ϕ : Fin m → Pt n) : 0 ≤ condDist ℓ H B F ϕ := by
  have hw : ∀ ψ, 0 ≤ refWeight ℓ H ψ := fun ψ =>
    Finset.prod_nonneg fun p _ => kappa_nonneg p.2.1 _ _
  unfold condDist
  refine div_nonneg ?_ (Finset.sum_nonneg fun ψ _ => ?_)
  · split_ifs
    · exact hw ϕ
    · exact le_refl 0
  · split_ifs
    · exact hw ψ
    · exact le_refl 0

/-- The squared norm of a weighted coefficient vector. -/
theorem norm_sq_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X f‖ ^ 2 = ∑ ϕ, μ ϕ * ‖f ϕ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ‖((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hμ ϕ)]

/-- The inner product of weighted coefficient vectors. -/
theorem inner_weightMap {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f g : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ⟪weightMap μ X f, weightMap μ X g⟫_ℂ = ∑ ϕ, ((μ ϕ : ℝ) : ℂ) * ⟪f ϕ, g ϕ⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ⟪((Real.sqrt (μ ϕ) : ℝ) : ℂ) * f ϕ x, ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * g ϕ x⟫_ℂ = _
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h : ((Real.sqrt (μ ϕ) : ℝ) : ℂ) * ((Real.sqrt (μ ϕ) : ℝ) : ℂ) = ((μ ϕ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ ϕ)]
  linear_combination (g ϕ x * (starRingEnd ℂ) (f ϕ x)) * h

/-- Weighted vectors only see the support of the weight. -/
theorem weightMap_congr {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    {f g : (Fin m → Pt n) → EuclideanSpace ℂ X} (h : ∀ ϕ, 0 < μ ϕ → f ϕ = g ϕ) :
    weightMap μ X f = weightMap μ X g := by
  ext p
  change ((Real.sqrt (μ p.1) : ℝ) : ℂ) * f p.1 p.2 = ((Real.sqrt (μ p.1) : ℝ) : ℂ) * g p.1 p.2
  rcases (hμ p.1).lt_or_eq with hp | hp
  · rw [h p.1 hp]
  · rw [← hp, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_mul]

/-- **Conditioning on the fixed data** (proof of [WT26, Lemma 4.5]): if `k` is a function of the
fixed data of `u` and the outside of its component, and the event `E` has conditional weight at most
`ε` on every conditioning event where `k` does not vanish, then `∑_E μ ‖k‖² ≤ ε ∑ μ ‖k‖²`. -/
theorem sum_ite_le_of_fixedFun {H : AbsForest n m} {μ : (Fin m → Pt n) → ℝ}
    {c u : Fin m} (hu : u ∈ H.comp c) {k : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hk : FixedFun H c u k) (E : (Fin m → Pt n) → Prop) [DecidablePred E] (ε : ℝ)
    (h : ∀ ϕ₀, k ϕ₀ ≠ 0 → ∑ ϕ, (if FixedEv H ϕ₀ u ϕ ∧ E ϕ then μ ϕ else 0) ≤
      ε * ∑ ϕ, if FixedEv H ϕ₀ u ϕ then μ ϕ else 0) :
    ∑ ϕ, (if E ϕ then μ ϕ * ‖k ϕ‖ ^ 2 else 0) ≤ ε * ∑ ϕ, μ ϕ * ‖k ϕ‖ ^ 2 := by
  obtain ⟨hf, hkf⟩ := hk
  set key : (Fin m → Pt n) → FixedData n m × (Fin m → Option (Pt n)) :=
    fun ϕ => (fixedData H ϕ u, outside H c ϕ) with hkey
  have hcomp : H.comp u = H.comp c := comp_eq_of_mem hu
  have hev : ∀ ϕ₀ ϕ, FixedEv H ϕ₀ u ϕ ↔ key ϕ = key ϕ₀ := by
    intro ϕ₀ ϕ
    simp only [FixedEv, hkey, Prod.mk.injEq, hcomp]
    refine and_congr Iff.rfl ⟨fun h' => funext fun v => ?_, fun h' v hv => ?_⟩
    · simp only [outside]
      split_ifs with hv
      · rfl
      · rw [h' v hv]
    · have := congrFun h' v
      simp only [outside, hv, ite_false, Option.some.injEq] at this
      exact this
  rw [← Finset.sum_fiberwise Finset.univ key, ← Finset.sum_fiberwise Finset.univ key,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  have hk' : ∀ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), k ϕ = hf κ.1 κ.2 := by
    intro ϕ hϕ
    rw [Finset.mem_filter] at hϕ
    rw [hkf ϕ, ← hϕ.2]
  have hL : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), (if E ϕ then μ ϕ * ‖k ϕ‖ ^ 2 else 0) =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), if E ϕ then μ ϕ else 0) *
        ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϕ hϕ => ?_
    rw [hk' ϕ hϕ]
    split_ifs <;> simp
  have hR : ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ * ‖k ϕ‖ ^ 2 =
      (∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), μ ϕ) * ‖hf κ.1 κ.2‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ϕ hϕ => by rw [hk' ϕ hϕ]
  rw [hL, hR]
  have hsq : 0 ≤ ‖hf κ.1 κ.2‖ ^ 2 := sq_nonneg _
  by_cases hne : ∃ ϕ₀, key ϕ₀ = κ ∧ hf κ.1 κ.2 ≠ 0
  · obtain ⟨ϕ₀, hϕ₀, hne⟩ := hne
    have h0 := h ϕ₀ (by rw [hkf ϕ₀]; change hf (key ϕ₀).1 (key ϕ₀).2 ≠ 0; rw [hϕ₀]; exact hne)
    have hfilt : ∀ (P : (Fin m → Pt n) → Prop) [DecidablePred P],
        ∑ ϕ ∈ Finset.univ.filter (fun ϕ => key ϕ = κ), (if P ϕ then μ ϕ else 0) =
          ∑ ϕ, if FixedEv H ϕ₀ u ϕ ∧ P ϕ then μ ϕ else 0 := by
      intro P _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rw [hev ϕ₀ ϕ, hϕ₀]
      by_cases h1 : key ϕ = κ <;> by_cases h2 : P ϕ <;> simp [h1, h2]
    have e2 := hfilt (fun _ => True)
    simp only [and_true, ite_true] at e2
    rw [hfilt E, e2]
    nlinarith
  · simp only [not_exists, not_and, not_not] at hne
    by_cases hκ : ∃ ϕ₀, key ϕ₀ = κ
    · obtain ⟨ϕ₀, hϕ₀⟩ := hκ
      rw [hne ϕ₀ hϕ₀]
      simp
    · simp only [not_exists] at hκ
      rw [Finset.filter_false_of_mem fun ϕ _ => hκ ϕ]
      simp

/-- **Across a weld, the root is fixed only for its children** (tree fact for [WT26, Lemma 4.5]):
if the edge from `v ≠ a` to its parent is a weld and `v` is not a neighbor of the root `a`, then `a`
is not in the fixed set of `v`. -/
private theorem l45_not_mem_fixSet {H : AbsForest n m} {ϕ : Fin m → Pt n} {a v : Fin m}
    (hva : v ≠ a) (hadj : ¬ H.graph.Adj a v) (hw : CrossesWeld H ϕ a v) :
    a ∉ fixSet H ϕ v := by
  obtain ⟨u, ⟨huv, hdist⟩, hu, hv⟩ := hw
  have hrv : H.graph.Reachable a v := by
    by_contra h
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h] at hdist
    omega
  have hru : H.graph.Reachable a u := hrv.trans huv.symm.reachable
  have hacyc : H.graph.IsAcyclic := H.acyclic
  have hnr : ¬ (H.graph.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hacyc huv)
  have hle : treeGraph H ϕ ≤ H.graph.deleteEdges {s(u, v)} := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj]
    simp only [treeGraph, SimpleGraph.fromRel_adj] at hxy
    obtain ⟨hne, hxy⟩ := hxy
    refine ⟨?_, ?_⟩
    · simp only [AbsForest.graph, SimpleGraph.fromRel_adj]
      refine ⟨hne, ?_⟩
      rcases hxy with ⟨α, h1, _⟩ | ⟨α, h1, _⟩
      · exact Or.inl ⟨α, h1⟩
      · exact Or.inr ⟨α, h1⟩
    · intro he
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hu, hv⟩
        · exact h2 ⟨hv, hu⟩
      · rcases hxy with ⟨α, _, h2⟩ | ⟨α, _, h2⟩
        · exact h2 ⟨hv, hu⟩
        · exact h2 ⟨hu, hv⟩
  have hau : (H.graph.deleteEdges {s(u, v)}).Reachable a u := by
    obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
    have he : s(u, v) ∉ p.edges := by
      intro he
      have hvs : v ∈ p.support := p.snd_mem_support_of_mem_edges he
      have h1 := SimpleGraph.dist_le (p.takeUntil v hvs)
      have h2 := p.length_takeUntil_le_length hvs
      omega
    exact ⟨p.toDeleteEdge _ he⟩
  intro ha
  simp only [fixSet, treeComp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ha | ⟨x, hx, hxa⟩
  · exact hnr ((ha.mono hle).trans hau).symm
  · by_cases hxe : s(x, a) = s(u, v)
    · rcases Sym2.eq_iff.1 hxe with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hva h2.symm
      · subst h1 h2
        exact hadj huv
    · have hxa' : (H.graph.deleteEdges {s(u, v)}).Adj x a :=
        SimpleGraph.deleteEdges_adj.2 ⟨hxa, by simpa using hxe⟩
      exact hnr (((hx.mono hle).trans hxa'.reachable).trans hau).symm

/-- A function that depends only on the assignment outside the component of `c` is a function of
`outside H c`. -/
theorem exists_fun_outside {H : AbsForest n m} {c : Fin m} (G : (Fin m → Pt n) → ℂ)
    (hG : ∀ ϕ ψ, (∀ x ∉ H.comp c, ϕ x = ψ x) → G ϕ = G ψ) :
    ∃ θ : (Fin m → Option (Pt n)) → ℂ, ∀ ϕ, G ϕ = θ (outside H c ϕ) := by
  refine ⟨fun o => if h : ∃ ψ, outside H c ψ = o then G h.choose else 0, fun ϕ => ?_⟩
  have h : ∃ ψ, outside H c ψ = outside H c ϕ := ⟨ϕ, rfl⟩
  simp only [h, ↓reduceDIte]
  refine hG _ _ fun x hx => ?_
  have := congrFun h.choose_spec x
  simp only [outside, hx, ite_false, Option.some.injEq] at this
  exact this.symm

/-- The coefficient space of a component depends only on the component. -/
theorem compCoef_congr {H : AbsForest n m} {F : Finset (Fin m)} {a c : Fin m}
    (hc : H.comp c = H.comp a) : compCoef H F c X = compCoef H F a X := by
  have ho : outside H c = outside H a := by
    funext ϕ v
    simp only [outside, hc]
  simp only [compCoef, FixedFun, ho, hc]

/-- **Multiplying a single fixed-data term by a function of its fixed data stays in the
coefficient space.** -/
private theorem l45_smul_mem_coefS {H : AbsForest n m} {F : Finset (Fin m)} {a v : Fin m}
    (hv : v ∈ H.comp a) {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : g ∈ coefS H F X)
    (hfix : FixedFun H a v g)
    (hmin : ∀ h : (F ∩ H.comp a).Nonempty, v = (F ∩ H.comp a).min' h)
    (θ : FixedData n m → ℂ) :
    (fun ϕ => θ (fixedData H ϕ v) • g ϕ) ∈ coefS H F X := by
  rw [coefS, Submodule.mem_iInf] at hg ⊢
  intro c
  by_cases hca : H.comp c = H.comp a
  · rw [compCoef_congr hca]
    have hga := hg a
    by_cases hne : (F ∩ H.comp a).Nonempty
    · rw [mem_compCoef_of_nonempty hne] at hga ⊢
      obtain ⟨g', hg'fix, hg'⟩ := hga
      have hv' := hmin hne
      subst hv'
      refine ⟨fun ϕ => θ (fixedData H ϕ ((F ∩ H.comp a).min' hne)) • g' ϕ,
        FixedFun.smul_fixed hg'fix (fun κ _ => θ κ), fun ϕ => ?_⟩
      simp only [hg' ϕ]
      split_ifs <;> simp
    · rw [mem_compCoef_of_not_nonempty hne]
      refine ⟨fun u => if u = v then (fun ϕ => θ (fixedData H ϕ v) • g ϕ) else fun _ => 0,
        fun u => ?_, fun ϕ => ?_⟩
      · dsimp only
        split_ifs with huv
        · subst huv
          exact FixedFun.smul_fixed hfix (fun κ _ => θ κ)
        · exact FixedFun.zero H a u
      · rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd hv h)]
        simp
  · have hloc : ∀ ϕ ψ : Fin m → Pt n, (∀ x ∉ H.comp c, ϕ x = ψ x) →
        θ (fixedData H ϕ v) = θ (fixedData H ψ v) := by
      intro ϕ ψ hϕψ
      congr 1
      refine fixedData_congr fun x hx => hϕψ x fun hxc => hca ?_
      have hxa : x ∈ H.comp a := by rwa [comp_eq_of_mem hv] at hx
      rw [← comp_eq_of_mem hxc, comp_eq_of_mem hxa]
    obtain ⟨θ', hθ'⟩ := exists_fun_outside (H := H) (c := c) _ hloc
    have := compCoef_smul_outside θ' (hg c)
    convert this using 2 with ϕ
    rw [hθ' ϕ]

/-- Squared norm of an orthogonal sum. -/
theorem norm_sq_sum_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h0 : ⟪x i, ∑ j ∈ s, x j⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => h i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) fun hij => hi (hij ▸ hj)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [sq, sq, this, ← sq, ← sq, ih fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb) hab]

/-- Cauchy–Schwarz for a finite sum of vectors. -/
private theorem l45_norm_sq_sum_le {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (x : ι → E) : ‖∑ i ∈ s, x i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖x i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- If `Q ⊥ Z − Q` then `‖Q‖² ≤ ‖Z‖²`. -/
theorem norm_sq_le_of_inner_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Q Z : E} (h : ⟪Q, Z - Q⟫_ℂ = 0) : ‖Q‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at this
  rw [sq, sq, this]
  nlinarith [mul_self_nonneg ‖Z - Q‖]

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
theorem norm_sq_add_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h0 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Coincidence terms in the coefficient space are orthogonal to `ξ`**: if `T ∈ S` is supported
(on the support of `μ`) on the coincidences `ϕ(a) = ϕ(b)`, then `√μ T ∈ S ∩ ker Π^{inj}`, so it is
orthogonal to `Π^{coin}_{ab} ξ` for `ξ ⊥ S ∩ ker Π^{inj}`. -/
private theorem l45_inner_coin_eq_zero {H : AbsForest n m} {B : Finset (Pt n)}
    {F : Finset (Fin m)} {f : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hξ' : weightMap (condDist ℓ H B F) X f ∈
      (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    {a b : Fin m} (hab : a ≠ b) {T : (Fin m → Pt n) → EuclideanSpace ℂ X}
    (hT : T ∈ coefS H F X) (hTs : ∀ ϕ, 0 < condDist ℓ H B F ϕ → T ϕ ≠ 0 → ϕ a = ϕ b) :
    ⟪weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0),
      weightMap (condDist ℓ H B F) X T⟫_ℂ = 0 := by
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  have hT0 : ∀ ϕ, ¬ ϕ a = ϕ b → ((condDist ℓ H B F ϕ : ℝ) : ℂ) * ⟪f ϕ, T ϕ⟫_ℂ = 0 := by
    intro ϕ hϕ
    rcases (hμ ϕ).lt_or_eq with hp | hp
    · have : T ϕ = 0 := by
        by_contra hne
        exact hϕ (hTs ϕ hp hne)
      rw [this, inner_zero_right, mul_zero]
    · rw [← hp, Complex.ofReal_zero, zero_mul]
  have hmem : weightMap (condDist ℓ H B F) X T ∈
      coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap := by
    refine Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hT, ?_⟩
    rw [LinearMap.mem_ker]
    ext p
    change diagProj _ _ p = 0
    rw [diagProj_apply]
    split_ifs with hinj
    · change ((Real.sqrt (condDist ℓ H B F p.1) : ℝ) : ℂ) * T p.1 p.2 = 0
      rcases (hμ p.1).lt_or_eq with hp | hp
      · have : T p.1 = 0 := by
          by_contra hne
          exact hab (hinj (hTs p.1 hp hne))
        rw [this, PiLp.zero_apply, mul_zero]
      · rw [← hp, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rfl
  have h0 := (Submodule.mem_orthogonal _ _).1 hξ' _ hmem
  have h1 : ⟪weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0),
      weightMap (condDist ℓ H B F) X T⟫_ℂ =
      ⟪weightMap (condDist ℓ H B F) X f, weightMap (condDist ℓ H B F) X T⟫_ℂ := by
    rw [inner_weightMap hμ, inner_weightMap hμ]
    refine Finset.sum_congr rfl fun ϕ _ => ?_
    by_cases hϕ : ϕ a = ϕ b
    · simp only [hϕ, ite_true]
    · simp only [hϕ, ite_false, inner_zero_left, mul_zero]
      exact (hT0 ϕ hϕ).symm
  rw [h1, ← inner_conj_symm, h0, map_zero]

/-- **The union bound (58)**: `‖(1 − Π^{inj}) ξ‖² ≤ ∑_{a ≠ b} ‖Π^{coin}_{ab} ξ‖²`. -/
private theorem l45_union {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ)
    (f : (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X f - injProj n m X (weightMap μ X f)‖ ^ 2 ≤
      ∑ a, ∑ b ∈ Finset.univ.erase a,
        ‖weightMap μ X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0)‖ ^ 2 := by
  have hsub : weightMap μ X f - injProj n m X (weightMap μ X f) =
      weightMap μ X (fun ϕ => if Function.Injective ϕ then 0 else f ϕ) := by
    ext p
    rw [PiLp.sub_apply]
    change weightMap μ X f p - diagProj _ (weightMap μ X f) p = _
    rw [diagProj_apply]
    change _ = ((Real.sqrt (μ p.1) : ℝ) : ℂ) * (if Function.Injective p.1 then 0 else f p.1) p.2
    split_ifs <;> simp [weightMap]
  rw [hsub, norm_sq_weightMap hμ]
  simp only [norm_sq_weightMap hμ]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_le_sum fun ϕ _ => ?_
  by_cases hinj : Function.Injective ϕ
  · simp only [hinj, ite_true, norm_zero]
    refine le_of_eq_of_le (by ring) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
    exact mul_nonneg (hμ ϕ) (sq_nonneg _)
  · simp only [hinj, ite_false]
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, ϕ a = ϕ b ∧ a ≠ b := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, h1, h2⟩ := hinj
      exact ⟨a, b, h1, h2⟩
    have hterm : μ ϕ * ‖f ϕ‖ ^ 2 ≤ ∑ b' ∈ Finset.univ.erase a,
        μ ϕ * ‖if ϕ a = ϕ b' then f ϕ else 0‖ ^ 2 := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun b' =>
        μ ϕ * ‖if ϕ a = ϕ b' then f ϕ else 0‖ ^ 2)
        (fun b' _ => mul_nonneg (hμ ϕ) (sq_nonneg _)) (Finset.mem_erase.2 ⟨hne.symm,
          Finset.mem_univ b⟩))
      simp only [hab, ite_true]
    refine hterm.trans (Finset.single_le_sum (f := fun a' => ∑ b' ∈ Finset.univ.erase a',
        μ ϕ * ‖if ϕ a' = ϕ b' then f ϕ else 0‖ ^ 2)
      (fun a' _ => Finset.sum_nonneg fun b' _ => mul_nonneg (hμ ϕ) (sq_nonneg _))
      (Finset.mem_univ a))

/-- **Disjoint supports along the value of `ϕ(b)`.** -/
private theorem l45_norm_sq_sum_ite {μ : (Fin m → Pt n) → ℝ} (hμ : ∀ ϕ, 0 ≤ μ ϕ) (b : Fin m)
    (K : Pt n → (Fin m → Pt n) → EuclideanSpace ℂ X) :
    ‖weightMap μ X (fun ϕ => ∑ y, if ϕ b = y then K y ϕ else 0)‖ ^ 2 =
      ∑ y, ‖weightMap μ X (fun ϕ => if ϕ b = y then K y ϕ else 0)‖ ^ 2 := by
  simp only [norm_sq_weightMap hμ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [Finset.sum_ite_eq, Finset.sum_eq_single (ϕ b)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- **A decomposition in the component of `a`** (proof of [WT26, Lemma 4.5]): the weld
decomposition of Lemma 4.4 if the component has no vertex of `F`, the single term of `S_{i,F}`
otherwise. The terms are in the coefficient space and are functions of the fixed data of their
index; their weighted squared norms add up to at most that of `f`, also for the part where `a` is
fixed; and they inherit the support of `f` in the coordinates outside the component. -/
private structure l45_Pkg (ℓ : ℕ) (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (a : Fin m) (f : (Fin m → Pt n) → EuclideanSpace ℂ X) (s : Finset (Fin m))
    (fv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X) : Prop where
  sub : s ⊆ H.comp a
  sum_eq : ∀ ϕ, 0 < condDist ℓ H B F ϕ → f ϕ = ∑ v ∈ s, fv v ϕ
  mem : ∀ v ∈ s, fv v ∈ coefS H F X
  fixed : ∀ v ∈ s, FixedFun H a v (fv v)
  min : ∀ v ∈ s, ∀ h : (F ∩ H.comp a).Nonempty, v = (F ∩ H.comp a).min' h
  tree : ∀ v ∈ s, ∀ ϕ, fv v ϕ ≠ 0 → F ∩ H.comp a ⊆ treeComp H ϕ v
  norm : ∑ v ∈ s, ‖weightMap (condDist ℓ H B F) X (fv v)‖ ^ 2 ≤
    ‖weightMap (condDist ℓ H B F) X f‖ ^ 2
  norm_fix : ‖weightMap (condDist ℓ H B F) X
      (fun ϕ => ∑ v ∈ s, if a ∈ fixSet H ϕ v then fv v ϕ else 0)‖ ^ 2 ≤
    ‖weightMap (condDist ℓ H B F) X f‖ ^ 2
  supp : ∀ Z : (Fin m → Pt n) → Prop, (∀ ϕ ψ, (∀ x ∉ H.comp a, ϕ x = ψ x) → (Z ϕ ↔ Z ψ)) →
    (∀ ϕ, f ϕ ≠ 0 → Z ϕ) → ∀ v ∈ s, ∀ ϕ, 0 < condDist ℓ H B F ϕ → fv v ϕ ≠ 0 → Z ϕ

private theorem l45_pkg_exists (H : AbsForest n m) (B : Finset (Pt n)) (F : Finset (Fin m))
    (a : Fin m) {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X) :
    ∃ s fv, l45_Pkg ℓ H B F a f s fv := by
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  have hfa : f ∈ compCoef H F a X := (Submodule.mem_iInf _).1 hf a
  by_cases hne : (F ∩ H.comp a).Nonempty
  · obtain ⟨g, hgfix, hg⟩ := (mem_compCoef_of_nonempty hne).1 hfa
    have hc' : (F ∩ H.comp a).min' hne ∈ H.comp a :=
      (Finset.mem_inter.1 (Finset.min'_mem _ hne)).2
    refine ⟨{(F ∩ H.comp a).min' hne}, fun _ => f, ?_⟩
    exact {
      sub := Finset.singleton_subset_iff.2 hc'
      sum_eq := fun ϕ _ => by simp
      mem := fun _ _ => hf
      fixed := fun v hv => by
        rw [Finset.mem_singleton] at hv
        subst hv
        obtain ⟨h, hh⟩ := hgfix
        exact ⟨fun κ o => if F ∩ H.comp a ⊆ κ.1 then h κ o else 0,
          fun ϕ => by rw [hg ϕ, hh ϕ]; rfl⟩
      min := fun v hv _ => by rw [Finset.mem_singleton] at hv; rw [hv]
      tree := fun v hv ϕ hϕ => by
        rw [Finset.mem_singleton] at hv
        subst hv
        by_contra hc
        exact hϕ (by rw [hg ϕ]; simp [hc])
      norm := by simp
      norm_fix := by
        rw [norm_sq_weightMap hμ, norm_sq_weightMap hμ]
        refine Finset.sum_le_sum fun ϕ _ => ?_
        simp only [Finset.sum_singleton]
        split_ifs
        · exact le_refl _
        · rw [norm_zero, sq, mul_zero, mul_zero]
          exact mul_nonneg (hμ ϕ) (sq_nonneg _)
      supp := fun _ _ hZ _ _ ϕ _ hϕ => hZ ϕ hϕ }
  · have hdisj : Disjoint F (H.comp a) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    obtain ⟨fv, hdec, hpres⟩ := lemma_4_4 (ℓ := ℓ) H B F a hdisj hfa
    have horth : ∀ v ∈ H.comp a, ∀ w ∈ H.comp a, v ≠ w →
        ⟪weightMap (condDist ℓ H B F) X (fv v), weightMap (condDist ℓ H B F) X (fv w)⟫_ℂ = 0 := by
      intro v hv w hw hvw
      rw [inner_weightMap hμ]
      have := weldDecomp_orthogonal hdec hv hw hvw (fun _ _ => 1)
      simpa using this
    have hmap : ∀ s : Finset (Fin m), weightMap (condDist ℓ H B F) X (fun ϕ => ∑ v ∈ s, fv v ϕ) =
        ∑ v ∈ s, weightMap (condDist ℓ H B F) X (fv v) := by
      intro s
      rw [← map_sum]
      congr 1
      funext ϕ
      rw [Finset.sum_apply]
    have hnormeq : ∑ v ∈ H.comp a, ‖weightMap (condDist ℓ H B F) X (fv v)‖ ^ 2 =
        ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
      rw [weightMap_congr hμ hdec.1, hmap, norm_sq_sum_of_orthogonal _ _ horth]
    refine ⟨H.comp a, fv, ?_⟩
    exact {
      sub := subset_rfl
      sum_eq := hdec.1
      mem := fun v hv => (Submodule.mem_iInf _).2 fun c =>
        hpres c ((Submodule.mem_iInf _).1 hf c) v hv
      fixed := hdec.2.1
      min := fun _ _ h => absurd h hne
      tree := fun _ _ _ _ => by
        rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        exact Finset.empty_subset _
      norm := hnormeq.le
      norm_fix := by
        have hfun : (fun ϕ => ∑ v ∈ H.comp a, if a ∈ fixSet H ϕ v then fv v ϕ else 0) =
            fun ϕ => ∑ v ∈ (H.comp a).filter (fun v => v = a ∨ H.graph.Adj a v), fv v ϕ := by
          funext ϕ
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v hv => ?_
          by_cases h0 : fv v ϕ = 0
          · simp [h0]
          · have hiff : a ∈ fixSet H ϕ v ↔ (v = a ∨ H.graph.Adj a v) := by
              constructor
              · intro ha
                by_contra hc
                simp only [not_or] at hc
                exact l45_not_mem_fixSet hc.1 hc.2 (hdec.2.2.1 v hv hc.1 ϕ h0) ha
              · rintro (rfl | hadj)
                · exact treeComp_subset_fixSet H ϕ v (mem_treeComp_self H ϕ v)
                · simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Or.inr ⟨v, mem_treeComp_self H ϕ v, hadj.symm⟩
            simp only [hiff]
        rw [hfun, hmap, norm_sq_sum_of_orthogonal _ _ fun v hv w hw hvw =>
          horth v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hvw, ← hnormeq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
      supp := by
        intro Z hZ hfZ v hv ϕ hϕ hne'
        obtain ⟨θ, hθ⟩ := exists_fun_outside (H := H) (c := a)
          (fun ψ => if Z ψ then (1 : ℂ) else 0) fun ϕ ψ h => by simp only [hZ ϕ ψ h]
        have hdec' := hdec.smul_outside θ
        have hfeq : (fun ψ => θ (outside H a ψ) • f ψ) = f := by
          funext ψ
          rw [← hθ ψ]
          by_cases hz : Z ψ
          · simp [hz]
          · have : f ψ = 0 := by
              by_contra h
              exact hz (hfZ ψ h)
            simp [hz, this]
        rw [hfeq] at hdec'
        have h1 := weldDecomp_unique hdec hdec' hv ϕ hϕ
        by_contra hz
        rw [← hθ ϕ] at h1
        simp only [hz, ite_false, zero_smul] at h1
        exact hne' h1 }

private theorem l45_fixedData_snd (H : AbsForest n m) (ϕ : Fin m → Pt n) (v x : Fin m) :
    (fixedData H ϕ v).2 x = if x ∈ fixSet H ϕ v then some (ϕ x) else none := rfl

/-- **(59) Coincidences within a component**: `‖Π^{coin}_{ab} ξ‖² ≤ m · 32 (n + 1)/N · ‖ξ‖²`. -/
private theorem l45_pair_same (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hξ' : weightMap (condDist ℓ H B F) X f ∈
      (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    {a b : Fin m} (hab : a ≠ b) (hb : b ∈ H.comp a) :
    ‖weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0)‖ ^ 2 ≤
      m * (32 * ((n : ℝ) + 1) / 2 ^ n) * ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  obtain ⟨s, fv, P⟩ := l45_pkg_exists (ℓ := ℓ) H B F a hf
  have hε : (0 : ℝ) ≤ 32 * ((n : ℝ) + 1) / 2 ^ n := by positivity
  -- `θk` keeps the terms where `a` or `b` is free, `θh` those where both are fixed
  let θk : FixedData n m → ℂ := fun κ => if κ.2 a ≠ none ∧ κ.2 b ≠ none then 0 else 1
  let θh : FixedData n m → ℂ := fun κ => if κ.2 a ≠ none ∧ κ.2 a = κ.2 b then 1 else 0
  let kv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun v ϕ => θk (fixedData H ϕ v) • fv v ϕ
  let T : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun v ϕ => θh (fixedData H ϕ v) • fv v ϕ
  have hsplit : ∀ v ϕ, (if ϕ a = ϕ b then fv v ϕ else 0) =
      (if ϕ a = ϕ b then kv v ϕ else 0) + T v ϕ := by
    intro v ϕ
    simp only [kv, T, θk, θh, l45_fixedData_snd]
    by_cases h1 : a ∈ fixSet H ϕ v <;> by_cases h2 : b ∈ fixSet H ϕ v <;>
      by_cases h3 : ϕ a = ϕ b <;> simp [h1, h2, h3]
  set Q := weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0)
  set Z := ∑ v ∈ s, weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then kv v ϕ else 0)
  have hQ : Q = Z + ∑ v ∈ s, weightMap (condDist ℓ H B F) X (T v) := by
    rw [← Finset.sum_add_distrib]
    simp only [← map_add, ← map_sum]
    refine weightMap_congr hμ fun ϕ hϕ => ?_
    rw [P.sum_eq ϕ hϕ, Finset.sum_apply]
    simp only [Pi.add_apply]
    rw [← Finset.sum_congr rfl fun v _ => hsplit v ϕ]
    split_ifs <;> simp
  have hinner : ⟪Q, Z - Q⟫_ℂ = 0 := by
    rw [hQ, sub_add_cancel_left, inner_neg_right, inner_sum, ← hQ, Finset.sum_eq_zero, neg_zero]
    intro v hvs
    refine l45_inner_coin_eq_zero hξ' hab
      (l45_smul_mem_coefS (P.sub hvs) (P.mem v hvs) (P.fixed v hvs) (P.min v hvs) θh)
      fun ϕ _ hne => ?_
    by_contra h3
    apply hne
    change θh (fixedData H ϕ v) • fv v ϕ = 0
    have h0 : θh (fixedData H ϕ v) = 0 := by
      simp only [θh, l45_fixedData_snd]
      by_cases h1 : a ∈ fixSet H ϕ v <;> by_cases h2 : b ∈ fixSet H ϕ v <;> simp [h1, h2, h3]
    rw [h0, zero_smul]
  have hterm : ∀ v ∈ s, ‖weightMap (condDist ℓ H B F) X
      (fun ϕ => if ϕ a = ϕ b then kv v ϕ else 0)‖ ^ 2 ≤
      32 * ((n : ℝ) + 1) / 2 ^ n * ‖weightMap (condDist ℓ H B F) X (fv v)‖ ^ 2 := by
    intro v hvs
    have hva := P.sub hvs
    have hcv : H.comp v = H.comp a := comp_eq_of_mem hva
    rw [norm_sq_weightMap hμ, norm_sq_weightMap hμ]
    have hc := sum_ite_le_of_fixedFun (μ := condDist ℓ H B F) hva
      (FixedFun.smul_fixed (P.fixed v hvs) fun κ _ => θk κ) (fun ϕ => ϕ a = ϕ b)
      (32 * ((n : ℝ) + 1) / 2 ^ n) ?_
    · calc ∑ ϕ, condDist ℓ H B F ϕ * ‖if ϕ a = ϕ b then kv v ϕ else 0‖ ^ 2
            = ∑ ϕ, (if ϕ a = ϕ b then condDist ℓ H B F ϕ * ‖kv v ϕ‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun ϕ _ => ?_
              split_ifs <;> simp
          _ ≤ _ := hc
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϕ _ => ?_) hε
              refine mul_le_mul_of_nonneg_left ?_ (hμ ϕ)
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              simp only [θk]
              split_ifs <;> simp
    · intro ϕ₀ hk
      have hfree : a ∉ fixSet H ϕ₀ v ∨ b ∉ fixSet H ϕ₀ v := by
        by_contra hc
        simp only [not_or, not_not] at hc
        exact hk (by simp [θk, l45_fixedData_snd, hc.1, hc.2])
      have hfv : fv v ϕ₀ ≠ 0 := fun h0 => hk (by simp [h0])
      have hF : F ∩ H.comp v ⊆ treeComp H ϕ₀ v := hcv ▸ P.tree v hvs ϕ₀ hfv
      exact lemma_4_3_coin hn hℓ2 hℓn hB H hm F ϕ₀ v hF (hcv ▸ mem_comp_self H a)
        (hcv ▸ hb) hab hfree
  have hcard : (s.card : ℝ) ≤ m := by
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc ‖Q‖ ^ 2 ≤ ‖Z‖ ^ 2 := norm_sq_le_of_inner_sub hinner
    _ ≤ s.card * ∑ v ∈ s, ‖weightMap (condDist ℓ H B F) X
          (fun ϕ => if ϕ a = ϕ b then kv v ϕ else 0)‖ ^ 2 := l45_norm_sq_sum_le _ _
    _ ≤ s.card * ∑ v ∈ s, 32 * ((n : ℝ) + 1) / 2 ^ n *
          ‖weightMap (condDist ℓ H B F) X (fv v)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = s.card * (32 * ((n : ℝ) + 1) / 2 ^ n) *
          ∑ v ∈ s, ‖weightMap (condDist ℓ H B F) X (fv v)‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ m * (32 * ((n : ℝ) + 1) / 2 ^ n) * ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcard hε) P.norm
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε)

/-- **A free vertex meets a vertex of another component with probability `≤ 8/N`** (the free
part of (60)): for a function `g` of the fixed data of `u` (and the outside of its component), the
part where `x` is free satisfies `‖Π^{coin}_{xz} √μ (1[x free] g)‖² ≤ 8/N ‖√μ g‖²` when `z` is in
another component. -/
private theorem l45_free_bound (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4)
    {B : Finset (Pt n)} (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n)
    (F : Finset (Fin m)) {c u x z : Fin m} (hu : u ∈ H.comp c) (hx : x ∈ H.comp c)
    (hz : z ∉ H.comp c) {g : (Fin m → Pt n) → EuclideanSpace ℂ X} (hg : FixedFun H c u g)
    (htree : ∀ ϕ, g ϕ ≠ 0 → F ∩ H.comp c ⊆ treeComp H ϕ u) :
    ‖weightMap (condDist ℓ H B F) X
        (fun ϕ => if ϕ x = ϕ z then (if x ∈ fixSet H ϕ u then 0 else g ϕ) else 0)‖ ^ 2 ≤
      8 / 2 ^ n * ‖weightMap (condDist ℓ H B F) X g‖ ^ 2 := by
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  have hcu : H.comp u = H.comp c := comp_eq_of_mem hu
  let θ : FixedData n m → ℂ := fun κ => if κ.2 x ≠ none then 0 else 1
  have hk : ∀ ϕ, (if x ∈ fixSet H ϕ u then 0 else g ϕ) = θ (fixedData H ϕ u) • g ϕ := by
    intro ϕ
    simp only [θ, l45_fixedData_snd]
    split_ifs <;> simp_all
  have hc := sum_ite_le_of_fixedFun (μ := condDist ℓ H B F) hu
    (FixedFun.smul_fixed hg fun κ _ => θ κ) (fun ϕ => ϕ x = ϕ z) (8 / 2 ^ n) ?_
  · rw [norm_sq_weightMap hμ, norm_sq_weightMap hμ]
    calc ∑ ϕ, condDist ℓ H B F ϕ *
          ‖if ϕ x = ϕ z then (if x ∈ fixSet H ϕ u then 0 else g ϕ) else 0‖ ^ 2
        = ∑ ϕ, (if ϕ x = ϕ z then condDist ℓ H B F ϕ * ‖θ (fixedData H ϕ u) • g ϕ‖ ^ 2
            else 0) := by
          refine Finset.sum_congr rfl fun ϕ _ => ?_
          rw [hk ϕ]
          split_ifs <;> simp
      _ ≤ _ := hc
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϕ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hμ ϕ)
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [← hk ϕ]
          split_ifs <;> simp
  · intro ϕ₀ hk0
    rw [← hk ϕ₀] at hk0
    have hx' : x ∉ fixSet H ϕ₀ u := fun h => hk0 (by simp [h])
    have hg0 : g ϕ₀ ≠ 0 := fun h => hk0 (by simp [h])
    have hF : F ∩ H.comp u ⊆ treeComp H ϕ₀ u := hcu ▸ htree ϕ₀ hg0
    refine lemma_4_3_coin_one hn hℓ2 hℓn hB H hm F ϕ₀ u hF (hcu ▸ hx) hx' (Or.inr fun hr => ?_)
    have hr' : H.graph.Reachable x z := hr.mono fun v w hvw => by
      simp only [freeGraph, SimpleGraph.fromRel_adj] at hvw
      rcases hvw.2 with h | h
      · exact h.1
      · exact h.1.symm
    exact hz (by
      rw [← comp_eq_of_mem hx]
      simp only [AbsForest.comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr')

/-- **(60) Coincidences across components**: `‖Π^{coin}_{ab} ξ‖² ≤ m · 32/N · ‖ξ‖²`. Decompose in
the component of `a`; the part where `a` is free is bounded by `l45_free_bound`; on the part where
`a` is fixed, split by the value `y = ϕ(a)` and decompose in the component of `b`: the part where
`b` is free is bounded again, and the part where both are fixed lies in `S ∩ ker Π^{inj}`. -/
private theorem l45_pair_diff (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    {f : (Fin m → Pt n) → EuclideanSpace ℂ X} (hf : f ∈ coefS H F X)
    (hξ' : weightMap (condDist ℓ H B F) X f ∈
      (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ)
    {a b : Fin m} (hb : b ∉ H.comp a) :
    ‖weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0)‖ ^ 2 ≤
      m * (32 / 2 ^ n) * ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  have hab : a ≠ b := fun h => hb (h ▸ mem_comp_self H a)
  have ha : a ∉ H.comp b := fun h => hb (by rw [comp_eq_of_mem h]; exact mem_comp_self H b)
  have hε : (0 : ℝ) ≤ 8 / 2 ^ n := by positivity
  have hcard : ∀ s : Finset (Fin m), (s.card : ℝ) ≤ m := by
    intro s
    have := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  set w := weightMap (condDist ℓ H B F) X with hw
  obtain ⟨s, fv, P⟩ := l45_pkg_exists (ℓ := ℓ) H B F a hf
  -- the part where `a` is fixed, and its pieces with `ϕ(a) = y`
  let G : (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun ϕ => ∑ v ∈ s, if a ∈ fixSet H ϕ v then fv v ϕ else 0
  let θy : Pt n → FixedData n m → ℂ := fun y κ => if κ.2 a = some y then 1 else 0
  let ry : Pt n → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun y ϕ => ∑ v ∈ s, θy y (fixedData H ϕ v) • fv v ϕ
  have hry : ∀ y ϕ, ry y ϕ = if ϕ a = y then G ϕ else 0 := by
    intro y ϕ
    have h1 : ∀ v, θy y (fixedData H ϕ v) • fv v ϕ =
        if ϕ a = y then (if a ∈ fixSet H ϕ v then fv v ϕ else 0) else 0 := by
      intro v
      simp only [θy, l45_fixedData_snd]
      by_cases h2 : a ∈ fixSet H ϕ v <;> by_cases h3 : ϕ a = y <;> simp [h2, h3]
    simp only [ry, G, h1]
    split_ifs <;> simp
  have hry_mem : ∀ y, ry y ∈ coefS H F X := by
    intro y
    have : ry y = ∑ v ∈ s, fun ϕ => θy y (fixedData H ϕ v) • fv v ϕ := by
      funext ϕ
      rw [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun v hv =>
      l45_smul_mem_coefS (P.sub hv) (P.mem v hv) (P.fixed v hv) (P.min v hv) (θy y)
  have hpk : ∀ y, ∃ s' rv, l45_Pkg ℓ H B F b (ry y) s' rv := fun y =>
    l45_pkg_exists H B F b (hry_mem y)
  choose sy rvy Py using hpk
  have hrv_supp : ∀ y, ∀ u ∈ sy y, ∀ ϕ, 0 < condDist ℓ H B F ϕ → rvy y u ϕ ≠ 0 → ϕ a = y :=
    fun y => (Py y).supp (fun ϕ => ϕ a = y) (fun ϕ ψ h => by rw [h a ha])
      fun ϕ hϕ => by
        by_contra hc
        exact hϕ (by rw [hry y ϕ]; simp [hc])
  -- the pieces
  let kv : Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun v ϕ => if a ∈ fixSet H ϕ v then 0 else fv v ϕ
  let kb : Pt n → Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun y u ϕ => if b ∈ fixSet H ϕ u then 0 else rvy y u ϕ
  let θb : Pt n → FixedData n m → ℂ := fun y κ => if κ.2 b = some y then 1 else 0
  let T : Pt n → Fin m → (Fin m → Pt n) → EuclideanSpace ℂ X :=
    fun y u ϕ => θb y (fixedData H ϕ u) • rvy y u ϕ
  have hiii : ∀ y u ϕ, (if ϕ b = y then rvy y u ϕ else 0) =
      (if ϕ b = y then kb y u ϕ else 0) + T y u ϕ := by
    intro y u ϕ
    simp only [kb, T, θb, l45_fixedData_snd]
    by_cases h2 : b ∈ fixSet H ϕ u <;> by_cases h3 : ϕ b = y <;> simp [h2, h3]
  set Q := w (fun ϕ => if ϕ a = ϕ b then f ϕ else 0) with hQdef
  set A := ∑ v ∈ s, w (fun ϕ => if ϕ a = ϕ b then kv v ϕ else 0) with hA
  set Bv := ∑ y, ∑ u ∈ sy y, w (fun ϕ => if ϕ b = y then kb y u ϕ else 0) with hBv
  set Tv := ∑ y, ∑ u ∈ sy y, w (T y u) with hTv
  have hQ : Q = A + Bv + Tv := by
    simp only [hQdef, hA, hBv, hTv, ← map_sum, ← map_add]
    refine weightMap_congr hμ fun ϕ hϕ => ?_
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [add_assoc, ← Finset.sum_add_distrib,
      ← Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => (hiii y u ϕ).symm]
    have h4 : ∀ y, ∑ u ∈ sy y, (if ϕ b = y then rvy y u ϕ else 0) =
        if ϕ b = y then ry y ϕ else 0 := by
      intro y
      rw [(Py y).sum_eq ϕ hϕ]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun y _ => h4 y, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [hry (ϕ b) ϕ, P.sum_eq ϕ hϕ]
    split_ifs with h
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [kv]
      split_ifs <;> simp
    · simp
  have hinner : ⟪Q, (A + Bv) - Q⟫_ℂ = 0 := by
    rw [hQ, sub_add_cancel_left, inner_neg_right, ← hQ, hTv, inner_sum]
    rw [Finset.sum_eq_zero fun y _ => ?_, neg_zero]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    refine l45_inner_coin_eq_zero hξ' hab (l45_smul_mem_coefS ((Py y).sub hu) ((Py y).mem u hu)
      ((Py y).fixed u hu) ((Py y).min u hu) (θb y)) fun ϕ hϕ hne => ?_
    have hr : rvy y u ϕ ≠ 0 := fun h0 => hne (by
      change θb y (fixedData H ϕ u) • rvy y u ϕ = 0
      rw [h0, smul_zero])
    have hθ : θb y (fixedData H ϕ u) ≠ 0 := fun h0 => hne (by
      change θb y (fixedData H ϕ u) • rvy y u ϕ = 0
      rw [h0, zero_smul])
    have hby : ϕ b = y := by
      simp only [θb, l45_fixedData_snd] at hθ
      by_contra hc
      split_ifs at hθ <;> simp_all
    rw [hrv_supp y u hu ϕ hϕ hr, hby]
  -- the free part at `a`
  have hAn : ‖A‖ ^ 2 ≤ m * (8 / 2 ^ n) * ‖w f‖ ^ 2 := by
    calc ‖A‖ ^ 2 ≤ s.card * ∑ v ∈ s, ‖w (fun ϕ => if ϕ a = ϕ b then kv v ϕ else 0)‖ ^ 2 :=
          l45_norm_sq_sum_le _ _
      _ ≤ s.card * ∑ v ∈ s, 8 / 2 ^ n * ‖w (fv v)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _)
          exact l45_free_bound hn hℓ2 hℓn hB H hm F (P.sub hv) (mem_comp_self H a) hb
            (P.fixed v hv) (P.tree v hv)
      _ = s.card * (8 / 2 ^ n) * ∑ v ∈ s, ‖w (fv v)‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
      _ ≤ m * (8 / 2 ^ n) * ‖w f‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hcard s) hε) P.norm
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε)
  -- the free part at `b`
  have hBy : ∀ y, ‖∑ u ∈ sy y, w (fun ϕ => if ϕ b = y then kb y u ϕ else 0)‖ ^ 2 ≤
      m * (8 / 2 ^ n) * ‖w (ry y)‖ ^ 2 := by
    intro y
    have hterm : ∀ u ∈ sy y, ‖w (fun ϕ => if ϕ b = y then kb y u ϕ else 0)‖ ^ 2 ≤
        8 / 2 ^ n * ‖w (rvy y u)‖ ^ 2 := by
      intro u hu
      have hfb := l45_free_bound hn hℓ2 hℓn hB H hm F ((Py y).sub hu) (mem_comp_self H b) ha
        ((Py y).fixed u hu) ((Py y).tree u hu)
      refine le_of_eq_of_le ?_ hfb
      rw [hw, norm_sq_weightMap hμ, norm_sq_weightMap hμ]
      refine Finset.sum_congr rfl fun ϕ _ => ?_
      rcases (hμ ϕ).lt_or_eq with hp | hp
      · by_cases hk : rvy y u ϕ = 0
        · simp [kb, hk]
        · have hay := hrv_supp y u hu ϕ hp hk
          simp only [kb, hay]
      · rw [← hp, zero_mul, zero_mul]
    calc ‖∑ u ∈ sy y, w (fun ϕ => if ϕ b = y then kb y u ϕ else 0)‖ ^ 2
        ≤ (sy y).card * ∑ u ∈ sy y, ‖w (fun ϕ => if ϕ b = y then kb y u ϕ else 0)‖ ^ 2 :=
          l45_norm_sq_sum_le _ _
      _ ≤ (sy y).card * ∑ u ∈ sy y, 8 / 2 ^ n * ‖w (rvy y u)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
      _ = (sy y).card * (8 / 2 ^ n) * ∑ u ∈ sy y, ‖w (rvy y u)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ m * (8 / 2 ^ n) * ‖w (ry y)‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hcard _) hε) (Py y).norm
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε)
  have hBn : ‖Bv‖ ^ 2 ≤ m * (8 / 2 ^ n) * ‖w f‖ ^ 2 := by
    let K : Pt n → (Fin m → Pt n) → EuclideanSpace ℂ X := fun y ϕ => ∑ u ∈ sy y, kb y u ϕ
    have e1 : ∀ y, ∑ u ∈ sy y, w (fun ϕ => if ϕ b = y then kb y u ϕ else 0) =
        w (fun ϕ => if ϕ b = y then K y ϕ else 0) := by
      intro y
      rw [← map_sum]
      congr 1
      funext ϕ
      rw [Finset.sum_apply]
      split_ifs <;> simp [K]
    have e2 : Bv = w (fun ϕ => ∑ y, if ϕ b = y then K y ϕ else 0) := by
      rw [hBv, Finset.sum_congr rfl fun y _ => e1 y, ← map_sum]
      congr 1
      funext ϕ
      rw [Finset.sum_apply]
    have e3 : ∑ y, ‖w (ry y)‖ ^ 2 = ‖w G‖ ^ 2 := by
      have : G = fun ϕ => ∑ y, if ϕ a = y then G ϕ else 0 := by
        funext ϕ
        rw [Finset.sum_ite_eq]
        simp
      rw [this, hw, l45_norm_sq_sum_ite hμ a (fun _ => G)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 3
      funext ϕ
      rw [hry y ϕ]
    rw [e2, hw, l45_norm_sq_sum_ite hμ b K]
    calc ∑ y, ‖weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ b = y then K y ϕ else 0)‖ ^ 2
        ≤ ∑ y, m * (8 / 2 ^ n) * ‖w (ry y)‖ ^ 2 := Finset.sum_le_sum fun y _ => by
          rw [← hw, ← e1 y]
          exact hBy y
      _ = m * (8 / 2 ^ n) * ‖w G‖ ^ 2 := by rw [← Finset.mul_sum, e3]
      _ ≤ m * (8 / 2 ^ n) * ‖w f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left P.norm_fix (mul_nonneg (Nat.cast_nonneg _) hε)
  calc ‖Q‖ ^ 2 ≤ ‖A + Bv‖ ^ 2 := norm_sq_le_of_inner_sub hinner
    _ ≤ 2 * ‖A‖ ^ 2 + 2 * ‖Bv‖ ^ 2 := norm_sq_add_le_two_mul _ _
    _ ≤ 2 * (m * (8 / 2 ^ n) * ‖w f‖ ^ 2) + 2 * (m * (8 / 2 ^ n) * ‖w f‖ ^ 2) := by
        linarith
    _ = m * (32 / 2 ^ n) * ‖w f‖ ^ 2 := by ring

/-! ### Lemma 4.5 -/

/-- **[WT26, Lemma 4.5], injectivity bound**: for `ξ` in the coefficient space and orthogonal to
`ker(Π^{inj}|_S)`, `‖(1 − Π^{inj}) ξ‖² ≤ 32 (n + 1) m³/N ‖ξ‖²`. -/
theorem lemma_4_5 (hn : 16 ≤ n) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n - 4) {B : Finset (Pt n)}
    (hB : IsBdSet n ℓ B) (H : AbsForest n m) (hm : 8 * m * B.card ≤ 2 ^ n) (F : Finset (Fin m))
    {ξ : EuclideanSpace ℂ ((Fin m → Pt n) × X)} (hξ : ξ ∈ coefSub ℓ H B F X)
    (hξ' : ξ ∈ (coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap)ᗮ) :
    ‖ξ - injProj n m X ξ‖ ^ 2 ≤ 32 * (n + 1) * m ^ 3 / 2 ^ n * ‖ξ‖ ^ 2 := by
  obtain ⟨f, hf, rfl⟩ := hξ
  have hμ := l45_condDist_nonneg (ℓ := ℓ) H B F
  have hc0 : (0 : ℝ) ≤ m * (32 * ((n : ℝ) + 1) / 2 ^ n) *
      ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by positivity
  calc ‖weightMap (condDist ℓ H B F) X f - injProj n m X (weightMap (condDist ℓ H B F) X f)‖ ^ 2
      ≤ ∑ a, ∑ b ∈ Finset.univ.erase a,
          ‖weightMap (condDist ℓ H B F) X (fun ϕ => if ϕ a = ϕ b then f ϕ else 0)‖ ^ 2 :=
        l45_union hμ f
    _ ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, (m * (32 * ((n : ℝ) + 1) / 2 ^ n) *
          ‖weightMap (condDist ℓ H B F) X f‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        by_cases hba : b ∈ H.comp a
        · exact l45_pair_same hn hℓ2 hℓn hB H hm F hf hξ' hab hba
        · refine (l45_pair_diff hn hℓ2 hℓn hB H hm F hf hξ' hba).trans ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (sq_nonneg _)
          gcongr
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, (m * (32 * ((n : ℝ) + 1) / 2 ^ n) *
          ‖weightMap (condDist ℓ H B F) X f‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ => hc0
    _ = 32 * (n + 1) * m ^ 3 / 2 ^ n * ‖weightMap (condDist ℓ H B F) X f‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Pythagoras for a diagonal projector. -/
private theorem l45_norm_sq_diagProj {Y : Type} [Fintype Y] (p : Y → Prop)
    (ψ : EuclideanSpace ℂ Y) :
    ‖diagProj p ψ‖ ^ 2 + ‖ψ - diagProj p ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, PiLp.sub_apply, diagProj_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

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
  obtain ⟨ξ₀, hξ₀, rfl⟩ := hη
  set K := coefSub ℓ H B F X ⊓ LinearMap.ker (injProj n m X).toLinearMap with hK
  have hPK : K.starProjection ξ₀ ∈ K := K.starProjection_apply_mem ξ₀
  have hξS : ξ₀ - K.starProjection ξ₀ ∈ coefSub ℓ H B F X :=
    Submodule.sub_mem _ hξ₀ (Submodule.mem_inf.1 hPK).1
  have hξK : ξ₀ - K.starProjection ξ₀ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal ξ₀
  have hP : injProj n m X (ξ₀ - K.starProjection ξ₀) = injProj n m X ξ₀ := by
    have h0 : injProj n m X (K.starProjection ξ₀) = 0 := (Submodule.mem_inf.1 hPK).2
    rw [map_sub, h0, sub_zero]
  refine ⟨ξ₀ - K.starProjection ξ₀, Submodule.mem_inf.2 ⟨hξS, hξK⟩, hP, ?_, ?_⟩
  · set ξ := ξ₀ - K.starProjection ξ₀
    have h45 := lemma_4_5 hn hℓ2 hℓn hB H hm F hξS hξK
    have hpy := l45_norm_sq_diagProj (fun p : (Fin m → Pt n) × X => Function.Injective p.1) ξ
    have hc : 32 * ((n : ℝ) + 1) * (m : ℝ) ^ 3 / 2 ^ n ≤ 1 / 2 := by
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ h2]
      have : (64 * (n + 1) * m ^ 3 : ℝ) ≤ 2 ^ n := by exact_mod_cast hm'
      linarith
    change ‖ξ‖ ^ 2 ≤ 2 * ‖injProj n m X ξ₀‖ ^ 2
    rw [← hP]
    change ‖diagProj _ ξ‖ ^ 2 + ‖ξ - diagProj _ ξ‖ ^ 2 = ‖ξ‖ ^ 2 at hpy
    change ‖ξ - diagProj _ ξ‖ ^ 2 ≤ _ at h45
    change ‖ξ‖ ^ 2 ≤ 2 * ‖diagProj _ ξ‖ ^ 2
    have hnn : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    nlinarith
  · intro ξ' hξ' hP'
    have hd : ξ' - (ξ₀ - K.starProjection ξ₀) ∈ K ⊓ Kᗮ := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.sub_mem _
        (Submodule.mem_inf.1 hξ').1 hξS, ?_⟩, Submodule.sub_mem _ (Submodule.mem_inf.1 hξ').2 hξK⟩
      change injProj n m X (ξ' - (ξ₀ - K.starProjection ξ₀)) = 0
      rw [map_sub, hP, hP']; exact sub_self _
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hd
    exact sub_eq_zero.1 hd

end QuantumQueryProblems.WeldedTrees.Good
