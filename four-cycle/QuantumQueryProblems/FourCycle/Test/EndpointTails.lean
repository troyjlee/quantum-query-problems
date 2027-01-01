import QuantumQueryProblems.FourCycle

/-!
# Statement checks: milestone E4 of the endpoint plan

Compiled by the default build (target `QuantumQueryProblemsChecks`, which imports it), and run
directly on every CI run:

    lake env lean --trust=0 four-cycle/QuantumQueryProblems/FourCycle/Test/EndpointTails.lean

Milestone E4 of `four-cycle/ENDPOINT_FORMALIZATION_PLAN.md` (module `Subgraph.EndpointTails`)
proves the completion tails of the working notes (`cyclic-patterns.tex`, "At the critical planting
density", subhead "Control partial copies through one edge"): with high probability under the
negative law, for every slot `a` with `x + a` legal, at most `O(1/p)` slots `j ≠ a` lie with `a`
in a critical copy whose other slots are present in `x`. This file checks, with every statement
written out in full:

* **the general statements**: the definitions (partial labellings, roles and root sets,
  placements and completions, the completion and partner events, the constants) and every
  headline theorem, from the moment bound for an arbitrary family of required sets to the partner
  tail at the cap witnesses;
* **the regression**: S2's count `Y_i` and its prefix sum are the family of pairs at a slot, and
  `moment_le_of_prefixSum_le` of `Subgraph.Tails` is the general moment bound for that family;
* **the form milestone E5 uses**: the partner event read at `x` itself and at `x` with a slot
  cleared, and the failure bound `2^{m+v} m² / n^{A+3}` at the moment order `momentOrder (A + v) n`
  of decision E-D4, whose moment threshold holds for all large `n` (`moment_threshold_order`);
* **two squares sharing an edge** (`squaresSharingEdge`, milestone E0, `m = 7`, `v = 6`,
  `L_* = 128`): the two kinds of root set. For the whole pattern with the shared edge `0 1` in the
  role of `a` and the edge `1 2` of the square `0, 1, 2, 3` in the role of `j`, the root set is the
  other square `0, 1, 4, 5`: its placements through `a` are squares through `a`, which only the
  cap bounds. A completion type `J` with `R₀ ⊊ J` costs a further factor `n^{−γ}` by the critical
  gap; the type `J = R₀` (no required edge sent into `U`) has only the weak inequality
  `w(R₀) ≥ w(H)`, and costs `O(1/p)` (for one placement in `K_{n,n}`, `(n − 2)² p² = Θ(1/p)` at
  `p = c n^{−2/3}`). With the roles
  exchanged the root set is the single edge `1 2`. The constants are `K_c = 2^{13} c` and
  `K_T = 2^{34} · 3^6 · 49 · c`.
-/

open QuantumQueryComplexity Finset
open QuantumQueryProblems.FourCycle.Subgraph
open QuantumQueryProblems.FourCycle (Density)

/-! ## The general statements -/

section General

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ### The moment of a family of required sets -/

example {α : Type} (A : Finset α) (rs : α → Finset ι) (x : ι → Bool) :
    reqCount A rs x = (A.filter fun a => Present (rs a) x).card := rfl

example {α : Type} (A : Finset α) (rs : α → Finset ι) (p : ℝ) (U : Finset ι) :
    reqPrefixSum A rs p U = ∑ a ∈ A, p ^ (rs a \ U).card := rfl

/-- **The moment bound for an arbitrary family** (the generalization of
`moment_le_of_prefixSum_le`). -/
example {α : Type} (A : Finset α) (rs : α → Finset ι) {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 0 ≤ κ)
    (b B : ℕ) (hb : ∀ a ∈ A, (T.verts (rs a)).card ≤ b)
    (hΦ : ∀ U : Finset ι, (T.verts U).card + b ≤ B → reqPrefixSum A rs p U ≤ κ)
    (k : ℕ) (U : Finset ι) (hU : (T.verts U).card + b * k ≤ B) :
    ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0) * (reqCount A rs x : ℝ) ^ k)
      ≤ p ^ U.card * κ ^ k :=
  moment_le_of_reqPrefixSum_le T hp0 hκ b B hb hΦ k U hU

example (ρ : FinDist (ι → Bool)) (Z : (ι → Bool) → ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ)
    (hm : ∑ x : ι → Bool, ρ.mass x * (Z x : ℝ) ^ k ≤ κ ^ k) :
    ρ.probOf (fun x => 2 * κ < Z x) ≤ (2 ^ k)⁻¹ :=
  probOf_two_mul_lt_le_of_moment ρ Z hκ k hm

/-! ### Partial labellings -/

example (F : V → Option W) (g : Sym2 V) (k : ι) :
    Sends T F g k ↔ Sym2.map F g = Sym2.map some (T.ends k) := Iff.rfl

example (P : Finset (Sym2 V)) (F : V → Option W) :
    IsLab T P F ↔ (∀ u, F u = none ↔ u ∉ support P) ∧
      (∀ u ∈ support P, ∀ u' ∈ support P, F u = F u' → u = u') ∧ ∀ g ∈ P, ∃ k, Sends T F g k :=
  Iff.rfl

example (F : V → Option W) (Q : Finset (Sym2 V)) (k : ι) :
    k ∈ labSlots T F Q ↔ ∃ g ∈ Q, Sends T F g k := mem_labSlots

/-- The partial map of a map on the support, and the restriction to the support of `R`. -/
example (P : Finset (Sym2 V)) (f : support P → W) (u : V) :
    optLab f u = if h : u ∈ support P then some (f ⟨u, h⟩) else none := rfl

example (R : Finset (Sym2 V)) (F : V → Option W) (u : V) :
    restrictLab R F u = if u ∈ support R then F u else none := rfl

/-- **The copies of the graph of an edge set are the slot sets of its partial labellings.** -/
example (P : Finset (Sym2 V)) (hP : ∀ e ∈ P, ¬ e.IsDiag) (S : Finset ι) :
    S ∈ T.slotCopies (edgeGraph P) ↔ ∃ F, IsLab T P F ∧ labSlots T F P = S :=
  mem_slotCopies_edgeGraph_iff hP

example (P R : Finset (Sym2 V)) (F : V → Option W) (hF : IsLab T P F) (hRP : R ⊆ P) :
    IsLab T R (restrictLab R F) ∧ ∀ u ∈ support R, restrictLab R F u = F u :=
  ⟨hF.restrictLab hRP, fun _ hu => restrictLab_of_mem hu⟩

/-! ### Roles and root sets -/

example (P : Finset (Sym2 V)) (e e' : Sym2 V) :
    critBetween H P e e' = P.powerset.filter fun R => Critical H R ∧ e ∈ R ∧ e' ∉ R := rfl

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) :
    r ∈ roles H ↔ Critical H r.1 ∧ r.2.1 ∈ r.1 ∧ r.2.2 ∈ r.1 ∧ r.2.1 ≠ r.2.2 := mem_roles

example : (roles H).card ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 := card_roles_le

example (P : Finset (Sym2 V)) (e e' : Sym2 V) (he : e ∈ P) (hne : e ≠ e') :
    e ∈ rootSet H P e e' ∧ e' ∉ rootSet H P e e' ∧ rootSet H P e e' ⊆ P ∧
      (Critical H (rootSet H P e e') ∨ rootSet H P e e' = {e}) :=
  ⟨mem_rootSet P e e', notMem_rootSet hne, rootSet_subset he, critical_rootSet_or P e e'⟩

example (P : Finset (Sym2 V)) (e e' : Sym2 V) (h : ¬ (critBetween H P e e').Nonempty) :
    rootSet H P e e' = {e} := rootSet_of_not_nonempty h

/-- **The root set is inclusion-maximal.** -/
example (P J : Finset (Sym2 V)) (e e' : Sym2 V) (hRJ : rootSet H P e e' ⊆ J) (hJP : J ⊆ P)
    (hJ : e' ∉ J) (hc : Critical H J) : J = rootSet H P e e' :=
  eq_rootSet_of_critical hRJ hJP hJ hc

example (P J : Finset (Sym2 V)) (e e' : Sym2 V) (hP : P ⊆ H.edgeFinset) (he : e ∈ P)
    (hRJ : rootSet H P e e' ⊂ J) (hJP : J ⊆ P) (hJ : e' ∉ J) :
    weight (thetaP H) H.edgeFinset ≤ weight (thetaP H) (rootSet H P e e') ∧
      weight (thetaP H) H.edgeFinset + criticalGap H ≤ weight (thetaP H) J :=
  ⟨weight_le_weight_rootSet hP he, weight_add_criticalGap_le_of_rootSet_ssubset hP hRJ hJP hJ⟩

/-! ### Placements, completions and the prefix sums -/

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) :
    placements T H r = univ.filter (IsLab T (rootSet H r.1 r.2.1 r.2.2)) := rfl

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W) :
    completions T H r Φ = univ.filter fun F =>
      IsLab T r.1 F ∧ ∀ u ∈ support (rootSet H r.1 r.2.1 r.2.2), F u = Φ u := rfl

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (F : V → Option W) :
    compReq T H r F = labSlots T F (r.1 \ insert r.2.2 (rootSet H r.1 r.2.1 r.2.2)) := rfl

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (Φ : V → Option W) (x : ι → Bool) :
    compCount T H r Φ x =
      ((completions T H r Φ).filter fun F => Present (compReq T H r F) x).card := rfl

/-- **The type of a completion** against `U`: the root set and the required edges (those of
`P ∖ (R₀ ∪ {e'})`) that `F` sends into `U`; `e'` never counts, even when its slot is in `U`. -/
example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (U : Finset ι) (F : V → Option W) :
    compType T H r U F = rootSet H r.1 r.2.1 r.2.2 ∪
      (r.1 \ insert r.2.2 (rootSet H r.1 r.2.1 r.2.2)).filter fun g => ∃ k ∈ U, Sends T F g k :=
  rfl

example (c : ℝ) : completionConst H c = 2 ^ (H.edgeFinset.card + Fintype.card V) * c := rfl

/-- **The prefix sums of the completions are at most `K_c/p`.** -/
example (hn : 1 ≤ n) (c p : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p)
    (hp : p ≤ c * (n : ℝ) ^ (-thetaP H)) (r : Finset (Sym2 V) × Sym2 V × Sym2 V)
    (hr : r ∈ roles H) (Φ : V → Option W) (U : Finset ι) (L : ℕ) (hUL : (T.verts U).card ≤ L)
    (hL1 : 1 ≤ L) (hLn : (L : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    reqPrefixSum (completions T H r Φ) (compReq T H r) p U ≤ completionConst H c / p :=
  prefixSum_completions_le hn hc0 hc1 hp0 hp hr Φ U hUL hL1 hLn

/-! ### The moment bound and the union bound -/

/-- **The moment of a completion count** under the product law. -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hn : 1 ≤ n) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H)
    (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (hr : r ∈ roles H) (Φ : V → Option W) :
    ∑ x : ι → Bool, (prior T H hE q).mass x * (compCount T H r Φ x : ℝ) ^ k
      ≤ (completionConst H c / q.p) ^ k :=
  prior_moment_compCount_le hE q hn hc0 hc1 hp k hk hr Φ

example (κ : ℝ) (x : ι → Bool) :
    CompGood T H κ x ↔ ∀ r ∈ roles H, ∀ Φ ∈ placements T H r, (compCount T H r Φ x : ℝ) ≤ κ :=
  Iff.rfl

example (hn : 1 ≤ n) (r : Finset (Sym2 V) × Sym2 V × Sym2 V) :
    (placements T H r).card ≤ (2 * n) ^ Fintype.card V := card_placements_le hn r

/-- **The union bound over placements**, for every extra family. -/
example (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density) (hn : 1 ≤ n) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE Fc q).probOf
        (fun x => ¬ CompGood T H (2 * (completionConst H c / q.p)) x)
      ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (2 * n) ^ Fintype.card V / 2 ^ k :=
  Extra.negDist_probOf_not_compGood_le hE Fc q hn hc0 hc1 hp k hk

/-! ### The partners -/

example (x : ι → Bool) (a : ι) :
    critPartners T H x a = (univ.erase a).filter fun j =>
      ∃ S ∈ critCopies T H, a ∈ S ∧ j ∈ S ∧ ∀ k ∈ S, k ≠ a → k ≠ j → x k = true := rfl

example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (a : ι) (z : ι → Bool) :
    placementsAt T H r a z = (placements T H r).filter fun Φ =>
      Sends T Φ r.2.1 a ∧ Present (labSlots T Φ (rootSet H r.1 r.2.1 r.2.2)) z := rfl

example (c : ℝ) :
    partnerConst H c = 2 * (2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2
      * (Lstar H * Fintype.card V ^ Fintype.card V)) * completionConst H c := rfl

example (κ : ℝ) (x : ι → Bool) :
    PartnersGood T H κ x ↔ ∀ y ≤ x, ∀ a, Legal T H (Function.update y a true) →
      ((critPartners T H y a).card : ℝ) ≤ κ := Iff.rfl

/-- **The cap bounds the placements through a slot.** -/
example (r : Finset (Sym2 V) × Sym2 V × Sym2 V) (hr : r ∈ roles H) (a : ι) (z : ι → Bool)
    (hcap : critCount T H z a ≤ Lstar H) :
    (placementsAt T H r a z).card ≤ Lstar H * Fintype.card V ^ Fintype.card V :=
  card_placementsAt_le hr hcap

/-- **The partner bound on the completion event.** -/
example (κ : ℝ) (hκ : 0 ≤ κ) (x y : ι → Bool) (hx : CompGood T H κ x) (hyx : y ≤ x) (a : ι)
    (hcap : critCount T H (Function.update y a true) a ≤ Lstar H) :
    ((critPartners T H y a).card : ℝ)
      ≤ (roles H).card * (Lstar H * Fintype.card V ^ Fintype.card V) * κ :=
  card_critPartners_le_of_compGood hκ hx hyx hcap

example (c p : ℝ) (hc : 0 ≤ c) (hp : 0 < p) (x : ι → Bool)
    (hx : CompGood T H (2 * (completionConst H c / p)) x) :
    PartnersGood T H (partnerConst H c / p) x :=
  partnersGood_of_compGood hc hp hx

/-! ### The partner tails -/

/-- **The partner tail**, for every extra family. -/
example (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density) (hn : 1 ≤ n) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (k : ℕ)
    (hk : ((Fintype.card V * k : ℕ) : ℝ) ^ Fintype.card V ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE Fc q).probOf (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ H.edgeFinset.card * H.edgeFinset.card ^ 2 * (2 * n) ^ Fintype.card V / 2 ^ k :=
  Extra.negDist_probOf_not_partnersGood_le hE Fc q hn hc0 hc1 hp k hk

/-- **The partner tail with failure probability `O(n^{−(A+3)})`**, for every extra family. -/
example (hE : H.edgeFinset.Nonempty) (Fc : ExtraFamily T H) (q : Density) (hn : 1 ≤ n) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE Fc q).probOf (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3) :=
  Extra.negDist_probOf_not_partnersGood_le_pow hE Fc q hn hc0 hc1 hp A hk

/-- **The partner tail at the cap witnesses**, where the negative law is the prior conditioned on
legality. -/
example (hE : H.edgeFinset.Nonempty) (q : Density) (hn : 1 ≤ n) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hp : q.p ≤ c * (n : ℝ) ^ (-thetaP H)) (A : ℕ)
    (hk : ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H) :
    (Extra.negDist T H hE (capFamily T H) q).probOf
        (fun x => ¬ PartnersGood T H (partnerConst H c / q.p) x)
      ≤ 2 ^ (H.edgeFinset.card + Fintype.card V) * H.edgeFinset.card ^ 2 / (n : ℝ) ^ (A + 3) :=
  negDist_capFamily_probOf_not_partnersGood_le_pow hE q hn hc0 hc1 hp A hk

end General

/-! ## The regression: S2's count is a family of required sets -/

section Regression

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

example (i : ι) (x : ι → Bool) : yCount T H i x = reqCount (pairs T H i) (req i) x :=
  yCount_eq_reqCount T H i x

example (i : ι) (p : ℝ) (U : Finset ι) :
    prefixSum T H i p U = reqPrefixSum (pairs T H i) (req i) p U :=
  prefixSum_eq_reqPrefixSum T H i p U

/-- **`moment_le_of_prefixSum_le` of `Subgraph.Tails` from the general moment bound**, with
`b = v`: the required slots of a pair span at most `v` vertices. -/
example {p κ : ℝ} (hp0 : 0 ≤ p) (hκ : 0 ≤ κ) (i : ι) (B : ℕ)
    (hΦ : ∀ U : Finset ι, (T.verts U).card + Fintype.card V ≤ B → prefixSum T H i p U ≤ κ) :
    ∀ (k : ℕ) (U : Finset ι), (T.verts U).card + Fintype.card V * k ≤ B →
      ∑ x : ι → Bool, bernMass p x * ((if Present U x then 1 else 0) * (yCount T H i x : ℝ) ^ k)
        ≤ p ^ U.card * κ ^ k :=
  moment_le_of_reqPrefixSum_le (A := pairs T H i) (rs := req i) T hp0 hκ (Fintype.card V) B
    (fun P hP => (card_le_card (T.verts_mono (req_subset i P))).trans
      (Host.card_verts_le (mem_pairs.1 hP).1)) hΦ

end Regression

/-! ## The form milestone E5 uses -/

section FormE5

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] {n : ℕ}
  [Fintype V] [DecidableEq V] (T : Host ι W n) (H : SimpleGraph V) [DecidableRel H.Adj]

omit [Fintype ι] in
/-- Clearing a slot gives a smaller input. -/
theorem update_false_le (x : ι → Bool) (i : ι) : Function.update x i false ≤ x := by
  intro k
  rcases eq_or_ne k i with rfl | h
  · rw [Function.update_self]
    exact Bool.false_le _
  · rw [Function.update_of_ne h]

/-- **The partner event at `x`**: every slot `a` with `x + a` legal has `|T_a(x)| ≤ κ`. -/
example (κ : ℝ) (x : ι → Bool) (hx : PartnersGood T H κ x) (a : ι)
    (hleg : Legal T H (Function.update x a true)) : ((critPartners T H x a).card : ℝ) ≤ κ :=
  hx x le_rfl a hleg

/-- **The partner event at `z = x ∖ {i}`** (the vacant case of the notes): `|T_i(z)| ≤ κ` when
`z + i` is legal, and `|T_a(z)| ≤ κ` for a slot `a ≠ i` of `x` when `z` is legal. -/
example (κ : ℝ) (x : ι → Bool) (hx : PartnersGood T H κ x) (i a : ι) (hai : a ≠ i)
    (hax : x a = true)
    (hi : Legal T H (Function.update (Function.update x i false) i true))
    (hz : Legal T H (Function.update x i false)) :
    ((critPartners T H (Function.update x i false) i).card : ℝ) ≤ κ ∧
      ((critPartners T H (Function.update x i false) a).card : ℝ) ≤ κ := by
  refine ⟨hx _ (update_false_le x i) i hi, hx _ (update_false_le x i) a ?_⟩
  have hza : Function.update (Function.update x i false) a true = Function.update x i false := by
    rw [Function.update_eq_self_iff, Function.update_of_ne hai, hax]
  rwa [hza]

/-- **The moment threshold can be met** at the order `momentOrder (A + v) n` of decision E-D4:
by `moment_threshold_order` (`Subgraph.ParametersD`) at `A + v`, it holds for every `n ≥ 2^{k₀}`
once `(v (A + v + 3) k₀)^e ≤ 2^{k₀ − 1}`, `2e ≤ k₀` and `v ≤ γ e`, `γ = criticalGap H > 0`; such
`e` and `k₀` exist for every `A`, since the left side is polynomial in `k₀`. -/
example (hE : H.edgeFinset.Nonempty) (A e k₀ : ℕ) (hk₀ : 1 ≤ k₀) (he : 2 * e ≤ k₀)
    (h0 : (Fintype.card V * (A + Fintype.card V + 3) * k₀) ^ e ≤ 2 ^ (k₀ - 1))
    (hn : 2 ^ k₀ ≤ n) (hve : (Fintype.card V : ℝ) ≤ criticalGap H * e) :
    ((Fintype.card V * momentOrder (A + Fintype.card V) n : ℕ) : ℝ) ^ Fintype.card V
      ≤ (n : ℝ) ^ criticalGap H :=
  moment_threshold_order (le_trans (by norm_num) (two_le_card_of_edgeFinset_nonempty hE)) hk₀ he
    h0 hn criticalGap_pos.le hve

end FormE5

/-! ## Two squares sharing an edge -/

section TwoSquares

theorem squareA_card : squareA.card = 4 := by decide

theorem squareB_card : squareB.card = 4 := by decide

theorem critical_squareB : Critical squaresSharingEdge squareB :=
  (critical_squaresSharingEdge_iff (by rw [squareB_card]; omega)).2 (Or.inr (Or.inl rfl))

/-- A critical edge set of the two squares is a single edge, a square or the whole pattern. -/
theorem critical_squaresSharingEdge_cases {J : Finset (Sym2 (Fin 6))}
    (hJ : Critical squaresSharingEdge J) :
    J.card = 1 ∨ J = squareA ∨ J = squareB ∨ J = squaresSharingEdge.edgeFinset := by
  rcases Nat.lt_or_ge J.card 2 with h | h
  · exact Or.inl (by have := card_pos.2 hJ.2.1; omega)
  · exact Or.inr ((critical_squaresSharingEdge_iff h).1 hJ)

/-- **A square as root set**: for the whole pattern with the shared edge `0 1` in the role of `a`
and the edge `1 2` of the square `0, 1, 2, 3` in the role of `j`, the root set is the square
`0, 1, 4, 5`. -/
theorem rootSet_squaresSharingEdge_shared :
    rootSet squaresSharingEdge squaresSharingEdge.edgeFinset s(0, 1) s(1, 2) = squareB := by
  refine rootSet_eq_of_forall_card_lt
    (mem_critBetween.2 ⟨squareB_subset, critical_squareB, by decide, by decide⟩) fun J hJ hne => ?_
  obtain ⟨-, hc, he, he'⟩ := mem_critBetween.1 hJ
  rw [squareB_card]
  rcases critical_squaresSharingEdge_cases hc with h | rfl | rfl | rfl
  · omega
  · exact absurd (by decide) he'
  · exact absurd rfl hne
  · exact absurd (by decide) he'

/-- **A single edge as root set**: with the roles exchanged, every critical set containing `1 2`
and avoiding `0 1` is the edge `1 2` itself. -/
theorem rootSet_squaresSharingEdge_side :
    rootSet squaresSharingEdge squaresSharingEdge.edgeFinset s(1, 2) s(0, 1) = {s(1, 2)} := by
  have he : s(1, 2) ∈ squaresSharingEdge.edgeFinset := by decide
  refine rootSet_eq_of_forall_card_lt
    (mem_critBetween.2 ⟨singleton_subset_iff.2 he, critical_singleton_squaresSharingEdge he,
      mem_singleton_self _, by decide⟩) fun J hJ hne => ?_
  obtain ⟨-, hc, he1, he'⟩ := mem_critBetween.1 hJ
  exfalso
  rcases critical_squaresSharingEdge_cases hc with h | rfl | rfl | rfl
  · obtain ⟨g, rfl⟩ := card_eq_one.1 h
    exact hne (by rw [mem_singleton.1 he1])
  · exact he' (by decide)
  · exact absurd he1 (by decide)
  · exact he' (by decide)

/-- Both roles are roles of the whole pattern. -/
example : (squaresSharingEdge.edgeFinset, (s(0, 1) : Sym2 (Fin 6)), (s(1, 2) : Sym2 (Fin 6)))
      ∈ roles squaresSharingEdge ∧
    (squaresSharingEdge.edgeFinset, (s(1, 2) : Sym2 (Fin 6)), (s(0, 1) : Sym2 (Fin 6)))
      ∈ roles squaresSharingEdge := by
  have hc : Critical squaresSharingEdge squaresSharingEdge.edgeFinset :=
    (critical_squaresSharingEdge_iff (by rw [card_edgeFinset_squaresSharingEdge]; omega)).2
      (Or.inr (Or.inr rfl))
  have h01 : s(0, 1) ∈ squaresSharingEdge.edgeFinset := by decide
  have h12 : s(1, 2) ∈ squaresSharingEdge.edgeFinset := by decide
  have hne : (s(0, 1) : Sym2 (Fin 6)) ≠ s(1, 2) := by decide
  rw [mem_roles, mem_roles]
  exact ⟨⟨hc, h01, h12, hne⟩, hc, h12, h01, hne.symm⟩

/-- **The constants for two squares sharing an edge**: `K_c = 2^{13} c` and
`K_T = 2 · (2^7 · 49) · (2^7 · 6^6) · 2^{13} c = 2^{34} · 3^6 · 49 · c`. -/
theorem constants_squaresSharingEdge (c : ℝ) :
    completionConst squaresSharingEdge c = 2 ^ 13 * c ∧
      partnerConst squaresSharingEdge c = 2 ^ 34 * 3 ^ 6 * 49 * c := by
  have hm := card_edgeFinset_squaresSharingEdge
  have hL : Lstar squaresSharingEdge = 2 ^ 7 := by rw [Lstar, hm]
  have hv : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  refine ⟨?_, ?_⟩
  · rw [completionConst, hm, hv]
  · rw [partnerConst, completionConst, hm, hv, hL]
    push_cast
    ring

end TwoSquares
