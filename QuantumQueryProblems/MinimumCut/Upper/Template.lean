import QuantumQueryProblems.MinimumCut.Upper.NearCuts
import QuantumQueryProblems.MinimumCut.Upper.LearnMatrix
import QuantumQueryProblems.MinimumCut.Upper.Sparsifier.Main

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 17: the exact part of the template

Simon Apers and Troy Lee, *Quantum complexity of minimum cut* [AL], Algorithm 6 and Theorem 17,
with the threshold of line 5 corrected to `1 + 3ε₀`, `ε₀ = 1/100`
(`docs/minimum-cut/FORMALIZATION_PLAN.md`, U4).

Algorithm 6 makes its queries in three subroutines: the minimum star (line 1), a cut sparsifier
`H` (line 3) and LearnContraction (line 6). Everything else is computed exactly from their
outputs, without queries. This file defines that computation and proves it correct whenever the
three subroutines answer correctly (`theorem_17_exact`); the quantum composition is in
`Upper/Main.lean`.

* **Line 5** (`tmplCuts`, `tmplPart`): the family `T_H` of the non-star shores `X` with
  `w_H(Δ(X)) ≤ (1 + 3/100) λ(H)`, where `λ(H)` is the least cut of `H` over the shores
  (`shoreMin`), and the partition `P` of its atoms.
* **Lines 7–8** (`tmplOut`): the minimum cut of `Contract(G, P)` is the least cut over the shores
  of `G` that respect `P` (`respShores`), computed from the learned crossing edges and their
  weights (`listCut`); it is compared with the minimum star `(d, v)`, and the better of the two
  shores is returned. A shore respecting `P` is the lift of a quotient shore. When `P` has one
  block there is none, and the star is returned.

**The corrected threshold.** For a `(1 + ε)`-cut sparsifier in both directions (`IsSparsifierRecs`),
`ε = 1/100`:

* every non-star minimum-cut shore of `G` belongs to `T_H` (`mem_tmplCuts_of_isMinShore`):
  `w_H(X) ≤ (1 + ε) λ(G) ≤ (1 + ε)² λ(H) ≤ (1 + 3ε) λ(H)`;
* every shore of `T_H` is near-minimum in `G`, `T_H ⊆ nearCuts G (1/10)`
  (`tmplCuts_subset_nearCuts`): `w(X) ≤ (1 + ε)² (1 + 3ε) λ(G) ≤ λ(G) + d/10`.

Fewer shores give coarser atoms, so the crossing edges of `P` are crossing edges of the atoms of
`nearCuts G (1/10)` (`crossingEdges_atoms_subset`), and Lemma 2 bounds their number by
`68 τ n / (9/10)² ≤ 100 τ n` (as `68/(9/10)² < 100`) when the ratio of any two positive weights is
at most `τ` (`card_crossingEdges_tmplPart_le`). No normalization of the weights is needed: Lemma 2
is applied with the weight bound `τ a`, where `a` is the smallest positive weight; every weight is
at most `τ a`, which need not be the largest weight.

## Main definitions

* `shoreMin`, `IsMinCutAnswer`, `IsMinCutAnswerEdges`.
* `tmplCuts`, `tmplPart`, `listCut`, `respShores`, `argMinOn`, `tmplOut`.
-/

namespace QuantumQueryProblems.MinimumCut

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

/-- **The least value of a set function over the shores**, `0` when there is no shore. The minimum
cut value is the case of the cut weight (`minCut_eq_shoreMin`). -/
def shoreMin (c : Finset V → ℚ) : ℚ :=
  if h : (univ.filter (IsShore (V := V))).Nonempty then
    (univ.filter (IsShore (V := V))).inf' h c
  else 0

/-- **A correct answer** [AL, Theorem 19]: the value `λ(G)` and a minimum-cut shore. -/
def IsMinCutAnswer (G : WGraph V) (o : ℚ × Finset V) : Prop :=
  o.1 = minCut G ∧ IsMinShore G o.2

instance (G : WGraph V) : DecidablePred (IsMinCutAnswer G) := fun o => by
  unfold IsMinCutAnswer; infer_instance

/-- **A correct answer with the cut edges**: the value `λ(G)`, a minimum-cut shore `S`, and the
edges of `Δ(S)`. -/
def IsMinCutAnswerEdges (G : WGraph V) (o : ℚ × Finset V × Finset (Sym2 V)) : Prop :=
  o.1 = minCut G ∧ IsMinShore G o.2.1 ∧ o.2.2 = cutEdges G o.2.1

instance (G : WGraph V) : DecidablePred (IsMinCutAnswerEdges G) := fun o => by
  unfold IsMinCutAnswerEdges; infer_instance

/-- **The edges of a minimum cut are the edges of an `α`-approximate minimum cut** for every
`α ≥ 1`. -/
theorem IsMinCutAnswerEdges.isApproxCutEdges {G : WGraph V} {o : ℚ × Finset V × Finset (Sym2 V)}
    (h : IsMinCutAnswerEdges G o) {α : ℝ} (hα : 1 ≤ α) : IsApproxCutEdges G α o.2.2 :=
  ⟨o.2.1, IsMinShore.isApproxMinShore G h.2.1 hα, h.2.2.symm⟩

/-- **The family of Algorithm 6, line 5**, with the corrected threshold: the non-star shores `X`
with `c(X) ≤ (1 + 3/100) min_S c(S)`. It is applied to the cut function of the sparsifier. -/
def tmplCuts (c : Finset V → ℚ) : Finset (Finset V) :=
  univ.filter fun S => IsNonStar S ∧ c S ≤ (1 + 3 / 100) * shoreMin c

/-- **The partition of Algorithm 6, line 5**: the atoms of the family of line 5 for the cut
function of the sparsifier records `H` (`recWeight`). -/
def tmplPart {C : Type} (dec : C → ℚ) (H : Finset (Sym2 V × C × ℕ)) :
    Finpartition (univ : Finset V) :=
  atoms (tmplCuts (recWeight dec H))

/-- **The cut function of a list of weighted edges** `L`: the total weight of the pairs `(e, w)`
of `L` whose edge `e` crosses `S`. -/
def listCut (L : Finset (Sym2 V × ℚ)) (S : Finset V) : ℚ :=
  ∑ p ∈ L.filter (fun p => Upper.Sparsifier.crosses S p.1 = true), p.2

instance (P : Finpartition (univ : Finset V)) : DecidablePred (Respects P) := fun S => by
  unfold Respects; infer_instance

/-- **The shores respecting `P`**: the lifts of the shores of `Contract(G, P)`. -/
def respShores (P : Finpartition (univ : Finset V)) : Finset (Finset V) :=
  univ.filter fun S => IsShore S ∧ Respects P S

/-- A member of `F` minimizing `c`, chosen once and for all (`∅` if `F` is empty). -/
noncomputable def argMinOn (F : Finset (Finset V)) (c : Finset V → ℚ) : Finset V :=
  if h : F.Nonempty then (exists_min_image F c h).choose else ∅

/-- **Algorithm 6, lines 7–8**: from the minimum star `(d, v)`, the partition `P` and the learned
crossing edges `L`, the least cut `c(S)` of `L` over the shores `S` respecting `P` (the minimum cut
of `Contract(G, P)`, attained at its lift `S`) if it is smaller than `d`, and the star otherwise. -/
noncomputable def tmplOut (star : Option (ℚ × V)) (P : Finpartition (univ : Finset V))
    (L : Option (Finset (Sym2 V × ℚ))) : ℚ × Finset V :=
  match star with
  | none => (0, ∅)
  | some (d, v) =>
    if argMinOn (respShores P) (listCut (L.getD ∅)) ∈ respShores P ∧
        listCut (L.getD ∅) (argMinOn (respShores P) (listCut (L.getD ∅))) < d then
      (listCut (L.getD ∅) (argMinOn (respShores P) (listCut (L.getD ∅))),
        argMinOn (respShores P) (listCut (L.getD ∅)))
    else (d, {v})

/-! ## Basic facts -/

/-- The minimum cut is the least cut weight over the shores. -/
theorem minCut_eq_shoreMin (G : WGraph V) : minCut G = shoreMin (cutWeight G) := rfl

/-- The least value over the shores is at most the value at each shore. -/
theorem shoreMin_le (c : Finset V → ℚ) {S : Finset V} (hS : IsShore S) : shoreMin c ≤ c S := by
  have hm : S ∈ univ.filter (IsShore (V := V)) := by simpa using hS
  unfold shoreMin
  rw [dite_eq_left ⟨S, hm⟩]
  exact Finset.inf'_le _ hm

/-- With at least two vertices, some shore attains the least value. -/
theorem exists_shoreMin_eq (c : Finset V → ℚ) (hV : 2 ≤ Fintype.card V) :
    ∃ S, IsShore S ∧ c S = shoreMin c := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hV
  have hne : (univ.filter (IsShore (V := V))).Nonempty := by
    refine ⟨{a}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.singleton_nonempty a, b, by simp [Ne.symm hab]⟩
  obtain ⟨S, hS, hSe⟩ := Finset.exists_mem_eq_inf' hne c
  refine ⟨S, (Finset.mem_filter.1 hS).2, ?_⟩
  unfold shoreMin
  rw [dite_eq_left hne, hSe]

theorem argMinOn_mem {F : Finset (Finset V)} (c : Finset V → ℚ) (h : F.Nonempty) :
    argMinOn F c ∈ F := by
  rw [argMinOn, dite_eq_left h]
  exact (exists_min_image F c h).choose_spec.1

theorem argMinOn_le {F : Finset (Finset V)} (c : Finset V → ℚ) (h : F.Nonempty) {S : Finset V}
    (hS : S ∈ F) : c (argMinOn F c) ≤ c S := by
  rw [argMinOn, dite_eq_left h]
  exact (exists_min_image F c h).choose_spec.2 S hS

namespace Upper

/-- A non-star set is a shore. -/
private lemma isShore_of_isNonStar {S : Finset V} (h : IsNonStar S) : IsShore S :=
  ⟨card_pos.1 (by have := h.1; omega), card_pos.1 (by have := h.2; omega)⟩

/-- With a non-star set there are at least two vertices. -/
private lemma two_le_card_of_isNonStar {S : Finset V} (h : IsNonStar S) :
    2 ≤ Fintype.card V :=
  h.1.trans (card_le_univ S)

/-- With at least two vertices, every single vertex is a shore. -/
private lemma isShore_singleton (hV : 2 ≤ Fintype.card V) (v : V) : IsShore ({v} : Finset V) := by
  refine ⟨singleton_nonempty v, ?_⟩
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hV
  by_cases hav : a = v
  · subst hav
    exact ⟨b, by simp [Ne.symm hab]⟩
  · exact ⟨a, by simp [hav]⟩

/-- The least star weight is at most every star. -/
private lemma minStar_le (G : WGraph V) (u : V) : minStar G ≤ cutWeight G {u} := by
  have hne : (univ : Finset V).Nonempty := ⟨u, mem_univ u⟩
  rw [minStar, dite_eq_left hne]
  exact inf'_le _ (mem_univ u)

/-- `λ(G) ≤ d` with at least two vertices. -/
private lemma minCut_le_minStar (G : WGraph V) (hV : 2 ≤ Fintype.card V) :
    minCut G ≤ minStar G := by
  have hne : (univ : Finset V).Nonempty := univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' hne fun v => cutWeight G {v}
  have hd : minStar G = cutWeight G {v} := by rw [minStar, dite_eq_left hne, hv]
  rw [hd]
  exact minCut_le G (isShore_singleton hV v)

/-- A shore that is not a non-star shore is a star or the complement of one, so its cut weighs at
least `d`. -/
private lemma minStar_le_of_not_isNonStar (G : WGraph V) {X : Finset V} (hX : IsShore X)
    (hns : ¬ IsNonStar X) : minStar G ≤ cutWeight G X := by
  unfold IsNonStar at hns
  rcases not_and_or.1 hns with h | h
  · have h1 : X.card = 1 := by have := hX.1.card_pos; omega
    obtain ⟨u, rfl⟩ := card_eq_one.1 h1
    exact minStar_le G u
  · have h1 : Xᶜ.card = 1 := by have := hX.2.card_pos; omega
    obtain ⟨u, hu⟩ := card_eq_one.1 h1
    rw [← cutWeight_compl, hu]
    exact minStar_le G u

/-- An edge `{a, b}` crosses `S` exactly when one endpoint lies in `S`. -/
private lemma crosses_mk (S : Finset V) (a b : V) :
    Sparsifier.crosses S s(a, b) = true ↔ (a ∈ S ↔ b ∉ S) := by
  change xor (decide (a ∈ S)) (decide (b ∈ S)) = true ↔ _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

/-! ## The family of line 5 -/

variable (G : WGraph V) {C : Type} (dec : C → ℚ) {K : ℕ} {H : Finset (Sym2 V × C × ℕ)}

/-- **Every non-star minimum-cut shore of `G` survives** [AL, proof of Theorem 17]: it belongs to
the family of line 5 of a `(1 + 1/100)`-cut sparsifier, with the corrected threshold `1 + 3/100`:
`w_H(X) ≤ (1 + ε) λ(G) ≤ (1 + ε)² λ(H) ≤ (1 + 3ε) λ(H)`. -/
theorem mem_tmplCuts_of_isMinShore (hH : IsSparsifierRecs G dec (1 / 100) K H) {S : Finset V}
    (hS : IsMinShore G S) (hns : IsNonStar S) : S ∈ tmplCuts (recWeight dec H) := by
  obtain ⟨S₁, hS₁, hS₁e⟩ := exists_shoreMin_eq (recWeight dec H) (two_le_card_of_isNonStar hns)
  have hcut := hH.2.2.2
  have hmin : cutWeight G S = minCut G := ((isMinShore_iff G S).1 hS).2
  have h1 : (minCut G : ℝ) ≤ cutWeight G S₁ := by exact_mod_cast minCut_le G hS₁
  have h2 := (hcut S₁).1
  have h3 := (hcut S).2
  have h0 : (0 : ℝ) ≤ cutWeight G S₁ := by exact_mod_cast cutWeight_nonneg G S₁
  rw [hS₁e] at h2
  rw [hmin] at h3
  simp only [tmplCuts, mem_filter, mem_univ, true_and]
  refine ⟨hns, ?_⟩
  have key : (recWeight dec H S : ℝ) ≤ (1 + 3 / 100) * (shoreMin (recWeight dec H) : ℝ) := by
    linarith
  have key' : ((recWeight dec H S : ℚ) : ℝ) ≤
      (((1 + 3 / 100) * shoreMin (recWeight dec H) : ℚ) : ℝ) := by
    push_cast
    exact key
  exact Rat.cast_le.mp key'

/-- **Every shore of line 5 is near-minimum** [AL, proof of Theorem 17]: the family of line 5 of a
`(1 + 1/100)`-cut sparsifier lies in `nearCuts G (1/10)`:
`w(X) ≤ (1 + ε)² (1 + 3ε) λ(G) ≤ λ(G) + d/10`. -/
theorem tmplCuts_subset_nearCuts (hH : IsSparsifierRecs G dec (1 / 100) K H) :
    tmplCuts (recWeight dec H) ⊆ nearCuts G (1 / 10) := by
  intro S hS
  simp only [tmplCuts, mem_filter, mem_univ, true_and] at hS
  obtain ⟨hns, hle⟩ := hS
  have hV := two_le_card_of_isNonStar hns
  obtain ⟨S₀, hS₀⟩ := exists_isMinShore G hV
  have hmin : cutWeight G S₀ = minCut G := ((isMinShore_iff G S₀).1 hS₀).2
  have hcut := hH.2.2.2
  have h1 := (hcut S).1
  have h2 : (recWeight dec H S : ℝ) ≤ (1 + 3 / 100) * (shoreMin (recWeight dec H) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hle
    push_cast at h
    exact h
  have h3 : (shoreMin (recWeight dec H) : ℝ) ≤ recWeight dec H S₀ := by
    exact_mod_cast shoreMin_le _ hS₀.1
  have h4 := (hcut S₀).2
  rw [hmin] at h4
  have h5 : (0 : ℝ) ≤ minCut G := by
    rw [← hmin]
    exact_mod_cast cutWeight_nonneg G S₀
  have h6 : (minCut G : ℝ) ≤ minStar G := by exact_mod_cast minCut_le_minStar G hV
  simp only [nearCuts, mem_filter, mem_univ, true_and]
  refine ⟨hns, ?_⟩
  linarith

/-- **Crossing edges under refinement** [AL, proof of Theorem 17]: fewer shores give coarser atoms,
hence fewer crossing edges. -/
theorem crossingEdges_atoms_subset {F₁ F₂ : Finset (Finset V)} (hF : F₁ ⊆ F₂) :
    crossingEdges G (atoms F₁) ⊆ crossingEdges G (atoms F₂) := by
  intro e he
  simp only [crossingEdges, mem_filter] at he ⊢
  refine ⟨he.1, fun ⟨A, hA, hAe⟩ => he.2 ?_⟩
  obtain ⟨B, hB, hAB⟩ := AL.atomise_refines hF A hA
  exact ⟨B, hB, fun x hx => hAB (hAe x hx)⟩

/-- **The cap of LearnContraction** [AL, proof of Theorem 17]: if the ratio of any two positive
weights is at most `τ`, the partition of line 5 of a `(1 + 1/100)`-cut sparsifier has at most
`⌊100 τ n⌋` crossing edges, by Lemma 2 with `η = 1/10` and the weight bound `τ a` (`a` the least
positive weight): `68 τ n / (9/10)² ≤ 100 τ n`, since `68/(9/10)² < 100`. -/
theorem card_crossingEdges_tmplPart_le (hH : IsSparsifierRecs G dec (1 / 100) K H) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    (crossingEdges G (tmplPart dec H)).card ≤ ⌊100 * τ * Fintype.card V⌋₊ := by
  have hsub := crossingEdges_atoms_subset G (tmplCuts_subset_nearCuts G dec hH)
  rcases G.edges.eq_empty_or_nonempty with h0 | hne
  · have hc : crossingEdges G (tmplPart dec H) = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      have := (mem_filter.1 he).1
      rw [h0] at this
      exact notMem_empty e this
    rw [hc, card_empty]
    exact Nat.zero_le _
  obtain ⟨e₀, he₀, hmin⟩ := exists_min_image G.edges G.wPair hne
  induction e₀ using Sym2.ind with
  | _ p q =>
  have ha : 0 < G.w p q := by simpa [WGraph.edges] using he₀
  have ha' : (0 : ℝ) < G.w p q := by exact_mod_cast ha
  -- every weight is at most `τ a`
  have hτa : ∀ u v, (G.w u v : ℝ) ≤ τ * G.w p q := by
    intro u v
    rcases (G.nonneg u v).lt_or_eq with hpos | hzero
    · exact hratio u v p q hpos ha
    · rw [← hzero, Rat.cast_zero]
      exact mul_nonneg hτ ha'.le
  have hL2 := lemma_2 G (η := 1 / 10) (by norm_num) (by norm_num) hτa
  -- every crossing edge weighs at least `a`
  set F := crossingEdges G (atoms (nearCuts G (1 / 10))) with hF
  have hw : (F.card : ℝ) * G.w p q ≤ crossingWeight G (atoms (nearCuts G (1 / 10))) := by
    rw [crossingWeight, Rat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    have := hmin e (mem_filter.1 he).1
    rw [WGraph.wPair_mk] at this
    exact_mod_cast this
  have hcard : ((crossingEdges G (tmplPart dec H)).card : ℝ) ≤ F.card := by
    exact_mod_cast card_le_card hsub
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  apply Nat.le_floor
  have key : ((crossingEdges G (tmplPart dec H)).card : ℝ) * G.w p q ≤
      (100 * τ * Fintype.card V) * G.w p q := by
    have h68 : 68 * (τ * G.w p q) * Fintype.card V / (1 - 1 / 10 : ℝ) ^ 2 ≤
        (100 * τ * Fintype.card V) * G.w p q := by
      rw [div_le_iff₀ (by norm_num)]
      have : 0 ≤ τ * G.w p q * Fintype.card V := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hcard ha'.le]
  exact le_of_mul_le_mul_right key ha'

/-! ## Lines 7–8 -/

/-- **Lifting a quotient cut** [AL, Algorithm 6, line 8]: on a shore respecting `P`, the learned
crossing edges with their weights give the cut weight of `G`. -/
theorem listCut_crossingEdges (P : Finpartition (univ : Finset V)) {S : Finset V}
    (hS : Respects P S) :
    listCut ((crossingEdges G P).image fun e => (e, G.wPair e)) S = cutWeight G S := by
  rw [cutWeight_eq_sum_cutEdges, listCut, filter_image,
    sum_image fun e₁ _ e₂ _ h => congrArg Prod.fst h]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, crossingEdges, cutEdges]
  induction e using Sym2.ind with
  | _ a b =>
  rw [crosses_mk]
  constructor
  · rintro ⟨⟨he, -⟩, hab⟩
    refine ⟨he, ?_⟩
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, mem_compl.2 (hab.1 ha), rfl⟩
    · have hb : b ∈ S := by
        by_contra hb
        exact ha (hab.2 hb)
      exact ⟨b, hb, a, mem_compl.2 ha, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, w, hw, huw⟩
    rw [mem_compl] at hw
    have hab : a ∈ S ↔ b ∉ S := by
      rcases Sym2.eq_iff.1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hw, fun _ => hu⟩
      · exact ⟨fun h => absurd h hw, fun h => absurd hu h⟩
    refine ⟨⟨he, fun ⟨p, hp, hpe⟩ => ?_⟩, hab⟩
    have ha : a ∈ p := hpe a (Sym2.mem_mk_left a b)
    have hb : b ∈ p := hpe b (Sym2.mem_mk_right a b)
    rcases hS p hp with hpS | hpS
    · by_cases haS : a ∈ S
      · exact hab.1 haS (hpS hb)
      · exact haS (hpS ha)
    · by_cases haS : a ∈ S
      · exact (mem_compl.1 (hpS ha)) haS
      · exact (mem_compl.1 (hpS hb)) (by by_contra hbS; exact haS (hab.2 hbS))

/-- **Lines 7–8 are correct** [AL, proof of Theorem 17]: given the minimum star `(d, v)`, a
partition `P` respected by every non-star minimum-cut shore, and the crossing edges of `P` with
their weights, `tmplOut` returns `λ(G)` and a minimum-cut shore. If `λ(G) < d`, a minimum-cut
shore is non-star, so it respects `P` and the least cut over the shores respecting `P` is `λ(G)`;
otherwise the star is a minimum cut. -/
theorem tmplOut_correct (hV : 2 ≤ Fintype.card V) {v : V} (hv : cutWeight G {v} = minStar G)
    {P : Finpartition (univ : Finset V)}
    (hP : ∀ S, IsMinShore G S → IsNonStar S → Respects P S) :
    IsMinCutAnswer G (tmplOut (some (minStar G, v)) P
      (some ((crossingEdges G P).image fun e => (e, G.wPair e)))) := by
  set L := (crossingEdges G P).image fun e => (e, G.wPair e) with hL
  have hc : ∀ S ∈ respShores P, listCut L S = cutWeight G S :=
    fun S hS => listCut_crossingEdges G P (mem_filter.1 hS).2.2
  have hstar := minCut_le_minStar G hV
  obtain ⟨X, hX⟩ := exists_isMinShore G hV
  have hXe : cutWeight G X = minCut G := ((isMinShore_iff G X).1 hX).2
  have hXr : IsNonStar X → X ∈ respShores P := fun hns =>
    mem_filter.2 ⟨mem_univ _, hX.1, hP X hX hns⟩
  simp only [tmplOut, Option.getD_some]
  split_ifs with h
  · obtain ⟨hmem, hlt⟩ := h
    have hshore := (mem_filter.1 hmem).2.1
    rw [hc _ hmem] at hlt ⊢
    have heq : cutWeight G (argMinOn (respShores P) (listCut L)) = minCut G := by
      refine le_antisymm ?_ (minCut_le G hshore)
      by_cases hns : IsNonStar X
      · have hle := argMinOn_le (listCut L) ⟨X, hXr hns⟩ (hXr hns)
        rw [hc _ hmem, hc X (hXr hns), hXe] at hle
        exact hle
      · have := minStar_le_of_not_isNonStar G hX.1 hns
        have := minCut_le G hshore
        linarith
    exact ⟨heq, (isMinShore_iff G _).2 ⟨hshore, heq⟩⟩
  · have heq : minStar G = minCut G := by
      refine le_antisymm ?_ hstar
      by_contra hlt
      rw [not_le] at hlt
      have hns : IsNonStar X := by
        by_contra hns
        have := minStar_le_of_not_isNonStar G hX.1 hns
        linarith
      have hne : (respShores P).Nonempty := ⟨X, hXr hns⟩
      apply h
      refine ⟨argMinOn_mem (listCut L) hne, ?_⟩
      have hle := argMinOn_le (listCut L) hne (hXr hns)
      rw [hc X (hXr hns), hXe] at hle
      exact lt_of_le_of_lt hle hlt
    exact ⟨heq, (isMinShore_iff G {v}).2 ⟨isShore_singleton hV v, hv.trans heq⟩⟩

/-- **Theorem 17, the exact part** [AL]: on a graph with `n ≥ 2` vertices whose positive weights
have ratio at most `τ`, if the minimum star is `starMin G` (line 1), `H` is a `(1 + 1/100)`-cut
sparsifier (line 3) and LearnContraction with cap `⌊100 τ n⌋` answers correctly (line 6), then
lines 4–5 and 7–8 return `λ(G)` and a minimum-cut shore. LearnContraction never answers `none`
here (`card_crossingEdges_tmplPart_le`). -/
theorem theorem_17_exact {n : ℕ} (G : WGraph (Fin n)) (hn : 2 ≤ n) (dec : C → ℚ) {K : ℕ}
    {H : Finset (Sym2 (Fin n) × C × ℕ)} (hH : IsSparsifierRecs G dec (1 / 100) K H) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hratio : ∀ u v u' v', 0 < G.w u v → 0 < G.w u' v' → (G.w u v : ℝ) ≤ τ * G.w u' v') :
    IsMinCutAnswer G (tmplOut (starMin G) (tmplPart dec H)
      (learnContraction G (tmplPart dec H) ⌊100 * τ * n⌋₊)) := by
  have hV : 2 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨v, hs, hv⟩ := starMin_spec G (by omega)
  have hcard := card_crossingEdges_tmplPart_le G dec hH hτ hratio
  rw [Fintype.card_fin] at hcard
  rw [hs, learnContraction, ite_eq_left hcard]
  exact tmplOut_correct G hV hv fun S hS hns =>
    AL.atomise_respects (mem_tmplCuts_of_isMinShore G dec hH hS hns)

end Upper

end QuantumQueryProblems.MinimumCut
