import QuantumQueryProblems.FourCycle.Subgraph.Certificates.Pattern
import QuantumQueryProblems.FourCycle.Subgraph.Patterns

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# High-girth patterns: the complete bipartite graphs `K_{r,s}`

Item 3 of G2 in `four-cycle/SUBGRAPH_FORMALIZATION_PLAN.md` (section 7, and section 5.2 of the
plan): the unbalanced biclique `K_{r,s}` with `h < r ≤ s`, at

  `α = (r + s − 2h)/(rs − h²)` (`bicliqueAlpha`) and `B = r + s − α r s` (`bicliqueB`),

satisfies the hypotheses `GirthHyp` of G2 with the degree bound `Δ = s` (`girthHyp_biclique`), and
the specialization to `K_{r,r}` reproduces the exponent of GZ Theorem 5.4. Only `1 ≤ h` is
assumed: the plan's `h ≥ 2` is not needed.

## Statements

* `eIn_completeBipartite`: the edges of `K_{r,s}` inside a vertex set `U` are the pairs (left
  vertex of `U`, right vertex of `U`), so `e(U) = a b` with `a = |U ∩ left|`, `b = |U ∩ right|`;
  in particular `m = r s` (`card_edgeFinset_completeBipartite`), and `v = r + s`.
* `hostExpo_biclique`: `(v − B)/m = α`, so the `α` of the plan is the host exponent `hostExpo` of
  `Certificates.Pattern`.
* `girthHyp_biclique`: `GirthHyp K_{r,s} h s B` for `1 ≤ h < r ≤ s`.
* `girthExpo_biclique`: the exponent is `B/(h + 1) · (1 − (h − 1)(s − 1/2)/(r s))`.
* `bicliqueB_self`, `girthExpo_biclique_self`: for `r = s`, `α = 2/(r + h)` and
  `B = 2hr/(r + h)`, and the exponent is
  `2hr/((h + 1)(r + h)) · (1 − (h − 1)/r + (h − 1)/(2r²))`, the exponent of GZ Theorem 5.4.
* `girthExpo_K100_7`: at `r = 100`, `h = 7` it is exactly `65821/42800`.

## Proofs

Write `a = |U ∩ left| ≤ r` and `b = |U ∩ right| ≤ s`, so `|U| = a + b` and `e(U) = a b`; and
`rs − h² > 0` since `h < r ≤ s`.

* **Bipartite**: the side colouring `sideColoring` of `Subgraph.Patterns`.
* **Strictly balanced**: `rs(a + b) − (r + s)ab = ra(s − b) + sb(r − a)`, a sum of two
  nonnegative terms. If `U` is nonempty and proper then `a + b ≥ 1` and `(a, b) ≠ (r, s)` (as
  `|U| = r + s` forces `U = V`), and one of the two terms is positive: if `a < r` then either
  `b ≥ 1` and `sb(r − a) > 0`, or `b = 0` and `(r + s)ab = 0 < rs a`; symmetrically if `b < s`.
* **Degrees**: a left vertex has the `s` right vertices as neighbours, a right vertex the `r ≤ s`
  left ones. Then `(h − 1)s < rs` since `h − 1 < r`.
* **`0 < B ≤ v`**: `B = h(2rs − (r + s)h)/(rs − h²)` and `2rs − (r + s)h = r(s − h) + s(r − h)
  > 0`; `B ≤ r + s` since `α ≥ 0`.
* **The extension condition (1)**: for `|U| = a + b ≥ 2h` we need `a + b − α ab ≥ B`, that is
  `α(rs − ab) ≥ (r − a) + (s − b)`, or, multiplying by `rs − h²`,
  `K(rs − ab) ≥ (rs − h²)(x + y)` with `x = r − a`, `y = s − b`, `u = r − h`, `w = s − h` and
  `K = r + s − 2h = u + w`. The difference of the two sides is `P = x w² + y u² − K x y`, and
  `x, y ≥ 0`, `x + y ≤ K`. If `K y ≤ w²` then `P = x(w² − K y) + y u² ≥ 0`. If `K y > w²` then
  `P = (x + y − K)(w² − K y) + K(y − w)² ≥ 0`, the first product having two nonpositive factors.
* **The exponents** are identities of rational functions (`field_simp`, `ring`), and
  `65821/42800 = 1400/856 · 9403/10000` is checked by `norm_num`.

Adjacency in `completeBipartiteGraph α β` is decided as a Boolean condition on the sides of the
two vertices (`instDecidableRelCompleteBipartiteGraphAdj`), the decision procedure that
`Subgraph.Patterns` declares for `K23` and `K33` only; the two agree definitionally.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Certificates

open Finset

/-- Adjacency in `completeBipartiteGraph α β` is decidable: `v ~ w` iff one of them is on the left
and the other on the right. -/
instance (priority := low) instDecidableRelCompleteBipartiteGraphAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj := fun v w =>
  inferInstanceAs (Decidable ((v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft)))

/-! ## The exponents `α` and `B` -/

/-- `α` of the biclique `K_{r,s}` at `h`. -/
noncomputable def bicliqueAlpha (r s h : ℕ) : ℝ :=
  ((r : ℝ) + s - 2 * h) / ((r : ℝ) * s - (h : ℝ) ^ 2)

/-- `B = r + s − α r s` of the biclique. -/
noncomputable def bicliqueB (r s h : ℕ) : ℝ := (r : ℝ) + s - bicliqueAlpha r s h * r * s

/-! ## Vertex sets of `K_{r,s}` -/

/-- The left vertices of `K_{r,s}` are the image of `Sum.inl`. -/
theorem filter_isLeft_univ (r s : ℕ) :
    (univ : Finset (Fin r ⊕ Fin s)).filter (fun u => u.isLeft)
      = univ.map Function.Embedding.inl := by
  ext u
  cases u <;> simp

/-- The right vertices of `K_{r,s}` are the image of `Sum.inr`. -/
theorem filter_isRight_univ (r s : ℕ) :
    (univ : Finset (Fin r ⊕ Fin s)).filter (fun u => u.isRight)
      = univ.map Function.Embedding.inr := by
  ext u
  cases u <;> simp

/-- There are `r` left vertices. -/
theorem card_filter_isLeft_univ (r s : ℕ) :
    ((univ : Finset (Fin r ⊕ Fin s)).filter (fun u => u.isLeft)).card = r := by
  rw [filter_isLeft_univ, card_map, card_univ, Fintype.card_fin]

/-- There are `s` right vertices. -/
theorem card_filter_isRight_univ (r s : ℕ) :
    ((univ : Finset (Fin r ⊕ Fin s)).filter (fun u => u.isRight)).card = s := by
  rw [filter_isRight_univ, card_map, card_univ, Fintype.card_fin]

/-- A vertex set has at most `r` left vertices. -/
theorem card_filter_isLeft_le {r s : ℕ} (U : Finset (Fin r ⊕ Fin s)) :
    (U.filter fun u => u.isLeft).card ≤ r :=
  (card_le_card (filter_subset_filter _ (subset_univ U))).trans_eq (card_filter_isLeft_univ r s)

/-- A vertex set has at most `s` right vertices. -/
theorem card_filter_isRight_le {r s : ℕ} (U : Finset (Fin r ⊕ Fin s)) :
    (U.filter fun u => u.isRight).card ≤ s :=
  (card_le_card (filter_subset_filter _ (subset_univ U))).trans_eq (card_filter_isRight_univ r s)

/-- `|U| = |U ∩ left| + |U ∩ right|`. -/
theorem card_filter_isLeft_add_isRight {r s : ℕ} (U : Finset (Fin r ⊕ Fin s)) :
    (U.filter fun u => u.isLeft).card + (U.filter fun u => u.isRight).card = U.card := by
  rw [← card_filter_add_card_filter_not (s := U) (fun u : Fin r ⊕ Fin s => u.isLeft)]
  congr 2
  ext u
  cases u <;> simp

/-- `K_{r,s}` has `r + s` vertices. -/
theorem card_vertices_completeBipartite (r s : ℕ) : Fintype.card (Fin r ⊕ Fin s) = r + s := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-! ## Edges and degrees -/

/-- The edges of `K_{r,s}` inside `U`: (left part of U) × (right part of U). -/
theorem eIn_completeBipartite (r s : ℕ) (U : Finset (Fin r ⊕ Fin s)) :
    eIn (completeBipartiteGraph (Fin r) (Fin s)) U
      = (U.filter fun u => u.isLeft).card * (U.filter fun u => u.isRight).card := by
  rw [eIn, ← card_product]
  symm
  refine card_bij (fun p _ => Sym2.mk p.1 p.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [mem_product, mem_filter] at hp
    rw [mem_edgesIn, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨Or.inl ⟨hp.1.2, hp.2.2⟩, fun u hu => ?_⟩
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact hp.1.1
    · exact hp.2.1
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
    simp only [mem_product, mem_filter] at hp hp'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · cases x <;> simp_all
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgesIn, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hadj, hU⟩ := he
      have hx := hU x (Sym2.mem_mk_left x y)
      have hy := hU y (Sym2.mem_mk_right x y)
      rcases hadj with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact ⟨(x, y), by simp [hx, hy, hl, hr], rfl⟩
      · exact ⟨(y, x), by simp [hx, hy, hl, hr], Sym2.eq_swap⟩

/-- `K_{r,s}` has `m = r s` edges. -/
theorem card_edgeFinset_completeBipartite (r s : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin s)).edgeFinset.card = r * s := by
  rw [← eIn_univ (H := completeBipartiteGraph (Fin r) (Fin s)), eIn_completeBipartite,
    card_filter_isLeft_univ, card_filter_isRight_univ]

/-- A left vertex of `K_{r,s}` has degree `s`. -/
theorem degree_completeBipartite_inl {r s : ℕ} (i : Fin r) :
    (completeBipartiteGraph (Fin r) (Fin s)).degree (.inl i) = s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (completeBipartiteGraph (Fin r) (Fin s)).neighborFinset (.inl i)
      = univ.map Function.Embedding.inr := by
    ext w
    cases w <;> simp
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- A right vertex of `K_{r,s}` has degree `r`. -/
theorem degree_completeBipartite_inr {r s : ℕ} (j : Fin s) :
    (completeBipartiteGraph (Fin r) (Fin s)).degree (.inr j) = r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (completeBipartiteGraph (Fin r) (Fin s)).neighborFinset (.inr j)
      = univ.map Function.Embedding.inl := by
    ext w
    cases w <;> simp
  rw [this, card_map, card_univ, Fintype.card_fin]

/-! ## The hypotheses of G2 -/

/-- `rs − h² > 0` for `h < r ≤ s`. -/
theorem biclique_denom_pos {r s h : ℕ} (hhr : h < r) (hrs : r ≤ s) :
    0 < (r : ℝ) * s - (h : ℝ) ^ 2 := by
  have h1 : (h : ℝ) < r := by exact_mod_cast hhr
  have h2 : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith

/-- `α ≥ 0` for `h < r ≤ s`. -/
theorem bicliqueAlpha_nonneg {r s h : ℕ} (hhr : h < r) (hrs : r ≤ s) :
    0 ≤ bicliqueAlpha r s h := by
  have h1 : (h : ℝ) < r := by exact_mod_cast hhr
  have h2 : (r : ℝ) ≤ s := by exact_mod_cast hrs
  exact div_nonneg (by linarith) (biclique_denom_pos hhr hrs).le

/-- **`α` is the host exponent**: `(v − B)/m = α` for `K_{r,s}`, as `v − B = α r s` and
`m = r s`. -/
theorem hostExpo_biclique {r s h : ℕ} (_hh : 1 ≤ h) (hhr : h < r) (hrs : r ≤ s) :
    hostExpo (completeBipartiteGraph (Fin r) (Fin s)) (bicliqueB r s h) = bicliqueAlpha r s h := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le h).trans_lt hhr
  have hs : (0 : ℝ) < s := by exact_mod_cast ((Nat.zero_le h).trans_lt hhr).trans_le hrs
  rw [hostExpo, card_edgeFinset_completeBipartite, card_vertices_completeBipartite, bicliqueB]
  push_cast
  rw [show (r : ℝ) + s - (r + s - bicliqueAlpha r s h * r * s) = bicliqueAlpha r s h * (r * s) by
    ring, mul_div_assoc, div_self (by positivity), mul_one]

/-- **Condition (1) for `K_{r,s}`**, in real form: for `a ≤ r`, `b ≤ s` with
`a + b ≥ 2h`, `a + b − α ab ≥ B`. -/
theorem biclique_ext_real {r s h : ℕ} (hhr : h < r) (hrs : r ≤ s) {a b : ℝ}
    (ha : a ≤ r) (hb : b ≤ s) (hab : 2 * (h : ℝ) ≤ a + b) :
    bicliqueB r s h ≤ a + b - bicliqueAlpha r s h * (a * b) := by
  have h1 : (h : ℝ) < r := by exact_mod_cast hhr
  have h2 : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hD := biclique_denom_pos hhr hrs
  have hK : (0 : ℝ) ≤ r + s - 2 * h := by linarith
  have hx : (0 : ℝ) ≤ r - a := by linarith
  have hy : (0 : ℝ) ≤ s - b := by linarith
  have key : ((r : ℝ) * s - (h : ℝ) ^ 2) * ((r - a) + (s - b))
      ≤ ((r : ℝ) + s - 2 * h) * (r * s - a * b) := by
    have hP : ((r : ℝ) + s - 2 * h) * (r * s - a * b)
        - ((r : ℝ) * s - (h : ℝ) ^ 2) * ((r - a) + (s - b))
        = (r - a) * (s - h) ^ 2 + (s - b) * (r - h) ^ 2
          - ((r : ℝ) + s - 2 * h) * (r - a) * (s - b) := by ring
    rcases le_or_gt (((r : ℝ) + s - 2 * h) * (s - b)) (((s : ℝ) - h) ^ 2) with hc | hc
    · nlinarith [mul_nonneg hx (sub_nonneg.2 hc), mul_nonneg hy (sq_nonneg ((r : ℝ) - h))]
    · have hxy : (r - a) + (s - b) - ((r : ℝ) + s - 2 * h) ≤ 0 := by linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hxy (sub_nonpos.2 hc.le),
        mul_nonneg hK (sq_nonneg ((s - b) - ((s : ℝ) - h)))]
  have hα : (r - a) + (s - b) ≤ bicliqueAlpha r s h * (r * s - a * b) := by
    rw [bicliqueAlpha, div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  rw [bicliqueB]
  linarith

/-- **The biclique satisfies the hypotheses of G2**, with `Δ = s`. -/
theorem girthHyp_biclique {r s h : ℕ} (hh : 1 ≤ h) (hhr : h < r) (hrs : r ≤ s) :
    GirthHyp (completeBipartiteGraph (Fin r) (Fin s)) h s (bicliqueB r s h) where
  coloring := ⟨sideColoring _ _⟩
  strictBal U hne hU := by
    rw [card_edgeFinset_completeBipartite, eIn_completeBipartite,
      card_vertices_completeBipartite, ← card_filter_isLeft_add_isRight U]
    have ha := card_filter_isLeft_le U
    have hb := card_filter_isRight_le U
    have hpos := hne.card_pos
    rw [← card_filter_isLeft_add_isRight U] at hpos
    have hprop : (U.filter fun u => u.isLeft).card < r
        ∨ (U.filter fun u => u.isRight).card < s := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      apply hU
      apply eq_univ_of_card
      rw [← card_filter_isLeft_add_isRight U, card_vertices_completeBipartite]
      omega
    generalize (U.filter fun u => u.isLeft).card = a at ha hpos hprop
    generalize (U.filter fun u => u.isRight).card = b at hb hpos hprop
    have hr : 0 < r := (Nat.zero_le h).trans_lt hhr
    have hs : 0 < s := hr.trans_le hrs
    zify at ha hb hpos hprop hr hs ⊢
    have key : (r : ℤ) * s * (a + b) - (r + s) * (a * b) = r * a * (s - b) + s * b * (r - a) := by
      ring
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    have h1 : (0 : ℤ) ≤ r * a * (s - b) := mul_nonneg (by positivity) (by linarith)
    have h2 : (0 : ℤ) ≤ s * b * (r - a) := mul_nonneg (by positivity) (by linarith)
    rcases hprop with hra | hsb
    · rcases (Int.natCast_nonneg b).eq_or_lt with hb' | hb'
      · rw [← hb'] at hpos ⊢
        nlinarith [mul_pos (mul_pos hr hs) hpos]
      · have : (0 : ℤ) < s * b * (r - a) := mul_pos (mul_pos hs hb') (by linarith)
        linarith
    · rcases (Int.natCast_nonneg a).eq_or_lt with ha' | ha'
      · rw [← ha'] at hpos ⊢
        nlinarith [mul_pos (mul_pos hr hs) hpos]
      · have : (0 : ℤ) < r * a * (s - b) := mul_pos (mul_pos hr ha') (by linarith)
        linarith
  one_le := hh
  degree_le u := by
    rcases u with i | j
    · rw [degree_completeBipartite_inl]
    · rw [degree_completeBipartite_inr]
      exact hrs
  low_lt := by
    rw [card_edgeFinset_completeBipartite]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  B_pos := by
    have h1 : (h : ℝ) < r := by exact_mod_cast hhr
    have h2 : (r : ℝ) ≤ s := by exact_mod_cast hrs
    have h0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hD := biclique_denom_pos hhr hrs
    have hpos : 0 < (h : ℝ) * (r * (s - h) + s * (r - h)) :=
      mul_pos (by linarith) (by nlinarith)
    rw [bicliqueB, bicliqueAlpha, sub_pos, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_lt_iff₀ hD]
    linarith
  B_le := by
    rw [card_vertices_completeBipartite, Nat.cast_add, bicliqueB]
    have := mul_nonneg (mul_nonneg (bicliqueAlpha_nonneg hhr hrs) (Nat.cast_nonneg r))
      (Nat.cast_nonneg s)
    linarith
  ext U hU := by
    rw [hostExpo_biclique hh hhr hrs, eIn_completeBipartite, ← card_filter_isLeft_add_isRight U]
    rw [← card_filter_isLeft_add_isRight U] at hU
    have ha : ((U.filter fun u => u.isLeft).card : ℝ) ≤ r := by
      exact_mod_cast card_filter_isLeft_le U
    have hb : ((U.filter fun u => u.isRight).card : ℝ) ≤ s := by
      exact_mod_cast card_filter_isRight_le U
    have hab : 2 * (h : ℝ) ≤ (U.filter fun u => u.isLeft).card
        + (U.filter fun u => u.isRight).card := by
      exact_mod_cast hU
    push_cast
    exact biclique_ext_real hhr hrs ha hb hab

/-! ## The exponent -/

/-- The exponent of (2) for `K_{r,s}` with `Δ = s`. -/
theorem girthExpo_biclique (r s h : ℕ) :
    girthExpo (completeBipartiteGraph (Fin r) (Fin s)) h s (bicliqueB r s h)
      = bicliqueB r s h / ((h : ℝ) + 1)
          * (1 - ((h : ℝ) - 1) * ((s : ℝ) - 1 / 2) / ((r : ℝ) * s)) := by
  rw [girthExpo, card_edgeFinset_completeBipartite, Nat.cast_mul]

/-- The balanced biclique: `B = 2hr/(r + h)`. -/
theorem bicliqueB_self {r h : ℕ} (hhr : h < r) :
    bicliqueB r r h = 2 * h * r / ((r : ℝ) + h) := by
  have h1 : (h : ℝ) < r := by exact_mod_cast hhr
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hD : (r : ℝ) * r - (h : ℝ) ^ 2 ≠ 0 := (biclique_denom_pos hhr le_rfl).ne'
  have hrh : (r : ℝ) + h ≠ 0 := by linarith
  have hα : bicliqueAlpha r r h = 2 / ((r : ℝ) + h) := by
    rw [bicliqueAlpha, div_eq_div_iff hD hrh]
    ring
  rw [bicliqueB, hα, eq_div_iff hrh]
  field_simp
  ring

/-- **GZ Theorem 5.4's exponent** for `K_{r,r}`. -/
theorem girthExpo_biclique_self {r h : ℕ} (hhr : h < r) :
    girthExpo (completeBipartiteGraph (Fin r) (Fin r)) h r (bicliqueB r r h)
      = 2 * h * r / (((h : ℝ) + 1) * ((r : ℝ) + h))
          * (1 - ((h : ℝ) - 1) / r + ((h : ℝ) - 1) / (2 * (r : ℝ) ^ 2)) := by
  have h1 : (h : ℝ) < r := by exact_mod_cast hhr
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hr : (r : ℝ) ≠ 0 := by linarith
  have hrh : (r : ℝ) + h ≠ 0 := by linarith
  have hh1 : (h : ℝ) + 1 ≠ 0 := by linarith
  rw [girthExpo_biclique, bicliqueB_self hhr]
  field_simp
  ring

/-- The exponent `65821/42800` at `r = 100`, `h = 7`. -/
theorem girthExpo_K100_7 :
    girthExpo (completeBipartiteGraph (Fin 100) (Fin 100)) 7 100 (bicliqueB 100 100 7)
      = 65821 / 42800 := by
  rw [girthExpo_biclique_self (by norm_num)]
  norm_num

end QuantumQueryProblems.FourCycle.Subgraph.Certificates
