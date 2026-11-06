import QuantumQueryProblems.KDistinctness.Lower.Highlighted
import QuantumQueryProblems.KDistinctness.Lower.LocalAlterations

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Element Distinctness: the search lower bound

[Bel26, Sections 5.1 and 6.3, Theorem 6.10]: finding the pair of equal elements in an input
`x ∈ Z_qⁿ` with exactly one such pair. For `q ≥ n²`, an algorithm making `t` queries succeeds
with average probability `σ` satisfying `√σ = O((1 + t^{3/2})/n)`, so constant success needs
`Ω(n^{2/3})` queries.

**The collections** [Bel26, Section 6.3, Figure 6.2]:
* `M₂`: one highlighted pair and singletons elsewhere; the types are the 2-subsets of `[n]`
  (`PairIdx n`, `pairPart`, `pairHl`). This is the relaxed Element Distinctness problem.
* `M₁`: all singletons, one highlighted; the types are the indices (`singlePart`, `singleHl`).
* `M◦₁`: the partition into singletons, unhighlighted; one type (`unitPart`). Its transfer
  operator preserves norms, `‖Υ◦₁ ψ‖ = ‖ψ‖` [Bel26, (3.30)].

**The proof.**
* Anti-concentration (`ed_antiConc`, [Bel26, Theorem 5.2]): `Υ⁻X≤t` is `γ`-anti-concentrated
  with `γ = √(2/C(n−2−t, 2))`, by local alterations (`local_alterations`) with `K = C(n−2−t, 2)`,
  `K' = 1` and `C = 2`.
* Knowledge (`ed_knowledge`, [Bel26, Theorem 6.9]): `‖Υ⁺₂ψ_t‖ ≤ 4t^{3/2}/n`, from
  `‖Υ⁺₁ψ‖² ≤ (t/n)‖ψ‖²` (`ed_knowOp_single_le`, (6.4), Lemma 6.8),
  `‖Ψ^∂₂ψ‖² ≤ (2/(n−1))‖Υ⁺₁ψ‖²` (`ed_gainOp_pair_le`, Corollary 6.7, Lemma 6.6), and the
  knowledge bound [Bel26, Corollary 3.24] (`FinDist.jNorm_knowOp_jointZqState_le`).
* The relaxed problem (`ed_relaxed_zq`): the framework [Bel26, Lemma 3.18]
  (`FinDist.sqrt_avgZqSuccessProb_le_of_knowledge`) gives `√σ ≤ γ + δ`.
* The strict problem (`ed_strict_le_relaxed_zq`, [Bel26, Proposition 4.4]): for `q ≥ n²`, the
  average over the inputs with exactly one pair of equal elements is at most twice the relaxed
  average.

**The endpoints** (Theorem 6.10), with explicit constants, for `n ≥ 2` and `q ≥ n²`:
* `theorem_6_10_zq`: phase oracle over `Z_q`, `√σ ≤ (8 + 6 t^{3/2})/n`;
* `theorem_6_10_std`: value oracle, `√σ ≤ (8 + 17 t^{3/2})/n`, through the simulation of the
  value oracle by two phase queries (`QAlg.simStdToZq`);
* `theorem_6_10_zq_two_thirds`, `theorem_6_10_std_two_thirds`: success at least `2/3` on every
  input with exactly one pair of equal elements needs `n^{2/3}/6` phase queries, or
  `n^{2/3}/12` value queries, for `n ≥ 30`.

The output is a subset of `[n]`; it is valid when it is a pair of equal elements
(`IsKEqual 2`). On the inputs with exactly one such pair, that pair is the only valid output.
-/

namespace QuantumQueryProblems.KDistinctness.Lower

open Finset QuantumQueryComplexity FinDist
open scoped Matrix

variable {n q : ℕ} [NeZero q]

/-! ## The collections -/

/-- The 2-subsets of `[n]`, the types of the collection `M₂`. -/
abbrev PairIdx (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

instance [h : Fact (2 ≤ n)] : Nonempty (PairIdx n) :=
  ⟨⟨{⟨0, by have := h.out; omega⟩, ⟨1, by have := h.out; omega⟩},
    Finset.card_pair (by simp [Fin.ext_iff])⟩⟩

instance [h : Fact (2 ≤ n)] : NeZero n := ⟨by have := h.out; omega⟩

/-- `M₂`: the pair `s` as a block, singletons elsewhere. -/
def pairPart (s : PairIdx n) : Part n :=
  blockPart s.1 (Finset.card_pos.mp (by rw [s.2]; norm_num))

/-- `M₂`: the pair is highlighted. -/
def pairHl (s : PairIdx n) : Finset (Fin n) := s.1

/-- `M₁`: all singletons. -/
def singlePart (_ : Fin n) : Part n := ⊥

/-- `M₁`: the singleton `{a}` is highlighted. -/
def singleHl (a : Fin n) : Finset (Fin n) := {a}

/-- `M◦₁`: all singletons, one type, no highlighting. -/
def unitPart (_ : Unit) : Part n := ⊥

/-- **Exactly one pair of equal elements** [Bel26, Definition 4.8 with `k = 2`]: exactly one
2-subset of `[n]` carries equal values. These are the inputs of the strict Element Distinctness
problem. -/
def IsUniqueCollision (x : Fin n → ZMod q) : Prop :=
  (univ.filter (IsKEqual 2 x)).card = 1

instance : DecidablePred (IsUniqueCollision (n := n) (q := q)) := fun x => by
  unfold IsUniqueCollision; infer_instance

/-! ## Anti-concentration -/

/-! ## The blocks of `pairPart` -/

/-- The pair `s` is a block of `pairPart s`. -/
theorem pair_mem_pairPart_parts (s : PairIdx n) : s.1 ∈ (pairPart s).parts := by
  simp [pairPart, blockPart]

/-- Every index outside the pair is a singleton block of `pairPart s`. -/
theorem singleton_mem_pairPart_parts (s : PairIdx n) {i : Fin n} (hi : i ∉ s.1) :
    {i} ∈ (pairPart s).parts := by
  simp [pairPart, blockPart, hi]

/-- The block of `i` in `pairPart s`: the pair if `i ∈ s`, the singleton `{i}` otherwise. -/
theorem pairPart_part (s : PairIdx n) (i : Fin n) :
    (pairPart s).part i = if i ∈ s.1 then s.1 else {i} := by
  split_ifs with hi
  · exact (pairPart s).part_eq_of_mem (pair_mem_pairPart_parts s) hi
  · exact (pairPart s).part_eq_of_mem (singleton_mem_pairPart_parts s hi) (mem_singleton_self i)

/-- **The valid outputs on `M₂`**: `r` is a valid output on `ω` iff it is the pair of the type
of `ω`. -/
theorem kEqualOut_pairPart_iff (ω : RInput (pairPart (n := n)) q) (r : Finset (Fin n)) :
    KEqualOut 2 pairPart ω r ↔ (rType ω).1 = r := by
  constructor
  · rintro ⟨hr, B, hB, hrB⟩
    obtain ⟨i, hi⟩ : r.Nonempty := card_pos.mp (by omega)
    have hBi := (pairPart (rType ω)).part_eq_of_mem hB (hrB hi)
    rw [pairPart_part] at hBi
    split_ifs at hBi with his
    · subst hBi
      exact (eq_of_subset_of_card_le hrB (by rw [hr, (rType ω).2])).symm
    · subst hBi
      have := card_le_card hrB
      rw [hr, card_singleton] at this
      omega
  · intro h
    exact ⟨h ▸ (rType ω).2, _, pair_mem_pairPart_parts _, h.ge⟩

/-! ## `foldSq` as a sum over lifted block sums -/

/-- The lifted block sums `(τ↑P)` of `τ = blockSum (pairPart s) σ`: the pair sum on `s`, and
`σ i` elsewhere. -/
def pairFold (s : Finset (Fin n)) (σ : Fin n → ZMod q) : Fin n → ZMod q :=
  fun i => if i ∈ s then ∑ j ∈ s, σ j else σ i

open Classical in
/-- **Reindexing `foldSq`** by the lift `w = τ↑P` of the block values: a sum over all strings
`w`, where only lifts contribute. -/
theorem foldSq_eq_sum_liftBlocks (P : Part n) (F : Set (Finset (Fin n)))
    (α : (Fin n → ZMod q) → ℂ) :
    foldSq P F α = ∑ w : Fin n → ZMod q, Complex.normSq
      (∑ σ ∈ univ.filter (fun σ => liftBlocks P (blockSum P σ) = w ∧ zsupp σ ∈ F), α σ) := by
  set f : (Fin n → ZMod q) → ℝ := fun w => Complex.normSq
      (∑ σ ∈ univ.filter (fun σ => liftBlocks P (blockSum P σ) = w ∧ zsupp σ ∈ F), α σ)
    with hf
  have himg : ∑ w ∈ univ.image (liftBlocks P), f w = ∑ w, f w := by
    refine sum_subset (subset_univ _) fun w _ hw => ?_
    rw [hf]
    simp only
    rw [sum_eq_zero, map_zero]
    intro σ hσ
    exact absurd (mem_image.mpr ⟨_, mem_univ _, (mem_filter.mp hσ).2.1⟩) hw
  rw [← himg, sum_image fun x _ y _ h => liftBlocks_injective P h]
  unfold foldSq
  refine sum_congr rfl fun τ _ => ?_
  rw [hf]
  simp only [(liftBlocks_injective P).eq_iff]

/-- The lifted block sums of `pairPart s` are `pairFold s`. -/
theorem liftBlocks_blockSum_pairPart (s : PairIdx n) (σ : Fin n → ZMod q) :
    liftBlocks (pairPart s) (blockSum (pairPart s) σ) = pairFold s.1 σ := by
  funext i
  simp only [liftBlocks, blockSum, pairFold]
  rw [pairPart_part]
  split_ifs <;> simp

/-- The coefficient `β⁻[s, w] = ∑_{σ : pairFold s σ = w, s ⊄ supp σ} α_σ` of `Υ⁻` on `M₂`, with
the block values `τ` encoded by their lift `w`. -/
noncomputable def pairCoef (α : (Fin n → ZMod q) → ℂ) (p : PairIdx n × (Fin n → ZMod q)) : ℂ :=
  ∑ σ ∈ univ.filter (fun σ => pairFold p.1.1 σ = p.2 ∧ ¬ p.1.1 ⊆ zsupp σ), α σ

/-- `foldSq` of `Υ⁻` on the type `s` of `M₂` in terms of `pairCoef`. -/
theorem foldSq_pairPart_eq_sum_pairCoef (s : PairIdx n) (α : (Fin n → ZMod q) → ℂ) :
    foldSq (pairPart s) (hlKnow pairHl s)ᶜ α
      = ∑ w : Fin n → ZMod q, Complex.normSq (pairCoef α (s, w)) := by
  rw [foldSq_eq_sum_liftBlocks]
  refine sum_congr rfl fun w _ => ?_
  unfold pairCoef
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext σ
  simp [liftBlocks_blockSum_pairPart, hlKnow, pairHl]

/-! ## Local alterations on `M₂` -/

/-- The parallelogram bound `|a + b|² ≤ 2 (|a|² + |b|²)`. -/
theorem normSq_add_le_two_mul_normSq_add (a b : ℂ) :
    Complex.normSq (a + b) ≤ 2 * (Complex.normSq a + Complex.normSq b) := by
  have h1 := Complex.normSq_add a b
  have h2 := Complex.normSq_sub a b
  have h3 := Complex.normSq_nonneg (a - b)
  linarith

/-- `pairFold` on a pair `{x, y}`, pointwise. -/
theorem pairFold_pair_eq_iff {x y : Fin n} (hxy : x ≠ y) (σ w : Fin n → ZMod q) :
    pairFold {x, y} σ = w ↔
      σ x + σ y = w x ∧ σ x + σ y = w y ∧ ∀ i, i ≠ x → i ≠ y → σ i = w i := by
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨by simpa [pairFold, sum_pair hxy] using h x,
      by simpa [pairFold, sum_pair hxy] using h y,
      fun i hx hy => by simpa [pairFold, hx, hy] using h i⟩
  · rintro ⟨h1, h2, h3⟩ i
    rcases eq_or_ne i x with rfl | hx
    · simpa [pairFold, sum_pair hxy] using h1
    rcases eq_or_ne i y with rfl | hy
    · simpa [pairFold, sum_pair hxy] using h2
    simpa [pairFold, hx, hy] using h3 i hx hy

/-- A pair is not inside the support iff one of its two values vanishes. -/
theorem not_pair_subset_zsupp_iff {x y : Fin n} (σ : Fin n → ZMod q) :
    ¬ ({x, y} : Finset (Fin n)) ⊆ zsupp σ ↔ σ x = 0 ∨ σ y = 0 := by
  rw [or_iff_not_imp_left]
  simp [insert_subset_iff, zsupp]

/-- **An alteration** [Bel26, proof of Theorem 5.2]: from the lifted block values `w` of
`pairPart r`, the lifted block values of `pairPart d` that put the value of `r` on `x ∈ r`, `0`
on the rest of `r` and on `d`, and keep `w` elsewhere. -/
def pairAlt (r d : Finset (Fin n)) (x : Fin n) (w : Fin n → ZMod q) : Fin n → ZMod q :=
  fun i => if i ∈ d then 0 else if i = x then w x else if i ∈ r then 0 else w i

/-- Undoing an alteration: the lifted block values of `pairPart r` recovered from those of an
alteration on the pair `d`. -/
def pairUnalt (r d : Finset (Fin n)) (w : Fin n → ZMod q) : Fin n → ZMod q :=
  fun i => if i ∈ r then ∑ j ∈ r, w j else if i ∈ d then 0 else w i

/-- `pairUnalt` undoes `pairAlt`, for `w` constant on `r` and vanishing on `d`, with `d`
disjoint from `r`. -/
theorem pairUnalt_pairAlt {r d : Finset (Fin n)} {x : Fin n} (hx : x ∈ r)
    (hdr : ∀ i ∈ d, i ∉ r) {w : Fin n → ZMod q} (hw : ∀ i ∈ r, ∀ j ∈ r, w i = w j)
    (hwd : ∀ i ∈ d, w i = 0) : pairUnalt r d (pairAlt r d x w) = w := by
  have hxd : x ∉ d := fun h => hdr x h hx
  funext i
  by_cases hir : i ∈ r
  · have hsum : ∑ j ∈ r, pairAlt r d x w j = w x := by
      rw [sum_eq_single x]
      · simp [pairAlt, hxd]
      · intro j hj hjx
        have hjd : j ∉ d := fun h => hdr j h hj
        simp [pairAlt, hjd, hjx, hj]
      · exact fun h => absurd hx h
    simp only [pairUnalt, hir, ite_true, hsum]
    exact hw x hx i hir
  · by_cases hid : i ∈ d
    · simp [pairUnalt, hir, hid, hwd i hid]
    · have hix : i ≠ x := fun h => hir (h ▸ hx)
      simp [pairUnalt, pairAlt, hir, hid, hix]

/-- The forward half of the alteration identity: a string of `S⁻[{x,y}, w]` with `σ y = 0` lies
in `S⁻[{c,c'}, pairAlt x w]`. -/
theorem pairAlt_of_pairFold {x y c c' : Fin n} (hxy : x ≠ y) (hcc : c ≠ c') (hcx : c ≠ x)
    (hcy : c ≠ y) (hc'x : c' ≠ x) (hc'y : c' ≠ y) {w σ : Fin n → ZMod q} (hwc : w c = 0)
    (hwc' : w c' = 0) (hσ : pairFold {x, y} σ = w) (hy : σ y = 0) :
    pairFold {c, c'} σ = pairAlt {x, y} {c, c'} x w ∧
      ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ := by
  rw [pairFold_pair_eq_iff hxy] at hσ
  obtain ⟨h1, -, h3⟩ := hσ
  rw [hy, add_zero] at h1
  have hc : σ c = 0 := (h3 c hcx hcy).trans hwc
  have hc' : σ c' = 0 := (h3 c' hc'x hc'y).trans hwc'
  refine ⟨(pairFold_pair_eq_iff hcc _ _).2 ⟨?_, ?_, fun i hic hic' => ?_⟩,
    (not_pair_subset_zsupp_iff σ).2 (Or.inl hc)⟩
  · simp [pairAlt, hc, hc']
  · simp [pairAlt, hc, hc']
  · rcases eq_or_ne i x with rfl | hix
    · simp [pairAlt, hic, hic', h1]
    rcases eq_or_ne i y with rfl | hiy
    · simp [pairAlt, hic, hic', hix, hy]
    simp [pairAlt, hic, hic', hix, hiy, h3 i hix hiy]

/-- The backward half of the alteration identity: a string of `S⁻[{c,c'}, pairAlt x w]` lies in
`S⁻[{x,y}, w]` and vanishes at `y`. -/
theorem pairFold_of_pairAlt {x y c c' : Fin n} (hxy : x ≠ y) (hcc : c ≠ c') (hcx : c ≠ x)
    (hcy : c ≠ y) (hc'x : c' ≠ x) (hc'y : c' ≠ y) {w σ : Fin n → ZMod q} (hw : w x = w y)
    (hwc : w c = 0) (hwc' : w c' = 0) (hσ : pairFold {c, c'} σ = pairAlt {x, y} {c, c'} x w)
    (h0 : ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ) : pairFold {x, y} σ = w ∧ σ y = 0 := by
  rw [pairFold_pair_eq_iff hcc] at hσ
  obtain ⟨g1, -, g3⟩ := hσ
  have halt : pairAlt {x, y} {c, c'} x w c = 0 := by simp [pairAlt]
  rw [halt] at g1
  have hcz : σ c = 0 ∧ σ c' = 0 := by
    rcases (not_pair_subset_zsupp_iff σ).1 h0 with h | h
    · exact ⟨h, by rw [h, zero_add] at g1; exact g1⟩
    · exact ⟨by rw [h, add_zero] at g1; exact g1, h⟩
  have hx : σ x = w x := by
    simpa [pairAlt, hcx.symm, hc'x.symm] using g3 x hcx.symm hc'x.symm
  have hy : σ y = 0 := by
    simpa [pairAlt, hcy.symm, hc'y.symm, hxy.symm] using g3 y hcy.symm hc'y.symm
  refine ⟨(pairFold_pair_eq_iff hxy _ _).2 ⟨by rw [hx, hy, add_zero],
    by rw [hx, hy, add_zero, hw], fun i hix hiy => ?_⟩, hy⟩
  rcases eq_or_ne i c with rfl | hic
  · rw [hcz.1, hwc]
  rcases eq_or_ne i c' with rfl | hic'
  · rw [hcz.2, hwc']
  simpa [pairAlt, hic, hic', hix, hiy] using g3 i hic hic'

/-- **The alteration identity** [Bel26, proof of Theorem 5.2]: for `w` constant on `{x, y}` and
vanishing on `{c, c'}`, `S⁻[{x,y}, w] = S⁻[{c,c'}, pairAlt x w] ∪ S⁻[{c,c'}, pairAlt y w]`. -/
theorem pairFold_iff_pairAlt {x y c c' : Fin n} (hxy : x ≠ y) (hcc : c ≠ c') (hcx : c ≠ x)
    (hcy : c ≠ y) (hc'x : c' ≠ x) (hc'y : c' ≠ y) {w : Fin n → ZMod q} (hw : w x = w y)
    (hwc : w c = 0) (hwc' : w c' = 0) (σ : Fin n → ZMod q) :
    (pairFold {x, y} σ = w ∧ ¬ ({x, y} : Finset (Fin n)) ⊆ zsupp σ) ↔
      (pairFold {c, c'} σ = pairAlt {x, y} {c, c'} x w ∧
          ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ) ∨
        (pairFold {c, c'} σ = pairAlt {x, y} {c, c'} y w ∧
          ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ) := by
  have hyx : ({y, x} : Finset (Fin n)) = {x, y} := pair_comm y x
  constructor
  · rintro ⟨hσ, h0⟩
    rcases (not_pair_subset_zsupp_iff σ).1 h0 with h | h
    · right
      have := pairAlt_of_pairFold hxy.symm hcc hcy hcx hc'y hc'x hwc hwc' (by rwa [hyx]) h
      rwa [hyx] at this
    · exact Or.inl (pairAlt_of_pairFold hxy hcc hcx hcy hc'x hc'y hwc hwc' hσ h)
  · rintro (⟨hσ, h0⟩ | ⟨hσ, h0⟩)
    · obtain ⟨h1, h2⟩ := pairFold_of_pairAlt hxy hcc hcx hcy hc'x hc'y hw hwc hwc' hσ h0
      exact ⟨h1, (not_pair_subset_zsupp_iff σ).2 (Or.inr h2)⟩
    · rw [← hyx] at hσ ⊢
      obtain ⟨h1, h2⟩ :=
        pairFold_of_pairAlt hxy.symm hcc hcy hcx hc'y hc'x hw.symm hwc hwc' hσ h0
      exact ⟨h1, (not_pair_subset_zsupp_iff σ).2 (Or.inr h2)⟩

/-- A nonzero `β⁻[s, w]` comes from a string `σ ∈ S⁻[s, w]` with `α_σ ≠ 0`. -/
theorem exists_of_pairCoef_ne_zero {α : (Fin n → ZMod q) → ℂ} {s : PairIdx n}
    {w : Fin n → ZMod q} (h : pairCoef α (s, w) ≠ 0) :
    ∃ σ, pairFold s.1 σ = w ∧ ¬ s.1 ⊆ zsupp σ ∧ α σ ≠ 0 := by
  obtain ⟨σ, hσ, hα⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, mem_univ, true_and] at hσ
  exact ⟨σ, hσ.1, hσ.2, hα⟩

/-- A nonzero `β⁻[s, w]` has `w` constant on the pair `s`. -/
theorem pairCoef_ne_zero_const {α : (Fin n → ZMod q) → ℂ} {s : PairIdx n}
    {w : Fin n → ZMod q} (h : pairCoef α (s, w) ≠ 0) : ∀ i ∈ s.1, ∀ j ∈ s.1, w i = w j := by
  obtain ⟨σ, hσ, -, -⟩ := exists_of_pairCoef_ne_zero h
  intro i hi j hj
  rw [← hσ]
  simp [pairFold, hi, hj]

/-- **The local step** [Bel26, proof of Theorem 5.2]: `|β⁻[{x,y}, w]|²` is at most twice the
squared weight of its two alterations on the pair `{c, c'}`. -/
theorem normSq_pairCoef_le_alt (α : (Fin n → ZMod q) → ℂ) {x y c c' : Fin n} (hxy : x ≠ y)
    (hcc : c ≠ c') (hcx : c ≠ x) (hcy : c ≠ y) (hc'x : c' ≠ x) (hc'y : c' ≠ y)
    (hr2 : ({x, y} : Finset (Fin n)).card = 2) (hd2 : ({c, c'} : Finset (Fin n)).card = 2)
    {w : Fin n → ZMod q} (hw : w x = w y) (hwc : w c = 0) (hwc' : w c' = 0) :
    Complex.normSq (pairCoef α (⟨{x, y}, hr2⟩, w))
      ≤ 2 * ∑ p ∈ ({(⟨{c, c'}, hd2⟩, pairAlt {x, y} {c, c'} x w),
          (⟨{c, c'}, hd2⟩, pairAlt {x, y} {c, c'} y w)} :
            Finset (PairIdx n × (Fin n → ZMod q))), Complex.normSq (pairCoef α p) := by
  set wx := pairAlt {x, y} {c, c'} x w with hwx
  set wy := pairAlt {x, y} {c, c'} y w with hwy
  set Sx := univ.filter (fun σ : Fin n → ZMod q =>
    pairFold {c, c'} σ = wx ∧ ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ) with hSx
  set Sy := univ.filter (fun σ : Fin n → ZMod q =>
    pairFold {c, c'} σ = wy ∧ ¬ ({c, c'} : Finset (Fin n)) ⊆ zsupp σ) with hSy
  have hS : univ.filter (fun σ : Fin n → ZMod q =>
      pairFold {x, y} σ = w ∧ ¬ ({x, y} : Finset (Fin n)) ⊆ zsupp σ) = Sx ∪ Sy := by
    rw [hSx, hSy, ← filter_or]
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact pairFold_iff_pairAlt hxy hcc hcx hcy hc'x hc'y hw hwc hwc' σ
  have hr : pairCoef α (⟨{x, y}, hr2⟩, w) = ∑ σ ∈ univ.filter (fun σ : Fin n → ZMod q =>
      pairFold {x, y} σ = w ∧ ¬ ({x, y} : Finset (Fin n)) ⊆ zsupp σ), α σ := rfl
  have hx : pairCoef α (⟨{c, c'}, hd2⟩, wx) = ∑ σ ∈ Sx, α σ := rfl
  have hy : pairCoef α (⟨{c, c'}, hd2⟩, wy) = ∑ σ ∈ Sy, α σ := rfl
  rw [hr, hS]
  by_cases he : wx = wy
  · have hxy' : Sx = Sy := by rw [hSx, hSy, he]
    rw [hxy', union_self, he, pair_eq_singleton, sum_singleton, hy]
    linarith [Complex.normSq_nonneg (∑ σ ∈ Sy, α σ)]
  · have hdisj : Disjoint Sx Sy :=
      disjoint_filter.2 fun σ _ h1 h2 => he (h1.1.symm.trans h2.1)
    have hne : ((⟨{c, c'}, hd2⟩ : PairIdx n), wx) ≠ (⟨{c, c'}, hd2⟩, wy) :=
      fun h => he (congrArg Prod.snd h)
    rw [sum_union hdisj, sum_pair hne, hx, hy]
    exact normSq_add_le_two_mul_normSq_add _ _

/-- **The labels** of `a = (r, w)` [Bel26, proof of Theorem 5.2]: the pairs `{c, c'}` outside
`r` on which `w` vanishes. -/
def pairLabels (a : PairIdx n × (Fin n → ZMod q)) : Finset (Finset (Fin n)) :=
  ((univ \ a.1.1).filter fun i => a.2 i = 0).powersetCard 2

/-- **The alterations** of `a = (r, w)` for the label `d`: `(d, pairAlt r d x w)` for `x ∈ r`. -/
def pairAlts (a : PairIdx n × (Fin n → ZMod q)) (d : Finset (Fin n)) :
    Finset (PairIdx n × (Fin n → ZMod q)) :=
  if h : d.card = 2 then a.1.1.image fun x => (⟨d, h⟩, pairAlt a.1.1 d x a.2) else ∅

/-- Membership in `pairLabels`. -/
theorem mem_pairLabels {a : PairIdx n × (Fin n → ZMod q)} {d : Finset (Fin n)} :
    d ∈ pairLabels a ↔ d.card = 2 ∧ ∀ i ∈ d, i ∉ a.1.1 ∧ a.2 i = 0 := by
  rw [pairLabels, mem_powersetCard, and_comm]
  simp [subset_iff]

/-- **Local alterations for Element Distinctness** [Bel26, proof of Theorem 5.2]: if `α`
vanishes on supports larger than `t`, then
`C(n−2−t, 2) ∑_w |β⁻[r, w]|² ≤ 2 ∑_{s, w} |β⁻[s, w]|²`. -/
theorem choose_mul_sum_normSq_pairCoef_le {t : ℕ} (α : (Fin n → ZMod q) → ℂ)
    (hα : ∀ σ, t < (zsupp σ).card → α σ = 0) (r : PairIdx n) :
    ((n - 2 - t).choose 2 : ℝ) * ∑ w : Fin n → ZMod q, Complex.normSq (pairCoef α (r, w))
      ≤ 2 * ∑ p, Complex.normSq (pairCoef α p) := by
  set A := univ.filter (fun p : PairIdx n × (Fin n → ZMod q) => p.1 = r ∧ pairCoef α p ≠ 0)
    with hA
  have hloc : ∀ a ∈ A, ∀ d ∈ pairLabels a, Complex.normSq (pairCoef α a)
      ≤ 2 * ∑ p ∈ pairAlts a d, Complex.normSq (pairCoef α p) := by
    rintro ⟨⟨μ, hμ2⟩, w⟩ ha d hd
    simp only [hA, mem_filter, mem_univ, true_and] at ha
    rw [mem_pairLabels] at hd
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hμ2
    obtain ⟨c, c', hcc, rfl⟩ := card_eq_two.mp hd.1
    have hc := hd.2 c (by simp)
    have hc' := hd.2 c' (by simp)
    simp only [mem_insert, mem_singleton, not_or] at hc hc'
    have hw := pairCoef_ne_zero_const ha.2 x (by simp) y (by simp)
    have hN : pairAlts (⟨{x, y}, hμ2⟩, w) {c, c'}
        = {(⟨{c, c'}, hd.1⟩, pairAlt {x, y} {c, c'} x w),
            (⟨{c, c'}, hd.1⟩, pairAlt {x, y} {c, c'} y w)} := by
      simp [pairAlts, hd.1]
    rw [hN]
    exact normSq_pairCoef_le_alt α hxy hcc hc.1.1 hc.1.2 hc'.1.1 hc'.1.2 hμ2 hd.1 hw hc.2 hc'.2
  have hK : ∀ a ∈ A, ((n - 2 - t).choose 2 : ℝ) ≤ (pairLabels a).card := by
    rintro ⟨μ, w⟩ ha
    simp only [hA, mem_filter, mem_univ, true_and] at ha
    obtain ⟨σ, hσ, -, hασ⟩ := exists_of_pairCoef_ne_zero ha.2
    have hσt : (zsupp σ).card ≤ t := by
      by_contra h
      exact hασ (hα σ (not_le.mp h))
    have hsub : (univ \ μ.1).filter (fun i => ¬ w i = 0) ⊆ zsupp σ := by
      intro i hi
      simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hi
      have : σ i = w i := by rw [← hσ]; simp [pairFold, hi.1]
      simp [zsupp, this, hi.2]
    have hcard := card_filter_add_card_filter_not (s := univ \ μ.1) (fun i => w i = 0)
    have h1 := card_le_card hsub
    have h2 : (univ \ μ.1).card = n - 2 := by
      rw [card_univ_sdiff, Fintype.card_fin, μ.2]
    rw [pairLabels, card_powersetCard]
    exact_mod_cast Nat.choose_le_choose 2 (by simp only at hcard ⊢; omega)
  have hK' : ∀ p, (((A ×ˢ univ).filter fun ad : (PairIdx n × (Fin n → ZMod q)) × Finset (Fin n) =>
      ad.2 ∈ pairLabels ad.1 ∧ p ∈ pairAlts ad.1 ad.2).card : ℝ) ≤ 1 := by
    intro p
    have hdet : ∀ ad ∈ (A ×ˢ univ).filter
        (fun ad : (PairIdx n × (Fin n → ZMod q)) × Finset (Fin n) =>
          ad.2 ∈ pairLabels ad.1 ∧ p ∈ pairAlts ad.1 ad.2),
        ad = ((r, pairUnalt r.1 p.1.1 p.2), p.1.1) := by
      rintro ⟨⟨μ, w⟩, d⟩ had
      simp only [hA, mem_filter, mem_product, mem_univ, and_true, true_and] at had
      obtain ⟨⟨rfl, hβ⟩, hd, hpN⟩ := had
      rw [mem_pairLabels] at hd
      simp only [pairAlts, hd.1, dite_true, mem_image] at hpN
      obtain ⟨z, hz, rfl⟩ := hpN
      simp only
      rw [pairUnalt_pairAlt hz (fun i hi => (hd.2 i hi).1) (pairCoef_ne_zero_const hβ)
        (fun i hi => (hd.2 i hi).2)]
    exact_mod_cast card_le_one.mpr fun a ha b hb => (hdet a ha).trans (hdet b hb).symm
  have key := local_alterations (pairCoef α) A pairLabels pairAlts (by norm_num : (0 : ℝ) ≤ 2)
    hloc hK hK'
  have hsumA : ∑ a ∈ A, Complex.normSq (pairCoef α a)
      = ∑ w : Fin n → ZMod q, Complex.normSq (pairCoef α (r, w)) := by
    rw [hA, sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single r]
    · refine sum_congr rfl fun w _ => ?_
      by_cases hβ : pairCoef α (r, w) = 0 <;> simp [hβ]
    · intro μ hμ
      simp [hμ]
  rw [hsumA] at key
  linarith

/-! ## Records -/

/-- `recLe t` is idempotent for the uniform distribution on `Z_qⁿ`. -/
theorem recLe_mul_recLe_unifZ (t : ℕ) :
    (unifZ n q).recLe t * (unifZ n q).recLe t = (unifZ n q).recLe t := by
  refine recLe_mul_eq_self_of isFullProduct_uniform fun S hS => ?_
  rw [recLe, Matrix.mul_sum]
  refine sum_eq_zero fun S' hS' => recProj_mul_recProj isFullProduct_uniform ?_
  rintro rfl
  simp only [mem_filter, mem_univ, true_and] at hS'
  omega

/-! ## Anti-concentration -/

/-- **Element Distinctness, anti-concentration** [Bel26, Theorem 5.2]: for `t + 4 ≤ n`, the
transferred no-knowledge part of the records of size at most `t`, `Υ⁻X≤t`, is
`√(2/C(n−2−t, 2))`-anti-concentrated for finding the pair. -/
theorem ed_antiConc [Fact (2 ≤ n)] {t : ℕ} (ht : t + 4 ≤ n) :
    (relaxedDist pairPart q).IsAntiConc (KEqualOut 2 pairPart)
      (Real.sqrt (2 / ((n - 2 - t).choose 2 : ℝ)))
      (LinearMap.range (Matrix.toLin'
        (knowOp (unifZ n q) (relaxedDist pairPart q) rRead rType (fun μ => (hlKnow pairHl μ)ᶜ)
          * (unifZ n q).recLe t))) := by
  intro φ hφ r
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hφ
  set X := knowOp (unifZ n q) (relaxedDist pairPart q) rRead rType
    (fun μ => (hlKnow pairHl μ)ᶜ) with hX
  set ϕ := (unifZ n q).recLe t *ᵥ v with hϕdef
  have hφ' : Matrix.toLin' (X * (unifZ n q).recLe t) v = X *ᵥ ϕ := by
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  have hϕ : (unifZ n q).recLe t *ᵥ ϕ = ϕ := by
    rw [hϕdef, Matrix.mulVec_mulVec, recLe_mul_recLe_unifZ]
  have hα : ∀ σ, t < (zsupp σ).card → fourierCoeff ϕ σ = 0 :=
    fun σ hσ => fourierCoeff_eq_zero_of_recLe hϕ hσ
  rw [hφ']
  have hK : (0 : ℝ) < ((n - 2 - t).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hfull : qNormSq (X *ᵥ ϕ) = (1 / (Fintype.card (PairIdx n) : ℝ))
      * ∑ μ, foldSq (pairPart μ) (hlKnow pairHl μ)ᶜ (fourierCoeff ϕ) := by
    rw [← qNormSq_knowOp_mulVec pairPart _ univ ϕ]
    simp [hX]
  by_cases hr : r.card = 2
  · set s : PairIdx n := ⟨r, hr⟩ with hs
    have hmask : qNormSq (fun x : (relaxedDist pairPart q).Supp =>
        if KEqualOut 2 pairPart x.1 r then (X *ᵥ ϕ) x else 0)
        = qNormSq (fun ω : (relaxedDist pairPart q).Supp =>
          if rType ω.1 ∈ ({s} : Finset (PairIdx n)) then (X *ᵥ ϕ) ω else 0) := by
      congr 1
      funext ω
      simp [kEqualOut_pairPart_iff, hs, Subtype.ext_iff]
    rw [hmask, qNormSq_knowOp_mulVec, sum_singleton, hfull]
    have hmain : foldSq (pairPart s) (hlKnow pairHl s)ᶜ (fourierCoeff ϕ)
        ≤ 2 / ((n - 2 - t).choose 2 : ℝ)
          * ∑ μ, foldSq (pairPart μ) (hlKnow pairHl μ)ᶜ (fourierCoeff ϕ) := by
      have h := choose_mul_sum_normSq_pairCoef_le (fourierCoeff ϕ) hα s
      rw [Fintype.sum_prod_type] at h
      simp only [← foldSq_pairPart_eq_sum_pairCoef] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      linarith
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hc : (0 : ℝ) ≤ 1 / (Fintype.card (PairIdx n) : ℝ) := by positivity
    calc 1 / (Fintype.card (PairIdx n) : ℝ) * foldSq (pairPart s) (hlKnow pairHl s)ᶜ
          (fourierCoeff ϕ)
        ≤ 1 / (Fintype.card (PairIdx n) : ℝ) * (2 / ((n - 2 - t).choose 2 : ℝ)
          * ∑ μ, foldSq (pairPart μ) (hlKnow pairHl μ)ᶜ (fourierCoeff ϕ)) :=
          mul_le_mul_of_nonneg_left hmain hc
      _ = _ := by ring
  · have hmask : qNormSq (fun x : (relaxedDist pairPart q).Supp =>
        if KEqualOut 2 pairPart x.1 r then (X *ᵥ ϕ) x else 0)
        = qNormSq (fun ω : (relaxedDist pairPart q).Supp =>
          if rType ω.1 ∈ (∅ : Finset (PairIdx n)) then (X *ᵥ ϕ) ω else 0) := by
      congr 1
      funext ω
      have hne : (rType ω.1).1 ≠ r := fun h => hr (h ▸ (rType ω.1).2)
      simp [kEqualOut_pairPart_iff, hne]
    rw [hmask, qNormSq_knowOp_mulVec, sum_empty, mul_zero, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ## Knowledge -/

/-! ## The collection `M◦₁`: the transfer operator preserves norms -/

/-- The squared norm of a sum over at most one term is the sum of the squared norms. -/
theorem normSq_sum_eq_sum_normSq_of_card_le_one {β : Type*} {s : Finset β} (hs : s.card ≤ 1)
    (f : β → ℂ) : Complex.normSq (∑ x ∈ s, f x) = ∑ x ∈ s, Complex.normSq (f x) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨a, rfl⟩ := card_eq_one.1 (le_antisymm hs hne.card_pos)
    simp

/-- Every singleton is a block of the partition into singletons. -/
theorem singleton_mem_parts_bot (a : Fin n) : ({a} : Finset (Fin n)) ∈ (⊥ : Part n).parts := by
  simp

/-- Every index is a singleton of the partition into singletons. -/
theorem singletons_bot : (⊥ : Part n).singletons = univ := by
  ext a
  simp [Part.singletons]

/-- For the partition into singletons, the block sums determine the string. -/
theorem eq_of_blockSum_bot_eq {σ σ' : Fin n → ZMod q}
    (h : blockSum (⊥ : Part n) σ = blockSum ⊥ σ') : σ = σ' :=
  funext fun a => by simpa [blockSum] using congrFun h ⟨{a}, singleton_mem_parts_bot a⟩

/-- For the partition into singletons, the block sums determine the string, so the fold sums
are the plain sum of squares: `foldSq ⊥ univ α = ∑_σ |α_σ|²`. -/
theorem foldSq_bot_univ (α : (Fin n → ZMod q) → ℂ) :
    foldSq (⊥ : Part n) Set.univ α = ∑ σ, Complex.normSq (α σ) := by
  classical
  unfold foldSq
  simp only [Set.mem_univ, and_true]
  rw [← sum_fiberwise univ (blockSum (⊥ : Part n)) (fun σ => Complex.normSq (α σ))]
  refine sum_congr rfl fun τ _ => normSq_sum_eq_sum_normSq_of_card_le_one ?_ α
  exact card_le_one.2 fun σ hσ σ' hσ' =>
    eq_of_blockSum_bot_eq ((mem_filter.1 hσ).2.trans (mem_filter.1 hσ').2.symm)

/-- The squared norm of a joint vector is the sum of the squared norms of its columns. -/
theorem jNormSq_eq_sum_qNormSq_col {X A : Type} [Fintype X] [Fintype A] (f : JVec X A) :
    jNormSq f = ∑ a, qNormSq (fun x => f x a) := by
  simp only [jNormSq, qNormSq]
  exact sum_comm

/-- **The transfer operator of `M◦₁` preserves norms** [Bel26, (3.30)]: `‖Υ◦₁ ψ‖ = ‖ψ‖`. -/
theorem jNormSq_xferOp_unitPart_mul {B : Type} [Fintype B] (ψ : JVec (unifZ n q).Supp B) :
    jNormSq (xferOp (unifZ n q) (relaxedDist (unitPart (n := n)) q) rRead * ψ) = jNormSq ψ := by
  have h := jNormSq_knowOp_mul (unitPart (n := n)) (fun _ => Set.univ) univ ψ
  simp only [mem_univ, ↓reduceIte, knowOp_univ] at h
  rw [h, jNormSq_eq_sum_qNormSq_col ψ]
  simp [unitPart, foldSq_bot_univ, qNormSq_eq_sum_fourierCoeff]

/-! ## The query gain of `M₂` -/

/-- The other element of the pair `s`, when `i ∈ s`. -/
noncomputable def pairOther (s : PairIdx n) (i : Fin n) : Fin n :=
  if h : (s.1.erase i).Nonempty then h.choose else i

/-- Removing `i ∈ s` from the pair `s` leaves the singleton of the other element. -/
theorem erase_eq_singleton_pairOther {s : PairIdx n} {i : Fin n} (hi : i ∈ s.1) :
    s.1.erase i = {pairOther s i} := by
  have hc : (s.1.erase i).card = 1 := by rw [card_erase_of_mem hi, s.2]
  obtain ⟨a, ha⟩ := card_eq_one.1 hc
  have hne : (s.1.erase i).Nonempty := by rw [ha]; exact singleton_nonempty a
  have hmem : hne.choose ∈ ({a} : Finset (Fin n)) := ha ▸ hne.choose_spec
  have hp : pairOther s i = hne.choose := by simp [pairOther, hne]
  rw [ha, hp, mem_singleton.1 hmem]

/-- The blocks of `blockPart B`: `B` and the singletons outside `B`. -/
theorem mem_blockPart_parts {B C : Finset (Fin n)} (hB : B.Nonempty) :
    C ∈ (blockPart B hB).parts ↔ C = B ∨ ∃ a ∉ B, {a} = C := by
  simp [blockPart]

/-- Splitting `i` off the pair `s` gives the partition into singletons. -/
theorem isSplitOff_pairPart {s : PairIdx n} {i : Fin n} (hi : i ∈ s.1) :
    IsSplitOff (pairPart s) s.1 i ⊥ := by
  have hB : s.1.Nonempty := ⟨i, hi⟩
  have he := erase_eq_singleton_pairOther hi
  set j := pairOther s i
  have hs : s.1 = {i, j} := by rw [← he, insert_erase hi]
  have hij : i ≠ j := by
    intro h
    have : j ∈ s.1.erase i := by rw [he]; exact mem_singleton_self j
    simp [h] at this
  refine ⟨(mem_blockPart_parts hB).2 (Or.inl rfl), hi, s.2.ge, ?_⟩
  ext C
  simp only [Finpartition.mem_bot_iff, mem_univ, true_and, mem_insert, mem_erase, he]
  rw [pairPart, mem_blockPart_parts hB, hs]
  constructor
  · rintro ⟨a, rfl⟩
    by_cases haj : a = j
    · exact Or.inl (by rw [haj])
    by_cases hai : a = i
    · exact Or.inr (Or.inl (by rw [hai]))
    refine Or.inr (Or.inr ⟨?_, Or.inr ⟨a, by simp [hai, haj], rfl⟩⟩)
    intro h
    have : i ∈ ({a} : Finset (Fin n)) := by rw [h]; simp
    exact hai (mem_singleton.1 this).symm
  · rintro (rfl | rfl | ⟨hC, rfl | ⟨a, -, rfl⟩⟩)
    · exact ⟨j, rfl⟩
    · exact ⟨i, rfl⟩
    · exact absurd rfl hC
    · exact ⟨a, rfl⟩

/-- Splitting the other element off the pair `s` is injective in `s`, for a fixed `i ∈ s`. -/
theorem pairOther_injOn (i : Fin n) :
    Set.InjOn (fun s : PairIdx n => pairOther s i) {s | i ∈ pairHl s} := by
  intro s hs s' hs' h
  have hs1 : i ∈ s.1 := hs
  have hs1' : i ∈ s'.1 := hs'
  apply Subtype.ext
  rw [← insert_erase hs1, ← insert_erase hs1', erase_eq_singleton_pairOther hs1,
    erase_eq_singleton_pairOther hs1']
  exact congrArg (fun a => insert i ({a} : Finset (Fin n))) h

/-- There are `C(n, 2)` pairs, so `|M₁|/|M₂| = n/C(n, 2) = 2/(n − 1)`. -/
theorem card_fin_div_card_pairIdx [Fact (2 ≤ n)] :
    (Fintype.card (Fin n) : ℝ) / Fintype.card (PairIdx n) = 2 / ((n : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (Fact.out : 2 ≤ n)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin, Nat.cast_choose_two]
  field_simp

/-! ## Unit norm of the phase-model joint states -/

/-- The state of the phase-oracle model is a unit vector. -/
theorem isQState_zqState_ed {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (a : Fin n → ZMod q) (t : ℕ) : IsQState (zqState A a t) := by
  induction t with
  | zero => exact IsQState.mulVec (A.step_unitary 0) A.init_isQState
  | succ t ih =>
    rw [zqState_succ]
    exact IsQState.mulVec (A.step_unitary (t + 1))
      (IsQState.mulVec (phaseZqOracleMat_mem_unitaryGroup a) ih)

/-- A phase-model joint state is a unit vector. -/
theorem jNormSq_jointZqState_ed {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ρ : FinDist Ω)
    (read : Ω → Fin n → ZMod q) {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) : jNormSq (ρ.jointZqState read A t) = 1 := by
  rw [jNormSq_eq_sum_wvec, ← ρ.sum_mass_supp]
  refine sum_congr rfl fun x _ => ?_
  rw [jointZqState, wvec_ofWvec, (isQState_zqState_ed A _ t : qNormSq _ = 1), mul_one]

/-! ## The four theorems -/

/-- **(6.4)** [Bel26, Lemma 6.8 for `M₁` and `M◦₁`]: for `ψ` with at most `t` records,
`‖Υ⁺₁ψ‖² ≤ (t/n)‖ψ‖²`. -/
theorem ed_knowOp_single_le [Fact (2 ≤ n)] {B : Type} [Fintype B] (t : ℕ)
    (ψ : JVec (unifZ n q).Supp B) (hψ : (unifZ n q).recLe t * ψ = ψ) :
    jNormSq (knowOp (unifZ n q) (relaxedDist singlePart q) rRead rType (hlKnow singleHl) * ψ)
      ≤ (t / n : ℝ) * jNormSq ψ := by
  have hn : 0 < n := by have := (Fact.out : 2 ≤ n); omega
  have h := jNormSq_knowOp_singleton_le (unitPart (n := n)) singlePart singleHl (fun _ => ())
    hn (fun _ => rfl) (fun μ => ⟨μ, rfl, singleton_mem_parts_bot μ⟩)
    (fun _ a _ => ⟨a, ⟨Subsingleton.elim _ _, rfl⟩, fun _ hμ => singleton_injective hμ.2⟩)
    (fun _ => by rw [unitPart, singletons_bot, card_univ, Fintype.card_fin]) t ψ hψ
  rwa [jNormSq_xferOp_unitPart_mul] at h

/-- **Corollary 6.7 for `k = 2`** [Bel26, Lemma 6.6 for `M₂` and `M₁`]:
`‖Ψ^∂₂ψ‖² ≤ (2/(n−1))‖Υ⁺₁ψ‖²`. -/
theorem ed_gainOp_pair_le [Fact (2 ≤ n)] {W : Type} [Fintype W] [DecidableEq W]
    (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W)) :
    jNormSq (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl) ψ)
      ≤ (2 / ((n : ℝ) - 1))
        * jNormSq (knowOp (unifZ n q) (relaxedDist singlePart q) rRead rType (hlKnow singleHl)
            * ψ) := by
  have h := jNormSq_gainOp_le_of_isSplitOff pairPart pairHl singlePart singleHl pairOther
    (fun s i hi => ⟨isSplitOff_pairPart hi, (erase_eq_singleton_pairOther hi).symm⟩)
    pairOther_injOn ψ
  rwa [card_fin_div_card_pairIdx] at h

/-- **The query gain on few records**: for `ψ` with at most `r ≤ t` records and `‖ψ‖ ≤ 1`,
`‖Ψ^∂₂ψ‖ ≤ 2√t/n`, from (6.4) and Corollary 6.7. -/
theorem jNorm_gainOp_pair_le_of_recLe [Fact (2 ≤ n)] {W : Type} [Fintype W] [DecidableEq W]
    {r t : ℕ} (hrt : r ≤ t) (ψ : JVec (unifZ n q).Supp (QBasis (Fin n) (ZMod q) W))
    (hψ : (unifZ n q).recLe r * ψ = ψ) (hψ1 : jNormSq ψ ≤ 1) :
    jNorm (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl) ψ)
      ≤ 2 * Real.sqrt t / n := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (Fact.out : 2 ≤ n)
  have hr : (r : ℝ) ≤ t := by exact_mod_cast hrt
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have hsq : jNormSq (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl) ψ)
      ≤ (2 * Real.sqrt t / n) ^ 2 := by
    calc _ ≤ (2 / ((n : ℝ) - 1)) * jNormSq (knowOp (unifZ n q) (relaxedDist singlePart q) rRead
            rType (hlKnow singleHl) * ψ) := ed_gainOp_pair_le ψ
      _ ≤ (2 / ((n : ℝ) - 1)) * ((r / n : ℝ) * jNormSq ψ) := by
          gcongr
          · exact div_nonneg zero_le_two (by linarith)
          · exact ed_knowOp_single_le r ψ hψ
      _ ≤ (2 / ((n : ℝ) - 1)) * ((t / n : ℝ) * 1) := by
          have : (0 : ℝ) ≤ 2 / ((n : ℝ) - 1) := div_nonneg zero_le_two (by linarith)
          have := jNormSq_nonneg ψ
          gcongr
      _ ≤ (2 * Real.sqrt t / n) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt ht, mul_one, div_mul_div_comm,
            div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith [mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ n))
            (by linarith : (0 : ℝ) ≤ n - 2)]
  rw [jNorm]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

/-- **Element Distinctness, knowledge** [Bel26, Theorem 6.9]: after `t` phase queries the
knowledge of the pair is at most `4t^{3/2}/n`. -/
theorem ed_knowledge [Fact (2 ≤ n)] {O W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) O W) (t : ℕ) :
    jNorm (knowOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl)
        * (unifZ n q).jointZqState id A t)
      ≤ 4 * t * Real.sqrt t / n := by
  have hL : IsKnowledgeSystem (hlKnow (pairHl (n := n))) :=
    isKnowledgeSystem_hlKnow fun s => card_pos.1 (by rw [pairHl, s.2]; norm_num)
  refine (jNorm_knowOp_jointZqState_le isFullProduct_uniform hL A t).trans ?_
  have hterm : ∀ j ∈ range t,
      jNorm (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl)
          ((unifZ n q).jointZqState id A j))
        + jNorm (gainOp (unifZ n q) (relaxedDist pairPart q) rRead rType (hlKnow pairHl)
          (jOracle phaseZqOracleMat (fun x : (unifZ n q).Supp => (x : Fin n → ZMod q))
            ((unifZ n q).jointZqState id A j)))
        ≤ 2 * (2 * Real.sqrt t / n) := by
    intro j hj
    have hjt : j + 1 ≤ t := mem_range.1 hj
    have hR := recLe_mul_jointZqState isFullProduct_uniform A j
    have h1 := jNormSq_jointZqState_ed (unifZ n q) id A j
    have hO : jNormSq (jOracle phaseZqOracleMat (fun x : (unifZ n q).Supp =>
        (x : Fin n → ZMod q)) ((unifZ n q).jointZqState id A j)) = 1 := by
      rw [← jNorm_sq, jNorm_jOracle_of_mem_unitaryGroup phaseZqOracleMat_mem_unitaryGroup,
        jNorm_sq, h1]
    rw [two_mul]
    exact add_le_add (jNorm_gainOp_pair_le_of_recLe (by omega) _ hR h1.le)
      (jNorm_gainOp_pair_le_of_recLe hjt _
        (recLe_mul_jOracle isFullProduct_uniform (fun p => p.1) isSectorLocal_phaseZqOracleMat hR)
        hO.le)
  calc _ ≤ ∑ _j ∈ range t, 2 * (2 * Real.sqrt t / n) := sum_le_sum hterm
    _ = 4 * t * Real.sqrt t / n := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-! ## The relaxed and the strict problem -/

/-- **The relaxed problem** [Bel26, Lemma 3.18 with Theorems 5.2 and 6.9]: for `t + 4 ≤ n`, an
algorithm making `t` phase queries finds the planted pair with average probability `σ`
satisfying `√σ ≤ √(2/C(n−2−t, 2)) + 4t^{3/2}/n`. -/
theorem ed_relaxed_zq [Fact (2 ≤ n)] {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) {t : ℕ} (ht : t + 4 ≤ n) :
    Real.sqrt ((relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart))
      ≤ Real.sqrt (2 / ((n - 2 - t).choose 2 : ℝ)) + 4 * t * Real.sqrt t / n :=
  sqrt_avgZqSuccessProb_le_of_knowledge isFullProduct_uniform rType (hlKnow pairHl)
    (KEqualOut 2 pairPart) A t (Real.sqrt_nonneg _) (ed_antiConc ht) (ed_knowledge A t)

/-! ## The blocks of `pairPart` -/

/-- The blocks of `pairPart s`: the pair `s` and the singletons outside it. -/
theorem mem_parts_pairPart (s : PairIdx n) (B : Finset (Fin n)) :
    B ∈ (pairPart s).parts ↔ B = s.1 ∨ ∃ i, i ∉ s.1 ∧ B = {i} := by
  simp [pairPart, blockPart, eq_comm]

/-- `pairPart s` has `n - 1` blocks. -/
theorem card_parts_pairPart (s : PairIdx n) : (pairPart s).parts.card = n - 1 := by
  have h2 : 2 ≤ n := by simpa [s.2] using card_le_univ s.1
  rw [pairPart, blockPart, Finpartition.card_extend, Finpartition.card_bot, card_univ_sdiff,
    Fintype.card_fin, s.2]
  omega

/-- In `pairPart s`, the block of an index of the pair is the pair. -/
theorem part_pairPart_of_mem {s : PairIdx n} {i : Fin n} (hi : i ∈ s.1) :
    (pairPart s).part i = s.1 :=
  (pairPart s).part_eq_of_mem ((mem_parts_pairPart s _).2 (Or.inl rfl)) hi

/-- In `pairPart s`, the block of an index outside the pair is a singleton. -/
theorem part_pairPart_of_notMem {s : PairIdx n} {i : Fin n} (hi : i ∉ s.1) :
    (pairPart s).part i = {i} :=
  (pairPart s).part_eq_of_mem ((mem_parts_pairPart s _).2 (Or.inr ⟨i, hi, rfl⟩))
    (mem_singleton_self i)

/-- An input is constant on the blocks of `pairPart s` iff the pair `s` carries equal values. -/
theorem isBlockConst_pairPart_iff (s : PairIdx n) (x : Fin n → ZMod q) :
    IsBlockConst (pairPart s) x ↔ IsKEqual 2 x s.1 := by
  constructor
  · intro hx
    refine ⟨s.2, fun i hi j hj => hx i j ?_⟩
    rw [part_pairPart_of_mem hi]
    exact hj
  · intro hx i j hj
    by_cases hi : i ∈ s.1
    · rw [part_pairPart_of_mem hi] at hj
      exact hx.2 i hi j hj
    · rw [part_pairPart_of_notMem hi, mem_singleton] at hj
      rw [hj]

/-! ## Inputs with exactly one pair of equal elements -/

/-- On an input with exactly one pair of equal elements, two pairs of equal elements coincide. -/
theorem IsUniqueCollision.eq_of_isKEqual {x : Fin n → ZMod q} (hx : IsUniqueCollision x)
    {r r' : Finset (Fin n)} (hr : IsKEqual 2 x r) (hr' : IsKEqual 2 x r') : r = r' :=
  Finset.card_le_one.1 (le_of_eq hx) r (by simpa using hr) r' (by simpa using hr')

/-- The lift of injective block values of `pairPart s` has exactly one pair of equal
elements, the pair `s`. -/
theorem isUniqueCollision_liftBlocks_pairPart (s : PairIdx n)
    {z : (pairPart s).parts → ZMod q} (hz : Function.Injective z) :
    IsUniqueCollision (liftBlocks (pairPart s) z) := by
  rw [IsUniqueCollision, card_eq_one]
  refine ⟨s.1, ?_⟩
  ext r
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hr, hrx⟩
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hr
    have hx : liftBlocks (pairPart s) z i = liftBlocks (pairPart s) z j :=
      hrx i (by simp) j (by simp)
    have hpart : (pairPart s).part i = (pairPart s).part j := congrArg Subtype.val (hz hx)
    have hjj : j ∈ (pairPart s).part j := (pairPart s).mem_part_self.2 (mem_univ j)
    by_cases hi : i ∈ s.1
    · rw [← hpart, part_pairPart_of_mem hi] at hjj
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff, hi, hjj]) (by rw [hr, s.2])
    · rw [← hpart, part_pairPart_of_notMem hi, mem_singleton] at hjj
      exact absurd hjj.symm hij
  · rintro rfl
    exact (isBlockConst_pairPart_iff s _).1 (isBlockConst_liftBlocks _ z)

/-- **Counting the strict inputs**: lifting injective block values of the pair partitions gives
at least `C(n, 2) · q(q−1)⋯(q−n+2)` inputs with exactly one pair of equal elements. -/
theorem choose_mul_descFactorial_le_card_uniqueCollision :
    n.choose 2 * q.descFactorial (n - 1)
      ≤ (univ.filter (IsUniqueCollision (n := n) (q := q))).card := by
  let φ : (Σ s : PairIdx n, ((pairPart s).parts ↪ ZMod q)) →
      {x : Fin n → ZMod q // IsUniqueCollision x} := fun p =>
    ⟨liftBlocks (pairPart p.1) p.2, isUniqueCollision_liftBlocks_pairPart p.1 p.2.injective⟩
  have hφ : Function.Injective φ := by
    rintro ⟨s, e⟩ ⟨s', e'⟩ h
    have h' : liftBlocks (pairPart s) e = liftBlocks (pairPart s') e' := congrArg Subtype.val h
    have hs' : IsKEqual 2 (liftBlocks (pairPart s) e) s'.1 := by
      rw [h']
      exact (isBlockConst_pairPart_iff s' _).1 (isBlockConst_liftBlocks _ _)
    have hs : s = s' := Subtype.ext
      ((isUniqueCollision_liftBlocks_pairPart s e.injective).eq_of_isKEqual
        ((isBlockConst_pairPart_iff s _).1 (isBlockConst_liftBlocks _ _)) hs')
    subst hs
    obtain rfl : e = e' := DFunLike.coe_injective (liftBlocks_injective _ h')
    rfl
  have := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sigma, Fintype.card_subtype] at this
  simpa [Fintype.card_embedding_eq, card_parts_pairPart] using this

/-! ## The falling factorial against the power -/

/-- `q^{k+1} ≤ q(q−1)⋯(q−k) + C(k+1, 2) q^k`. -/
theorem pow_succ_le_descFactorial_add_choose (q k : ℕ) :
    q ^ (k + 1) ≤ q.descFactorial (k + 1) + (k + 1).choose 2 * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hD : q.descFactorial (k + 1) ≤ q ^ (k + 1) := Nat.descFactorial_le_pow q (k + 1)
    have h1 : q * q.descFactorial (k + 1)
        ≤ q.descFactorial (k + 1 + 1) + (k + 1) * q ^ (k + 1) := by
      rw [Nat.descFactorial_succ]
      calc q * q.descFactorial (k + 1)
          ≤ ((q - (k + 1)) + (k + 1)) * q.descFactorial (k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (q - (k + 1)) * q.descFactorial (k + 1) + (k + 1) * q.descFactorial (k + 1) :=
            add_mul _ _ _
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _
    have h2 : q * q ^ (k + 1) ≤ q * q.descFactorial (k + 1) + (k + 1).choose 2 * q ^ (k + 1) := by
      calc q * q ^ (k + 1) ≤ q * (q.descFactorial (k + 1) + (k + 1).choose 2 * q ^ k) :=
            Nat.mul_le_mul_left _ ih
        _ = _ := by ring
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, pow_succ' q (k + 1)]
    nlinarith [h1, h2]

/-- For `k² ≤ q`, `q^k ≤ 2 q(q−1)⋯(q−k+1)`. -/
theorem pow_le_two_mul_descFactorial {q k : ℕ} (h : k ^ 2 ≤ q) :
    q ^ k ≤ 2 * q.descFactorial k := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := pow_succ_le_descFactorial_add_choose q k
    have h2 : 2 * (k + 1).choose 2 ≤ q := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have := Nat.mul_div_le ((k + 1) * k) 2
      nlinarith
    have h3 : 2 * ((k + 1).choose 2 * q ^ k) ≤ q ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ h2
    omega

/-! ## The strict-input denominator -/

/-- **Many strict inputs**: for `q ≥ n²`, `C(n, 2) q^{n−1} ≤ 2 · #{x : exactly one pair of equal
elements}`, that is, at least half of the relaxed inputs. -/
theorem choose_mul_pow_le_two_mul_card_uniqueCollision (hq : n ^ 2 ≤ q) :
    n.choose 2 * q ^ (n - 1) ≤ 2 * (univ.filter (IsUniqueCollision (n := n) (q := q))).card := by
  have h1 := choose_mul_descFactorial_le_card_uniqueCollision (n := n) (q := q)
  have h2 : q ^ (n - 1) ≤ 2 * q.descFactorial (n - 1) :=
    pow_le_two_mul_descFactorial ((Nat.pow_le_pow_left (Nat.sub_le n 1) 2).trans hq)
  calc n.choose 2 * q ^ (n - 1) ≤ n.choose 2 * (2 * q.descFactorial (n - 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 * (n.choose 2 * q.descFactorial (n - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- `choose_mul_pow_le_two_mul_card_uniqueCollision` over `ℝ`. -/
theorem choose_mul_pow_le_two_mul_card_uniqueCollision_real (hq : n ^ 2 ≤ q) :
    (n.choose 2 : ℝ) * (q : ℝ) ^ (n - 1)
      ≤ 2 * ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ) := by
  exact_mod_cast choose_mul_pow_le_two_mul_card_uniqueCollision hq

/-- **The strict-input denominator is positive**: for `n ≥ 2` and `q ≥ n²` some input has
exactly one pair of equal elements. -/
theorem card_uniqueCollision_pos (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) :
    0 < (univ.filter (IsUniqueCollision (n := n) (q := q))).card := by
  have h := choose_mul_pow_le_two_mul_card_uniqueCollision hq
  have := Nat.mul_pos (Nat.choose_pos hn) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (n - 1))
  omega

/-! ## Proposition 4.4 -/

/-- `goodProb` depends only on the predicate up to equivalence. -/
theorem goodProb_congr_iff {H O : Type} [Fintype H] [DecidableEq H] (rd : H → O)
    {G G' : O → Prop} [DecidablePred G] [DecidablePred G'] (h : ∀ y, G y ↔ G' y)
    (ψ : H → ℂ) : goodProb rd G ψ = goodProb rd G' ψ := by
  obtain rfl : G = G' := funext fun y => propext (h y)
  congr

/-- The relaxed inputs of `M₂` whose string has exactly one pair of equal elements. -/
theorem sum_uniqueCollision_eq_sum_rInput (f : (Fin n → ZMod q) → ℝ) :
    ∑ ω ∈ univ.filter (fun ω : RInput (pairPart (n := n)) q => IsUniqueCollision (rRead ω)),
        f (rRead ω)
      = ∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)), f x := by
  refine Finset.sum_nbij rRead ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ω hω
    simpa using hω
  · rintro ⟨⟨s, x⟩, hx⟩ hω ⟨⟨s', x'⟩, hx'⟩ - h
    simp only [rRead] at h
    subst h
    have hu : IsUniqueCollision x := (mem_filter.1 (mem_coe.1 hω)).2
    have hs : s = s' := Subtype.ext (hu.eq_of_isKEqual ((isBlockConst_pairPart_iff s x).1 hx)
      ((isBlockConst_pairPart_iff s' x).1 hx'))
    subst hs
    rfl
  · intro x hx
    have hu : IsUniqueCollision x := by simpa using hx
    obtain ⟨r, hr⟩ := card_eq_one.1 hu
    have hrk : IsKEqual 2 x r := by
      have : r ∈ univ.filter (IsKEqual 2 x) := by rw [hr]; exact mem_singleton_self r
      simpa using this
    exact ⟨⟨(⟨r, hrk.1⟩, x), (isBlockConst_pairPart_iff _ x).2 hrk⟩,
      mem_coe.2 (mem_filter.2 ⟨mem_univ _, hu⟩), rfl⟩

/-- On a relaxed input whose string has exactly one pair of equal elements, the relaxed and the
strict success probabilities agree. -/
theorem zqSuccessProbOn_kEqualOut_eq {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) (ω : RInput (pairPart (n := n)) q)
    (hω : IsUniqueCollision (rRead ω)) :
    zqSuccessProbOn A t rRead (KEqualOut 2 pairPart) ω
      = zqSuccessProbOn A t id (IsKEqual 2) (rRead ω) := by
  refine goodProb_congr_iff _ (fun r => ?_) _
  have hs : IsKEqual 2 (rRead ω) (rType ω).1 := (isBlockConst_pairPart_iff _ _).1 ω.2
  rw [kEqualOut_pairPart_iff, eq_comm]
  exact ⟨fun h => h ▸ hs, fun h => hω.eq_of_isKEqual h hs⟩

/-- **From the strict to the relaxed problem** [Bel26, Proposition 4.4]: for `q ≥ n²`, the
average success over the inputs with exactly one pair of equal elements is at most twice the
average success on the relaxed problem. -/
theorem ed_strict_le_relaxed_zq [Fact (2 ≤ n)] (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    (∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ)
      ≤ 2 * (relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart) := by
  have hn : 2 ≤ n := Fact.out
  set g : RInput (pairPart (n := n)) q → ℝ := zqSuccessProbOn A t rRead (KEqualOut 2 pairPart)
    with hg
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => goodProb_nonneg _ _ _
  have hsum : ∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
      zqSuccessProbOn A t id (IsKEqual 2) x ≤ ∑ ω, g ω := by
    rw [← sum_uniqueCollision_eq_sum_rInput]
    calc _ = ∑ ω ∈ univ.filter (fun ω : RInput (pairPart (n := n)) q =>
          IsUniqueCollision (rRead ω)), g ω := by
          refine Finset.sum_congr rfl fun ω hω => ?_
          rw [hg, zqSuccessProbOn_kEqualOut_eq A t ω (by simpa using hω)]
      _ ≤ ∑ ω, g ω := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun ω _ _ => hg0 ω
  set N : ℝ := (n.choose 2 : ℝ) * (q : ℝ) ^ (n - 1) with hN
  have hNpos : 0 < N := by
    have := Nat.choose_pos hn
    have : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  have havg : (relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart)
      = (1 / N) * ∑ ω, g ω := by
    rw [FinDist.avgZqSuccessProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hm : (relaxedDist pairPart q).mass ω = 1 / ((Fintype.card (PairIdx n) : ℝ)
        * (q : ℝ) ^ (pairPart (rType ω)).parts.card) := rfl
    rw [hm, card_parts_pairPart, Fintype.card_finset_len, Fintype.card_fin]
  have hUC := choose_mul_pow_le_two_mul_card_uniqueCollision_real (n := n) (q := q) hq
  have hpos : (0 : ℝ) < (univ.filter (IsUniqueCollision (n := n) (q := q))).card := by
    linarith
  have hb : 0 ≤ ∑ ω, g ω := Finset.sum_nonneg fun ω _ => hg0 ω
  rw [havg, div_le_iff₀ hpos]
  calc _ ≤ ∑ ω, g ω := hsum
    _ = (1 / N * ∑ ω, g ω) * N := by field_simp
    _ ≤ (1 / N * ∑ ω, g ω) * (2 * ((univ.filter (IsUniqueCollision (n := n) (q := q))).card
          : ℝ)) := mul_le_mul_of_nonneg_left hUC (mul_nonneg (by positivity) hb)
    _ = _ := by ring

/-! ## Theorem 6.10 -/

/-- The average of values in `[0, 1]` over a finite set is at most `1`. -/
theorem avg_le_one {X : Type} (s : Finset X) (f : X → ℝ) (h1 : ∀ x, f x ≤ 1) :
    (∑ x ∈ s, f x) / (s.card : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos s.card with hc | hc
  · simp [hc]
  · rw [div_le_one (by exact_mod_cast hc)]
    calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => h1 x
      _ = s.card := by simp

/-- **Theorem 6.10**, phase oracle over `Z_q`. For `n ≥ 2` and `q ≥ n²`, every algorithm making
`t` phase queries, on every finite workspace, finds the pair of equal elements with average
probability `σ`, over the inputs with exactly one such pair, satisfying
`√σ ≤ (8 + 6 t^{3/2})/n`. -/
theorem theorem_6_10_zq (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 6 * t * Real.sqrt t) / n := by
  have : Fact (2 ≤ n) := ⟨hn⟩
  set avg := (∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        zqSuccessProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ) with havg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht0 : (0 : ℝ) ≤ t * Real.sqrt t := by positivity
  have havg1 : avg ≤ 1 :=
    avg_le_one _ _ (fun _ => goodProb_le_one _ _ (isQState_zqState_ed A _ t))
  by_cases hbig : (n : ℝ) ≤ 8 + 6 * t * Real.sqrt t
  · calc Real.sqrt avg ≤ 1 := Real.sqrt_le_one.mpr havg1
      _ ≤ (8 + 6 * t * Real.sqrt t) / n := by rw [le_div_iff₀ hn0]; linarith
  replace hbig := lt_of_not_ge hbig
  -- `t` is small: `6 t ≤ 6 t √t < n - 8`
  have htle : (t : ℝ) ≤ t * Real.sqrt t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast h)
      nlinarith
  have htn : (t : ℝ) < (n - 8) / 6 := by linarith
  have ht4 : t + 4 ≤ n := by
    have : (t : ℝ) + 4 < n := by linarith
    exact_mod_cast this.le
  have hrel := ed_relaxed_zq (q := q) A ht4
  have hstrict := ed_strict_le_relaxed_zq (q := q) hq A t
  -- the anti-concentration constant: `√2 γ ≤ 8/n`
  set m : ℕ := n - 2 - t with hm
  have hmR : (m : ℝ) = n - 2 - t := by
    rw [hm]; push_cast [show 2 + t ≤ n by omega, Nat.sub_sub]; ring
  have hchoose : ((m.choose 2 : ℕ) : ℝ) = m * (m - 1) / 2 := Nat.cast_choose_two ℝ m
  have hmpos : (n : ℝ) ^ 2 / 16 ≤ ((m.choose 2 : ℕ) : ℝ) := by
    rw [hchoose, hmR]
    nlinarith
  have hγ : Real.sqrt 2 * Real.sqrt (2 / ((m.choose 2 : ℕ) : ℝ)) ≤ 8 / n := by
    have hc0 : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hmpos
    rw [← Real.sqrt_mul (by norm_num), show (8 : ℝ) / n = Real.sqrt ((8 / n) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ hc0 (by positivity)]
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc Real.sqrt avg
      ≤ Real.sqrt
          (2 * (relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart)) :=
        Real.sqrt_le_sqrt hstrict
    _ = Real.sqrt 2 * Real.sqrt
          ((relaxedDist pairPart q).avgZqSuccessProb A t rRead (KEqualOut 2 pairPart)) :=
        Real.sqrt_mul (by norm_num) _
    _ ≤ Real.sqrt 2 * (Real.sqrt (2 / ((n - 2 - t).choose 2 : ℝ)) + 4 * t * Real.sqrt t / n) :=
        mul_le_mul_of_nonneg_left hrel (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * Real.sqrt (2 / ((m.choose 2 : ℕ) : ℝ))
          + Real.sqrt 2 * 4 * (t * Real.sqrt t) / n := by rw [hm]; ring
    _ ≤ 8 / n + 3 / 2 * 4 * (t * Real.sqrt t) / n := by
        gcongr
    _ = (8 + 6 * t * Real.sqrt t) / n := by ring

/-- **Theorem 6.10**, value oracle: the same with `√σ ≤ (8 + 17 t^{3/2})/n`. -/
theorem theorem_6_10_std (hn : 2 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ) :
    Real.sqrt ((∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
        successProbOn A t id (IsKEqual 2) x)
        / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ))
      ≤ (8 + 17 * t * Real.sqrt t) / n := by
  have hsim : ∀ x, successProbOn A t id (IsKEqual 2) x
      = zqSuccessProbOn (A.simStdToZq t) (2 * t) id (IsKEqual 2) x := fun x =>
    (zqSuccessProbOn_simStdToZq A t id (IsKEqual 2) x).symm
  simp_rw [hsim]
  refine (theorem_6_10_zq hn hq (A.simStdToZq t) (2 * t)).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hst : Real.sqrt ((2 * t : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt t := by
    push_cast; exact Real.sqrt_mul (by norm_num) _
  rw [div_le_div_iff_of_pos_right hn0, hst]
  push_cast
  have ht0 : (0 : ℝ) ≤ t * Real.sqrt t := by positivity
  nlinarith

/-- From success `≥ 2/3` on every strict input, `n/2 ≤ c t^{3/2}` gives `n^{2/3}/k ≤ t`. -/
theorem le_of_two_thirds {n t c k : ℝ} (hn : 30 ≤ n) (ht : 0 ≤ t) (hk : 0 < k)
    (hck : 4 * c ^ 2 ≤ k ^ 3)
    (h : Real.sqrt (2 / 3) ≤ (8 + c * t * Real.sqrt t) / n) :
    n ^ ((2 : ℝ) / 3) / k ≤ t := by
  have hn0 : 0 < n := by linarith
  have h08 : (0.8 : ℝ) ≤ Real.sqrt (2 / 3) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1 : n / 2 ≤ c * (t * Real.sqrt t) := by
    rw [le_div_iff₀ hn0] at h
    nlinarith
  -- `(t √t)² = t³`
  have h2 : (n / 2) ^ 2 ≤ c ^ 2 * t ^ 3 := by
    have hsq : (t * Real.sqrt t) ^ 2 = t ^ 3 := by
      rw [mul_pow, Real.sq_sqrt ht]; ring
    calc (n / 2) ^ 2 ≤ (c * (t * Real.sqrt t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = c ^ 2 * t ^ 3 := by rw [mul_pow, hsq]
  have hpow : (n ^ ((2 : ℝ) / 3) / k) ^ 3 = n ^ 2 / k ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast (n ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hn0.le]
    norm_num
  have h3 : (n ^ ((2 : ℝ) / 3) / k) ^ 3 ≤ t ^ 3 := by
    rw [hpow, div_le_iff₀ (by positivity)]
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hck ht3
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) ht h3

/-- **Theorem 6.10**, phase oracle, constant success: for `n ≥ 30` and `q ≥ n²`, an algorithm
that finds the pair with probability at least `2/3` on every input with exactly one pair of
equal elements makes at least `n^{2/3}/6` phase queries. -/
theorem theorem_6_10_zq_two_thirds (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ zqSuccessProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 6 ≤ t := by
  have hn2 : 2 ≤ n := by omega
  have hpos := card_uniqueCollision_pos (q := q) hn2 hq
  have havg : 2 / 3 ≤ (∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
      zqSuccessProbOn A t id (IsKEqual 2) x)
      / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    calc 2 / 3 * ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ)
        = ∑ _x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)), (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx => hA x (Finset.mem_filter.mp hx).2
  have h := (Real.sqrt_le_sqrt havg).trans (theorem_6_10_zq hn2 hq A t)
  exact le_of_two_thirds (by exact_mod_cast hn) (Nat.cast_nonneg t) (by norm_num)
    (by norm_num) h

/-- **Theorem 6.10**, value oracle, constant success: at least `n^{2/3}/12` value queries. -/
theorem theorem_6_10_std_two_thirds (hn : 30 ≤ n) (hq : n ^ 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Fin n) (ZMod q) (Finset (Fin n)) W) (t : ℕ)
    (hA : ∀ x : Fin n → ZMod q, IsUniqueCollision x →
      2 / 3 ≤ successProbOn A t id (IsKEqual 2) x) :
    (n : ℝ) ^ ((2 : ℝ) / 3) / 12 ≤ t := by
  have hn2 : 2 ≤ n := by omega
  have hpos := card_uniqueCollision_pos (q := q) hn2 hq
  have havg : 2 / 3 ≤ (∑ x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)),
      successProbOn A t id (IsKEqual 2) x)
      / ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    calc 2 / 3 * ((univ.filter (IsUniqueCollision (n := n) (q := q))).card : ℝ)
        = ∑ _x ∈ univ.filter (IsUniqueCollision (n := n) (q := q)), (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx => hA x (Finset.mem_filter.mp hx).2
  have h := (Real.sqrt_le_sqrt havg).trans (theorem_6_10_std hn2 hq A t)
  exact le_of_two_thirds (by exact_mod_cast hn) (Nat.cast_nonneg t) (by norm_num)
    (by norm_num) h

end QuantumQueryProblems.KDistinctness.Lower
