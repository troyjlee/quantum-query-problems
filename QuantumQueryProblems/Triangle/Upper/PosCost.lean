import QuantumQueryProblems.Triangle.Upper.Construction

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The positive cost of the triangle certificate

CLM, Lemmas 3.7 and 4.1, positive side. Every positive input has
`∑_b |load b| m_b² / c_b ≤ 1` (`posCost_le_one`), by `posCost_le_of_budget` with the budgets
`τ = 1` on a triangle block, `1/4` on an outer block and `1/16` on an inner or final block; they
add up to one along each path (`1` for a triangle path, `3/4 + 4/16` for a residual path).

The budget inequality `|load b| · m_b ≤ τ_b · c_b` holds because a block of maximal length `d`
(`3`, `as`, `s`, `b` or `1`) has conductance `d` times its scale and its mass is at most that
scale divided by the stage factor: the paths through an outer block differ only in the inner
starting set `B₀` (at most `P_i` of them, of weight `1/(K P_o P_i)` each), and the paths through
an inner or final block are determined by it, since `A₀ = A \ {u, v}` and `B₀ = B \ {u, v}` for
the candidate edge `uv` of the sample's witness.
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

variable {n : ℕ}

/-- The budgets: `1` on a triangle block, `1/4` on an outer block, `1/16` on an inner or final
block. -/
private noncomputable def tau : Blk n → ℝ
  | .tri .. => 1
  | .oSetup .. => 1 / 4
  | .oAdd1 .. => 1 / 4
  | .oAdd2 .. => 1 / 4
  | .iSetup .. => 1 / 16
  | .iAdd1 .. => 1 / 16
  | .iAdd2 .. => 1 / 16
  | .fin .. => 1 / 16

private lemma tau_nonneg (blk : Blk n) : 0 ≤ tau blk := by
  cases blk <;> simp only [tau] <;> norm_num

/-- The sample of a block. -/
private def blkX : Blk n → Finset (Fin n)
  | .tri X .. => X
  | .oSetup X _ => X
  | .oAdd1 X .. => X
  | .oAdd2 X .. => X
  | .iSetup X .. => X
  | .iAdd1 X .. => X
  | .iAdd2 X .. => X
  | .fin X .. => X

private lemma blkX_of_mem {x : Sym2 (Fin n) → Bool} {p : PIdx n} {blk : Blk n}
    (h : blk ∈ triPath x p) : blkX blk = p.1 := by
  unfold triPath at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp at h

private lemma triPath_meet {x : Sym2 (Fin n) → Bool} {p : PIdx n} {z u v : Fin n}
    (hw : triWit x p.1 = some (.meet z u v)) : triPath x p = [.tri p.1 z u v] := by
  simp [triPath, hw]

private lemma triPath_res {x : Sym2 (Fin n) → Bool} {p : PIdx n} {u v w : Fin n}
    (hw : triWit x p.1 = some (.res u v w)) : triPath x p =
      [.oSetup p.1 p.2.1, .oAdd1 p.1 p.2.1 u, .oAdd2 p.1 (insert u p.2.1) v,
        .iSetup p.1 (insert v (insert u p.2.1)) w p.2.2,
        .iAdd1 p.1 (insert v (insert u p.2.1)) w p.2.2 u,
        .iAdd2 p.1 (insert v (insert u p.2.1)) w (insert u p.2.2) v,
        .fin p.1 (insert v (insert u p.2.1)) w (insert v (insert u p.2.2)) s(u, v)] := by
  simp [triPath, hw]

private lemma triMu_none {s a b : ℕ} {x : Sym2 (Fin n) → Bool} {p : PIdx n}
    (hw : triWit x p.1 = none) : triMu s a b x p = 0 := by
  simp [triMu, hw]

private lemma triMu_meet {s a b : ℕ} {x : Sym2 (Fin n) → Bool} {p : PIdx n} {z u v : Fin n}
    (hw : triWit x p.1 = some (.meet z u v)) (hμ : triMu s a b x p ≠ 0) :
    #p.1 = s ∧ p.2.1 = ∅ ∧ p.2.2 = ∅ ∧ triMu s a b x p = 1 / kS n s := by
  unfold triMu at hμ ⊢
  simp only [hw] at hμ ⊢
  split_ifs at hμ ⊢ with h1 h2
  · exact ⟨h1, h2.1, h2.2, rfl⟩
  · exact absurd rfl hμ
  · exact absurd rfl hμ

private lemma triMu_res {s a b : ℕ} {x : Sym2 (Fin n) → Bool} {p : PIdx n} {u v w : Fin n}
    (hw : triWit x p.1 = some (.res u v w)) (hμ : triMu s a b x p ≠ 0) :
    #p.1 = s ∧ p.2.1 ∈ (univ \ {u, v}).powersetCard (a - 2) ∧
      p.2.2 ∈ p.2.1.powersetCard (b - 2) ∧
      triMu s a b x p = 1 / (kS n s * pO n a * pI a b) := by
  unfold triMu at hμ ⊢
  simp only [hw] at hμ ⊢
  split_ifs at hμ ⊢ with h1 h2
  · exact ⟨h1, h2.1, h2.2, rfl⟩
  · exact absurd rfl hμ
  · exact absurd rfl hμ

/-- A mass is at most the number of candidate paths times a weight bound. -/
private lemma pathMass_le {P β : Type} [Fintype P] [DecidableEq P] [DecidableEq β] {μ : P → ℝ}
    {path : P → List β} {blk : β} (T : Finset P) {w : ℝ} (hw : 0 ≤ w)
    (hT : ∀ p, blk ∈ path p → μ p ≠ 0 → p ∈ T ∧ μ p ≤ w) :
    pathMass μ path blk ≤ #T * w := by
  unfold pathMass
  calc ∑ p, (if blk ∈ path p then μ p else 0)
      ≤ ∑ p, (if p ∈ T then w else 0) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : blk ∈ path p
        · by_cases hμ : μ p = 0
          · simp only [hp, hμ, ite_true]
            split_ifs <;> simp [hw]
          · obtain ⟨hpT, hle⟩ := hT p hp hμ
            simp [hp, hpT, hle]
        · simp only [hp, ite_false]
          split_ifs <;> simp [hw]
    _ = #T * w := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private lemma pathMass_nonneg {P β : Type} [Fintype P] [DecidableEq β] {μ : P → ℝ}
    (hμ : ∀ p, 0 ≤ μ p) (path : P → List β) (blk : β) : 0 ≤ pathMass μ path blk := by
  unfold pathMass
  exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hμ p]

/-- `A₀` is determined by `insert v (insert u A₀)` when it avoids `u` and `v`. -/
private lemma eq_of_insert_insert {u v : Fin n} {A A' : Finset (Fin n)} (hu : u ∉ A)
    (hv : v ∉ A) (hu' : u ∉ A') (hv' : v ∉ A')
    (h : insert v (insert u A) = insert v (insert u A')) : A = A' := by
  have key : ∀ C : Finset (Fin n), u ∉ C → v ∉ C → insert v (insert u C) \ {u, v} = C := by
    intro C hu hv
    ext c
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd (Or.inr h1) h2
      · exact absurd (Or.inl h1) h2
      · exact h1
    · intro hc
      refine ⟨Or.inr (Or.inr hc), ?_⟩
      rintro (rfl | rfl)
      · exact hu hc
      · exact hv hc
  rw [← key A hu hv, ← key A' hu' hv', h]

/-- A residual path avoids the marked vertices `u, v` in both starting sets. -/
private lemma not_mem_of_res {u v : Fin n} {a b : ℕ} {A B : Finset (Fin n)}
    (hA : A ∈ (univ \ {u, v}).powersetCard (a - 2)) (hB : B ∈ A.powersetCard (b - 2)) :
    u ∉ A ∧ v ∉ A ∧ u ∉ B ∧ v ∉ B := by
  have hA' := (mem_powersetCard.1 hA).1
  have hB' := (mem_powersetCard.1 hB).1
  have hu : u ∉ A := fun h => by simpa using hA' h
  have hv : v ∉ A := fun h => by simpa using hA' h
  exact ⟨hu, hv, fun h => hu (hB' h), fun h => hv (hB' h)⟩

/-- **The positive cost is at most one.** -/
theorem posCost_le_one {s a b : ℕ} (h : Sizes n s a b) {x : Sym2 (Fin n) → Bool}
    (hx : triDetect n x = true) :
    ∑ blk, (#((triSys n s a b).load blk) : ℝ) * triMass s a b x blk ^ 2
        / (triSys n s a b).condOf blk x ≤ 1 := by
  have hK := kS_pos h.s_le_n
  have hPo := pO_pos h
  have hPi := pI_pos h
  have hμ0 := triMu_nonneg s a b x
  have hbudget : ∀ p, triMu s a b x p ≠ 0 → ((triPath x p).map tau).sum ≤ 1 := by
    intro p _
    rcases hw : triWit x p.1 with _ | ⟨z, u, v⟩ | ⟨u, v, w⟩
    · simp [triPath, hw]
    · simp [triPath_meet hw, tau]
    · simp only [triPath_res hw, tau, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      norm_num
  have hτ : ∀ blk, (#((triSys n s a b).load blk) : ℝ) *
      pathMass (triMu s a b x) (triPath x) blk ≤ tau blk * (triSys n s a b).condOf blk x := by
    intro blk
    by_cases hm : pathMass (triMu s a b x) (triPath x) blk = 0
    · rw [hm, mul_zero]
      exact mul_nonneg (tau_nonneg blk) (triSys_cond_nonneg n s a b blk _)
    have hpos : 0 < (triSys n s a b).condOf blk x := condOf_pos_of_triMass h hx hm
    have hm0 := pathMass_nonneg hμ0 (triPath x) blk
    obtain ⟨p0, -, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hmem : blk ∈ triPath x p0 := by
      by_contra hc
      simp [hc] at hp0
    have hμp0 : triMu s a b x p0 ≠ 0 := by
      intro hc
      simp [hc] at hp0
    rcases hw : triWit x p0.1 with _ | ⟨z, u, v⟩ | ⟨u, v, w⟩
    · exact absurd (triMu_none hw) hμp0
    · -- the triangle path
      obtain ⟨-, hA, hB, -⟩ := triMu_meet hw hμp0
      rw [triPath_meet hw, List.mem_singleton] at hmem
      subst hmem
      have hmle : pathMass (triMu s a b x) (triPath x) (.tri p0.1 z u v) ≤
          (#({p0} : Finset (PIdx n)) : ℝ) * (1 / kS n s) := by
        refine pathMass_le {p0} (by positivity) fun p hp hμp => ?_
        have h1 : p.1 = p0.1 := (blkX_of_mem hp).symm
        have hwp : triWit x p.1 = some (.meet z u v) := h1 ▸ hw
        obtain ⟨-, hA', hB', hval⟩ := triMu_meet hwp hμp
        refine ⟨?_, hval.le⟩
        rw [mem_singleton]
        exact Prod.ext h1 (Prod.ext (hA'.trans hA.symm) (hB'.trans hB.symm))
      rw [card_singleton, Nat.cast_one, one_mul] at hmle
      have hc : (triSys n s a b).condOf (.tri p0.1 z u v) x = 3 / kS n s := by
        have := hpos
        simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
        split_ifs at this ⊢ with hh
        · rfl
        · exact absurd this (lt_irrefl 0)
      have hL : (#((triSys n s a b).load (.tri p0.1 z u v)) : ℝ) ≤ 3 := by
        simp only [triSys, Blk.load]
        exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_le_three
      rw [hc]
      simp only [tau]
      calc _ ≤ (3 : ℝ) * (1 / kS n s) := mul_le_mul hL hmle hm0 (by norm_num)
        _ = 1 * (3 / kS n s) := by ring
    · -- a residual path
      obtain ⟨hX, hA, hB, -⟩ := triMu_res hw hμp0
      have hAs := (mem_powersetCard.1 hA).2
      have hBs := (mem_powersetCard.1 hB).2
      obtain ⟨hu0, hv0, hu0', hv0'⟩ := not_mem_of_res hA hB
      have hw0 : (0 : ℝ) ≤ 1 / (kS n s * pO n a * pI a b) := by positivity
      -- the paths of nonzero weight through `blk`
      have hrel : ∀ p, blk ∈ triPath x p → triMu s a b x p ≠ 0 →
          p.1 = p0.1 ∧ (u ∉ p.2.1 ∧ v ∉ p.2.1 ∧ u ∉ p.2.2 ∧ v ∉ p.2.2) ∧
          blk ∈ [Blk.oSetup p.1 p.2.1, .oAdd1 p.1 p.2.1 u, .oAdd2 p.1 (insert u p.2.1) v,
            .iSetup p.1 (insert v (insert u p.2.1)) w p.2.2,
            .iAdd1 p.1 (insert v (insert u p.2.1)) w p.2.2 u,
            .iAdd2 p.1 (insert v (insert u p.2.1)) w (insert u p.2.2) v,
            .fin p.1 (insert v (insert u p.2.1)) w (insert v (insert u p.2.2)) s(u, v)] := by
        intro p hp hμp
        have h1 : p.1 = p0.1 := (blkX_of_mem hp).symm.trans (blkX_of_mem hmem)
        have hwp : triWit x p.1 = some (.res u v w) := h1 ▸ hw
        obtain ⟨-, hA', hB', -⟩ := triMu_res hwp hμp
        exact ⟨h1, not_mem_of_res hA' hB', triPath_res hwp ▸ hp⟩
      -- an outer block: the paths through it differ only in `B₀`
      have hOuter : ∀ blk', (∀ p, blk' ∈ triPath x p → triMu s a b x p ≠ 0 →
          p.1 = p0.1 ∧ p.2.1 = p0.2.1) →
          pathMass (triMu s a b x) (triPath x) blk' ≤ 1 / (kS n s * pO n a) := by
        intro blk' hU
        have hle := pathMass_le (μ := triMu s a b x) (path := triPath x) (blk := blk')
          (({p0.1} : Finset (Finset (Fin n))) ×ˢ ({p0.2.1} : Finset (Finset (Fin n))) ×ˢ
            p0.2.1.powersetCard (b - 2)) hw0 fun p hp hμp => by
          obtain ⟨h1, h2⟩ := hU p hp hμp
          have hwp : triWit x p.1 = some (.res u v w) := h1 ▸ hw
          obtain ⟨-, -, hB', hval⟩ := triMu_res hwp hμp
          refine ⟨?_, hval.le⟩
          simp only [mem_product, mem_singleton]
          exact ⟨h1, h2, h2 ▸ hB'⟩
        have hcard : (#(({p0.1} : Finset (Finset (Fin n))) ×ˢ ({p0.2.1} : Finset (Finset (Fin n)))
            ×ˢ p0.2.1.powersetCard (b - 2)) : ℝ) = pI a b := by
          simp [card_powersetCard, hAs, pI]
        rw [hcard] at hle
        calc _ ≤ _ := hle
          _ = 1 / (kS n s * pO n a) := by field_simp
      -- an inner or final block: the path through it is unique
      have hInner : ∀ blk', (∀ p, blk' ∈ triPath x p → triMu s a b x p ≠ 0 → p = p0) →
          pathMass (triMu s a b x) (triPath x) blk' ≤ 1 / (kS n s * pO n a * pI a b) := by
        intro blk' hU
        have hle := pathMass_le (μ := triMu s a b x) (path := triPath x) (blk := blk')
          {p0} hw0 fun p hp hμp => by
          obtain rfl := hU p hp hμp
          exact ⟨mem_singleton_self _, (triMu_res hw hμp).2.2.2.le⟩
        simpa using hle
      rw [triPath_res hw] at hmem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `oSetup`
        have hmle := hOuter _ fun p hp hμp => by
          obtain ⟨h1, -, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, Blk.oSetup.injEq, reduceCtorEq, List.not_mem_nil, or_self,
            or_false] at hp'
          exact ⟨h1, hp'.2.symm⟩
        have hc : (triSys n s a b).condOf
            (.oSetup p0.1 p0.2.1) x = (a : ℝ) * s * 4 / (kS n s * pO n a) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load (.oSetup p0.1 p0.2.1)) : ℝ) ≤ a * s := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le p0.1 p0.2.1
          rw [hX, hAs] at h2
          have h3 : s * (a - 2) ≤ a * s := by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          exact_mod_cast h2.trans h3
        rw [hc]
        simp only [tau]
        calc _ ≤ ((a : ℝ) * s) * (1 / (kS n s * pO n a)) :=
              mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 4 * ((a : ℝ) * s * 4 / (kS n s * pO n a)) := by ring
      · -- `oAdd1`
        have hmle := hOuter _ fun p hp hμp => by
          obtain ⟨h1, -, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.oAdd1.injEq, and_true, List.not_mem_nil,
            or_self, or_false, false_or] at hp'
          exact ⟨h1, hp'.2.symm⟩
        have hc : (triSys n s a b).condOf
            (.oAdd1 p0.1 p0.2.1 u) x = (s : ℝ) * 4 / (kS n s * pO n a) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load (.oAdd1 p0.1 p0.2.1 u)) : ℝ) ≤ s := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le p0.1 {u}
          rw [hX, card_singleton, mul_one] at h2
          exact_mod_cast h2
        rw [hc]
        simp only [tau]
        calc _ ≤ (s : ℝ) * (1 / (kS n s * pO n a)) := mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 4 * ((s : ℝ) * 4 / (kS n s * pO n a)) := by ring
      · -- `oAdd2`
        have hmle := hOuter _ fun p hp hμp => by
          obtain ⟨h1, ⟨hu, -, -, -⟩, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.oAdd2.injEq, and_true, List.not_mem_nil,
            or_self, or_false, false_or] at hp'
          refine ⟨h1, ?_⟩
          rw [← erase_insert hu, ← hp'.2, erase_insert hu0]
        have hc : (triSys n s a b).condOf
            (.oAdd2 p0.1 (insert u p0.2.1) v) x = (s : ℝ) * 4 / (kS n s * pO n a) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load (.oAdd2 p0.1 (insert u p0.2.1) v)) : ℝ) ≤ s := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le p0.1 {v}
          rw [hX, card_singleton, mul_one] at h2
          exact_mod_cast h2
        rw [hc]
        simp only [tau]
        calc _ ≤ (s : ℝ) * (1 / (kS n s * pO n a)) := mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 4 * ((s : ℝ) * 4 / (kS n s * pO n a)) := by ring
      · -- `iSetup`
        have hmle := hInner _ fun p hp hμp => by
          obtain ⟨h1, ⟨hu, hv, -, -⟩, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.iSetup.injEq, true_and, List.not_mem_nil,
            or_self, or_false, false_or] at hp'
          exact Prod.ext h1 (Prod.ext (eq_of_insert_insert hu hv hu0 hv0 hp'.2.1.symm)
            hp'.2.2.symm)
        have hc : (triSys n s a b).condOf
            (.iSetup p0.1 (insert v (insert u p0.2.1)) w p0.2.2) x =
              (b : ℝ) * 16 / (kS n s * pO n a * pI a b) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load
            (.iSetup p0.1 (insert v (insert u p0.2.1)) w p0.2.2)) : ℝ) ≤ b := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le {w} p0.2.2
          rw [card_singleton, one_mul, hBs] at h2
          exact_mod_cast h2.trans (Nat.sub_le _ _)
        rw [hc]
        simp only [tau]
        calc _ ≤ (b : ℝ) * (1 / (kS n s * pO n a * pI a b)) :=
              mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 16 * ((b : ℝ) * 16 / (kS n s * pO n a * pI a b)) := by ring
      · -- `iAdd1`
        have hmle := hInner _ fun p hp hμp => by
          obtain ⟨h1, ⟨hu, hv, -, -⟩, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.iAdd1.injEq, and_true, true_and,
            List.not_mem_nil, or_self, or_false, false_or] at hp'
          exact Prod.ext h1 (Prod.ext (eq_of_insert_insert hu hv hu0 hv0 hp'.2.1.symm)
            hp'.2.2.symm)
        have hc : (triSys n s a b).condOf
            (.iAdd1 p0.1 (insert v (insert u p0.2.1)) w p0.2.2 u) x =
              16 / (kS n s * pO n a * pI a b) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load
            (.iAdd1 p0.1 (insert v (insert u p0.2.1)) w p0.2.2 u)) : ℝ) ≤ 1 := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le {w} {u}
          rw [card_singleton, card_singleton] at h2
          exact_mod_cast h2
        rw [hc]
        simp only [tau]
        calc _ ≤ (1 : ℝ) * (1 / (kS n s * pO n a * pI a b)) :=
              mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 16 * (16 / (kS n s * pO n a * pI a b)) := by ring
      · -- `iAdd2`
        have hmle := hInner _ fun p hp hμp => by
          obtain ⟨h1, ⟨hu, hv, hu', -⟩, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.iAdd2.injEq, and_true, true_and,
            List.not_mem_nil, or_self, or_false, false_or] at hp'
          refine Prod.ext h1 (Prod.ext (eq_of_insert_insert hu hv hu0 hv0 hp'.2.1.symm) ?_)
          rw [← erase_insert hu', ← hp'.2.2, erase_insert hu0']
        have hc : (triSys n s a b).condOf
            (.iAdd2 p0.1 (insert v (insert u p0.2.1)) w (insert u p0.2.2) v) x =
              16 / (kS n s * pO n a * pI a b) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load
            (.iAdd2 p0.1 (insert v (insert u p0.2.1)) w (insert u p0.2.2) v)) : ℝ) ≤ 1 := by
          simp only [triSys, Blk.load]
          have h2 := card_crossEdges_le {w} {v}
          rw [card_singleton, card_singleton] at h2
          exact_mod_cast h2
        rw [hc]
        simp only [tau]
        calc _ ≤ (1 : ℝ) * (1 / (kS n s * pO n a * pI a b)) :=
              mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 16 * (16 / (kS n s * pO n a * pI a b)) := by ring
      · -- `fin`
        have hmle := hInner _ fun p hp hμp => by
          obtain ⟨h1, ⟨hu, hv, hu', hv'⟩, hp'⟩ := hrel p hp hμp
          simp only [List.mem_cons, reduceCtorEq, Blk.fin.injEq, and_true, true_and,
            List.not_mem_nil, or_false, false_or] at hp'
          exact Prod.ext h1 (Prod.ext (eq_of_insert_insert hu hv hu0 hv0 hp'.2.1.symm)
            (eq_of_insert_insert hu' hv' hu0' hv0' hp'.2.2.symm))
        have hc : (triSys n s a b).condOf
            (.fin p0.1 (insert v (insert u p0.2.1)) w (insert v (insert u p0.2.2)) s(u, v)) x =
              16 / (kS n s * pO n a * pI a b) := by
          have := hpos
          simp only [BlockSys.condOf, triSys, Blk.cond] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd this (lt_irrefl 0)
        have hL : (#((triSys n s a b).load (.fin p0.1 (insert v (insert u p0.2.1)) w
            (insert v (insert u p0.2.2)) s(u, v))) : ℝ) ≤ 1 := by
          simp only [triSys, Blk.load]
          exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le
        rw [hc]
        simp only [tau]
        calc _ ≤ (1 : ℝ) * (1 / (kS n s * pO n a * pI a b)) :=
              mul_le_mul hL hmle hm0 (by positivity)
          _ = 1 / 16 * (16 / (kS n s * pO n a * pI a b)) := by ring
  have key := posCost_le_of_budget (triSys n s a b) (triMu s a b x) (triPath x)
    (triPath_nodup x) hμ0 x tau hτ (fun blk hm => condOf_pos_of_triMass h hx hm) hbudget
  rw [sum_triMu h hx] at key
  exact key

end QuantumQueryProblems.Triangle.Upper
