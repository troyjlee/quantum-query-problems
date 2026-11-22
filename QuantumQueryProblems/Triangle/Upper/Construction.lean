import QuantumQueryProblems.Triangle.Upper.Candidates

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The triangle certificate: blocks, witnesses and paths

CLM, Theorem 5.1 and Appendix A. The certificate for `triDetect n` is a block arc system
(`BlockSys`) with sample size `s`, outer subset size `a` and inner subset size `b`. Write
`K = C(n, s)`, `P_o = C(n − 2, a − 2)`, `P_i = C(a − 2, b − 2)` (`kS`, `pO`, `pI`) and `E(X, A)`
for the pairs between `X` and `A` (`crossEdges`). The flow first averages over the `s`-subsets
`X` (conductances `× 1/K`), then takes the OR of two branches.

* **A triangle meeting `X`** (`Blk.tri X z u v`, `z ∈ X`): load the three pairs `zu, zv, uv`, with
  conductance `3/K`.
* **The residual branch.** An outer subset stage selects an `a`-subset `A` of the vertices,
  loading `E(X, A)`: setup `E(X, A₀)` for an `(a − 2)`-subset `A₀` (`Blk.oSetup`, conductance
  `as · 4/(K P_o)`), then `E(X, {v})` for each of two added vertices (`Blk.oAdd1`, `Blk.oAdd2`,
  conductance `s · 4/(K P_o)`). Its continuation is an OR over `w` of an inner subset stage
  selecting a `b`-subset `B ⊆ A` and loading `E({w}, B)` (`Blk.iSetup`, `Blk.iAdd1`, `Blk.iAdd2`,
  conductances `b · 16/(K P_o P_i)` and `16/(K P_o P_i)`), whose continuation is an OR over the
  candidates `e ∈ Δ(X, B, w)` querying `e` (`Blk.fin`, conductance `16/(K P_o P_i)` on the
  candidates read off the record, `0` elsewhere).

Each block's incoming set is everything its path has loaded before it, the outer record included
while the inner stage runs. Blocks are shared by all inputs: an addition block names the vertex
it adds and a final block names the pair it queries, but no block records which pair a witness
marked or the order in which a subset was reached (subsets and records are sets), so paths of
different positive inputs, and different paths of one input, meet in the same blocks.

A positive input chooses for each `X` a witness (`triWit`): a triangle `zuv` with `z ∈ X` if one
exists, and otherwise any triangle `uvw`, whose edge `uv` is then a residual candidate for `w`.
Its paths (`triPath`, indexed by `(X, A₀, B₀)`) are the single triangle block in the first case,
and in the second the seven blocks
`oSetup X A₀, oAdd1 X A₀ u, oAdd2 X A₁ v, iSetup X A w B₀, iAdd1 X A w B₀ u, iAdd2 X A w B₁ v,
fin X A w B uv` with `A₁ = A₀ ∪ {u}`, `A = A₁ ∪ {v}`, `B₁ = B₀ ∪ {u}`, `B = B₁ ∪ {v}`, for every
`(a − 2)`-subset `A₀` avoiding `u, v` and every `(b − 2)`-subset `B₀ ⊆ A₀`, with weights `1/K` and
`1/(K P_o P_i)` (`triMu`).

Main results: `sum_triMu` (total weight one), `triPath_nodup`, `triPath_telescope` (each path of
nonzero weight telescopes to one against every negative input), `condOf_pos_of_triMass`
(positive conductance wherever the mass is not zero).
-/

namespace QuantumQueryProblems.Triangle.Upper

open QuantumQueryComplexity Finset Lower

variable {n : ℕ}

/-! ## Sizes and normalizations -/

/-- **The sizes** of the construction: `1 ≤ s ≤ n`, `2 ≤ b`, `2b ≤ a` and `2a ≤ n`. -/
structure Sizes (n s a b : ℕ) : Prop where
  one_le_s : 1 ≤ s
  s_le_n : s ≤ n
  two_le_b : 2 ≤ b
  two_b_le_a : 2 * b ≤ a
  two_a_le_n : 2 * a ≤ n

/-- The number of samples, `K = C(n, s)`. -/
noncomputable def kS (n s : ℕ) : ℝ := (n.choose s : ℝ)

/-- The number of outer starting sets for two marked vertices, `P_o = C(n − 2, a − 2)`. -/
noncomputable def pO (n a : ℕ) : ℝ := ((n - 2).choose (a - 2) : ℝ)

/-- The number of inner starting sets for two marked vertices, `P_i = C(a − 2, b − 2)`. -/
noncomputable def pI (a b : ℕ) : ℝ := ((a - 2).choose (b - 2) : ℝ)

theorem kS_pos {n s : ℕ} (h : s ≤ n) : 0 < kS n s := by
  unfold kS
  exact_mod_cast Nat.choose_pos h

theorem pO_pos {n s a b : ℕ} (h : Sizes n s a b) : 0 < pO n a := by
  have := h.two_a_le_n
  unfold pO
  exact_mod_cast Nat.choose_pos (by omega)

theorem pI_pos {n s a b : ℕ} (h : Sizes n s a b) : 0 < pI a b := by
  have := h.two_b_le_a
  unfold pI
  exact_mod_cast Nat.choose_pos (by omega)

/-! ## Blocks -/

-- The derived `Fintype` instance goes through a nested sum of dependent pairs.
set_option synthInstance.maxSize 1024 in
/-- **The blocks** of the triangle certificate. -/
inductive Blk (n : ℕ)
  /-- A triangle meeting the sample: `z ∈ X`, loading `zu, zv, uv`. -/
  | tri (X : Finset (Fin n)) (z u v : Fin n)
  /-- Outer setup: load `E(X, A₀)`. -/
  | oSetup (X A₀ : Finset (Fin n))
  /-- Outer first addition: after `E(X, A₀)`, load `E(X, {v})`. -/
  | oAdd1 (X A₀ : Finset (Fin n)) (v : Fin n)
  /-- Outer second addition: after `E(X, A₁)`, load `E(X, {v})`. -/
  | oAdd2 (X A₁ : Finset (Fin n)) (v : Fin n)
  /-- Inner setup: after `E(X, A)`, load `E({w}, B₀)`. -/
  | iSetup (X A : Finset (Fin n)) (w : Fin n) (B₀ : Finset (Fin n))
  /-- Inner first addition: after `E(X, A) ∪ E({w}, B₀)`, load `E({w}, {u})`. -/
  | iAdd1 (X A : Finset (Fin n)) (w : Fin n) (B₀ : Finset (Fin n)) (u : Fin n)
  /-- Inner second addition: after `E(X, A) ∪ E({w}, B₁)`, load `E({w}, {v})`. -/
  | iAdd2 (X A : Finset (Fin n)) (w : Fin n) (B₁ : Finset (Fin n)) (v : Fin n)
  /-- The final query: after `E(X, A) ∪ E({w}, B)`, load the pair `e`. -/
  | fin (X A : Finset (Fin n)) (w : Fin n) (B : Finset (Fin n)) (e : Sym2 (Fin n))
  deriving DecidableEq, Fintype

namespace Blk

/-- The positions loaded before a block. -/
def inn : Blk n → Finset (Sym2 (Fin n))
  | tri .. => ∅
  | oSetup .. => ∅
  | oAdd1 X A₀ _ => crossEdges X A₀
  | oAdd2 X A₁ _ => crossEdges X A₁
  | iSetup X A _ _ => crossEdges X A
  | iAdd1 X A w B₀ _ => crossEdges X A ∪ crossEdges {w} B₀
  | iAdd2 X A w B₁ _ => crossEdges X A ∪ crossEdges {w} B₁
  | fin X A w B _ => crossEdges X A ∪ crossEdges {w} B

/-- The positions a block loads. Every one is a pair of distinct vertices (`load_not_isDiag`):
the triangle and final blocks drop diagonal pairs, and `crossEdges` has none. -/
def load : Blk n → Finset (Sym2 (Fin n))
  | tri _ z u v => ({s(z, u), s(z, v), s(u, v)} : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag
  | oSetup X A₀ => crossEdges X A₀
  | oAdd1 X _ v => crossEdges X {v}
  | oAdd2 X _ v => crossEdges X {v}
  | iSetup _ _ w B₀ => crossEdges {w} B₀
  | iAdd1 _ _ w _ u => crossEdges {w} {u}
  | iAdd2 _ _ w _ v => crossEdges {w} {v}
  | fin _ _ _ _ e => ({e} : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag

/-- **The conductances**, read from the record `r` on the incoming set. Blocks whose public data
has the wrong sizes get `0`; the final block is active exactly on the residual candidates read off
the record. -/
noncomputable def cond (s a b : ℕ) : Blk n → (Sym2 (Fin n) → Option Bool) → ℝ
  | tri X z _ _, _ => if #X = s ∧ z ∈ X then 3 / kS n s else 0
  | oSetup X A₀, _ =>
      if #X = s ∧ #A₀ = a - 2 then (a : ℝ) * s * 4 / (kS n s * pO n a) else 0
  | oAdd1 X A₀ v, _ =>
      if #X = s ∧ #A₀ = a - 2 ∧ v ∉ A₀ then (s : ℝ) * 4 / (kS n s * pO n a) else 0
  | oAdd2 X A₁ v, _ =>
      if #X = s ∧ #A₁ = a - 1 ∧ v ∉ A₁ then (s : ℝ) * 4 / (kS n s * pO n a) else 0
  | iSetup X A _ B₀, _ =>
      if #X = s ∧ #A = a ∧ B₀ ⊆ A ∧ #B₀ = b - 2 then
        (b : ℝ) * 16 / (kS n s * pO n a * pI a b) else 0
  | iAdd1 X A _ B₀ u, _ =>
      if #X = s ∧ #A = a ∧ B₀ ⊆ A ∧ #B₀ = b - 2 ∧ u ∈ A \ B₀ then
        16 / (kS n s * pO n a * pI a b) else 0
  | iAdd2 X A _ B₁ v, _ =>
      if #X = s ∧ #A = a ∧ B₁ ⊆ A ∧ #B₁ = b - 1 ∧ v ∈ A \ B₁ then
        16 / (kS n s * pO n a * pI a b) else 0
  | fin X A w B e, r =>
      if #X = s ∧ #A = a ∧ B ⊆ A ∧ #B = b ∧ e ∈ candPairs (graphOf (fillRec r)) X B w then
        16 / (kS n s * pO n a * pI a b) else 0

/-- **No block loads a diagonal pair**: every physical query of the certificate is a pair of
distinct vertices, so the certificate does not depend on the diagonal bits of the input. -/
theorem load_not_isDiag (blk : Blk n) {e : Sym2 (Fin n)} (he : e ∈ blk.load) : ¬ e.IsDiag := by
  cases blk with
  | tri _ _ _ _ => exact (Finset.mem_filter.mp he).2
  | fin _ _ _ _ _ => exact (Finset.mem_filter.mp he).2
  | _ => exact not_isDiag_of_mem_crossEdges he

end Blk

/-- **The block system of the triangle certificate.** -/
noncomputable def triSys (n s a b : ℕ) : BlockSys (Sym2 (Fin n)) Bool (Blk n) where
  inn := Blk.inn
  load := Blk.load
  cond := Blk.cond s a b

theorem triSys_cond_nonneg (n s a b : ℕ) (blk : Blk n) (r : Sym2 (Fin n) → Option Bool) :
    0 ≤ (triSys n s a b).cond blk r := by
  cases blk <;> simp only [triSys, Blk.cond, kS, pO, pI] <;> split_ifs <;> positivity

/-- The blocks as a nested sum of products, one summand per constructor. -/
private abbrev BlkCode (n : ℕ) : Type :=
  (Finset (Fin n) × Fin n × Fin n × Fin n) ⊕
  (Finset (Fin n) × Finset (Fin n)) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n × Finset (Fin n)) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n × Finset (Fin n) × Fin n) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n × Finset (Fin n) × Fin n) ⊕
  (Finset (Fin n) × Finset (Fin n) × Fin n × Finset (Fin n) × Sym2 (Fin n))

/-- Decoding a nested sum into a block. -/
private def blkDecode : BlkCode n → Blk n
  | .inl (X, z, u, v) => .tri X z u v
  | .inr (.inl (X, A₀)) => .oSetup X A₀
  | .inr (.inr (.inl (X, A₀, v))) => .oAdd1 X A₀ v
  | .inr (.inr (.inr (.inl (X, A₁, v)))) => .oAdd2 X A₁ v
  | .inr (.inr (.inr (.inr (.inl (X, A, w, B₀))))) => .iSetup X A w B₀
  | .inr (.inr (.inr (.inr (.inr (.inl (X, A, w, B₀, u)))))) => .iAdd1 X A w B₀ u
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (X, A, w, B₁, v))))))) => .iAdd2 X A w B₁ v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (X, A, w, B, e))))))) => .fin X A w B e

/-- Encoding a block as a nested sum. -/
private def blkEncode : Blk n → BlkCode n
  | .tri X z u v => .inl (X, z, u, v)
  | .oSetup X A₀ => .inr (.inl (X, A₀))
  | .oAdd1 X A₀ v => .inr (.inr (.inl (X, A₀, v)))
  | .oAdd2 X A₁ v => .inr (.inr (.inr (.inl (X, A₁, v))))
  | .iSetup X A w B₀ => .inr (.inr (.inr (.inr (.inl (X, A, w, B₀)))))
  | .iAdd1 X A w B₀ u => .inr (.inr (.inr (.inr (.inr (.inl (X, A, w, B₀, u))))))
  | .iAdd2 X A w B₁ v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (X, A, w, B₁, v)))))))
  | .fin X A w B e => .inr (.inr (.inr (.inr (.inr (.inr (.inr (X, A, w, B, e)))))))

/-- The blocks are the nested sum of products. -/
private def blkEquiv : BlkCode n ≃ Blk n where
  toFun := blkDecode
  invFun := blkEncode
  left_inv c := by
    rcases c with c | c | c | c | c | c | c | c <;> rfl
  right_inv blk := by
    cases blk <;> rfl

/-- **Splitting a sum over the blocks** by kind. -/
theorem sum_blk (F : Blk n → ℝ) :
    ∑ blk, F blk =
      ∑ X : Finset (Fin n), ∑ z, ∑ u, ∑ v, F (.tri X z u v)
      + ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n), F (.oSetup X A₀)
      + ∑ X : Finset (Fin n), ∑ A₀ : Finset (Fin n), ∑ v, F (.oAdd1 X A₀ v)
      + ∑ X : Finset (Fin n), ∑ A₁ : Finset (Fin n), ∑ v, F (.oAdd2 X A₁ v)
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n),
          F (.iSetup X A w B₀)
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₀ : Finset (Fin n), ∑ u,
          F (.iAdd1 X A w B₀ u)
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B₁ : Finset (Fin n), ∑ v,
          F (.iAdd2 X A w B₁ v)
      + ∑ X : Finset (Fin n), ∑ A : Finset (Fin n), ∑ w, ∑ B : Finset (Fin n), ∑ e,
          F (.fin X A w B e) := by
  rw [← Fintype.sum_equiv blkEquiv (fun c => F (blkEquiv c)) F fun _ => rfl]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, blkEquiv, Equiv.coe_fn_mk, blkDecode,
    add_assoc]

/-! ## Witnesses -/

/-- **A witness** for a positive input and a sample: a triangle meeting the sample, or a residual
triangle. -/
inductive TriWit (n : ℕ)
  /-- A triangle `zuv` with `z` in the sample. -/
  | meet (z u v : Fin n)
  /-- A triangle `uvw` when no triangle meets the sample; `uv` is the candidate edge. -/
  | res (u v w : Fin n)

/-- What a witness must satisfy for the graph `G` and the sample `X`. -/
def TriWit.OK (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : TriWit n → Prop
  | meet z u v => z ∈ X ∧ IsTri G z u v
  | res u v w => (∀ z ∈ X, ∀ u' v', ¬ IsTri G z u' v') ∧ IsTri G u v w

/-- **The chosen witness** of `x` for the sample `X` (`none` only when `x` has no triangle). -/
noncomputable def triWit (x : Sym2 (Fin n) → Bool) (X : Finset (Fin n)) : Option (TriWit n) := by
  classical exact if h : ∃ ω : TriWit n, ω.OK (graphOf x) X then some h.choose else none

theorem triWit_spec {x : Sym2 (Fin n) → Bool} (hx : triDetect n x = true)
    (X : Finset (Fin n)) : ∃ ω, triWit x X = some ω ∧ ω.OK (graphOf x) X := by
  classical
  have hex : ∃ ω : TriWit n, ω.OK (graphOf x) X := by
    obtain ⟨u, v, w, huvw⟩ := (triDetect_eq_true_iff x).1 hx
    by_cases hm : ∃ z ∈ X, ∃ u' v', IsTri (graphOf x) z u' v'
    · obtain ⟨z, hz, u', v', hz'⟩ := hm
      exact ⟨.meet z u' v', hz, hz'⟩
    · push Not at hm
      exact ⟨.res u v w, hm, huvw⟩
  refine ⟨hex.choose, ?_, hex.choose_spec⟩
  simp [triWit, hex]

/-! ## Paths and weights -/

/-- The index of a path: the sample `X`, the outer starting set `A₀` and the inner starting set
`B₀`. -/
abbrev PIdx (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

/-- **The path weights** of a positive input: `1/K` for the triangle path of a sample with a
meeting witness (indexed by `A₀ = B₀ = ∅`), and `1/(K P_o P_i)` for the residual path through an
`(a − 2)`-subset `A₀` avoiding the candidate edge `uv` and a `(b − 2)`-subset `B₀ ⊆ A₀`. -/
noncomputable def triMu (s a b : ℕ) (x : Sym2 (Fin n) → Bool) (p : PIdx n) : ℝ :=
  if #p.1 = s then
    match triWit x p.1 with
    | some (.meet _ _ _) => if p.2.1 = ∅ ∧ p.2.2 = ∅ then 1 / kS n s else 0
    | some (.res u v _) =>
        if p.2.1 ∈ (univ \ {u, v}).powersetCard (a - 2) ∧ p.2.2 ∈ p.2.1.powersetCard (b - 2)
        then 1 / (kS n s * pO n a * pI a b) else 0
    | none => 0
  else 0

/-- **The paths** of a positive input. -/
noncomputable def triPath (x : Sym2 (Fin n) → Bool) (p : PIdx n) : List (Blk n) :=
  match triWit x p.1 with
  | some (.meet z u v) => [.tri p.1 z u v]
  | some (.res u v w) =>
      [.oSetup p.1 p.2.1, .oAdd1 p.1 p.2.1 u, .oAdd2 p.1 (insert u p.2.1) v,
        .iSetup p.1 (insert v (insert u p.2.1)) w p.2.2,
        .iAdd1 p.1 (insert v (insert u p.2.1)) w p.2.2 u,
        .iAdd2 p.1 (insert v (insert u p.2.1)) w (insert u p.2.2) v,
        .fin p.1 (insert v (insert u p.2.1)) w (insert v (insert u p.2.2)) s(u, v)]
  | none => []

/-- **The masses** of a positive input on the blocks. -/
noncomputable def triMass (s a b : ℕ) (x : Sym2 (Fin n) → Bool) : Blk n → ℝ :=
  pathMass (triMu s a b x) (triPath x)

theorem triMu_nonneg (s a b : ℕ) (x : Sym2 (Fin n) → Bool) (p : PIdx n) :
    0 ≤ triMu s a b x p := by
  unfold triMu kS pO pI
  repeat' split
  all_goals positivity

/-- **The weights of a positive input add up to one.** -/
theorem sum_triMu {s a b : ℕ} (h : Sizes n s a b) {x : Sym2 (Fin n) → Bool}
    (hx : triDetect n x = true) : ∑ p, triMu s a b x p = 1 := by
  have hK := kS_pos h.s_le_n
  have hO := pO_pos h
  have hI := pI_pos h
  have inner : ∀ X : Finset (Fin n),
      ∑ A₀ : Finset (Fin n), ∑ B₀ : Finset (Fin n), triMu s a b x (X, A₀, B₀) =
        if #X = s then 1 / kS n s else 0 := by
    intro X
    by_cases hX : #X = s
    · obtain ⟨ω, hω, hok⟩ := triWit_spec hx X
      rcases ω with ⟨z, u, v⟩ | ⟨u, v, w⟩
      · simp [triMu, hX, hω, ite_and]
      · have huv : u ≠ v := hok.2.1.ne
        simp only [triMu, hX, hω, ite_true]
        have hrow : ∀ A₀ : Finset (Fin n),
            (∑ B₀ : Finset (Fin n), if A₀ ∈ powersetCard (a - 2) (univ \ {u, v}) ∧
              B₀ ∈ powersetCard (b - 2) A₀ then 1 / (kS n s * pO n a * pI a b) else 0) =
            if A₀ ∈ powersetCard (a - 2) (univ \ {u, v}) then
              pI a b * (1 / (kS n s * pO n a * pI a b)) else 0 := by
          intro A₀
          by_cases hA : A₀ ∈ powersetCard (a - 2) (univ \ {u, v})
          · have hcA : #A₀ = a - 2 := (mem_powersetCard.1 hA).2
            simp only [hA, true_and, ite_true]
            rw [Finset.sum_ite_mem_eq, sum_const, card_powersetCard, hcA, nsmul_eq_mul]
            rfl
          · simp [hA]
        rw [Finset.sum_congr rfl fun A₀ _ => hrow A₀, Finset.sum_ite_mem_eq, sum_const,
          card_powersetCard, card_univ_sdiff, card_pair huv, Fintype.card_fin, nsmul_eq_mul]
        change pO n a * _ = _
        field_simp
    · simp [triMu, hX]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, inner]
  have hfilt : (univ.filter fun X : Finset (Fin n) => #X = s) = powersetCard s univ := by
    ext X
    simp [mem_powersetCard]
  rw [← Finset.sum_filter, hfilt, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  change kS n s * _ = _
  field_simp

theorem triPath_nodup (x : Sym2 (Fin n) → Bool) (p : PIdx n) : (triPath x p).Nodup := by
  unfold triPath
  split <;> simp

/-- **Every path of nonzero weight telescopes to one** against every input without a triangle:
consecutive blocks start where the previous ones end, the first starts from nothing, and the last
has loaded the three pairs of the witness triangle. -/
theorem triPath_telescope {s a b : ℕ} {x y : Sym2 (Fin n) → Bool}
    (hx : triDetect n x = true) (hy : triDetect n y = false) {p : PIdx n}
    (hp : triMu s a b x p ≠ 0) :
    ((triPath x p).map fun blk =>
        agree ((triSys n s a b).inn blk) x y - agree ((triSys n s a b).out blk) x y).sum = 1 := by
  obtain ⟨X, A₀, B₀⟩ := p
  have hX : #X = s := by
    by_contra hX
    exact hp (by simp [triMu, hX])
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx X
  have h0 : agree (∅ : Finset (Sym2 (Fin n))) x y = 1 := by simp [agree]
  rcases ω with ⟨z, u, v⟩ | ⟨u, v, w⟩
  · obtain ⟨-, htri⟩ := hok
    have hzu : z ≠ u := htri.1.ne
    have huv : u ≠ v := htri.2.1.ne
    have hzv : z ≠ v := htri.2.2.ne
    have h1 : agree ((triSys n s a b).out (.tri X z u v)) x y = 0 :=
      agree_eq_zero_of_isTri htri hy
        (by simp [BlockSys.out, triSys, Blk.inn, Blk.load, Sym2.mk_isDiag_iff, hzu])
        (by simp [BlockSys.out, triSys, Blk.inn, Blk.load, Sym2.mk_isDiag_iff, huv])
        (by simp [BlockSys.out, triSys, Blk.inn, Blk.load, Sym2.mk_isDiag_iff, hzv])
    simp only [triPath, hω, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      BlockSys.out, triSys, Blk.inn, Blk.load] at h1 ⊢
    linarith
  · obtain ⟨-, htri⟩ := hok
    have hvw : v ≠ w := htri.2.1.ne
    have huw : u ≠ w := htri.2.2.ne
    have hB : ∀ e ∈ crossEdges {w} (insert v (insert u B₀)), e ∈ (triSys n s a b).out
        (.fin X (insert v (insert u A₀)) w (insert v (insert u B₀)) s(u, v)) :=
      fun e he => mem_union_left _ (mem_union_right _ he)
    have h7 : agree ((triSys n s a b).out
        (.fin X (insert v (insert u A₀)) w (insert v (insert u B₀)) s(u, v))) x y = 0 := by
      refine agree_eq_zero_of_isTri htri hy (mem_union_right _ (mem_filter.mpr
        ⟨mem_singleton_self _, by simpa [Sym2.mk_isDiag_iff] using htri.1.ne⟩)) ?_ ?_
      · rw [show s(v, w) = s(w, v) from Sym2.eq_swap]
        exact hB _ (mk_mem_crossEdges (mem_singleton_self w) (mem_insert_self v _) hvw.symm)
      · rw [show s(u, w) = s(w, u) from Sym2.eq_swap]
        exact hB _ (mk_mem_crossEdges (mem_singleton_self w)
          (mem_insert_of_mem (mem_insert_self u B₀)) huw.symm)
    simp only [triPath, hω, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      BlockSys.out, triSys, Blk.inn, Blk.load, crossEdges_insert, union_assoc,
      empty_union] at h7 ⊢
    linarith

/-- A conditional is positive when its condition holds and its value is positive. -/
private lemma pos_ite {p : Prop} [Decidable p] {c : ℝ} (hp : p) (hc : 0 < c) :
    0 < if p then c else 0 := by
  simpa [hp] using hc

/-- **The conductance is positive wherever the mass is not zero.** -/
theorem condOf_pos_of_triMass {s a b : ℕ} (h : Sizes n s a b) {x : Sym2 (Fin n) → Bool}
    (hx : triDetect n x = true) {blk : Blk n} (hm : triMass s a b x blk ≠ 0) :
    0 < (triSys n s a b).condOf blk x := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hmem : blk ∈ triPath x p := by
    by_contra hb
    exact hp (by simp [hb])
  have hμ : triMu s a b x p ≠ 0 := by
    intro h0
    exact hp (by simp [h0])
  obtain ⟨X, A₀, B₀⟩ := p
  have hX : #X = s := by
    by_contra hX
    exact hμ (by simp [triMu, hX])
  obtain ⟨ω, hω, hok⟩ := triWit_spec hx X
  have hK := kS_pos h.s_le_n
  have hO := pO_pos h
  have hI := pI_pos h
  have hKOI : 0 < kS n s * pO n a * pI a b := mul_pos (mul_pos hK hO) hI
  have hs : (0 : ℝ) < s := by exact_mod_cast h.one_le_s
  rcases ω with ⟨z, u, v⟩ | ⟨u, v, w⟩
  · obtain ⟨hz, -⟩ := hok
    simp only [triPath, hω, List.mem_singleton] at hmem
    subst hmem
    simp only [BlockSys.condOf, triSys, Blk.cond]
    exact pos_ite ⟨hX, hz⟩ (div_pos (by norm_num) hK)
  · obtain ⟨hXf, htri⟩ := hok
    have huv : u ≠ v := htri.1.ne
    have hsel : A₀ ∈ powersetCard (a - 2) (univ \ {u, v}) ∧ B₀ ∈ powersetCard (b - 2) A₀ := by
      by_contra hc
      exact hμ (by simp only [triMu, hX, hω, hc]; simp)
    obtain ⟨hA, hB⟩ := hsel
    rw [mem_powersetCard] at hA hB
    have huA : u ∉ A₀ := fun hu => by simpa using hA.1 hu
    have hvA : v ∉ A₀ := fun hv => by simpa using hA.1 hv
    have huB : u ∉ B₀ := fun hu => huA (hB.1 hu)
    have hvB : v ∉ B₀ := fun hv => hvA (hB.1 hv)
    have hvA1 : v ∉ insert u A₀ := by simp [huv.symm, hvA]
    have hvB1 : v ∉ insert u B₀ := by simp [huv.symm, hvB]
    have hab := h.two_b_le_a
    have hb2 := h.two_le_b
    have hA1 : #(insert u A₀) = a - 1 := by
      rw [card_insert_of_notMem huA, hA.2]
      omega
    have hA2 : #(insert v (insert u A₀)) = a := by
      rw [card_insert_of_notMem hvA1, hA1]
      omega
    have hB1 : #(insert u B₀) = b - 1 := by
      rw [card_insert_of_notMem huB, hB.2]
      omega
    have hB2 : #(insert v (insert u B₀)) = b := by
      rw [card_insert_of_notMem hvB1, hB1]
      omega
    have hBA : B₀ ⊆ insert v (insert u A₀) :=
      hB.1.trans ((subset_insert _ _).trans (subset_insert _ _))
    have huA2 : u ∈ insert v (insert u A₀) := mem_insert_of_mem (mem_insert_self u A₀)
    have hB1A : insert u B₀ ⊆ insert v (insert u A₀) := insert_subset_iff.2 ⟨huA2, hBA⟩
    have hB2A : insert v (insert u B₀) ⊆ insert v (insert u A₀) :=
      insert_subset_insert v (insert_subset_insert u hB.1)
    have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    simp only [triPath, hω, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA.2⟩ (div_pos (by positivity) (mul_pos hK hO))
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA.2, huA⟩ (div_pos (by positivity) (mul_pos hK hO))
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA1, hvA1⟩ (div_pos (by positivity) (mul_pos hK hO))
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA2, hBA, hB.2⟩ (div_pos (by positivity) hKOI)
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA2, hBA, hB.2, mem_sdiff.2 ⟨huA2, huB⟩⟩ (div_pos (by norm_num) hKOI)
    · simp only [BlockSys.condOf, triSys, Blk.cond]
      exact pos_ite ⟨hX, hA2, hB1A, hB1, mem_sdiff.2 ⟨mem_insert_self _ _, hvB1⟩⟩
        (div_pos (by norm_num) hKOI)
    · have hD : crossEdges X (insert v (insert u B₀)) ∪ crossEdges {w} (insert v (insert u B₀)) ⊆
          crossEdges X (insert v (insert u A₀)) ∪ crossEdges {w} (insert v (insert u B₀)) :=
        union_subset_union (crossEdges_mono hB2A) subset_rfl
      have hcand : s(u, v) ∈ candPairs (graphOf (fillRec (setMask x
          (crossEdges X (insert v (insert u A₀)) ∪ crossEdges {w} (insert v (insert u B₀))))))
          X (insert v (insert u B₀)) w := by
        rw [candPairs_fillRec x hD]
        exact mk_mem_candPairs_of_isTri hXf htri (mem_insert_of_mem (mem_insert_self u B₀))
          (mem_insert_self v _)
      simp only [BlockSys.condOf, triSys, Blk.cond, Blk.inn]
      exact pos_ite ⟨hX, hA2, hB2A, hB2, hcand⟩ (div_pos (by norm_num) hKOI)

end QuantumQueryProblems.Triangle.Upper
