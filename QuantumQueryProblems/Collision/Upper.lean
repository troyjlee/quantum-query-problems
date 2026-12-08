import QuantumQueryProblems.Collision.Defs
import QuantumQueryComplexity.LearningGraph.BlockSys
import QuantumQueryComplexity.Quantum.UniformHasDual

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The collision upper bound

G. Brassard, P. Høyer and A. Tapp, *Quantum cryptanalysis of hash and claw-free functions*,
LATIN 1998, LNCS 1380, doi:10.1007/BFb0054319 (arXiv:quant-ph/9705002, *Quantum algorithm for the
collision problem*), Theorem 1: a collision of a two-to-one function is found after an expected
`O(n^{1/3})` queries. Here the decision version is proved, deciding whether the input is one-to-one
or two-to-one with error at most `1/3` and a worst-case query count. It is proved by a dual
adversary certificate, a block arc system of the library
(`QuantumQueryComplexity.LearningGraph.BlockSys`), not by BHT's algorithm (classical sampling
followed by Grover search). No hypothesis on the range is needed.

**The certificate** (`hasDualOn_upper`), for `1 ≤ k`, `2k ≤ n` and `n ≤ 8k³`, with
`K = C(n, k)` and `Z = n C(n - 2, k - 1)`:
* a *setup* block for each `S` with `|S| = k`: nothing loaded before, loads `S`, conductance
  `2k²/Z`;
* a *final* block for each `S` with `|S| = k` and `j ∉ S`: loads `j` after `S`, conductance
  `2/Z`.

A two-to-one input `x` uses the paths `[setup S, final S j]` for the pairs with `j ∉ S` and the
other preimage `j̄` of `x j` in `S`, each with weight `1/Z`: for each `j` these `S` are `j̄` and
`k - 1` positions outside `{j, j̄}`, so there are exactly `Z` pairs. Against an injective input
`y`, such a path telescopes to `1 - agree(S ∪ {j}) = 1`, since `y` cannot agree with `x` at both
`j` and `j̄`. A set `S` holds at most `k` other preimages, so the setup masses are at most `k/Z`;
with the budget `1/2` on every block the positive cost is at most `1` (`posCost_le_of_budget`).
The negative cost is at most `K (2k³ + 2n)/Z`, and `K/Z = (n - 1)/(k(n - k)) ≤ 2/k`, so it is at
most `36k²`. So the dual cost is at most `√(36k² · 1) = 6k`.

**The bound** (`qQuery_upper`): with `k` the largest integer with `k³ ≤ n`, the library's
extraction (`qQueryOn_third_le_of_hasDualOn_uniform`) gives at most
`8192 (1 + 6k) ≤ 57344 n^{1/3}` queries.
-/

namespace QuantumQueryProblems.Collision

open Finset QuantumQueryComplexity

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-! ### The certificate -/

/-- **The BHT block system** with setup conductance `a` and final conductance `c`: the setup block
`inl S` loads `S` from nothing, the final block `inr (S, j)` loads `j` after `S`. Only the blocks
with `|S| = k` (and `j ∉ S`) have nonzero conductance; the record is ignored. -/
private def bhtSys (k : ℕ) (a c : ℝ) : BlockSys ι σ (Finset ι ⊕ (Finset ι × ι)) where
  inn := Sum.elim (fun _ => ∅) Prod.fst
  load := Sum.elim id fun p => {p.2}
  cond b _ := Sum.elim (fun S => if #S = k then a else 0)
    (fun p => if #p.1 = k ∧ p.2 ∉ p.1 then c else 0) b

/-- **The pairs used by `x`**: `(S, j)` with `|S| = k`, `j ∉ S`, and another preimage of `x j`
in `S`. -/
private def UsedPair (k : ℕ) (x : ι → σ) (p : Finset ι × ι) : Prop :=
  #p.1 = k ∧ p.2 ∉ p.1 ∧ ∃ i ∈ p.1, x i = x p.2

private instance (k : ℕ) (x : ι → σ) : DecidablePred (UsedPair k x) := fun _ => by
  unfold UsedPair
  infer_instance

/-- The weights of `x`: `1/Z` on each used pair. -/
private noncomputable def bhtMu (k : ℕ) (Z : ℝ) (x : ι → σ) (p : Finset ι × ι) : ℝ :=
  if UsedPair k x p then 1 / Z else 0

/-- The path of the pair `(S, j)`: the setup block of `S`, then the final block `(S, j)`. -/
private def bhtPath (p : Finset ι × ι) : List (Finset ι ⊕ (Finset ι × ι)) :=
  [Sum.inl p.1, Sum.inr p]

private lemma bhtPath_nodup (p : Finset ι × ι) : (bhtPath p).Nodup := by
  simp [bhtPath]

private lemma usedPair_of_bhtMu_ne_zero {k : ℕ} {Z : ℝ} {x : ι → σ} {p : Finset ι × ι}
    (h : bhtMu k Z x p ≠ 0) : UsedPair k x p := by
  by_contra hp
  exact h (by simp [bhtMu, hp])

private lemma pathMass_inl (m : Finset ι × ι → ℝ) (S : Finset ι) :
    pathMass m bhtPath (Sum.inl S) = ∑ j, m (S, j) := by
  unfold pathMass bhtPath
  rw [Fintype.sum_prod_type]
  simp

private lemma pathMass_inr (m : Finset ι × ι → ℝ) (q : Finset ι × ι) :
    pathMass m bhtPath (Sum.inr q) = m q := by
  unfold pathMass bhtPath
  simp

/-- The other preimage of `x j`, for a two-to-one `x`. -/
private lemma exists_partner {x : ι → σ} (hx : IsTwoToOne x) (j : ι) :
    ∃ j', j' ≠ j ∧ ∀ i, x i = x j ↔ i = j ∨ i = j' := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (hx j)
  have hmem : ∀ i, x i = x j ↔ i = a ∨ i = b := fun i => by
    have := congrArg (i ∈ ·) he
    simpa using this
  rcases (hmem j).1 rfl with rfl | rfl
  · exact ⟨b, hab.symm, fun i => hmem i⟩
  · exact ⟨a, hab, fun i => (hmem i).trans or_comm⟩

/-- For a two-to-one `x` and a position `j`, the used pairs `(S, j)` number `C(n - 2, k - 1)`:
`S` is the other preimage of `x j` together with `k - 1` positions outside the pair. -/
private lemma card_usedPair_fst {k : ℕ} (hk : 1 ≤ k) {x : ι → σ} (hx : IsTwoToOne x) (j : ι) :
    #(univ.filter fun S => UsedPair k x (S, j)) = (Fintype.card ι - 2).choose (k - 1) := by
  obtain ⟨j', hj'j, hiff⟩ := exists_partner hx j
  have hA : #(univ \ {j, j'} : Finset ι) = Fintype.card ι - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hj'j.symm]
  rw [← hA, ← card_powersetCard]
  refine card_nbij' (fun S => S.erase j') (fun T => insert j' T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hcard, hjS, i, hiS, hi⟩ : UsedPair k x (S, j) := (mem_filter.1 (mem_coe.1 hS)).2
    have hj'S : j' ∈ S := by
      rcases (hiff i).1 hi with rfl | rfl
      · exact absurd hiS hjS
      · exact hiS
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun m hm => ?_, by rw [card_erase_of_mem hj'S, hcard]⟩
    simp only [mem_erase] at hm
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
    rintro (rfl | rfl)
    · exact hjS hm.2
    · exact hm.1 rfl
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    obtain ⟨hTA, hTc⟩ := hT
    have hj'T : j' ∉ T := fun h => by simpa using hTA h
    have hjT : j ∉ T := fun h => by simpa using hTA h
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold UsedPair
    refine ⟨by rw [card_insert_of_notMem hj'T, hTc]; omega, ?_, j', mem_insert_self _ _,
      (hiff j').2 (Or.inr rfl)⟩
    simp only [mem_insert, not_or]
    exact ⟨hj'j.symm, hjT⟩
  · intro S hS
    obtain ⟨-, hjS, i, hiS, hi⟩ : UsedPair k x (S, j) := (mem_filter.1 (mem_coe.1 hS)).2
    have hj'S : j' ∈ S := by
      rcases (hiff i).1 hi with rfl | rfl
      · exact absurd hiS hjS
      · exact hiS
    exact insert_erase hj'S
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    have hj'T : j' ∉ T := fun h => by simpa using hT.1 h
    exact erase_insert hj'T

/-- For a two-to-one `x`, a set `S` is in at most `k` used pairs: the position `j` is the other
preimage of a value taken on `S`. -/
private lemma card_usedPair_snd_le {k : ℕ} {x : ι → σ} (hx : IsTwoToOne x) (S : Finset ι) :
    #(univ.filter fun j => UsedPair k x (S, j)) ≤ k := by
  by_cases hS : #S = k
  · refine le_trans ?_ hS.le
    calc #(univ.filter fun j => UsedPair k x (S, j))
        ≤ #(S.biUnion fun i => (univ.filter fun j => x j = x i).erase i) := by
          refine card_le_card fun j hj => ?_
          obtain ⟨-, hjS, i, hiS, hi⟩ : UsedPair k x (S, j) := (mem_filter.1 hj).2
          simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
          exact ⟨i, hiS, fun h => hjS (h ▸ hiS), hi.symm⟩
      _ ≤ ∑ i ∈ S, #((univ.filter fun j => x j = x i).erase i) := card_biUnion_le
      _ = #S := by
          rw [card_eq_sum_ones S]
          refine sum_congr rfl fun i _ => ?_
          rw [card_erase_of_mem (by simp), hx i]
  · have h0 : (univ.filter fun j => UsedPair k x (S, j)) = ∅ := by
      ext j
      simp [UsedPair, hS]
    simp [h0]

/-- The weights of a two-to-one input add up to one. -/
private lemma sum_bhtMu {k : ℕ} (hk : 1 ≤ k) {x : ι → σ} (hx : IsTwoToOne x)
    (hZ : (Fintype.card ι : ℝ) * ((Fintype.card ι - 2).choose (k - 1) : ℕ) ≠ 0) :
    ∑ p, bhtMu k ((Fintype.card ι : ℝ) * ((Fintype.card ι - 2).choose (k - 1) : ℕ)) x p
      = 1 := by
  unfold bhtMu
  rw [Fintype.sum_prod_type_right]
  rw [sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, card_usedPair_fst hk hx j],
    sum_const, card_univ]
  simp only [nsmul_eq_mul]
  field_simp
  exact div_self hZ

/-- The setup mass of a two-to-one input on `S` is at most `k/Z`. -/
private lemma pathMass_inl_le {k : ℕ} {Z : ℝ} (hZ : 0 < Z) {x : ι → σ} (hx : IsTwoToOne x)
    (S : Finset ι) : pathMass (bhtMu k Z x) bhtPath (Sum.inl S) ≤ k / Z := by
  rw [pathMass_inl]
  unfold bhtMu
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  gcongr
  exact_mod_cast card_usedPair_snd_le hx S

/-- **The negative cost** of the BHT system: at most `C(n, k) (k a + n c)`. -/
private lemma negCost_bht (k : ℕ) {a c : ℝ} (hc : 0 ≤ c) (z : ι → σ) :
    ∑ b, (#((bhtSys (σ := σ) k a c).load b) : ℝ) * (bhtSys k a c).condOf b z
      ≤ (Fintype.card ι).choose k * (k * a + Fintype.card ι * c) := by
  have hK : #(univ.filter fun S : Finset ι => #S = k) = (Fintype.card ι).choose k := by
    rw [show (univ.filter fun S : Finset ι => #S = k) = powersetCard k univ by
      ext; simp, card_powersetCard, card_univ]
  rw [Fintype.sum_sum_type]
  simp only [bhtSys, BlockSys.condOf, Sum.elim_inl, Sum.elim_inr, id, card_singleton,
    Nat.cast_one, one_mul]
  have h1 : ∑ S : Finset ι, (#S : ℝ) * (if #S = k then a else 0)
      = (Fintype.card ι).choose k * (k * a) := by
    rw [sum_congr rfl fun S _ => (by split_ifs with h <;> simp [h] :
      (#S : ℝ) * (if #S = k then a else 0) = if #S = k then (k : ℝ) * a else 0),
      ← sum_filter, sum_const, hK, nsmul_eq_mul]
  have h2 : ∑ p : Finset ι × ι, (if #p.1 = k ∧ p.2 ∉ p.1 then c else 0)
      ≤ (Fintype.card ι).choose k * (Fintype.card ι * c) := by
    calc ∑ p : Finset ι × ι, (if #p.1 = k ∧ p.2 ∉ p.1 then c else 0)
        ≤ ∑ p : Finset ι × ι, (if #p.1 = k then c else 0) := by
          refine sum_le_sum fun p _ => ?_
          split_ifs <;> simp_all
      _ = (Fintype.card ι).choose k * (Fintype.card ι * c) := by
          rw [Fintype.sum_prod_type_right,
            sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, hK], sum_const, card_univ]
          simp only [nsmul_eq_mul]
          ring
  linarith

/-- `k (n - k) C(n, k) = n (n - 1) C(n - 2, k - 1)`. -/
private lemma choose_mul_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    n.choose k * k * (n - k) = n * (n - 1) * (n - 2).choose (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 2) * (m + 1).choose r = (m + 2).choose (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq (m + 1) r
  have h2 := Nat.choose_mul_succ_eq m r
  rw [show m + 2 - (r + 1) = m + 1 - r by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega, show r + 1 - 1 = r by omega]
  calc (m + 2).choose (r + 1) * (r + 1) * (m + 1 - r)
      = (m + 2) * ((m + 1).choose r * (m + 1 - r)) := by rw [← h1]; ring
    _ = (m + 2) * (m + 1) * m.choose r := by rw [← h2]; ring

/-- **The BHT certificate**: for `1 ≤ k`, `2k ≤ n` and `n ≤ 8k³`, collision has a dual adversary
solution of cost at most `6k`. -/
theorem hasDualOn_upper {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card ι)
    (h8 : Fintype.card ι ≤ 8 * k ^ 3) :
    HasDualOn (Subtype.val : Promise ι σ → ι → σ) collFun (6 * (k : ℝ)) := by
  set n := Fintype.card ι with hn_def
  have hC : 0 < (n - 2).choose (k - 1) := Nat.choose_pos (by omega)
  set Z : ℝ := (n : ℝ) * ((n - 2).choose (k - 1) : ℕ) with hZ_def
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hZ : 0 < Z := mul_pos hnr (by exact_mod_cast hC)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set S := bhtSys (ι := ι) (σ := σ) k (2 * (k : ℝ) ^ 2 / Z) (2 / Z) with hS_def
  have hcond : ∀ b r, 0 ≤ S.cond b r := by
    rintro (T | q) _ <;> simp only [hS_def, bhtSys, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> positivity
  -- The conductance is positive wherever a two-to-one input has mass.
  have hsupp : ∀ x : Promise ι σ, ∀ b, pathMass (bhtMu k Z x.1) bhtPath b ≠ 0 →
      0 < S.condOf b x.1 := by
    rintro x (T | q) hb
    · rw [pathMass_inl] at hb
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hb
      have hT := (usedPair_of_bhtMu_ne_zero hj).1
      simp only [hS_def, bhtSys, BlockSys.condOf, Sum.elim_inl, hT, ite_true]
      positivity
    · rw [pathMass_inr] at hb
      obtain ⟨hq1, hq2, -⟩ := usedPair_of_bhtMu_ne_zero hb
      simp only [hS_def, bhtSys, BlockSys.condOf, Sum.elim_inr, hq1, hq2, not_false_eq_true,
        and_self, ite_true]
      positivity
  have hμ : ∀ x : Promise ι σ, collFun x = true → ∑ p, bhtMu k Z x.1 p = 1 := fun x hx =>
    sum_bhtMu hk (by simpa [collFun] using hx) hZ.ne'
  have h := hasDualOn_of_paths S Subtype.val collFun (fun x => bhtMu k Z x.1) (fun _ => bhtPath)
    hcond (fun _ => bhtPath_nodup) hμ ?htel (fun x b _ => hsupp x b) (N := 36 * (k : ℝ) ^ 2)
    (Q := 1) (by positivity) one_pos ?hneg ?hpos
  · have hc : Real.sqrt (36 * (k : ℝ) ^ 2 * 1) = 6 * k := by
      rw [mul_one, show (36 : ℝ) * (k : ℝ) ^ 2 = (6 * k) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rwa [hc] at h
  case htel =>
    intro x y p _ hy hp
    have hyinj : Function.Injective y.1 := y.2.resolve_right (by simpa [collFun] using hy)
    obtain ⟨-, hjS, i, hiS, hi⟩ := usedPair_of_bhtMu_ne_zero hp
    have h0 : agree (∅ : Finset ι) x.1 y.1 = 1 := by simp [agree]
    have h1 : agree (p.1 ∪ {p.2}) x.1 y.1 = 0 := by
      refine ite_eq_right fun hall => ?_
      have hyi : y.1 i = y.1 p.2 := by
        rw [← hall i (mem_union_left _ hiS), ← hall p.2 (mem_union_right _ (mem_singleton_self _)),
          hi]
      exact hjS (hyinj hyi ▸ hiS)
    simp only [bhtPath, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BlockSys.out,
      hS_def, bhtSys, Sum.elim_inl, Sum.elim_inr, id, empty_union, h0, h1]
    ring
  case hneg =>
    intro y _
    refine (negCost_bht k (by positivity) y.1).trans ?_
    rw [← hn_def]
    have hkn : k + 1 ≤ n := by omega
    have hid : ((n.choose k : ℕ) : ℝ) * k * ((n : ℝ) - k) = Z * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) (choose_mul_eq hk hkn)
      push_cast [Nat.cast_sub (show k ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)] at this
      rw [hZ_def]
      linear_combination this
    have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hpos : 0 < (k : ℝ) * ((n : ℝ) - k) := mul_pos (by linarith) (by linarith)
    have hn8 : (n : ℝ) ≤ 8 * k ^ 3 := by exact_mod_cast h8
    have h2kr : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
    have hkey : ((n.choose k : ℕ) : ℝ) * (k ^ 3 + n) ≤ 18 * k ^ 2 * Z := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc ((n.choose k : ℕ) : ℝ) * (k ^ 3 + n) * (k * (n - k))
          = Z * (n - 1) * (k ^ 3 + n) := by rw [← hid]; ring
        _ ≤ Z * (2 * (n - k)) * (9 * k ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hZ.le) (by linarith)
              (by positivity) (mul_nonneg hZ.le (by linarith))
        _ = 18 * k ^ 2 * Z * (k * (n - k)) := by ring
    rw [show ((n.choose k : ℕ) : ℝ) * (k * (2 * k ^ 2 / Z) + n * (2 / Z))
        = 2 * (((n.choose k : ℕ) : ℝ) * (k ^ 3 + n)) / Z by field_simp, div_le_iff₀ hZ]
    linarith
  case hpos =>
    intro x hx
    have hx2 : IsTwoToOne x.1 := by simpa [collFun] using hx
    refine le_of_le_of_eq (posCost_le_of_budget S (bhtMu k Z x.1) bhtPath bhtPath_nodup
      (fun p => by unfold bhtMu; split_ifs <;> positivity) x.1 (fun _ => 1 / 2) ?_ (hsupp x)
      (fun p _ => by norm_num [bhtPath])) (hμ x hx)
    rintro (T | q)
    · by_cases hT : #T = k
      · simp only [hS_def, bhtSys, BlockSys.condOf, Sum.elim_inl, id, hT, ite_true]
        have := pathMass_inl_le (k := k) hZ hx2 T
        calc (k : ℝ) * pathMass (bhtMu k Z x.1) bhtPath (Sum.inl T) ≤ k * (k / Z) := by gcongr
          _ = 1 / 2 * (2 * k ^ 2 / Z) := by ring
      · have h0 : pathMass (bhtMu k Z x.1) bhtPath (Sum.inl T) = 0 := by
          rw [pathMass_inl]
          refine sum_eq_zero fun j _ => ?_
          exact ite_eq_right_iff.2 fun h => absurd h.1 hT
        simp [h0, hS_def, bhtSys, BlockSys.condOf, hT]
    · simp only [hS_def, bhtSys, BlockSys.condOf, Sum.elim_inr, card_singleton, Nat.cast_one,
        one_mul, pathMass_inr]
      unfold bhtMu
      split_ifs with h1 h2
      · exact le_of_eq (by ring)
      · exact absurd ⟨h1.1, h1.2.1⟩ h2
      · positivity
      · simp

/-- **The collision upper bound** (Brassard–Høyer–Tapp): for `n ≥ 2`, the bounded-error quantum
query complexity of collision is at most `57344 n^{1/3}`, over any range. -/
theorem qQuery_upper (hn : 2 ≤ Fintype.card ι) :
    (qQueryOn (Subtype.val : Promise ι σ → ι → σ) collFun (1 / 3) : ℝ) ≤
      57344 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) := by
  set n := Fintype.card ι
  set k := Nat.findGreatest (fun k => k ^ 3 ≤ n) n
  have h1 : (fun k => k ^ 3 ≤ n) 1 := by simp only [one_pow]; omega
  have hk3 : k ^ 3 ≤ n := Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ n) (by omega) h1
  have hk1 : 1 ≤ k := Nat.le_findGreatest (P := fun k => k ^ 3 ≤ n) (by omega) h1
  have hlt : n < (k + 1) ^ 3 := by
    refine lt_of_not_ge fun h => ?_
    have hkn : k + 1 ≤ n := le_trans (Nat.le_self_pow (by norm_num) _) h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hkn h
  have h8 : n ≤ 8 * k ^ 3 := by
    have : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at this
    omega
  have h2k : 2 * k ≤ n := by
    rcases Nat.lt_or_ge k 2 with h | h
    · omega
    · have : 2 * k ≤ k ^ 3 := by nlinarith
      omega
  have hq := qQueryOn_third_le_of_hasDualOn_uniform (hasDualOn_upper (σ := σ) hk1 h2k h8)
    (by positivity)
  have hkr : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hroot : ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = k := by
      rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk3) (by norm_num)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [uniformExtractionConstant] at hq
  linarith

end QuantumQueryProblems.Collision
