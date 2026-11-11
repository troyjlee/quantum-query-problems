import QuantumQueryComplexity.Quantum.PromiseOr
import QuantumQueryProblems.GraphCollision.Upper.ListWalk
import QuantumQueryComplexity.Quantum.AdaptiveRun

set_option linter.style.header false
set_option synthInstance.maxSize 3200
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The bipartite collision test

[CGKLPZ26, Lemma 2.8 and Algorithm 12]. Every edge of the known graph `G` joins the known sets
`A` and `B`, of sizes `a` and `b`. The test accepts every positive input and rejects every
negative input with at most `k` marked labels in `B`, each with error `ε`, using

    bipartiteBudget a b k ε = ⌈10¹² (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1)) (1 + ln(1/ε))⌉

queries (`exists_bipartiteTest`). The sets `A` and `B` need not be disjoint; labels outside
`A ∪ B` are isolated.

Construction (one base test of error at most `1/6`, then the median of independent runs):
* if `a = 0` or `b = 0` there is no edge: reject with no queries; otherwise `k' = min(k, b)`;
* estimate `r = |M ∩ B|` by `r̂` (`exists_count`, error `1/10`); reject if `r̂ = 0`, accept if
  `r̂ > 2k'`; on a negative input within the bound a good estimate has `r̂ ≤ 2r ≤ 2k'`;
* otherwise `s = min(r̂, max(1, ⌈(a r̂²/b)^{1/3}⌉))`, and the list walk (`exists_listWalk`) with
  `δ = 1/s`, `T = ⌈2√s⌉`, marked-mass bound `s/(3r̂)` (`listπ_marked_ge`),
  `K = ⌈log₉ ⌈3r̂/s⌉⌉`, and error `η` chosen so that `walkErr T K η = 1/60`;
* run the walk three times and accept if any run returns a configuration (`bip_walkTest`). On a
  positive input with a good estimate each run succeeds with probability at least
  `2/3 − 1/60`, so the base test errs with probability at most `1/10 + (7/20)³ < 1/6`. On a
  negative input nothing is marked (`hasCollision_of_listMarked`), so each run returns a
  configuration with probability at most `1/60`, and the base test errs with probability at
  most `1/10 + 3/60 < 1/6`;
* the median of `2j + 1` base tests, `j = ⌈ln(1/ε)/ln(3/2)⌉` (`Realizes.median`), errs with
  probability at most `(2/3)^j/3 ≤ ε`, and `2j + 1 ≤ 5(1 + ln(1/ε))`. For `ε ≥ 1` any law
  will do.

The walk costs `O(s√(b/r̂) + √(r̂/s) (√s √(b/r̂) + √a))` up to the logarithmic precision factors;
the first and last terms balance at `(a² b r̂)^{1/6} ≤ (2a² b k)^{1/6}`, and the clamped choices
of `s` give `√b` and `√a`. The base test is bounded by
`2·10¹¹ (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1))` (`bip_base_le`, every estimate
`1 ≤ r̂ ≤ 2 min(k, b)` included); a numerical evaluation of its exact budget gives a ratio of at
most about `2·10¹⁰`. With the median factor `5`, the constant is `10¹²`.
-/

namespace QuantumQueryProblems.GraphCollision.Upper

open QuantumQueryComplexity Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The budget of the bipartite test**:
`⌈10¹² (√a + √b + (a² b k)^{1/6}) (1 + ln(a + b + 1)) (1 + ln(1/ε))⌉`. -/
noncomputable def bipartiteBudget (a b k : ℕ) (ε : ℝ) : ℕ :=
  ⌈10 ^ 12 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
      (1 + Real.log (a + b + 1)) * (1 + Real.log (1 / ε))⌉₊

/-! ## One walk run as a Boolean test, and the budget of the base test -/

/-- The marked-mass bound used by the walk: `s/(3r̂)`. -/
private noncomputable def bipMass (s rh : ℕ) : ℝ := (s : ℝ) / (3 * rh)

/-- The walk's scale cutoff `K = ⌈log₉ ⌈3r̂/s⌉⌉` (the `K` of `walkSearch_q_le_real`). -/
private noncomputable def bipK (s rh : ℕ) : ℕ := Nat.clog 9 ⌈1 / bipMass s rh⌉₊

/-- The walk precision, chosen so that `walkErr ⌈2√s⌉ K η = 1/60`. -/
private noncomputable def bipEta (s rh : ℕ) : ℝ :=
  1 / (240 * walkUses ⌈2 * Real.sqrt s⌉₊ (bipK s rh))

/-- **The budget of one walk run**: `walkSearch_q_le_real` with the lengths of
`exists_listWalk`, the setup and the updates both charged at precision `η/s`. -/
private noncomputable def bipWalkBudget (a b s rh : ℕ) : ℕ :=
  110 * (s * prepBudget b rh (bipEta s rh / s)) +
    4490640 * (⌈1 / Real.sqrt (bipMass s rh)⌉₊ *
      (⌈Real.sqrt s⌉₊ * prepBudget b rh (bipEta s rh / s) + checkLen a (bipEta s rh)))

/-- The list length for the estimate `r̂`: `min(r̂, max(1, ⌈(a r̂²/b)^{1/3}⌉))`. -/
private noncomputable def bipS (a b rh : ℕ) : ℕ :=
  min rh (max 1 ⌈((a : ℝ) * rh ^ 2 / b) ^ ((1 : ℝ) / 3)⌉₊)

/-- **The budget of one base test**: counting with error `1/10`, then three walk runs for the
worst estimate `1 ≤ r̂ ≤ 2 min(k, b)`. -/
private noncomputable def bipBaseBudget (a b k : ℕ) : ℕ :=
  labelCountBudget b (1 / 10) +
    3 * ((Finset.Icc 1 (2 * min k b)).sup fun rh => bipWalkBudget a b (bipS a b rh) rh)

/-- `prepLevels` is antitone in the precision. -/
private lemma wk_prepLevels_anti {η η' : ℝ} (hη' : 0 < η') (h : η' ≤ η) :
    prepLevels η ≤ prepLevels η' := by
  have hη : 0 < η := hη'.trans_le h
  unfold prepLevels
  apply Nat.clog_mono_right
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hη'.le h 2)

/-- `prepBudget` is antitone in the precision. -/
private lemma wk_prepBudget_anti (b rh : ℕ) {η η' : ℝ} (hη' : 0 < η') (h : η' ≤ η) :
    prepBudget b rh η ≤ prepBudget b rh η' := by
  unfold prepBudget
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (wk_prepLevels_anti hη' h))

/-- Padding a realized law to a larger budget (a copy of the library's `prg_realizes_mono`). -/
private lemma wk_realizes_mono {ι σ O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [DecidableEq O] {q q' : ℕ} {P : (ι → σ) → O → ℝ}
    (h : Realizes (id : (ι → σ) → ι → σ) q P) (hq : q ≤ q') :
    Realizes (id : (ι → σ) → ι → σ) q' P := by
  obtain ⟨W, _, _, A, hA⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact ⟨CtrlWork ι W, inferInstance, inferInstance, padAlg A q n, fun a o => by
    rw [padAlg_prob]; exact hA a o⟩

private theorem wk_bip_walkTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {s rh : ℕ} (hs : 0 < s)
    (hsr : s ≤ rh) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipWalkBudget A.card B.card s rh) P ∧
      (∀ x, HasCollision G x → (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        13 / 20 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        59 / 60 ≤ P x false) := by
  have hr : 0 < rh := lt_of_lt_of_le hs hsr
  have hU : 1 ≤ walkUses ⌈2 * Real.sqrt s⌉₊ (bipK s rh) := by unfold walkUses; omega
  have hUr : (1 : ℝ) ≤ walkUses ⌈2 * Real.sqrt s⌉₊ (bipK s rh) := by exact_mod_cast hU
  have hη0 : 0 < bipEta s rh := by unfold bipEta; positivity
  have hη1 : bipEta s rh ≤ 1 := by
    unfold bipEta
    rw [div_le_one (by positivity)]
    linarith
  have herr : walkErr ⌈2 * Real.sqrt s⌉₊ (bipK s rh) (bipEta s rh) = 1 / 60 := by
    rw [walkErr, bipEta]
    field_simp
    norm_num
  obtain ⟨E, _, _, S, hST, hprep, hupdA, hupdB, hmark, hok⟩ :=
    exists_listWalk G A B hs hr hη0 hη1
  set Tr := S.walkSearch (bipK s rh)
  have hreal : Realizes (id : ((V × E) → Bool) → (V × E) → Bool) Tr.q (fun y o => Tr.pr y o) :=
    ⟨Tr.W, inferInstance, inferInstance, Tr.alg, fun _ _ => rfl⟩
  have hm0 : 0 < bipMass s rh := by unfold bipMass; positivity
  have hm1 : bipMass s rh ≤ 1 := by
    unfold bipMass
    have : (s : ℝ) ≤ rh := by exact_mod_cast hsr
    rw [div_le_one (by positivity)]
    linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hTδ : 1 ≤ ⌈Real.sqrt s⌉₊ := by
    rw [Nat.one_le_ceil_iff]; positivity
  have hT2 : S.T ≤ 2 * ⌈Real.sqrt s⌉₊ := by
    rw [hST, Nat.ceil_le]; push_cast; linarith [Nat.le_ceil (Real.sqrt s)]
  have hηs : bipEta s rh / s ≤ bipEta s rh := div_le_self hη0.le hs1
  have hpb := wk_prepBudget_anti B.card rh (div_pos hη0 (by positivity)) hηs
  have hq0 := S.walkSearch_q_le_real hm0 hm1 hTδ hT2 (hupdA.trans hpb) (hupdB.trans hpb)
  have hq : Tr.q ≤ bipWalkBudget A.card B.card s rh := by
    refine hq0.trans ?_
    unfold bipWalkBudget
    gcongr
  refine ⟨fun x b => ∑ o ∈ univ.filter (fun o : Option (ListConf V s) => o.isSome = b),
    Tr.pr (x ∘ Prod.fst) o, (wk_realizes_mono (hreal.map Option.isSome) hq).reindex Prod.fst,
    ?_, ?_⟩
  · intro x hx h1 h2
    obtain ⟨Q, c, c₀, -, hπ, hW⟩ := hok x h1 h2
    have hmass := listπ_marked_ge G A B hAB hs hsr x hx h1
    rw [← hπ] at hmass
    have hK : ⌈1 / bipMass s rh⌉₊ ≤ 9 ^ bipK s rh := Nat.le_pow_clog (by norm_num) _
    have hgood := hW.two_thirds_sub_le hm0 hmass hK
    rw [hST, herr] at hgood
    change 2 / 3 - 1 / 60 ≤ Tr.good (listMarked G A B x) (x ∘ Prod.fst) at hgood
    have hle : Tr.good (listMarked G A B x) (x ∘ Prod.fst) ≤
        ∑ o ∈ univ.filter (fun o : Option (ListConf V s) => o.isSome = true),
          Tr.pr (x ∘ Prod.fst) o := by
      rw [Finset.sum_filter, Fintype.sum_option, OTrial.good]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
        ite_true, zero_add]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact le_rfl
      · exact Tr.pr_nonneg _ _
    change 13 / 20 ≤ ∑ o ∈ univ.filter (fun o : Option (ListConf V s) => o.isSome = true),
      Tr.pr (x ∘ Prod.fst) o
    linarith
  · intro x hx h1 h2
    obtain ⟨Q, c, c₀, -, -, hW⟩ := hok x h1 h2
    have hno : ∀ u : ListConf V s, ¬ listMarked G A B x u := fun u hu =>
      hx (hasCollision_of_listMarked G A B x u hu)
    have hnone := hW.one_sub_le_none hno (bipK s rh)
    rw [hST, herr] at hnone
    change 1 - 1 / 60 ≤ Tr.pr (x ∘ Prod.fst) none at hnone
    change 59 / 60 ≤ ∑ o ∈ univ.filter (fun o : Option (ListConf V s) => o.isSome = false),
      Tr.pr (x ∘ Prod.fst) o
    rw [Finset.sum_filter, Fintype.sum_option]
    simp only [Option.isSome_none, Option.isSome_some, Bool.true_eq_false, ite_false,
      ite_true, Finset.sum_const_zero, add_zero]
    linarith

/-- One walk run as a Boolean test on the original input (accept when the walk
returns a configuration): with a good estimate it accepts every positive input with
probability at least `2/3 − 1/60` and rejects every collision-free input with probability at
least `1 − 1/60`. -/
private theorem bip_walkTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {s rh : ℕ} (hs : 0 < s)
    (hsr : s ≤ rh) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipWalkBudget A.card B.card s rh) P ∧
      (∀ x, HasCollision G x → (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        13 / 20 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → (markedIn B x).card ≤ 2 * rh → rh ≤ 2 * (markedIn B x).card →
        59 / 60 ≤ P x false) := by
  exact wk_bip_walkTest G A B hAB hs hsr

/-! ## Numerical facts -/

/-- `3 ^ clog 3 N ≤ 3 N + 1` for every `N`. -/
private lemma bb_pow_clog_le (N : ℕ) : 3 ^ Nat.clog 3 N ≤ 3 * N + 1 := by
  rcases Nat.lt_or_ge 1 N with hN | hN
  · have h1 := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) hN
    have h2 : 0 < Nat.clog 3 N := Nat.clog_pos (by norm_num) hN
    have h3 : 3 ^ Nat.clog 3 N = 3 * 3 ^ (Nat.clog 3 N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [Nat.pred_eq_sub_one] at h1
    omega
  · rw [Nat.clog_of_right_le_one hN]; omega

/-- `3 ^ clog 3 ⌈x⌉ ≤ 3 y + 4` whenever `x ≤ y` and `0 ≤ y`. -/
private lemma bb_pow_clog_ceil_le {x y : ℝ} (hxy : x ≤ y) (hy : 0 ≤ y) :
    ((3 ^ Nat.clog 3 ⌈x⌉₊ : ℕ) : ℝ) ≤ 3 * y + 4 := by
  have h1 : 3 ^ Nat.clog 3 ⌈x⌉₊ ≤ 3 ^ Nat.clog 3 ⌈y⌉₊ :=
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 3 (Nat.ceil_mono hxy))
  have h2 := bb_pow_clog_le ⌈y⌉₊
  have h3 := Nat.ceil_lt_add_one hy
  have h4 : ((3 ^ Nat.clog 3 ⌈x⌉₊ : ℕ) : ℝ) ≤ 3 * (⌈y⌉₊ : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-- `ln 2 < 3/4`. -/
private lemma bb_log_two_lt : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
  linarith

/-- `0 < ln 2`. -/
private lemma bb_log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `1 ≤ ln x` for `3 ≤ x`. -/
private lemma bb_one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

/-- `1/16 ≤ ln(16/15)`. -/
private lemma bb_log_16_15 : 1 / 16 ≤ Real.log (16 / 15) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 16 / 15) (by norm_num)
  norm_num at this ⊢; linarith

/-- `1/4 ≤ ln(4/3)`. -/
private lemma bb_log_4_3 : 1 / 4 ≤ Real.log (4 / 3) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
  norm_num at this ⊢; linarith

/-- `x ≤ y` from `x ^ n ≤ y ^ n` for nonnegative reals and `n ≠ 0`. -/
private lemma bb_le_of_pow_le {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : n ≠ 0)
    (h : x ^ n ≤ y ^ n) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy hn).mp h

/-! ## The walk precision -/

/-- `1 / bipMass s r̂ = 3 r̂ / s`. -/
private lemma bb_inv_mass {s rh : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ rh) :
    1 / bipMass s rh = 3 * rh / s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hr0 : (0 : ℝ) < rh := by exact_mod_cast hr
  unfold bipMass
  field_simp

/-- The walk scale: `(3 ^ K)² s ≤ 36 r̂` for `K = bipK s r̂`. -/
private lemma bb_pow_bipK_sq {s rh : ℕ} (hs : 1 ≤ s) (hsr : s ≤ rh) :
    ((3 : ℝ) ^ bipK s rh) ^ 2 * s ≤ 36 * rh := by
  have hr : 1 ≤ rh := hs.trans hsr
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsr' : (s : ℝ) ≤ rh := by exact_mod_cast hsr
  have hm := bb_inv_mass hs hr
  have hx3 : (3 : ℝ) ≤ 3 * rh / s := by
    rw [le_div_iff₀ hs0]; linarith
  set n := ⌈1 / bipMass s rh⌉₊ with hn_def
  have hn1 : 1 < n := by
    rw [hn_def, hm]
    have := Nat.le_ceil (3 * (rh : ℝ) / s)
    have h2 : (1 : ℝ) < (⌈3 * (rh : ℝ) / s⌉₊ : ℝ) := by linarith
    exact_mod_cast h2
  have hnr : (n : ℝ) ≤ 4 * rh / s := by
    have h1 : (n : ℝ) < 3 * rh / s + 1 := by
      rw [hn_def, hm]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ rh / s := by rw [le_div_iff₀ hs0]; linarith
    have h3 : (4 : ℝ) * rh / s = 3 * rh / s + rh / s := by ring
    linarith
  have hK : 9 ^ bipK s rh < 9 * n := by
    have h1 := Nat.pow_pred_clog_lt_self (b := 9) (by norm_num) hn1
    have h2 : 0 < Nat.clog 9 n := Nat.clog_pos (by norm_num) hn1
    have h3 : 9 ^ Nat.clog 9 n = 9 * 9 ^ (Nat.clog 9 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [Nat.pred_eq_sub_one] at h1
    unfold bipK
    rw [← hn_def]
    omega
  have hK' : ((3 : ℝ) ^ bipK s rh) ^ 2 < 9 * n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact_mod_cast hK
  have h4 : (9 : ℝ) * n * s ≤ 36 * rh := by
    have := mul_le_mul_of_nonneg_right hnr hs0.le
    rw [div_mul_cancel₀ _ hs0.ne'] at this
    linarith
  nlinarith

/-- **The inverse walk precision**: `1 / bipEta s r̂ ≤ 2³¹ √r̂`. -/
private lemma bb_inv_eta_le {s rh : ℕ} (hs : 1 ≤ s) (hsr : s ≤ rh) :
    1 / bipEta s rh ≤ 2 ^ 31 * Real.sqrt rh := by
  have hr : 1 ≤ rh := hs.trans hsr
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr1 : (1 : ℝ) ≤ rh := by exact_mod_cast hr
  set T := ⌈2 * Real.sqrt s⌉₊ with hT_def
  set K := bipK s rh with hK_def
  have hu : 1 ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact hs1
  have hv : 1 ≤ Real.sqrt rh := by rw [Real.one_le_sqrt]; exact hr1
  have hT : (T : ℝ) ≤ 2 * Real.sqrt s + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hTK := bb_pow_bipK_sq hs hsr
  rw [← hK_def] at hTK
  set t := (3 : ℝ) ^ K with ht_def
  have ht0 : 0 ≤ t := by positivity
  have htu : t * Real.sqrt s ≤ 6 * Real.sqrt rh := by
    apply bb_le_of_pow_le (n := 2) (by positivity) (by positivity) (by norm_num)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  have hW : (walkUses T K : ℝ) = 110 * (2 + 18 * t * (44 + 168 * (T : ℝ))) := by
    unfold walkUses; push_cast; rw [pow_add, ← ht_def]; ring
  have hmain : 18 * t * (44 + 168 * (T : ℝ)) ≤ 59184 * Real.sqrt rh := by
    have h1 : 44 + 168 * (T : ℝ) ≤ 548 * Real.sqrt s := by linarith
    have h2 : 18 * t * (44 + 168 * (T : ℝ)) ≤ 18 * t * (548 * Real.sqrt s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have heta : 1 / bipEta s rh = 240 * (walkUses T K : ℝ) := by
    unfold bipEta; rw [one_div_one_div]
  rw [heta, hW]
  nlinarith

/-- `0 < bipEta s r̂`. -/
private lemma bb_eta_pos (s rh : ℕ) : 0 < bipEta s rh := by
  unfold bipEta walkUses
  positivity

/-- `ln r̂ ≤ ln 2 + ln(a + b + 1)` for `1 ≤ r̂ ≤ 2b`. -/
private lemma bb_log_rh_le {a b rh : ℕ} (hr : 1 ≤ rh) (hrb : rh ≤ 2 * b) :
    Real.log rh ≤ Real.log 2 + Real.log (a + b + 1) := by
  have hr0 : (0 : ℝ) < rh := by exact_mod_cast hr
  have hrb' : (rh : ℝ) ≤ 2 * b := by exact_mod_cast hrb
  rw [← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log hr0 (by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])

/-- **The preparation levels**: `3 ^ prepLevels (η/s) ≤ 1300 (1 + ln(a + b + 1))`. -/
private lemma bb_prep_pow_le {a b s rh : ℕ} (ha : 0 < a) (hs : 1 ≤ s) (hsr : s ≤ rh)
    (hrb : rh ≤ 2 * b) :
    ((3 ^ prepLevels (bipEta s rh / s) : ℕ) : ℝ) ≤ 1300 * (1 + Real.log (a + b + 1)) := by
  have hr : 1 ≤ rh := hs.trans hsr
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hr0 : (0 : ℝ) < rh := by exact_mod_cast hr
  have hsr' : (s : ℝ) ≤ rh := by exact_mod_cast hsr
  have hη := bb_eta_pos s rh
  have hinv := bb_inv_eta_le hs hsr
  have hlr0 : 0 ≤ Real.log rh := Real.log_nonneg (by exact_mod_cast hr)
  have hl2 := bb_log_two_lt
  have hl20 := bb_log_two_pos
  have hden := bb_log_16_15
  have hlr := bb_log_rh_le (a := a) hr hrb
  have hL : 1 ≤ Real.log (a + b + 1) := by
    apply bb_one_le_log
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by
      have : 1 ≤ b := by omega
      exact_mod_cast this
    linarith
  set B := 63 * Real.log 2 + 3 * Real.log rh with hB_def
  have hB0 : 0 ≤ B := by positivity
  have hsq : (1 / bipEta s rh) ^ 2 ≤ 2 ^ 62 * rh := by
    have h1 : (1 / bipEta s rh) ^ 2 ≤ (2 ^ 31 * Real.sqrt rh) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    rw [mul_pow, Real.sq_sqrt hr0.le] at h1
    linarith
  have hnum : Real.log (2 / (bipEta s rh / s) ^ 2) ≤ B := by
    have h1 : 2 / (bipEta s rh / s) ^ 2 = 2 * s ^ 2 * (1 / bipEta s rh) ^ 2 := by
      field_simp
    have h2 : 2 / (bipEta s rh / s) ^ 2 ≤ 2 ^ 63 * (rh : ℝ) ^ 3 := by
      rw [h1]
      have h3 : (s : ℝ) ^ 2 ≤ (rh : ℝ) ^ 2 := pow_le_pow_left₀ hs0.le hsr' 2
      have h4 : 0 ≤ (1 / bipEta s rh) ^ 2 := by positivity
      calc 2 * (s : ℝ) ^ 2 * (1 / bipEta s rh) ^ 2 ≤ 2 * (rh : ℝ) ^ 2 * (2 ^ 62 * rh) := by
            gcongr
        _ = 2 ^ 63 * (rh : ℝ) ^ 3 := by ring
    have h5 : Real.log (2 ^ 63 * (rh : ℝ) ^ 3) = B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [← h5]
    exact Real.log_le_log (by positivity) h2
  have hx : Real.log (2 / (bipEta s rh / s) ^ 2) / Real.log (16 / 15) ≤ 16 * B := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hP := bb_pow_clog_ceil_le hx (by positivity)
  unfold prepLevels
  nlinarith

/-- **The check levels**: `3 ^ checkLevels η ≤ 310 (1 + ln(a + b + 1))`. -/
private lemma bb_check_pow_le {a b s rh : ℕ} (ha : 0 < a) (hs : 1 ≤ s) (hsr : s ≤ rh)
    (hrb : rh ≤ 2 * b) :
    ((3 ^ checkLevels (bipEta s rh) : ℕ) : ℝ) ≤ 310 * (1 + Real.log (a + b + 1)) := by
  have hr : 1 ≤ rh := hs.trans hsr
  have hr0 : (0 : ℝ) < rh := by exact_mod_cast hr
  have hη := bb_eta_pos s rh
  have hinv := bb_inv_eta_le hs hsr
  have hlr0 : 0 ≤ Real.log rh := Real.log_nonneg (by exact_mod_cast hr)
  have hl2 := bb_log_two_lt
  have hl20 := bb_log_two_pos
  have hden := bb_log_4_3
  have hlr := bb_log_rh_le (a := a) hr hrb
  have hL : 1 ≤ Real.log (a + b + 1) := by
    apply bb_one_le_log
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by
      have : 1 ≤ b := by omega
      exact_mod_cast this
    linarith
  set B := 64 * Real.log 2 + Real.log rh with hB_def
  have hB0 : 0 ≤ B := by positivity
  have hnum : 2 * Real.log (2 / bipEta s rh) ≤ B := by
    have h1 : (2 / bipEta s rh) ^ 2 ≤ 2 ^ 64 * (rh : ℝ) := by
      have h2 : 2 / bipEta s rh = 2 * (1 / bipEta s rh) := by ring
      have h3 : (2 / bipEta s rh) ^ 2 ≤ (2 * (2 ^ 31 * Real.sqrt rh)) ^ 2 := by
        rw [h2]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hr0.le] at h3
      linarith
    have h5 : Real.log (2 ^ 64 * (rh : ℝ)) = B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have h6 : 2 * Real.log (2 / bipEta s rh) = Real.log ((2 / bipEta s rh) ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [← h5, h6]
    exact Real.log_le_log (by positivity) h1
  have hx : 2 * Real.log (2 / bipEta s rh) / Real.log (4 / 3) ≤ 4 * B := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hQ := bb_pow_clog_ceil_le hx (by positivity)
  unfold checkLevels
  nlinarith

/-! ## The rounded factors -/

/-- The walk-length factor `c = ⌈1/√(s/(3r̂))⌉` satisfies `c² ≤ (27/4)(r̂/s)`. -/
private lemma bb_c_sq_le {s rh : ℕ} (hs : 1 ≤ s) (hsr : s ≤ rh) :
    ((⌈1 / Real.sqrt (bipMass s rh)⌉₊ : ℕ) : ℝ) ^ 2 ≤ 27 / 4 * ((rh : ℝ) / s) := by
  have hr : 1 ≤ rh := hs.trans hsr
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsr' : (s : ℝ) ≤ rh := by exact_mod_cast hsr
  have hm0 : 0 < bipMass s rh := by
    unfold bipMass; have : (0 : ℝ) < rh := by exact_mod_cast hr
    positivity
  set x := 1 / Real.sqrt (bipMass s rh) with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 = 3 * ((rh : ℝ) / s) := by
    rw [hx_def, div_pow, Real.sq_sqrt hm0.le, one_pow, bb_inv_mass hs hr]; ring
  have hx3 : 3 ≤ x ^ 2 := by
    rw [hx2]
    have : (1 : ℝ) ≤ rh / s := by rw [le_div_iff₀ hs0]; linarith
    linarith
  set c := ⌈x⌉₊ with hc_def
  have hc1 : x ≤ (c : ℝ) := Nat.le_ceil x
  have hc2 : (c : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hx1 : 1 < x := by nlinarith
  have hc2' : 2 ≤ c := by
    have : (1 : ℝ) < c := by linarith
    have : 1 < c := by exact_mod_cast this
    omega
  have h23 : 2 * (c : ℝ) ≤ 3 * x := by
    rcases Nat.lt_or_ge c 3 with h | h
    · have hc : c = 2 := by omega
      rw [hc]; push_cast; nlinarith
    · have : (3 : ℝ) ≤ c := by exact_mod_cast h
      linarith
  have h4 : (2 * (c : ℝ)) ^ 2 ≤ (3 * x) ^ 2 := pow_le_pow_left₀ (by positivity) h23 2
  nlinarith

/-- `⌈√s⌉² ≤ 2 s` for `1 ≤ s`. -/
private lemma bb_d_sq_le {s : ℕ} (hs : 1 ≤ s) : ((⌈Real.sqrt s⌉₊ : ℕ) : ℝ) ^ 2 ≤ 2 * s := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hu : 1 ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact hs1
  have hd1 : 1 ≤ ⌈Real.sqrt s⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h1 : ((⌈Real.sqrt s⌉₊ : ℕ) : ℝ) < Real.sqrt s + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨e, he⟩ : ∃ e, ⌈Real.sqrt s⌉₊ = e + 1 := ⟨⌈Real.sqrt s⌉₊ - 1, by omega⟩
  rw [he] at h1 ⊢
  push_cast at h1
  have h2 : (e : ℝ) ^ 2 < s := by
    have h3 : (e : ℝ) ^ 2 < Real.sqrt s ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    rwa [Real.sq_sqrt (by positivity)] at h3
  have h4 : e ^ 2 < s := by exact_mod_cast h2
  have h5 : (e + 1) ^ 2 ≤ 2 * s := by nlinarith
  exact_mod_cast h5

/-- The preparation factor `g = 2 ⌊(2/5)√(b/r̂)⌋ + 1` satisfies `g² ≤ 2 b/r̂` for `r̂ ≤ 2b`. -/
private lemma bb_g_sq_le {b rh : ℕ} (hr : 1 ≤ rh) (hrb : rh ≤ 2 * b) :
    ((2 * prepIters b rh + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((b : ℝ) / rh) := by
  have hr0 : (0 : ℝ) < rh := by exact_mod_cast hr
  have hrb' : (rh : ℝ) ≤ 2 * b := by exact_mod_cast hrb
  set u := (b : ℝ) / rh with hu_def
  have hu : 1 / 2 ≤ u := by rw [hu_def, le_div_iff₀ hr0]; linarith
  have hf : (prepIters b rh : ℝ) ≤ 2 * Real.sqrt u / 5 :=
    Nat.floor_le (by positivity)
  have hf2 : (prepIters b rh : ℝ) ^ 2 ≤ 4 / 25 * u := by
    have h1 : (prepIters b rh : ℝ) ^ 2 ≤ (2 * Real.sqrt u / 5) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hf 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)] at h1
    linarith
  push_cast
  rcases Nat.eq_zero_or_pos (prepIters b rh) with h0 | h0
  · rw [h0]; push_cast; linarith
  · have h1 : (1 : ℝ) ≤ prepIters b rh := by exact_mod_cast h0
    nlinarith

/-- `x ^ 3 = y` for `x = y ^ (1/3)` and `0 ≤ y`. -/
private lemma bb_rpow_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ ((1 : ℝ) / 3)) ^ 3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- `x ^ 6 = y` for `x = y ^ (1/6)` and `0 ≤ y`. -/
private lemma bb_rpow_sixth_pow {y : ℝ} (hy : 0 ≤ y) : (y ^ ((1 : ℝ) / 6)) ^ 6 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- **The list length** `s = bipS a b r̂`: `1 ≤ s ≤ r̂`; `s = r̂` or `a r̂² ≤ s³ b`; and
`(s - 1)³ b ≤ a r̂²`. -/
private lemma bb_bipS_facts {a b rh : ℕ} (hb : 0 < b) (hr : 1 ≤ rh) :
    1 ≤ bipS a b rh ∧ bipS a b rh ≤ rh ∧
      (bipS a b rh = rh ∨ (a : ℝ) * rh ^ 2 ≤ (bipS a b rh : ℝ) ^ 3 * b) ∧
      ((bipS a b rh : ℝ) - 1) ^ 3 * b ≤ a * rh ^ 2 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set y := (a : ℝ) * rh ^ 2 / b with hy_def
  have hy0 : 0 ≤ y := by positivity
  set z := y ^ ((1 : ℝ) / 3) with hz_def
  have hz0 : 0 ≤ z := by positivity
  have hz3 : z ^ 3 = y := bb_rpow_third_cube hy0
  have hyb : y * b = a * rh ^ 2 := by rw [hy_def]; field_simp
  have hS : bipS a b rh = min rh (max 1 ⌈z⌉₊) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hS]; exact le_min hr (le_max_left _ _)
  · rw [hS]; exact min_le_left _ _
  · by_cases h : bipS a b rh = rh
    · exact Or.inl h
    · right
      have h1 : bipS a b rh = max 1 ⌈z⌉₊ := by
        rw [hS] at h ⊢
        rcases min_choice rh (max 1 ⌈z⌉₊) with h2 | h2
        · exact absurd h2 h
        · exact h2
      have h2 : z ≤ (bipS a b rh : ℝ) := by
        rw [h1]
        exact (Nat.le_ceil z).trans (by exact_mod_cast le_max_right _ _)
      have h3 : z ^ 3 ≤ (bipS a b rh : ℝ) ^ 3 := pow_le_pow_left₀ hz0 h2 3
      rw [hz3] at h3
      nlinarith
  · have h1 : bipS a b rh ≤ max 1 ⌈z⌉₊ := by rw [hS]; exact min_le_right _ _
    have h0 : 1 ≤ bipS a b rh := by rw [hS]; exact le_min hr (le_max_left _ _)
    have h0' : (1 : ℝ) ≤ bipS a b rh := by exact_mod_cast h0
    rcases le_total ⌈z⌉₊ 1 with h2 | h2
    · have h3 : bipS a b rh = 1 := by
        have := h1.trans (max_le le_rfl h2); omega
      rw [h3]; push_cast; simp only [sub_self]
      norm_num; positivity
    · have h3 : bipS a b rh ≤ ⌈z⌉₊ := h1.trans (max_le h2 le_rfl)
      have h4 : (bipS a b rh : ℝ) - 1 ≤ z := by
        have h5 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one hz0
        have h6 : (bipS a b rh : ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast h3
        linarith
      have h7 : ((bipS a b rh : ℝ) - 1) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by linarith) h4 3
      rw [hz3] at h7
      nlinarith

/-! ## The three walk terms -/

/-- **The update term**: `c d g ≤ (26/5) √b` from `c² ≤ (27/4)(r̂/s)`, `d² ≤ 2s`,
`g² ≤ 2 b/r̂`. -/
private lemma bb_cdg_le {c d g s rh b : ℝ} (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hg0 : 0 ≤ g)
    (hs : 0 < s) (hr : 0 < rh) (hb : 0 ≤ b) (hc : c ^ 2 ≤ 27 / 4 * (rh / s))
    (hd : d ^ 2 ≤ 2 * s) (hg : g ^ 2 ≤ 2 * (b / rh)) :
    c * d * g ≤ 26 / 5 * Real.sqrt b := by
  have h1 : (c * d * g) ^ 2 ≤ 27 / 4 * (rh / s) * (2 * s) * (2 * (b / rh)) := by
    rw [mul_pow, mul_pow]
    gcongr
  have h2 : 27 / 4 * (rh / s) * (2 * s) * (2 * (b / rh)) = 27 * b := by
    field_simp; ring
  apply bb_le_of_pow_le (n := 2) (by positivity) (by positivity) (by norm_num)
  have h3 : (26 / 5 * Real.sqrt b) ^ 2 = 676 / 25 * b := by
    rw [mul_pow, Real.sq_sqrt hb]; norm_num
  rw [h3]
  nlinarith

/-- **The check term**: `c √a ≤ (13/5) √a + (73/25) (a² b k)^{1/6}`, from `c² ≤ (27/4)(r̂/s)`
and `s = r̂` or `a r̂² ≤ s³ b`, with `r̂ ≤ 2k`. -/
private lemma bb_c_sqrt_a_le {c a b k s rh : ℝ} (hc0 : 0 ≤ c) (ha : 1 ≤ a) (hb : 0 < b)
    (hk : 0 ≤ k) (hs : 1 ≤ s) (hr : 1 ≤ rh) (hrk : rh ≤ 2 * k)
    (hc : c ^ 2 ≤ 27 / 4 * (rh / s)) (hcase : s = rh ∨ a * rh ^ 2 ≤ s ^ 3 * b) :
    c * Real.sqrt a ≤ 13 / 5 * Real.sqrt a + 73 / 25 * (a ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by
  have hY0 : 0 ≤ (a ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by positivity
  have hsa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  rcases hcase with h | h
  · rw [h, div_self (by positivity)] at hc
    have h1 : c * Real.sqrt a ≤ 13 / 5 * Real.sqrt a := by
      apply bb_le_of_pow_le (n := 2) (by positivity) (by positivity) (by norm_num)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    linarith
  · have hs0 : 0 < s := by linarith
    have hp : c ^ 2 * a * s ≤ 27 / 4 * a * rh := by
      have h1 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ a * s)
      have h2 : 27 / 4 * (rh / s) * (a * s) = 27 / 4 * a * rh := by field_simp
      nlinarith
    have hp3 : (c ^ 2 * a) ^ 3 * s ^ 3 ≤ (27 / 4) ^ 3 * a ^ 3 * rh ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hp 3
      calc (c ^ 2 * a) ^ 3 * s ^ 3 = (c ^ 2 * a * s) ^ 3 := by ring
        _ ≤ (27 / 4 * a * rh) ^ 3 := h1
        _ = (27 / 4) ^ 3 * a ^ 3 * rh ^ 3 := by ring
    have hq : (c ^ 2 * a) ^ 3 * (a * rh ^ 2) ≤ (27 / 4) ^ 3 * a ^ 2 * rh * b * (a * rh ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (c ^ 2 * a) ^ 3)
      have h2 := mul_le_mul_of_nonneg_right hp3 hb.le
      calc (c ^ 2 * a) ^ 3 * (a * rh ^ 2) ≤ (c ^ 2 * a) ^ 3 * (s ^ 3 * b) := h1
        _ = (c ^ 2 * a) ^ 3 * s ^ 3 * b := by ring
        _ ≤ (27 / 4) ^ 3 * a ^ 3 * rh ^ 3 * b := h2
        _ = (27 / 4) ^ 3 * a ^ 2 * rh * b * (a * rh ^ 2) := by ring
    have hq' : (c ^ 2 * a) ^ 3 ≤ (27 / 4) ^ 3 * a ^ 2 * rh * b :=
      le_of_mul_le_mul_right hq (by positivity)
    have h1 : c * Real.sqrt a ≤ 73 / 25 * (a ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by
      apply bb_le_of_pow_le (n := 6) (by positivity) (by positivity) (by norm_num)
      rw [mul_pow, mul_pow, bb_rpow_sixth_pow (by positivity)]
      have h2 : Real.sqrt a ^ 6 = a ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by linarith)]
      rw [h2]
      have h3 : c ^ 6 * a ^ 3 = (c ^ 2 * a) ^ 3 := by ring
      rw [h3]
      have h4 : (27 / 4) ^ 3 * a ^ 2 * rh * b ≤ (27 / 4) ^ 3 * a ^ 2 * (2 * k) * b := by
        gcongr
      have h6 : 0 ≤ a ^ 2 * b * k := by positivity
      have h7 : (2 : ℝ) * (27 / 4) ^ 3 ≤ (73 / 25) ^ 6 := by norm_num
      calc (c ^ 2 * a) ^ 3 ≤ (27 / 4) ^ 3 * a ^ 2 * rh * b := hq'
        _ ≤ (27 / 4) ^ 3 * a ^ 2 * (2 * k) * b := h4
        _ = (2 * (27 / 4) ^ 3) * (a ^ 2 * b * k) := by ring
        _ ≤ (73 / 25) ^ 6 * (a ^ 2 * b * k) := mul_le_mul_of_nonneg_right h7 h6
    linarith

/-- **The setup term**: `s g ≤ 2 (a² b k)^{1/6} + 2 √b`, from `g² ≤ 2 b/r̂`,
`(s - 1)³ b ≤ a r̂²` and `r̂ ≤ 2k`. -/
private lemma bb_sg_le {g a b k s rh : ℝ} (hg0 : 0 ≤ g) (hb : 0 < b)
    (hk : 0 ≤ k) (hs : 1 ≤ s) (hr : 1 ≤ rh) (hrk : rh ≤ 2 * k)
    (hg : g ^ 2 ≤ 2 * (b / rh)) (hs3 : (s - 1) ^ 3 * b ≤ a * rh ^ 2) :
    s * g ≤ 2 * (a ^ 2 * b * k) ^ ((1 : ℝ) / 6) + 2 * Real.sqrt b := by
  have hr0 : 0 < rh := by linarith
  have hgr : g ^ 2 * rh ≤ 2 * b := by
    have h1 := mul_le_mul_of_nonneg_right hg hr0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hr0.ne'] at h1
  have hgb : g ≤ 2 * Real.sqrt b := by
    apply bb_le_of_pow_le (n := 2) hg0 (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hb.le]
    nlinarith
  have hw0 : 0 ≤ s - 1 := by linarith
  have hsg : (s - 1) * g ≤ 2 * (a ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by
    apply bb_le_of_pow_le (n := 6) (by positivity) (by positivity) (by norm_num)
    rw [mul_pow, mul_pow, bb_rpow_sixth_pow (by positivity)]
    have h1 : ((s - 1) ^ 3 * b) ^ 2 ≤ (a * rh ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hs3 2
    have h2 : (g ^ 2 * rh) ^ 3 ≤ (2 * b) ^ 3 := pow_le_pow_left₀ (by positivity) hgr 3
    have h3 : (s - 1) ^ 6 * g ^ 6 * (b ^ 2 * rh ^ 3) ≤ 8 * a ^ 2 * rh * b * (b ^ 2 * rh ^ 3) := by
      calc (s - 1) ^ 6 * g ^ 6 * (b ^ 2 * rh ^ 3)
          = ((s - 1) ^ 3 * b) ^ 2 * (g ^ 2 * rh) ^ 3 := by ring
        _ ≤ (a * rh ^ 2) ^ 2 * (2 * b) ^ 3 := by gcongr
        _ = 8 * a ^ 2 * rh * b * (b ^ 2 * rh ^ 3) := by ring
    have h4 : (s - 1) ^ 6 * g ^ 6 ≤ 8 * a ^ 2 * rh * b :=
      le_of_mul_le_mul_right h3 (by positivity)
    have h5 : 8 * a ^ 2 * rh * b ≤ 8 * a ^ 2 * (2 * k) * b := by gcongr
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) hb.le) hk]
  nlinarith

/-- **The check length**: `checkLen a ε ≤ 3 ^ checkLevels ε (8 √a + 4)` for `0 < a`. -/
private lemma bb_checkLen_le {a : ℕ} (ha : 0 < a) (ε : ℝ) :
    (checkLen a ε : ℝ) ≤ (3 : ℝ) ^ checkLevels ε * (8 * Real.sqrt a + 4) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hu : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
  have he1 : 1 ≤ ⌈Real.sqrt a⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h1 : ((⌈Real.sqrt a⌉₊ : ℕ) : ℝ) < Real.sqrt a + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨e, he⟩ : ∃ e, ⌈Real.sqrt a⌉₊ = e + 1 := ⟨⌈Real.sqrt a⌉₊ - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, 3 ^ checkLevels ε = q + 1 :=
    ⟨3 ^ checkLevels ε - 1, by have := Nat.one_le_pow (checkLevels ε) 3 (by norm_num); omega⟩
  rw [he] at h1
  push_cast at h1
  have h2 : checkLen a ε = 8 * (q + 1) * e + 4 * (q + 1) := by
    unfold checkLen; rw [he, hq]; simp only [Nat.add_sub_cancel]; ring
  have h3 : (3 : ℝ) ^ checkLevels ε = (q : ℝ) + 1 := by exact_mod_cast hq
  rw [h2, h3]
  push_cast
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

/-! ## One walk run and the base budget -/

/-- **Assembly of one walk run**: the setup, update and check terms against
`6·10¹⁰ (√a + √b + Y)(1 + L)`. -/
private lemma bb_assemble {P Q s g c d C sa sb Y L : ℝ} (hQ0 : 0 ≤ Q) (hc0 : 0 ≤ c)
    (hsg0 : 0 ≤ s * g) (hcdg0 : 0 ≤ c * d * g) (hsa : 1 ≤ sa) (hsb : 0 ≤ sb)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hP : P ≤ 1300 * (1 + L)) (hQ : Q ≤ 310 * (1 + L))
    (hE1 : c * d * g ≤ 26 / 5 * sb) (hE2 : c * sa ≤ 13 / 5 * sa + 73 / 25 * Y)
    (hE3 : s * g ≤ 2 * Y + 2 * sb) (hC : C ≤ Q * (8 * sa + 4)) :
    110 * (s * (P * g)) + 4490640 * (c * (d * (P * g) + C)) ≤
      6 * 10 ^ 10 * (sa + sb + Y) * (1 + L) := by
  have hL1 : 0 ≤ 1 + L := by linarith
  have hcC : c * C ≤ 12 * (310 * (1 + L)) * (13 / 5 * sa + 73 / 25 * Y) := by
    calc c * C ≤ c * (Q * (8 * sa + 4)) := mul_le_mul_of_nonneg_left hC hc0
      _ ≤ c * (Q * (12 * sa)) := by gcongr; linarith
      _ = 12 * Q * (c * sa) := by ring
      _ ≤ 12 * (310 * (1 + L)) * (13 / 5 * sa + 73 / 25 * Y) := by gcongr
  have h1 : 110 * P * (s * g) ≤ 110 * (1300 * (1 + L)) * (2 * Y + 2 * sb) :=
    mul_le_mul (by linarith) hE3 hsg0 (by positivity)
  have h2 : 4490640 * P * (c * d * g) ≤ 4490640 * (1300 * (1 + L)) * (26 / 5 * sb) :=
    mul_le_mul (by linarith) hE1 hcdg0 (by positivity)
  have h3 := mul_nonneg hL1 (by linarith : (0 : ℝ) ≤ sa)
  have h4 := mul_nonneg hL1 hsb
  have h5 := mul_nonneg hL1 hY
  calc 110 * (s * (P * g)) + 4490640 * (c * (d * (P * g) + C))
      = 110 * P * (s * g) + 4490640 * P * (c * d * g) + 4490640 * (c * C) := by ring
    _ ≤ 110 * (1300 * (1 + L)) * (2 * Y + 2 * sb) + 4490640 * (1300 * (1 + L)) * (26 / 5 * sb)
        + 4490640 * (12 * (310 * (1 + L)) * (13 / 5 * sa + 73 / 25 * Y)) := by linarith
    _ ≤ 6 * 10 ^ 10 * (sa + sb + Y) * (1 + L) := by nlinarith

/-- **One walk run**: `bipWalkBudget a b s r̂ ≤ 6·10¹⁰ (√a + √b + (a² b k)^{1/6})
(1 + ln(a + b + 1))` for `s = bipS a b r̂` and `1 ≤ r̂ ≤ 2 min(k, b)`. -/
private lemma bb_walk_le {a b k rh : ℕ} (ha : 0 < a) (hr : 1 ≤ rh) (hrk : rh ≤ 2 * k)
    (hrb : rh ≤ 2 * b) :
    (bipWalkBudget a b (bipS a b rh) rh : ℝ) ≤
      6 * 10 ^ 10 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
        (1 + Real.log (a + b + 1)) := by
  have hb : 0 < b := by omega
  obtain ⟨hs1, hsr, hcase, hs3⟩ := bb_bipS_facts (a := a) hb hr
  set s := bipS a b rh with hs_def
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hr1 : (1 : ℝ) ≤ rh := by exact_mod_cast hr
  have hrk' : (rh : ℝ) ≤ 2 * k := by exact_mod_cast hrk
  have hcase' : (s : ℝ) = rh ∨ (a : ℝ) * rh ^ 2 ≤ (s : ℝ) ^ 3 * b := by
    rcases hcase with h | h
    · left; exact_mod_cast h
    · right; exact h
  have hP := bb_prep_pow_le ha hs1 hsr hrb
  have hQ := bb_check_pow_le ha hs1 hsr hrb
  have hc := bb_c_sq_le hs1 hsr
  have hd := bb_d_sq_le hs1
  have hg := bb_g_sq_le hr hrb
  have hC := bb_checkLen_le ha (bipEta s rh)
  push_cast at hP hQ hg
  have hL0 : 0 ≤ Real.log (a + b + 1) := Real.log_nonneg (by linarith)
  have hE1 := bb_cdg_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by linarith)
    (by linarith) hb0.le hc hd hg
  have hE2 := bb_c_sqrt_a_le (Nat.cast_nonneg _) ha1 hb0 (Nat.cast_nonneg _) hs1' hr1 hrk' hc
    hcase'
  have hE3 := bb_sg_le (by positivity) hb0 (Nat.cast_nonneg _) hs1' hr1 hrk' hg hs3
  have hkey := bb_assemble (by positivity) (Nat.cast_nonneg _) (by positivity) (by positivity)
    (by rw [Real.one_le_sqrt]; exact ha1) (Real.sqrt_nonneg _) (by positivity)
    hL0 hP hQ hE1 hE2 hE3 hC
  have heq : (bipWalkBudget a b s rh : ℝ) =
      110 * ((s : ℝ) * ((3 : ℝ) ^ prepLevels (bipEta s rh / s) * (2 * (prepIters b rh : ℝ) + 1)))
        + 4490640 * ((⌈1 / Real.sqrt (bipMass s rh)⌉₊ : ℝ) * ((⌈Real.sqrt s⌉₊ : ℝ) *
          ((3 : ℝ) ^ prepLevels (bipEta s rh / s) * (2 * (prepIters b rh : ℝ) + 1)) +
            (checkLen a (bipEta s rh) : ℝ))) := by
    unfold bipWalkBudget prepBudget; push_cast; ring
  rw [heq]
  exact hkey

/-- The base budget in closed form. -/
private theorem bb_bip_base_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (bipBaseBudget a b k : ℝ) ≤
      2 * 10 ^ 11 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
        (1 + Real.log (a + b + 1)) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hsa : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
  have hsb := Real.sqrt_nonneg (b : ℝ)
  have hY : 0 ≤ ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by positivity
  have hL : 0 ≤ Real.log (a + b + 1) := Real.log_nonneg (by linarith)
  set X := Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) with hX_def
  set L := Real.log (a + b + 1) with hL_def
  have hXL : 0 ≤ X * (1 + L) := mul_nonneg (by linarith) (by linarith)
  have hcount : (labelCountBudget b (1 / 10) : ℝ) ≤ 30000 * X * (1 + L) := by
    have h1 := labelCountBudget_le b (ε := 1 / 10) (by norm_num) (by norm_num)
    have h2 : Real.log (1 / (1 / 10)) ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (x := 1 / (1 / 10)) (by norm_num)
      norm_num at this ⊢; linarith
    have h3 : 3000 * (Real.sqrt b + 1) * (1 + Real.log (1 / (1 / 10))) ≤
        3000 * (Real.sqrt b + 1) * 10 := by
      gcongr; linarith
    have h4 : Real.sqrt b + 1 ≤ X := by linarith
    nlinarith
  have hsup : (((Finset.Icc 1 (2 * min k b)).sup
      fun rh => bipWalkBudget a b (bipS a b rh) rh : ℕ) : ℝ) ≤ 6 * 10 ^ 10 * X * (1 + L) := by
    rcases (Finset.Icc 1 (2 * min k b)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty]
      simp only [bot_eq_zero', Nat.cast_zero]
      positivity
    · obtain ⟨rh, hrh, heq⟩ :=
        Finset.exists_mem_eq_sup _ h (fun rh => bipWalkBudget a b (bipS a b rh) rh)
      rw [heq]
      rw [Finset.mem_Icc] at hrh
      exact bb_walk_le ha hrh.1 (by omega) (by omega)
  unfold bipBaseBudget
  push_cast
  linarith

/-- The base budget in closed form. -/
private theorem bip_base_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (bipBaseBudget a b k : ℝ) ≤
      2 * 10 ^ 11 * (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
        (1 + Real.log (a + b + 1)) := by
  exact bb_bip_base_le ha hb k

/-! ## Generic facts about realized laws -/

/-- Padding a realization to a larger budget (a copy of the library's private padding lemma). -/
private lemma ba_realizes_mono {O : Type} [DecidableEq O] {q q' : ℕ}
    {P : (V → Bool) → O → ℝ} (h : Realizes (id : (V → Bool) → V → Bool) q P) (hq : q ≤ q') :
    Realizes (id : (V → Bool) → V → Bool) q' P := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  refine ⟨CtrlWork V W, inferInstance, inferInstance, padAlg A q (q' - q), fun x o => ?_⟩
  have h1 := padAlg_prob A q (q' - q) (id x) o
  rw [show q + (q' - q) = q' by omega] at h1
  rw [h1, hA]

/-- A constant Boolean law needs no queries. -/
private lemma ba_realizes_const (c : Bool) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ o => if o = c then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, constAlg V Bool c, fun x o => ?_⟩
  simp only [QAlg.prob, constAlg]
  simp [eq_comm]

/-- A realized Boolean law sums to one. -/
private lemma ba_bool_sum {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) (x : V → Bool) :
    P x true + P x false = 1 := by
  obtain ⟨W, hW, hW', A, hA⟩ := h
  have h1 := A.sum_prob (id x) q
  rw [Fintype.sum_bool, hA, hA] at h1
  exact h1

/-- The OR of three independent runs of a Boolean test rejects iff all three runs reject. -/
private lemma ba_or3 {q : ℕ} {P : (V → Bool) → Bool → ℝ}
    (h : Realizes (id : (V → Bool) → V → Bool) q P) :
    ∃ T : (V → Bool) → Bool → ℝ, Realizes (id : (V → Bool) → V → Bool) (3 * q) T ∧
      ∀ x, T x false = P x false ^ 3 := by
  have h3 := ((h.pair h).pair h).map (fun o : (Bool × Bool) × Bool => o.1.1 || o.1.2 || o.2)
  rw [show 3 * q = q + q + q by ring]
  refine ⟨_, h3, fun x => ?_⟩
  simp [Finset.sum_filter, Fintype.sum_prod_type]
  ring

/-- Marginalizing the first stage of an adaptive run. -/
private lemma ba_sum_snd {n : ℕ} (F : Fin n → Bool → ℝ) (o : Bool) :
    ∑ p ∈ univ.filter (fun p : Fin n × Bool => p.2 = o), F p.1 p.2 = ∑ i, F i o := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases o <;> simp

/-- Averaging over a first stage that is good with probability `≥ 9/10`. -/
private lemma ba_avg_ge {n : ℕ} (p f : Fin n → ℝ) (G : Fin n → Prop) [DecidablePred G] {c : ℝ}
    (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (hG : ∀ i, G i → c ≤ f i)
    (hsum : 1 - 1 / 10 ≤ ∑ i, if G i then p i else 0) : 9 / 10 * c ≤ ∑ i, p i * f i := by
  calc 9 / 10 * c ≤ (∑ i, if G i then p i else 0) * c := by nlinarith
    _ = ∑ i, if G i then p i * c else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ i, p i * f i := Finset.sum_le_sum fun i _ => by
        split_ifs with hi
        · exact mul_le_mul_of_nonneg_left (hG i hi) (hp i)
        · exact mul_nonneg (hp i) (hf i)

/-! ## Facts about the graph -/

/-- The marked labels of `B`, two ways. -/
private lemma ba_inter_marked (B : Finset V) (x : V → Bool) : B ∩ marked x = markedIn B x := by
  ext v
  simp [markedIn, marked]

/-- A collision has a marked endpoint in `B`. -/
private lemma ba_card_pos (G : SimpleGraph V) (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) {x : V → Bool}
    (hx : HasCollision G x) : 0 < (markedIn B x).card := by
  obtain ⟨u, v, huv, hxu, hxv⟩ := hx
  rcases hAB u v huv with ⟨-, hv⟩ | ⟨hu, -⟩
  · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hxv⟩⟩
  · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hxu⟩⟩

/-! ## The base test -/

/-- The second stage of the base test for the estimate `r̂`: reject if `r̂ = 0`, accept if
`r̂ > 2 min(k, b)`, otherwise the OR of three walk runs. -/
private lemma ba_stage (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (k rh : ℕ) :
    ∃ T : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool)
        (3 * ((Finset.Icc 1 (2 * min k B.card)).sup fun rh =>
          bipWalkBudget A.card B.card (bipS A.card B.card rh) rh)) T ∧
      (rh = 0 → ∀ x, T x false = 1) ∧
      (2 * min k B.card < rh → ∀ x, T x true = 1) ∧
      (0 < rh → rh ≤ 2 * min k B.card → ∀ x, (markedIn B x).card ≤ 2 * rh →
        rh ≤ 2 * (markedIn B x).card →
        (HasCollision G x → 1 - (7 / 20) ^ 3 ≤ T x true) ∧
        (¬ HasCollision G x → (59 / 60) ^ 3 ≤ T x false)) := by
  by_cases h0 : rh = 0
  · exact ⟨_, ba_realizes_mono (ba_realizes_const false) (Nat.zero_le _),
      fun _ x => by simp, fun h => by omega, fun h => by omega⟩
  by_cases h1 : 2 * min k B.card < rh
  · exact ⟨_, ba_realizes_mono (ba_realizes_const true) (Nat.zero_le _),
      fun h => absurd h h0, fun _ x => by simp, fun _ h => by omega⟩
  push Not at h1
  have hs : 0 < bipS A.card B.card rh :=
    lt_min (Nat.pos_of_ne_zero h0) (lt_max_of_lt_left Nat.one_pos)
  have hsr : bipS A.card B.card rh ≤ rh := min_le_left _ _
  obtain ⟨W, hW, hWpos, hWneg⟩ := bip_walkTest G A B hAB hs hsr
  obtain ⟨T, hT, hTf⟩ := ba_or3 hW
  have hle : 3 * bipWalkBudget A.card B.card (bipS A.card B.card rh) rh ≤
      3 * ((Finset.Icc 1 (2 * min k B.card)).sup fun rh =>
          bipWalkBudget A.card B.card (bipS A.card B.card rh) rh) :=
    Nat.mul_le_mul_left 3 (Finset.le_sup
      (f := fun rh => bipWalkBudget A.card B.card (bipS A.card B.card rh) rh)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, h1⟩))
  refine ⟨T, ba_realizes_mono hT hle, fun h => absurd h h0, fun h => by omega,
    fun _ _ x hr1 hr2 => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hw := hWpos x hx hr1 hr2
    have hsum := ba_bool_sum hT x
    have hwsum := ba_bool_sum hW x
    have hw0 := hW.nonneg x false
    rw [hTf] at hsum
    have h7 : W x false ≤ 7 / 20 := by linarith
    have h73 : W x false ^ 3 ≤ (7 / 20) ^ 3 := pow_le_pow_left₀ hw0 h7 3
    linarith
  · rw [hTf]
    exact pow_le_pow_left₀ (by norm_num) (hWneg x hx hr1 hr2) 3

/-- **The base test**: error at most `1/6` with `bipBaseBudget` queries. -/
private lemma ba_base (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (k : ℕ) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipBaseBudget A.card B.card k) P ∧
      (∀ x, HasCollision G x → 5 / 6 ≤ P x true) ∧
      (∀ x, ¬ HasCollision G x → (B ∩ marked x).card ≤ k → 5 / 6 ≤ P x false) := by
  classical
  obtain ⟨C, hC, -, hCg⟩ := exists_count B (ε := 1 / 10) (by norm_num)
  choose T hT hT0 hTbig hTmid using fun rh : Fin (B.card + 1) => ba_stage G A B hAB k rh
  have hbind := (Realizes.bind (P₂ := fun rh x o => T rh x o) hC hT).map Prod.snd
  refine ⟨fun x o => ∑ rh, C x rh * T rh x o,
    hbind.congr fun x o => ba_sum_snd (fun rh o => C x rh * T rh x o) o, ?_, ?_⟩
  · intro x hx
    have hr := ba_card_pos G A B hAB hx
    have hav := ba_avg_ge (C x) (fun rh => T rh x true)
      (fun rh => CountGood (markedIn B x).card rh) (c := 1 - (7 / 20) ^ 3) (by norm_num)
      (hC.nonneg x) (fun rh => (hT rh).nonneg x true) ?_ (hCg x)
    · change 5 / 6 ≤ ∑ rh, C x rh * T rh x true
      linarith
    · intro rh hg
      obtain ⟨hg0, hg1, hg2, -⟩ := hg
      have hrh0 : 0 < (rh : ℕ) := Nat.pos_of_ne_zero fun h => by
        have := hg0.mp h
        omega
      by_cases hbig : 2 * min k B.card < rh
      · rw [hTbig rh hbig x]
        norm_num
      · exact (hTmid rh hrh0 (by omega) x hg1 hg2).1 hx
  · intro x hx hk
    have hrB : (markedIn B x).card ≤ B.card := Finset.card_filter_le _ _
    have hrk : (markedIn B x).card ≤ k := by
      rw [← ba_inter_marked]
      exact hk
    have hmin : (markedIn B x).card ≤ min k B.card := le_min hrk hrB
    have hav := ba_avg_ge (C x) (fun rh => T rh x false)
      (fun rh => CountGood (markedIn B x).card rh) (c := (59 / 60) ^ 3) (by norm_num)
      (hC.nonneg x) (fun rh => (hT rh).nonneg x false) ?_ (hCg x)
    · change 5 / 6 ≤ ∑ rh, C x rh * T rh x false
      nlinarith
    · intro rh hg
      obtain ⟨-, hg1, hg2, -⟩ := hg
      by_cases h0 : (rh : ℕ) = 0
      · rw [hT0 rh h0 x]
        norm_num
      · exact (hTmid rh (Nat.pos_of_ne_zero h0) (by omega) x hg1 hg2).2 hx

/-! ## Amplification and the budget -/

/-- `2/5 < ln(3/2)`. -/
private lemma ba_two_fifths_lt_log : 2 / 5 < Real.log (3 / 2) := by
  have h := Real.exp_bound (x := 2 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [(abs_le.mp h).2]

/-- The median error with `j = ⌈ln(1/ε)/ln(3/2)⌉`: `(2/3)^j / 3 ≤ ε`. -/
private lemma ba_reps_err {ε : ℝ} (hε0 : 0 < ε) :
    (2 / 3 : ℝ) ^ labelCountReps ε / 3 ≤ ε := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hj : Real.log (1 / ε) ≤ labelCountReps ε * Real.log (3 / 2) := by
    have := Nat.le_ceil (Real.log (1 / ε) / Real.log (3 / 2))
    rwa [div_le_iff₀ hlog] at this
  have h32 : 1 / ε ≤ (3 / 2 : ℝ) ^ labelCountReps ε := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact hj
  have hpow : (2 / 3 : ℝ) ^ labelCountReps ε = 1 / (3 / 2) ^ labelCountReps ε := by
    rw [one_div, ← inv_pow]
    norm_num
  rw [div_le_iff₀ hε0] at h32
  rw [hpow, div_div, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) (labelCountReps ε)]

/-- The number of median runs: `2j + 1 ≤ 5 (1 + ln(1/ε))`. -/
private lemma ba_reps_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * labelCountReps ε + 1 : ℝ) ≤ 5 * (1 + Real.log (1 / ε)) := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hc := ba_two_fifths_lt_log
  have h1 : (labelCountReps ε : ℝ) < Real.log (1 / ε) / Real.log (3 / 2) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hL (by linarith))
  have h2 : Real.log (1 / ε) / Real.log (3 / 2) ≤ 5 / 2 * Real.log (1 / ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The amplified base test fits in `bipartiteBudget`. -/
private lemma ba_budget_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    (2 * labelCountReps ε + 1) * bipBaseBudget a b k ≤ bipartiteBudget a b k ε := by
  have hbase := bip_base_le ha hb k
  have hj := ba_reps_le hε0 hε1
  have hX : 0 ≤ Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6) := by
    positivity
  have hL : 0 ≤ 1 + Real.log (a + b + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ a + b + 1 by
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
    linarith
  unfold bipartiteBudget
  refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
  push_cast
  calc (2 * (labelCountReps ε : ℝ) + 1) * (bipBaseBudget a b k : ℝ)
      ≤ (5 * (1 + Real.log (1 / ε))) * (2 * 10 ^ 11 *
          (Real.sqrt a + Real.sqrt b + ((a : ℝ) ^ 2 * b * k) ^ ((1 : ℝ) / 6)) *
          (1 + Real.log (a + b + 1))) :=
        mul_le_mul hj hbase (Nat.cast_nonneg _) (by linarith [hj])
    _ = _ := by ring

/-- **The bipartite collision test** (`exists_bipartiteTest`). -/
private theorem ba_exists_bipartiteTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipartiteBudget A.card B.card k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (B ∩ marked x).card ≤ k)
        ε := by
  by_cases htriv : A.card = 0 ∨ B.card = 0 ∨ 1 ≤ ε
  · refine ⟨_, ba_realizes_mono (ba_realizes_const false) (Nat.zero_le _), fun x hx => ?_,
      fun x _ => ?_⟩
    · rcases htriv with h | h | h
      · have := ba_card_pos G B A (fun u v huv => (hAB u v huv).symm) hx
        have := Finset.card_le_card (Finset.filter_subset (fun i => x i = true) A)
        change 0 < (A.filter fun i => x i = true).card at *
        omega
      · have := ba_card_pos G A B hAB hx
        have := Finset.card_le_card (Finset.filter_subset (fun i => x i = true) B)
        change 0 < (B.filter fun i => x i = true).card at *
        omega
      · simp only [Bool.true_eq_false, ↓reduceIte]
        linarith
    · simp only [↓reduceIte]
      linarith
  push Not at htriv
  obtain ⟨ha, hb, hε1⟩ := htriv
  obtain ⟨Pb, hPb, hpos, hneg⟩ := ba_base G A B hAB k
  classical
  set I : (V → Bool) → Bool → Prop := fun x o =>
    (HasCollision G x → o = true) ∧ (¬ HasCollision G x ∧ (B ∩ marked x).card ≤ k → o = false)
    with hIdef
  have hI : ∀ x a b c, I x a → I x c → a ≤ b → b ≤ c → I x b := by
    intro x a b c ha hc hab hbc
    cases a <;> cases b <;> cases c <;>
      first | exact ha | exact hc | exact absurd hab (by decide) | exact absurd hbc (by decide)
  have hIP : ∀ x, 5 / 6 ≤ ∑ o, if I x o then Pb x o else 0 := by
    intro x
    rw [Fintype.sum_bool]
    by_cases hx : HasCollision G x
    · simpa [hIdef, hx] using hpos x hx
    · by_cases hk : (B ∩ marked x).card ≤ k
      · simpa [hIdef, hx, hk] using hneg x hx hk
      · simp [hIdef, hx, hk]
        linarith [ba_bool_sum hPb x]
  obtain ⟨P', hP', hgood⟩ := hPb.median I hI hIP (labelCountReps ε)
  have herr := ba_reps_err hε0
  refine ⟨P', ba_realizes_mono hP' (ba_budget_le (Nat.pos_of_ne_zero ha)
    (Nat.pos_of_ne_zero hb) k hε0 hε1.le), fun x hx => ?_, fun x hx => ?_⟩
  · have h := hgood x
    rw [Fintype.sum_bool] at h
    simp [hIdef, hx] at h
    linarith
  · have h := hgood x
    rw [Fintype.sum_bool] at h
    simp [hIdef, hx.1, hx.2] at h
    linarith

/-- **The bipartite collision test** [CGKLPZ26, Lemma 2.8]: if every edge of `G` joins `A` and
`B`, one algorithm with `bipartiteBudget |A| |B| k ε` queries accepts every positive input and
rejects every negative input with `|M ∩ B| ≤ k`, each with probability at least `1 − ε`. -/
theorem exists_bipartiteTest (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hAB : ∀ u v, G.Adj u v → u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ P : (V → Bool) → Bool → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (bipartiteBudget A.card B.card k ε) P ∧
      IsPromiseLaw P (HasCollision G) (fun x => ¬ HasCollision G x ∧ (B ∩ marked x).card ≤ k)
        ε := by
  exact ba_exists_bipartiteTest G A B hAB k hε0

end QuantumQueryProblems.GraphCollision.Upper
