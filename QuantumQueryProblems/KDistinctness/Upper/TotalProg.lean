import QuantumQueryProblems.KDistinctness.Upper.Sampling
import QuantumQueryComplexity.Quantum.Mixture

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# k-distinctness upper bound: the random-restriction program

The total-function algorithm on `Fin n` as a library `Prog` (formalization plan, "The total
function (random restriction)").

**Sampling.** A classical random choice costs no queries: every distribution on a finite type is the
law of a zero-query mixture of constant algorithms (`realizes_const_law`, from the library's
`mixAlg`). At scale `i` the program samples `T ⊆ Fin n`, keeping every index independently with
probability `2^{−i}` (`selP`, `Sampling.lean`).

**The program.** `scaleStep hk i rest`: sample `T` at scale `i`; if `T` is nonempty and
`|T| 2^i ≤ M n` with `M = 8^{k+1}` (`Capped`), run the promise decision algorithm of
`theorem_8_kBounded` on the restriction `x ∘ enum T`, amplified to error `2^{−s}` with
`s = sRound k (i + k + 1) = 4k + 2i + 6` (the KU4 test law `testLaw`, moved to the full input by
`Realizes.reindex`), and return `true` if it accepts; otherwise continue with `rest`. A sweep runs
the scales `0, …, n` in order (`scales`), and `totalProg hk J` runs `J` sweeps, then returns
`false`. The algorithm uses `J = 2^{3k+5}` sweeps.

**Negative inputs** (`totalProg_true_le`). Every restriction of a negative input is negative and
`KBounded k`, so each test accepts with probability at most `2^{−(4k+2i+6)}`; a sweep adds at most
`2^{−(4k+5)}`, and `J` sweeps at most `2^{−k} ≤ 1/4`.

**Positive inputs** (`totalProg_false_le`). At the scale `i₀ ≤ n` of `exists_scale_goodCap` the
sample is good (the restriction is a positive `KBounded k` input) and capped with probability at
least `2^{−3k−3}`; the test then accepts with probability at least `1/2`. Every sweep draws fresh
samples (each call's law is conditional on the earlier outcomes), so a sweep that reaches its end
does so with probability at most `1 − 2^{−3k−4}` whatever happened before, and the program rejects
with probability at most `(1 − 2^{−3k−4})^J ≤ 1/(1 + 2) = 1/3`.

**Cost** (`totalProg_budget_le`). A test at scale `i` costs at most
`4 s_i ⌊8192(1 + C_k |T|^β)⌋ ≤ 65536 C_k s_i (M n 2^{−i})^β`. With the potential
`g_i = 16k + 48 + 8i`, `s_i + (3/4) g_{i+1} = g_i` and `(1/2)^β ≤ 3/4` (`β ≥ 1/2`), a sweep costs at
most `65536 C_k g_0 (M n)^β`, and the program at most
`2^{3k+5} · 65536 · (16k + 48) · 8^{k+1} C_k n^β ≤ 2^{7k+30} C_k n^β ≤ 2^60 · 128^k C_k n^β`, the
frozen `C'_k n^β` of `Restriction.lean`, which compiles the program (`Prog.realizes`) and pads it to
exactly `⌈C'_k n^β⌉`.
-/

namespace QuantumQueryProblems.KDistinctness.Upper

open QuantumQueryComplexity Finset

/-! ## Zero-query sampling -/

/-- **A classical random choice costs no queries**: every distribution on a finite type is the
outcome law of a zero-query algorithm (a mixture of constant algorithms). -/
theorem realizes_const_law {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {O : Type} [Fintype O] [DecidableEq O] (μ : O → ℝ) (hμ : ∀ o, 0 ≤ μ o)
    (hsum : ∑ o, μ o = 1) : Realizes (id : (ι → σ) → ι → σ) 0 fun _ o => μ o := by
  refine ⟨Σ _ : O, Unit, inferInstance, inferInstance,
    mixAlg μ hμ hsum (fun o => constAlg ι σ o), fun a o => ?_⟩
  rw [mixAlg_prob]
  have h : ∀ ω, (constAlg ι σ ω).prob (id a) 0 o = if o = ω then 1 else 0 := fun ω => by
    simp only [QAlg.prob, constAlg]
    simp [eq_comm]
  simp only [h, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  simp

variable {n k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Independent sampling at scale `i` is realized with no queries. -/
theorem realizes_selP (n i : ℕ) :
    Realizes (id : (Fin n → σ) → Fin n → σ) 0 fun _ T => selP n ((1 / 2) ^ i) T :=
  realizes_const_law (fun T => selP n ((1 / 2) ^ i) T)
    (selP_nonneg (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) (sum_selP _)

/-! ## The program -/

/-- The size cap factor `M = 8^{k+1}`. -/
def capM (k : ℕ) : ℕ := 8 ^ (k + 1)

/-- The number of sweeps `J = 2^{3k+5}`. -/
def numSweeps (k : ℕ) : ℕ := 2 ^ (3 * k + 5)

/-- The round index of the test at scale `i`: `i + k + 1`, so that its amplification level is
`sRound k (i + k + 1) = 4k + 2i + 6`. -/
def tScale (k i : ℕ) : ℕ := i + k + 1

/-- The samples tested at scale `i`: nonempty, and `|T| 2^i ≤ M n`. -/
def Capped (k i : ℕ) (T : Finset (Fin n)) : Prop := T.Nonempty ∧ T.card * 2 ^ i ≤ capM k * n

instance (k i : ℕ) : DecidablePred (Capped (n := n) k i) := fun T => by
  unfold Capped; infer_instance

/-- **One scale**: sample `T` at scale `i`; if it is capped, test the restriction to `T` and accept
if the test accepts; otherwise, or if the test rejects, continue with `rest`. -/
noncomputable def scaleStep (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) :
    Prog (Fin n) σ Bool :=
  Prog.call (Finset (Fin n)) 0 (fun _ T => selP n ((1 / 2) ^ i) T) (realizes_selP n i) fun T =>
    if Capped k i T then
      Prog.call Bool (4 * sRound k (tScale k i) * promiseBudget k T.card)
        (fun x b => testLaw hk T.card (tScale k i) (x ∘ enum T) b)
        ((testLaw_spec hk T.card (tScale k i)).1.reindex (enum T))
        fun b => if b then Prog.ret true else rest
    else rest

/-- **The scales `i, …, i + m − 1`**, then `rest`. -/
noncomputable def scales (hk : 2 ≤ k) (rest : Prog (Fin n) σ Bool) :
    ℕ → ℕ → Prog (Fin n) σ Bool
  | 0, _ => rest
  | m + 1, i => scaleStep hk i (scales hk rest m (i + 1))

/-- **The total-function program**: `j` sweeps over the scales `0, …, n`, then reject. -/
noncomputable def totalProg (hk : 2 ≤ k) : ℕ → Prog (Fin n) σ Bool
  | 0 => Prog.ret false
  | j + 1 => scales hk (totalProg hk j) (n + 1) 0

/-! ## Laws -/

theorem law_scaleStep_false (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) (x : Fin n → σ) :
    (scaleStep hk i rest).law x false = ∑ T, selP n ((1 / 2) ^ i) T *
      (if Capped k i T then testLaw hk T.card (tScale k i) (x ∘ enum T) false * rest.law x false
        else rest.law x false) := by
  unfold scaleStep
  rw [Prog.law_call]
  refine sum_congr rfl fun T _ => ?_
  congr 1
  split_ifs
  · rw [Prog.law_call, Fintype.sum_bool]
    simp [Prog.law]
  · rfl

theorem law_scaleStep_true (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) (x : Fin n → σ) :
    (scaleStep hk i rest).law x true = ∑ T, selP n ((1 / 2) ^ i) T *
      (if Capped k i T then testLaw hk T.card (tScale k i) (x ∘ enum T) true
          + testLaw hk T.card (tScale k i) (x ∘ enum T) false * rest.law x true
        else rest.law x true) := by
  unfold scaleStep
  rw [Prog.law_call]
  refine sum_congr rfl fun T _ => ?_
  congr 1
  split_ifs
  · rw [Prog.law_call, Fintype.sum_bool]
    simp [Prog.law]
  · rfl

/-- The test laws are probabilities: `P(false) ≤ 1`. -/
theorem testLaw_false_le (hk : 2 ≤ k) (m t : ℕ) (y : Fin m → σ) :
    0 ≤ testLaw hk m t y false ∧ testLaw hk m t y false ≤ 1 := by
  have hspec := testLaw_spec (σ := σ) hk m t
  have hs := hspec.2.1 y
  rw [Fintype.sum_bool] at hs
  have h1 := hspec.1.nonneg y true
  exact ⟨hspec.1.nonneg y false, by linarith⟩

/-- A restriction of a negative input is negative. -/
theorem kdFun_restrict_eq_false {x : Fin n → σ} (hx : kdFun k x = false) (T : Finset (Fin n)) :
    kdFun k (x ∘ enum T) = false := by
  cases h : kdFun k (x ∘ enum T)
  · rfl
  · obtain ⟨M, -, hcard, hc⟩ := kdFun_enum_eq_true_iff.mp h
    rw [kdFun_eq_true_of_card hcard hc] at hx
    exact absurd hx (by decide)

/-! ## Negative inputs -/

/-- `δ_i = 2^{−(4k+2i+6)} ≤ 2^{−(4k+6)} 2^{−i}`. -/
theorem delta_le (k i : ℕ) :
    (1 / 2 : ℝ) ^ sRound k (tScale k i) ≤ (1 / 2) ^ (4 * k + 6) * (1 / 2) ^ i := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold sRound tScale; omega)

/-- **One scale on a negative input** accepts with probability at most `δ_i` more than `rest`. -/
theorem scaleStep_true_le (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) {x : Fin n → σ}
    (hx : kdFun k x = false) :
    (scaleStep hk i rest).law x true ≤ (1 / 2) ^ sRound k (tScale k i) + rest.law x true := by
  rw [law_scaleStep_true]
  set δ : ℝ := (1 / 2) ^ sRound k (tScale k i) with hδ
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 := Prog.law_nonneg x rest true
  have hpt : ∀ T : Finset (Fin n), (if Capped k i T then
        testLaw hk T.card (tScale k i) (x ∘ enum T) true
          + testLaw hk T.card (tScale k i) (x ∘ enum T) false * rest.law x true
      else rest.law x true) ≤ δ + rest.law x true := by
    intro T
    split_ifs
    · have hspec := testLaw_spec (σ := σ) hk T.card (tScale k i)
      have hyb : KBounded k (x ∘ enum T) :=
        (kBounded_of_kdFun_eq_false hx).comp _ (enum_injective T)
      have hcorr := hspec.2.2 _ hyb
      rw [kdFun_restrict_eq_false hx T] at hcorr
      have hs := hspec.2.1 (x ∘ enum T)
      rw [Fintype.sum_bool] at hs
      obtain ⟨-, hf1⟩ := testLaw_false_le hk T.card (tScale k i) (x ∘ enum T)
      nlinarith [mul_le_mul_of_nonneg_right hf1 hr0]
    · have : (0 : ℝ) ≤ δ := by positivity
      linarith
  calc _ ≤ ∑ T : Finset (Fin n), selP n ((1 / 2) ^ i) T * (δ + rest.law x true) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (selP_nonneg hp0 hp1 T)
    _ = δ + rest.law x true := by rw [← sum_mul, sum_selP, one_mul]

/-- **The scales on a negative input** add at most `2 · 2^{−(4k+6)} 2^{−i}`. -/
theorem scales_true_le (hk : 2 ≤ k) (rest : Prog (Fin n) σ Bool) {x : Fin n → σ}
    (hx : kdFun k x = false) :
    ∀ m i, (scales hk rest m i).law x true
      ≤ 2 * (1 / 2) ^ (4 * k + 6) * (1 / 2) ^ i + rest.law x true := by
  intro m
  induction m with
  | zero =>
    intro i
    have : (0 : ℝ) ≤ 2 * (1 / 2) ^ (4 * k + 6) * (1 / 2) ^ i := by positivity
    simp only [scales]
    linarith
  | succ m ih =>
    intro i
    simp only [scales]
    have h1 := scaleStep_true_le hk i (scales hk rest m (i + 1)) hx
    have h2 := ih (i + 1)
    have h3 := delta_le k i
    rw [pow_succ (1 / 2 : ℝ) i] at h2
    linarith

/-- **Negative inputs**: `j` sweeps accept with probability at most `j 2^{−(4k+5)}`. -/
theorem totalProg_true_le (hk : 2 ≤ k) {x : Fin n → σ} (hx : kdFun k x = false) :
    ∀ j, (totalProg hk j).law x true ≤ j * (1 / 2) ^ (4 * k + 5) := by
  intro j
  induction j with
  | zero => simp [totalProg, Prog.law]
  | succ j ih =>
    simp only [totalProg]
    have h := scales_true_le hk (totalProg hk j) hx (n + 1) 0
    rw [pow_zero, mul_one, show 4 * k + 6 = (4 * k + 5) + 1 by ring, pow_succ] at h
    push_cast
    linarith

/-! ## Positive inputs -/

/-- One scale never makes rejection more likely than `rest` does. -/
theorem scaleStep_false_le (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) (x : Fin n → σ)
    {B : ℝ} (hB : rest.law x false ≤ B) : (scaleStep hk i rest).law x false ≤ B := by
  rw [law_scaleStep_false]
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 := Prog.law_nonneg x rest false
  have hpt : ∀ T : Finset (Fin n), (if Capped k i T then
        testLaw hk T.card (tScale k i) (x ∘ enum T) false * rest.law x false
      else rest.law x false) ≤ B := by
    intro T
    split_ifs
    · obtain ⟨hf0, hf1⟩ := testLaw_false_le hk T.card (tScale k i) (x ∘ enum T)
      nlinarith [mul_le_mul_of_nonneg_right hf1 hr0]
    · exact hB
  calc _ ≤ ∑ T : Finset (Fin n), selP n ((1 / 2) ^ i) T * B :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (selP_nonneg hp0 hp1 T)
    _ = B := by rw [← sum_mul, sum_selP, one_mul]

/-- **One good scale**: if the sample is good and capped with probability at least `2^{−3k−3}`,
the scale reaches `rest` with probability at most `1 − 2^{−3k−4}`. -/
theorem scaleStep_false_good (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) {x : Fin n → σ}
    {B : ℝ} (hB : rest.law x false ≤ B)
    (hgood : (1 / 2 : ℝ) ^ (3 * k + 3) ≤ ∑ T, selP n ((1 / 2) ^ i) T *
      (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0)) :
    (scaleStep hk i rest).law x false ≤ (1 - (1 / 2) ^ (3 * k + 4)) * B := by
  rw [law_scaleStep_false]
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 := Prog.law_nonneg x rest false
  have hB0 : 0 ≤ B := hr0.trans hB
  have hpt : ∀ T : Finset (Fin n), (if Capped k i T then
        testLaw hk T.card (tScale k i) (x ∘ enum T) false * rest.law x false
      else rest.law x false)
      ≤ B - B / 2 * (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0) := by
    intro T
    obtain ⟨hf0, hf1⟩ := testLaw_false_le hk T.card (tScale k i) (x ∘ enum T)
    by_cases hg : GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n
    · have hcap : Capped k i T := ⟨hg.1.nonempty (by omega), by unfold capM; exact hg.2⟩
      simp only [hcap, hg, and_self, ↓reduceIte]
      have hspec := testLaw_spec (σ := σ) hk T.card (tScale k i)
      have hcorr := hspec.2.2 _ (kBounded_restrict hg.1)
      rw [kdFun_restrict hg.1] at hcorr
      have hs := hspec.2.1 (x ∘ enum T)
      rw [Fintype.sum_bool] at hs
      have hδ : (1 / 2 : ℝ) ^ sRound k (tScale k i) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ sRound k (tScale k i) ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold sRound; omega)
          _ = 1 / 2 := pow_one _
      have hfalse : testLaw hk T.card (tScale k i) (x ∘ enum T) false ≤ 1 / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hfalse hr0]
    · simp only [hg, ↓reduceIte, mul_zero, sub_zero]
      split_ifs
      · nlinarith [mul_le_mul_of_nonneg_right hf1 hr0]
      · exact hB
  calc _ ≤ ∑ T : Finset (Fin n), selP n ((1 / 2) ^ i) T *
        (B - B / 2 * (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0)) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (selP_nonneg hp0 hp1 T)
    _ = B - B / 2 * ∑ T, selP n ((1 / 2) ^ i) T *
          (if GoodSet k x T ∧ T.card * 2 ^ i ≤ 8 ^ (k + 1) * n then 1 else 0) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_selP, one_mul, mul_sum]
        congr 1
        exact sum_congr rfl fun T _ => by ring
    _ ≤ B - B / 2 * (1 / 2) ^ (3 * k + 3) := by nlinarith
    _ = (1 - (1 / 2) ^ (3 * k + 4)) * B := by rw [pow_succ]; ring

/-- The scales never make rejection more likely than `rest` does. -/
theorem scales_false_le (hk : 2 ≤ k) (rest : Prog (Fin n) σ Bool) (x : Fin n → σ) {B : ℝ}
    (hB : rest.law x false ≤ B) : ∀ m i, (scales hk rest m i).law x false ≤ B := by
  intro m
  induction m with
  | zero => intro i; simpa only [scales] using hB
  | succ m ih =>
    intro i
    simp only [scales]
    exact scaleStep_false_le hk i _ x (ih (i + 1))

/-- **The scales through a good scale `i₀`** reach `rest` with probability at most
`1 − 2^{−3k−4}`. -/
theorem scales_false_good (hk : 2 ≤ k) (rest : Prog (Fin n) σ Bool) {x : Fin n → σ} {B : ℝ}
    (hB : rest.law x false ≤ B) {i₀ : ℕ}
    (hgood : (1 / 2 : ℝ) ^ (3 * k + 3) ≤ ∑ T, selP n ((1 / 2) ^ i₀) T *
      (if GoodSet k x T ∧ T.card * 2 ^ i₀ ≤ 8 ^ (k + 1) * n then 1 else 0)) :
    ∀ m i, i ≤ i₀ → i₀ < i + m →
      (scales hk rest m i).law x false ≤ (1 - (1 / 2) ^ (3 * k + 4)) * B := by
  intro m
  induction m with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    intro i h1 h2
    simp only [scales]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact scaleStep_false_good hk i _ (scales_false_le hk rest x hB m (i + 1)) hgood
    · exact scaleStep_false_le hk i _ x (ih (i + 1) (by omega) (by omega))

/-- **Positive inputs**: `j` sweeps reject with probability at most `(1 − 2^{−3k−4})^j`. -/
theorem totalProg_false_le (hk : 2 ≤ k) {x : Fin n → σ} (hx : kdFun k x = true) :
    ∀ j, (totalProg hk j).law x false ≤ (1 - (1 / 2) ^ (3 * k + 4)) ^ j := by
  obtain ⟨i₀, hi₀, hgood⟩ := exists_scale_goodCap (by omega : 1 ≤ k) x hx
  have hh : (0 : ℝ) ≤ 1 - (1 / 2) ^ (3 * k + 4) := by
    have : ((1 : ℝ) / 2) ^ (3 * k + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  intro j
  induction j with
  | zero => simp [totalProg, Prog.law]
  | succ j ih =>
    simp only [totalProg]
    calc _ ≤ (1 - (1 / 2) ^ (3 * k + 4)) * (totalProg hk j).law x false :=
          scales_false_good hk _ le_rfl hgood (n + 1) 0 (Nat.zero_le _) (by omega)
      _ ≤ (1 - (1 / 2) ^ (3 * k + 4)) * (1 - (1 / 2) ^ (3 * k + 4)) ^ j :=
          mul_le_mul_of_nonneg_left ih hh
      _ = _ := by rw [pow_succ]; ring

/-- `(1 − h)^J (1 + J h) ≤ 1` for `0 ≤ h ≤ 1`. -/
theorem one_sub_pow_mul_le (J : ℕ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1 - h) ^ J * (1 + J * h) ≤ 1 := by
  have hb := one_add_mul_le_pow (a := h) (by linarith) J
  have hq : 0 ≤ 1 - h := by linarith
  calc (1 - h) ^ J * (1 + J * h) ≤ (1 - h) ^ J * (1 + h) ^ J :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hq J)
    _ = (1 - h ^ 2) ^ J := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-! ## Cost -/

/-- The potential `g_i = 16k + 48 + 8i`. -/
def gScale (k i : ℕ) : ℕ := 16 * k + 48 + 8 * i

/-- The size bound of the tests at scale `i`, `(M n 2^{−i})^β`. -/
noncomputable def xScale (k n i : ℕ) : ℝ := ((capM k : ℝ) * n * (1 / 2) ^ i) ^ beta k

/-- `s_i + (3/4) g_{i+1} = g_i`. -/
theorem gScale_step (k i : ℕ) :
    (sRound k (tScale k i) : ℝ) + 3 / 4 * gScale k (i + 1) = gScale k i := by
  unfold sRound tScale gScale
  push_cast
  ring

theorem xScale_nonneg (k n i : ℕ) : 0 ≤ xScale k n i := Real.rpow_nonneg (by positivity) _

/-- `(M n 2^{−i−1})^β ≤ (3/4)(M n 2^{−i})^β`, from `(1/2)^β ≤ 3/4`. -/
theorem xScale_succ_le (hk : 2 ≤ k) (n i : ℕ) : xScale k n (i + 1) ≤ 3 / 4 * xScale k n i := by
  unfold xScale
  have h : (capM k : ℝ) * n * (1 / 2) ^ (i + 1) = 1 / 2 * ((capM k : ℝ) * n * (1 / 2) ^ i) := by
    rw [pow_succ]; ring
  rw [h, Real.mul_rpow (by norm_num) (by positivity)]
  have hβ : (1 : ℝ) / 2 ≤ beta k := half_le_betaExp hk
  have hhalf : (1 / 2 : ℝ) ^ beta k ≤ 3 / 4 :=
    calc (1 / 2 : ℝ) ^ beta k ≤ (1 / 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ
      _ = Real.sqrt (1 / 2) := (Real.sqrt_eq_rpow _).symm
      _ ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg (by positivity) _)

/-- The budget of a supremum over a nonempty finite type, as a real bound. -/
theorem sup_le_real {α : Type} [Fintype α] [Nonempty α] {f : α → ℕ} {X : ℝ}
    (h : ∀ a, (f a : ℝ) ≤ X) : ((univ.sup f : ℕ) : ℝ) ≤ X := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup univ univ_nonempty f
  rw [ha]
  exact h a

/-- The budget of a test that accepts on acceptance and otherwise continues with `rest`. -/
theorem budget_accept (q : ℕ) (P : (Fin n → σ) → Bool → ℝ)
    (hP : Realizes (id : (Fin n → σ) → Fin n → σ) q P) (rest : Prog (Fin n) σ Bool) :
    (Prog.call Bool q P hP fun b => if b then Prog.ret true else rest).budget
      ≤ q + rest.budget := by
  rw [Prog.budget_call]
  refine Nat.add_le_add_left (Finset.sup_le fun b _ => ?_) q
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
  · simp only [↓reduceIte]
    exact Nat.zero_le _

/-- **The cost of one scale**: at most `65536 C_k s_i (M n 2^{−i})^β` more than `rest`. -/
theorem scaleStep_budget (hk : 2 ≤ k) (i : ℕ) (rest : Prog (Fin n) σ Bool) :
    ((scaleStep hk i rest).budget : ℝ)
      ≤ 65536 * dualConst k * sRound k (tScale k i) * xScale k n i + rest.budget := by
  have hX0 := xScale_nonneg k n i
  have hC0 : 0 ≤ dualConst k := by unfold dualConst; positivity
  have hβ0 : 0 ≤ beta k := (betaExp_pos hk).le
  unfold scaleStep
  rw [Prog.budget_call, zero_add]
  refine sup_le_real fun T => ?_
  split_ifs with hT
  · refine le_trans (Nat.cast_le.mpr (budget_accept _ _ _ rest)) ?_
    push_cast
    obtain ⟨hne, hcap⟩ := hT
    have hm1 : 1 ≤ T.card := card_pos.mpr hne
    have hpb := promiseBudget_le (k := k) (by omega) le_rfl hm1
    have hTX : (T.card : ℝ) ^ beta k ≤ xScale k n i := by
      unfold xScale
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hβ0
      have hc : (T.card : ℝ) * 2 ^ i ≤ capM k * n := by exact_mod_cast hcap
      have hinv : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
      have hp0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
      calc (T.card : ℝ) = (T.card : ℝ) * 2 ^ i * (1 / 2) ^ i := by
            rw [mul_assoc, mul_comm ((2 : ℝ) ^ i), hinv, mul_one]
        _ ≤ (capM k : ℝ) * n * (1 / 2) ^ i := mul_le_mul_of_nonneg_right hc hp0
    have hs0 : (0 : ℝ) ≤ sRound k (tScale k i) := Nat.cast_nonneg _
    have h1 : (promiseBudget k T.card : ℝ) ≤ 16384 * dualConst k * xScale k n i :=
      hpb.trans (mul_le_mul_of_nonneg_left hTX (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * sRound k (tScale k i))
    nlinarith
  · have : 0 ≤ 65536 * dualConst k * sRound k (tScale k i) * xScale k n i := by positivity
    linarith

/-- **The cost of the scales from `i`**: at most `65536 C_k g_i (M n 2^{−i})^β` more than
`rest`. -/
theorem scales_budget (hk : 2 ≤ k) (rest : Prog (Fin n) σ Bool) :
    ∀ m i, ((scales hk rest m i).budget : ℝ)
      ≤ 65536 * dualConst k * gScale k i * xScale k n i + rest.budget := by
  have hC0 : 0 ≤ dualConst k := by unfold dualConst; positivity
  intro m
  induction m with
  | zero =>
    intro i
    have : 0 ≤ 65536 * dualConst k * gScale k i * xScale k n i := by
      have := xScale_nonneg k n i
      positivity
    simp only [scales]
    linarith
  | succ m ih =>
    intro i
    simp only [scales]
    have h1 := scaleStep_budget hk i (scales hk rest m (i + 1))
    have h2 := ih (i + 1)
    have h3 := xScale_succ_le hk n i
    have h4 := gScale_step k i
    have hg : (0 : ℝ) ≤ 65536 * dualConst k * gScale k (i + 1) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 hg
    have h6 : 65536 * dualConst k * gScale k i * xScale k n i
        = 65536 * dualConst k * sRound k (tScale k i) * xScale k n i
          + 65536 * dualConst k * gScale k (i + 1) * (3 / 4 * xScale k n i) := by
      rw [← h4]; ring
    linarith

/-- **The cost of `j` sweeps**: at most `j · 65536 C_k g_0 (M n)^β`. -/
theorem totalProg_budget (hk : 2 ≤ k) :
    ∀ j, ((totalProg (n := n) (σ := σ) hk j).budget : ℝ)
      ≤ j * (65536 * dualConst k * gScale k 0 * xScale k n 0) := by
  intro j
  induction j with
  | zero => simp [totalProg, Prog.budget]
  | succ j ih =>
    simp only [totalProg]
    have h := scales_budget hk (totalProg (n := n) (σ := σ) hk j) (n + 1) 0
    push_cast
    linarith

/-- `2^{3k+5} · 65536 · (16k + 48) · 8^{k+1} ≤ 2^60 · 128^k`. -/
theorem total_const_le (k : ℕ) :
    numSweeps k * 65536 * gScale k 0 * capM k ≤ 2 ^ 60 * 128 ^ k := by
  have h1 : gScale k 0 ≤ 2 ^ (k + 6) := by
    have := Nat.lt_two_pow_self (n := k)
    unfold gScale
    rw [pow_add]
    omega
  have h8 : capM k = 2 ^ (3 * k + 3) := by
    unfold capM; rw [show 3 * k + 3 = 3 * (k + 1) by ring, pow_mul]; norm_num
  have h128 : (128 : ℕ) ^ k = 2 ^ (7 * k) := by rw [pow_mul]; norm_num
  unfold numSweeps
  calc 2 ^ (3 * k + 5) * 65536 * gScale k 0 * capM k
      ≤ 2 ^ (3 * k + 5) * 2 ^ 16 * 2 ^ (k + 6) * 2 ^ (3 * k + 3) := by
        rw [h8]; gcongr; norm_num
    _ = 2 ^ (7 * k + 30) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (7 * k + 60) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 60 * 128 ^ k := by rw [h128, ← pow_add]; congr 1; ring

/-- **The cost of the program**: at most `C'_k n^β = 2^60 · 128^k C_k n^β`. -/
theorem totalProg_budget_le (hk : 2 ≤ k) :
    ((totalProg (n := n) (σ := σ) hk (numSweeps k)).budget : ℝ)
      ≤ 2 ^ 60 * 128 ^ k * dualConst k * (n : ℝ) ^ beta k := by
  have h := totalProg_budget (n := n) (σ := σ) hk (numSweeps k)
  have hC0 : 0 ≤ dualConst k := by unfold dualConst; positivity
  have hβ1 : beta k ≤ 1 := betaExp_le_one hk
  have hβ0 : 0 ≤ beta k := (betaExp_pos hk).le
  have hM1 : (1 : ℝ) ≤ capM k := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have hX : xScale k n 0 ≤ capM k * (n : ℝ) ^ beta k := by
    unfold xScale
    rw [pow_zero, mul_one, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hM1 hβ1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc : ((numSweeps k * 65536 * gScale k 0 * capM k : ℕ) : ℝ) ≤ 2 ^ 60 * 128 ^ k := by
    exact_mod_cast total_const_le k
  push_cast at hc
  have hnβ : 0 ≤ (n : ℝ) ^ beta k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ0 : (0 : ℝ) ≤ numSweeps k * (65536 * dualConst k * gScale k 0) := by positivity
  calc _ ≤ (numSweeps k : ℝ) * (65536 * dualConst k * gScale k 0 * xScale k n 0) := h
    _ = (numSweeps k : ℝ) * (65536 * dualConst k * gScale k 0) * xScale k n 0 := by ring
    _ ≤ (numSweeps k : ℝ) * (65536 * dualConst k * gScale k 0) * (capM k * (n : ℝ) ^ beta k) :=
        mul_le_mul_of_nonneg_left hX hJ0
    _ = ((numSweeps k : ℝ) * 65536 * gScale k 0 * capM k) * (dualConst k * (n : ℝ) ^ beta k) := by
        ring
    _ ≤ (2 ^ 60 * 128 ^ k) * (dualConst k * (n : ℝ) ^ beta k) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hC0 hnβ)
    _ = 2 ^ 60 * 128 ^ k * dualConst k * (n : ℝ) ^ beta k := by ring

/-! ## Correctness -/

/-- **Correctness**: the program outputs `kdFun k x` with probability at least `2/3` on every
input. -/
theorem totalProg_correct (hk : 2 ≤ k) (x : Fin n → σ) :
    2 / 3 ≤ (totalProg (n := n) (σ := σ) hk (numSweeps k)).law x (kdFun k x) := by
  set p := totalProg (n := n) (σ := σ) hk (numSweeps k) with hp
  have hsum : p.law x true + p.law x false = 1 := by
    have := Prog.sum_law x p
    rwa [Fintype.sum_bool] at this
  cases hx : kdFun k x
  · have h := totalProg_true_le (n := n) (σ := σ) hk hx (numSweeps k)
    have hJ : (numSweeps k : ℝ) * (1 / 2) ^ (4 * k + 5) = (1 / 2) ^ k := by
      unfold numSweeps
      rw [Nat.cast_pow, Nat.cast_ofNat, show 4 * k + 5 = (3 * k + 5) + k by ring,
        pow_add (1 / 2 : ℝ) (3 * k + 5) k, ← mul_assoc, ← mul_pow]
      norm_num
    have hk4 : ((1 : ℝ) / 2) ^ k ≤ 1 / 4 := by
      calc ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 4 := by norm_num
    linarith
  · have h := totalProg_false_le (n := n) (σ := σ) hk hx (numSweeps k)
    have hh0 : (0 : ℝ) ≤ (1 / 2) ^ (3 * k + 4) := by positivity
    have hh1 : ((1 : ℝ) / 2) ^ (3 * k + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb := one_sub_pow_mul_le (numSweeps k) hh0 hh1
    have hJ : (numSweeps k : ℝ) * (1 / 2) ^ (3 * k + 4) = 2 := by
      unfold numSweeps
      rw [Nat.cast_pow, Nat.cast_ofNat, show 3 * k + 5 = (3 * k + 4) + 1 by ring, pow_succ,
        mul_comm ((2 : ℝ) ^ (3 * k + 4)) 2, mul_assoc, ← mul_pow]
      norm_num
    rw [hJ] at hb
    have hpos : (0 : ℝ) ≤ (1 - (1 / 2) ^ (3 * k + 4)) ^ numSweeps k :=
      pow_nonneg (by linarith) _
    linarith

end QuantumQueryProblems.KDistinctness.Upper
