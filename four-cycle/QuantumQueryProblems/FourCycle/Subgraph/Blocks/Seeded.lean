import QuantumQueryComplexity.Quantum.FirstOf
import QuantumQueryComplexity.Quantum.Mixture
import QuantumQueryComplexity.Quantum.Postcomp
import QuantumQueryComplexity.Quantum.DualAlgorithm
import QuantumQueryComplexity.Quantum.Plurality
import QuantumQueryComplexity.Quantum.Simulation

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: compiling a family of seeded deciders

Milestone B3 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, first part, with no graph theory: one
bounded-error query algorithm for `f` from a finite family of bounded-error deciders for seed
predicates `g ω`, where on every negative input of `f` every seed predicate is `0`, and on every
positive input at least a `1/M` fraction of the seed predicates are `1`. These conditions are on
the predicates, not on the deciders: a decider for `g ω` may still accept a negative input with
probability up to `1/3`, and the analysis below accounts for both errors. The second part,
`Blocks.LabelledOracle`, applies it to the labelled gadget of `Blocks.Labels`.

**The statement** (`seeded_cost`). Let `Ω` be a nonempty finite seed type, `f : X → Bool` and
`g ω : X → Bool` (`ω : Ω`) predicates on the same **finite** input type `X` (`[Fintype X]`, which
the library's amplification and conversion lemmas need; every graph input type here is finite) and
the same read `read : X → ι → Bool`, and `M ≥ 1`. Suppose that

* every seed has a `t`-query XOR decider for its own predicate,
  `t ∈ XorQueryCounts read (g ω) (1/3)`;
* on a negative input every seed predicate is `0`: `f x = false → g ω x = false`;
* on a positive input at least a `1/M` fraction of the seed predicates are `1`:
  `|Ω| ≤ |{ω | g ω x = true}| · M`. The good seeds may depend on `x`.

Put `k = 4M` (`seedTrials`), `s = ⌊log₂(6k)⌋ + 1` (`seedRounds`) and `L = 688 s k`
(`seedOverhead`). Then `L t ∈ XorQueryCounts read f (1/3)`: **one** algorithm, on one finite
workspace and chosen before the input, computes `f` with error at most `1/3` on every input after
`L t` XOR queries.

**The construction**, in the value-oracle model of `QueryCounts` between the two conversions:

1. **Amplify every seed** (`amplified_trial`). The XOR decider becomes a value-oracle decider with
   `2t` queries (`two_mul_mem_queryCounts_of_xor`), `43` runs of it err with probability below
   `1/16` (`fortythree_mem_queryCounts_sixteenth`), and plurality amplification gives error
   `η = 2^{-s}` with `344 s t` queries (`exists_alg_amplify`). Since `6k < 2^s`
   (`seedRounds_bound`), `kη < 1/6`. The amplified algorithms are chosen for all seeds at once,
   before any input.
2. **Mix uniformly** (`uniformMix`). The mixture with weights `1/|Ω|` (`mixAlg`, with a different
   workspace per seed) answers `1` on a negative input with probability at most `η`
   (`le_uniformMix_prob`) and on a positive input with probability at least
   `(1 − η)/M ≥ 1/(2M)` (`div_le_uniformMix_prob`).
3. **Repeat with fresh trials** (`acceptTrial`, `repeatAlg`). The mixture, with acceptance read as
   `some ()` and rejection as `none`, is an `OTrial`; `OTrial.firstOf` of `k` copies of it runs `k`
   independent trials on fresh workspaces, with budget `k · 344 s t` (`OTrial.firstOf_q`), and the
   compiled algorithm answers `Option.isSome`. It answers `0` with probability `P^k`, where `P` is
   the probability that one trial rejects (`OTrial.pr_firstOf_none`), and `1` with probability
   `1 − P^k` (`repeatAlg_prob_false`, `repeatAlg_prob_true`). Every trial draws its own seed:
   reusing one sampled seed for all trials would not raise the chance of drawing a good one.
4. **Both errors.** On a negative input `P ≥ 1 − η`, so `P^k ≥ 1 − kη > 5/6` (Bernoulli's
   inequality). On a positive input `P ≤ 1 − 1/(2M)`, so `P^k ≤ (1 − 1/(2M))^{4M} ≤ 1/3`
   (`miss_bound`, Bernoulli's inequality for `(1 + x)^k`). The value-oracle algorithm has error
   at most `1/3` with `k · 344 s t` queries, and `two_mul_mem_xorQueryCounts_of_std` gives
   `2 · k · 344 s t = 688 s k t` XOR queries.

The larger trial count `4M` (not `2M`) keeps the miss bound free of a real logarithm.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity

/-! ## The constants -/

/-- **The number of trials**, `k = 4M`. -/
def seedTrials (M : ℕ) : ℕ := 4 * M

/-- **The number of amplification rounds**, `s = ⌊log₂(6k)⌋ + 1` for `k = 4M`. -/
def seedRounds (M : ℕ) : ℕ := Nat.log2 (6 * seedTrials M) + 1

/-- **The overhead**, `L = 688 s k`. -/
def seedOverhead (M : ℕ) : ℕ := 688 * seedRounds M * seedTrials M

/-- **The amplified error is small enough**: `6k < 2^s`, so `k · 2^{-s} < 1/6`. -/
theorem seedRounds_bound (M : ℕ) : 6 * seedTrials M < 2 ^ seedRounds M := by
  rw [seedRounds, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- **The miss bound**: for `0 ≤ x ≤ 1` and `k x ≥ 2`, `(1 − x)^k ≤ 1/3`. Bernoulli's inequality
gives `(1 + x)^k ≥ 1 + k x ≥ 3`, and `(1 − x)^k (1 + x)^k = (1 − x²)^k ≤ 1`. -/
theorem miss_bound (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hk : 2 ≤ (k : ℝ) * x) : (1 - x) ^ k ≤ (1 : ℝ) / 3 := by
  have h : (3 : ℝ) ≤ (1 + x) ^ k :=
    (show (3 : ℝ) ≤ 1 + k * x by linarith).trans (one_add_mul_le_pow (by linarith) k)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hx') k)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Readouts of Boolean algorithms -/

/-- **Relabelling the readout** by a map `g` that sends exactly `o` to `o'` leaves the
probability unchanged. -/
theorem prob_postcomp_of_iff {O O' W : Type} [Fintype W] [DecidableEq W] [DecidableEq O]
    [DecidableEq O'] (A : QAlg ι Bool O W) (g : O → O') {o : O} {o' : O'}
    (hg : ∀ y, g y = o' ↔ y = o) (a : ι → Bool) (t : ℕ) :
    (A.postcomp g).prob a t o' = A.prob a t o := by
  rw [QAlg.prob, QAlg.prob, QAlg.postcomp_state, QAlg.postcomp_readout, qProb, qProb]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : A.readout h = o
  · rw [ite_eq_left ((hg _).mpr hh), ite_eq_left hh]
  · rw [ite_eq_right (mt (hg _).mp hh), ite_eq_right hh]

/-- A Boolean algorithm answers `true` or `false`. -/
theorem prob_true_add_prob_false {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg ι Bool Bool W) (a : ι → Bool) (t : ℕ) :
    A.prob a t true + A.prob a t false = 1 := by
  have h := A.sum_prob a t
  rwa [Fintype.sum_bool] at h

/-! ## Step 1: amplify one seed -/

section Amplify

variable {X : Type} [Fintype X]

/-- **One amplified trial**: a `t`-query XOR decider with error `1/3` gives a value-oracle
decider with error `2^{-s}` and `344 s t` queries, for `s ≥ 1`. -/
theorem amplified_trial {read : X → ι → Bool} {f : X → Bool} {t s : ℕ} (hs : 1 ≤ s)
    (h : t ∈ XorQueryCounts read f (1 / 3)) :
    344 * s * t ∈ QueryCounts read f ((1 / 2) ^ s) := by
  rw [show 344 * s * t = 4 * s * (43 * (2 * t)) by ring]
  exact exists_alg_amplify
    (fortythree_mem_queryCounts_sixteenth (two_mul_mem_queryCounts_of_xor h)) hs

end Amplify

/-! ## Step 2: the uniform mixture -/

section Mix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {W : Ω → Type}
  [∀ ω, Fintype (W ω)] [∀ ω, DecidableEq (W ω)]

omit [DecidableEq Ω] in
private lemma uniform_nonneg : ∀ _ : Ω, (0 : ℝ) ≤ 1 / Fintype.card Ω := fun _ => by positivity

omit [DecidableEq Ω] in
private lemma uniform_sum : ∑ _ : Ω, (1 / Fintype.card Ω : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **The uniform mixture** of one algorithm per seed, each on its own workspace. -/
noncomputable def uniformMix (A : ∀ ω, QAlg ι Bool Bool (W ω)) : QAlg ι Bool Bool (Σ ω, W ω) :=
  mixAlg (fun _ => 1 / Fintype.card Ω) uniform_nonneg uniform_sum A

/-- The outcome law of the uniform mixture is the average of the seeds' laws. -/
theorem uniformMix_prob (A : ∀ ω, QAlg ι Bool Bool (W ω)) (a : ι → Bool) (t : ℕ) (o : Bool) :
    (uniformMix A).prob a t o = (∑ ω, (A ω).prob a t o) / Fintype.card Ω := by
  rw [uniformMix, mixAlg_prob, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ => one_div_mul_eq_div _ _

/-- **Every seed likely**: if every seed announces `o` with probability at least `c`, so does the
mixture. -/
theorem le_uniformMix_prob (A : ∀ ω, QAlg ι Bool Bool (W ω)) {a : ι → Bool} {t : ℕ} {o : Bool}
    {c : ℝ} (h : ∀ ω, c ≤ (A ω).prob a t o) : c ≤ (uniformMix A).prob a t o := by
  rw [uniformMix_prob, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc c * Fintype.card Ω = ∑ _ω : Ω, c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω, (A ω).prob a t o := Finset.sum_le_sum fun ω _ => h ω

/-- **A fraction of the seeds likely**: if every seed of a set `S` holding at least a `1/M`
fraction of the seeds announces `o` with probability at least `c ≥ 0`, the mixture announces `o`
with probability at least `c/M`. -/
theorem div_le_uniformMix_prob (A : ∀ ω, QAlg ι Bool Bool (W ω)) {a : ι → Bool} {t : ℕ}
    {o : Bool} {c : ℝ} (hc : 0 ≤ c) {S : Ω → Prop} {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ ω, S ω → c ≤ (A ω).prob a t o) (hS : Nat.card Ω ≤ Nat.card {ω // S ω} * M) :
    c / M ≤ (uniformMix A).prob a t o := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hS
  have hS' : (Fintype.card Ω : ℝ) ≤ (Finset.univ.filter S).card * M := by exact_mod_cast hS
  have hsum : c * (Finset.univ.filter S).card ≤ ∑ ω, (A ω).prob a t o :=
    calc c * (Finset.univ.filter S).card = ∑ _ω ∈ Finset.univ.filter S, c := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Finset.univ.filter S, (A ω).prob a t o :=
          Finset.sum_le_sum fun ω hω => h ω (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω, (A ω).prob a t o :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ => QAlg.prob_nonneg _ _ _ _
  rw [uniformMix_prob, div_le_div_iff₀ hM' hΩ]
  calc c * Fintype.card Ω ≤ c * ((Finset.univ.filter S).card * M) :=
        mul_le_mul_of_nonneg_left hS' hc
    _ = c * (Finset.univ.filter S).card * M := by ring
    _ ≤ (∑ ω, (A ω).prob a t o) * M := mul_le_mul_of_nonneg_right hsum hM'.le

end Mix

/-! ## Step 3: fresh trials -/

section Repeat

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **One trial**: run `A` for `q` queries and report acceptance as `some ()`, rejection as
`none`. -/
noncomputable def acceptTrial (A : QAlg ι Bool Bool W) (q : ℕ) : OTrial ι Bool Unit where
  W := W
  alg := A.postcomp fun b => if b then some () else none
  q := q

/-- A trial rejects exactly when `A` answers `false`. -/
theorem acceptTrial_pr_none (A : QAlg ι Bool Bool W) (q : ℕ) (a : ι → Bool) :
    (acceptTrial A q).pr a none = A.prob a q false :=
  prob_postcomp_of_iff A _ (fun y => by cases y <;> simp) a q

/-- **`k` fresh trials** of `A` at `q` queries each, accepting when one of them accepts: the
first success of `k` independent trials (`OTrial.firstOf`), read as `Option.isSome`. -/
noncomputable def repeatAlg (A : QAlg ι Bool Bool W) (q k : ℕ) :
    QAlg ι Bool Bool (OTrial.firstOf (List.replicate k (acceptTrial A q))).W :=
  (OTrial.firstOf (List.replicate k (acceptTrial A q))).alg.postcomp Option.isSome

/-- The `k` trials use `k q` queries in all. -/
theorem firstOf_acceptTrial_q (A : QAlg ι Bool Bool W) (q k : ℕ) :
    (OTrial.firstOf (List.replicate k (acceptTrial A q))).q = k * q := by
  rw [OTrial.firstOf_q, List.map_replicate, List.sum_replicate, smul_eq_mul]
  rfl

/-- **The first readout identity**: `k` fresh trials all reject with probability `P^k`, where
`P` is the probability that `A` answers `false`. -/
theorem repeatAlg_prob_false (A : QAlg ι Bool Bool W) (q k : ℕ) (a : ι → Bool) :
    (repeatAlg A q k).prob a (k * q) false = A.prob a q false ^ k := by
  rw [← firstOf_acceptTrial_q A q k, repeatAlg,
    prob_postcomp_of_iff _ _ (o := none) (fun y => by cases y <;> simp)]
  change (OTrial.firstOf (List.replicate k (acceptTrial A q))).pr a none = _
  rw [OTrial.pr_firstOf_none, List.map_replicate, List.prod_replicate, acceptTrial_pr_none]

/-- **The second readout identity**: some trial accepts with probability `1 − P^k`. -/
theorem repeatAlg_prob_true (A : QAlg ι Bool Bool W) (q k : ℕ) (a : ι → Bool) :
    (repeatAlg A q k).prob a (k * q) true = 1 - A.prob a q false ^ k := by
  rw [← repeatAlg_prob_false]
  have h := prob_true_add_prob_false (repeatAlg A q k) a (k * q)
  linarith

end Repeat

/-! ## Step 4: the compiled budget -/

variable {X : Type} [Fintype X]

/-- **Seeded deciders compile into one decider.** Let `Ω` be a nonempty finite seed type, and
`f` and `g ω` (`ω : Ω`) predicates on the same finite input type `X` and the same read. If every
seed has a `t`-query XOR decider with error `1/3` for its own predicate, on a negative input of
`f` every seed predicate is `false`, and on a positive input of `f` at least a `1/M` fraction of
the seed predicates are `true` (`|Ω| ≤ |{ω | g ω x = true}| · M`, with `M ≥ 1`), then `L t` XOR
queries suffice to compute `f` with error `1/3`, for `L = 688 s k`, `k = 4M` and
`s = ⌊log₂(6k)⌋ + 1` (`seedOverhead M`). The conditions are on the predicates; the deciders may
err on either side.
Membership in `XorQueryCounts` is one algorithm, on one finite workspace, chosen before the input
and correct on every input. -/
theorem seeded_cost {Ω : Type} [Fintype Ω] [Nonempty Ω] {read : X → ι → Bool} {f : X → Bool}
    {g : Ω → X → Bool} {M t : ℕ} (hM : 1 ≤ M)
    (hg : ∀ ω, t ∈ XorQueryCounts read (g ω) (1 / 3))
    (hneg : ∀ x, f x = false → ∀ ω, g ω x = false)
    (hpos : ∀ x, f x = true → Nat.card Ω ≤ Nat.card {ω // g ω x = true} * M) :
    seedOverhead M * t ∈ XorQueryCounts read f (1 / 3) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, seedRounds M = s := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, seedTrials M = k := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hs ▸ Nat.le_add_left 1 _
  have h6k : 6 * k < 2 ^ s := hs ▸ hk ▸ seedRounds_bound M
  have hkR : (k : ℝ) = 4 * M := by rw [← hk, seedTrials]; push_cast; ring
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  -- Step 1: every seed amplified to error `η = 2^{-s}`, all algorithms chosen before the input.
  have hamp : ∀ ω, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg ι Bool Bool W), ComputesWithErrorOn A (344 * s * t) read (g ω) ((1 / 2) ^ s) :=
    fun ω => amplified_trial hs1 (hg ω)
  choose W hW hW' A hA using hamp
  let _ := hW
  let _ := hW'
  obtain ⟨η, hη⟩ : ∃ η : ℝ, (1 / 2 : ℝ) ^ s = η := ⟨_, rfl⟩
  simp only [hη] at hA
  have hη2 : η ≤ 1 / 2 := hη ▸ pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hkη : (k : ℝ) * η < 1 / 6 := by
    rw [← hη, one_div_pow, mul_one_div, div_lt_iff₀ (by positivity)]
    have : (6 * k : ℝ) < 2 ^ s := by exact_mod_cast h6k
    linarith
  -- Step 2: the uniform mixture on negative and on positive inputs.
  have hneg' : ∀ x, f x = false → 1 - η ≤ (uniformMix A).prob (read x) (344 * s * t) false :=
    fun x hx => le_uniformMix_prob A fun ω => by
      have := hA ω x
      rwa [hneg x hx ω] at this
  have hpos' : ∀ x, f x = true →
      (1 - η) / M ≤ (uniformMix A).prob (read x) (344 * s * t) true :=
    fun x hx => div_le_uniformMix_prob A (by linarith) hM (S := fun ω => g ω x = true)
      (fun ω hω => by
        have := hA ω x
        rwa [hω] at this) (hpos x hx)
  -- Steps 3 and 4: `k` fresh trials, and both errors.
  have hfin : ComputesWithErrorOn (repeatAlg (uniformMix A) (344 * s * t) k)
      (k * (344 * s * t)) read f (1 / 3) := by
    intro x
    cases hfx : f x
    · rw [repeatAlg_prob_false]
      have h1 := hneg' x hfx
      have h2 : (1 - η) ^ k ≤ (uniformMix A).prob (read x) (344 * s * t) false ^ k :=
        pow_le_pow_left₀ (by linarith) h1 k
      have h3 : 1 + (k : ℝ) * (-η) ≤ (1 + -η) ^ k := one_add_mul_le_pow (by linarith) k
      rw [← sub_eq_add_neg] at h3
      linarith
    · rw [repeatAlg_prob_true]
      have h1 := hpos' x hfx
      have hb := prob_true_add_prob_false (uniformMix A) (read x) (344 * s * t)
      have hx0 : (0 : ℝ) ≤ 1 / (2 * M) := by positivity
      have hx1 : (1 : ℝ) / (2 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hkx : 2 ≤ (k : ℝ) * (1 / (2 * M)) := by
        rw [hkR, mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      have h1' : 1 / (2 * M) ≤ (uniformMix A).prob (read x) (344 * s * t) true := by
        refine le_trans ?_ h1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hη2) (zero_le_one.trans hM')]
      have h2 : (uniformMix A).prob (read x) (344 * s * t) false ^ k ≤ (1 - 1 / (2 * M)) ^ k :=
        pow_le_pow_left₀ (QAlg.prob_nonneg _ _ _ _) (by linarith) k
      have h3 := miss_bound _ k hx0 hx1 hkx
      linarith
  have hx := two_mul_mem_xorQueryCounts_of_std (mem_queryCounts hfin)
  rwa [show 2 * (k * (344 * s * t)) = seedOverhead M * t by rw [seedOverhead, hs, hk]; ring]
    at hx

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
