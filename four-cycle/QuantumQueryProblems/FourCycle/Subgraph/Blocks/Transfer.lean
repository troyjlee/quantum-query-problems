import QuantumQueryProblems.FourCycle.Subgraph.Blocks.AnyBlock

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Block transfer: exponents

Milestone B5 of `four-cycle/BLOCK_TRANSFER_PLAN.md`, first part: a lower bound `c n^r` for
detecting a block `B` of `H` transfers to the same exponent `r ≥ 0` for detecting `H`.

**Lower bounds** (`LB`, the plan's section 3). `LB H r` says that for some `c > 0` and `N₀`,
every attainable XOR budget `t` for `answer H` on the graphs on `Fin N` with error at most `1/3`
(`Cost H N t`) satisfies `c N^r ≤ t` once `N ≥ N₀`.

**The transfer with explicit constants** (`transfer_lower`). Suppose that for `h > 0` and `L > 0`
every budget `t` for `H` on `N ≥ n h` vertices gives the budget `L t` for `B` on `n ≥ 1` vertices,
and that `c n^r ≤ t` for every budget `t` for `B` on `n ≥ n₀` vertices, with `r ≥ 0`. Then for
`N ≥ N₀ = 2h · max(1, n₀)` every budget `t` for `H` on `N` vertices satisfies
`c/(L (2h)^r) · N^r ≤ t`. The proof takes `n = ⌊N/h⌋`: then `n h ≤ N`, `n ≥ 2 max(1, n₀)`, so
`1 ≤ n` and `n₀ ≤ n`, and `N < h (n + 1) ≤ 2hn`, so `N/(2h) ≤ n` over the reals; the source
bound at the compiled budget gives `c n^r ≤ L t`, and monotonicity of `x ↦ x^r` on `x ≥ 0`
(`r ≥ 0`) gives, **for `c ≥ 0`**, `c N^r ≤ c (2h)^r n^r ≤ (2h)^r L t` (the first step multiplies
`N^r ≤ (2h)^r n^r` by `c`, so it needs `c ≥ 0`). For `c < 0` the proof takes the other case: the
left side `c/(L (2h)^r) · N^r` is at most `0 ≤ t`. So the statement needs no sign condition on
`c`. `lower_of_transfer` is the `LB` form.

**For blocks** (`block_lower`, `lower_of_block`). With `h = |V|` and `L = overhead |I|`, B4b's
`any_block_cost` is the hypothesis, for every block `B` of every finite `H` (`BlockIn B H`): so
`BlockIn B H → LB B r → LB H r` for every `r ≥ 0`, with `c_H = c/(overhead |I| · (2|V|)^r)` and
`N₀ = 2|V| max(1, n₀)`. For a block of maximum edge count (`MostEdges B H`) B4b's
`maximum_any_block_cost` gives `L = 1` (`maximum_block_lower`, `lower_of_maximum_block`), with
`c_H = c/(2|V|)^r`.
-/

namespace QuantumQueryProblems.FourCycle.Subgraph.Blocks

open QuantumQueryComplexity SimpleGraph
open scoped SimpleGraph

variable {V I : Type} {H : SimpleGraph V} {B : SimpleGraph I}

/-- **A lower bound of exponent `r`** for detecting `H`: for some `c > 0` and `N₀`, every
attainable XOR budget `t` for computing `answer H` on all graphs on `Fin N` with error at most
`1/3` satisfies `c N^r ≤ t` once `N ≥ N₀`. -/
def LB (H : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N t : ℕ⦄, N₀ ≤ N → Cost H N t → c * (N : ℝ) ^ r ≤ t

/-- The overhead is positive. -/
theorem overhead_pos (b : ℕ) : 0 < overhead b := by
  have hb : 0 < b ^ b := by
    rcases b with _ | b
    · simp
    · exact pow_pos (Nat.succ_pos b) _
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.mul_pos (by norm_num) hb)

/-- A pattern with a block has a vertex. -/
theorem BlockIn.card_pos [Fintype V] (hB : BlockIn B H) : 0 < Fintype.card V := by
  obtain ⟨h3, -, e, -⟩ := hB
  obtain ⟨i⟩ := (nontrivial_of_three_le_card h3).to_nonempty
  exact Fintype.card_pos_iff.2 ⟨e i⟩

/-- **The exponent transfer, with the plan's constants.** If for `h > 0` and `L > 0` every
budget `t` for `H` on `N ≥ n h` vertices gives the budget `L t` for `B` on `n ≥ 1` vertices, and
`c n^r ≤ t` for every budget `t` for `B` on `n ≥ n₀` vertices with `r ≥ 0`, then
`c/(L (2h)^r) · N^r ≤ t` for every budget `t` for `H` on `N ≥ 2h · max(1, n₀)` vertices. -/
theorem transfer_lower {h L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hT : ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * h ≤ N → Cost H N t → Cost B n (L * t))
    {r c : ℝ} (hr : 0 ≤ r) {n₀ : ℕ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    ⦃N t : ℕ⦄ (hN : 2 * h * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (L * (2 * h) ^ r) * (N : ℝ) ^ r ≤ t := by
  -- The source size `n = ⌊N/h⌋`.
  obtain ⟨n, hn⟩ : ∃ n, N / h = n := ⟨_, rfl⟩
  have hnh : n * h ≤ N := hn ▸ Nat.div_mul_le_self N h
  have h2m : 2 * max 1 n₀ ≤ n :=
    hn ▸ (Nat.le_div_iff_mul_le hh).2 (by rw [mul_right_comm]; exact hN)
  have hn1 : 1 ≤ n := by have := le_max_left 1 n₀; omega
  have hn0 : n₀ ≤ n := by have := le_max_right 1 n₀; omega
  -- `N/(2h) ≤ n`: `N < h (n + 1) ≤ 2 h n`.
  have hN2 : (N : ℝ) ≤ 2 * h * n := by
    have hlt : N < h * (n + 1) := hn ▸ Nat.lt_mul_div_succ N hh
    have hhn : h ≤ h * n := Nat.le_mul_of_pos_right h hn1
    have : N ≤ 2 * (h * n) := by rw [Nat.mul_succ] at hlt; omega
    have : (N : ℝ) ≤ 2 * ((h : ℝ) * n) := by exact_mod_cast this
    linarith
  -- The source bound at the compiled budget `L t`.
  have hBn : c * (n : ℝ) ^ r ≤ L * t := by
    have := hsrc hn0 (hT hn1 hnh ht)
    push_cast at this
    exact this
  have hpos : (0 : ℝ) < L * (2 * h) ^ r := by
    have : (0 : ℝ) < h := by exact_mod_cast hh
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rcases lt_or_ge c 0 with hc | hc
  · have : c / (L * (2 * h) ^ r) * (N : ℝ) ^ r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc.le hpos.le)
        (by positivity)
    exact this.trans (Nat.cast_nonneg t)
  · have hpow : (N : ℝ) ^ r ≤ (2 * h) ^ r * (n : ℝ) ^ r := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hN2 hr
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    calc c * (N : ℝ) ^ r ≤ c * ((2 * h) ^ r * (n : ℝ) ^ r) := mul_le_mul_of_nonneg_left hpow hc
      _ = (2 * h) ^ r * (c * (n : ℝ) ^ r) := by ring
      _ ≤ (2 * h) ^ r * (L * t) := mul_le_mul_of_nonneg_left hBn (by positivity)
      _ = t * (L * (2 * h) ^ r) := by ring

/-- **The exponent transfer in `LB` form**: under the hypotheses of `transfer_lower`,
`LB B r → LB H r`. -/
theorem lower_of_transfer {h L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hT : ∀ ⦃n N t : ℕ⦄, 1 ≤ n → n * h ≤ N → Cost H N t → Cost B n (L * t))
    {r : ℝ} (hr : 0 ≤ r) (hsrc : LB B r) : LB H r := by
  obtain ⟨c, hc, n₀, hsrc⟩ := hsrc
  have : (0 : ℝ) < h := by exact_mod_cast hh
  have : (0 : ℝ) < L := by exact_mod_cast hL
  exact ⟨c / (L * (2 * h) ^ r), by positivity, 2 * h * max 1 n₀, transfer_lower hh hL hT hr hsrc⟩

/-- **The transfer for any block, with explicit constants.** For finite `V` and `I`, a block `B`
of `H`, `r ≥ 0`, and a source bound `c n^r ≤ t` for every budget `t` for `B` on `n ≥ n₀`
vertices: every budget `t` for `H` on `N ≥ 2|V| · max(1, n₀)` vertices satisfies
`c/(overhead |I| · (2|V|)^r) · N^r ≤ t`. -/
theorem block_lower [Fintype V] [Fintype I] (hB : BlockIn B H) {r c : ℝ} (hr : 0 ≤ r) {n₀ : ℕ}
    (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    ⦃N t : ℕ⦄ (hN : 2 * Fintype.card V * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (overhead (Fintype.card I) * (2 * Fintype.card V) ^ r) * (N : ℝ) ^ r ≤ t :=
  transfer_lower hB.card_pos (overhead_pos _) (fun _ _ _ hn hN ht => any_block_cost hB hn hN ht)
    hr hsrc hN ht

/-- **`BlockIn B H → LB B r → LB H r`** for every `r ≥ 0` and every finite `H`. -/
theorem lower_of_block [Fintype V] [Fintype I] (hB : BlockIn B H) {r : ℝ} (hr : 0 ≤ r)
    (hsrc : LB B r) : LB H r :=
  lower_of_transfer hB.card_pos (overhead_pos _)
    (fun _ _ _ hn hN ht => any_block_cost hB hn hN ht) hr hsrc

/-- **The transfer for a maximum-edge block, with explicit constants** (`L = 1`). For finite
`V`, a block `B` of `H` with `MostEdges B H`, `r ≥ 0`, and a source bound `c n^r ≤ t` for every
budget `t` for `B` on `n ≥ n₀` vertices: every budget `t` for `H` on `N ≥ 2|V| · max(1, n₀)`
vertices satisfies `c/(2|V|)^r · N^r ≤ t`. -/
theorem maximum_block_lower [Fintype V] (hB : BlockIn B H) (hm : MostEdges B H) {r c : ℝ}
    (hr : 0 ≤ r) {n₀ : ℕ} (hsrc : ∀ ⦃n t : ℕ⦄, n₀ ≤ n → Cost B n t → c * (n : ℝ) ^ r ≤ t)
    ⦃N t : ℕ⦄ (hN : 2 * Fintype.card V * max 1 n₀ ≤ N) (ht : Cost H N t) :
    c / (2 * Fintype.card V) ^ r * (N : ℝ) ^ r ≤ t := by
  have h := transfer_lower (L := 1) hB.card_pos one_pos
    (fun _ _ _ hn hN ht => by rw [one_mul]; exact maximum_any_block_cost hB hm hn hN ht)
    hr hsrc hN ht
  rwa [Nat.cast_one, one_mul] at h

/-- **`BlockIn B H → MostEdges B H → LB B r → LB H r`** for every `r ≥ 0`, with `L = 1`. -/
theorem lower_of_maximum_block [Fintype V] (hB : BlockIn B H) (hm : MostEdges B H) {r : ℝ}
    (hr : 0 ≤ r) (hsrc : LB B r) : LB H r :=
  lower_of_transfer (L := 1) hB.card_pos one_pos
    (fun _ _ _ hn hN ht => by rw [one_mul]; exact maximum_any_block_cost hB hm hn hN ht) hr hsrc

end QuantumQueryProblems.FourCycle.Subgraph.Blocks
