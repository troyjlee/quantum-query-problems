import QuantumQueryProblems.Triangle.Lower.Split
import QuantumQueryComplexity.Quantum.Plurality
import QuantumQueryComplexity.Quantum.Amplify
import QuantumQueryComplexity.Quantum.ReadAll

/-!
# The finder's subroutines: amplified tests and the base case

All three are value-oracle algorithms on `N`-vertex graphs, read by `adjRead`.

* **A test** (`exists_test`). Take an optimal XOR detector for `m` vertices (`detCost_mem`),
  restrict it to the vertex set `U` (`QAlg.restrictIdx` along `pairMap (enumMap U m)`), convert it
  to the value oracle (`QAlg.simToStd`, two value queries per XOR query), and amplify it by
  `12n` runs read by plurality (`amplify_plurality`). The error is
  `(4/3)^{12n}/2^{6n} ≤ 2^{-n}`, since `(4/3)^{12} ≤ 32`.
* **A level** (`exists_level`). The 56 tests of the unions of three parts of `S`, joined into one
  algorithm computing all 56 answers (`exists_tuple_computes`). The errors add, and so do the
  costs: `56 · 12n · 2 · D(m) = 1344 · n · D(m)`.
* **The base case** (`exists_base`). Read all `300` pairs of `Fin 24` (`readAllAlg`), decode a
  triangle (`baseDecode`), and run this on `G` restricted to `S` through `QAlg.simToXor`,
  `QAlg.restrictIdx` and `QAlg.simToStd`: `4 · 300 = 1200` value queries. It is exact.
-/

namespace QuantumQueryProblems.Triangle.Lower

open QuantumQueryComplexity

/-- `goodProb_eq` without decidable equality on the basis (large state spaces). -/
private lemma goodProb_eq' {H O : Type} [Fintype H] [DecidableEq O] (rd : H → O) (o : O)
    (ψ : H → ℂ) : goodProb rd (fun y => y = o) ψ = qProb rd ψ o := by
  classical
  exact goodProb_eq rd o ψ

/-- The valid mass is at least the probability of any single valid output. -/
private lemma qProb_le_goodProb {H O : Type} [Fintype H] [DecidableEq O] (rd : H → O)
    (Good : O → Prop) [DecidablePred Good] (ψ : H → ℂ) {o : O} (ho : Good o) :
    qProb rd ψ o ≤ goodProb rd Good ψ := by
  classical
  rw [goodProb_eq_sum_ite, qProb]
  refine Finset.sum_le_sum fun h _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1 ▸ ho) h2
  · exact Complex.normSq_nonneg _
  · exact le_rfl

/-- The amplified error: `(4/3)^{12n} / 2^{6n} ≤ 2^{-n}`. -/
private lemma amp_err_le (n : ℕ) : ((1 : ℝ) + 1 / 3) ^ (12 * n) / 2 ^ (6 * n) ≤ 1 / 2 ^ n := by
  rw [pow_mul, pow_mul, ← div_pow, one_div (2 ^ n), ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) n

/-- **An amplified test**: error `2^{-n}` for the test of `U` at size `m`, with
`12n · 2 · D(m)` value queries. -/
theorem exists_test {N : ℕ} (U : Finset (Fin N)) (m n : ℕ) (hn : 0 < n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (A : QAlg (Sym2 (Fin N)) Bool Bool W),
      ComputesWithErrorOn A (12 * n * (2 * detCost m)) adjRead (testFun U m) (1 / 2 ^ n) := by
  obtain ⟨W, _, _, D, hD⟩ := detCost_mem m
  have hB : ComputesWithErrorOn ((D.restrictIdx (pairMap (enumMap U m))).simToStd (detCost m))
      (2 * detCost m) adjRead (testFun U m) (1 / 3) := by
    intro G
    have h := successProbOn_simToStd (D.restrictIdx (pairMap (enumMap U m))) (detCost m) adjRead
      (fun G b => b = testFun U m G) G
    rw [xorSuccessProbOn_restrictIdx, successProbOn, goodProb_eq', xorSuccessProbOn,
      goodProb_eq'] at h
    rw [QAlg.prob, h]
    exact hD (padRead (pairMap (enumMap U m)) (adjRead G))
  obtain ⟨W', hW₁, hW₂, A', hA'⟩ := amplify_plurality ⟨_, _, _, _, hB⟩ (12 * n - 1)
  rw [show 12 * n - 1 + 1 = 12 * n by omega, show (12 * n - 1 + 2) / 2 = 6 * n by omega] at hA'
  exact ⟨W', hW₁, hW₂, A', hA'.mono (amp_err_le n)⟩

/-- **A level**: the 56 amplified tests of the unions of three parts of `S` at size `m`, joined;
error `56 · 2^{-n}`, `1344 · n · D(m)` value queries. -/
theorem exists_level {N : ℕ} (S : Finset (Fin N)) (m n : ℕ) (hn : 0 < n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin 56 → Bool) W),
      ComputesWithErrorOn A (1344 * n * detCost m) adjRead
        (fun G i => testFun (partUnion S (tri8Equiv i).1) m G) (56 / 2 ^ n) := by
  obtain ⟨W, hW₁, hW₂, A, hA⟩ := exists_tuple_computes
    (g := fun i => testFun (partUnion S (tri8Equiv i).1) m)
    (q := fun _ => 12 * n * (2 * detCost m)) (ε := fun _ => (1 : ℝ) / 2 ^ n)
    (fun _ => by positivity) (fun i => exists_test _ m n hn)
  have hq : ∑ _i : Fin 56, 12 * n * (2 * detCost m) = 1344 * n * detCost m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hε : ∑ _i : Fin 56, (1 : ℝ) / 2 ^ n = 56 / 2 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hq, hε] at hA
  exact ⟨W, hW₁, hW₂, A, hA⟩

/-- **The base case**: `1200` value queries; if `|S| ≤ 24` and `G` has a triangle inside `S`, the
output is a triangle of `G` with probability `1`. -/
theorem exists_base {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (Sym2 (Fin N)) Bool (Fin N × Fin N × Fin N) W),
      ∀ G : SimpleGraph (Fin N), S.card ≤ 24 → HasTriIn G S →
        1 ≤ successProbOn A 1200 adjRead (fun G o => IsTriangleOut G o) G := by
  let v₀ : Fin N := ⟨0, hN⟩
  let R := readAllAlg (ι := Sym2 (Fin 24)) (σ := Bool) (baseDecode v₀ S)
  let q₀ := Fintype.card (Sym2 (Fin 24))
  have h1200 : 1200 = 2 * (2 * q₀) := by
    change 1200 = 2 * (2 * Fintype.card (Sym2 (Fin 24)))
    rw [Sym2.card, Fintype.card_fin]
    rfl
  refine ⟨_, _, _, ((R.simToXor q₀).restrictIdx (pairMap (enumMap S 24))).simToStd (2 * q₀), ?_⟩
  intro G hS hG
  rw [h1200, successProbOn_simToStd, xorSuccessProbOn_restrictIdx, xorSuccessProbOn_simToXor,
    successProbOn]
  calc (1 : ℝ) = R.prob (padRead (pairMap (enumMap S 24)) (adjRead G)) q₀
        (baseDecode v₀ S fun e => some (padRead (pairMap (enumMap S 24)) (adjRead G) e)) :=
        (readAllAlg_prob _ _).symm
    _ ≤ _ := qProb_le_goodProb _ _ _ (baseDecode_good v₀ hS hG)

end QuantumQueryProblems.Triangle.Lower
