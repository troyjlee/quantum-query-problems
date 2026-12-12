import QuantumQueryProblems.KDistinctness.ApproxDegree.Tight
import QuantumQueryComplexity.Quantum.Solvable
import Mathlib.Algebra.MvPolynomial.Rename

set_option linter.style.header false

/-! # The polynomial method for the total decision problem

Use the library's one-hot variables and Boolean output convention on any finite
index set and alphabet. The polynomial lower bound holds without a range restriction
on the approximant. A t-query algorithm has an acceptance polynomial of degree
at most 2t, which yields the quantum lower bound.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree

open QuantumQueryComplexity Upper

noncomputable section

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {k : ℕ} {ε : ℝ}

private theorem rename_approx {p : MvPolynomial (ι × σ) ℝ}
    (ha : OneHotApproximatesOn p id (kdFun k) ε) :
    ∃ q : MvPolynomial (Fin (Fintype.card ι) × Fin (Fintype.card σ)) ℝ,
      q.totalDegree ≤ p.totalDegree ∧ OneHotApproximatesOn q id (kdFun k) ε := by
  let e := Fintype.equivFin ι
  let a := Fintype.equivFin σ
  let reindex := fun j : ι × σ => (e j.1, a j.2)
  refine ⟨MvPolynomial.rename reindex p, MvPolynomial.totalDegree_rename_le _ _, ?_⟩
  intro x
  have hk : kdFun k ((a.symm ∘ x) ∘ e) = kdFun k x := by
    rw [kdFun_comp_equiv]
    apply Bool.eq_iff_iff.mpr
    simp [kdFun_eq_true_iff]
  have he : evalBool (MvPolynomial.rename reindex p) (oneHot x) =
      evalBool p (oneHot ((a.symm ∘ x) ∘ e)) := by
    simp [evalBool, MvPolynomial.eval_rename, Function.comp_def, oneHot, reindex,
      Equiv.symm_apply_eq]
  simpa only [id_eq, he, hk] using ha ((a.symm ∘ x) ∘ e)

/-- Every real polynomial approximating the collision bit with error ε < 1/2 on
all lists has degree at least lowerConst k (2ε) times n^β. This applies to every
finite index set and alphabet of sizes n and R with k ≤ n ≤ R. -/
theorem degree_lower (hk : 3 ≤ k) (hn : k ≤ Fintype.card ι)
    (hσ : Fintype.card ι ≤ Fintype.card σ) (he : 0 ≤ ε) (he' : ε < 1 / 2)
    (p : MvPolynomial (ι × σ) ℝ) (ha : OneHotApproximatesOn p id (kdFun k) ε) :
    lowerConst k (2 * ε) * (Fintype.card ι : ℝ) ^ beta k ≤ p.totalDegree := by
  obtain ⟨q, hq, hqa⟩ := rename_approx ha
  obtain ⟨hd, happrox⟩ := signed_of_oneHot (by omega : 1 ≤ k) hqa
  rw [beta_eq (by omega : 2 ≤ k)]
  exact (signed_k hk (by positivity : 0 ≤ 2 * ε) (by linarith) _ hn _ hσ _ _
    (Internal.mv_low Internal.ind _) happrox).trans (Nat.cast_le.mpr (hd.trans hq))

/-- Any value-query algorithm deciding k-distinctness with error ε < 1/2 on
every input needs at least lowerConst k (2ε) times n^β / 2 queries. -/
theorem queries_lower (hk : 3 ≤ k) (hn : k ≤ Fintype.card ι)
    (hσ : Fintype.card ι ≤ Fintype.card σ) (he : 0 ≤ ε) (he' : ε < 1 / 2)
    {W : Type} [Fintype W] [DecidableEq W] (A : QAlg ι σ Bool W) (t : ℕ)
    (hA : ComputesWithErrorOn A t id (kdFun k) ε) :
    lowerConst k (2 * ε) * (Fintype.card ι : ℝ) ^ beta k / 2 ≤ t := by
  obtain ⟨p, hp, ha, _⟩ := hA.exists_approx_polynomial_oneHot
  have hd := (degree_lower hk hn hσ he he' p ha).trans (Nat.cast_le.mpr hp)
  push_cast at hd
  linarith

/-- Two-sided value-query complexity for total decision at error 1/3, for k ≥ 3
and every alphabet of size at least n. The upper bound is Belovs's Theorem 8. -/
theorem qQuery_tight (hk : 3 ≤ k) (hn : k ≤ Fintype.card ι)
    (hσ : Fintype.card ι ≤ Fintype.card σ) :
    lowerConst k (2 / 3) * (Fintype.card ι : ℝ) ^ beta k / 2 ≤
        (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ) ∧
    (boundedErrorQQuery (kdFun (ι := ι) (σ := σ) k) : ℝ) ≤
        2 * totalConst k * (Fintype.card ι : ℝ) ^ beta k := by
  refine ⟨?_, theorem_8_real (by omega) (by omega)⟩
  obtain ⟨W, _, _, A, hA⟩ := exists_computes_qQueryOn_of_det
    (read := id) (f := kdFun (ι := ι) (σ := σ) k)
    (fun x y h => congrArg _ h) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h := queries_lower hk hn hσ (by norm_num) (by norm_num) A _ hA
  rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num] at h
  exact h

end
end QuantumQueryProblems.KDistinctness.ApproxDegree
