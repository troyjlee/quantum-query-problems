import QuantumQueryProblems.GraphCollision.Lower.TreeGrowth.Local
import QuantumQueryComplexity.Quantum.Simulation
import QuantumQueryComplexity.Quantum.ReadAll

set_option linter.style.header false

/-!
# A single bipartite family and a vanishing loss in the exponent

At each n fix a bipartite graph maximizing the scaled signed adversary
bound for the promise problem. The padded tree construction bounds this maximum from below.
This removes the dependence of the family on the desired exponent.
-/

open QuantumQueryComplexity Real Filter
namespace QuantumQueryProblems.GraphCollision.Lower.TreeGrowth

noncomputable section

open Finset

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v

open Classical in
private lemma exists_maximal (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), Bipartite G ∧
      ∀ H : SimpleGraph (Fin n), Bipartite H → Tree.score H ≤ Tree.score G := by
  let S := (univ : Finset (SimpleGraph (Fin n))).filter Bipartite
  have hS : S.Nonempty :=
    ⟨⊥,mem_filter.mpr ⟨mem_univ _,fun _ => false,fun _ _ h => h.elim⟩⟩
  obtain ⟨G,hG,hm⟩ := exists_max_image S (fun H => Tree.score H) hS
  exact ⟨G,(mem_filter.mp hG).2,fun H hH => hm H (mem_filter.mpr ⟨mem_univ _,hH⟩)⟩

open Classical in
def family (n : ℕ) := (exists_maximal n).choose

theorem family_bipartite (n : ℕ) : Bipartite (family n) := (exists_maximal n).choose_spec.1

open Classical in
theorem family_lower {c : ℝ} (hc : c < leading) :
    ∀ᶠ n : ℕ in atTop, target n c ≤ Tree.score (family n) := by
  filter_upwards [tree_score hc] with n hn
  obtain ⟨G,hb,hg⟩ := hn
  exact hg.trans ((exists_maximal n).choose_spec.2 G hb)

open Classical in
theorem promise_le_total {n : ℕ} (G : SimpleGraph (Fin n)) :
    Tree.promisedQueries G ≤ boundedErrorQQuery (graphCollision G) := by
  exact qQueryOn_comp_read_le_qQuery (fun x : {x : Fin n → Bool // Tree.AtMostOne G x} => x.1)
    (graphCollision G) (queryCounts_nonempty (fun _ _ h => congrArg _ h) (by norm_num))

open Classical in
theorem family_total (n : ℕ) :
    Tree.promisedQueries (family n) ≤ boundedErrorQQuery (graphCollision (family n)) :=
  promise_le_total _

open Classical in
theorem family_xor (n : ℕ) :
    Tree.promisedQueries (family n) ≤ 2 * xorQQueryOn id (graphCollision (family n)) (1 / 3) := by
  have hne := xorQueryCounts_nonempty (read := id) (f := graphCollision (family n))
    (ε := 1 / 3) (fun _ _ h => congrArg (graphCollision (family n)) h) (by norm_num)
  exact (family_total n).trans (Nat.sInf_le (two_mul_mem_queryCounts_of_xor (Nat.sInf_mem hne)))

open Classical in
private def observed (n : ℕ) :=
  (log (Tree.score (family n)) - log n / 2) / (log (log n)) ^ 2

def loss (n : ℕ) := max 0 (leading - observed n)

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := le_max_left _ _

theorem loss_tendsto : Tendsto loss atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (loss_nonneg n), fun b hb => ?_⟩
  have hc : leading - b / 2 < leading := by linarith
  filter_upwards [eventually_gt_atTop 0, family_lower hc,
    tendsto_loglog.eventually (eventually_gt_atTop 0)] with n hn h hlog
  have he := log_le_log (by unfold target; positivity) h
  rw [log_target hn] at he
  have hu : leading - b / 2 ≤ observed n := by
    rw [observed,le_div_iff₀ (by positivity)]
    linarith
  exact max_lt hb (by linarith)

open Classical in
/-- The leading constant with an explicit, nonnegative, vanishing loss. -/
theorem family_score :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) *
        exp ((1 / (8 * log 2) - loss n) * (log (log n)) ^ 2) ≤
      Tree.score (family n) := by
  filter_upwards [eventually_gt_atTop 0,family_lower leading_pos,
    tendsto_loglog.eventually (eventually_gt_atTop 0)] with n hn hm hl
  have hp : (0 : ℝ) < Tree.score (family n) :=
    lt_of_lt_of_le (by unfold target; positivity) hm
  have hc : leading - loss n ≤ observed n :=
    sub_le_comm.mp (le_max_right _ _)
  rw [observed,le_div_iff₀ (by positivity)] at hc
  change target n (leading - loss n) ≤ _
  rw [← log_le_log_iff (by unfold target; positivity) hp,log_target hn]
  linarith

open Classical in
/-- The signed adversary bound for at most one colliding edge. -/
theorem family_adversary :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) *
        exp ((1 / (8 * log 2) - loss n) * (log (log n)) ^ 2) ≤
      Tree.promisedAdv (family n) := by
  filter_upwards [family_score] with n hn
  exact hn.trans (Tree.score_le_adv _)

open Classical in
/-- The promised query bound for the very same family and vanishing loss. -/
theorem family_asymptotic :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) *
        exp ((1 / (8 * log 2) - loss n) * (log (log n)) ^ 2) ≤
      Tree.promisedQueries (family n) := by
  filter_upwards [family_score] with n hn
  exact hn.trans (Tree.score_le_queries _)

open Classical in
/-- The total problem on the same family. -/
theorem family_unrestricted :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) *
        exp ((1 / (8 * log 2) - loss n) * (log (log n)) ^ 2) ≤
      boundedErrorQQuery (graphCollision (family n)) := by
  filter_upwards [family_asymptotic] with n hn
  exact hn.trans (Nat.cast_le.mpr (family_total n))

end
end QuantumQueryProblems.GraphCollision.Lower.TreeGrowth
