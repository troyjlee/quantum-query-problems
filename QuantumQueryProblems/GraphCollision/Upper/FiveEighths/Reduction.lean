import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Procedure
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Exceptional
import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Signed

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The adaptive quantum program on a piece after rectangle pruning

The first sample finds exceptional rows. The second predicts column counts on
the remaining graph. We either defer the high columns or run the signed test.
The positive-input guarantee never assumes success of either estimate.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {A B : Finset V}
variable {D τ E θ p h F δ R ε K : ℝ} {l : ℕ}

theorem nbr_mono (h : H ≤ G) (A : Finset V) (x : V → Bool) (u : V) :
    (markedNbrs H A x u).card ≤ (markedNbrs G A x u).card :=
  card_le_card (inter_subset_inter (rect_neighbors_mono h u) (Subset.refl _))

theorem noCollision_mono (h : H ≤ G) {x : V → Bool} (hx : ¬HasCollision G x) :
    ¬HasCollision H x := by
  rintro ⟨u,v,e,hu,hv⟩
  exact hx ⟨u,v,h e,hu,hv⟩

theorem markedIn_eq (A : Finset V) (x : V → Bool) : markedIn A x = A ∩ marked x := by
  ext u
  simp [markedIn,marked]

theorem signedBudget_mono {a b b' : ℕ} (hb : b ≤ b') :
    signedTestBudget a b R D τ θ E p ≤ signedTestBudget a b' R D τ θ E p := by
  unfold signedTestBudget signedCost
  gcongr

/-- Optional test after the predictions are revealed. -/
theorem highTest (G : SimpleGraph V) [DecidableRel G.Adj] (base : SimpleGraph V) (sub : G ≤ base)
    (A B S : Finset V)
    (test : Bool) (hR : 0 ≤ R) (hD : 0 ≤ D) (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hE : 0 ≤ E) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D) (hl : 1 ≤ l) :
    Procedure (if test then 4 * l * signedTestBudget A.card B.card R D τ θ E p else 0)
      ((1 / 2) ^ l)
      (fun x => ((A ∩ marked x).card : ℝ) ≤ R ∧
        (¬HasCollision base x → NbrBounded G A x θ ∧ PredictionGood G A B S x τ D E))
      (fun x accept => (¬HasCollision base x → accept = false) ∧
        (test = true → signedPositive (isolate G (lowSet G S B τ)) A
          (B \ lowSet G S B τ) x → accept = true)) := by
  classical
  cases test
  · exact Procedure.ret false (fun _ _ => by simp) (by positivity)
  let L := lowSet G S B τ
  have hle : isolate G L ≤ G := fun _ _ e => e.1
  have hdeg (u : V) (hu : u ∈ B \ L) : ((isolate G L).degree u : ℝ) ≤ D :=
    (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hle)).trans (hd u (mem_sdiff.mp hu).1)
  have hd' (u : V) (hu : u ∈ B \ L) : τ ≤ (nbrCount G S u : ℝ) := by
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hu
    exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hb,h⟩)).le
  obtain ⟨P,hP,hy,hn⟩ := exists_signedTest_amplified (isolate G L) A (B \ L)
    (fun u => ↑(nbrCount G S u)) hR hD hτ hθ hE hp hp' hdeg hd' hl
  refine Procedure.weaken (q := 4 * l * signedTestBudget A.card (B \ L).card R D τ θ E p)
    (ε := (1 / 2) ^ l) ?_ (fun _ => id) (fun _ _ _ => id)
    (Nat.mul_le_mul_left _ (signedBudget_mono (card_le_card sdiff_subset))) le_rfl
  refine Procedure.test hP id (by positivity) fun x hx i hi => ?_
  have hc : ((markedIn A x).card : ℝ) ≤ R := by rw [markedIn_eq]; exact hx.1
  cases i
  · simp only [id, imp_true_iff, true_implies, Bool.false_eq_true,
      imp_false, true_and, not_not] at hi
    exact ⟨⟨fun h => (noCollision_mono (hle.trans sub) h hi.hasCollision).elim,fun _ _ => rfl⟩,
      hy x hi hc⟩
  · simp only [id, imp_true_iff, Bool.true_eq_false,
      imp_false, and_true, not_not] at hi
    have hnc := noCollision_mono (hle.trans sub) hi
    obtain ⟨hcap,hpred⟩ := hx.2 hi
    exact ⟨⟨fun _ => rfl,fun _ he => (hnc he.hasCollision).elim⟩,
      hn x hnc hc (fun u _ => (Nat.cast_le.mpr (nbr_mono hle A x u)).trans (hcap u))
        hpred.signed⟩

/-- Numerical error bound delivered by the least-squares estimate. -/
noncomputable def errorCap (a : ℕ) (r δ : ℝ) := 4 * a * r * (26 * δ)

/-- A fixed sum of the two estimation budgets and the optional signed test. -/
noncomputable def reductionBudget (n a b : ℕ) (r h F δ D τ θ p ε : ℝ) (l : ℕ)
    (test : Bool) :=
  sharpEstimateBudget n a (a * r) (h ^ 2 * F) (F / 104) ε +
    (sharpEstimateBudget n a (a * r) (4 * F) δ ε +
      if test then 4 * l * signedTestBudget a b (a * r) D τ θ (errorCap a r δ) p else 0)

/-- The public transcript consists of the exceptional rows, a predictor, and an
acceptance flag. The row set and predictor can be arbitrary on positive inputs. -/
abbrev Transcript (V : Type) := Finset V × Finset V × Bool

def Reduced (base : SimpleGraph V) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (r F δ D τ K : ℝ) (test : Bool) (x : V → Bool) (o : Transcript V) : Prop :=
  let H := isolate G o.1
  let L := lowSet H o.2.1 B τ
  (¬HasCollision base x → o.2.2 = false ∧ o.1 ⊆ A ∧
    (o.1.card : ℝ) * F ≤ A.card * r * K ∧
    PredictionGood H A B o.2.1 x τ D (errorCap A.card r δ)) ∧
  (test = true → signedPositive (isolate H L) A (B \ L) x → o.2.2 = true)

theorem reduction {base : SimpleGraph V} (le : G ≤ base) (s : Sides G A B) (test : Bool) {r : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hτ : 0 < τ) (hθ : 0 ≤ θ)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : ∀ u ∈ B, (G.degree u : ℝ) ≤ D)
    (hh : 0 < h) (hF : 0 < F) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hv : h ^ 2 * F ≤ (F / 104) ^ 2) (hv' : 4 * F ≤ δ ^ 2)
    (hen : ∀ w ∈ A, ∑ u ∈ A, rowCodegree G w u ^ 2 ≤ K)
    (htail : ∀ u ∈ A, ∑ w ∈ A with h ≤ rowCodegree G u w, rowCodegree G u w ≤ δ)
    (hε : 0 < ε) (hl : 1 ≤ l) :
    Procedure (reductionBudget (Fintype.card V) A.card B.card r h F δ D τ θ p ε l test)
      (ε + (ε + (1 / 2) ^ l))
      (fun x => ((A ∩ marked x).card : ℝ) ≤ A.card * r ∧
        (¬HasCollision base x → NbrBounded G A x θ))
      (Reduced base G A B r F δ D τ K test) := by
  classical
  obtain ⟨O,fo,do',S,P,hP,hs,hgood⟩ :=
    exists_exceptionalRows G A (R := A.card * r) hh hF hK hv hε hen htail
  have first : Procedure (sharpEstimateBudget (Fintype.card V) A.card
      (A.card * r) (h ^ 2 * F) (F / 104) ε) ε
      (fun x => ((A ∩ marked x).card : ℝ) ≤ A.card * r)
      (fun x (Y : Finset V) => Y ⊆ A ∧ (Y.card : ℝ) * F ≤ A.card * r * K ∧
        ∀ u ∈ A, RowSplit (isolate G Y) A x δ (4 * F) u) :=
    Procedure.of_success_if hP S (fun x i => ((S i).card : ℝ) * F ≤ A.card * r * K ∧
      ∀ u ∈ A, RowSplit (isolate G (S i)) A x δ (4 * F) u)
      (fun x hx => (hgood x hx).trans (sum_le_sum fun i _ => by split_ifs <;> exact le_rfl))
      (fun _ _ i hi => ⟨hs i,hi⟩)
  unfold reductionBudget
  refine Procedure.bind (first.guard hε.le _ (fun x => ¬HasCollision base x)
    (fun _ hx _ => hx.1)) (by positivity) fun Y => ?_
  let H := isolate G Y
  have sub : H ≤ G := fun _ _ e => e.1
  have hdeg (u : V) (hu : u ∈ B) : (H.degree u : ℝ) ≤ D :=
    (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le sub)).trans (hd u hu)
  obtain ⟨O',fo',de',Z,Q,hQ,hpred⟩ :=
    exists_prediction (s.mono sub) hr hτ hD hdeg hδ (by positivity) hv' hε
  have second : Procedure (sharpEstimateBudget (Fintype.card V) A.card
      (A.card * r) (4 * F) δ ε) ε
      (fun x => ¬HasCollision H x ∧ ((A ∩ marked x).card : ℝ) ≤ A.card * r ∧
        ∀ u ∈ A, RowSplit H A x δ (4 * F) u)
      (fun x z => PredictionGood H A B z x τ D (errorCap A.card r δ)) :=
    Procedure.of_success hQ Z (fun x hx => hpred x hx.1 hx.2.1 hx.2.2)
  refine Procedure.bind (second.guard hε.le _ (fun x => ¬HasCollision base x)
    (fun _ hx hn => ⟨noCollision_mono (sub.trans le) hn,hx.1.1,(hx.2 hn).2.2⟩)) (by positivity)
    fun z => ?_
  have third := highTest H base (sub.trans le) A B z test (by positivity : 0 ≤ A.card * r) hD hτ hθ
    (by unfold errorCap; positivity : 0 ≤ errorCap A.card r δ) hp hp' hdeg hl
  refine Procedure.map (f := fun b => (Y,z,b)) (third.weaken (post' := _) ?_
    (fun _ _ _ => id) le_rfl le_rfl) ?_
  · exact fun x hx => ⟨hx.1.1.1,fun hn => ⟨fun u =>
      (Nat.cast_le.mpr (nbr_mono sub A x u)).trans (hx.1.1.2 hn u),hx.2 hn⟩⟩
  · intro x hx b hb
    exact ⟨fun hn => ⟨hb.1 hn,(hx.1.2 hn).1,(hx.1.2 hn).2.1,hx.2 hn⟩,hb.2⟩

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
