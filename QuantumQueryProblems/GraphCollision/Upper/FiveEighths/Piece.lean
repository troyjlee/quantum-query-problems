import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.Children

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Piece lemma for the two-volume recurrence

The rectangle tests, both estimates, and the optional signed test are
a single adaptive quantum procedure. Its only untested edges are covered
by a smaller set of rows and two graphs with reduced marked volumes.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {P m s q t σ ε : ℝ} {J L l : ℕ}

noncomputable def pieceBudget (n a b : ℕ) (P m s q t ε : ℝ) (J l : ℕ) : ℕ :=
  let θ := a * s / t
  let η := tolerance a b m s q t
  ⌊10 ^ 22 * (l : ℝ) * P ^ (J + 7) * t⌋₊ +
    reductionBudget n a b (P * s ^ 2) (η / θ) (η ^ 2 / θ) (η / P ^ 60)
      (P * (m / b)) (s ^ 2 * m / b / P ^ 12) θ (1 / θ) ε l (readHigh a b m s q t)

/-- The count and neighbor promises can be enforced before entering the piece.
Only the negative inputs need the marked-volume and column count bounds. -/
def PieceInput (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (P m s q t : ℝ) (x : V → Bool) : Prop :=
  Thin G A B x ∧ ((A ∩ marked x).card : ℝ) ≤ A.card * (P * s ^ 2) ∧
  (¬HasCollision G x → NbrBounded G A x (A.card * s / t)) ∧
  (¬HasCollision G x → ((B ∩ marked x).card : ℝ) ≤ P * B.card * q ∧
    volume G A x ≤ s ^ 2 * m ∧ volume G B x ≤ q * m)

open Classical in
theorem exists_piece (hg : Sides G A B)
    (fr : RectangleFrame G A B P (m / A.card) (m / B.card))
    (params : RectangleParams A B P (m / A.card) (m / B.card) (m / t ^ 2) q J L)
    (scale : Scale A.card B.card m s q t σ) (w : Slack P (P ^ J) σ)
    (hd : t ^ 3 ≤ A.card * (B.card : ℝ) * s) (ht : 1 ≤ t)
    (hθ : 4 * P ^ 120 ≤ A.card * s / t) (hε : 0 < ε) (hl : 1 ≤ l) :
    Procedure (pieceBudget (Fintype.card V) A.card B.card P m s q t ε J l)
      ((L : ℝ) ^ 2 * (1 / 2) ^ l + (ε + (ε + (1 / 2) ^ l)))
      (PieceInput G A B P m s q t) (ChildrenGood G A B P (P ^ J) (s ^ 2 * m) (q * m)) := by
  classical
  have ha := scale.ha
  have hb := scale.hb
  have hm := scale.hm
  have hp := w.pos
  have hs := scale.hs
  have hq := scale.hq
  have ht' := scale.ht
  let θ : ℝ := A.card * s / t
  let η := tolerance A.card B.card m s q t
  let test := readHigh A.card B.card m s q t
  have hθ' : 1 ≤ θ := by
    have := one_le_pow₀ w.one (n := 120)
    exact le_trans (by linarith) hθ
  have hθp := zero_lt_one.trans_le hθ'
  have he : 0 < η := scale.tol_pos
  have he1 := sample_conditions w hθ he
  have mass : A.card * (m / A.card) = m := by field_simp
  obtain ⟨H,X,le,hX,hX',bounds,hr⟩ := exists_rectangleReduction params fr hl hm ht mass rfl
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hen (u : V) (hu : u ∈ A) := (bounds u hu).1
  have htail (u : V) (hu : u ∈ A) :=
    ((bounds u hu).2 _ (scale.cutoff w)).trans (scale.tail_le w)
  have red := reduction le (hg.mono le) test (by positivity : 0 ≤ P * s ^ 2)
    (by positivity : 0 ≤ P * (m / B.card))
    (by positivity : 0 < s ^ 2 * m / B.card / P ^ 12) hθp.le
    (by positivity : 0 < 1 / θ) (one_div_le_one_div_of_le zero_lt_one hθ' |>.trans (by simp))
    (fr.mono le).col (by positivity : 0 < η / θ) (by positivity : 0 < η ^ 2 / θ)
    (by unfold energyBound; positivity :
      0 ≤ energyBound P (m / A.card) (m / B.card) (m / t ^ 2) q)
    (by positivity : 0 < η / P ^ 60) he1.1 he1.2 hen htail hε hl
  unfold pieceBudget
  refine Procedure.bind (hr.weaken (fun _ hx hn => (hx.2.2.2 hn).1)
    (fun _ _ _ => id) le_rfl le_rfl) (by positivity) fun found => ?_
  refine Procedure.map (red.weaken ?_ (fun _ _ _ => id) le_rfl le_rfl)
    (children H A B X (s ^ 2 * m / B.card / P ^ 12) (P ^ J) test found) ?_
  · exact fun x hx => ⟨hx.1.2.1,fun hn u =>
      (Nat.cast_le.mpr (nbr_mono le A x u)).trans (hx.1.2.2.1 hn u)⟩
  · exact fun x hx o ho => children_correct hg le hX hX' scale w hd rfl rfl hx.1.1
      (fun hn => (hx.1.2.2.2 hn).2) rfl hx.2 ho

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
