import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.ActiveSigned

set_option linter.style.header false

/-!
# Budget of the asymmetric signed test

The two mark bounds share the same sampling parameter. The larger one
need only be at most Q times the initial count, so the preparation cost
is unchanged.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open QuantumQueryComplexity FiveEighths Finset ActiveVolume

namespace Active

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : (V → Bool) → V → Bool} {a r ρ U : ℝ}

open Real

variable {b m s t g v P Q B R D τ δ : ℝ} {last : Bool}

theorem wide_charge (H : Round a b m s t g v P Q B r D τ δ last)
    (hrR : r ≤ R) (hR' : R ≤ Q * (a * s ^ 2)) :
    wideCharge a b B r R D τ (a * s / t) δ (maskRate a b s t) last ≤ 10 * Q ^ 3 * t := by
  obtain ⟨_,hQ,_,hc,hp⟩ := H.positive
  have hQ1 := H.shrink.trans H.overhead
  have ht := H.piece.ht
  have hr := H.count_pos
  have hD := H.degree_pos
  have hB := H.list_pos
  have hR := hr.trans_le hrR
  have h₁ : B * √(r * D / (maskRate a b s t * τ ^ 2)) ≤ Q ^ 3 * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    exact H.neighbor
  have h₂ : B * (maskRate a b s t * √(a * R)) ≤ Q ^ 3 * t := by
    have ha := H.piece.ha
    have hs := H.piece.hs
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ (Q * cost a b t) ^ 2 * (maskRate a b s t ^ 2 * (a * (Q * (a * s ^ 2)))) := by
        gcongr
        exact H.list_cap
      _ = Q ^ 3 * t ^ 2 := by unfold maskRate; field_simp
      _ ≤ _ := by rw [mul_pow,← pow_mul]; gcongr; norm_num
  have he : t ≤ Q ^ 3 * t := le_mul_of_one_le_left ht.le (one_le_pow₀ hQ1)
  unfold wideCharge
  linarith only [h₁,h₂,H.masks.2,H.columns,he]

theorem wide_budget (H : Round a b m s t g v P Q B r D τ δ last)
    (ht : 1 ≤ t) (hrR : r ≤ R) (hR' : R ≤ Q * (a * s ^ 2)) (l : ℕ) :
    wideQueries a b B r R D τ (a * s / t) δ (maskRate a b s t) last l ≤ queryCap Q t l := by
  refine Nat.mul_le_mul_left _ ?_
  apply Nat.floor_le_of_le
  refine le_trans ?_ (Nat.le_ceil _)
  have hQ1 := H.shrink.trans H.overhead
  have hu : 1 ≤ Q ^ 3 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) ht
  linarith only [wide_charge H hrR hR',hu]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}

theorem wide_round (H : Round A.card C.card m s t g v P Q B r D τ δ last)
    (bip : Sides G A C) (d : Local F B) (fixed : ∀ x, ∀ u ∈ C, x u = F x u)
    (w : V → ℝ) (ht : 1 ≤ t) (hrR : r ≤ R) (hR' : R ≤ Q * (A.card * s ^ 2))
    (hdeg : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) {l : ℕ} (hl : 1 ≤ l) :
    Procedure (queryCap Q t l) ((1 / 2) ^ l)
      (fun x => ((markedIn A (F x)).card : ℝ) ≤ R ∧ Thin G A C (F x) ∧
        (¬ HasCollision G (F x) → Eligible G A C r (A.card * s / t) δ w (F x)))
      (fun x found =>
        (¬ HasCollision G (F x) → found = false ∧ (last = false →
          (markedVol (remainder G A C r τ w last) A (F x) : ℝ) ≤ 2 * (v * t ^ 2 / P))) ∧
        (HasCollision G (F x) → found = true ∨
          (last = false ∧ HasCollision (remainder G A C r τ w last) (F x)))) := by
  obtain ⟨_,_,hτ,_,hp⟩ := H.positive
  have ht' := H.piece.ht
  have hs := H.piece.hs
  refine (wide_test bip d fixed w last H.list_pos.le H.count_pos.le hrR H.degree_pos.le
    hτ (by positivity) H.tol.le hp H.rate_le_one hdeg hl).weaken
      (fun _ => id) ?_ (wide_budget H ht hrR hR' _) le_rfl
  intro x _ _ h
  exact ⟨fun hn => ⟨(h.1 hn).1,fun hf => (h.1 hn).2.trans (H.shrink_volume hf)⟩,h.2⟩

end Active

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
