import QuantumQueryProblems.GraphCollision.Upper.ActiveVolume.Budget
import QuantumQueryProblems.GraphCollision.Upper.ActiveVolume.Fit

set_option linter.style.header false

/-!
# Charging a filtered test to a volume round

P is the shrinkage parameter. Q may be much larger and includes the overhead
of the public predicate lists. Reducing the mask rate by the base cost of
one predicate makes the substitution lemma sufficient for the signed dual.
The resulting cubic power of that cost is affordable by the degree bound.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ActiveVolume

open Real Finset
noncomputable section

variable {a b m s t g v P Q B r D τ δ : ℝ} {last : Bool}

def maskRate (a b s t : ℝ) := 1 / (cost a b t * (a * s / t))

/-- Assumptions on an individual invocation. All error parameters refer to
the filtered bits, and apply only on negative inputs. -/
structure Round (a b m s t g v P Q B r D τ δ : ℝ) (last : Bool) : Prop where
  piece : Scale a b m s t
  group : 1 ≤ g
  kept : 1 ≤ scale m s t g
  volume : 1 ≤ v
  shrink : 1 ≤ P
  overhead : P ≤ Q
  list_pos : 0 < B
  list_cap : B ≤ Q * cost a b t
  count_pos : 0 < r
  count_cap : r ≤ Q * count a m s t g v
  degree_pos : 0 < D
  degree_cap : D ≤ Q * (m / b)
  tol : 0 < δ
  error : 4 * r * δ ≤ count a m s t g v * tolerance a b m s t g / P ^ 2
  floor : v * (t ^ 2 / b) / P ≤ τ
  final : last = true → τ ≤ t ^ 2 / b
  step : last = false → τ ≤ v * (t ^ 2 / b) / P

namespace Round

variable (H : Round a b m s t g v P Q B r D τ δ last)
include H

theorem positive :
    0 < P ∧ 0 < Q ∧ 0 < τ ∧ 0 < cost a b t ∧ 0 < maskRate a b s t := by
  have hP := zero_lt_one.trans_le H.shrink
  have hv := zero_lt_one.trans_le H.volume
  have hQ := hP.trans_le H.overhead
  obtain ⟨ha, hb, _, hs, ht, _⟩ := H.piece
  unfold maskRate cost
  exact ⟨hP, hQ, lt_of_lt_of_le (by positivity) H.floor, by positivity, by positivity⟩

theorem rate_le_one : maskRate a b s t ≤ 1 := by
  have h := (H.piece.budget H.group).2
  have h₁ : 1 ≤ cost a b t := by
    have ha := H.piece.ha
    have hb := H.piece.hb
    have ht := H.piece.ht
    have hstep := H.piece.high.trans (mul_le_of_le_one_right
      (show 0 ≤ a * b by positivity) H.piece.small)
    exact one_le_rpow ((one_le_div (by positivity)).mpr hstep) (by norm_num)
  exact one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le h₁
    (h.floor.trans h.mask)) |>.trans (by norm_num)

theorem saving :
    count a m s t g v * tolerance a b m s t g ≤ v * (a * s ^ 2) * base a b s t := by
  have hg := zero_lt_one.trans_le H.group
  have hsc := zero_lt_one.trans_le H.kept
  obtain ⟨ha, hb, hm, hs, ht, _⟩ := H.piece
  have hbase : 0 < base a b s t := by unfold base; positivity
  unfold tolerance count
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hbase.le
  rw [← le_div_iff₀ hsc, mul_comm v]
  exact min_le_right _ _

theorem squared_error :
    a * s / t * (4 * r * δ) ≤ t ^ 2 * (v * (t ^ 2 / b) / P) ^ 2 := by
  have hP := H.positive.1
  obtain ⟨ha, hb, hm, hs, ht, _⟩ := H.piece
  have hv := zero_lt_one.trans_le H.volume
  calc
    _ ≤ a * s / t * (v * (a * s ^ 2) * base a b s t / P ^ 2) :=
      mul_le_mul_of_nonneg_left (H.error.trans
        (div_le_div_of_nonneg_right H.saving (sq_nonneg _))) (by positivity)
    _ = t ^ 2 * v * ((t ^ 2 / b) / P) ^ 2 := by unfold base; field_simp
    _ ≤ t ^ 2 * v ^ 2 * ((t ^ 2 / b) / P) ^ 2 := by
      gcongr
      exact le_self_pow₀ H.volume (by decide)
    _ = _ := by ring

theorem shrink_volume (hh : last = false) :
    b * τ + √(b * (4 * r * δ)) ≤ 2 * (v * t ^ 2 / P) := by
  have hP := H.positive.1
  have hv := zero_lt_one.trans_le H.volume
  have hτ := H.positive.2.2.1
  have hr := H.count_pos
  have hδ := H.tol
  have hm := (H.piece.budget H.group).2.mask
  obtain ⟨ha, hb, _, hs, ht, _⟩ := H.piece
  rw [two_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (H.step hh) hb.le).trans_eq (by field_simp)
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ = b ^ 2 / t ^ 2 * (t ^ 2 / b * (4 * r * δ)) := by field_simp
    _ ≤ b ^ 2 / t ^ 2 * (t ^ 2 * (v * (t ^ 2 / b) / P) ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hm (by positivity)).trans H.squared_error) (by positivity)
    _ = _ := by field_simp

theorem neighbor :
    B ^ 2 * (r * D / (maskRate a b s t * τ ^ 2)) ≤ (Q ^ 3 * t) ^ 2 := by
  obtain ⟨hP, hQ, hτ, hc, _⟩ := H.positive
  have hv := zero_lt_one.trans_le H.volume
  have hsc := zero_lt_one.trans_le H.kept
  have hr := H.count_pos
  have hD := H.degree_pos
  have hB := H.list_pos
  have hdegree := (H.piece.budget H.group).2.degree
  have hη : base a b s t ≤ tolerance a b m s t g := by
    obtain ⟨ha, hb, _, hs, ht, _⟩ := H.piece
    exact le_mul_of_one_le_left (by unfold base; positivity) H.kept
  have hcnt : 0 < count a m s t g v := pos_of_mul_pos_right
    (hr.trans_le H.count_cap) hQ.le
  obtain ⟨ha, hb, hm, hs, ht, _⟩ := H.piece
  have hk : count a m s t g v * (cost a b t ^ 3 * (m / b)) ≤
      v * (a * s ^ 2) * base a b s t :=
    (mul_le_mul_of_nonneg_left (hdegree.trans hη) hcnt.le).trans H.saving
  calc
    _ ≤ (Q * cost a b t) ^ 2 * ((Q * count a m s t g v) * (Q * (m / b)) /
        (maskRate a b s t * (v * (t ^ 2 / b) / P) ^ 2)) := by
      have hp := H.positive.2.2.2.2
      gcongr
      · exact H.list_cap
      · exact H.count_cap
      · exact H.degree_cap
      · exact H.floor
    _ = (Q ^ 4 * P ^ 2 * (a * s / t) / (v * (t ^ 2 / b)) ^ 2) *
        (count a m s t g v * (cost a b t ^ 3 * (m / b))) := by
      unfold maskRate
      field_simp
    _ ≤ (Q ^ 4 * P ^ 2 * (a * s / t) / (v * (t ^ 2 / b)) ^ 2) *
        (v * (a * s ^ 2) * base a b s t) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = Q ^ 4 * P ^ 2 * t ^ 2 / v := by unfold base; field_simp
    _ ≤ Q ^ 4 * Q ^ 2 * t ^ 2 := by
      refine (div_le_self (by positivity) H.volume).trans ?_
      gcongr
      exact H.overhead
    _ = _ := by ring


theorem masks :
    B * (maskRate a b s t * √(a * r)) ≤ Q ^ 3 * t ∧ B * √a ≤ Q ^ 3 * t := by
  obtain ⟨_, hQ, _, hc, hp⟩ := H.positive
  have hQ1 := H.shrink.trans H.overhead
  have hr := H.count_pos
  have hB := H.list_pos
  have hrc := H.count_cap.trans (mul_le_mul_of_nonneg_left
    (show count a m s t g v ≤ a * s ^ 2 from min_le_left _ _) hQ.le)
  have hbgt := (H.piece.budget H.group).2.count
  obtain ⟨ha, hb, _, hs, ht, _⟩ := H.piece
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    calc
      _ ≤ (Q * cost a b t) ^ 2 * (maskRate a b s t ^ 2 * (a * (Q * (a * s ^ 2)))) := by
        gcongr
        exact H.list_cap
      _ = Q ^ 3 * t ^ 2 := by unfold maskRate; field_simp
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul]
        gcongr
        norm_num
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt ha.le, mul_pow]
    calc
      _ ≤ (Q * cost a b t) ^ 2 * a := by gcongr; exact H.list_cap
      _ = Q ^ 2 * (cost a b t ^ 2 * a) := by ring
      _ ≤ _ := by rw [← pow_mul]; gcongr; norm_num

theorem columns :
    √(9 * (b * (1 + extra τ last) + (a * s / t) / τ ^ 2 * (4 * r * δ))) ≤ 6 * t := by
  have hτ := H.positive.2.2.1
  have hh := (H.piece.budget H.group).2
  obtain ⟨ha, hb, _, hs, ht, _⟩ := H.piece
  have he : extra τ last ≤ t ^ 2 / b := by
    unfold extra
    split
    · exact H.final ‹_›
    · positivity
  have hsize : b * (1 + extra τ last) ≤ 2 * t ^ 2 := by
    have h := (one_le_div hb).mp hh.floor
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hb.le).trans ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
    linarith
  have hcol : a * s / t / τ ^ 2 * (4 * r * δ) ≤ t ^ 2 := by
    have hv := zero_lt_one.trans_le H.volume
    have hP := H.positive.1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine H.squared_error.trans ?_
    gcongr
    exact H.floor
  rw [sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [hsize, hcol, sq_nonneg t]⟩

theorem charge {a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) :
    signedCharge a' b' B r D τ (a * s / t) δ (maskRate a b s t) last ≤ 10 * Q ^ 3 * t := by
  obtain ⟨_, hQ, _, _, hp⟩ := H.positive
  have hQ1 := H.shrink.trans H.overhead
  have ht := H.piece.ht
  have hr := H.count_pos
  have hD := H.degree_pos
  have hB := H.list_pos
  have hx : 0 ≤ extra τ last := by
    have := H.positive.2.2.1
    unfold extra
    split <;> positivity
  have h₁ : B * √(r * D / (maskRate a b s t * τ ^ 2)) ≤ Q ^ 3 * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    exact H.neighbor
  have he : t ≤ Q ^ 3 * t := le_mul_of_one_le_left ht.le (one_le_pow₀ hQ1)
  have h₂ := H.masks
  have h₃ := H.columns
  refine le_trans (b := signedCharge a b B r D τ (a * s / t) δ (maskRate a b s t) last) ?_ ?_
  · unfold signedCharge
    gcongr
  · unfold signedCharge
    linarith only [h₁, h₂.1, h₂.2, h₃, he]

end Round

def queryCap (Q t : ℝ) (l : ℕ) := 4 * l * ⌈90112 * (Q ^ 3 * t)⌉₊

theorem Round.budget (H : Round a b m s t g v P Q B r D τ δ last)
    {na nb l : ℕ} (ha : (na : ℝ) ≤ a) (hb : (nb : ℝ) ≤ b) (ht : 1 ≤ t) :
    scheduleQueries na nb B r D τ (a * s / t) δ (maskRate a b s t) last l ≤ queryCap Q t l := by
  refine Nat.mul_le_mul_left _ ?_
  apply Nat.floor_le_of_le
  refine le_trans ?_ (Nat.le_ceil _)
  have hQ1 := H.shrink.trans H.overhead
  have hu : 1 ≤ Q ^ 3 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) ht
  linarith only [H.charge ha hb, hu]

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V}

/-- An operational subroutine. On a negative input an intermediate round
must reduce the remaining volume. In the last round all positives are detected. -/
theorem Round.test (H : Round a b m s t g v P Q B r D τ δ last)
    (bip : FiveEighths.Sides G A C) {F : (V → Bool) → V → Bool}
    (d : Local F B) (fixed : ∀ x, ∀ u ∈ C, x u = F x u)
    (w : V → ℝ) (ha : (A.card : ℝ) ≤ a) (hb : (C.card : ℝ) ≤ b) (ht : 1 ≤ t)
    (hdeg : ∀ u ∈ C, (G.degree u : ℝ) ≤ D) {l : ℕ} (hl : 1 ≤ l) :
    FiveEighths.Procedure (queryCap Q t l) ((1 / 2) ^ l)
      (fun x => Eligible G A C r (a * s / t) δ w (F x)) (fun x found =>
        (¬ HasCollision G (F x) → found = false ∧ (last = false →
          (markedVol (remainder G A C r τ w last) A (F x) : ℝ) ≤ 2 * (v * t ^ 2 / P))) ∧
        (HasCollision G (F x) → found = true ∨
          (last = false ∧ HasCollision (remainder G A C r τ w last) (F x)))) := by
  obtain ⟨_, _, hτ, _, hp⟩ := H.positive
  have ht' := H.piece.ht
  have ha' := H.piece.ha
  have hs := H.piece.hs
  refine (filteredTest bip d fixed w last H.list_pos.le H.count_pos.le H.degree_pos.le
    hτ (by positivity) H.tol.le hp H.rate_le_one hdeg hl).weaken
      (fun _ => id) ?_ (H.budget ha hb ht) le_rfl
  intro x _ _ h
  refine ⟨fun hn => ⟨(h.1 hn).1, fun hf => ((h.1 hn).2.trans ?_).trans (H.shrink_volume hf)⟩, h.2⟩
  have := H.count_pos
  have := H.tol
  gcongr

end
end QuantumQueryProblems.GraphCollision.Upper.ActiveVolume
