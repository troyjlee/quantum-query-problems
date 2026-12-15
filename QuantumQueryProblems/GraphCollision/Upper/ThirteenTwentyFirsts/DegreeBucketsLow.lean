import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.DegreeBucketsInput

set_option linter.style.header false

/-!
# Removing the low-degree rows

The checked count makes the volume of the low-degree rows small enough
for a single cover test.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

open Finset FiveEighths

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
variable {m s q P t ε U v : ℝ} {k L l : ℕ}

namespace DegreeBuckets

variable (D : DegreeBuckets G A B P m s t)

theorem low_volume (c : Context G A B k P m s q t) {x : V → Bool}
    (hx : LocalInput G A B k P m s q t x) :
    volume D.lowGraph A x ≤ (P * t) ^ 2 := by
  have ha := c.scale.ha
  have hs := c.scale.hs
  have hp : 1 ≤ P := by linarith [D.two]
  rw [volume_eq,markedVol,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ A ∩ marked x, t ^ 2 / (A.card * s ^ 2) :=
      sum_le_sum fun u hu => restricted_degree (by positivity) D.small u (mem_inter.mp hu).1
    _ = ((A ∩ marked x).card : ℝ) * (t ^ 2 / (A.card * s ^ 2)) := by simp
    _ ≤ A.card * (P * s ^ 2) * (t ^ 2 / (A.card * s ^ 2)) :=
      mul_le_mul_of_nonneg_right hx.2.1 (by positivity)
    _ = P * t ^ 2 := by field_simp
    _ ≤ (P * t) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide)) (sq_nonneg _)

private theorem low_budget (hp : 128 ≤ P) (ht : 1 ≤ t) :
    elementaryBudget P (P * t) ≤ Bucket.quota P t := by
  have hp' : 1 ≤ P := by linarith
  have h₀ : (10 : ℝ) ^ 30 ≤ P ^ 20 :=
    (by norm_num : (10 : ℝ) ^ 30 ≤ 128 ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) hp 20)
  apply Nat.ceil_mono
  calc
    _ ≤ P ^ 20 * P ^ 10 * (P * t) := by gcongr
    _ = P ^ 31 * t := by ring
    _ ≤ P ^ 4000 * t := by gcongr; norm_num

theorem low_test (o : Overhead (Fintype.card V) P ε 400 L l)
    (c : Context G A B k P m s q t) :
    Procedure (Bucket.quota P t) (32 * ε) (LocalInput G A B k P m s q t)
      (fun x (b : Bool) => if b then HasCollision G x else ¬HasCollision D.lowGraph x) := by
  have ht := c.scale.ht
  have hle : t ≤ P * t := le_mul_of_one_le_left ht.le o.one
  have ha := c.scale.size.trans (pow_le_pow_left₀ ht.le hle 2)
  have test := (c.sides.mono D.low_le).exists_cover o.large (c.one.trans hle) ha
    o.error o.log o.log_error
  refine test.weaken (fun _ hx _ => D.low_volume c hx) ?_ (low_budget o.large c.one)
    (by linarith [o.error])
  intro x _ b hb
  split
  · rename_i h
    obtain ⟨u,w,e,hu,hw⟩ := hb.mp h
    exact ⟨u,w,D.low_le e,hu,hw⟩
  · rename_i h
    exact fun hc => h (hb.mpr hc)

end DegreeBuckets

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
