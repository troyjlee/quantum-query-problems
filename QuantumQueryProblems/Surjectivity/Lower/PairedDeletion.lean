import QuantumQueryProblems.Surjectivity.Lower.Monomials

set_option linter.style.header false

/-! # Paired deletion of singleton labels

Choose a common sign, then retain the singleton labels independently.
Adding the two power sums removes both square roots.
-/

namespace QuantumQueryProblems.Surjectivity.Lower

open Finset QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

noncomputable section

/-- The power sums of two functions have controlled degree if their sum and product do. -/
theorem powerSumLow {ι α : Type} {v : ι → α → ℝ} {r s : α → ℝ}
    (ha : Low v 1 (fun x => r x + s x))
    (hb : Low v 2 (fun x => r x * s x)) (j : ℕ) :
    Low v j (fun x => r x ^ j + s x ^ j) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa using (Low.const (v := v) 0 (1 + 1))
  | one => simpa using ha
  | more j h0 h1 =>
    have h := (h1.mul ha).sub (h0.mul hb)
    convert h using 1
    funext x
    ring

/-- Paired singleton retention powers consume at most one degree per distinct label.
Use t = T + a, m = M + a, c = 16 / n. The outer factor 1/2 is a scalar. -/
theorem retentionLow {ι α : Type} {v : ι → α → ℝ} {t : α → ℝ}
    (ht : Low v 1 t) (ht0 : ∀ x, 0 ≤ t x)
    {m : ℝ} (hm : 0 ≤ m) (c : ℝ) (j : ℕ) :
    Low v j (fun x =>
      (1 - c * (Real.sqrt (t x) + Real.sqrt m) ^ 2) ^ j +
      (1 - c * (Real.sqrt (t x) - Real.sqrt m) ^ 2) ^ j) := by
  have h := (Low.const (v := v) 1 2).sub
    ((ht.add (Low.const 1 m)).scale (2 * c))
  have g := ht.sub (Low.const 1 m)
  apply powerSumLow
  · convert h using 1
    funext x
    linear_combination -2 * c * Real.sq_sqrt (ht0 x) - 2 * c * Real.sq_sqrt hm
  · have h' := ((h.sub (Low.const 1 1)).mono (by decide : 1 ≤ 2)).add
      ((g.mul g).scale (c ^ 2))
    convert h' using 1
    funext x
    generalize ha : Real.sqrt (t x) = a
    generalize hb : Real.sqrt m = b
    have hx : a ^ 2 = t x := ha ▸ Real.sq_sqrt (ht0 x)
    have hy : b ^ 2 = m := hb ▸ Real.sq_sqrt hm
    rw [← hx, ← hy]
    ring

/-- The one-label retention law, extended linearly in r to the entire real line. -/
def coin (r : ℝ) : NL :=
  (1 - r) • LinearMap.proj 0 + r • LinearMap.proj 1

/-- Average a test over the two possible retention outcomes. -/
theorem coin_apply (r : ℝ) (f : ℕ → ℝ) :
    coin r f = (1 - r) * f 0 + r * f 1 := rfl

/-- The two retention weights sum to one. -/
theorem coin_mass (r : ℝ) : coin r 1 = 1 := by
  rw [coin_apply]; simp

private theorem coin_pow (r : ℝ) (k : ℕ) :
    coin r (fun i => (i : ℝ) ^ k) = r ^ (if k = 0 then 0 else 1 : ℕ) := by
  cases k <;> simp [coin_apply]

variable {m n d : ℕ}

/-- Evaluate a count polynomial after the second block of n singleton labels
has been retained independently with probability r. -/
def thin (f : (Fin m ⊕ Fin n → ℕ) → ℝ) (x : Fin m → ℕ) (r : ℝ) : ℝ :=
  iid (coin r) n (fun y => f (Sum.elim x y))

/-- The choice of the sign is shared by all n singleton labels. -/
def paired (r s : (Fin m → ℕ) → ℝ) (f : (Fin m ⊕ Fin n → ℕ) → ℝ)
    (x : Fin m → ℕ) : ℝ :=
  1 / 2 * (thin f x (r x) + thin f x (s x))

private def used (j : Fin n → ℕ) := ∑ i, if j i = 0 then 0 else 1

private theorem thin_monomial (c : ℝ) (j : Fin m ⊕ Fin n → ℕ) (x : Fin m → ℕ)
    (r : ℝ) :
    thin (fun y => c * ∏ i, coord i y ^ j i) x r =
      c * (∏ i, coord i x ^ j (.inl i)) * r ^ used (fun i => j (.inr i)) := by
  simp only [thin, Fintype.prod_sum_type, coord, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
  rw [escale, iid_prod (coin r) (fun i y => (y : ℝ) ^ j (.inr i))]
  simp only [coin_pow, used, prod_pow_eq_pow_sum]

private theorem coord_monomial (j : Fin m → ℕ) :
    Low coord (∑ i, j i) (fun x => ∏ i, coord i x ^ j i) := by
  suffices ∀ S : Finset (Fin m),
      Low coord (∑ i ∈ S, j i) (fun x => ∏ i ∈ S, coord i x ^ j i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (Low.const (v := coord (ι := Fin m)) 0 1)
  | @insert i S hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    suffices ∀ k : ℕ, Low coord k (fun x : Fin m → ℕ => coord i x ^ k) from
      (this _).mul ih
    intro k
    induction k with
    | zero => simpa using (Low.const (v := coord (ι := Fin m)) 0 1)
    | succ k ih' => simpa only [pow_succ'] using ih'.step i

/-- Paired thinning preserves degree, even at parameters outside the probability
interval. A repeated singleton variable incurs only one power of retention. -/
theorem paired_low {r s : (Fin m → ℕ) → ℝ}
    (hp : ∀ j : ℕ, Low coord j (fun x => r x ^ j + s x ^ j))
    {f : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : Low coord d f) :
    Low coord d (paired r s f) := by
  refine onMonomials coord (fun e g => Low coord e (paired r s g)) ?_ ?_ hf
  · intro e f g h k
    convert h.add k using 1
    funext x
    simp only [paired, thin, eadd]
    ring
  · intro e c j hj
    rw [Fintype.sum_sum_type] at hj
    let a := fun i => j (.inl i)
    let b := fun i => j (.inr i)
    have hb : used b ≤ ∑ i, b i := by
      apply sum_le_sum
      intro i _
      split <;> omega
    have h := (((coord_monomial a).mul (hp (used b))).scale (1 / 2 * c)).mono
      ((Nat.add_le_add_left hb _).trans hj)
    convert h using 1
    funext x
    simp only [paired, thin_monomial, a, b]
    ring

/-- Average at the two retention probabilities of Section 3 of the surjectivity
argument. At c = 0 this also covers the case of no deletions. -/
def deleted (a M c : ℝ) (f : (Fin m ⊕ Fin n → ℕ) → ℝ) : (Fin m → ℕ) → ℝ :=
  paired (fun x => 1 - c * (Real.sqrt (size x + a) + Real.sqrt (M + a)) ^ 2)
    (fun x => 1 - c * (Real.sqrt (size x + a) - Real.sqrt (M + a)) ^ 2) f

/-- The same degree budget works for the full randomized deletion rule. -/
theorem deleted_low {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (c : ℝ)
    {f : (Fin m ⊕ Fin n → ℕ) → ℝ} (hf : Low coord d f) :
    Low coord d (deleted a M c f) := by
  have ht : Low coord 1 (fun x : Fin m → ℕ => (size x : ℝ) + a) := by
    have h := Low.sum (s := univ) (p := coord (ι := Fin m)) (fun i _ => Low.coord _ i)
    simpa [size, coord] using h.add (Low.const 1 a)
  exact paired_low (retentionLow ht (fun _ => by positivity) (add_nonneg hM ha) c) hf

end
end QuantumQueryProblems.Surjectivity.Lower
