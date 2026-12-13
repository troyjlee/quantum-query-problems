import QuantumQueryProblems.KDistinctness.ApproxDegree.Symmetry

set_option linter.style.header false

/-! # Completion by singletons

With threshold two, even one doubleton in the padding would change the answer.
Fill the remaining positions with distinct fresh labels. Averaging a polynomial
in the counts over relabelings gives a polynomial in the sampled counts, even
when the alphabet has exactly as many labels as there are positions.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {N R n d B : ℕ}

/-- The power sums of the completed list. Each singleton contributes one
to every positive power sum. Counts of zero use no labels. -/
def Matches (N : ℕ) (x : Fin n → ℕ) (m : Fin R → ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∑ a, (m a : ℝ) ^ j =
    (N : ℝ) + ∑ i, ((x i : ℝ) ^ j - x i)

private theorem pack {A : Type} [Fintype A] (v : A → ℕ) (h : size v ≤ R) :
    ∃ m : Fin R → ℕ, (∀ f : ℕ → ℝ, f 0 = 0 → ∑ a, f (m a) = ∑ i, f (v i)) ∧
      ∀ b : ℕ, (∀ a, m a ≤ b) ↔ ∀ i, v i ≤ b := by
  classical
  let S := {i // 0 < v i}
  have hcard : Fintype.card S ≤ Fintype.card (Fin R) := by
    rw [Fintype.card_fin]
    have hi : Fintype.card S ≤ ∑ i : S, v i := by
      simpa using (sum_le_sum (s := univ) (fun i _ => show 1 ≤ v (i : S) from i.property))
    refine hi.trans (le_trans ?_ h)
    unfold size
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < v i) v]
    exact Nat.le_add_right ..
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let m := Function.extend e (fun i : S => v i) (fun _ => 0)
  have he (i : S) : m (e i) = v i := e.injective.extend_apply _ _ i
  have hz (a) (ha : a ∉ Set.range e) : m a = 0 := Function.extend_apply' _ _ a ha
  refine ⟨m, ?_, ?_⟩
  · intro f hf
    have hv : ∑ i : S, f (v i) = ∑ i, f (v i) := by
      apply Fintype.sum_of_injective (fun i : S => i.val) Subtype.val_injective
      · intro i hi
        have hv : v i = 0 := Nat.eq_zero_of_not_pos fun h => hi ⟨⟨i, h⟩, rfl⟩
        rwa [hv]
      · intro i; rfl
    rw [← hv]
    symm
    exact Fintype.sum_of_injective e e.injective _ _ (fun a ha => by rw [hz a ha, hf])
      (fun i => by rw [he])
  · intro b
    constructor
    · intro hm i
      by_cases hi : 0 < v i
      · simpa only [he] using hm (e ⟨i, hi⟩)
      · omega
    · intro hv a
      by_cases ha : a ∈ Set.range e
      · obtain ⟨i, rfl⟩ := ha
        rw [he]; exact hv i
      · rw [hz a ha]; exact Nat.zero_le _

theorem complete_singletons (hR : N ≤ R) {x : Fin n → ℕ} (hx : size x ≤ N) :
    ∃ m : Fin R → ℕ, Matches N x m ∧ size m = N ∧
      ∀ b : ℕ, 1 ≤ b → ((∀ a, m a ≤ b) ↔ ∀ i, x i ≤ b) := by
  let v : Fin n ⊕ Fin (N - size x) → ℕ := Sum.elim x (fun _ => 1)
  have hv : size v = N := by
    change ∑ i, v i = N
    rw [Fintype.sum_sum_type]
    simp only [v, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact Nat.add_sub_of_le hx
  obtain ⟨m, hm, he⟩ := pack v (hv.le.trans hR)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro j hj
    rw [hm (fun x => (x : ℝ) ^ j) (by simp [hj.ne'])]
    simp only [v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_one, one_pow,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_sub_distrib]
    rw [Nat.cast_sub hx, size, Nat.cast_sum]
    ring
  · have h := hm (fun x => (x : ℝ)) (Nat.cast_zero)
    rw [← Nat.cast_sum, ← Nat.cast_sum] at h
    exact (Nat.cast_injective h).trans hv
  · intro b hb
    rw [he]
    simp [v, Sum.forall, hb]

private def orbitTerm (s : Finset (Fin R)) (e : Fin R → ℕ) (m : Fin R → ℕ)
    (σ : Equiv.Perm (Fin R)) : ℝ :=
  ∏ i ∈ s, (m (σ i) : ℝ) ^ e i

/-- Sum over the possible images of one new label. Subtract those already
used, merging its exponent into the exponent of each old label in turn. -/
private theorem orbit_step {s : Finset (Fin R)} {i : Fin R} (hi : i ∉ s)
    (e : Fin R → ℕ) (m : Fin R → ℕ) :
    (sᶜ.card : ℝ) * ∑ σ, orbitTerm (insert i s) e m σ =
      (∑ a, (m a : ℝ) ^ e i) * (∑ σ, orbitTerm s e m σ) -
      ∑ j ∈ s, ∑ σ, orbitTerm s (fun k => e k + if k = j then e i else 0) m σ := by
  let G := fun j (σ : Equiv.Perm (Fin R)) => (m (σ j) : ℝ) ^ e i * orbitTerm s e m σ
  have hf (j) (hj : j ∈ sᶜ) :
      (∑ σ, orbitTerm (insert i s) e m σ) = ∑ σ, G j σ := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    change _ = orbitTerm _ _ _ (σ * Equiv.swap i j)
    simp only [G, orbitTerm, prod_insert hi, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    congr 1
    exact prod_congr rfl fun k hk => by
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi)
        (ne_of_mem_of_not_mem hk (mem_compl.mp hj))]
  have hm (j) (hj : j ∈ s) (σ) : G j σ =
      orbitTerm s (fun k => e k + if k = j then e i else 0) m σ := by
    simp only [G, orbitTerm, pow_add, prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [prod_eq_single_of_mem j hj] <;> simp_all
  rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl hf, sum_comm, mul_sum,
    sum_comm (s := s), ← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  have hu : ∑ j, G j σ = (∑ a, (m a : ℝ) ^ e i) * orbitTerm s e m σ := by
    simp only [G, ← sum_mul, Equiv.sum_comp σ (fun a => (m a : ℝ) ^ e i)]
  rw [← hu, ← sum_compl_add_sum s (fun j => G j σ),
    sum_congr (s₁ := s) rfl (fun j hj => hm j hj σ), add_sub_cancel_right]

private theorem power_low (N n : ℕ) (j : ℕ) :
    ∃ f, Low (coord (ι := Fin n)) j f ∧
      ∀ x (m : Fin R → ℕ), Matches N x m → f x = ∑ a, (m a : ℝ) ^ j := by
  by_cases hj : j = 0
  · subst j
    exact ⟨_, Low.const 0 R, by simp⟩
  have h (i : Fin n) : Low coord j (fun x => (x i : ℝ) ^ j) := by
    clear hj
    induction j with
    | zero => simpa using (Low.const (v := coord (ι := Fin n)) 0 1)
    | succ j ih => simpa only [coord, pow_succ'] using ih.step i
  refine ⟨_, (Low.const j N).add (Low.sum (s := univ)
    (p := fun i x => (x i : ℝ) ^ j - x i)
    (fun i _ => (h i).sub ((Low.coord coord i).mono (by omega)))), ?_⟩
  exact fun x m hx => (hx j (by omega)).symm

private theorem orbit_low (N n : ℕ) (s : Finset (Fin R)) (e : Fin R → ℕ) :
    ∃ f, Low (coord (ι := Fin n)) (∑ i ∈ s, e i) f ∧
      ∀ x (m : Fin R → ℕ), Matches N x m → f x = ∑ σ, orbitTerm s e m σ := by
  induction s using Finset.induction generalizing e with
  | empty =>
    exact ⟨_, Low.const _ (Fintype.card (Equiv.Perm (Fin R))), by simp [orbitTerm]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    obtain ⟨p, hp, ep⟩ := power_low (R := R) N n (e i)
    obtain ⟨g, hg, eg⟩ := ih e
    choose q hq eq using fun j => ih (fun k => e k + if k = j then e i else 0)
    have hc : (sᶜ.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i, mem_compl.mpr hi⟩).ne'
    refine ⟨_, ((hp.mul hg).sub (Low.sum (s := s) (p := q) ?_)).scale (sᶜ.card : ℝ)⁻¹, ?_⟩
    · intro j hj
      exact (hq j).mono (by simp [sum_add_distrib, hj, Nat.add_comm])
    · intro x m hx
      rw [ep x m hx, eg x m hx, sum_congr rfl (fun j _ => eq j x m hx),
        ← orbit_step hi e m, inv_mul_cancel_left₀ hc]

/-- Averaging over label permutations preserves the degree in the sampled counts.
The same f works for every realization of the completed power sums. -/
theorem average_singletons (N n : ℕ) {p : (Fin R → ℕ) → ℝ} (hp : Low coord d p) :
    ∃ f, Low (coord (ι := Fin n)) d f ∧ ∀ x (m : Fin R → ℕ), Matches N x m →
      f x = average (fun σ : Equiv.Perm (Fin R) => p (m ∘ σ)) := by
  suffices ∀ e : Fin R → ℕ, ∃ f, Low (coord (ι := Fin n)) (d + ∑ i, e i) f ∧
      ∀ x (m : Fin R → ℕ), Matches N x m →
        f x = ∑ σ : Equiv.Perm (Fin R), p (m ∘ σ) * orbitTerm univ e m σ by
    obtain ⟨f, hf, ef⟩ := this (fun _ => 0)
    simp only [sum_const_zero, add_zero] at hf
    refine ⟨_, hf.scale (Fintype.card (Equiv.Perm (Fin R)) : ℝ)⁻¹, ?_⟩
    intro x m h
    simp [ef x m h, orbitTerm, average]
  induction hp with
  | const d c =>
    intro e
    obtain ⟨p, hp, ep⟩ := orbit_low N n univ e
    refine ⟨_, (hp.scale c).mono (by omega), ?_⟩
    intro x m h
    rw [ep x m h, mul_sum]
  | add _ _ ih ih' =>
    intro e
    obtain ⟨f, hf, ef⟩ := ih e
    obtain ⟨g, hg, eg⟩ := ih' e
    refine ⟨_, hf.add hg, ?_⟩
    intro x m h
    simp only [add_mul, sum_add_distrib, ef x m h, eg x m h]
  | @step d p i _ ih =>
    intro e
    let u := fun j => e j + if j = i then 1 else 0
    have hu : ∑ j, u j = (∑ j, e j) + 1 := by simp [u, sum_add_distrib]
    obtain ⟨g, hg, eg⟩ := ih u
    refine ⟨g, hg.mono (by omega), ?_⟩
    intro x m h
    rw [eg x m h]
    apply sum_congr rfl
    intro σ _
    have hs : orbitTerm univ u m σ = orbitTerm univ e m σ * coord i (m ∘ σ) := by
      simp only [orbitTerm, u, pow_add, prod_mul_distrib]
      congr 1
      rw [prod_eq_single i] <;> simp_all [coord]
    rw [hs]
    ring

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
