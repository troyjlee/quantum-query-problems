import QuantumQueryProblems.KDistinctness.ApproxDegree.Degree
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum

set_option linter.style.header false

/-! # From polynomials in indicators to polynomials in multiplicities

Averaging over permutations of positions expresses a monomial in terms
of the counts. A second average handles the spare labels which fill the
list to its prescribed length.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {I A K U V : Type} [DecidableEq I] [Fintype I] [DecidableEq A]

def bit (a b : A) : ℝ := if a = b then 1 else 0
def hits (q : List (I × A)) (y : I → A) (σ : Equiv.Perm I) : ℝ :=
  if ∀ p ∈ q, y (σ p.1) = p.2 then 1 else 0

omit [DecidableEq I] [Fintype I] in
theorem hits_cons (q : List (I × A)) (i : I) (a : A) (y : I → A) (σ : Equiv.Perm I) :
    hits ((i, a)::q) y σ = bit (y (σ i)) a * hits q y σ := by
  simp only [hits, bit, List.forall_mem_cons]
  split_ifs <;> simp_all
  grind

def seen (q : List (I × A)) := (q.map Prod.fst).toFinset
def readAt (q : List (I × A)) (i : I) (a : A) : ℝ :=
  if (i, a) ∈ q then 1 else 0
def freq (y : I → A) (a : A) : ℝ := ∑ i, bit (y i) a

omit [Fintype I] in
theorem hits_seen {q : List (I × A)} {i : I} (hi : i ∈ seen q) (a : A)
    (y : I → A) (σ : Equiv.Perm I) :
    bit (y (σ i)) a * hits q y σ = readAt q i a * hits q y σ := by
  simp only [hits]
  split
  next h =>
    have iff : y (σ i) = a ↔ (i, a) ∈ q := by
      constructor
      · intro he
        obtain ⟨⟨j, b⟩, hj, hji⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        change j = i at hji
        subst j
        have hb : y (σ i) = b := h _ hj
        rwa [← he, hb]
      · exact fun h' => h _ h'
    simp [bit, readAt, iff]
  next => simp

theorem hits_fresh {q : List (I × A)} {i : I} (hi : i ∉ seen q) (a : A)
    (y : I → A) :
    ((seen q)ᶜ.card : ℝ) * (∑ σ, hits ((i, a)::q) y σ) =
      (freq y a - ∑ j ∈ seen q, readAt q j a) * ∑ σ, hits q y σ := by
  let G := fun j (σ : Equiv.Perm I) => bit (y (σ j)) a * hits q y σ
  have h (j) (hj : j ∈ (seen q)ᶜ) : (∑ σ, hits ((i, a)::q) y σ) = ∑ σ, G j σ := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    change _ = hits _ y (σ * Equiv.swap i j)
    have he : hits q y (σ * Equiv.swap i j) = hits q y σ := by
      unfold hits
      have e (p : I × A) (hp : p ∈ q) : (σ * Equiv.swap i j) p.1 = σ p.1 := by
        have hs : p.1 ∈ seen q := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (ne_of_mem_of_not_mem hs hi) (ne_of_mem_of_not_mem hs (mem_compl.mp hj))]
      simp_rw [show (∀ p ∈ q, y ((σ * Equiv.swap i j) p.1) = p.2) ↔
          (∀ p ∈ q, y (σ p.1) = p.2) from
        ⟨fun h p hp => (by rw [← e p hp]; exact h p hp),
          fun h p hp => (by rw [e p hp]; exact h p hp)⟩]
    rw [hits_cons, he, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [← nsmul_eq_mul, ← sum_const]
  rw [sum_congr rfl h, sum_comm, mul_sum]
  apply sum_congr rfl
  intro σ _
  have h₁ : ∑ j, G j σ = freq y a * hits q y σ := by
    unfold G freq
    rw [← sum_mul, Equiv.sum_comp σ (fun j => bit (y j) a)]
  have h₂ : ∑ j ∈ seen q, G j σ = (∑ j ∈ seen q, readAt q j a) * hits q y σ := by
    rw [sum_mul]; exact sum_congr rfl fun j hj => hits_seen hj a y σ
  rw [sub_mul, ← h₁, ← h₂, ← sum_compl_add_sum (seen q) (fun j => G j σ), add_sub_cancel_right]

theorem hits_low (v : K → U → ℝ) (s : U → Prop) (y : U → I → A)
    (h : ∀ a, ∃ f, Low v 1 f ∧ ∀ x, s x → f x = freq (y x) a) (q : List (I × A)) :
    ∃ f, Low v q.length f ∧ ∀ x, s x → f x = ∑ σ, hits q (y x) σ := by
  induction q with
  | nil =>
    refine ⟨_, Low.const _ (Fintype.card (Equiv.Perm I)), ?_⟩
    simp [hits]
  | cons ia q ih =>
    obtain ⟨i, a⟩ := ia
    obtain ⟨g, hg, eg⟩ := ih
    by_cases hi : i ∈ seen q
    · refine ⟨_, ((hg.scale (readAt q i a)).mono (by simp)), ?_⟩
      intro x hx
      simp only [eg x hx, hits_cons, hits_seen hi, mul_sum]
    obtain ⟨f, hf, ef⟩ := h a
    let c := ((seen q)ᶜ.card : ℝ)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, mem_compl.mpr hi⟩).ne'
    refine ⟨_, ((((hf.sub (.const 1 (∑ j ∈ seen q, readAt q j a))).mul hg).scale
      c⁻¹).mono (by simp; omega)), ?_⟩
    intro x hx
    rw [ef x hx, eg x hx, ← hits_fresh hi, inv_mul_cancel_left₀ hc]

def average {J : Type} [Fintype J] (f : J → ℝ) := (Fintype.card J : ℝ)⁻¹ * ∑ j, f j

theorem average_error {J : Type} [Fintype J] [Nonempty J] {f : J → ℝ} {a : ℝ}
    (h : ∀ j, |f j - a| ≤ 1 / 3) : |average f - a| ≤ 1 / 3 := by
  have hc : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : average f - a = (Fintype.card J : ℝ)⁻¹ * ∑ j, (f j - a) := by
    rw [average, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hc.ne']
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun j _ => h j)).trans (by simp))

theorem avg_low {J : Type} (u : J → V → ℝ) (v : K → U → ℝ) (s : U → Prop)
    (y : U → I → A) (r : U → Equiv.Perm I → V)
    (h : ∀ a, ∃ f, Low v 1 f ∧ ∀ x, s x → f x = freq (y x) a)
    (hr : ∀ j, (∃ g, Low v 1 g ∧ ∀ x σ, u j (r x σ) = g x) ∨
        ∃ i a c, ∀ x σ, u j (r x σ) = c + bit (y x (σ i)) a)
    {d : ℕ} {p : V → ℝ} (hp : Low u d p) :
    ∃ f, Low v d f ∧ ∀ x, s x → f x = average (fun σ => p (r x σ)) := by
  suffices ∀ q : List (I × A), ∃ f, Low v (d + q.length) f ∧
      ∀ x, s x → f x = ∑ σ, p (r x σ) * hits q (y x) σ by
    obtain ⟨f, hf, ef⟩ := this []
    refine ⟨_, hf.scale (Fintype.card (Equiv.Perm I) : ℝ)⁻¹, ?_⟩
    intro x hx
    simp [ef x hx, average, hits]
  induction hp with
  | const d c =>
    intro q
    obtain ⟨f, hf, ef⟩ := hits_low v s y h q
    refine ⟨_, (hf.scale c).mono (by omega), ?_⟩
    intro x hx
    simp only [ef x hx, mul_sum]
  | add _ _ ih ih' =>
    intro q
    obtain ⟨f, hf, ef⟩ := ih q
    obtain ⟨g, hg, eg⟩ := ih' q
    refine ⟨_, hf.add hg, ?_⟩
    intro x hx
    simp only [ef x hx, eg x hx, add_mul, sum_add_distrib]
  | @step d p j _ ih =>
    intro q
    obtain ⟨f, hf, ef⟩ := ih q
    rcases hr j with ⟨g, hg, eg⟩ | ⟨i, a, c, hj⟩
    · refine ⟨_, (hg.mul hf).mono (by omega), ?_⟩
      intro x hx
      simp only [ef x hx, eg, mul_sum, mul_assoc]
    obtain ⟨g, hg, eg⟩ := ih ((i, a)::q)
    refine ⟨_, ((hf.scale c).mono (by omega)).add (hg.mono (by simp; omega)), ?_⟩
    intro x hx
    simp only [ef x hx, eg x hx, hj, hits_cons, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    ring

def ind (p : I × A) (x : I → A) : ℝ := bit (x p.1) p.2

theorem mv_low {J : Type} (v : J → V → ℝ) (p : MvPolynomial J ℝ) :
    Low v p.totalDegree (fun x => MvPolynomial.eval (fun j => v j x) p) := by
  classical
  simp only [MvPolynomial.eval_eq]
  refine Low.sum (p := fun m x => p.coeff m *
    ∏ j ∈ m.support, v j x ^ m j) ?_
  intro m hm
  suffices ∀ s : Finset J, Low v (∑ j ∈ s, m j) (fun x => ∏ j ∈ s, v j x ^ m j) from
    ((this _).scale _).mono (MvPolynomial.le_totalDegree hm)
  intro s
  induction s using Finset.induction with
  | empty => simp only [sum_empty, prod_empty]; exact .const ..
  | @insert j s hj ih =>
    have hp : ∀ k : ℕ, Low v k (fun x => v j x ^ k) := by
      intro k
      induction k with
      | zero => simpa using (Low.const (v := v) 0 1)
      | succ k ih' => simp only [pow_succ']; exact ih'.step j
    simp only [sum_insert hj, prod_insert hj]
    exact (hp _).mul ih

omit [DecidableEq I] in
theorem freq_comp (x : I → A) (σ : Equiv.Perm I) (a : A) :
    freq (x ∘ σ) a = freq x a := Equiv.sum_comp σ (fun i => bit (x i) a)

variable [Fintype A]

theorem realize_counts {N : ℕ} (m : A → ℕ) (hm : size m = N) :
    ∃ y : Fin N → A, ∀ a, freq y a = m a := by
  let e : Fin N ≃ (Σ a, Fin (m a)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, ← hm, size])
  refine ⟨fun i => (e i).1, ?_⟩
  intro a
  unfold freq
  rw [Equiv.sum_comp e (fun t => bit t.1 a), Fintype.sum_sigma]
  rw [sum_eq_single a]
  · simp [bit]
  · intro b _ h; simp [bit, h]
  · simp

def padBit {n m : ℕ} (x : Fin n → ℕ) (j : Fin m) : Bool := decide (j.val < n - size x)
def pad {n m : ℕ} (x : Fin n → ℕ) (σ : Equiv.Perm (Fin m)) : Fin n ⊕ Fin m → ℕ :=
  Sum.elim x (fun j => 1 + if padBit x (σ j) then 1 else 0)

variable {n m N R d : ℕ}

theorem pad_count (x : Fin n → ℕ) (hn : n ≤ m) :
    ∑ j : Fin m, (if padBit x j then 1 else 0 : ℕ) = n - size x := by
  simp only [padBit, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < n - size x then (1 : ℕ) else 0),
    ← sum_filter, show (range m).filter (fun j => j < n - size x) = range (n - size x) by
      ext; simp; omega]
  simp

theorem pad_size (x : Fin n → ℕ) (σ : Equiv.Perm (Fin m)) (hn : n ≤ m)
    (hx : size x ≤ n) : size (pad x σ) = n + m := by
  simp only [size, pad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sum_add_distrib, sum_const, card_fin, smul_eq_mul, mul_one]
  rw [Equiv.sum_comp σ (fun j => if padBit x j then 1 else 0), pad_count x hn]
  unfold size at *
  omega

theorem pad_freq (hn : n ≤ m) (a : Bool) :
    ∃ f, Low (coord (ι := Fin n)) 1 f ∧ ∀ x, size x ≤ n →
      f x = freq (padBit x : Fin m → Bool) a := by
  have hs : Low coord 1 (fun x : Fin n → ℕ => (size x : ℝ)) := by
    simp only [size, Nat.cast_sum]
    exact Low.sum (p := coord) fun i _ => Low.coord _ i
  have hh (x : Fin n → ℕ) (hx : size x ≤ n) :
      (n : ℝ) - size x = freq (padBit x : Fin m → Bool) true := by
    rw [← Nat.cast_sub hx, ← pad_count x hn]
    simp [freq, bit]
  cases a with
  | true => exact ⟨_, (Low.const _ _).sub hs, hh⟩
  | false =>
    refine ⟨_, (Low.const 1 (m : ℝ)).sub ((Low.const 1 (n : ℝ)).sub hs), ?_⟩
    intro x hx
    rw [hh x hx, sub_eq_iff_eq_add]
    unfold freq
    rw [← sum_add_distrib]
    have h1 (i : Fin m) : bit (padBit x i) false + bit (padBit x i) true = 1 := by
      cases padBit x i <;> simp [bit]
    simp [h1]

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
