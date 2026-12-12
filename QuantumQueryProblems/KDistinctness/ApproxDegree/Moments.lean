import QuantumQueryProblems.KDistinctness.ApproxDegree.Degree

set_option linter.style.header false

/-! # Independent multiplicities and polynomial moments

We represent a finite law by its action on real test functions. If the
j-th moment of a single count has degree at most j in the parameter,
independent sampling preserves the total degree of any test.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

abbrev Law (α : Type) := (α → ℝ) →ₗ[ℝ] ℝ
abbrev NL := Law ℕ

variable {α : Type}

theorem eadd (E : Law α) (f g : α → ℝ) :
    E (fun x => f x + g x) = E f + E g := map_add E f g
theorem esub (E : Law α) (f g : α → ℝ) :
    E (fun x => f x - g x) = E f - E g := map_sub E f g
theorem escale (E : Law α) (r : ℝ) (f : α → ℝ) :
    E (fun x => r * f x) = r * E f := E.map_smul r f
theorem econst (E : Law α) (r : ℝ) :
    E (fun _ => r) = r * E 1 := by simpa using escale E r 1
theorem esum {ι : Type} (E : Law α) (s : Finset ι) (f : ι → α → ℝ) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  rw [← map_sum]; congr 1; ext; simp

def Positive (E : Law α) := ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ E f

theorem Positive.mono {E : Law α} (h : Positive E) {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x) :
    E f ≤ E g := by
  have := h (fun x => g x - f x) (fun x => sub_nonneg.mpr (hfg x))
  rwa [esub, sub_nonneg] at this

theorem Positive.abs {E : Law α} (h : Positive E) {f g : α → ℝ} (hfg : ∀ x, |f x| ≤ g x) :
    |E f| ≤ E g := by
  rw [abs_le]
  refine ⟨?_, h.mono fun x => (le_abs_self _).trans (hfg x)⟩
  rw [neg_le, ← map_neg]
  exact h.mono fun x => (neg_le_abs _).trans (hfg x)

def Poly (d : ℕ) (f : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ z, p.eval z = f z

namespace Poly
variable {d e : ℕ} {f g : ℝ → ℝ}
theorem const (d : ℕ) (c : ℝ) : Poly d (fun _ => c) := ⟨C c, by simp, by simp⟩
theorem id : Poly 1 (fun z => z) := ⟨X, by simp, by simp⟩
theorem mono (hf : Poly d f) (h : d ≤ e) : Poly e f := by
  obtain ⟨p, hp, r⟩ := hf
  exact ⟨p, hp.trans h, r⟩
theorem add (hf : Poly d f) (hg : Poly d g) : Poly d (fun z => f z + g z) := by
  obtain ⟨p, hp, r⟩ := hf
  obtain ⟨q, hq, s⟩ := hg
  exact ⟨p + q, (natDegree_add_le ..).trans (max_le hp hq), by simp [r, s]⟩
theorem mul (hf : Poly d f) (hg : Poly e g) : Poly (d + e) (fun z => f z * g z) := by
  obtain ⟨p, hp, r⟩ := hf
  obtain ⟨q, hq, s⟩ := hg
  exact ⟨p * q, (natDegree_mul_le ..).trans (Nat.add_le_add hp hq), by simp [r, s]⟩
theorem scale (hf : Poly d f) (c : ℝ) : Poly d (fun z => c * f z) := by
  simpa using (const 0 c).mul hf
theorem sub (hf : Poly d f) (hg : Poly d g) : Poly d (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))
theorem sum {ι : Type} (s : Finset ι) (p : ι → ℝ → ℝ) (h : ∀ i ∈ s, Poly d (p i)) :
    Poly d (fun z => ∑ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const d 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end Poly

def Moments (E : ℝ → NL) := ∀ j : ℕ, Poly j (fun z => E z (fun x => (x : ℝ) ^ j))

def iid (E : NL) : (n : ℕ) → Law (Fin n → ℕ)
  | 0 => LinearMap.proj (fun _ => 0)
  | n + 1 =>
    { toFun := fun f => E fun x => iid E n fun y => f (Fin.cons x y)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, eadd]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, escale] }

theorem iid_pos {E : NL} (h : Positive E) (n : ℕ) : Positive (iid E n) := by
  induction n with
  | zero => intro f hf; exact hf _
  | succ n ih =>
    intro f hf
    exact h _ (fun _ => ih _ (fun _ => hf _))

theorem iid_prod (E : NL) {n : ℕ} (f : Fin n → ℕ → ℝ) :
    iid E n (fun x => ∏ i, f i (x i)) = ∏ i, E (f i) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    simp only [iid, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, escale, ih (fun i => f i.succ)]
    simp_rw [mul_comm _ (∏ i : Fin n, E (f i.succ)), escale]

theorem iid_one {E : NL} (h : E 1 = 1) (n : ℕ) : iid E n 1 = 1 := by
  simpa [h, show (fun _ : Fin n → ℕ => (1 : ℝ)) = 1 by rfl] using
    iid_prod E (fun _ : Fin n => (1 : ℕ → ℝ))

theorem iid_poly_aux {E : ℝ → NL} (h : Moments E)
    {n d : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f) (j : Fin n → ℕ) :
    Poly (d + ∑ i, j i) (fun z => iid (E z) n (fun x => f x * ∏ i, (x i : ℝ) ^ j i)) := by
  induction hf generalizing j with
  | const d c =>
    choose p hp he using h
    refine ⟨C c * ∏ i, p (j i), ?_, ?_⟩
    · refine (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans ?_)
      exact (sum_le_sum fun i _ => hp (j i)).trans (Nat.le_add_left ..)
    · intro z
      dsimp only
      rw [eval_mul, eval_C, eval_prod, escale, iid_prod (E z) (fun i x => (x : ℝ) ^ j i)]
      simp_rw [he]
  | add _ _ ih ih' =>
    simp only [add_mul, eadd]
    exact (ih j).add (ih' j)
  | @step d f i _ ih =>
    let k := fun t : Fin n => j t + if t = i then 1 else 0
    have hk : ∑ t, k t = (∑ t, j t) + 1 := by simp [k, sum_add_distrib]
    have hh (x : Fin n → ℕ) : ∏ t, (x t : ℝ) ^ k t =
        (∏ t, (x t : ℝ) ^ j t) * coord i x := by
      simp only [k, pow_add, prod_mul_distrib]
      congr 1
      rw [prod_eq_single i] <;> simp_all [coord]
    have H := ih k
    rw [hk, show d + ((∑ t, j t) + 1) = d + 1+∑ t, j t by omega] at H
    simp_rw [hh] at H
    convert H using 1
    ext z
    congr 1
    ext x
    ring

theorem iid_poly {E : ℝ → NL} (h : Moments E)
    {n d : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f) :
    Poly d (fun z => iid (E z) n f) := by
  simpa using iid_poly_aux h hf (fun _ => 0)

theorem iid_exp (E : NL) (n : ℕ) (t : ℝ) :
    iid E n (fun x => exp (t * size x)) = (E fun a => exp (t * a)) ^ n := by
  simp only [size, Nat.cast_sum, mul_sum, exp_sum]
  rw [iid_prod E (fun _ : Fin n => fun a => exp (t * a))]
  simp

theorem exp_small {r : ℝ} (h : r ≤ -20) : exp r ≤ 1 / 20 := by
  rw [← neg_neg r, exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (-r)])

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
