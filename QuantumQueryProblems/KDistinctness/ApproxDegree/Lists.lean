import QuantumQueryProblems.KDistinctness.ApproxDegree.Symmetry
import QuantumQueryProblems.KDistinctness.ApproxDegree.Multiplicity

set_option linter.style.header false

/-! # The threshold test on actual lists

For k ≥ 3, padding the list with labels used once or twice preserves the
target. An exponential tail bound controls the contribution of count
vectors outside the legal simplex.
-/

namespace QuantumQueryProblems.KDistinctness.ApproxDegree.Internal

open Polynomial Finset Real

noncomputable section

variable {n m N R d k : ℕ}

def threshold (k : ℕ) {n : ℕ} (x : Fin n → ℕ) : ℝ := 2 * (∏ i, (allowed k) (x i)) - 1

theorem threshold_abs {n : ℕ} (x : Fin n → ℕ) : |threshold k x| = 1 := by
  simp only [threshold, allowed, prod_boole]; split <;> norm_num

theorem iid_threshold {E : NL} (hm : E 1 = 1) (n : ℕ) :
    iid E n (threshold k) = 2 * (E (allowed k)) ^ n - 1 := by
  unfold threshold
  rw [esub, escale, iid_prod E (fun _ : Fin n => (allowed k))]
  simp [show (fun _ : Fin n → ℕ => (1 : ℝ)) = 1 by rfl, iid_one hm]

theorem threshold_approx {n d B : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f)
    (ha : ∀ x, size x ≤ n → |f x - threshold k x| ≤ 1 / 3)
    (hd : d * B ≤ n) (hB : 0 < B) {t : ℝ} (ht : 0 < t) (hr : 4 ≤ t * B)
    (hn : 100 ≤ t * n) {E : NL} (hp : Positive E) (hm : E 1 = 1)
    (he : E (fun x => exp (t * x)) ≤ exp (t / 4)) :
    |iid E n f - (2 * (E (allowed k)) ^ n - 1)| ≤ 1 / 2 := by
  have hsmall (x : Fin n → ℕ) (hx : size x ≤ d * B) : |f x| ≤ 2 := by
    have h := abs_add_le (f x - threshold k x) (threshold k x)
    rw [sub_add_cancel, threshold_abs] at h
    linarith [ha x (hx.trans hd)]
  have point (x : Fin n → ℕ) : |f x - threshold k x| ≤
      1 / 3 + (3 * exp (-(t * n) / 2)) * exp (t * size x) := by
    by_cases h : size x ≤ n
    · exact (ha x h).trans (le_add_of_nonneg_right (by positivity))
    have hh := extrapolate hB (t := t / 2) (by positivity)
      (by linarith [Real.add_one_le_exp (t / 2 * B)]) x hf (by norm_num) hsmall
    have hs : (n : ℝ) ≤ size x := by exact_mod_cast (le_of_not_ge h)
    have h₁ : exp (t / 2 * size x) ≤ exp (-(t * n) / 2) * exp (t * size x) := by
      rw [← exp_add, exp_le_exp]; nlinarith
    have h₂ : 1 ≤ exp (t / 2 * size x) := one_le_exp (by positivity)
    linarith [abs_sub (f x) (threshold k x), threshold_abs (k := k) x]
  rw [← iid_threshold hm, ← map_sub]
  apply ((iid_pos hp n).abs (f := f - threshold k) point).trans
  rw [eadd, econst, iid_one hm, escale, iid_exp E]
  have h₁ : (E fun x => exp (t * x)) ^ n ≤ exp (t / 4) ^ n :=
    pow_le_pow_left₀ (hp _ fun _ => (exp_pos _).le) he n
  have h₂ : exp (-(t * n) / 2) * exp (t / 4) ^ n ≤ 1 / 20 := by
    rw [← exp_nat_mul, ← exp_add]
    apply exp_small
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ (exp_pos (-(t * n) / 2)).le]

/-- Finite lower bound. The slot is sampled independently n times.
Only the legal simplex is tested against the threshold k. -/
theorem threshold_lower {n d B : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : Low coord d f)
    (ha : ∀ x, size x ≤ n → |f x - threshold k x| ≤ 1 / 3)
    (hd : d * B ≤ n) (hB : 0 < B) (hd' : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (hr : 4 ≤ t * B) (hn : 100 ≤ t * n) {E : ℝ → NL}
    (hpoly : Moments E) (hp : ∀ z ∈ Set.Icc (0 : ℝ) 1, Positive (E z))
    (hm : ∀ z, E z 1 = 1) (he : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      E z (fun x => exp (t * x)) ≤ exp (t / 4)) (hzero : E 0 (allowed k) = 1)
    {z : ℝ} (hz : 0 < z) (hs : z ≤ 1 / 2) (hsmall : 20 ≤ (1 - E z (allowed k)) * n) :
    1 ≤ 16 * (d : ℝ) ^ 2 * z := by
  obtain ⟨p, hp', heval⟩ := iid_poly hpoly hf
  have hb (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) := threshold_approx hf ha hd hB ht hr hn
    (hp w hw) (hm w) (he w hw)
  have hclean (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) : E w (allowed k) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp w hw _ (by intro x; unfold allowed; split <;> norm_num),
      ((hp w hw).mono (g := 1) (by intro x; simp [allowed]; split <;> norm_num)).trans (hm w).le⟩
  apply endpoint hd' hp' _ hz hs
  · have h₁ := (abs_le.mp (hb 0 (by constructor <;> norm_num))).1
    rw [hzero, one_pow] at h₁
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.le, by linarith⟩
    have h₂ := (abs_le.mp (hb z hz')).2
    have h₃ : (E z (allowed k)) ^ n ≤ 1 / 20 := by
      apply (pow_le_pow_left₀ (hclean z hz').1
        (show E z (allowed k) ≤ exp (E z (allowed k) - 1) by
          linarith [add_one_le_exp (E z (allowed k) - 1)]) n).trans
      rw [← exp_nat_mul]
      apply exp_small
      linarith
    rw [heval, heval]
    linarith
  · intro w hw
    obtain ⟨hl, hu⟩ := hclean w hw
    rw [heval, abs_le]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hb w hw)
    constructor <;> linarith [pow_nonneg hl n, pow_le_one₀ hl hu (n := n)]

variable {I A : Type} [Fintype I] [DecidableEq A]

def signK (k : ℕ) (x : I → A) : ℝ := by
  classical
  exact if ∀ a, freq x a < k then 1 else -1

theorem signK_eq (x : Fin N → Fin R) :
    signK k x = if ∀ a, #{i | x i = a} < k then 1 else -1 := by
  have hh : (∀ a, freq x a < k) ↔ (∀ a, #{i | x i = a} < k) := by
    simp only [freq, bit, sum_boole]
    norm_cast
  unfold signK
  split_ifs <;> tauto

theorem signK_comp (x : I → A) (σ : Equiv.Perm I) : signK k (x ∘ σ) = signK k x := by
  have he : freq (x ∘ σ) = freq x := funext (freq_comp x σ)
  unfold signK
  split_ifs with h h' h' <;> try rfl
  · exact (h' fun a => (congrFun he a).symm.trans_lt (h a)).elim
  · exact (h fun a => (congrFun he a).trans_lt (h' a)).elim

variable [Fintype A]

theorem average_labels_on {N d : ℕ} [Nonempty A] {p : (Fin N → A) → ℝ}
    (hp : Low ind d p) (S : (A → ℝ) → Prop) {ε : ℝ}
    (ha : ∀ y, S (freq y) → |p y - signK k y| ≤ ε) :
    ∃ f, Low coord d f ∧ ∀ m : A → ℕ, size m = N → S (fun i => m i) →
      |f m - (if ∀ a, (m a : ℝ) < k then 1 else -1)| ≤ ε := by
  classical
  have hr (m : A → ℕ) : ∃ y : Fin N → A, size m = N → ∀ a, freq y a = m a := by
    by_cases h : size m = N
    · obtain ⟨y, hy⟩ := realize_counts m h
      exact ⟨y, fun _ => hy⟩
    exact ⟨Classical.arbitrary _, fun he => (h he).elim⟩
  choose y hy using hr
  obtain ⟨f, hf, ef⟩ := avg_low ind coord (fun m => size m = N) y
    (fun m σ => y m ∘ σ)
    (fun a => ⟨_, Low.coord _ a, fun m h => (hy m h a).symm⟩)
    (fun ia => Or.inr ⟨ia.1, ia.2, 0, fun m σ => by simp [ind]⟩) hp
  refine ⟨f, hf, ?_⟩
  intro m h hs
  rw [ef m h]
  apply average_error
  intro σ
  have he : freq (y m ∘ σ) = fun i => (m i : ℝ) :=
    funext fun i => (freq_comp _ _ i).trans (hy m h i)
  simpa only [signK, he] using ha (y m ∘ σ) (by rwa [he])

theorem average_labels {N d : ℕ} [Nonempty A] {p : (Fin N → A) → ℝ}
    (hp : Low ind d p) (ha : ∀ y, |p y - signK k y| ≤ 1 / 3) :
    ∃ f, Low coord d f ∧ ∀ m : A → ℕ, size m = N →
      |f m - (if ∀ a, (m a : ℝ) < k then 1 else -1)| ≤ 1 / 3 :=
  let ⟨f, hf, h⟩ := average_labels_on hp (fun _ => True) (fun y _ => ha y)
  ⟨f, hf, fun m hm => h m hm trivial⟩

theorem pad_sign (hk : 3 ≤ k) (x : Fin n → ℕ) (σ : Equiv.Perm (Fin m)) :
    (if ∀ a, (pad x σ a : ℝ) < k then (1 : ℝ) else -1) = threshold k x := by
  have hh : (∀ a, (pad x σ a : ℝ) < k) ↔ ∀ i, x i < k := by
    constructor
    · intro h i
      have hi : (x i : ℝ) < k := h (.inl i)
      exact_mod_cast hi
    · rintro h (i|j)
      · change (x i : ℝ) < k
        exact_mod_cast h i
      · have hh : (3 : ℝ) ≤ k := by exact_mod_cast hk
        simp only [pad, Sum.elim_inr]; split <;> push_cast <;> linarith
  simp only [threshold, allowed, prod_boole, mem_univ, forall_true_left, hh]
  split <;> norm_num

theorem average_slots (hk : 3 ≤ k) (hn : n ≤ m) [Nonempty (Fin n ⊕ Fin m)]
    {p : (Fin (n + m) → Fin n ⊕ Fin m) → ℝ} (hp : Low ind d p)
    (ha : ∀ y, |p y - signK k y| ≤ 1 / 3) :
    ∃ f, Low coord d f ∧ ∀ x : Fin n → ℕ, size x ≤ n → |f x - threshold k x| ≤ 1 / 3 := by
  obtain ⟨g, hg, eg⟩ := average_labels hp ha
  obtain ⟨f, hf, ef⟩ := avg_low coord coord (fun x : Fin n → ℕ => size x ≤ n)
    padBit pad (pad_freq hn) (by
      rintro (i|j)
      · exact Or.inl ⟨_, Low.coord _ i, fun _ _ => rfl⟩
      · refine Or.inr ⟨j, true, 1, ?_⟩
        intro x σ
        simp only [coord, pad, Sum.elim_inr, bit]
        split <;> norm_num) hg
  refine ⟨f, hf, ?_⟩
  intro x hx
  rw [ef x hx]
  apply average_error
  intro σ
  rw [← pad_sign hk x σ]
  exact eg _ (pad_size x σ hn hx)

theorem reduce_k (hk : 3 ≤ k) (hn : n ≤ m) (hpos : 0 < n) (hR : n + m ≤ R)
    {p : (Fin (n + m) → Fin R) → ℝ} (hp : Low ind d p) (ha : ∀ x, |p x - signK k x| ≤ 1 / 3) :
    ∃ f, Low coord d f ∧ ∀ x : Fin n → ℕ, size x ≤ n →
      |f x - threshold k x| ≤ 1 / 3 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, hpos⟩⟩
  let e : Fin n ⊕ Fin m ↪ Fin R :=
    finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb hR)
  have hid (a b) : bit (e a) (e b) = bit a b := by simp [bit]
  have he (y : Fin (n + m) → Fin n ⊕ Fin m) : signK k (e ∘ y) = signK k y := by
    have hh : (∀ a, freq (e ∘ y) a < k) ↔ (∀ b, freq y b < k) := by
      constructor
      · intro h b; simpa [freq, hid] using h (e b)
      · intro h a
        by_cases ha' : ∃ b, e b = a
        · obtain ⟨b, rfl⟩ := ha'
          simpa [freq, hid] using h b
        · push Not at ha'
          simp [freq, bit, ha']; omega
    unfold signK; split_ifs <;> tauto
  refine average_slots hk hn (hp.comp (fun y => e ∘ y) ?_) ?_
  · rintro ⟨i, a⟩
    by_cases ha' : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := ha'
      simp only [ind, Function.comp_apply, hid]
      exact Low.coord (ind (I := Fin (n + m)) (A := Fin n ⊕ Fin m)) (i, b)
    · push Not at ha'
      simpa [ind, bit, ha'] using
        (Low.const (v := ind (I := Fin (n + m)) (A := Fin n ⊕ Fin m)) 1 0)
  · intro y
    rw [← he y]
    exact ha _

end
end QuantumQueryProblems.KDistinctness.ApproxDegree.Internal
