import QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts.VarianceProbability

set_option linter.style.header false

/-!
# Capped enumeration of two public Bernoulli samples

At mask rate one the signed mask complement is the inequality matrix
for recovering all marked labels in a set. The promise is imposed only
on samples whose two realized sizes are within their caps.
-/

namespace QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts

noncomputable section

namespace Variance

open Finset FiveEighths QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mask_ineq (S : Finset V) (x y : V → Bool) :
    1 - Signed.mask 1 S x y =
      if S ∩ marked x = S ∩ marked y then (0 : ℝ) else 1 := by
  unfold Signed.mask
  split
  next h =>
    have eq (i : V) (hi : i ∈ S) : x i = y i := by
      have he : i ∈ S ∩ marked x ↔ i ∈ S ∩ marked y := by rw [h]
      simpa [marked,hi] using he
    rw [prod_eq_one fun i hi => ite_eq_left (eq i hi)]
    norm_num
  next h =>
    have hs : ∃ i ∈ S, x i ≠ y i := by
      by_contra! hh
      apply h
      ext i
      by_cases hi : i ∈ S
      · simp [marked,hi,hh i hi]
      · simp [hi]
    obtain ⟨i,hi,he⟩ := hs
    rw [prod_eq_zero hi (by simp [he]),sub_zero]

theorem enumeration_dual (S : Finset V) {a r : ℝ} (ha : (S.card : ℝ) ≤ a) (hr : 0 ≤ r) :
    HasDualOn (fun x : {x : V → Bool // ((S ∩ marked x).card : ℝ) ≤ r} => x.1)
      (fun x => S ∩ marked x.1) (2 * Real.sqrt (a * r)) := by
  let X := {x : V → Bool // ((S ∩ marked x).card : ℝ) ≤ r}
  let read := fun x : X => x.1
  have row (x : X) : ((markedIn S (read x)).card : ℝ) ≤ r := by
    rw [markedIn_eq]
    exact x.2
  obtain ⟨K,_,u,v,hf,hu,hv⟩ :=
    Signed.complement_factor zero_lt_one le_rfl S read read hr row row
  refine HasDualOn.mono (c := 2 * 1 * Real.sqrt (S.card * r))
    ⟨K,inferInstance,⟨u,v,fun x y => ?_⟩,hu,hv⟩ ?_
  · exact (hf x y).trans (mask_ineq S _ _)
  · rw [mul_one]
    gcongr

def enumerateBudget (a r : ℝ) := ⌊8192 * (1 + 2 * Real.sqrt (a * r))⌋₊

theorem enumerate (S : Finset V) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ∃ P : (V → Bool) → Finset V → ℝ,
      Realizes (id : (V → Bool) → V → Bool) (enumerateBudget a r) P ∧
      ∀ x, (S.card : ℝ) ≤ a → ((S ∩ marked x).card : ℝ) ≤ r →
        1 - 1 / 16 ≤ P x (S ∩ marked x) := by
  classical
  let T := if (S.card : ℝ) ≤ a then S else ∅
  have ht : (T.card : ℝ) ≤ a := by unfold T; split <;> simp_all
  obtain ⟨W,_,_,alg,h⟩ := exists_alg_of_hasDualOn (enumeration_dual T ht hr) (by positivity)
  refine ⟨fun x o => alg.prob x _ o, ⟨W,inferInstance,inferInstance,alg,fun _ _ => rfl⟩,?_⟩
  intro x hx hs
  have he : T = S := ite_eq_left hx
  have h' := h ⟨x,by simpa [he] using hs⟩
  simpa only [he,enumerateBudget] using h'

abbrev Coins (V : Type) := (V → Bool) × (V → Bool)
abbrev Record (V : Type) := Coins V × Finset V

def pick (A : Finset V) (w : V → Bool) := A.filter fun i => w i = true

def selected (A : Finset V) (w : Coins V) := pick A w.1 ∪ pick A w.2

def samplingBudget (a r ρ : ℝ) := enumerateBudget (256 * ρ * a) (256 * ρ * r)

theorem public_coins {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    Realizes (id : (V → Bool) → V → Bool) 0 (fun _ i => p i) := by
  refine ⟨(Σ _ : Ω, Unit), inferInstance, inferInstance,
    mixAlg p hn hs (fun i => constAlg V Bool i), ?_⟩
  intro x o
  rw [mixAlg_prob]
  simp [constAlg,QAlg.prob,mul_ite,eq_comm]

theorem sample_two (A : Finset V) {a r ρ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ Q : Coins V → (V → Bool) → Finset V → ℝ,
      (∀ w, Realizes (id : (V → Bool) → V → Bool) (samplingBudget a r ρ) (Q w)) ∧
      Realizes (id : (V → Bool) → V → Bool) (samplingBudget a r ρ)
        (fun x o => twice (law ρ) o.1 * Q o.1 x o.2 : (V → Bool) → Record V → ℝ) ∧
      ∀ w x, ((selected A w).card : ℝ) ≤ 256 * ρ * a →
        ((selected A w ∩ marked x).card : ℝ) ≤ 256 * ρ * r →
        1 - 1 / 16 ≤ Q w x (selected A w ∩ marked x) := by
  choose Q hq hgood using fun w : Coins V =>
    enumerate (selected A w) (by positivity : 0 ≤ 256 * ρ * a)
      (by positivity : 0 ≤ 256 * ρ * r)
  have hcoin : Realizes (id : (V → Bool) → V → Bool) 0
      (fun _ w => twice (law ρ) w : (V → Bool) → Coins V → ℝ) :=
    public_coins _ (fun _ => mul_nonneg (law_nonneg hρ.le hρ' _)
      (law_nonneg hρ.le hρ' _)) (twice_mass (law_mass ρ))
  refine ⟨Q,hq,?_,hgood⟩
  simpa only [zero_add,samplingBudget] using hcoin.bind hq

end Variance

end

end QuantumQueryProblems.GraphCollision.Upper.ThirteenTwentyFirsts
