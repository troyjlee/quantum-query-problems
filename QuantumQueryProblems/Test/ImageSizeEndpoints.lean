import QuantumQueryProblems.ImageSize

/-! # Endpoint statements for image-size predicates -/

namespace QuantumQueryProblems.ImageSize

open Finset Real Surjectivity.SmallError

noncomputable section

variable {N R t k : ℕ} {ε : ℝ} {g : ℕ → Bool}

/-- The degree is measured on the full set of valid one-hot encodings. -/
example (N R : ℕ) (g : ℕ → Bool) (he : 0 ≤ ε) :
    ∃ p : MvPolynomial (Fin N × Fin R) ℝ, p.totalDegree ≤ approxDegree N R g ε ∧
      ∀ x : Fin N → Fin R,
        |MvPolynomial.eval (fun j => if x j.1 = j.2 then (1 : ℝ) else 0) p -
          (if g (R - (univ.image x).card) then 1 else 0)| ≤ ε := by
  obtain ⟨p, hd, ha⟩ := approxDegree_attained N R g he
  refine ⟨p, hd, fun x => ?_⟩
  have hx := missing_add_image x
  rw [show R - (univ.image x).card = Surjectivity.Upper.missing x by omega]
  have heval : (fun j : Fin N × Fin R => if x j.1 = j.2 then (1 : ℝ) else 0) =
      (fun j => QuantumQueryComplexity.bit (QuantumQueryComplexity.oneHot x j)) := by
    funext j
    by_cases h : x j.1 = j.2 <;>
      simp [QuantumQueryComplexity.oneHot, QuantumQueryComplexity.bit, h]
  rw [heval]
  have hbit : (if g (Surjectivity.Upper.missing x) then (1 : ℝ) else 0) =
      QuantumQueryComplexity.bit (profile g x) := by
    unfold profile
    cases g (Surjectivity.Upper.missing x) <;> rfl
  rw [hbit]
  exact ha x

open Classical in
/-- The two-sided statement with the maximum, changes, logarithm and roots
expanded. Zero belongs to the set over which the maximum is taken. -/
example (hN : 2 * R ≤ N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) (g : ℕ → Bool) :
    let k := if ε = 0 then N else min N ⌊Real.logb 3 (1 / ε)⌋₊
    let cost := fun t : ℕ =>
      let r := R - (t + 1)
      √((N : ℝ) * k) + √(N : ℝ) * ((r : ℝ) * (min (t + 1 + k) r : ℕ)) ^ (1 / 4 : ℝ)
    let changes := (range R).filter (fun t => t + 1 < R ∧ g t ≠ g (t + 1))
    let S := (insert 0 (changes.image cost)).max' ⟨0, mem_insert_self ..⟩
    S / 2 ^ 347 ≤ (approxDegree N R g ε : ℝ) ∧
      (approxDegree N R g ε : ℝ) ≤ 2 ^ 19 * S := by
  intro k cost changes S
  have hc : cost = changeScale N R k := by
    funext i
    rfl
  have hs : S = profileScale N R g (accuracyIndex N ε) := by
    unfold S
    rw [hc]
    rfl
  rw [hs]
  exact profile_tight hN he he' g

/-- No relation between the allowed number missing and the error index. -/
example (hN : 2 * R ≤ N) (ht : t + 1 < R) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) :
    let S := changeScale N R (accuracyIndex N ε) t
    S / 2 ^ 347 ≤ (approxDegree N R (threshold t) ε : ℝ) ∧
    (approxDegree N R (threshold t) ε : ℝ) ≤ 2 ^ 19 * S :=
  threshold_all_errors hN ht he he'

/-- The threshold at the integer square root of the alphabet size. -/
example (hR : 16 ≤ R) :
    (R : ℝ) ^ (7 / 8 : ℝ) / 2 ^ 346 ≤
      (approxDegree (2 * R) R (threshold R.sqrt) (1 / 3) : ℝ) ∧
    (approxDegree (2 * R) R (threshold R.sqrt) (1 / 3) : ℝ) ≤
      2 ^ 18 * (R : ℝ) ^ (7 / 8 : ℝ) :=
  sqrt_threshold_tight hR

/-- Tight range of thresholds, including zero error. -/
example (hN : 2 * R ≤ N) (ht : t + 1 < R)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) (htk : t ≤ accuracyIndex N ε) :
    let k := accuracyIndex N ε
    accuracyScale N R k / 2 ^ 50 ≤ (approxDegree N R (threshold t) ε : ℝ) ∧
    (approxDegree N R (threshold t) ε : ℝ) ≤ 2 ^ 17 * accuracyScale N R k :=
  threshold_tight hN ht he he' htk

/-- Arbitrary profiles with at least one change. -/
example (hN : 0 < N) (he : 0 ≤ ε) (he' : ε ≤ 1 / 3)
    (hg : ∃ t, Changes R g t) :
    ∃ t, Changes R g t ∧ (approxDegree N R g ε : ℝ) ≤
      2 ^ 19 * changeScale N R (accuracyIndex N ε) t :=
  profile_upper_bound hN he he' hg

/-- A profile with no changes has degree zero. -/
example (hN : 0 < N) (he : 0 ≤ ε) (hg : ¬∃ t, Changes R g t) :
    approxDegree N R g ε = 0 :=
  degree_zero hN he hg

/-- The accuracy contribution is unconditional at any change. -/
example (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (hek : ε ≤ err k) (hk : 1 ≤ k) (hkN : k ≤ N) :
    accuracyTerm N k / 2 ^ 50 ≤ (approxDegree N R g ε : ℝ) :=
  accuracy_lower hN hc he hek hk hkN

/-- Transfer to smaller error assumes the constant-error bound for this profile. -/
example (hN : 2 * R ≤ N) (hc : Changes R g t)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 3) {A : ℝ} (hA : 0 ≤ A)
    (hconst : ∀ p, Changes R g p →
      jump N R 0 p ≤ A * (approxDegree N R g (1 / 3) : ℝ)) :
    changeScale N R (accuracyIndex N ε) t ≤
      (2 * A + 2 ^ 53) * (approxDegree N R g ε : ℝ) :=
  lower_from_constant hN hc he he' hA hconst

namespace Lower

variable {m b K L J q : ℕ} {t ρ : ℝ}

/-- The necessary dual inequality includes amplification from error 1/3. -/
example {N R l a : ℕ} (g : ℕ → Bool)
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hd : (3 ^ 16 * approxDegree N R g (1 / 3)) * K ≤ L) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40) :
    ∃ P : ℕ → Polynomial ℝ,
      (∀ i ≤ m, (P i).natDegree ≤ (3 ^ 16 * approxDegree N R g (1 / 3)) / (b + 1) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 64), |(P i).eval z| ≤ 2 * 66 ^ i / √(m.choose i : ℝ)) ∧
      ∀ (k J q : ℕ) (nodes : Finset ℕ), J ≤ k → q + 1 ≤ nodes.card →
        0 < q → q ≤ m - J + 1 → (∀ h ∈ nodes, J ≤ h ∧ h ≤ m) →
        |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))| ≤
          ∑ h ∈ nodes, |dualWeight nodes k h| *
            (correctionBudget m k J h + taylorRemainder m k J q h P) :=
  constant_dual_obstruction g hR hL hd hK hb ht hbt htK hc

/-- The sufficient condition for a strict lower bound uses only numerical data. -/
example {N R l a D : ℕ} (g : ℕ → Bool) (nodes : Finset ℕ)
    (hR : R = m + (l + a) + 1) (hL : L + l < N)
    (hd : (3 ^ 16 * D) * K ≤ L) (hK : 0 < K)
    (hb : 0 < b) (ht : 0 < t) (hbt : 132 * t * b ≤ 1) (htK : 4 ≤ t * K)
    (hc : m * (2 * t * 224) ≤ t * L - 40)
    (hk : J ≤ k) (hcard : q + 1 ≤ nodes.card) (hq : 0 < q) (hqm : q ≤ m - J + 1)
    (hnode : ∀ h ∈ nodes, J ≤ h ∧ h ≤ m)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hr : ∀ h ∈ nodes, tailRatio (3 ^ 16 * D / (b + 1)) m q h ≤ ρ)
    (hsep : ∑ h ∈ nodes, |dualWeight nodes k h| *
        (correctionBudget m k J h + 2 * 132 ^ k * (ρ ^ q / (1 - ρ))) <
      |∑ h ∈ nodes, dualWeight nodes k h * QuantumQueryComplexity.bit (g (a + h))|) :
    D < approxDegree N R g (1 / 3) :=
  finite_lower g nodes hR hL hd hK hb ht hbt htK hc hk hcard hq hqm hnode hρ hρ' hr hsep

end Lower
end
end QuantumQueryProblems.ImageSize
