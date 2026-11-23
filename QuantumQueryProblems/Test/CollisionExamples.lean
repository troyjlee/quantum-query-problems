import QuantumQueryProblems.Collision

/-!
# The collision problem: checks on small instances

Compiled by the default build (target `QuantumQueryProblemsChecks`), and run directly on
every CI run:

    lake env lean --trust=0 QuantumQueryProblems/Test/CollisionExamples.lean

The cases the plan (`docs/collision/PLAN.md`, Acceptance) asks for, beyond the endpoint
restatements of `CollisionEndpoints.lean`. Every check is a named theorem, so the axiom audit
(`CollisionAxioms.lean`) covers it.

* `n = 2`: every input is in the promise; two inputs are injective, two are two-to-one, and
  `collFun` separates them. On four positions, an input with one repeated pair and two other
  values is outside the promise.
* Kutin's inputs: two blocks of size two on four positions are two-to-one, four blocks of size one
  are injective, and the mixed parameters `(q₁, a, q₂, b) = (2, 1, 1, 2)` give an input that is
  neither.
* The symmetrization against a direct average: the average of a single one-hot variable over all
  relabellings is `1/|σ|` for every input; the average of `δ_{0,0} δ_{1,0}` at `(0, 1, 2, 2)` is
  `1/24`, which needs the average over the positions; and the counting formula behind Lemma 2.2
  agrees with direct enumeration on two small instances.
* A constant polynomial cannot satisfy the hypotheses of `degree_lower`.
* The BHT certificate at small sizes: cost `6` at `n = 2` (`k = 1`) and cost `12` at `n = 8`
  (`k = 2`).
-/

namespace QuantumQueryProblems.Collision.Examples

open Finset QuantumQueryComplexity QuantumQueryProblems.Collision

/-! ## Promise classes -/

/-- With two positions and two values every input is in the promise. -/
theorem n2_all_promise :
    ∀ x : Fin 2 → Fin 2, Function.Injective x ∨ IsTwoToOne x := by
  decide

/-- With two positions and two values, two inputs are injective. -/
theorem n2_card_injective :
    #{x : Fin 2 → Fin 2 | Function.Injective x} = 2 := by
  decide

/-- With two positions and two values, two inputs are two-to-one. -/
theorem n2_card_twoToOne :
    #{x : Fin 2 → Fin 2 | IsTwoToOne x} = 2 := by
  decide

/-- `collFun` is `false` on the identity input of `Fin 2`. -/
theorem n2_collFun_id :
    collFun (⟨id, Or.inl Function.injective_id⟩ : Promise (Fin 2) (Fin 2)) = false :=
  collFun_of_injective _ Function.injective_id

/-- `collFun` is `true` on a constant input of `Fin 2`. -/
theorem n2_collFun_const :
    collFun (⟨fun _ => 0, Or.inr (by decide)⟩ : Promise (Fin 2) (Fin 2)) = true :=
  collFun_of_isTwoToOne _ (by decide)

/-- On four positions, `0, 0, 1, 1` is two-to-one and not injective. -/
theorem four_0011 :
    IsTwoToOne (![0, 0, 1, 1] : Fin 4 → Fin 4) ∧
      ¬ Function.Injective (![0, 0, 1, 1] : Fin 4 → Fin 4) := by
  decide

/-- On four positions, `0, 0, 1, 2` is outside the promise. -/
theorem four_0012_not_promise :
    ¬ (Function.Injective (![0, 0, 1, 2] : Fin 4 → Fin 4) ∨
      IsTwoToOne (![0, 0, 1, 2] : Fin 4 → Fin 4)) := by
  decide

/-! ## Kutin's inputs -/

/-- Two blocks of size two on four positions: two-to-one. -/
theorem kutin_2_2_0_2 :
    IsTwoToOne (kutinFun (ι := Fin 4) (σ := Fin 4) (q₁ := 2) (a := 2) (q₂ := 0) (b := 2)
      (by simp) (by simp)) :=
  kutinFun_isTwoToOne _ _

/-- Four blocks of size one on four positions: injective. -/
theorem kutin_4_1_0_1 :
    Function.Injective (kutinFun (ι := Fin 4) (σ := Fin 4) (q₁ := 4) (a := 1) (q₂ := 0)
      (b := 1) (by simp) (by simp)) :=
  kutinFun_injective _ _

/-- The mixed parameters `(2, 1, 1, 2)` on four positions: two singleton blocks and one block of
size two, so the input is neither injective nor two-to-one. -/
theorem kutin_2_1_1_2 :
    ¬ Function.Injective (kutinFun (ι := Fin 4) (σ := Fin 4) (q₁ := 2) (a := 1) (q₂ := 1)
      (b := 2) (by simp) (by simp)) ∧
    ¬ IsTwoToOne (kutinFun (ι := Fin 4) (σ := Fin 4) (q₁ := 2) (a := 1) (q₂ := 1)
      (b := 2) (by simp) (by simp)) := by
  set e := kutinEquiv (ι := Fin 4) (q₁ := 2) (a := 1) (q₂ := 1) (b := 2) (by simp)
  set F := kutinFun (ι := Fin 4) (σ := Fin 4) (q₁ := 2) (a := 1) (q₂ := 1) (b := 2)
    (by simp) (by simp)
  have hF : ∀ i, F i = kutinValues (σ := Fin 4) (q₁ := 2) (q₂ := 1) (by simp)
      (Sum.map Prod.fst Prod.fst (e i)) := fun _ => rfl
  refine ⟨fun hinj => ?_, fun htwo => ?_⟩
  · -- the two positions of the block of size two share their value
    have h01 : F (e.symm (Sum.inr (0, 0))) = F (e.symm (Sum.inr (0, 1))) := by
      simp [hF]
    have := e.symm.injective (hinj h01)
    simp at this
  · -- a singleton block: its position is the only one with its value
    set i := e.symm (Sum.inl (0, 0))
    have hset : (univ.filter fun j => F j = F i) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hF, i,
        Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
      constructor
      · intro hj
        rw [← e.symm_apply_apply j]
        congr 1
        rcases hje : e j with ⟨u, r⟩ | ⟨u, r⟩
        · rw [hje] at hj
          simp only [Sum.map_inl, Sum.inl.injEq] at hj
          rw [hj, Subsingleton.elim r 0]
        · rw [hje] at hj
          simp at hj
      · rintro rfl
        simp
    have := htwo i
    rw [hset, card_singleton] at this
    omega

/-! ## Symmetrization against a direct average -/

/-- The permutations of `σ` sending `v` to `j₀`: `|σ| · #{τ | τ v = j₀} = |Perm σ|`. -/
theorem card_mul_sum_perm_apply_eq {σ : Type} [Fintype σ] [DecidableEq σ] (v j₀ : σ) :
    (Fintype.card σ : ℝ) * ∑ τ : Equiv.Perm σ, (if τ v = j₀ then (1 : ℝ) else 0) =
      Fintype.card (Equiv.Perm σ) := by
  set e : Unit ↪ σ := ⟨fun _ => v, fun _ _ _ => rfl⟩
  have h := card_embedding_mul_sum_perm e (fun φ => if φ () = j₀ then (1 : ℝ) else 0)
  have hU : Fintype.card (Unit ↪ σ) = Fintype.card σ := by
    rw [Fintype.card_embedding_eq]
    simp
  have hsum : ∑ φ : Unit ↪ σ, (if φ () = j₀ then (1 : ℝ) else 0) = 1 := by
    rw [Fintype.sum_eq_single (⟨fun _ => j₀, fun _ _ _ => rfl⟩ : Unit ↪ σ)]
    · exact ite_eq_left rfl
    · intro φ hφ
      have : φ () ≠ j₀ := fun h =>
        hφ (Function.Embedding.ext fun u => by cases u; exact h)
      exact ite_eq_right this
  have hsmul : ∀ π : Equiv.Perm σ, (π • e) () = π v := fun _ => rfl
  simp only [hsmul] at h
  rw [hU, hsum, mul_one] at h
  exact h

/-- **A direct average.** The average of a single one-hot variable `δ_{i₀,j₀}` over all
relabellings of any input is `1/|σ|`: for each relabelling of the positions, exactly the
permutations of the values sending `x (π i₀)` to `j₀` contribute. (This only exercises the
average over the values; `symAvg_mixed` also exercises the average over the positions.) -/
theorem symAvg_X {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (i₀ : ι) (j₀ : σ) (x : ι → σ) :
    symAvg (MvPolynomial.X (i₀, j₀)) x = 1 / Fintype.card σ := by
  have hσ : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨j₀⟩
  unfold symAvg
  have hterm : ∀ (π : Equiv.Perm ι) (τ : Equiv.Perm σ),
      evalBool (MvPolynomial.X (i₀, j₀)) (oneHot (τ ∘ x ∘ π)) =
        if τ (x (π i₀)) = j₀ then 1 else 0 := by
    intro π τ
    simp [evalBool_X, bit]
  simp_rw [hterm]
  have hπ : ∀ π : Equiv.Perm ι, ∑ τ : Equiv.Perm σ,
      (if τ (x (π i₀)) = j₀ then (1 : ℝ) else 0) =
        Fintype.card (Equiv.Perm σ) / Fintype.card σ := by
    intro π
    rw [eq_div_iff (by exact_mod_cast hσ.ne'), mul_comm]
    exact card_mul_sum_perm_apply_eq _ _
  simp_rw [hπ]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by exact_mod_cast Fintype.card_pos
  have hQ : (0 : ℝ) < Fintype.card (Equiv.Perm σ) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- **A direct average over positions and values.** For the input `x = (0, 1, 2, 2)` on four
positions and four values, the monomial `δ_{0,0} δ_{1,0}` averages to `1/24` over all
relabellings: the positions `π 0`, `π 1` must carry equal values, which happens for the `4`
permutations sending `{0, 1}` onto the repeated pair `{2, 3}`, and then `6` of the `24`
permutations of the values send that value to `0`; so `4 · 6/(24 · 24) = 1/24`. At `x` itself the
monomial is `0` (the positions `0, 1` carry different values), so this check fails if the average
over the positions is dropped. -/
theorem symAvg_mixed :
    symAvg (MvPolynomial.X ((0 : Fin 4), (0 : Fin 4)) * MvPolynomial.X ((1 : Fin 4), (0 : Fin 4)))
      (![0, 1, 2, 2] : Fin 4 → Fin 4) = 1 / 24 := by
  set x : Fin 4 → Fin 4 := ![0, 1, 2, 2] with hx
  have hterm : ∀ (π : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 4)),
      evalBool (MvPolynomial.X ((0 : Fin 4), (0 : Fin 4)) *
          MvPolynomial.X ((1 : Fin 4), (0 : Fin 4))) (oneHot (τ ∘ x ∘ π)) =
        if x (π 0) = x (π 1) then (if τ (x (π 0)) = 0 then 1 else 0) else 0 := by
    intro π τ
    simp only [evalBool, MvPolynomial.eval_mul, MvPolynomial.eval_X, oneHot_apply,
      Function.comp_apply, bit]
    by_cases h : x (π 0) = x (π 1)
    · simp only [h, ite_true]
      by_cases h0 : τ (x (π 1)) = 0 <;> simp [h0]
    · simp only [h, ite_false]
      by_cases h0 : τ (x (π 0)) = 0
      · have h1 : τ (x (π 1)) ≠ 0 := fun h1 => h (τ.injective (h0.trans h1.symm))
        simp [h1]
      · simp [h0]
  have hπ : ∀ π : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
      (if x (π 0) = x (π 1) then (if τ (x (π 0)) = 0 then (1 : ℝ) else 0) else 0) =
        if x (π 0) = x (π 1) then 6 else 0 := by
    intro π
    split_ifs
    · have h := card_mul_sum_perm_apply_eq (x (π 0)) (0 : Fin 4)
      rw [Fintype.card_perm, Fintype.card_fin] at h
      have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h24] at h
      push_cast at h
      linarith
    · simp
  have hcount : #{π : Equiv.Perm (Fin 4) | x (π 0) = x (π 1)} = 4 := by
    rw [hx]
    decide
  unfold symAvg
  simp_rw [hterm, hπ]
  rw [← sum_filter, sum_const, hcount, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- **The counting formula against enumeration**: embeddings of three points into five, the first
two into `{0, 1, 2}` and the third into `{3, 4}`. The formula of `card_embedding_mem_disjoint`
gives `3 · 2 · 2 = 12`. -/
theorem count_disjoint_3_5 :
    #{φ : Fin 3 ↪ Fin 5 | ∀ d, φ d ∈ (![{0, 1, 2}, {3, 4}] : Fin 2 → Finset (Fin 5))
        (![0, 0, 1] d)} = 12 := by
  convert (card_embedding_mem_disjoint (![0, 0, 1] : Fin 3 → Fin 2)
    (![{0, 1, 2}, {3, 4}] : Fin 2 → Finset (Fin 5)) (by unfold Pairwise; decide)).trans
    (show _ = 12 by decide)

/-- The same count by direct enumeration of the injective maps. -/
theorem count_disjoint_3_5_direct :
    #{f : Fin 3 → Fin 5 | Function.Injective f ∧
        ∀ d, f d ∈ (![{0, 1, 2}, {3, 4}] : Fin 2 → Finset (Fin 5)) (![0, 0, 1] d)} = 12 := by
  decide

/-- **The counting formula with an empty class**: two points into the same two-element set of four
values: `2 · 1 = 2` (the other class contributes `4^{(0)} = 1`). -/
theorem count_disjoint_2_4 :
    #{φ : Fin 2 ↪ Fin 4 | ∀ d, φ d ∈ (![{0, 1}, {2, 3}] : Fin 2 → Finset (Fin 4))
        (![0, 0] d)} = 2 := by
  convert (card_embedding_mem_disjoint (![0, 0] : Fin 2 → Fin 2)
    (![{0, 1}, {2, 3}] : Fin 2 → Finset (Fin 4)) (by unfold Pairwise; decide)).trans
    (show _ = 2 by decide)

/-- The same count by direct enumeration of the injective maps. -/
theorem count_disjoint_2_4_direct :
    #{f : Fin 2 → Fin 4 | Function.Injective f ∧
        ∀ d, f d ∈ (![{0, 1}, {2, 3}] : Fin 2 → Finset (Fin 4)) (![0, 0] d)} = 2 := by
  decide

/-! ## The degree bound excludes constants -/

/-- A constant polynomial cannot approximate collision on two positions: `degree_lower` would
give `2 ≤ 0`. -/
theorem const_not_approx (c : ℝ) :
    ¬ ((∀ x : Fin 2 → Fin 2, 0 ≤ evalBool (MvPolynomial.C c) (oneHot x) ∧
          evalBool (MvPolynomial.C c) (oneHot x) ≤ 1) ∧
        (∀ x : Fin 2 → Fin 2, Function.Injective x →
          evalBool (MvPolynomial.C c) (oneHot x) ≤ 1 / 3) ∧
        (∀ x : Fin 2 → Fin 2, IsTwoToOne x →
          2 / 3 ≤ evalBool (MvPolynomial.C c) (oneHot x))) := by
  rintro ⟨hb, hi, ht⟩
  have h := degree_lower (ι := Fin 2) (σ := Fin 2) (by decide) le_rfl _ hb hi ht
  simp at h

/-! ## The BHT certificate at small sizes -/

/-- At `n = 2` (`k = 1`) the certificate has cost `6`. -/
theorem bht_cost_2 :
    HasDualOn (Subtype.val : Promise (Fin 2) (Fin 3) → Fin 2 → Fin 3) collFun 6 := by
  have h := hasDualOn_upper (ι := Fin 2) (σ := Fin 3) (k := 1) le_rfl (by simp) (by simp)
  simpa using h

/-- At `n = 8` (`k = 2`) the certificate has cost `12`. -/
theorem bht_cost_8 :
    HasDualOn (Subtype.val : Promise (Fin 8) (Fin 8) → Fin 8 → Fin 8) collFun 12 := by
  have h := hasDualOn_upper (ι := Fin 8) (σ := Fin 8) (k := 2) (by norm_num) (by simp)
    (by simp)
  norm_num at h
  exact h

end QuantumQueryProblems.Collision.Examples
