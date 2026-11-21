import QuantumQueryProblems.MinimumCut.Upper.Enumeration
import QuantumQueryComplexity.Quantum.IndexCopy
import QuantumQueryComplexity.Quantum.Program

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Capped marked-record enumeration with verified outputs

The existing bounded-error enumerator may return incorrect output on its error
branches. Before accepting its answer, check its size and marks and reread the
proposed records. Thus even on an unsuccessful branch no false graph record
enters the exact bank. The extra worst-case query cost is the cap.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryComplexity
open QuantumQueryProblems.MinimumCut.Upper

section Verify
variable {ι κ σ O : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

private theorem readProjection (i : ι) :
    Realizes (id : (ι → σ) → ι → σ) 1
      (fun x (a : Option σ) => if a = some (x i) then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, projAlg σ i, fun x a => ?_⟩
  simp [QAlg.prob, projAlg, oracleMat_mulVec_qBasis, eq_comm]

/-- Check a list of local records against the original physical oracle. -/
private noncomputable def verifyList (φ : κ → ι) (ok no : O) :
    List (κ × σ) → Prog ι σ O
  | [] => .ret ok
  | (i, s) :: l => .call (Option σ) 1 _ (readProjection (φ i))
      (fun a => if a = some s then verifyList φ ok no l else .ret no)

private theorem verifyList_budget (φ : κ → ι) (ok no : O) (l : List (κ × σ)) :
    (verifyList φ ok no l).budget ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons rec l ih =>
    rcases rec with ⟨i, s⟩
    simp only [verifyList, Prog.budget_call, List.length_cons]
    have H : (Finset.univ.sup fun a : Option σ =>
        (if a = some s then verifyList φ ok no l else Prog.ret no).budget) ≤ l.length := by
      refine Finset.sup_le fun a _ => ?_
      split
      · exact ih
      · exact Nat.zero_le _
    omega

private theorem verifyList_law [DecidableEq O] (φ : κ → ι) (ok no : O)
    (l : List (κ × σ)) (x : ι → σ) (o : O) :
    (verifyList φ ok no l).law x o =
      if o = (if ∀ r ∈ l, x (φ r.1) = r.2 then ok else no) then 1 else 0 := by
  classical
  induction l with
  | nil => simp [verifyList, Prog.law]
  | cons rec l ih =>
    rcases rec with ⟨i, s⟩
    simp only [verifyList, Prog.law_call, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, List.forall_mem_cons]
    by_cases h : x (φ i) = s
    · rw [ite_eq_left (congrArg some h), ih]
      simp [h]
    · rw [ite_eq_right (fun hh => h (Option.some.inj hh))]
      simp [h, Prog.law]

end Verify

variable {ι κ σ : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- The non-querying checks on a proposed enumeration result: a hard cap, distinct
local indices, and records satisfying the mark predicate. -/
def EnumMetadata (mark : κ → σ → Bool) (t : ℕ) (R : Finset (κ × σ)) : Prop :=
  R.card ≤ t ∧ (R.image Prod.fst).card = R.card ∧ ∀ r ∈ R, mark r.1 r.2 = true

instance (mark : κ → σ → Bool) (t : ℕ) (R : Finset (κ × σ)) :
    Decidable (EnumMetadata mark t R) := by
  unfold EnumMetadata
  infer_instance

/-- A successful, accepted record collection is exact (it need not be complete on
an enumeration error branch). -/
def EnumSound (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ) (x : ι → σ)
    (R : Finset (κ × σ)) : Prop :=
  EnumMetadata mark t R ∧ ∀ r ∈ R, x (φ r.1) = r.2

/-- Recheck only candidates that already satisfy the hard cap and metadata. -/
noncomputable def verifyEnum (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ) :
    Option (Finset (κ × σ)) → Prog ι σ (Option (Finset (κ × σ)))
  | none => .ret none
  | some R => if EnumMetadata mark t R then verifyList φ (some R) none R.toList else .ret none

theorem verifyEnum_budget (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ)
    (raw : Option (Finset (κ × σ))) : (verifyEnum φ mark t raw).budget ≤ t := by
  cases raw with
  | none => exact Nat.zero_le _
  | some R =>
    simp only [verifyEnum]
    split
    · rename_i hm
      exact (verifyList_budget _ _ _ _).trans (by simpa using hm.1)
    · exact Nat.zero_le _

theorem verifyEnum_law_good (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ) (x : ι → σ)
    (raw : Option (Finset (κ × σ)))
    (h : ∀ R : Finset (κ × σ), raw = some R → EnumSound φ mark t x R) :
    (verifyEnum φ mark t raw).law x raw = 1 := by
  classical
  cases raw with
  | none => simp [verifyEnum, Prog.law]
  | some R =>
    obtain ⟨hm, hc⟩ := h R rfl
    have hlist : ∀ r ∈ R.toList, x (φ r.1) = r.2 := by simpa using hc
    rw [verifyEnum, ite_eq_left hm, verifyList_law, ite_eq_left hlist]
    simp

theorem verifyEnum_sound (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ) (x : ι → σ)
    (raw : Option (Finset (κ × σ))) (R : Finset (κ × σ))
    (h : 0 < (verifyEnum φ mark t raw).law x (some R)) : EnumSound φ mark t x R := by
  classical
  cases raw with
  | none => simp [verifyEnum, Prog.law] at h
  | some B =>
    simp only [verifyEnum] at h
    split at h
    · rename_i hm
      rw [verifyList_law] at h
      by_cases hB : ∀ r ∈ B.toList, x (φ r.1) = r.2
      · rw [ite_eq_left hB] at h
        have hRB : R = B := by
          by_contra hh
          simp [hh] at h
        subst R
        exact ⟨hm, by simpa using hB⟩
      · rw [ite_eq_right hB] at h
        simp at h
    · simp [Prog.law] at h

theorem enumUpTo_sound (φ : κ → ι) (mark : κ → σ → Bool) (t : ℕ) (x : ι → σ)
    (R : Finset (κ × σ)) (h : enumUpTo mark t (x ∘ φ) = some R) : EnumSound φ mark t x R := by
  unfold enumUpTo at h
  split at h
  · rename_i hi
    injection h with hr
    rw [← hr]
    let S := markedSet mark (x ∘ φ)
    let f : κ → κ × σ := fun i => (i, x (φ i))
    have hfi : Function.Injective f := fun i j h => congrArg (fun r : κ × σ => r.1) h
    have hc : (S.image f).card = S.card := Finset.card_image_of_injective _ hfi
    have hp : (S.image f).image Prod.fst = S := by
      rw [Finset.image_image]
      simp [f, Function.comp_def]
    change EnumMetadata mark t (S.image f) ∧ _
    refine ⟨⟨hc.trans_le hi, by rw [hp, hc], ?_⟩, ?_⟩
    · intro r hR
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
      exact (Finset.mem_filter.mp hi).2
    · intro r hR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
      rfl
  · simp at h

/-- The capped enum program reuses the existing total bounded enum algorithm
and checks at most t returned records. Correct outputs, including overflow,
retain their probability; a positive-probability accepted output is sound. -/
theorem exists_checked_enum_prog (φ : κ → ι) (mark : κ → σ → Bool) (t s : ℕ)
    (hs : 1 ≤ s) :
    ∃ p : Prog ι σ (Option (Finset (κ × σ))),
      p.budget ≤ 4 * s * enumBudget (Fintype.card κ) t + t ∧
      (∀ x, 1 - (1 / 2 : ℝ) ^ s ≤ p.law x (enumUpTo mark t (x ∘ φ))) ∧
      (∀ x R, 0 < p.law x (some R) → EnumSound φ mark t x R) := by
  classical
  let q := 4 * s * enumBudget (Fintype.card κ) t
  obtain ⟨W, hW, hWEq, A, hA⟩ :=
    theorem_11 (id : (κ → σ) → κ → σ) mark t hs
  let P (x : κ → σ) (o : Option (Finset (κ × σ))) := A.prob x q o
  have hP : Realizes (id : (κ → σ) → κ → σ) q P := ⟨W, hW, hWEq, A, fun _ _ => rfl⟩
  have hphys := hP.reindex φ
  refine ⟨.call _ q _ hphys (verifyEnum φ mark t), ?_, ?_, ?_⟩
  · rw [Prog.budget_call]
    exact Nat.add_le_add_left (Finset.sup_le fun raw _ => verifyEnum_budget φ mark t raw) _
  · intro x
    rw [Prog.law_call]
    let answer := enumUpTo mark t (x ∘ φ)
    have heq : (verifyEnum φ mark t answer).law x answer = 1 :=
      verifyEnum_law_good φ mark t x answer fun R h => enumUpTo_sound φ mark t x R h
    have hterm := Finset.single_le_sum
      (f := fun raw => P (x ∘ φ) raw * (verifyEnum φ mark t raw).law x answer)
      (fun r _ => mul_nonneg (hphys.nonneg x r) (Prog.law_nonneg x _ _))
      (Finset.mem_univ answer)
    rw [heq, mul_one] at hterm
    exact (hA (x ∘ φ)).trans hterm
  · intro x R h
    rw [Prog.law_call] at h
    by_contra! hf
    have hz (raw : Option (Finset (κ × σ))) : (verifyEnum φ mark t raw).law x (some R) = 0 :=
      le_antisymm (le_of_not_gt (fun hh => hf (verifyEnum_sound φ mark t x raw R hh)))
        (Prog.law_nonneg x _ _)
    simp [hz] at h

/-- Convert an integer product certificate to a linear upper bound for the fixed
verified-enumeration cost. The rereads are absorbed since the cap is at most
the domain size. -/
theorem checked_enum_budget_le_of_product (N t s B : ℕ)
    (ht : t ≤ N) (hs : 1 ≤ s) (hB : 1 ≤ B) (hprod : N * (t + 1) ≤ B ^ 2) :
    4 * s * enumBudget N t + t ≤ 294913 * s * B := by
  have hprodR : (N : ℝ) * ((t : ℝ) + 1) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hprod
  have hsqrt : Real.sqrt ((N : ℝ) * ((t : ℝ) + 1)) ≤ B :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hprodR⟩
  have hraw : (enumBudget N t : ℝ) ≤ 73728 * (B : ℝ) := by
    rw [enumBudget]
    refine (Nat.floor_le (by positivity)).trans ?_
    have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hbudget : enumBudget N t ≤ 73728 * B := by exact_mod_cast hraw
  have htt : (t : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
    have htr : (t : ℝ) ≤ N := by exact_mod_cast ht
    have h₂ := mul_le_mul_of_nonneg_right htr (show 0 ≤ (t : ℝ) by positivity)
    nlinarith only [h₂, hprodR, show (0 : ℝ) ≤ N by positivity]
  have htB : t ≤ B := by
    have h : (t : ℝ) ≤ B := by
      by_contra! hh
      have hp := mul_pos (sub_pos.mpr hh)
        (show 0 < (t : ℝ) + B by positivity)
      nlinarith only [hp, htt]
    exact_mod_cast h
  calc
    _ ≤ 4 * s * (73728 * B) + B := add_le_add (Nat.mul_le_mul_left _ hbudget) htB
    _ ≤ 4 * s * (73728 * B) + s * B :=
      Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right B hs) _
    _ = _ := by ring

end QuantumQueryProblems.MinimumSTCut.Upper
