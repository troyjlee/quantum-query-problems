import QuantumQueryProblems.MinimumSTCut.Lower.Geometry
import QuantumQueryProblems.MinimumSTCut.Lower.HardGraph
import QuantumQueryProblems.MinimumSTCut.Lower.TwoShore
import QuantumQueryProblems.MinimumCut.Lower.Counting

set_option linter.style.header false

/-!
# Terminal-cut classification for the four-clique family

Below the heavy-clique threshold every feasible cut keeps the two fixed heavy matchings
and all four cliques intact. The source then fixes the side of the first clique pair.
-/

namespace QuantumQueryProblems.MinimumSTCut.Lower

open Finset MinimumCut

/-- The source shore when only the sink is isolated. -/
def isolateShore (q : ℕ) : Finset (Fin (4 * q + 1)) := {terminal q}ᶜ

/-- The source shore that puts the two clique pairs on opposite sides. -/
def splitShore (q : ℕ) : Finset (Fin (4 * q + 1)) :=
  univ.filter fun u => (match decode u with
    | some (.X, _) | some (.Y, _) => true
    | _ => false : Bool) = true

@[simp] theorem vtx_mem_splitShore (q : ℕ) (P : Block) (i : Fin q) :
    vtx q P i ∈ splitShore q ↔ P = .X ∨ P = .Y := by
  cases P <;> simp [splitShore]

@[simp] theorem terminal_notMem_splitShore (q : ℕ) : terminal q ∉ splitShore q := by
  simp [splitShore]

theorem isolateShore_feasible {q : ℕ} (hq : 0 < q) :
    IsSTShore (source q) (terminal q) (isolateShore q) := by
  simp [IsSTShore, isolateShore, source_ne_terminal hq]

theorem splitShore_feasible {q : ℕ} (hq : 0 < q) :
    IsSTShore (source q) (terminal q) (splitShore q) := by
  simp [IsSTShore, source_eq_vtx hq]

variable {q W : ℕ} (z : OffDiag q → Bool)
variable {S : Finset (Fin (4 * q + 1))}

private def blockEmb (P : Block) : Fin q ↪ Fin (4 * q + 1) :=
  ⟨vtx q P, fun _ _ h => (vtx_inj.mp h).2⟩

theorem cutWeight_ge_splitBlock (P : Block) {i j : Fin q}
    (hi : vtx q P i ∈ S) (hj : vtx q P j ∉ S) :
    ((q : ℚ) - 1) * W ≤ cutWeight (hardGraph q W z) S := by
  simpa using cutWeight_ge_of_clique_split (hardGraph q W z) (blockEmb P)
    (Nat.cast_nonneg W) (fun i j hij => by
      change (hardGraph q W z).w (vtx q P i) (vtx q P j) = W
      cases P <;> simp [coreW, cliqueW, hij]) hi hj

private theorem cutWeight_ge_splitMatching (P Q : Block)
    (hmatch : ∀ i, (hardGraph q W z).w (vtx q P i) (vtx q Q i) = W)
    (hP : ∀ i, vtx q P i ∈ S) (hQ : ∀ i, vtx q Q i ∉ S) :
    (q : ℚ) * W ≤ cutWeight (hardGraph q W z) S := by
  have hsum := sum_matching_le_cutWeight (hardGraph q W z) (blockEmb P) (vtx q Q) hP hQ
  change (∑ i : Fin q, (hardGraph q W z).w (vtx q P i) (vtx q Q i)) ≤ _ at hsum
  simpa [hmatch, nsmul_eq_mul] using hsum

/-- Every feasible shore cheaper than both heavy thresholds is one of two public shores. -/
theorem eq_isolateShore_or_splitShore {q W : ℕ} (hq : 0 < q)
    {z : OffDiag q → Bool} {S : Finset (Fin (4 * q + 1))}
    (hS : IsSTShore (source q) (terminal q) S)
    (hcl : cutWeight (hardGraph q W z) S < ((q : ℚ) - 1) * W)
    (hma : cutWeight (hardGraph q W z) S < (q : ℚ) * W) :
    S = isolateShore q ∨ S = splitShore q := by
  have huniform (P : Block) (i j : Fin q) :
      vtx q P i ∈ S ↔ vtx q P j ∈ S := by
    constructor
    · intro hi
      by_contra hj
      exact (not_lt_of_ge (cutWeight_ge_splitBlock z P hi hj)) hcl
    · intro hj
      by_contra hi
      exact (not_lt_of_ge (cutWeight_ge_splitBlock z P hj hi)) hcl
  let i0 : Fin q := ⟨0, hq⟩
  have hX : ∀ i, vtx q .X i ∈ S := fun i => (huniform .X i0 i).mp (source_eq_vtx hq ▸ hS.1)
  have hY : ∀ i, vtx q .Y i ∈ S := by
    intro i
    by_contra hy
    have hYn : ∀ j, vtx q .Y j ∉ S := fun j hj => hy ((huniform .Y j i).mp hj)
    exact (not_lt_of_ge (cutWeight_ge_splitMatching z .X .Y
      (fun j => by simp [coreW, straightW]) hX hYn)) hma
  have hBA : (vtx q .B i0 ∈ S) ↔ (vtx q .A i0 ∈ S) := by
    constructor
    · intro hb
      by_contra ha
      exact (not_lt_of_ge (cutWeight_ge_splitMatching z .B .A
        (fun j => by simp [coreW, straightW])
        (fun j => (huniform .B i0 j).mp hb)
        (fun j hj => ha ((huniform .A j i0).mp hj)))) hma
    · intro ha
      by_contra hb
      exact (not_lt_of_ge (cutWeight_ge_splitMatching z .A .B
        (fun j => by simp [coreW, straightW])
        (fun j => (huniform .A i0 j).mp ha)
        (fun j hj => hb ((huniform .B j i0).mp hj)))) hma
  by_cases hb : vtx q .B i0 ∈ S
  · left
    have ha := hBA.mp hb
    ext u
    obtain ⟨site, rfl⟩ := (labelEquiv q).surjective u
    rcases site with _ | ⟨P,i⟩
    · simp [isolateShore, hS.2]
    · cases P <;> simp [isolateShore, hX, hY,
        (huniform .B i0 i).mp hb, (huniform .A i0 i).mp ha]
  · right
    have ha := mt hBA.mpr hb
    ext u
    obtain ⟨site, rfl⟩ := (labelEquiv q).surjective u
    rcases site with _ | ⟨P,i⟩
    · simp [hS.2]
    · cases P <;> simp [hX, hY, mt (huniform .B i i0).mp hb, mt (huniform .A i i0).mp ha]

private theorem vertex_sum (F : Fin (4 * q + 1) → ℚ) :
    ∑ v, F v = F (terminal q) +
      (∑ i, F (vtx q .X i)) + (∑ i, F (vtx q .B i)) +
      (∑ i, F (vtx q .Y i)) + (∑ i, F (vtx q .A i)) := by
  rw [Fintype.sum_equiv (labelEquiv q).symm _ (F ∘ labelEquiv q)
    (fun v => by simp), Fintype.sum_option]
  change F (terminal q) + (∑ p : Block × Fin q, F (labelEquiv q (some p))) = _
  rw [Fintype.sum_prod_type' (f := fun P i => F (labelEquiv q (some (P,i))))]
  have hb : (univ : Finset Block) = {.X, .B, .Y, .A} := by decide
  rw [hb]
  simp [Finset.sum_insert, add_assoc]

theorem cutWeight_isolateShore :
    cutWeight (hardGraph q W z) (isolateShore q) = ((q / 4 : ℕ) : ℚ) * W := by
  rw [isolateShore, cutWeight_compl, cutWeight, Finset.sum_singleton]
  rw [show {terminal q}ᶜ = univ.filter (fun v => v ≠ terminal q) from by ext v; simp,
      sum_filter, vertex_sum]
  simp only [ne_eq, not_true_eq_false, ite_false, vtx_ne_terminal, not_false_eq_true,
    ite_true, hardGraph_w_terminal, attachW, reduceCtorEq, false_and, true_and, sum_const_zero,
    zero_add, add_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
  rw [min_eq_right (Nat.div_le_self q 4)]

private theorem sum_outside_split (F : Fin (4 * q + 1) → ℚ) :
    ∑ v ∈ (splitShore q)ᶜ, F v =
      F (terminal q) + (∑ i, F (vtx q .B i)) + ∑ i, F (vtx q .A i) := by
  rw [show (splitShore q)ᶜ = univ.filter (fun v => v ∉ splitShore q) from by ext v; simp,
    sum_filter, vertex_sum]
  simp

private theorem sum_inside_split (F : Fin (4 * q + 1) → ℚ) :
    ∑ v ∈ splitShore q, F v = (∑ i, F (vtx q .X i)) + ∑ i, F (vtx q .Y i) := by
  rw [← show univ.filter (fun v => v ∈ splitShore q) = splitShore q from by ext v; simp,
    sum_filter, vertex_sum]
  simp

private theorem sum_crossW :
    ∑ i : Fin q, ∑ j : Fin q, crossW z i j = (MinimumCut.Lower.hw z : ℚ) := by
  rw [← Fintype.sum_prod_type' (f := fun i j => crossW z i j)]
  have h (p : Fin q × Fin q) :
      crossW z p.1 p.2 =
      if hd : p.1 ≠ p.2 then (if z ⟨p,hd⟩ then 1 else 0) else 0 := by
    by_cases hd : p.1 ≠ p.2 <;> simp [crossW, switchBit, hd]
  simp_rw [h]
  rw [Finset.sum_dite]
  simp only [MinimumCut.Lower.hw, MinimumCut.Lower.ones, Finset.sum_boole, sum_const_zero,
    add_zero, Nat.cast_inj]
  have key (a : {p // p ∈ (univ.filter (fun p : Fin q × Fin q => p.1 ≠ p.2))}) :
      a.val.1 ≠ a.val.2 := (Finset.mem_filter.mp a.property).2
  apply Finset.card_bij (fun a _ => (⟨a.val, key a⟩ : OffDiag q))
  · intro a hmem
    simpa using (mem_filter.mp hmem).2
  · intro a ha b hb heq
    exact Subtype.ext (congrArg (fun r : OffDiag q => r.val) heq)
  · intro b hb
    let a : {a // a ∈ (univ.filter (fun p : Fin q × Fin q => p.1 ≠ p.2))} :=
      ⟨b.val, by simpa using b.property⟩
    exact ⟨a, by simpa [a] using (mem_filter.mp hb).2, rfl⟩

theorem cutWeight_splitShore :
    cutWeight (hardGraph q W z) (splitShore q) = 2 * (MinimumCut.Lower.hw z : ℚ) := by
  rw [cutWeight, sum_inside_split]
  simp_rw [sum_outside_split]
  simp only [hardGraph_w_to_terminal, hardGraph_w_vtx, attachW, coreW, reduceCtorEq,
    false_and, ite_false, zero_add, add_zero, sum_const_zero]
  rw [Finset.sum_comm (s := (univ : Finset (Fin q))) (t := univ)
    (f := fun i j => crossW z j i), sum_crossW]
  ring

/-- All feasible shores other than the two candidates cost strictly more than isolating the sink. -/
theorem isolateShore_lt_other (hq : 8 ≤ q) (hW : 1 ≤ W)
    (hS : IsSTShore (source q) (terminal q) S)
    (hi : S ≠ isolateShore q) (hs : S ≠ splitShore q) :
    cutWeight (hardGraph q W z) (isolateShore q) < cutWeight (hardGraph q W z) S := by
  by_contra! h
  rw [cutWeight_isolateShore] at h
  have hq' : ((q / 4 : ℕ) : ℚ) < (q : ℚ) - 1 := by
    have hnat : q / 4 + 1 < q := by omega
    have hrat : ((q / 4 : ℕ) : ℚ) + 1 < q := by exact_mod_cast hnat
    linarith
  have hW' : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  have hc := h.trans_lt (mul_lt_mul_of_pos_right hq' hW')
  have hm : ((q : ℚ) - 1) * W ≤ (q : ℚ) * W := by
    exact mul_le_mul_of_nonneg_right (by linarith) hW'.le
  exact (eq_isolateShore_or_splitShore (by omega) hS hc (hc.trans_le hm)).elim hi hs

/-- Exact terminal-cut value of every member of the dense switch family. -/
theorem hardGraph_stMinCut (hq : 8 ≤ q) (hW : 1 ≤ W) :
    stMinCut (hardGraph q W z) (source q) (terminal q) =
      min (((q / 4 : ℕ) : ℚ) * W) (2 * (MinimumCut.Lower.hw z : ℚ)) := by
  rw [stMinCut_eq_min_of_two (isolateShore_feasible (by omega))
    (splitShore_feasible (by omega)) (fun S hS hi hs => isolateShore_lt_other z hq hW hS hi hs),
    cutWeight_isolateShore, cutWeight_splitShore]

end QuantumQueryProblems.MinimumSTCut.Lower
