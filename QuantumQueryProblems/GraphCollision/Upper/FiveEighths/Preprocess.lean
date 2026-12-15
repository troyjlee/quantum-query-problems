import QuantumQueryProblems.GraphCollision.Upper.FiveEighths.PreprocessDegree

/-!
# Degree preprocessing for rectangular graph collision

The sampler reduces the number of marked high rows through L rounds.
A final bipartite count test removes their edges. All intermediate and
final subgraphs use the same vertex labels and the original input bits.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace QuantumQueryProblems.GraphCollision.Upper.FiveEighths

open Finset

noncomputable section


open QuantumQueryComplexity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {X Y t ε : ℝ} {L : ℕ}

/-- An acceptance flag or a set of vertices whose incident edges can
be removed. The degree and edge bounds are properties of the output graph. -/
def Preprocessed (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (X Y t : ℝ) (x : V → Bool) : Option (Finset V) → Prop
  | none => HasCollision G x
  | some D => (∀ u ∈ A, ((isolate G D).degree u : ℝ) ≤ degreeCut X Y t) ∧
      ((isolate G D).edgeFinset.card : ℝ) ≤ (X * Y) ^ 2 / t ^ 4 ∧
      (HasCollision G x → HasCollision (isolate G D) x)

/-- At round L the allowed number of marked high rows is 2^L times
the final count limit. Only negative inputs need this promise. -/
def HighCount (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (X Y t : ℝ) (L : ℕ) (x : V → Bool) : Prop :=
  ¬HasCollision G x →
    ((degreeRows G A (degreeCut X Y t) ∩ marked x).card : ℝ) ≤ 2 ^ L * degreeCount X Y t

private theorem terminal (h : DegreeParams A B X Y t) (s : Sides G A B)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    Procedure (preprocessStepBudget (Fintype.card V) t ε) ε
      (HighCount G A X Y t 0) (Preprocessed G A X Y t) := by
  let S := degreeRows G A (degreeCut X Y t)
  have hS : S ⊆ A := filter_subset _ _
  let H := isolate G (A \ S)
  have sub : H ≤ G := fun _ _ e => e.1
  obtain ⟨P, hp, hy, hn⟩ := exists_bipartiteTest H B S
    (s.restrict_rows hS).bip ⌊degreeCount X Y t⌋₊ hε
  have hdeg : ∀ u ∈ A, ((isolate G S).degree u : ℝ) ≤ degreeCut X Y t :=
    isolate_degreeRows_bound G A h.cut_pos.le
  have he := h.edges_le (s.mono (show isolate G S ≤ G from fun _ _ e => e.1)) hdeg
  let f : Bool → Option (Finset V) := fun b => if b then none else some S
  refine Procedure.weaken (q := bipartiteBudget B.card S.card ⌊degreeCount X Y t⌋₊ ε)
    (ε := ε) ?_ (fun _ => id) (fun _ _ _ => id) (h.terminal_budget hS hε hε') le_rfl
  refine Procedure.test hp f hε.le ?_
  intro x hx i hi
  cases i
  · have hpos : HasCollision H x := by
      by_contra hg
      apply hi
      exact ⟨hdeg, he, fun hc => (s.high_or_low hS hc).resolve_left hg⟩
    exact ⟨HasCollision.mono sub hpos, hy x hpos⟩
  · change ¬HasCollision G x at hi
    have hc := hx hi
    rw [pow_zero, one_mul] at hc
    exact ⟨⟨hdeg, he, fun hg => (hi hg).elim⟩,
      hn x ⟨fun hg => hi (HasCollision.mono sub hg), Nat.le_floor hc⟩⟩

private theorem preprocessed_compose {x : V → Bool} {D : Finset V}
    (survives : HasCollision G x → HasCollision (isolate G D) x)
    (o : Option (Finset V)) (ho : Preprocessed (isolate G D) A X Y t x o) :
    Preprocessed G A X Y t x (o.map (fun E => D ∪ E)) := by
  cases o with
  | none => exact HasCollision.mono (show isolate G D ≤ G from fun _ _ e => e.1) ho
  | some E =>
    simp only [Preprocessed, Option.map_some] at ho ⊢
    have eq := nested_isolate G D E
    exact ⟨fun u hu => (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le eq.ge)).trans
      (ho.1 u hu), (Nat.cast_le.mpr (card_le_card (SimpleGraph.edgeFinset_mono eq.ge))).trans
      ho.2.1, fun hc => HasCollision.mono eq.le (ho.2.2 (survives hc))⟩

/-- The sampling recursion. The guarantee at each step covers the case
of a positive input independently of the count of marks. -/
theorem preprocessRounds (h : DegreeParams A B X Y t) (s : Sides G A B)
    (hε : 0 < ε) (hε' : ε ≤ 1) (L : ℕ) :
    Procedure (preprocessBudget (Fintype.card V) L t ε) (((L : ℝ) + 1) * ε)
      (HighCount G A X Y t L) (Preprocessed G A X Y t) := by
  induction L generalizing G with
  | zero =>
    simpa [preprocessBudget] using terminal h s hε hε'
  | succ L ih =>
    let S := degreeRows G A (degreeCut X Y t)
    let R := 2 ^ (L + 1) * degreeCount X Y t
    let θ := degreeThreshold X Y t R
    let b := preprocessStepBudget (Fintype.card V) t ε
    have hS : S ⊆ A := filter_subset _ _
    have hR : degreeCount X Y t ≤ R :=
      le_mul_of_one_le_left (by linarith [h.count_large]) (one_le_pow₀ (by norm_num))
    have hθ : 0 < θ := h.threshold_pos hR
    have support : ∀ v w, G.Adj v w → v ∈ A ∪ B ∧ w ∈ A ∪ B := by
      intro v w e
      simp only [mem_union]
      rcases s.bip _ _ e with ⟨hv,hw⟩ | ⟨hv,hw⟩ <;> tauto
    have first := exists_localSample (hS.trans (subset_union_left (s₁ := A) (s₂ := B)))
      support hθ hε R
    have ready : Procedure b ε (HighCount G A X Y t (L + 1))
        (fun x (o : Option (Finset V)) => match o with
          | none => HasCollision G x
          | some D => (HasCollision G x → HasCollision (isolate G D) x) ∧
            (¬HasCollision G x → NbrBounded (isolate G D) S x θ)) :=
      first.weaken (fun _ => id) (fun _ _ _ => id) (h.sample_budget hS hR hε hε') le_rfl
    rw [show preprocessBudget (Fintype.card V) (L + 1) t ε =
        b + preprocessBudget (Fintype.card V) L t ε by unfold b preprocessBudget; ring,
      show (((L + 1 : ℕ) : ℝ) + 1) * ε = ε + ((L : ℝ) + 1) * ε by push_cast; ring]
    refine ready.bind (by positivity) ?_
    intro o
    cases o with
    | none => exact Procedure.ret none (fun _ hx => hx.2) (by positivity)
    | some D =>
      have sub : isolate G D ≤ G := fun _ _ e => e.1
      have next := ih (s.mono sub)
      refine Procedure.map (f := Option.map (fun E : Finset V => D ∪ E))
        (next.weaken (post' := _) ?_ (fun _ _ _ => id) le_rfl le_rfl) ?_
      · intro x hx hn
        have hg : ¬HasCollision G x := fun hpos => hn (hx.2.1 hpos)
        have hcount := h.high_marked_decay s sub hR (hx.2.2 hg)
        exact hcount.trans_eq (by unfold R; rw [pow_succ]; ring)
      · intro x hx o ho
        exact preprocessed_compose hx.2.1 o ho

/-- Rectangular high-degree preprocessing for a graph with sides of
sizes at most X and Y. No initial bound on marks is required. -/
theorem preprocess (h : DegreeParams A B X Y t) (s : Sides G A B)
    (hL : (Fintype.card V : ℝ) ≤ 2 ^ L) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Procedure (preprocessBudget (Fintype.card V) L t ε) (((L : ℝ) + 1) * ε)
      (fun _ => True) (Preprocessed G A X Y t) := by
  refine (preprocessRounds h s hε hε' L).weaken ?_ (fun _ _ _ => id) le_rfl le_rfl
  intro x _ _
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h.count_large)
  exact le_trans (Nat.cast_le.mpr (card_le_univ _)) hL

end

end QuantumQueryProblems.GraphCollision.Upper.FiveEighths
