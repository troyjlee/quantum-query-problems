import QuantumQueryProblems.MinimumSTCut.Upper.ReadAll
import QuantumQueryProblems.MinimumSTCut.Upper.BankUpdate
import QuantumQueryProblems.MinimumSTCut.Upper.IncidenceLedger

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! A frozen-bank physical row query and its prefix cutoff. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open MinimumCut QuantumQueryComplexity

variable {n : ℕ} {C O : Type} [Fintype C] [DecidableEq C]

/-- While reading a row, the bank is frozen; eligibility pays for every prefix
of the scan without relying on correctness of later quantum calls. -/
theorem peeling_prefix_paid {D P M d k j : ℕ} (h : PeelingCredit D P M)
    (hk : k ≤ P) (he : 2 * d ≤ 3 * k) (hj : j ≤ d) : D + j ≤ 6 * M := by
  unfold PeelingCredit at h
  omega

/-- The transcript uses one finite alphabet symbol per queried physical slot. -/
abbrev PeelRow (n : ℕ) (C : Type) := Fin n → Option (ArrayAnswer n C)

/-- Complete scan indices for a row with public degree `d`. -/
def peelIndices (n d : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => i.val < d

@[simp] theorem mem_peelIndices (d : ℕ) (i : Fin n) :
    i ∈ peelIndices n d ↔ i.val < d := by simp [peelIndices]

theorem length_peelIndices (d : ℕ) (hd : d ≤ n) : (peelIndices n d).length = d := by
  let f : Fin d → Fin n := Fin.castLE hd
  have hf : Function.Injective f := fun i j e => Fin.ext (congrArg (fun x : Fin n => x.val) e)
  have hs : (peelIndices n d).toFinset = Finset.univ.image f := by
    ext i
    simp only [List.mem_toFinset, mem_peelIndices, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.isLt
  have hn : (peelIndices n d).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hn, hs,
    Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma peel_read_realizes (q : ArrayQuery n) :
    Realizes (id : (ArrayQuery n → ArrayAnswer n C) → ArrayQuery n → ArrayAnswer n C) 1
      (fun a (o : Option (ArrayAnswer n C)) => if o = some (a q) then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, projAlg (ArrayAnswer n C) q, fun a o => ?_⟩
  simp [QAlg.prob, projAlg, oracleMat_mulVec_qBasis, eq_comm]

private noncomputable def peelScan (v : Fin n) (k : PeelRow n C →
    Prog (ArrayQuery n) (ArrayAnswer n C) O) :
    List (Fin n) → PeelRow n C → Prog (ArrayQuery n) (ArrayAnswer n C) O
  | [], row => k row
  | i :: is, row => .call (Option (ArrayAnswer n C)) 1 _ (peel_read_realizes (.inr (v, i)))
      (fun o => peelScan v k is (Function.update row i o))

private def replayPeel (a : ArrayQuery n → ArrayAnswer n C) (v : Fin n) :
    List (Fin n) → PeelRow n C → PeelRow n C
  | [], row => row
  | i :: is, row => replayPeel a v is (Function.update row i (some (a (.inr (v, i)))))

theorem peelScan_budget_le (v : Fin n) (k : PeelRow n C →
    Prog (ArrayQuery n) (ArrayAnswer n C) O) (l : List (Fin n))
    (row : PeelRow n C) {b : ℕ} (hk : ∀ r, (k r).budget ≤ b) :
    (peelScan v k l row).budget ≤ l.length + b := by
  induction l generalizing row with
  | nil => simpa [peelScan] using hk row
  | cons i is ih =>
    simp only [peelScan, Prog.budget_call, List.length_cons]
    have h : (Finset.univ.sup fun o : Option (ArrayAnswer n C) =>
        (peelScan v k is (Function.update row i o)).budget) ≤ is.length + b :=
      Finset.sup_le fun _ _ => ih _
    omega

private theorem peelScan_law [DecidableEq O] (a : ArrayQuery n → ArrayAnswer n C)
    (v : Fin n) (k : PeelRow n C → Prog (ArrayQuery n) (ArrayAnswer n C) O)
    (l : List (Fin n)) (row : PeelRow n C) (o : O) :
    (peelScan v k l row).law a o = (k (replayPeel a v l row)).law a o := by
  induction l generalizing row with
  | nil => rfl
  | cons i is ih =>
    simp only [peelScan, Prog.law_call, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, replayPeel]
    exact ih _

private theorem replayPeel_apply (a : ArrayQuery n → ArrayAnswer n C) (v : Fin n)
    (l : List (Fin n)) (row : PeelRow n C) (i : Fin n) :
    replayPeel a v l row i = if i ∈ l then some (a (.inr (v, i))) else row i := by
  induction l generalizing row with
  | nil => simp [replayPeel]
  | cons j is ih =>
    rw [replayPeel, ih]
    by_cases hi : i ∈ is
    · simp [hi]
    · by_cases h : i = j
      · subst j; simp [hi]
      · simp [h, hi]

/-- Read exactly the occupied physical slots selected by the public degree.
No changes to the bank are visible until the continuation receives the row. -/
noncomputable def peelRowProg (v : Fin n) (d : ℕ)
    (k : PeelRow n C → Prog (ArrayQuery n) (ArrayAnswer n C) O) :
    Prog (ArrayQuery n) (ArrayAnswer n C) O :=
  peelScan v k (peelIndices n d) (fun _ => none)

def actualPeelRow (a : ArrayQuery n → ArrayAnswer n C) (v : Fin n) (d : ℕ) : PeelRow n C :=
  fun i => if i.val < d then some (a (.inr (v, i))) else none

theorem peelRowProg_budget_le (v : Fin n) {d b : ℕ} (hd : d ≤ n)
    (k : PeelRow n C → Prog (ArrayQuery n) (ArrayAnswer n C) O)
    (hk : ∀ r, (k r).budget ≤ b) : (peelRowProg v d k).budget ≤ d + b := by
  unfold peelRowProg
  simpa only [length_peelIndices d hd] using peelScan_budget_le v k (peelIndices n d) (fun _ => none) hk

theorem peelRowProg_law [DecidableEq O] (a : ArrayQuery n → ArrayAnswer n C)
    (v : Fin n) (d : ℕ) (k : PeelRow n C → Prog (ArrayQuery n) (ArrayAnswer n C) O)
    (o : O) :
    (peelRowProg v d k).law a o = (k (actualPeelRow a v d)).law a o := by
  rw [peelRowProg, peelScan_law]
  congr 2
  funext i
  simp [replayPeel_apply, actualPeelRow]

/-- Recognize a positive non-loop edge from one physically read slot. -/
def rowEntry (dec : C → ℚ) (v : Fin n) (row : PeelRow n C) (i : Fin n) :
    Option (Sym2 (Fin n) × ℚ) :=
  match row i with
  | some (.inr (some (u, c))) => if v ≠ u ∧ 0 < dec c then some (s(v,u), dec c) else none
  | _ => none

/-- Build one exact-record delta from a frozen row; no other oracle calls.
For malformed transcripts, choose any observed record at a repeated edge. -/
noncomputable def peelDelta (dec : C → ℚ) (v : Fin n) (row : PeelRow n C) :
    EdgeBank (Fin n) := by
  classical
  let hit (e : Sym2 (Fin n)) := ∃ (w : ℚ) (i : Fin n), rowEntry dec v row i = some (e, w)
  refine { record := fun e => if h : hit e then some h.choose else none
           nonneg := ?_
           loopless := ?_ }
  · intro u z
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h.choose_spec
      unfold rowEntry at hi
      split at hi <;> try contradiction
      split at hi
      · rename_i _ z c hrow hn
        have hw : dec c = h.choose := (Prod.mk.inj (Option.some.inj hi)).2
        simpa [← hw] using le_of_lt hn.2
      · contradiction
    · simp
  · intro u
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h.choose_spec
      unfold rowEntry at hi
      split at hi <;> try contradiction
      split at hi
      · rename_i _ z c hrow hn
        have hh : s(v,z) = s(u,u) := (Prod.mk.inj (Option.some.inj hi)).1
        have hvz : v = z := by simpa using congrArg Sym2.IsDiag hh
        exact (hn.1 hvz).elim
      · contradiction
    · simp

theorem peelDelta_hit (dec : C → ℚ) (v : Fin n) (row : PeelRow n C)
    (e : Sym2 (Fin n)) :
    ((peelDelta dec v row).record e).isSome ↔
      ∃ (w : ℚ) (i : Fin n), rowEntry dec v row i = some (e, w) := by
  classical
  simp only [peelDelta]
  split <;> simp_all

private theorem rowEntry_actual (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u w, 0 < G.w u w → dec (code (G.w u w)) = G.w u w)
    (v i : Fin n) :
    rowEntry dec v (actualPeelRow (arrayRead code G nb) v (G.deg v)) i =
      (nb v i).map (fun u => (s(v,u), G.w v u)) := by
  cases hi : nb v i with
  | none =>
    have hd : ¬ i.val < G.deg v := by
      intro h
      simpa [hi] using (hnb.isSome_iff v i).mpr h
    simp [rowEntry, actualPeelRow, hd]
  | some u =>
    have hd : i.val < G.deg v := (hnb.isSome_iff v i).mp (by simp [hi])
    have hp : 0 < G.w v u := by simpa [WGraph.nbrs] using hnb.mem_nbrs v i u hi
    have hne : v ≠ u := by
      rintro rfl
      simp [G.loopless] at hp
    simp [rowEntry, actualPeelRow, arrayRead, hi, hd, hdec _ _ hp, hne, hp]

theorem peelDelta_actual_exact (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u w, 0 < G.w u w → dec (code (G.w u w)) = G.w u w) (v : Fin n) :
    (peelDelta dec v (actualPeelRow (arrayRead code G nb) v (G.deg v))).ExactFor G := by
  classical
  intro e a ha
  simp only [peelDelta] at ha
  split at ha
  · rename_i h
    obtain ⟨i, hi⟩ := h.choose_spec
    rw [rowEntry_actual code dec hnb hdec] at hi
    cases hu : nb v i with
    | none => simp [hu] at hi
    | some u =>
      have hp : s(v,u) = e ∧ G.w v u = h.choose := by simpa [hu] using hi
      rw [← hp.1, WGraph.wPair_mk, hp.2]
      exact Option.some.inj ha
  · contradiction

theorem peelDelta_actual_contains (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u w, 0 < G.w u w → dec (code (G.w u w)) = G.w u w)
    (v u : Fin n) (hu : u ∈ G.nbrs v) :
    ((peelDelta dec v (actualPeelRow (arrayRead code G nb) v (G.deg v))).record s(v,u)).isSome := by
  obtain ⟨i, hi⟩ := hnb.surjective _ _ hu
  exact (peelDelta_hit _ _ _ _).mpr ⟨G.w v u, i,
    by simp [rowEntry_actual code dec hnb hdec, hi]⟩

/-- The unread rows meeting the two-thirds trigger, computed without querying. -/
def peelEligible (d : Fin n → ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) :
    Finset (Fin n) :=
  U.filter fun v => 2 * d v ≤ 3 * B.graph.deg v

/-- With at most `fuel` more row commits and `cap` more queries, repeatedly
choose the least eligible row. Pass `none` on exhaustion, `some (U,B,cap)`
at the fixed point. The cap is checked before starting an entire row. -/
noncomputable def peelClosure (dec : C → ℚ) (d : Fin n → ℕ)
    (finish : Option (Finset (Fin n) × EdgeBank (Fin n) × ℕ) →
      Prog (ArrayQuery n) (ArrayAnswer n C) O) :
    ℕ → ℕ → Finset (Fin n) → EdgeBank (Fin n) → Prog (ArrayQuery n) (ArrayAnswer n C) O
  | 0, cap, U, B => if (peelEligible d U B).Nonempty then finish none else finish (some (U,B,cap))
  | fuel + 1, cap, U, B =>
      if h : (peelEligible d U B).Nonempty then
        let v := (peelEligible d U B).min' h
        if d v ≤ cap then peelRowProg v (d v) fun r =>
          peelClosure dec d finish fuel (cap - d v) (U.erase v) (mergeBank B (peelDelta dec v r))
        else finish none
      else finish (some (U,B,cap))

theorem peelClosure_budget_le (dec : C → ℚ) (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (finish : Option (Finset (Fin n) × EdgeBank (Fin n) × ℕ) →
      Prog (ArrayQuery n) (ArrayAnswer n C) O)
    {b : ℕ} (hb : ∀ o, (finish o).budget ≤ b)
    (fuel cap : ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) :
    (peelClosure dec d finish fuel cap U B).budget ≤ cap + b := by
  induction fuel generalizing cap U B with
  | zero =>
    rw [peelClosure]
    split <;> exact (hb _).trans (by omega)
  | succ j ih =>
    rw [peelClosure]
    split
    · rename_i h
      let v := (peelEligible d U B).min' h
      change (if d v ≤ cap then peelRowProg v (d v) (fun r =>
        peelClosure dec d finish j (cap - d v) (U.erase v) (mergeBank B (peelDelta dec v r)))
        else finish none).budget ≤ cap + b
      split
      · rename_i hc
        have hh := peelRowProg_budget_le v (hd v) _ (fun r => ih
          (cap - d v) (U.erase v) (mergeBank B (peelDelta dec v r)))
        exact hh.trans (by omega)
      · exact (hb _).trans (by omega)
    · exact (hb _).trans (by omega)

noncomputable def peelResult (a : ArrayQuery n → ArrayAnswer n C) (dec : C → ℚ) (d : Fin n → ℕ) :
    ℕ → ℕ → Finset (Fin n) → EdgeBank (Fin n) →
      Option (Finset (Fin n) × EdgeBank (Fin n) × ℕ)
  | 0, cap, U, B => if (peelEligible d U B).Nonempty then none else some (U,B,cap)
  | fuel + 1, cap, U, B =>
      if h : (peelEligible d U B).Nonempty then
        let v := (peelEligible d U B).min' h
        if d v ≤ cap then
          peelResult a dec d fuel (cap - d v) (U.erase v)
            (mergeBank B (peelDelta dec v (actualPeelRow a v (d v))))
        else none
      else some (U,B,cap)

theorem peelClosure_law [DecidableEq O] (a : ArrayQuery n → ArrayAnswer n C)
    (dec : C → ℚ) (d : Fin n → ℕ)
    (finish : Option (Finset (Fin n) × EdgeBank (Fin n) × ℕ) →
      Prog (ArrayQuery n) (ArrayAnswer n C) O)
    (fuel cap : ℕ) (U : Finset (Fin n)) (B : EdgeBank (Fin n)) (o : O) :
    (peelClosure dec d finish fuel cap U B).law a o =
      (finish (peelResult a dec d fuel cap U B)).law a o := by
  induction fuel generalizing cap U B with
  | zero => rw [peelClosure, peelResult]; split <;> simp_all
  | succ j ih =>
    rw [peelClosure, peelResult]
    split
    · rename_i h
      dsimp only
      split
      · rename_i hc
        rw [peelRowProg_law]
        exact ih _ _ _
      · rename_i hc
        rfl
    · simp_all


theorem peelDelta_actual_incidences (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u w, 0 < G.w u w → dec (code (G.w u w)) = G.w u w) (v : Fin n) :
    bankIncidences (peelDelta dec v (actualPeelRow (arrayRead code G nb) v (G.deg v))) =
      bothOrientations (orientedRow v (G.nbrs v)) := by
  let D := peelDelta dec v (actualPeelRow (arrayRead code G nb) v (G.deg v))
  have hx := peelDelta_actual_exact code dec hnb hdec v
  ext p
  obtain ⟨a,b⟩ := p
  have hr : (a,b) ∈ bothOrientations (orientedRow v (G.nbrs v)) ↔
      (a = v ∧ b ∈ G.nbrs v) ∨ (b = v ∧ a ∈ G.nbrs v) := by
    simp only [bothOrientations, orientedRow, Finset.mem_union, Finset.image_image,
      Finset.mem_image, Function.comp_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨x,hx,ha,hb⟩ | ⟨x,hx,ha,hb⟩)
      · exact Or.inl ⟨ha.symm, hb ▸ hx⟩
      · exact Or.inr ⟨hb.symm, ha ▸ hx⟩
    · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
      · exact Or.inl ⟨b, hb, rfl, rfl⟩
      · exact Or.inr ⟨a, ha, rfl, rfl⟩
  change (a,b) ∈ bankIncidences D ↔ _
  rw [hr, mem_bankIncidences]
  constructor
  · intro h
    have hp : 0 < D.graph.w a b := by simpa [WGraph.nbrs] using h
    change 0 < (D.record s(a,b)).getD 0 at hp
    have hs : (D.record s(a,b)).isSome := by
      cases he : D.record s(a,b) <;> simp_all
    obtain ⟨w,i,hi⟩ := (peelDelta_hit _ _ _ _).mp hs
    rw [rowEntry_actual code dec hnb hdec] at hi
    cases he : nb v i with
    | none => simp [he] at hi
    | some u =>
      have eq : s(v,u) = s(a,b) := (show s(v,u) = s(a,b) ∧ _ by simpa [he] using hi).1
      have hu := hnb.mem_nbrs _ _ _ he
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl, hu⟩
      · exact Or.inr ⟨rfl, hu⟩
  · have hcopy (u : Fin n) (hu : u ∈ G.nbrs v) : u ∈ D.graph.nbrs v := by
      have hs := peelDelta_actual_contains code dec hnb hdec v u hu
      have hp : 0 < G.w v u := by simpa [WGraph.nbrs] using hu
      cases he : D.record s(v,u) with
      | none => simp [D, he] at hs
      | some w =>
        have hh := hx _ _ he
        rw [WGraph.wPair_mk] at hh
        have hpos : 0 < D.graph.w v u := by simpa [EdgeBank.graph, he, ← hh] using hp
        simpa [WGraph.nbrs] using hpos
    rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact hcopy _ h
    · simpa only [WGraph.nbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        D.graph.symm b a] using hcopy _ h

end QuantumQueryProblems.MinimumSTCut.Upper
