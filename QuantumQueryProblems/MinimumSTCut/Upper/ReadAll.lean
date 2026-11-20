import QuantumQueryProblems.MinimumSTCut.Basic
import QuantumQueryProblems.MinimumCut.Oracle
import QuantumQueryComplexity.Quantum.Program
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact terminal cut by reading occupied adjacency slots

For a public edge count, a degree scan determines the occupied slots. A bounded
second scan obtains them all. The resulting exact-value and minimizing-shore
algorithm uses at most n + 2m queries, independent of weight-code precision.
-/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open QuantumQueryComplexity MinimumCut

section Scan
variable {ι σ O : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

private abbrev Transcript (ι σ : Type) := ι → Option σ

private lemma realizes_projection (i : ι) :
    Realizes (id : (ι → σ) → ι → σ) 1
      (fun a (o : Option σ) => if o = some (a i) then (1 : ℝ) else 0) := by
  refine ⟨Unit, inferInstance, inferInstance, projAlg σ i, fun a o => ?_⟩
  simp [QAlg.prob, projAlg, oracleMat_mulVec_qBasis, eq_comm]

/-- Read the prescribed list of coordinates and continue with the updated transcript. -/
private noncomputable def scan (data : Transcript ι σ)
    (k : Transcript ι σ → Prog ι σ O) : List ι → Prog ι σ O
  | [] => k data
  | i :: is => .call (Option σ) 1 _ (realizes_projection i)
      (fun o => scan (Function.update data i o) k is)

private def fill (a : ι → σ) (data : Transcript ι σ) : List ι → Transcript ι σ
  | [] => data
  | i :: is => fill a (Function.update data i (some (a i))) is

private theorem budget_scan_le (data : Transcript ι σ)
    (k : Transcript ι σ → Prog ι σ O) (l : List ι) {B : ℕ}
    (h : ∀ d, (k d).budget ≤ B) : (scan data k l).budget ≤ l.length + B := by
  induction l generalizing data with
  | nil => simpa [scan] using h data
  | cons i is ih =>
    simp only [scan, Prog.budget_call, List.length_cons]
    have H : (Finset.univ.sup fun o : Option σ =>
        (scan (Function.update data i o) k is).budget) ≤ is.length + B :=
      Finset.sup_le fun _ _ => ih _
    omega

private theorem law_scan [DecidableEq O] (a : ι → σ) (data : Transcript ι σ)
    (k : Transcript ι σ → Prog ι σ O) (l : List ι) (o : O) :
    (scan data k l).law a o = (k (fill a data l)).law a o := by
  induction l generalizing data with
  | nil => rfl
  | cons i is ih =>
    simp only [scan, Prog.law_call, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, fill]
    exact ih _

private theorem fill_apply (a : ι → σ) (d : Transcript ι σ) (l : List ι) (i : ι) :
    fill a d l i = if i ∈ l then some (a i) else d i := by
  induction l generalizing d with
  | nil => simp [fill]
  | cons j is ih =>
    rw [fill, ih]
    by_cases hi : i ∈ is
    · simp [hi]
    · by_cases hij : i = j
      · subst j; simp [hi]
      · simp [hi, hij]

end Scan

section Array
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- A partial transcript of physical array-query answers. -/
abbrev ArrayTranscript (n : ℕ) (C : Type) := ArrayQuery n → Option (ArrayAnswer n C)

private def degreeList (n : ℕ) : List (ArrayQuery n) := (List.finRange n).map Sum.inl

private def answerDegree (a : ArrayTranscript n C) (v : Fin n) : ℕ :=
  match a (.inl v) with
  | some (.inl d) => d
  | _ => 0

private def goSlots (D : Fin n → ℕ) : List (Fin n) → List (ArrayQuery n)
  | [] => []
  | v :: vs => ((List.finRange n).filter fun i : Fin n => (i : ℕ) < D v).map
          (fun i => (Sum.inr (v, i) : ArrayQuery n)) ++ goSlots D vs

private def slotList (D : Fin n → ℕ) : List (ArrayQuery n) := goSlots D (List.finRange n)

private theorem mem_goSlots (D : Fin n → ℕ) (vs : List (Fin n)) (v i : Fin n) :
    Sum.inr (v, i) ∈ goSlots D vs ↔ v ∈ vs ∧ (i : ℕ) < D v := by
  induction vs with
  | nil => simp [goSlots]
  | cons u us ih =>
    simp [goSlots, ih, or_and_right]
    aesop

private theorem mem_slotList (D : Fin n → ℕ) (v i : Fin n) :
    Sum.inr (v, i) ∈ slotList D ↔ (i : ℕ) < D v := by
  simp [slotList, mem_goSlots]

private theorem length_filter_finRange (d : ℕ) (hd : d ≤ n) :
    ((List.finRange n).filter fun i : Fin n => (i : ℕ) < d).length = d := by
  let f : Fin d → Fin n := fun i => ⟨i, lt_of_lt_of_le i.isLt hd⟩
  have hf : Function.Injective f := fun i j h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have hfin : ((List.finRange n).filter fun i : Fin n => (i : ℕ) < d).toFinset =
      Finset.univ.image f := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_image, Finset.mem_univ]
    constructor
    · intro hi
      exact ⟨⟨i, of_decide_eq_true hi⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact decide_eq_true x.isLt
  have hnodup := (List.nodup_finRange n).filter (fun i : Fin n => (i : ℕ) < d)
  rw [← List.toFinset_card_of_nodup hnodup, hfin, Finset.card_image_of_injective _ hf,
    Finset.card_univ, Fintype.card_fin]

private theorem length_goSlots (D : Fin n → ℕ) (hD : ∀ v, D v ≤ n) (vs : List (Fin n)) :
    (goSlots D vs).length = (vs.map D).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [goSlots, List.length_append, List.length_map, List.map_cons, List.sum_cons, ih]
    rw [length_filter_finRange _ (hD v)]

private theorem length_slotList (D : Fin n → ℕ) (hD : ∀ v, D v ≤ n) :
    (slotList D).length = ∑ v, D v := by
  rw [slotList, length_goSlots D hD]
  simpa [List.toFinset_finRange] using
    (List.sum_toFinset (f := D) (List.nodup_finRange n)).symm

/-- Cost at most n+b on every oracle, valid or otherwise. -/
noncomputable def readArrayProg {O : Type} (b : ℕ) (timeout : O)
    (finish : ArrayTranscript n C → O) : Prog (ArrayQuery n) (ArrayAnswer n C) O :=
  scan (fun _ => none) (fun d =>
    let slots := slotList (answerDegree d)
    if slots.length ≤ b then scan d (fun tr => .ret (finish tr)) slots else .ret timeout)
      (degreeList n)

theorem readArrayProg_budget_le {O : Type} (b : ℕ) (timeout : O)
    (finish : ArrayTranscript n C → O) :
    (readArrayProg b timeout finish).budget ≤ n + b := by
  unfold readArrayProg
  have hlen : (degreeList n).length = n := by simp [degreeList]
  refine le_trans (budget_scan_le _ _ _ (B := b) ?_) (by simp [hlen])
  intro d
  dsimp only
  split
  · rename_i h
    exact (budget_scan_le _ _ _ (B := 0) (fun _ => le_rfl)).trans (by simpa using h)
  · exact Nat.zero_le b

/-- The transcript stores all degrees and the occupied slots, with no padded-slot reads. -/
def actualTranscript (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) :
    ArrayTranscript n C
  | .inl v => some (arrayRead code G nb (.inl v))
  | .inr (v, i) => if (i : ℕ) < G.deg v then some (arrayRead code G nb (.inr (v, i))) else none

private theorem answerDegree_fill (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) :
    answerDegree (fill (arrayRead code G nb) (fun _ => none) (degreeList n)) = G.deg := by
  funext v
  simp [answerDegree, fill_apply, degreeList, arrayRead, degAnswer]

private theorem answerDegree_le (a : ArrayTranscript n C) (v : Fin n) :
    answerDegree a v ≤ n := by
  unfold answerDegree
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact Nat.zero_le _

/-- Scan only the ordinary degrees, then run an arbitrary input-independent
continuation. The continuation also receives a size proof for malformed transcripts. -/
noncomputable def degreeScanProg {O : Type}
    (k : (d : Fin n → ℕ) → (∀ v, d v ≤ n) → Prog (ArrayQuery n) (ArrayAnswer n C) O) :
    Prog (ArrayQuery n) (ArrayAnswer n C) O :=
  scan (fun _ => none) (fun a => k (answerDegree a) (answerDegree_le a)) (degreeList n)

theorem degreeScanProg_budget_le {O : Type}
    (k : (d : Fin n → ℕ) → (∀ v, d v ≤ n) → Prog (ArrayQuery n) (ArrayAnswer n C) O)
    {b : ℕ} (hb : ∀ d hd, (k d hd).budget ≤ b) :
    (degreeScanProg k).budget ≤ n + b := by
  unfold degreeScanProg
  exact (budget_scan_le _ _ _ (fun a => hb (answerDegree a) (answerDegree_le a))).trans
    (by simp [degreeList])

theorem degreeScanProg_law_actual {O : Type} [DecidableEq O]
    (k : (d : Fin n → ℕ) → (∀ v, d v ≤ n) → Prog (ArrayQuery n) (ArrayAnswer n C) O)
    (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) (hD : ∀ v, G.deg v ≤ n) (o : O) :
    (degreeScanProg k).law (arrayRead code G nb) o =
      (k G.deg hD).law (arrayRead code G nb) o := by
  unfold degreeScanProg
  rw [law_scan]
  let f : ArrayTranscript n C := fill (arrayRead code G nb) (fun _ => none) (degreeList n)
  have h : (⟨answerDegree f, answerDegree_le f⟩ : {d : Fin n → ℕ // ∀ v, d v ≤ n}) =
      ⟨G.deg, hD⟩ := Subtype.ext (answerDegree_fill code G nb)
  exact congrArg (fun d : {d : Fin n → ℕ // ∀ v, d v ≤ n} =>
    (k d.val d.property).law (arrayRead code G nb) o) h

private theorem fill_actualTranscript (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n) :
    fill (arrayRead code G nb) (fill (arrayRead code G nb) (fun _ => none) (degreeList n))
      (slotList G.deg) = actualTranscript code G nb := by
  funext q
  rcases q with v | ⟨v, i⟩
  · have hn (vs : List (Fin n)) : Sum.inl v ∉ goSlots G.deg vs := by
      induction vs with
      | nil => simp [goSlots]
      | cons w ws ih => simp [goSlots, ih]
    simp [fill_apply, actualTranscript, degreeList, slotList, hn]
  · simp [fill_apply, actualTranscript, mem_slotList, degreeList]

theorem readArrayProg_law_actual {O : Type} [DecidableEq O] (b : ℕ) (timeout : O)
    (finish : ArrayTranscript n C → O)
    (code : ℚ → C) (G : WGraph (Fin n)) (nb : NbrTable n)
    (hb : ∑ v, G.deg v ≤ b) (o : O) :
    (readArrayProg b timeout finish).law (arrayRead code G nb) o =
      if o = finish (actualTranscript code G nb) then 1 else 0 := by
  unfold readArrayProg
  rw [law_scan]
  dsimp only
  rw [answerDegree_fill, ite_eq_left]
  · rw [law_scan, fill_actualTranscript]
    rfl
  · rwa [length_slotList _ (fun v => Nat.le_of_lt_succ (G.deg_lt_succ v))]

private theorem weight_eq_of_actualTranscript_eq (code : ℚ → C) (dec : C → ℚ)
    {G H : WGraph (Fin n)} {nbG nbH : NbrTable n}
    (hnG : IsNbrTable G nbG) (hnH : IsNbrTable H nbH)
    (hdG : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hdH : ∀ u v, 0 < H.w u v → dec (code (H.w u v)) = H.w u v)
    (he : actualTranscript code G nbG = actualTranscript code H nbH) :
    G.w = H.w := by
  have copy {G H : WGraph (Fin n)} {ng nh : NbrTable n}
      (hg : IsNbrTable G ng) (hh : IsNbrTable H nh)
      (hdg : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
      (hdh : ∀ u v, 0 < H.w u v → dec (code (H.w u v)) = H.w u v)
      (heq : actualTranscript code G ng = actualTranscript code H nh)
      (u v : Fin n) (hp : 0 < G.w u v) : G.w u v = H.w u v := by
    obtain ⟨i, hi⟩ := hg.surjective u v (by simpa [WGraph.nbrs] using hp)
    have hdeg : (i : ℕ) < G.deg u := (hg.isSome_iff u i).mp (by simp [hi])
    have hslot := congrFun heq (Sum.inr (u, i))
    simp only [actualTranscript, hdeg, ite_true, arrayRead, hi, Option.map_some] at hslot
    by_cases hgd : (i : ℕ) < H.deg u
    · simp only [hgd, ite_true, Option.some.injEq, Sum.inr.injEq] at hslot
      cases hva : nh u i with
      | none => simp [hva] at hslot
      | some v' =>
        have ep : (v, code (G.w u v)) = (v', code (H.w u v')) := by
          simpa [hva] using hslot
        obtain ⟨ev, ec⟩ := Prod.mk.inj ep
        subst v'
        have hhpos : 0 < H.w u v := by
          simpa [WGraph.nbrs] using hh.mem_nbrs u i v hva
        rw [← hdg u v hp, ← hdh u v hhpos, ec]
    · simp [hgd] at hslot
  funext u v
  by_cases hp : 0 < G.w u v
  · exact copy hnG hnH hdG hdH he u v hp
  · by_cases hH : 0 < H.w u v
    · exact (copy hnH hnG hdH hdG he.symm u v hH).symm
    · exact (le_antisymm (le_of_not_gt hp) (G.nonneg u v)).trans
        (le_antisymm (le_of_not_gt hH) (H.nonneg u v)).symm

/-- A finite code for the exact value: sum one decoded weight per oriented crossing edge. -/
abbrev CutValueCode (n : ℕ) (C : Type) := Finset (Fin n × Fin n × C)

/-- Finite joint output. The first component is the minimizing source shore. -/
abbrev JointSTAnswer (n : ℕ) (C : Type) := Finset (Fin n) × CutValueCode n C

def decodeCutValue (dec : C → ℚ) (c : CutValueCode n C) : ℚ :=
  ∑ e ∈ c, dec e.2.2

def valueCodeOf (code : ℚ → C) (G : WGraph (Fin n)) (S : Finset (Fin n)) :
    CutValueCode n C :=
  ((S ×ˢ Sᶜ).filter fun e => 0 < G.w e.1 e.2).image
    fun e => (e.1, e.2, code (G.w e.1 e.2))

theorem decode_valueCodeOf (code : ℚ → C) (dec : C → ℚ) (G : WGraph (Fin n))
    (hd : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) (S : Finset (Fin n)) :
    decodeCutValue dec (valueCodeOf code G S) = cutWeight G S := by
  unfold decodeCutValue valueCodeOf cutWeight
  rw [Finset.sum_image]
  · rw [← Finset.sum_product']
    have hz (e : Fin n × Fin n) (he : ¬0 < G.w e.1 e.2) : G.w e.1 e.2 = 0 :=
      le_antisymm (le_of_not_gt he) (G.nonneg _ _)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : 0 < G.w e.1 e.2
    · simp [he, hd _ _ he]
    · simp [hz _ he]
  · intro u _ v _ h
    exact Prod.ext (congrArg (fun x : Fin n × Fin n × C => x.1) h)
      (congrArg (fun x : Fin n × Fin n × C => x.2.1) h)

private def HasEncodedWeights (code : ℚ → C) (dec : C → ℚ) (G : WGraph (Fin n)) : Prop :=
  ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v

/-- Offline decoding on witnessed transcripts, with a harmless default on invalid ones. -/
noncomputable def finishReadAll (code : ℚ → C) (dec : C → ℚ) (s t : Fin n)
    (hst : s ≠ t) (tr : ArrayTranscript n C) : JointSTAnswer n C := by
  classical
  exact if h : ∃ (G : WGraph (Fin n)) (nb : NbrTable n),
      IsNbrTable G nb ∧ HasEncodedWeights code dec G ∧ actualTranscript code G nb = tr then
    let G := h.choose
    let S := (exists_isMinSTShore G hst).choose
    (S, valueCodeOf code G S)
  else (∅, ∅)

theorem finishReadAll_correct (code : ℚ → C) (dec : C → ℚ)
    {s t : Fin n} (hst : s ≠ t) (G : WGraph (Fin n)) (nb : NbrTable n)
    (hn : IsNbrTable G nb) (hd : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) :
    let o := finishReadAll code dec s t hst (actualTranscript code G nb)
    IsMinSTShore G s t o.1 ∧ IsValueOutput (decodeCutValue dec) G s t o.2 := by
  classical
  intro o
  have hex : ∃ (H : WGraph (Fin n)) (nh : NbrTable n),
      IsNbrTable H nh ∧ HasEncodedWeights code dec H ∧
        actualTranscript code H nh = actualTranscript code G nb := ⟨G, nb, hn, hd, rfl⟩
  have hh := hex.choose_spec.choose_spec
  have ew := weight_eq_of_actualTranscript_eq code dec hh.1 hn hh.2.1 hd hh.2.2
  have eqG : hex.choose = G := by
    generalize hE : hex.choose = H at ew ⊢
    cases H
    cases G
    cases ew
    rfl
  dsimp [o, finishReadAll]
  rw [dite_eq_left hex]
  dsimp only
  have hm := (exists_isMinSTShore hex.choose hst).choose_spec
  let S := (exists_isMinSTShore hex.choose hst).choose
  let c := valueCodeOf code hex.choose S
  have correct : IsMinSTShore hex.choose s t S ∧
      IsValueOutput (decodeCutValue dec) hex.choose s t c :=
    ⟨hm, (decode_valueCodeOf code dec hex.choose hh.2.1 S).trans
      (isMinSTShore_iff.mp hm).2⟩
  exact Eq.mp (congrArg (fun H => IsMinSTShore H s t S ∧
    IsValueOutput (decodeCutValue dec) H s t c) eqG) correct

theorem degreeSum (G : WGraph (Fin n)) :
    ∑ v, G.deg v = 2 * G.edges.card := by
  let L : SimpleGraph (Fin n) :=
    { Adj := fun u v => 0 < G.w u v
      symm := ⟨fun u v h => by simpa only [G.symm u v] using h⟩
      loopless := ⟨fun v h => by simp [G.loopless v] at h⟩ }
  let _ : DecidableRel L.Adj := fun u v => inferInstanceAs (Decidable (0 < G.w u v))
  have hdeg v : L.degree v = G.deg v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  have hE : L.edgeFinset = G.edges := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [L, WGraph.edges]
  rw [← hE, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [hdeg]

/-- One fixed algorithm, arbitrary valid row order, and probability one for the joint
exact answer. The budget also covers m=0 and does not depend on weight precision. -/
theorem exists_exact_readAll (code : ℚ → C) (dec : C → ℚ) (m : ℕ)
    {s t : Fin n} (hst : s ≠ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QAlg (ArrayQuery n) (ArrayAnswer n C) (JointSTAnswer n C) W),
      ∀ (G : WGraph (Fin n)) (nb : NbrTable n),
        IsNbrTable G nb → G.edges.card = m →
        (∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v) →
        ∃ o, IsMinSTShore G s t o.1 ∧ IsValueOutput (decodeCutValue dec) G s t o.2 ∧
          A.prob (arrayRead code G nb) (n + 2 * m) o = 1 := by
  let finish := finishReadAll code dec s t hst
  let p := readArrayProg (2 * m) (∅, ∅) finish
  have hle : p.budget ≤ n + 2 * m := readArrayProg_budget_le _ _ _
  obtain ⟨W, hW, hEq, A, hA⟩ := p.realizes
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨CtrlWork (ArrayQuery n) W, inferInstance, inferInstance, padAlg A p.budget k, ?_⟩
  intro G nb hn hm hd
  let o := finish (actualTranscript code G nb)
  have ho := finishReadAll_correct code dec hst G nb hn hd
  refine ⟨o, ho.1, ho.2, ?_⟩
  rw [hk, padAlg_prob]
  have hx : A.prob (arrayRead code G nb) p.budget o = p.law (arrayRead code G nb) o :=
    hA _ _
  rw [hx]
  have hb : ∑ v, G.deg v ≤ 2 * m := by rw [degreeSum, hm]
  rw [readArrayProg_law_actual _ _ _ _ _ _ hb]
  simp [o]

end Array
end QuantumQueryProblems.MinimumSTCut.Upper
