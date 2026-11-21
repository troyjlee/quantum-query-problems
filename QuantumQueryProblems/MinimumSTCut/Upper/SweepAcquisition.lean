import QuantumQueryProblems.MinimumSTCut.Upper.PhysicalAcquisition
import QuantumQueryProblems.MinimumSTCut.Upper.FiniteBank
import QuantumQueryProblems.MinimumSTCut.Upper.SweepCredit
import QuantumQueryProblems.MinimumSTCut.Upper.IncidenceLedger

set_option linter.style.header false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! Sequential physical acquisitions with the masks frozen across the whole band. -/

namespace QuantumQueryProblems.MinimumSTCut.Upper
open MinimumCut MinimumCut.Upper QuantumQueryComplexity Finset
open scoped BigOperators

private theorem supported_seq {ι σ A B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype A] [DecidableEq A] [DecidableEq B]
    (p : Prog ι σ A) (k : A → Prog ι σ B) (x : ι → σ) (b : B)
    (h : 0 < (seqProg k p).law x b) :
    ∃ a, 0 < p.law x a ∧ 0 < (k a).law x b := by
  rw [seqProg_law] at h
  by_contra! hn
  have hz (a : A) : p.law x a * (k a).law x b = 0 := by
    by_cases ha : 0 < p.law x a
    · rw [le_antisymm (hn a ha) (Prog.law_nonneg x _ _), mul_zero]
    · rw [le_antisymm (le_of_not_gt ha) (Prog.law_nonneg x _ _), zero_mul]
  simp [hz] at h

private theorem failureMass_le_of_one_good {ι σ A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype A] [DecidableEq A]
    (x : ι → σ) (p : Prog ι σ A) (g : A → Prop) (a : A) (ha : g a) :
    failureMass x p g ≤ 1 - p.law x a := by
  classical
  unfold failureMass
  have H : (∑ b, if g b then 0 else p.law x b) ≤
      ∑ b, if b = a then 0 else p.law x b := by
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : b = a
    · simp [hb, ha]
    · by_cases hg : g b
      · simpa [hb,hg] using Prog.law_nonneg x p b
      · simp [hb,hg]
  calc
    _ ≤ _ := H
    _ = _ := by
      have H' : (∑ b, if b = a then 0 else p.law x b) + p.law x a = 1 := by
        rw [← p.sum_law x]
        have hh : (∑ b, if b = a then p.law x b else 0) = p.law x a := by simp
        conv_lhs => rw [← hh, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b = a <;> simp [hb]
      linarith

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- Recode only positive bank weights. This forgets irrelevant zero records. -/
noncomputable def recodeDelta (code : ℚ → C) (D : EdgeBank (Fin n)) :
    CodedBank (Fin n) C :=
  fun e => (D.record e).bind fun w => if 0 < w then some (code w) else none

private theorem recodeDelta_decode (code : ℚ → C) (dec : C → ℚ)
    (D : EdgeBank (Fin n)) (hpos : ∀ e w, D.record e = some w → 0 < w)
    (hcode : ∀ e w, D.record e = some w → dec (code w) = w) :
    (recodeDelta code D).decode dec = D := by
  have hinj : Function.Injective (@EdgeBank.record (Fin n)) := by
    intro a b hb
    cases a; cases b; congr
  apply hinj
  funext e
  cases hr : D.record e with
  | none => simp [CodedBank.decode, recodeDelta, hr]
  | some w =>
    have hp := hpos e w hr
    have hn : ¬ e.IsDiag := by
      induction e using Sym2.ind with
      | _ u v =>
        intro hag
        have h := Sym2.mk_isDiag_iff.mp hag
        subst v
        have hh := D.loopless u
        rw [hr] at hh
        exact (ne_of_gt hp) hh
    simp [CodedBank.decode, recodeDelta, hn, hr, hp, hcode e w hr, max_eq_right hp.le]

private theorem acquisition_record_positive (dec : C → ℚ) (d : Fin n → ℕ)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n)) (j h : ℕ)
    (R : Finset (BucketSlot d h × ArrayAnswer n C)) :
    ∀ e w, (acquisitionDelta dec d B old next j R).record e = some w → 0 < w := by
  intro e w he
  simp only [acquisitionDelta] at he
  split at he
  · rename_i hh
    obtain ⟨r, _, hr⟩ := hh.choose_spec
    unfold acquisitionRecord at hr
    cases hm : slotMask dec d (acquireKeep d B old next j) r.1.1.val r.2 with
    | none => simp [hm] at hr
    | some ans =>
      obtain ⟨v,u,c⟩ := ans
      simp only [hm, Option.bind_some] at hr
      split at hr
      · rename_i hp
        have h := (Prod.mk.inj (Option.some.inj hr)).2.trans (Option.some.inj he)
        exact h ▸ hp.2
      · contradiction
  · contradiction

private theorem recode_acquisition_exact (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n)) (j h : ℕ)
    (R : Finset (BucketSlot G.deg h × ArrayAnswer n C))
    (hD : (acquisitionDelta dec G.deg B old next j R).ExactFor G) :
    let D := acquisitionDelta dec G.deg B old next j R
    (recodeDelta code D).ExactFor dec G ∧ (recodeDelta code D).decode dec = D := by
  dsimp only
  let D := acquisitionDelta dec G.deg B old next j R
  have hpos := acquisition_record_positive dec G.deg B old next j h R
  have hcode (e : Sym2 (Fin n)) (w : ℚ) (hw : D.record e = some w) :
      dec (code w) = w := by
    have hh := hD _ _ hw
    rw [← hh]
    induction e using Sym2.ind with
    | _ u v =>
      rw [WGraph.wPair_mk] at *
      exact hdec _ _ (hh ▸ hpos _ _ hw)
  refine ⟨?_, recodeDelta_decode code dec D hpos hcode⟩
  intro e c hc
  unfold recodeDelta at hc
  change (D.record e).bind _ = some c at hc
  cases he : D.record e with
  | none => simp [he] at hc
  | some w =>
    have h := Option.some.inj (show some (code w) = some c from by
      simpa only [he, Option.bind_some, ite_eq_left (hpos e w he)] using hc)
    rw [← h, hcode e w he]
    exact hD _ _ he


def sweepBucketCap (d : Fin n → ℕ) (K b : ℕ) : ℕ :=
  acquisitionCap n K (Fintype.card (BucketSlot d (2 ^ b))) (2 ^ b)

noncomputable def sweepBucketCost (d : Fin n → ℕ) (K repeats b : ℕ) : ℕ :=
  4 * repeats * enumBudget (Fintype.card (BucketSlot d (2 ^ b))) (sweepBucketCap d K b)
    + sweepBucketCap d K b

noncomputable def bucketAcqProg (dec : C → ℚ) (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) (b : ℕ) :
    Prog (ArrayQuery n) (ArrayAnswer n C)
      (Option (Finset (BucketSlot d (2 ^ b) × ArrayAnswer n C))) :=
  (exists_physicalAcquisition dec d hd B old next j (2 ^ b) K repeats hs).choose

/-- Extend the collected coded delta, while the acquisition mark itself continues
to refer to the rational bank and partitions frozen before the first bucket. -/
noncomputable def bucketAcqStage (code : ℚ → C) (dec : C → ℚ)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) (b : ℕ) (S : CodedBank (Fin n) C) :
    Prog (ArrayQuery n) (ArrayAnswer n C) (CodedBank (Fin n) C) :=
  seqProg (fun
    | none => .ret S
    | some R => .ret (S.merge (recodeDelta code (acquisitionDelta dec d B old next j R))))
    (bucketAcqProg dec d hd B old next j K repeats hs b)

theorem bucketAcqStage_budget_le (code : ℚ → C) (dec : C → ℚ)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) (b : ℕ) (S : CodedBank (Fin n) C) :
    (bucketAcqStage code dec d hd B old next j K repeats hs b S).budget ≤
      sweepBucketCost d K repeats b := by
  unfold bucketAcqStage
  have H := seqProg_budget_le (C := 0) (bucketAcqProg dec d hd B old next j K repeats hs b)
    (fun | none => .ret S
         | some R => .ret (S.merge (recodeDelta code (acquisitionDelta dec d B old next j R))))
    (by intro o; cases o <;> exact le_rfl)
  refine (Nat.le_trans (m := (bucketAcqProg dec d hd B old next j K repeats hs b).budget)
    (by simpa only [Nat.add_zero] using H) ?_)
  exact
    (exists_physicalAcquisition dec d hd B old next j (2 ^ b) K repeats hs).choose_spec.1

/-- Mono under addition of an exact decoded delta. -/
private theorem bankExtends_trans {A B D : EdgeBank (Fin n)}
    (hab : BankExtends A B) (hbd : BankExtends B D) : BankExtends A D :=
  fun e w he => hab e w (hbd e w he)

private theorem credit_reserve_public {D P M cap : ℕ}
    (h : PeelingCredit D P M) : PeelingCredit D P (M + cap) :=
  peelingCredit_acquire h (by omega)

open scoped Classical in
theorem bucketAcqStage_support (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) (b : ℕ) (S T : CodedBank (Fin n) C)
    (hS : S.ExactFor dec G) (hB : B.ExactFor G)
    (Rdone : Finset (Fin n)) {D M : ℕ}
    (hcred : PeelingCredit D
      (liveIncidences (bankIncidences (mergeBank B (S.decode dec))) Rdone).card M)
    (H : 0 < (bucketAcqStage code dec G.deg hd B old next j K repeats hs b S).law
      (arrayRead code G nb) T) :
    T.ExactFor dec G ∧ BankExtends (T.decode dec) (S.decode dec) ∧
      PeelingCredit D
        (liveIncidences (bankIncidences (mergeBank B (T.decode dec))) Rdone).card
        (M + sweepBucketCap G.deg K b) := by
  classical
  unfold bucketAcqStage at H
  obtain ⟨o,ho,ht⟩ := supported_seq _ _ _ _ H
  have hp := (exists_physicalAcquisition dec G.deg hd B old next j (2 ^ b)
    K repeats hs).choose_spec.2 G nb rfl hnb code hdec
  cases o with
  | none =>
    have he : T = S := by
      by_contra hn
      simp [Prog.law, hn] at ht
    subst T
    exact ⟨hS, fun _ _ h => h, credit_reserve_public hcred⟩
  | some recs =>
    let Δ := acquisitionDelta dec G.deg B old next j recs
    let E := recodeDelta code Δ
    have he : T = S.merge E := by
      by_contra hn
      simp [Prog.law, E, Δ, hn] at ht
    subst T
    obtain ⟨_, hΔ, _, hcap⟩ := hp.1 recs (by
      unfold bucketAcqProg at ho
      convert ho using 2)
    have hh := recode_acquisition_exact code dec hdec B old next j _ recs hΔ
    change E.ExactFor dec G ∧ E.decode dec = Δ at hh
    refine ⟨CodedBank.exactFor_merge hS hh.1, ?_, ?_⟩
    · rw [CodedBank.decode_merge]
      exact mergeBank_extends _ _
    · rw [CodedBank.decode_merge, hh.2]
      have ha : mergeBank B (mergeBank (S.decode dec) Δ) =
          mergeBank (mergeBank B (S.decode dec)) Δ := by
        have hinj : Function.Injective (@EdgeBank.record (Fin n)) := by
          intro a b h
          cases a; cases b; congr
        apply hinj
        funext e
        cases h : B.record e <;> simp [mergeBank, h]
      rw [ha]
      exact bankPeelingCredit_merge_acquisition G _ Δ Rdone
        (mergeBank_exact G hB (CodedBank.decode_exact hS)) hΔ hcap hcred


/-- All marks in buckets below `b` are present in the accumulated delta. -/
def SweepAcqGood (G : WGraph (Fin n)) (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (dec : C → ℚ) (j b : ℕ) (S : CodedBank (Fin n) C) : Prop :=
  ∀ a < b, ∀ e ∈ bandMarks G B old next j (2 ^ a), ((S.decode dec).record e).isSome

open scoped Classical in
theorem bucketAcqStage_failure_le (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) (b : ℕ) (S : CodedBank (Fin n) C)
    (hS : SweepAcqGood G B old next dec j b S)
    (hcap : (bandMarks G B old next j (2 ^ b)).card ≤ sweepBucketCap G.deg K b) :
    failureMass (arrayRead code G nb)
      (bucketAcqStage code dec G.deg hd B old next j K repeats hs b S)
      (SweepAcqGood G B old next dec j (b + 1)) ≤ (1 / 2 : ℝ) ^ repeats := by
  classical
  let p := bucketAcqProg dec G.deg hd B old next j K repeats hs b
  let x := arrayRead code G nb
  let k : Option (Finset (BucketSlot G.deg (2 ^ b) × ArrayAnswer n C)) →
      Prog (ArrayQuery n) (ArrayAnswer n C) (CodedBank (Fin n) C) :=
    fun o => match o with
      | none => Prog.ret S
      | some R => Prog.ret (S.merge (recodeDelta code (acquisitionDelta dec G.deg B old next j R)))
  let good := SweepAcqGood G B old next dec j (b + 1)
  have hp := (exists_physicalAcquisition dec G.deg hd B old next j (2 ^ b)
    K repeats hs).choose_spec.2 G nb rfl hnb code hdec
  obtain ⟨R, hl, hmarks⟩ := hp.2 hcap
  have hl' : 1 - (1 / 2 : ℝ) ^ repeats ≤ p.law x (some R) := by
    unfold p bucketAcqProg x
    convert hl using 2
  have hsmall : (1 / 2 : ℝ) ^ repeats < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpos : 0 < p.law x (some R) := by linarith
  have hΔ := (hp.1 R (by unfold p bucketAcqProg x at hpos; convert hpos using 2)).2.1
  let Δ := acquisitionDelta dec G.deg B old next j R
  let E := recodeDelta code Δ
  have he := (recode_acquisition_exact code dec hdec B old next j _ R hΔ).2
  change E.decode dec = Δ at he
  have hg : good (S.merge E) := by
    intro a ha e hmark
    rw [CodedBank.decode_merge, he]
    by_cases hab : a = b
    · subst a
      exact mergeBank_covers_delta _ _ _ (hmarks _ hmark)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hS a (by omega) e hmark)
      simp [(mergeBank_extends _ _) _ _ hw]
  have hf := failureMass_seq_le x p k (G := fun o => o = some R) (H := good)
    (ε := 0) le_rfl (by
      intro o ho
      subst o
      exact (failureMass_ret _ _ _ hg).le)
  unfold bucketAcqStage
  have hm := failureMass_le_of_one_good x p (fun o => o = some R) (some R) rfl
  have hh : failureMass x (seqProg k p) good ≤ (1 / 2 : ℝ) ^ repeats := by linarith
  convert hh using 2
  congr 1
  funext a
  cases a <;> rfl

/-- All degree buckets of a band are acquired against the same frozen masks. -/
noncomputable def sweepAcqProg (code : ℚ → C) (dec : C → ℚ)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) :
    Prog (ArrayQuery n) (ArrayAnswer n C) (CodedBank (Fin n) C) :=
  runStages (bucketAcqStage code dec d hd B old next j K repeats hs)
    0 (bandCountBase n) CodedBank.empty

def sweepAcqCap (d : Fin n → ℕ) (K : ℕ) : ℕ :=
  ∑ b ∈ range (bandCountBase n), sweepBucketCap d K b

noncomputable def sweepAcqCost (d : Fin n → ℕ) (K repeats : ℕ) : ℕ :=
  ∑ b ∈ range (bandCountBase n), sweepBucketCost d K repeats b

theorem sweepAcqProg_budget_le (code : ℚ → C) (dec : C → ℚ)
    (d : Fin n → ℕ) (hd : ∀ v, d v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats) :
    (sweepAcqProg code dec d hd B old next j K repeats hs).budget ≤ sweepAcqCost d K repeats := by
  unfold sweepAcqProg sweepAcqCost
  simpa only [Nat.zero_add] using runStages_budget_le
    (bucketAcqStage code dec d hd B old next j K repeats hs) (sweepBucketCost d K repeats)
    (bucketAcqStage_budget_le code dec d hd B old next j K repeats hs)
    0 (bandCountBase n) CodedBank.empty

open scoped Classical in
theorem sweepAcqProg_failure_le (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats)
    (hcap : ∀ b < bandCountBase n,
      (bandMarks G B old next j (2 ^ b)).card ≤ sweepBucketCap G.deg K b) :
    failureMass (arrayRead code G nb)
      (sweepAcqProg code dec G.deg hd B old next j K repeats hs)
      (SweepAcqGood G B old next dec j (bandCountBase n)) ≤
      (bandCountBase n : ℝ) * (1 / 2 : ℝ) ^ repeats := by
  classical
  -- Outside the executed range, use a unit error allowance.
  let ε := fun b => if b < bandCountBase n then (1 / 2 : ℝ) ^ repeats else 1
  have hn (b : ℕ) : 0 ≤ ε b := by
    unfold ε
    split <;> positivity
  have hstep (b : ℕ) (S : CodedBank (Fin n) C) (hS : SweepAcqGood G B old next dec j b S) :
      failureMass (arrayRead code G nb)
        (bucketAcqStage code dec G.deg hd B old next j K repeats hs b S)
        (SweepAcqGood G B old next dec j (b + 1)) ≤ ε b := by
    by_cases hb : b < bandCountBase n
    · simpa [ε, hb] using
        bucketAcqStage_failure_le code dec hnb hdec hd B old next j K repeats hs b S hS (hcap _ hb)
    · simpa [ε,hb] using
        failureMass_le_one (arrayRead code G nb)
          (bucketAcqStage code dec G.deg hd B old next j K repeats hs b S)
          (SweepAcqGood G B old next dec j (b + 1))
  have h := runStages_failure_le _ (SweepAcqGood G B old next dec j) ε
    (arrayRead code G nb) hn hstep 0 (bandCountBase n) (CodedBank.empty : CodedBank (Fin n) C) (by
      intro b hb; omega)
  have he : ∑ b ∈ range (bandCountBase n), ε (0 + b) =
      (bandCountBase n : ℝ) * (1 / 2 : ℝ) ^ repeats := by
    simp only [Nat.zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ) ^ repeats)
      (fun b hb => ite_eq_left (Finset.mem_range.mp hb))]
    simp
  rw [he] at h
  unfold sweepAcqProg
  rw [Nat.zero_add] at h
  convert h using 2


open scoped Classical in
private theorem runAcq_support (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats)
    (b k : ℕ) (S T : CodedBank (Fin n) C) (hS : S.ExactFor dec G) (hB : B.ExactFor G)
    (Rdone : Finset (Fin n)) {D M : ℕ}
    (hcredit : PeelingCredit D
      (liveIncidences (bankIncidences (mergeBank B (S.decode dec))) Rdone).card M)
    (H : 0 < (runStages (bucketAcqStage code dec G.deg hd B old next j K repeats hs)
      b k S).law (arrayRead code G nb) T) :
    T.ExactFor dec G ∧ BankExtends (T.decode dec) (S.decode dec) ∧
      PeelingCredit D
        (liveIncidences (bankIncidences (mergeBank B (T.decode dec))) Rdone).card
        (M + ∑ a ∈ range k, sweepBucketCap G.deg K (b + a)) := by
  classical
  induction k generalizing b M S with
  | zero =>
    have he : T = S := by
      by_contra hn
      simp [runStages, Prog.law, hn] at H
    subst T
    exact ⟨hS, fun _ _ h => h, by simpa using hcredit⟩
  | succ k ih =>
    unfold runStages at H
    obtain ⟨Q, hQ, hT⟩ := supported_seq _ _ _ _ H
    obtain ⟨hQe, hExt, hc⟩ :=
      bucketAcqStage_support code dec hnb hdec hd B old next j K repeats hs b S Q hS hB
        Rdone hcredit (by convert hQ using 2)
    obtain ⟨hTe, hExt', hc'⟩ := ih (b + 1) Q hQe hc (by convert hT using 2)
    refine ⟨hTe, bankExtends_trans hExt' hExt, ?_⟩
    rw [Finset.sum_range_succ']
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hc'

open scoped Classical in
/-- The actual merged frozen bank is safe on every supported output, not only
on the high-probability event used for complete coverage. -/
theorem sweepAcqProg_support (code : ℚ → C) (dec : C → ℚ)
    {G : WGraph (Fin n)} {nb : NbrTable n} (hnb : IsNbrTable G nb)
    (hdec : ∀ u v, 0 < G.w u v → dec (code (G.w u v)) = G.w u v)
    (hd : ∀ v, G.deg v ≤ n)
    (B : EdgeBank (Fin n)) (old next : Partition (Fin n))
    (j K repeats : ℕ) (hs : 1 ≤ repeats)
    (T : CodedBank (Fin n) C) (hB : B.ExactFor G)
    (Rdone : Finset (Fin n)) {D M : ℕ}
    (hcredit : PeelingCredit D (liveIncidences (bankIncidences B) Rdone).card M)
    (H : 0 < (sweepAcqProg code dec G.deg hd B old next j K repeats hs).law
      (arrayRead code G nb) T) :
    (mergeBank B (T.decode dec)).ExactFor G ∧ BankExtends (mergeBank B (T.decode dec)) B ∧
      PeelingCredit D (liveIncidences (bankIncidences (mergeBank B (T.decode dec))) Rdone).card
        (M + sweepAcqCap G.deg K) := by
  classical
  have he : CodedBank.ExactFor (CodedBank.empty : CodedBank (Fin n) C) dec G := by
    intro e w hw
    simp [CodedBank.empty] at hw
  have hmerge : mergeBank B ((CodedBank.empty : CodedBank (Fin n) C).decode dec) = B := by
    have hi : Function.Injective (@EdgeBank.record (Fin n)) := by
      intro a b h
      cases a; cases b; congr
    apply hi
    funext e
    have hh : ((CodedBank.empty : CodedBank (Fin n) C).decode dec).record e = none := by
      simp [CodedBank.decode, CodedBank.empty]
    simp [mergeBank, hh]
  have hc : PeelingCredit D
      (liveIncidences (bankIncidences (mergeBank B
        ((CodedBank.empty : CodedBank (Fin n) C).decode dec))) Rdone).card M := by
    rwa [hmerge]
  obtain ⟨ht, _, hc'⟩ := runAcq_support code dec hnb hdec hd B old next
    j K repeats hs 0 (bandCountBase n) CodedBank.empty T he hB Rdone hc (by
      unfold sweepAcqProg at H
      convert H using 2)
  exact ⟨mergeBank_exact G hB (CodedBank.decode_exact ht), mergeBank_extends _ _,
    by simpa [sweepAcqCap] using hc'⟩

theorem sweepAcqGood_coveredBefore {G : WGraph (Fin n)}
    {B : EdgeBank (Fin n)} {old next : Partition (Fin n)}
    (dec : C → ℚ) {j : ℕ} {T : CodedBank (Fin n) C}
    (hcoarse : Coarsens next old) (hprefix : CoveredBefore G B old j)
    (hgood : SweepAcqGood G B old next dec j (bandCountBase n) T) :
    CoveredBefore G (mergeBank B (T.decode dec)) next (j + 1) :=
  coveredBefore_merge_buckets hcoarse hprefix hgood

/-- Enumeration and the acquisition-funded peel queries share the public scale. -/
theorem sweepAcqCost_with_peel_le (d : Fin n → ℕ) (K repeats : ℕ)
    (hn : 0 < n) (hK : 1 ≤ K) (hs : 1 ≤ repeats) :
    sweepAcqCost d K repeats + 6 * sweepAcqCap d K ≤
      bandCountBase n * (294919 * repeats * (69 * n * (K.sqrt + 1))) := by
  unfold sweepAcqCost sweepAcqCap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ b ∈ range (bandCountBase n), 294919 * repeats * (69 * n * (K.sqrt + 1)) := by
      apply Finset.sum_le_sum
      intro b hb
      have hb' := (Finset.mem_range.mp hb)
      have hpow : (2 : ℕ) ^ b ≤ n :=
        ((Nat.lt_clog_iff_pow_lt (b := 2) (x := n) (y := b) (by decide)).mp hb').le
      exact acquisition_with_peel_budget n K (Fintype.card (BucketSlot d (2 ^ b))) (2 ^ b)
        repeats hn (bucketSlot_card_le d _) hpow hK hs
    _ = _ := by simp

end QuantumQueryProblems.MinimumSTCut.Upper
