import QuantumQueryProblems.StockTrading.PreopenedCache
import QuantumQueryProblems.StockTrading.FiniteRead

/-! Compile physical quote reads and raw tile requests into adaptive plans. -/

namespace QuantumQueryProblems.StockTrading.Preopened

open CacheTree QuantumQueryComplexity

noncomputable section

local instance {H : ℕ} : DecidableEq (RawTile (Fin (2 ^ H))) := Classical.decEq _

abbrev Reply (H : ℕ) := RawTile (Fin (2 ^ H)) ⊕ Quote
abbrev OpenCache (k d : ℕ) := {c : StockCache (k + d) // OpenThrough d c}

def emptyTile {H : ℕ} : RawTile (Fin (2 ^ H)) := ⟨WitnessScan.empty, WitnessScan.empty⟩
def emptyQuote : Quote := ⟨0, 0, false, false⟩

def replyRaw {H : ℕ} : Reply H → RawTile (Fin (2 ^ H))
  | .inl a => a
  | .inr _ => emptyTile

def replyQuote {H : ℕ} : Reply H → Quote
  | .inl _ => emptyQuote
  | .inr q => q

def rawReply {n H : ℕ} {σ : Type} (decode : σ → Quote) (a : Address)
    (x : Fin n → σ) : Reply H := .inl (addressOracle decode a x)

def dayReply {n H : ℕ} {σ : Type} (decode : σ → Quote) (i : Fin (2 ^ H))
    (x : Fin n → σ) : Reply H := .inr (paddedDecode decode (paddedLetters x i))

def inputMarket {n H : ℕ} {σ : Type} (decode : σ → Quote) (x : Fin n → σ) :
    Fin (2 ^ H) → Quote := paddedDecode decode ∘ paddedLetters x

theorem hasDual_rawReply {n H : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ H) (decode : σ → Quote) (a : Address) :
    HasDual (rawReply decode a (n := n) (H := H)) (placedRawCost a.2) :=
  (hasDual_addressOracle hn decode a).ofKer (by intro x y; simp [rawReply])

theorem hasDual_dayReply {n H : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (decode : σ → Quote) (i : Fin (2 ^ H)) : HasDual (dayReply decode i (n := n)) 2 := by
  by_cases hi : i.val < n
  · exact (hasDual_ofCoord (⟨i.val, hi⟩ : Fin n)
      (fun s => (Sum.inr (decode s) : Reply H))).ofEq
        (by intro x; simp [dayReply, paddedLetters, hi, paddedDecode])
  · apply HasDual.mono _ (by norm_num : (0 : ℝ) ≤ 2)
    exact hasDual_const (by intro x y; simp [dayReply, paddedLetters, hi])

def replayRaw {H : ℕ} (ds : List (Address × Reply H)) : Address → RawTile (Fin (2 ^ H)) :=
  recorded emptyTile (ds.map fun z => (z.1, replyRaw z.2))

theorem replayRaw_mem {n H : ℕ} {σ : Type} (decode : σ → Quote)
    (as : List Address) (x : Fin n → σ) {a : Address} (ha : a ∈ as) :
    replayRaw (H := H) (as.map fun b => (b, rawReply decode b x)) a = addressOracle decode a x := by
  simpa only [replayRaw, List.map_map, Function.comp_def, rawReply, replyRaw] using
    (recorded_of_mem (T := RawTile (Fin (2 ^ H))) emptyTile as
      (fun b => addressOracle decode b x) ha)

def rootChanges {H : ℕ} (i j : Fin (2 ^ H)) (u v : Quote) : List (Change Quote) :=
  [(localPath H i.val, u),(localPath H j.val, v)]

theorem rootChanges_eq {H : ℕ} (market : Fin (2 ^ H) → Quote) (i j : Fin (2 ^ H)) :
    rootChanges i j (market i) (market j) = dateRequests market ([], H) [i, j] := by
  simp [rootChanges, dateRequests, dateRequest, pathValue, i.isLt, j.isLt]

def openUpdate {k d : ℕ} (old : OpenCache k d) (ps : List (Change Quote))
    (raw : Address → RawTile (Fin (2 ^ (k + d)))) : OpenCache k d :=
  ⟨(refine raw (k + d) [] (some old.val) ps).1, openThrough_refine raw k d [] old.val ps old.2⟩

def initPlan {n k d : ℕ} {σ O : Type} (decode : σ → Quote)
    (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) :
    DescriptorPlan (Fin n) σ (Reply (k + d)) O :=
  DescriptorPlan.readAgenda (rawReply decode) (initialAgenda k d []) fun ds =>
    next ⟨preopen (replayRaw ds) k d [], openThrough_preopen _ _ _ _⟩

theorem initPlan_output {n k d : ℕ} {σ O : Type} (decode : σ → Quote)
    (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) (x : Fin n → σ) :
    ((initPlan decode next).trace x).2 =
      ((next ⟨preopen (fun a => addressOracle decode a x) k d [],
        openThrough_preopen _ _ _ _⟩).trace x).2 := by
  unfold initPlan
  rw [DescriptorPlan.readAgenda_trace]
  have he := preopen_congr (Q := Quote) k d [] (fun a ha => replayRaw_mem (H := k + d) decode _ x ha)
  simp only [he]

theorem initPlan_budget {n k d : ℕ} {σ O : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ (k + d)) (decode : σ → Quote) (c : ℝ)
    (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O)
    (hc : ∀ s, (next s).Budget c) :
    (initPlan decode next).Budget ((2:ℝ) ^ d * placedRawCost k + c) := by
  have hb := DescriptorPlan.readAgenda_budget (rawReply decode) (initialAgenda k d [])
    (fun ds => next ⟨preopen (replayRaw ds) k d [], openThrough_preopen _ _ _ _⟩)
    (placedRawCost ∘ Prod.snd) c (fun a _ => hasDual_rawReply hn decode a) (fun _ => hc _)
  rw [← List.map_map, initialAgenda_height_length, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hb
  exact hb

def updatePlan {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (old : OpenCache k d)
    (i j : Fin (2 ^ (k + d))) (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O) :
    DescriptorPlan (Fin n) σ (Reply (k + d)) O :=
  .ask (dayReply decode i) fun u =>
    .ask (dayReply decode j) fun v =>
      let ps := rootChanges i j (replyQuote u) (replyQuote v)
      DescriptorPlan.readAgenda (rawReply decode) (agenda (k + d) [] (some old.val) ps) fun ds =>
        next (openUpdate old ps (replayRaw ds))

theorem updatePlan_output {n k d : ℕ} {σ O : Type} (decode : σ → Quote) (old : OpenCache k d)
    (i j : Fin (2 ^ (k + d))) (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O)
    (x : Fin n → σ) :
    ((updatePlan decode old i j next).trace x).2 = ((next (openUpdate old
      (dateRequests (inputMarket decode x) ([], k + d) [i, j]) (fun a => addressOracle decode a x))).trace x).2 := by
  simp only [updatePlan, DescriptorPlan.trace, dayReply, replyQuote]
  rw [DescriptorPlan.readAgenda_trace]
  let ps := rootChanges i j (inputMarket decode x i) (inputMarket decode x j)
  have he := refine_congr (Q := Quote) (k + d) [] (some old.val) ps
    (fun a ha => replayRaw_mem (H := k + d) decode _ x ha)
  have he' : openUpdate old ps (replayRaw ((agenda (k + d) [] (some old.val) ps).map
      fun a => (a, rawReply decode a x))) = openUpdate old ps (fun a => addressOracle decode a x) :=
    Subtype.ext (congrArg Prod.fst he)
  change ((next (openUpdate old ps (replayRaw ((agenda (k + d) [] (some old.val) ps).map
    fun a => (a, rawReply decode a x))))).trace x).2 = _
  rw [he', show ps = _ from rootChanges_eq (inputMarket decode x) i j]

def overhead (H : ℕ) : ℝ := 10000000 * Real.sqrt ((H : ℝ) + 1)
def updateCost (k H : ℕ) : ℝ := 4 + 6 * overhead H * Real.sqrt 2 ^ k

theorem updatePlan_budget {n k d : ℕ} {σ O : Type} [Fintype σ] [DecidableEq σ]
    (hn : n ≤ 2 ^ (k + d)) (decode : σ → Quote) (old : OpenCache k d)
    (i j : Fin (2 ^ (k + d))) (next : OpenCache k d → DescriptorPlan (Fin n) σ (Reply (k + d)) O)
    (c : ℝ) (hc : ∀ s, (next s).Budget c) :
    (updatePlan decode old i j next).Budget (updateCost k (k + d) + c) := by
  have hsub (u v : Reply (k + d)) :
      let ps := rootChanges i j (replyQuote u) (replyQuote v)
      (DescriptorPlan.readAgenda (rawReply decode) (agenda (k + d) [] (some old.val) ps)
        (fun ds => next (openUpdate old ps (replayRaw ds)))).Budget
          (6 * overhead (k + d) * Real.sqrt 2 ^ k + c) := by
    dsimp only
    let ps := rootChanges i j (replyQuote u) (replyQuote v)
    let cost := fun a : Address => if a.2 ≤ k then placedRawCost a.2 else 0
    have hr a (ha : a ∈ agenda (k + d) [] (some old.val) ps) :
        HasDual (rawReply (H := k + d) (n := n) decode a) (cost a) := by
      rw [show cost a = placedRawCost a.2 by
        simp [cost, agenda_height_openThrough k d [] old.val ps old.2 a ha]]
      exact hasDual_rawReply hn decode a
    have hb := DescriptorPlan.readAgenda_budget (rawReply decode)
      (agenda (k + d) [] (some old.val) ps)
      (fun ds => next (openUpdate old ps (replayRaw ds))) cost c hr (fun _ => hc _)
    apply DescriptorPlan.Budget.mono hb
    apply add_le_add_left
    let q := fun h => if h ≤ k then placedRawCost h else 0
    have hG : 0 ≤ overhead (k + d) := by unfold overhead; positivity
    have hq h : q h ≤ overhead (k + d) * Real.sqrt 2 ^ h := by
      by_cases hh : h ≤ k
      · simpa [q, hh, overhead] using placedRawCost_le (H := k + d) (by omega : h ≤ k + d)
      · simpa [q, hh] using (by positivity : 0 ≤ overhead (k + d) * Real.sqrt 2 ^ h)
    let _ : Nonempty (RawTile (Fin (2 ^ (k + d)))) := ⟨emptyTile⟩
    have hs := agenda_cost_openThrough k d [] old.val ps old.2 q (overhead (k + d)) hG hq
    change ((agenda (k + d) [] (some old.val) ps).map (q ∘ Prod.snd)).sum ≤ _
    apply hs.trans
    have hh := mul_le_mul_of_nonneg_left (geometric_shallowSum k) hG
    simp only [ps, rootChanges, List.length_cons, List.length_nil, Nat.cast_ofNat] at *
    norm_num at *
    linarith only [hh]
  have hb := DescriptorPlan.Budget.ask (hasDual_dayReply decode i) fun u =>
    DescriptorPlan.Budget.ask (hasDual_dayReply decode j) (hsub u)
  have he : (2:ℝ) + (2 + (6 * overhead (k + d) * Real.sqrt 2 ^ k + c)) =
      updateCost k (k + d) + c := by unfold updateCost; ring
  rw [← he]
  exact hb

end

end QuantumQueryProblems.StockTrading.Preopened
