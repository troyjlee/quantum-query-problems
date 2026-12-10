import QuantumQueryProblems.StockTrading.FrontierSemantics
import QuantumQueryProblems.StockTrading.Greedy

/-!
# The witnessed market fold is the optimizer's selector
-/

namespace QuantumQueryProblems.StockTrading

open WitnessScan
open scoped Classical

private theorem range_two_positions {n a b : ℕ} {pre middle post : List ℕ}
    (hw : List.range' 0 n = pre ++ a :: (middle ++ b :: post)) :
    a < b ∧ b < n ∧ (∀ i : ℕ, i ∈ middle ↔ a < i ∧ i < b) := by
  obtain ⟨k, hk, _, htail⟩ := List.range'_eq_append_iff.mp hw
  have htail' : List.range' k (n - k) = a :: (middle ++ b :: post) := by simpa using htail.symm
  obtain ⟨_, ha, hrest⟩ := List.range'_eq_cons_iff.mp htail'
  subst a
  have hrest' : List.range' (k + 1) (n - k - 1) = middle ++ b :: post := by
    first | simpa [Nat.add_comm] using hrest | simpa [Nat.add_comm] using hrest.symm
  obtain ⟨l, hl, hm, hb⟩ := List.range'_eq_append_iff.mp hrest'
  obtain ⟨hbl, hb', _⟩ := List.range'_eq_cons_iff.mp hb.symm
  refine ⟨by omega, by omega, fun i => ?_⟩
  rw [hm, List.mem_range'_1]
  omega

private theorem range_split_two {a b n : ℕ} (hab : a < b) (hbn : b < n) :
    List.range' 0 n =
      List.range' 0 a ++ a :: (List.range' (a + 1) (b - a - 1) ++ b ::
        List.range' (b + 1) (n - b - 1)) := by
  have h₁ : a + 1 + (b - a - 1) = b := by omega
  have h₂ : a + (1 + ((b - a - 1) + (1 + (n - b - 1)))) = n := by omega
  have hr : List.range' (a + 1) (b - a - 1) ++ b :: List.range' (b + 1) (n - b - 1) =
      List.range' (a + 1) ((b - a - 1) + (1 + (n - b - 1))) := by
    have ha := @List.range'_append_1 (a + 1) (b - a - 1) (1 + (n - b - 1))
    rw [h₁, Nat.add_comm 1 (n - b - 1), List.range'_succ] at ha
    simpa only [Nat.add_comm (n - b - 1) 1] using ha
  symm
  rw [hr]
  calc
    _ = List.range' 0 a ++ List.range' a (1 + ((b - a - 1) + (1 + (n - b - 1)))) := by
      have hs := @List.range'_succ a ((b - a - 1) + (1 + (n - b - 1))) 1
      simpa only [Nat.add_comm ((b - a - 1) + (1 + (n - b - 1))) 1] using
        congrArg (fun l => List.range' 0 a ++ l) hs.symm
    _ = _ := by
      simpa only [Nat.zero_add, h₂] using
        (@List.range'_append_1 0 a (1 + ((b - a - 1) + (1 + (n - b - 1)))))

private theorem openingKey_eq {n : ℕ} {market : Fin n → Quote} {h : Holdings n} (i : Fin n) :
    (marketLetter market h i).opening =
      if h i.castSucc = h i.succ ∧ leftAllowed market h i then
        (↑(toLex (-lowKey market h i, i)) : Endpoint (Fin n)) else ⊥ := by
  classical
  by_cases he : h i.castSucc = h i.succ
  · have hr := (clear_roles (market := market) i he).1
    have hq : h i.succ = h i.castSucc := he.symm
    simp only [marketLetter, hq, ite_true, true_and, endpointKey, ← hr]
  · simp [marketLetter, he]

private theorem closingKey_eq {n : ℕ} {market : Fin n → Quote} {h : Holdings n} (i : Fin n) :
    (marketLetter market h i).closing =
      if h i.castSucc = h i.succ ∧ rightAllowed market h i then
        (↑(toLex (highKey market h i, i)) : Endpoint (Fin n)) else ⊥ := by
  classical
  by_cases he : h i.castSucc = h i.succ
  · have hr := (clear_roles (market := market) i he).2
    have hq : h i.succ = h i.castSucc := he.symm
    simp only [marketLetter, hq, ite_true, true_and, endpointKey, ← hr]
  · simp [marketLetter, he]

private theorem clearKey_iff {n : ℕ} {market : Fin n → Quote} {h : Holdings n}
    (hh : Legal market h) (i : Fin n) :
    (marketLetter market h i).clear = true ↔ reversible market h i := by
  by_cases hi : h i.castSucc = h i.succ
  · simp [marketLetter, hi, reversible, Quote.allows]
  · rw [reversible_on_transition hh i hi]
    simp [marketLetter, hi]

private def natLetter {n : ℕ} (market : Fin n → Quote) (h : Holdings n) (i : ℕ) :
    Letter (Fin n) :=
  if hi : i < n then marketLetter market h ⟨i,hi⟩ else ⟨true, ⊥, ⊥⟩

def marketWord {n : ℕ} (market : Fin n → Quote) (h : Holdings n) : List (Letter (Fin n)) :=
  (List.range' 0 n).map (natLetter market h)

theorem marketWord_eq_finRange {n : ℕ} (market : Fin n → Quote) (h : Holdings n) :
    marketWord market h = (List.finRange n).map (marketLetter market h) := by
  apply List.ext_getElem
  · simp [marketWord]
  · intro i hi hj
    have hin : i < n := by simpa [marketWord] using hi
    simp [marketWord, natLetter, hin]

def encodedPair {n : ℕ} (market : Fin n → Quote) (h : Holdings n) (a b : Fin n) :
    ℤ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (pairScore market h a b, toLex (a,b))

private theorem marketPair_eq {n : ℕ} {market : Fin n → Quote} {h : Holdings n}
    {a b : Fin n} :
    addEndpoints (marketLetter market h a).opening (marketLetter market h b).closing =
      if h a.castSucc = h a.succ ∧ leftAllowed market h a ∧
          h b.castSucc = h b.succ ∧ rightAllowed market h b
      then (↑(encodedPair market h a b) : PairKey (Fin n)) else ⊥ := by
  classical
  rw [openingKey_eq, closingKey_eq]
  by_cases he : h a.castSucc = h a.succ ∧ leftAllowed market h a <;>
    by_cases hf : h b.castSucc = h b.succ ∧ rightAllowed market h b
  · have hh : h a.castSucc = h a.succ ∧ leftAllowed market h a ∧
        h b.castSucc = h b.succ ∧ rightAllowed market h b := ⟨he.1, he.2, hf.1, hf.2⟩
    simp only [he, hf, hh, ite_true]
    have hs : -lowKey market h a + highKey market h b = pairScore market h a b := by
      unfold pairScore
      ring
    change (↑(toLex (-lowKey market h a + highKey market h b, toLex (a,b))) : PairKey (Fin n)) = _
    rw [hs]
    rfl
  · have hn : ¬ (h a.castSucc = h a.succ ∧ leftAllowed market h a ∧
        h b.castSucc = h b.succ ∧ rightAllowed market h b) := fun h => hf ⟨h.2.2.1,h.2.2.2⟩
    simp [he.1, he.2, hf, hn]
  · have hn : ¬ (h a.castSucc = h a.succ ∧ leftAllowed market h a ∧
        h b.castSucc = h b.succ ∧ rightAllowed market h b) := fun h => he ⟨h.1,h.2.1⟩
    simp only [he, hn, ite_false, addEndpoints_bot_left]
  · have hn : ¬ (h a.castSucc = h a.succ ∧ leftAllowed market h a ∧
        h b.castSucc = h b.succ ∧ rightAllowed market h b) := fun h => he ⟨h.1,h.2.1⟩
    simp only [he, hn, ite_false, addEndpoints_bot_left]

/-- Nonbottom witnesses in the reference enumeration are precisely eligible
stock flips, with the correct signed-prefix score. -/
theorem marketWord_pair_iff {n : ℕ} {market : Fin n → Quote} {h : Holdings n}
    (hh : Legal market h) {key : ℤ ×ₗ (Fin n ×ₗ Fin n)} :
    (↑key : PairKey (Fin n)) ∈ pairKeys (marketWord market h) ↔
      ∃ a b, Eligible market h a b ∧ key = encodedPair market h a b := by
  classical
  constructor
  · intro hk
    obtain ⟨pre, x, middle, y, post, hw, hc, he⟩ := mem_pairKeys.mp hk
    unfold marketWord at hw
    obtain ⟨preN, rest, hr, _, hrest⟩ := List.map_eq_append_iff.mp hw
    obtain ⟨a, rest', hra, hx, hrest'⟩ := List.map_eq_cons_iff.mp hrest
    obtain ⟨midN, back, hrm, hm, hback⟩ := List.map_eq_append_iff.mp hrest'
    obtain ⟨b, postN, hrb, hy, _⟩ := List.map_eq_cons_iff.mp hback
    rw [hra, hrm, hrb] at hr
    obtain ⟨hab, hbn, hin⟩ := range_two_positions hr
    let i : Fin n := ⟨a, hab.trans hbn⟩
    let j : Fin n := ⟨b,hbn⟩
    have hia : natLetter market h a = marketLetter market h i := by simp [natLetter, i, hab.trans hbn]
    have hjb : natLetter market h b = marketLetter market h j := by simp [natLetter, j, hbn]
    rw [← hx, ← hy, hia, hjb, marketPair_eq] at he
    split at he
    · rename_i hs
      refine ⟨i,j, ⟨hab, hs.1, hs.2.2.1, hs.2.1, hs.2.2.2, ?_⟩, WithBot.coe_inj.mp he⟩
      intro d hid hdj
      have hd := (hin d.val).mpr ⟨hid,hdj⟩
      have hm' : marketLetter market h d ∈ middle := by
        rw [← hm]
        exact List.mem_map.mpr ⟨d.val, hd, by simp [natLetter, d.isLt]⟩
      exact (clearKey_iff hh d).mp (List.all_eq_true.mp hc _ hm')
    · exact (WithBot.coe_ne_bot he).elim
  · rintro ⟨a,b, he, rfl⟩
    refine mem_pairKeys.mpr ⟨(List.range' 0 a.val).map (natLetter market h),
      marketLetter market h a, (List.range' (a.val + 1) (b.val - a.val - 1)).map (natLetter market h),
      marketLetter market h b, (List.range' (b.val + 1) (n - b.val - 1)).map (natLetter market h),
      ?_, ?_, ?_⟩
    · have hr := range_split_two (show a.val < b.val from he.1) b.isLt
      unfold marketWord
      rw [hr]
      simp only [List.map_append, List.map_cons, natLetter, a.isLt, b.isLt, dite_true]
    · apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hd' := List.mem_range'_1.mp hd
      have hdlt : d < n := by have hbn := b.isLt; have hab : a.val < b.val := he.1; omega
      rw [natLetter, dif_pos hdlt]
      exact (clearKey_iff hh ⟨d,hdlt⟩).mpr
        (he.2.2.2.2.2 ⟨d,hdlt⟩ (show a.val < d by omega)
          (show d < b.val by have hab : a.val < b.val := he.1; omega))
    · rw [marketPair_eq, ite_eq_left ⟨he.2.1, he.2.2.2.1, he.2.2.1, he.2.2.2.2.1⟩]

def marketWinner {n : ℕ} (market : Fin n → Quote) (h : Holdings n) : PairKey (Fin n) :=
  (summarize ((marketWord market h).map Letter.toScan)).pair

def winnerPair {n : ℕ} : PairKey (Fin n) → Option (Fin n × Fin n)
  | none => none
  | some x => some (ofLex (ofLex x).2)

theorem marketWinner_selectsBest {n : ℕ} (market : Fin n → Quote) (h : Holdings n)
    (hh : Legal market h) : SelectsBest market h (winnerPair (marketWinner market h)) := by
  unfold marketWinner
  rw [summarize_pair_key]
  let xs := pairKeys (marketWord market h)
  change SelectsBest market h (winnerPair (witnessMax xs))
  obtain hb | hm := witnessMax_attained xs
  · rw [hb]
    intro a b he
    have hk := (marketWord_pair_iff hh).mpr ⟨a,b,he,rfl⟩
    have hmax := le_witnessMax_of_mem xs hk
    rw [hb] at hmax
    exact (not_le_of_gt (WithBot.bot_lt_coe _)) hmax
  · cases heq : witnessMax xs with
    | bot =>
      intro a b he
      have hk := (marketWord_pair_iff hh).mpr ⟨a,b,he,rfl⟩
      have hmax := le_witnessMax_of_mem xs hk
      rw [heq] at hmax
      exact (not_le_of_gt (WithBot.bot_lt_coe _)) hmax
    | coe key =>
      rw [heq] at hm
      obtain ⟨a,b,he,rfl⟩ := (marketWord_pair_iff hh).mp hm
      refine ⟨he, fun u v huv => ?_⟩
      have hk := (marketWord_pair_iff hh).mpr ⟨u,v,huv,rfl⟩
      have hmax := keyValue_mono (le_witnessMax_of_mem xs hk)
      rw [heq] at hmax
      exact WithBot.coe_le_coe.mp hmax

/-- An actual valid cache frontier supplies the stock greedy selector. -/
theorem frontierOK_selectsBest {n : ℕ} {market : Fin n → Quote} {h : Holdings n}
    {s : SweepState} {items : List (FrontierItem (Fin n))}
    (hh : Legal market h) (hok : FrontierOK market h s items (List.finRange n)) :
    SelectsBest market h (winnerPair (sweepFrontier items s).1.pair) := by
  rw [frontierOK_sweep hok, ← marketWord_eq_finRange]
  exact marketWinner_selectsBest market h hh

end QuantumQueryProblems.StockTrading
